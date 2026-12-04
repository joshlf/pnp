/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConstructiveKarpLipton
import PNP.SanthanamMA1LowerBound
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.UniformEPrMANearMaxBounds
import PNP.LeivantMarionTieredPSpaceBridge

/-!
# Exponential-Space Foundations, Universal Simulation, and Class Inclusions

This module establishes the machine-grounded exponential complexity classes, in-place
exponential-space register compiler (`bmExpSpaceWitness_of_rprog`), universal 3-symbol
`BinaryMachine` simulator (`bmSimProgR`), and core class inclusions needed for
Buhrman–Fortnow–Thierauf's (*CCC* 1998) non-relativizing separation `MA_EXP ⊄ P/poly`:

1. **Physical Complexity Classes (`Section 1`):**
   Re-exports `InPPoly`, `InFixedPolySize`, `InBM_PSPACE`, and `InBM_MA`, and defines uniform
   exponential space (`BMExpSpaceWitness`, `InBM_EXPSPACE`), deterministic exponential time
   (`InBM_EXP`), and exponential-time Merlin–Arthur (`InBM_MAExp`) directly over clocked 3-symbol
   `BinaryMachine.Program`s with explicit exponential witness, coin, and step bounds, together with
   translational padding (`padWord`, `padLang`).
2. **In-Place Exponential-Space Compiler (`Section 2`, `bmExpSpaceWitness_of_rprog`):**
   Extends `PNP.LeivantMarionTieredPSpace`'s zero-growth `CellTM` arena architecture to capacity
   `cM * 2 ^ (kM * (|x| + 1)^dM) + |x|` via an `RProg 6` doubling initializer
   `arenaExpInitRProg`, compiling any exponential-space `RProg (n + 1)` decider into a physical
   `BMExpSpaceWitness`.
3. **Uniform `RProg` Simulator of Physical `BinaryMachine`s (`Section 3`):**
   Provides an injective register-lifting combinator (`liftRProg`), a compact 6-register
   universal simulator (`bmSimProgR`, supporting both clocked and halting execution) together with
   exact operational equivalence against `BinaryMachine.boundedRun` and `BinaryMachine.evaluate`,
   and self-delimiting pairing/unpairing programs (`makePairR`, `unpairR`, `extractPairFstR`).
4. **Core Inclusions (`Section 4`):**
   Proves `inBM_PSPACE_subset_inBM_EXPSPACE`, `inBM_PSPACE_subset_inBM_EXP`,
   `inBM_EXP_subset_inBM_MAExp` (`pspace_subset_maexp`), and `inBM_MA_subset_inBM_MAExp`.
   (Translational padding `padding_pspace_subset_ma_implies_expspace_subset_maexp`, hierarchy
   diagonalization `expspace_not_subset_ppoly`, and self-checkable `PSPACE` collapse follow in
   `BFTHierarchyAndCheckableExpCore`.)
-/

set_option autoImplicit false

namespace PNP.BFTNonrelativizingMAExpCore

open PNP.BinaryMachine hiding Word
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.HeytingFPBinaryBridge
open PNP.SATTimeSpaceTradeoff hiding Word
open PNP.LeivantMarionTieredPSpace

/-- Binary word type `List Bool` used throughout the development. -/
abbrev Word := List Bool

/-! ## Section 1: Machine-Grounded Complexity Classes and Padding Definitions -/

section ComplexityClasses

/-- Non-uniform polynomial-size Boolean circuits (`P/poly`), aliased from
`PNP.ConstructiveKarpLipton.InPPoly`. -/
def InPPoly (L : Word → Bool) : Prop :=
  PNP.ConstructiveKarpLipton.InPPoly L

/-- Fixed-polynomial Boolean circuits `SIZE(O(n^k))`, aliased from
`PNP.SanthanamMA1LowerBound.InFixedPolySize`. -/
def InFixedPolySize (L : Word → Bool) (k : Nat) : Prop :=
  PNP.SanthanamMA1LowerBound.InFixedPolySize L k

/-- Equivalence between `InPPoly L` and having fixed polynomial size for some degree `k`. -/
theorem inPPoly_iff_exists_inFixedPolySize (L : Word → Bool) :
    InPPoly L ↔ ∃ k : Nat, InFixedPolySize L k := by
  constructor
  · rintro ⟨c, k, hc⟩
    exact ⟨k, c, hc⟩
  · rintro ⟨k, c, hc⟩
    exact ⟨c, k, hc⟩

/-- Deterministic polynomial space (`PSPACE`) over physical `BinaryMachine`s, aliased from
`PNP.LeivantMarionTieredPSpace.InBM_PSPACE`. -/
def InBM_PSPACE (L : Word → Bool) : Prop :=
  PNP.LeivantMarionTieredPSpace.InBM_PSPACE L

/-- Polynomial-time Merlin–Arthur (`MA`) over physical `BinaryMachine`s, aliased from
`PNP.MerlinArthurProofSystems.InBM_MA`. -/
def InBM_MA (L : Word → Bool) : Prop :=
  PNP.MerlinArthurProofSystems.InBM_MA L

/-- Self-delimiting binary word pairing (`unary x.length ++ x ++ w`). -/
def pairWord (x w : Word) : Word :=
  OracleCircuit.unary x.length ++ x ++ w

/-- Inverse of `pairWord`, returning `none` on malformed or truncated inputs. -/
def unpairWord (z : Word) : Option (Word × Word) :=
  (OracleCircuit.parseUnary z).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

/-- Definitional bridge from `BFTNonrelativizingMAExpCore.pairWord` to
`HeytingRefutationLattice.pairWord`. -/
theorem pairWord_eq_heytingPair (x w : Word) :
    pairWord x w = PNP.HeytingRefutationLattice.pairWord x w := rfl

/-- Bit-length formula for `pairWord x w`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 1 := by
  simp [pairWord, OracleCircuit.unary_length]; omega

/-- Round-trip recovery `unpairWord (pairWord x w) = some (x, w)`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) :
    unpairWord (pairWord x w) = some (x, w) := by
  rw [unpairWord, pairWord, List.append_assoc, OracleCircuit.parseUnary_append]
  simp

/-- Exact characterization of `unpairWord`. -/
theorem unpairWord_eq_some_iff (z x w : Word) :
    unpairWord z = some (x, w) ↔ z = pairWord x w := by
  constructor
  · intro h
    unfold unpairWord at h
    obtain ⟨⟨n, rest⟩, hp, hif⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at hif with hle
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
    rw [OracleCircuit.parseUnary_sound z n rest hp, pairWord,
      show (rest.take n).length = n by simp [Nat.min_eq_left hle],
      List.append_assoc, List.take_append_drop]
  · intro h
    subst h
    exact unpairWord_pairWord x w

/-- Physical exponential-space `BinaryMachine` decider witness for `L : Word → Bool`.
Every configuration visited along the halting trajectory from `BinaryMachine.initial x` satisfies
`SpaceBounded S mid` with `S = 2 ^ (spaceCoeff * (|x| + 1)^spaceDeg) + |x| + 1`, within at most
`2 ^ (timeCoeff * S)` transitions. -/
structure BMExpSpaceWitness (L : Word → Bool) where
  -- Finite 3-symbol `BinaryMachine` transition table.
  prog : BinaryMachine.Program
  -- Coefficient in the exponential space exponent.
  spaceCoeff : Nat
  -- Degree of `(x.length + 1)` in the space exponent.
  spaceDeg : Nat
  -- Exponential time constant giving transition budget `2 ^ (timeCoeff * S)`.
  timeCoeff : Nat
  -- Exact exponential-space halting decidability specification.
  spec : ∀ x : Word,
    let S := 2 ^ (spaceCoeff * (x.length + 1) ^ spaceDeg) + x.length + 1
    ∃ t ≤ 2 ^ (timeCoeff * S), ∃ final : BinaryMachine.Config,
      Executes (BinaryMachine.step prog) (BinaryMachine.initial x) t final ∧
      SpaceBounded S final ∧
      (∀ k ≤ t, ∀ mid : BinaryMachine.Config,
        Executes (BinaryMachine.step prog) (BinaryMachine.initial x) k mid →
        SpaceBounded S mid) ∧
      BinaryMachine.haltOutput prog final = some (L x)

/-- Uniform deterministic exponential space (`EXPSPACE = DSPACE(2^{poly(n)})`) over physical
3-symbol `BinaryMachine`s. -/
def InBM_EXPSPACE (L : Word → Bool) : Prop :=
  Nonempty (BMExpSpaceWitness L)

/-- Uniform deterministic exponential time (`EXP = DTIME(2^{poly(n)})`) over physical
3-symbol `BinaryMachine`s. -/
def InBM_EXP (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k d : Nat),
    ∀ x : Word,
      BinaryMachine.evaluate p x (c * 2 ^ (k * (x.length + 1) ^ d)) = some (L x)

/-- Uniform exponential-time Merlin–Arthur (`MA_EXP`) over physical 3-symbol `BinaryMachine`s:
Merlin proof length `mw`, Arthur coin length `mr`, and verifier transition budget `mt` are all
bounded by `c * 2 ^ (k * (|x| + 1)^d)`, with completeness `≥ 2/3` and soundness `≤ 1/3`. -/
def InBM_MAExp (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (mw mr mt : Nat → Nat)
    (cw kw dw cr kr dr ct kt dt : Nat),
    (∀ m : Nat, mw m ≤ cw * 2 ^ (kw * (m + 1) ^ dw)) ∧
    (∀ m : Nat, mr m ≤ cr * 2 ^ (kr * (m + 1) ^ dr)) ∧
    (∀ m : Nat, mt m ≤ ct * 2 ^ (kt * (m + 1) ^ dt)) ∧
    ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length ≤ mw x.length ∧
          2 * 2 ^ mr x.length ≤ 3 *
            ((ConstructiveKarpLipton.wordsOfLen (mr x.length)).filter fun r =>
              BinaryMachine.evaluate p (pairWord (pairWord x u) r) (mt x.length) ==
                some true).length) ∧
      (L x = false →
        ∀ u : Word, u.length ≤ mw x.length →
          3 * ((ConstructiveKarpLipton.wordsOfLen (mr x.length)).filter fun r =>
            BinaryMachine.evaluate p (pairWord (pairWord x u) r) (mt x.length) ==
              some true).length ≤ 2 ^ mr x.length)

/-- Translational padding operator wrapping `x` with `2 ^ (c * (|x| + 1)^d)` `false` bits. -/
def padWord (c d : Nat) (x : Word) : Word :=
  pairWord x (List.replicate (2 ^ (c * (x.length + 1) ^ d)) false)

/-- Translationally padded language `padLang c d L` accepting `y` iff `y = padWord c d x` and
`L x = true`. -/
def padLang (c d : Nat) (L : Word → Bool) (y : Word) : Bool :=
  match unpairWord y with
  | none => false
  | some (x, pad) =>
      pad.all (fun b => !b) &&
        decide (pad.length = 2 ^ (c * (x.length + 1) ^ d)) &&
        L x

/-- Exact characterization of `padLang c d L` on `padWord c d x`. -/
theorem padLang_padWord (c d : Nat) (L : Word → Bool) (x : Word) :
    padLang c d L (padWord c d x) = L x := by
  unfold padLang padWord
  rw [unpairWord_pairWord]
  have hall : (List.replicate (2 ^ (c * (x.length + 1) ^ d)) false).all (fun b => !b) = true := by
    simp [List.all_replicate]
  simp [hall]

/-- Bit-length formula for `padWord c d x`. -/
theorem padWord_length (c d : Nat) (x : Word) :
    (padWord c d x).length = 2 * x.length + 1 + 2 ^ (c * (x.length + 1) ^ d) := by
  simp [padWord]; omega

end ComplexityClasses

/-! ## Section 2: In-Place Exponential-Space Compiler (`bmExpSpaceWitness_of_rprog`) -/

section ExpSpaceCompiler

/-- Elementary growth bound `n ≤ 2 ^ n`. -/
theorem nat_le_two_pow_local : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_le_two_pow_local n; rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega

/-- Exponential domination of any polynomial `c * (n + 1) ^ d ≤ 2 ^ ((c + d) * (n + 1))`. -/
theorem poly_le_two_pow (c d n : Nat) :
    c * (n + 1) ^ d ≤ 2 ^ ((c + d) * (n + 1)) := by
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hc : c ≤ 2 ^ c := nat_le_two_pow_local c
  have hpow : (n + 1) ^ d ≤ 2 ^ (d * (n + 1)) := by
    calc (n + 1) ^ d ≤ (2 ^ (n + 1)) ^ d := Nat.pow_le_pow_left (nat_le_two_pow_local (n + 1)) d
      _ = 2 ^ ((n + 1) * d) := (Nat.pow_mul 2 (n + 1) d).symm
      _ = 2 ^ (d * (n + 1)) := by rw [Nat.mul_comm]
  have hc' : 2 ^ c ≤ 2 ^ (c * (n + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right c hn1)
  calc c * (n + 1) ^ d ≤ 2 ^ (c * (n + 1)) * 2 ^ (d * (n + 1)) := Nat.mul_le_mul (le_trans hc hc') hpow
    _ = 2 ^ (c * (n + 1) + d * (n + 1)) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ ((c + d) * (n + 1)) := by rw [Nat.add_mul]

/-- Every polynomial-space `InBM_PSPACE` language belongs to `InBM_EXPSPACE`. -/
theorem inBM_PSPACE_subset_inBM_EXPSPACE {L : Word → Bool} (h : InBM_PSPACE L) :
    InBM_EXPSPACE L := by
  rcases h with ⟨w⟩
  let sC := w.spaceCoeff + w.spaceDeg
  refine ⟨⟨w.prog, sC, 1, w.timeCoeff, fun x => ?_⟩⟩
  obtain ⟨t, ht, final, hex, hsf, hall, ho⟩ := w.spec x
  have hpoly : w.spaceCoeff * (x.length + 1) ^ w.spaceDeg ≤ 2 ^ (sC * (x.length + 1) ^ 1) := by
    simpa [sC, Nat.pow_one] using poly_le_two_pow w.spaceCoeff w.spaceDeg x.length
  have hS : w.spaceCoeff * (x.length + 1) ^ w.spaceDeg + x.length + 1 ≤
      2 ^ (sC * (x.length + 1) ^ 1) + x.length + 1 := by omega
  have ht' : t ≤ 2 ^ (w.timeCoeff * (2 ^ (sC * (x.length + 1) ^ 1) + x.length + 1)) :=
    le_trans ht (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hS))
  exact ⟨t, ht', final, hex, le_trans hsf hS, fun k hk mid hm => le_trans (hall k hk mid hm) hS, ho⟩

private def ir0 : Fin 6 := 0
/-- Register index `1 : Fin 6`. -/
def ir1 : Fin 6 := 1
/-- Register index `2 : Fin 6`. -/
def ir2 : Fin 6 := 2
/-- Register index `3 : Fin 6`. -/
def ir3 : Fin 6 := 3
/-- Register index `4 : Fin 6`. -/
def ir4 : Fin 6 := 4
private def ir5 : Fin 6 := 5

private theorem ir2_ne_ir3 : ir2 ≠ ir3 := by decide
private theorem ir2_ne_ir4 : ir2 ≠ ir4 := by decide
private theorem ir3_ne_ir2 : ir3 ≠ ir2 := by decide
private theorem ir3_ne_ir4 : ir3 ≠ ir4 := by decide
private theorem ir4_ne_ir0 : ir4 ≠ ir0 := by decide
private theorem ir4_ne_ir2 : ir4 ≠ ir2 := by decide

/-- Fuel monotonicity for `BinaryMachine.evaluate`. -/
theorem bm_evaluate_mono_local (p : BinaryMachine.Program) (w : Word) {f₁ f₂ : Nat} {b : Bool}
    (h1 : BinaryMachine.evaluate p w f₁ = some b) (hle : f₁ ≤ f₂) :
    BinaryMachine.evaluate p w f₂ = some b := by
  obtain ⟨t, ht, final, hex, hhalt⟩ := (BinaryMachine.evaluate_spec p w f₁ b).mp h1
  exact (BinaryMachine.evaluate_spec p w f₂ b).mpr ⟨t, le_trans ht hle, final, hex, hhalt⟩

/-- Pointwise implication yields monotonicity of `List.filter` length. -/
theorem filter_length_le_of_imp_local {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      have iht := ih fun x hx hp => h x (List.mem_cons_of_mem _ hx) hp
      by_cases hpa : p a = true
      · simp [hpa, h a List.mem_cons_self hpa]; omega
      · by_cases hqa : q a = true <;> simp [hpa, hqa] <;> omega

/-- Construct a 6-register `RState 6` from explicit register words. -/
def setR6 (a b c d e f : Word) : RState 6 := fun i =>
  match i.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private theorem setR6_0 (a b c d e f : Word) : setR6 a b c d e f ir0 = a := rfl
private theorem setR6_1 (a b c d e f : Word) : setR6 a b c d e f ir1 = b := rfl
/-- Projection of `setR6` at register `2`. -/
theorem setR6_2 (a b c d e f : Word) : setR6 a b c d e f ir2 = c := rfl
/-- Projection of `setR6` at register `3`. -/
theorem setR6_3 (a b c d e f : Word) : setR6 a b c d e f ir3 = d := rfl
private theorem setR6_4 (a b c d e f : Word) : setR6 a b c d e f ir4 = e := rfl
private theorem setR6_5 (a b c d e f : Word) : setR6 a b c d e f ir5 = f := rfl

private theorem supd_self_local {k : Nat} (s : RState k) (r : Fin k) (v : Word) :
    supd s r v r = v := by simp [supd]
private theorem supd_idem_local {k : Nat} (s : RState k) (r : Fin k) (u v : Word) :
    supd (supd s r u) r v = supd s r v := by funext i; by_cases h : i = r <;> simp [supd, h]
private theorem supd_eq_self_local {k : Nat} (s : RState k) {r : Fin k} {v : Word} (h : s r = v) :
    supd s r v = s := by funext i; by_cases hi : i = r <;> simp [supd, hi, h]

private theorem supd_setR6_0 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir0 x = setR6 x b c d e f := by funext i; fin_cases i <;> rfl
/-- Updating register `1` of `setR6`. -/
theorem supd_setR6_1 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir1 x = setR6 a x c d e f := by funext i; fin_cases i <;> rfl
/-- Updating register `2` of `setR6`. -/
theorem supd_setR6_2 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir2 x = setR6 a b x d e f := by funext i; fin_cases i <;> rfl
/-- Updating register `3` of `setR6`. -/
theorem supd_setR6_3 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir3 x = setR6 a b c x e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_4 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir4 x = setR6 a b c d x f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_5 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir5 x = setR6 a b c d e x := by funext i; fin_cases i <;> rfl

private theorem stoList_setR6 (a b c d e f : Word) : stoList (setR6 a b c d e f) = [a, b, c, d, e, f] := rfl

/-- Total bit length across all 6 registers of `setR6`. -/
theorem rtotalLen_setR6 (a b c d e f : Word) :
    rtotalLen (setR6 a b c d e f) = a.length + b.length + c.length + d.length + e.length + f.length := by
  unfold rtotalLen totalLen; rw [stoList_setR6]; simp; omega

/-- Equivalence between `initRState 5 x` and `setR6 x [] [] [] [] []`. -/
theorem initRState5_eq (x : Word) : initRState 5 x = setR6 x [] [] [] [] [] := by
  funext i; fin_cases i <;> rfl

/-- Repeat an `RProg n` sequentially `m` times. -/
def repeatSeqR {n : Nat} : Nat → RProg n → RProg n
  | 0, _ => .nop
  | m + 1, body => .seq body (repeatSeqR m body)

private def arenaExpTailBits (k cM kM dM : Nat) (x : Word) : Word :=
  x.flatMap (fun b => if b then [true, false] else [false, true]) ++
    List.replicate (2 * (k + 1)) true ++
    List.replicate (2 * (cM * 2 ^ (kM * (x.length + 1) ^ dM) + 1)) false ++
    [true, true]

private def arenaExpInitBits (k cM kM dM : Nat) (x : Word) : Word :=
  [false, false, true, true] ++ arenaExpTailBits k cM kM dM x

/-- Reverse register `0` into `1` while computing unary `|x| + 1` in register `3`. -/
def initLenRevExpProg : RProg 6 :=
  .seq (.whilePop ir0 (.seq (.pushBit ir1 false) (.pushBit ir3 false))
      (.seq (.pushBit ir1 true) (.pushBit ir3 false)))
    (.pushBit ir3 false)

/-- Operational specification of `whilePop` inside `initLenRevExpProg`. -/
theorem whilePop_revLenExp_run :
    ∀ (x b1 b3 : Word),
      RRun (.whilePop ir0 (.seq (.pushBit ir1 false) (.pushBit ir3 false))
          (.seq (.pushBit ir1 true) (.pushBit ir3 false)))
        (setR6 x b1 [] b3 [] [])
        (setR6 [] (x.reverse ++ b1) [] (List.replicate x.length false ++ b3) [] [])
        (3 * x.length + 1)
        (2 * x.length + b1.length + b3.length)
  | [], b1, b3 => by
      simpa [rtotalLen_setR6] using RRun.whileNil (setR6_0 [] b1 [] b3 [] [])
  | b :: bs, b1, b3 => by
      have hb1 : RRun (.pushBit ir1 b) (setR6 bs b1 [] b3 [] [])
          (setR6 bs (b :: b1) [] b3 [] []) 1 (bs.length + b1.length + b3.length + 1) := by
        simpa [setR6_1, supd_setR6_1, rtotalLen_setR6] using RRun.pushBit ir1 b (setR6 bs b1 [] b3 [] [])
      have hb2 : RRun (.pushBit ir3 false) (setR6 bs (b :: b1) [] b3 [] [])
          (setR6 bs (b :: b1) [] (false :: b3) [] []) 1 (bs.length + b1.length + b3.length + 2) := by
        have h := RRun.pushBit ir3 false (setR6 bs (b :: b1) [] b3 [] [])
        rw [setR6_3, supd_setR6_3, rtotalLen_setR6] at h
        simp only [List.length_nil, List.length_cons] at h
        exact h.mono le_rfl (by omega)
      have hbody : RRun (if b then (.seq (.pushBit ir1 true) (.pushBit ir3 false))
            else (.seq (.pushBit ir1 false) (.pushBit ir3 false)))
          (supd (setR6 (b :: bs) b1 [] b3 [] []) ir0 bs)
          (setR6 bs (b :: b1) [] (false :: b3) [] []) 2 (bs.length + b1.length + b3.length + 2) := by
        rw [supd_setR6_0]; cases b <;> exact (hb1.seq hb2).mono le_rfl (by omega)
      have hrest := whilePop_revLenExp_run bs (b :: b1) (false :: b3)
      have hw := RRun.whileCons (setR6_0 (b :: bs) b1 [] b3 [] []) hbody hrest
      have hw' : RRun (.whilePop ir0 (.seq (.pushBit ir1 false) (.pushBit ir3 false))
            (.seq (.pushBit ir1 true) (.pushBit ir3 false)))
          (setR6 (b :: bs) b1 [] b3 [] [])
          (setR6 [] (bs.reverse ++ (b :: b1)) [] (List.replicate bs.length false ++ (false :: b3)) [] [])
          (3 * (b :: bs).length + 1) (2 * (b :: bs).length + b1.length + b3.length) := by
        refine hw.mono (by simp only [List.length_cons]; omega) ?_
        simp only [rtotalLen_setR6, List.length_cons, List.length_nil]
        omega
      rw [show (b :: bs).reverse ++ b1 = bs.reverse ++ (b :: b1) by simp [List.reverse_cons, List.append_assoc],
        show List.replicate (b :: bs).length false ++ b3 = List.replicate bs.length false ++ (false :: b3) by
          simp only [List.length_cons, List.replicate_succ', List.append_assoc]; rfl]
      exact hw'

/-- Unary multiplication step multiplying register `2` by `|r3|`. -/
def mulUnaryExpStepProg : RProg 6 :=
  .seq (.whilePop ir2 (.appendTo ir3 ir4) (.appendTo ir3 ir4)) (.revMove ir4 ir2)

private theorem whilePop_mulUnaryExp_run :
    ∀ (a b r1 : Word) (N : Nat),
      RRun (.whilePop ir2 (.appendTo ir3 ir4) (.appendTo ir3 ir4))
        (setR6 [] r1 a (List.replicate N false) b [])
        (setR6 [] r1 [] (List.replicate N false) (List.replicate (a.length * N) false ++ b) [])
        (2 * a.length + 1)
        (r1.length + a.length + (a.length + 1) * N + b.length)
  | [], b, r1, N => by
      simpa [rtotalLen_setR6] using
        (RRun.whileNil (setR6_2 [] r1 [] (List.replicate N false) b [])).mono le_rfl
          (by simp only [rtotalLen_setR6, List.length_nil, List.length_replicate]; omega)
  | hd :: tl, b, r1, N => by
      have hstep : RRun (if hd then .appendTo ir3 ir4 else .appendTo ir3 ir4)
          (supd (setR6 [] r1 (hd :: tl) (List.replicate N false) b []) ir2 tl)
          (setR6 [] r1 tl (List.replicate N false) (List.replicate N false ++ b) [])
          1 (r1.length + tl.length + 2 * N + b.length) := by
        rw [supd_setR6_2]
        have ha := RRun.appendTo ir3_ne_ir4 (setR6 [] r1 tl (List.replicate N false) b [])
        rw [setR6_3, setR6_4, supd_setR6_4, rtotalLen_setR6] at ha
        simp only [List.length_nil, List.length_replicate] at ha
        cases hd <;> exact ha.mono le_rfl (by omega)
      have hrest := whilePop_mulUnaryExp_run tl (List.replicate N false ++ b) r1 N
      simp only [List.length_append, List.length_replicate] at hrest
      have hw := RRun.whileCons (setR6_2 [] r1 (hd :: tl) (List.replicate N false) b []) hstep hrest
      have hrepl : List.replicate (tl.length * N) false ++ (List.replicate N false ++ b) =
          List.replicate ((hd :: tl).length * N) false ++ b := by
        rw [← List.append_assoc, ← List.replicate_add]
        simp only [List.length_cons, Nat.succ_mul]
      rw [hrepl] at hw
      refine hw.mono (by simp only [List.length_cons]; omega) ?_
      simp only [rtotalLen_setR6, List.length_nil, List.length_cons, List.length_replicate, Nat.succ_mul]
      omega

private theorem mulUnaryExpStep_run (r1 : Word) (A N : Nat) :
    RRun mulUnaryExpStepProg
      (setR6 [] r1 (List.replicate A false) (List.replicate N false) [] [])
      (setR6 [] r1 (List.replicate (A * N) false) (List.replicate N false) [] [])
      (2 * A + 2)
      (r1.length + A + (A + 1) * N) := by
  have h1 := whilePop_mulUnaryExp_run (List.replicate A false) [] r1 N
  simp only [List.length_replicate, List.length_nil, List.append_nil, Nat.add_zero] at h1
  have h2 := RRun.revMove ir4_ne_ir2 (setR6 [] r1 [] (List.replicate N false) (List.replicate (A * N) false) [])
  rw [setR6_4, setR6_2, supd_setR6_2, supd_setR6_4, List.append_nil, List.reverse_replicate,
    rtotalLen_setR6] at h2
  simp only [List.length_nil, List.length_replicate] at h2
  exact (h1.seq h2).mono (by omega) (by
    have hmul : (A + 1) * N = A * N + N := by ring
    have hle : A * N ≤ (A + 1) * N := Nat.mul_le_mul_right N (Nat.le_succ A)
    omega)

/-- Repeating `mulUnaryExpStepProg` `d` times computes `A * N ^ d`. -/
theorem repeatMulUnaryExp_run :
    ∀ (d A N : Nat), 1 ≤ N → ∀ (r1 : Word),
      RRun (repeatSeqR d mulUnaryExpStepProg)
        (setR6 [] r1 (List.replicate A false) (List.replicate N false) [] [])
        (setR6 [] r1 (List.replicate (A * N ^ d) false) (List.replicate N false) [] [])
        (2 * d * (A * N ^ d) + 2 * d)
        (r1.length + 2 * (A * N ^ d) + N)
  | 0, A, N, _hN, r1 => by
      have h0 := RRun.nop (setR6 [] r1 (List.replicate A false) (List.replicate N false) [] [])
      rw [rtotalLen_setR6] at h0
      simp only [List.length_nil, List.length_replicate, Nat.pow_zero, Nat.mul_one, repeatSeqR] at h0 ⊢
      exact h0.mono (Nat.zero_le _) (by omega)
  | d + 1, A, N, hN, r1 => by
      have h1 := mulUnaryExpStep_run r1 A N
      have h2 := repeatMulUnaryExp_run d (A * N) N hN r1
      have hpow : A * N * N ^ d = A * N ^ (d + 1) := by rw [Nat.pow_succ']; rw [Nat.mul_assoc]
      have hpow2 : A * N ≤ A * N ^ (d + 1) := by
        rw [← hpow]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hN)
      have hleA : A ≤ A * N := Nat.le_mul_of_pos_right _ hN
      have hle1 : (A + 1) * N = A * N + N := by ring
      rw [hpow] at h2
      have hseq := h1.seq h2
      refine hseq.mono ?_ ?_
      · have ha : A ≤ A * N ^ (d + 1) := le_trans hleA hpow2
        have hexp : 2 * (d + 1) * (A * N ^ (d + 1)) =
            2 * d * (A * N ^ (d + 1)) + 2 * (A * N ^ (d + 1)) := by ring
        omega
      · rw [hle1]; omega

/-- Repeating `.appendTo ir2 ir4` `c` times computes `c * P + K`. -/
theorem repeatAppend24Exp_run :
    ∀ (c P K : Nat) (r1 : Word),
      RRun (repeatSeqR c (.appendTo ir2 ir4))
        (setR6 [] r1 (List.replicate P false) [] (List.replicate K false) [])
        (setR6 [] r1 (List.replicate P false) [] (List.replicate (c * P + K) false) [])
        c
        (r1.length + (c + 1) * P + K)
  | 0, P, K, r1 => by
      have h0 := RRun.nop (setR6 [] r1 (List.replicate P false) [] (List.replicate K false) [])
      rw [rtotalLen_setR6] at h0
      simp only [List.length_nil, List.length_replicate, Nat.zero_mul, Nat.zero_add,
        Nat.one_mul, repeatSeqR] at h0 ⊢
      exact h0.mono le_rfl (by omega)
  | c + 1, P, K, r1 => by
      have h1 := RRun.appendTo ir2_ne_ir4
        (setR6 [] r1 (List.replicate P false) [] (List.replicate K false) [])
      rw [setR6_2, setR6_4, supd_setR6_4, ← List.replicate_add, rtotalLen_setR6] at h1
      simp only [List.length_nil, List.length_replicate] at h1
      have h2 := repeatAppend24Exp_run c P (P + K) r1
      have hadd : c * P + (P + K) = (c + 1) * P + K := by ring
      rw [hadd] at h2
      have hmul : (c + 1 + 1) * P = (c + 1) * P + P := by ring
      exact (h1.seq h2).mono (by omega) (by rw [hmul]; omega)

/-- Doubling routine doubling unary register `2` via scratch register `3`. -/
def doubleR2ExpProg : RProg 6 :=
  .seq (.copyTo ir2 ir3) (.seq (.appendTo ir3 ir2) (.clear ir3))

/-- Exponentiating unary register `2` by `2 ^ |r4|`. -/
theorem whilePop_doubleR2Exp_run :
    ∀ (e a : Nat) (r1 : Word),
      RRun (.whilePop ir4 doubleR2ExpProg doubleR2ExpProg)
        (setR6 [] r1 (List.replicate a false) [] (List.replicate e false) [])
        (setR6 [] r1 (List.replicate (a * 2 ^ e) false) [] [] [])
        (4 * e + 1)
        (r1.length + e + 3 * (a * 2 ^ e))
  | 0, a, r1 => by
      simp only [Nat.pow_zero, Nat.mul_one, List.replicate_zero]
      exact (RRun.whileNil (setR6_4 [] r1 (List.replicate a false) [] [] [])).mono le_rfl
        (by simp [rtotalLen_setR6]; omega)
  | e + 1, a, r1 => by
      have hbody1 : RRun (.copyTo ir2 ir3)
          (setR6 [] r1 (List.replicate a false) [] (List.replicate e false) [])
          (setR6 [] r1 (List.replicate a false) (List.replicate a false) (List.replicate e false) [])
          1 (r1.length + 2 * a + e) := by
        have h := RRun.copyTo ir2_ne_ir3 (setR6 [] r1 (List.replicate a false) [] (List.replicate e false) [])
        rw [setR6_2, supd_setR6_3, rtotalLen_setR6] at h
        simp only [List.length_nil, List.length_replicate] at h
        exact h.mono le_rfl (by omega)
      have hbody2 : RRun (.appendTo ir3 ir2)
          (setR6 [] r1 (List.replicate a false) (List.replicate a false) (List.replicate e false) [])
          (setR6 [] r1 (List.replicate (2 * a) false) (List.replicate a false) (List.replicate e false) [])
          1 (r1.length + 3 * a + e) := by
        have h := RRun.appendTo ir3_ne_ir2
          (setR6 [] r1 (List.replicate a false) (List.replicate a false) (List.replicate e false) [])
        rw [setR6_3, setR6_2, supd_setR6_2, ← List.replicate_add,
          show a + a = 2 * a by omega, rtotalLen_setR6] at h
        simp only [List.length_nil, List.length_replicate] at h
        exact h.mono le_rfl (by omega)
      have hbody3 : RRun (.clear ir3)
          (setR6 [] r1 (List.replicate (2 * a) false) (List.replicate a false) (List.replicate e false) [])
          (setR6 [] r1 (List.replicate (2 * a) false) [] (List.replicate e false) [])
          1 (r1.length + 3 * a + e) := by
        have h := RRun.clear ir3
          (setR6 [] r1 (List.replicate (2 * a) false) (List.replicate a false) (List.replicate e false) [])
        rw [supd_setR6_3, rtotalLen_setR6] at h
        simp only [List.length_nil, List.length_replicate] at h
        exact h.mono le_rfl (by omega)
      have hbody : RRun (if false then doubleR2ExpProg else doubleR2ExpProg)
          (supd (setR6 [] r1 (List.replicate a false) [] (List.replicate (e + 1) false) []) ir4
            (List.replicate e false))
          (setR6 [] r1 (List.replicate (2 * a) false) [] (List.replicate e false) [])
          3 (r1.length + 3 * a + e) := by
        rw [supd_setR6_4]
        exact (hbody1.seq (hbody2.seq hbody3)).mono le_rfl (max_le (by omega) (max_le (by omega) (by omega)))
      have hrest := whilePop_doubleR2Exp_run e (2 * a) r1
      have hpow : (2 * a) * 2 ^ e = a * 2 ^ (e + 1) := by rw [Nat.pow_succ']; ring
      rw [hpow] at hrest
      have hw := RRun.whileCons (setR6_4 [] r1 (List.replicate a false) [] (List.replicate (e + 1) false) [])
        hbody hrest
      have hle : 3 * a ≤ 3 * (a * 2 ^ (e + 1)) := by
        have hpos : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
        have : a ≤ a * 2 ^ (e + 1) := Nat.le_mul_of_pos_right a hpos
        omega
      refine hw.mono (by omega) ?_
      rw [rtotalLen_setR6]
      simp only [List.length_nil, List.length_replicate]
      exact max_le (by omega) (max_le (by omega) (by omega))

private def encSym4WordExpProg : RProg 6 :=
  .whilePop ir1 (.seq (.pushBit ir0 true) (.pushBit ir0 false))
    (.seq (.pushBit ir0 false) (.pushBit ir0 true))

private theorem encSym4WordExp_run :
    ∀ (w r0 : Word),
      RRun encSym4WordExpProg
        (setR6 r0 w [] [] [] [])
        (setR6 (w.reverse.flatMap (fun b => if b then [true, false] else [false, true]) ++ r0)
          [] [] [] [] [])
        (3 * w.length + 1)
        (r0.length + 2 * w.length)
  | [], r0 => by
      exact (RRun.whileNil (setR6_1 r0 [] [] [] [] [])).mono le_rfl (by simp [rtotalLen_setR6])
  | b :: bs, r0 => by
    have h1 := RRun.pushBit ir0 (if b then false else true) (setR6 r0 bs [] [] [] [])
    rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h1
    have h2 := RRun.pushBit ir0 (if b then true else false) (setR6 ((if b then false else true) :: r0) bs [] [] [] [])
    rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h2
    simp only [List.length_nil, List.length_cons] at h1 h2
    have hbody : RRun (if b then (.seq (.pushBit ir0 false) (.pushBit ir0 true))
          else (.seq (.pushBit ir0 true) (.pushBit ir0 false)))
        (supd (setR6 r0 (b :: bs) [] [] [] []) ir1 bs)
        (setR6 ((if b then [true, false] else [false, true]) ++ r0) bs [] [] [] [])
        2 (r0.length + bs.length + 2) := by
      rw [supd_setR6_1]; cases b <;> exact (h1.seq h2).mono le_rfl (by omega)
    have hrest := encSym4WordExp_run bs ((if b then [true, false] else [false, true]) ++ r0)
    have hw := RRun.whileCons (setR6_1 r0 (b :: bs) [] [] [] []) hbody hrest
    have happ : bs.reverse.flatMap (fun x => if x then [true, false] else [false, true]) ++
          ((if b then [true, false] else [false, true]) ++ r0) =
        (b :: bs).reverse.flatMap (fun x => if x then [true, false] else [false, true]) ++ r0 := by
      simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
    rw [happ] at hw
    have hl : ((if b then [true, false] else [false, true]) ++ r0).length = r0.length + 2 := by cases b <;> simp
    rw [rtotalLen_setR6, hl] at hw; simp only [List.length_nil, List.length_cons] at hw ⊢
    exact hw.mono (by omega) (by omega)

private def arenaExpTail4Prog (k : Nat) : RProg 6 :=
  .seq (.pushBit ir0 true) <|
  .seq (.pushBit ir0 true) <|
  .seq (.appendTo ir4 ir0) <|
  .seq (.clear ir4) <|
  .seq (pushConstR ir0 (List.replicate (2 * (k + 1)) true)) <|
  .seq encSym4WordExpProg <|
    pushConstR ir0 [false, false, true, true]

private def arenaExpTail3Prog (k cM : Nat) : RProg 6 :=
  .seq (repeatSeqR cM (.appendTo ir2 ir4)) <|
  .seq (.clear ir2) <|
  .seq (.pushBit ir4 false) <|
  .seq (.copyTo ir4 ir2) <|
  .seq (.appendTo ir2 ir4) <|
  .seq (.clear ir2) <|
    arenaExpTail4Prog k

private def arenaExpTail2ExpProg (k cM kM : Nat) : RProg 6 :=
  .seq (repeatSeqR kM (.appendTo ir2 ir4)) <|
  .seq (.clear ir2) <|
  .seq (.pushBit ir2 false) <|
  .seq (.whilePop ir4 doubleR2ExpProg doubleR2ExpProg) <|
    arenaExpTail3Prog k cM

private def arenaExpTail2Prog (k cM kM dM : Nat) : RProg 6 :=
  .seq (.pushBit ir2 false) <|
  .seq (repeatSeqR dM mulUnaryExpStepProg) <|
  .seq (.clear ir3) <|
    arenaExpTail2ExpProg k cM kM

private def arenaExpInitRProg (k cM kM dM : Nat) : RProg 6 :=
  .seq initLenRevExpProg (arenaExpTail2Prog k cM kM dM)

private theorem encWordSym4Exp_bits_len :
    ∀ w : Word, (w.flatMap (fun b => if b then [true, false] else [false, true])).length = 2 * w.length
  | [] => rfl
  | b :: bs => by
      have ih := encWordSym4Exp_bits_len bs
      cases b <;>
        (simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
           Bool.false_eq_true, ↓reduceIte]; rw [ih]; omega)

private theorem arenaExpInitRProg_run (k cM kM dM : Nat) (x : Word) :
    let P := (x.length + 1) ^ dM
    let E := 2 ^ (kM * P)
    let T := (4 * dM + 4 * kM + 1) * P + cM + 6 * x.length + 2 * k + kM + 29
    let M := 2 * x.length + (4 * cM + 4) * E + (kM + 2) * P + 2 * k + 12
    RRun (arenaExpInitRProg k cM kM dM) (initRState 5 x)
      (setR6 (arenaExpInitBits k cM kM dM x) [] [] [] [] []) T M := by
  intro P E T M
  let N := x.length + 1
  let B := cM * E + 1
  have hN : 1 ≤ N := Nat.succ_pos _
  have hP : 1 ≤ P := Nat.pow_pos hN
  have hE : 1 ≤ E := Nat.one_le_two_pow
  rw [initRState5_eq]
  have h1a := whilePop_revLenExp_run x [] []
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at h1a
  have h1b := RRun.pushBit ir3 false (setR6 [] x.reverse [] (List.replicate x.length false) [] [])
  rw [setR6_3, supd_setR6_3, rtotalLen_setR6, List.length_nil, List.length_reverse,
    List.length_replicate, ← List.replicate_succ] at h1b
  have h1 : RRun initLenRevExpProg (setR6 x [] [] [] [] [])
      (setR6 [] x.reverse [] (List.replicate N false) [] [])
      (3 * x.length + 2) (2 * x.length + 1) := (h1a.seq h1b).mono le_rfl (by omega)
  have h2a := RRun.pushBit ir2 false (setR6 [] x.reverse [] (List.replicate N false) [] [])
  rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at h2a
  have h2b := repeatMulUnaryExp_run dM 1 N hN x.reverse
  have h2c := RRun.clear ir3 (setR6 [] x.reverse (List.replicate P false) (List.replicate N false) [] [])
  rw [supd_setR6_3, rtotalLen_setR6] at h2c
  have h2da := repeatAppend24Exp_run kM P 0 x.reverse
  have h2db := RRun.clear ir2 (setR6 [] x.reverse (List.replicate P false) [] (List.replicate (kM * P) false) [])
  rw [supd_setR6_2, rtotalLen_setR6] at h2db
  have h2dc := RRun.pushBit ir2 false (setR6 [] x.reverse [] [] (List.replicate (kM * P) false) [])
  rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at h2dc
  have h2dd := whilePop_doubleR2Exp_run (kM * P) 1 x.reverse
  have h3a := repeatAppend24Exp_run cM E 0 x.reverse
  have h3b := RRun.clear ir2 (setR6 [] x.reverse (List.replicate E false) [] (List.replicate (cM * E) false) [])
  rw [supd_setR6_2, rtotalLen_setR6] at h3b
  have h3c := RRun.pushBit ir4 false (setR6 [] x.reverse [] [] (List.replicate (cM * E) false) [])
  rw [setR6_4, supd_setR6_4, rtotalLen_setR6, ← List.replicate_succ] at h3c
  have h3d := RRun.copyTo ir4_ne_ir2 (setR6 [] x.reverse [] [] (List.replicate B false) [])
  rw [setR6_4, supd_setR6_2, rtotalLen_setR6] at h3d
  have h3e := RRun.appendTo ir2_ne_ir4 (setR6 [] x.reverse (List.replicate B false) [] (List.replicate B false) [])
  rw [setR6_2, setR6_4, supd_setR6_4, ← List.replicate_add, rtotalLen_setR6] at h3e
  have h3f := RRun.clear ir2 (setR6 [] x.reverse (List.replicate B false) [] (List.replicate (B + B) false) [])
  rw [supd_setR6_2, rtotalLen_setR6] at h3f
  have h4a := RRun.pushBit ir0 true (setR6 [] x.reverse [] [] (List.replicate (B + B) false) [])
  rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h4a
  have h4b := RRun.pushBit ir0 true (setR6 [true] x.reverse [] [] (List.replicate (B + B) false) [])
  rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h4b
  have h4c := RRun.appendTo ir4_ne_ir0 (setR6 [true, true] x.reverse [] [] (List.replicate (B + B) false) [])
  rw [setR6_4, setR6_0, supd_setR6_0, rtotalLen_setR6] at h4c
  let s_after_4d := List.replicate (B + B) false ++ [true, true]
  have h4d := RRun.clear ir4 (setR6 s_after_4d x.reverse [] [] (List.replicate (B + B) false) [])
  rw [supd_setR6_4, rtotalLen_setR6] at h4d
  have h4e := pushConstR_run ir0 (List.replicate (2 * (k + 1)) true) (setR6 s_after_4d x.reverse [] [] [] [])
  rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h4e
  simp only [List.length_nil, List.length_cons, List.length_reverse,
    List.length_replicate, Nat.add_zero] at h2a h2c h2db h2dc h3b h3c h3d h3e h3f h4a h4b h4c h4d
  simp only [List.length_reverse, Nat.one_mul, Nat.add_zero, show N ^ dM = P from rfl,
    show 1 * 2 ^ (kM * P) = E from Nat.one_mul E] at h2b h2da h2dd h3a
  simp only [List.length_nil, List.length_replicate, List.length_reverse] at h4e h4d
  have hs4d : s_after_4d.length = B + B + 2 := by
    simp only [s_after_4d, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  have hcM1 : (cM + 1) * E = cM * E + E := by ring
  have hkM1 : (kM + 1) * P = kM * P + P := by ring
  have hB_eq : B = cM * E + 1 := rfl
  let s_after_4e := List.replicate (2 * (k + 1)) true ++ s_after_4d
  have h4f := encSym4WordExp_run x.reverse s_after_4e
  rw [List.reverse_reverse, List.length_reverse] at h4f
  have hs4e_len : s_after_4e.length = 2 * (k + 1) + (B + B) + 2 := by
    simp only [s_after_4e, s_after_4d, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  rw [hs4e_len] at h4f
  have h4g := pushConstR_run ir0 [false, false, true, true]
    (setR6 (x.flatMap (fun b => if b then [true, false] else [false, true]) ++ s_after_4e) [] [] [] [] [])
  rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h4g
  have hfm_len := encWordSym4Exp_bits_len x
  simp only [List.length_nil, List.length_append, List.length_cons, hfm_len, hs4e_len] at h4g
  have hfin_eq : [false, false, true, true] ++
      (x.flatMap (fun b => if b then [true, false] else [false, true]) ++ s_after_4e) =
      arenaExpInitBits k cM kM dM x := by
    simp only [arenaExpInitBits, arenaExpTailBits, s_after_4e, s_after_4d, B,
      show cM * E + 1 + (cM * E + 1) = 2 * (cM * 2 ^ (kM * (x.length + 1) ^ dM) + 1) by dsimp only [E, P]; omega,
      List.append_assoc]
  rw [hfin_eq] at h4g
  have h4Q : 4 * cM * E = 4 * (cM * E) := by ring
  have h4 : RRun (arenaExpTail4Prog k) (setR6 [] x.reverse [] [] (List.replicate (B + B) false) [])
      (setR6 (arenaExpInitBits k cM kM dM x) [] [] [] [] [])
      (3 * x.length + 2 * k + 11) (2 * x.length + 4 * cM * E + 2 * k + 10) := by
    refine (h4a.seq (h4b.seq (h4c.seq (h4d.seq (h4e.seq (h4f.seq h4g)))))).mono (by omega) ?_
    rw [h4Q]; simp only [hB_eq, hs4d, Nat.max_le]; omega
  have h34 : RRun (arenaExpTail3Prog k cM) (setR6 [] x.reverse (List.replicate E false) [] [] [])
      (setR6 (arenaExpInitBits k cM kM dM x) [] [] [] [] [])
      (cM + 3 * x.length + 2 * k + 16) (2 * x.length + 4 * cM * E + E + 2 * k + 10) := by
    rw [hcM1] at h3a; rw [h4Q] at h4 ⊢; dsimp only [B] at h3d h3e h3f
    refine (h3a.seq (h3b.seq (h3c.seq (h3d.seq (h3e.seq (h3f.seq h4)))))).mono (by omega) ?_
    simp only [Nat.max_le]; omega
  have h2d34 : RRun (arenaExpTail2ExpProg k cM kM) (setR6 [] x.reverse (List.replicate P false) [] [] [])
      (setR6 (arenaExpInitBits k cM kM dM x) [] [] [] [] [])
      (4 * (kM * P) + kM + cM + 3 * x.length + 2 * k + 19)
      (2 * x.length + (4 * cM + 4) * E + (kM + 1) * P + 2 * k + 12) := by
    rw [hkM1] at h2da
    have hkMP : kM * P ≤ E := nat_le_two_pow_local (kM * P)
    have h4E : (4 * cM + 4) * E = 4 * cM * E + 4 * E := by ring
    refine (h2da.seq (h2db.seq (h2dc.seq (h2dd.seq h34)))).mono (by omega) ?_
    rw [h4E, hkM1]; simp only [Nat.max_le]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have h234 : RRun (arenaExpTail2Prog k cM kM dM) (setR6 [] x.reverse [] (List.replicate N false) [] [])
      (setR6 (arenaExpInitBits k cM kM dM x) [] [] [] [] [])
      (2 * dM * P + 2 * dM + 4 * kM * P + kM + cM + 3 * x.length + 2 * k + 21)
      (2 * x.length + (4 * cM + 4) * E + (kM + 2) * P + 2 * k + 12) := by
    dsimp only [N] at h2a h2b h2c
    have hkM2 : (kM + 2) * P = (kM + 1) * P + P := by ring
    have hkMp : 4 * (kM * P) = 4 * kM * P := by ring
    refine (h2a.seq (h2b.seq (h2c.seq h2d34))).mono (by omega) ?_
    rw [hkM2]; simp only [Nat.max_le]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have h2dm : 2 * dM ≤ 2 * dM * P := Nat.le_mul_of_pos_right _ hP
  have h4dM : 4 * dM * P = 2 * (2 * dM * P) := by ring
  have hmulT : (4 * dM + 4 * kM + 1) * P = 4 * dM * P + 4 * kM * P + P := by ring
  refine (h1.seq h234).mono ?_ ?_
  · dsimp only [T]; rw [hmulT, h4dM]; omega
  · simp only [Nat.max_le]; refine ⟨?_, ?_⟩ <;> omega

private theorem arenaExpInitRProg_exp_run (k cM kM dM : Nat) (x : Word) :
    let Q := (x.length + 1) ^ (dM + 1)
    let E₁ := 2 ^ ((kM + 1) * Q)
    let C_t := 4 * dM + 4 * kM + cM + 2 * k + kM + 36
    let C_m := 4 * cM + kM + 2 * k + 20
    RRun (arenaExpInitRProg k cM kM dM) (initRState 5 x)
      (setR6 (arenaExpInitBits k cM kM dM x) [] [] [] [] []) (C_t * E₁) (C_m * E₁) := by
  intro Q E₁ C_t C_m
  have h := arenaExpInitRProg_run k cM kM dM x
  have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hQ_pos : 1 ≤ Q := Nat.pow_pos hn
  have hP_le : (x.length + 1) ^ dM ≤ Q := by
    dsimp only [Q]; rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hn
  have hx_le : x.length + 1 ≤ Q := Nat.le_self_pow (Nat.succ_ne_zero dM) _
  have hQ_E : Q ≤ E₁ := by
    have h1 := nat_le_two_pow_local Q
    have h2 : Q ≤ (kM + 1) * Q := Nat.le_mul_of_pos_left Q (Nat.succ_pos kM)
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
  have hP_E : (x.length + 1) ^ dM ≤ E₁ := le_trans hP_le hQ_E
  have hx_E : x.length + 1 ≤ E₁ := le_trans hx_le hQ_E
  have hE_E : 2 ^ (kM * (x.length + 1) ^ dM) ≤ E₁ :=
    Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul (Nat.le_succ kM) hP_le)
  have h1_E : 1 ≤ E₁ := Nat.one_le_two_pow
  refine h.mono ?_ ?_
  · have hm1 : (4 * dM + 4 * kM + 1) * (x.length + 1) ^ dM ≤ (4 * dM + 4 * kM + 1) * E₁ :=
      Nat.mul_le_mul_left _ hP_E
    have hmul : C_t * E₁ =
        (4 * dM + 4 * kM + 1) * E₁ + (cM + 6 + 2 * k + kM + 29) * E₁ := by
      dsimp only [C_t]; ring
    have htail : cM + 6 * x.length + 2 * k + kM + 29 ≤ (cM + 6 + 2 * k + kM + 29) * E₁ := by
      have hx6 : 6 * x.length ≤ 6 * E₁ := by omega
      have hrest : (cM + 2 * k + kM + 29) ≤ (cM + 2 * k + kM + 29) * E₁ :=
        Nat.le_mul_of_pos_right _ h1_E
      have hmul2 : (cM + 6 + 2 * k + kM + 29) * E₁ =
          6 * E₁ + (cM + 2 * k + kM + 29) * E₁ := by ring
      omega
    omega
  · have hm1 : (4 * cM + 4) * 2 ^ (kM * (x.length + 1) ^ dM) ≤ (4 * cM + 4) * E₁ :=
      Nat.mul_le_mul_left _ hE_E
    have hm2 : (kM + 2) * (x.length + 1) ^ dM ≤ (kM + 2) * E₁ :=
      Nat.mul_le_mul_left _ hP_E
    have hx2 : 2 * x.length ≤ 2 * E₁ := by omega
    have hk12 : 2 * k + 12 ≤ (2 * k + 12) * E₁ := Nat.le_mul_of_pos_right _ h1_E
    have hmul : C_m * E₁ =
        2 * E₁ + (4 * cM + 4) * E₁ + (kM + 2) * E₁ + (2 * k + 12) * E₁ := by
      dsimp only [C_m]; ring
    omega

private def liftR6 {n : Nat} (s : RState n) : SState (n + 4) :=
  fun i => if h : i.val < n then s ⟨i.val, h⟩ else []

private theorem liftR6_setR6_stoList (w : Word) :
    stoList (liftR6 (setR6 w [] [] [] [] [])) = w :: List.replicate 9 [] := rfl

private theorem stoList_initSState_core (k : Nat) (x : Word) :
    stoList (initSState k x) = x :: List.replicate k [] := by
  apply List.ext_getElem (by simp [stoList])
  intro i _ _
  simp only [stoList, List.getElem_map, List.getElem_finRange, initSState]
  cases i with | zero => rfl | succ _ => simp

private theorem warena_replicate_nil_core : ∀ n : Nat, warena (List.replicate n []) = blanks n
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, warena, wslot, blanks, warena_replicate_nil_core n]

private theorem flatMap_encSym4_map_symOfBit :
    ∀ w : Word, (w.map symOfBit).flatMap encSym4 =
      (w.flatMap (fun b => if b then [true, false] else [false, true])).map some
  | [] => rfl
  | b :: bs => by
      have ih := flatMap_encSym4_map_symOfBit bs
      cases b <;> simp only [List.map_cons, List.flatMap_cons, symOfBit, symZero, symOne,
        encSym4, sym4Bits, List.cons_append, List.nil_append, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;>
        exact congrArg (·) (by rw [ih])

private theorem flatMap_encSlot4_replicate_nil :
    ∀ n : Nat, (List.replicate n ([] : Word)).flatMap encSlot4 = List.replicate n symSep
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, List.flatMap_cons, encSlot4, List.map_nil, List.nil_append,
        List.singleton_append, flatMap_encSlot4_replicate_nil n]

private theorem flatMap_encSym4_replicate_sep :
    ∀ n : Nat, (List.replicate n symSep).flatMap encSym4 = (List.replicate (2 * n) true).map some
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, List.flatMap_cons, flatMap_encSym4_replicate_sep n,
        show 2 * (n + 1) = 2 + 2 * n by omega, List.replicate_add, List.map_append]
      rfl

private theorem encSym4_arenaExpTape_eq (k cM kM dM nl nr : Nat) (x : Word) :
    let Cap := cM * 2 ^ (kM * (x.length + 1) ^ dM) + x.length
    bmTapeOfCell (blanks nl) (blanks nr) (arenaTape Cap (initSState k x)) =
      ([some false, some false] ++ blanks nl, some true,
        some true :: ((arenaExpTailBits k cM kM dM x).map some ++ blanks nr)) := by
  intro Cap
  have hcap_diff : Cap - totalLen (initSState k x) + 1 =
      cM * 2 ^ (kM * (x.length + 1) ^ dM) + 1 := by
    have htot : totalLen (initSState k x) = x.length := by
      unfold totalLen
      rw [stoList_initSState_core]
      simp [List.sum_replicate]
    omega
  have henc_blank : ∀ n : Nat, (List.replicate n symBlank).flatMap encSym4 =
      (List.replicate (2 * n) false).map some := fun n => by
    induction n with
    | zero => rfl
    | succ n' ih =>
        rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (n' + 1) = 2 + 2 * n' by omega,
          List.replicate_add, List.map_append]
        rfl
  have hflat : (encSlots4 (initSState k x) ++
      List.replicate (Cap - totalLen (initSState k x) + 1) symBlank ++ [symSep]).flatMap encSym4 =
      (arenaExpTailBits k cM kM dM x).map some := by
    unfold encSlots4 arenaExpTailBits
    rw [hcap_diff, stoList_initSState_core, List.flatMap_cons, flatMap_encSlot4_replicate_nil, encSlot4]
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rw [flatMap_encSym4_map_symOfBit]
    have hsep1 : encSym4 symSep ++ (List.replicate k symSep).flatMap encSym4 =
        (List.replicate (2 * (k + 1)) true).map some := by
      have heq : encSym4 symSep ++ (List.replicate k symSep).flatMap encSym4 =
          (List.replicate (k + 1) symSep).flatMap encSym4 := by
        rw [List.replicate_succ, List.flatMap_cons]
      exact heq.trans (flatMap_encSym4_replicate_sep (k + 1))
    rw [← List.append_assoc (encSym4 symSep), hsep1, henc_blank]
    simp [encSym4, symSep, sym4Bits]
  unfold bmTapeOfCell arenaTape
  rw [hflat]
  rfl

private theorem initSState_pad_tape_congr (x : Word) :
    BinaryMachine.toConfig (0, rView (blanks 0) (warena (stoList (initSState 9 x)) ++ blanks 1)) =
      BinaryMachine.toConfig (BinaryMachine.initial x) := by
  rw [stoList_initSState_core, warena, wslot, warena_replicate_nil_core, List.append_assoc,
    List.append_assoc,
    show [none] ++ (blanks 9 ++ blanks 1) = List.replicate 11 none by
      simp only [blanks, List.singleton_append, ← List.replicate_add, ← List.replicate_succ]]
  cases x with
  | nil =>
      rw [show ([].map some ++ List.replicate 11 none : List BinaryMachine.Symbol) =
          none :: List.replicate 10 none by simp [List.replicate_succ]]
      simpa [rView, blanks, BinaryMachine.initial] using BinaryTapeCongruence.padding _ [] [] none 0 10
  | cons b xs =>
      simpa [rView, blanks, BinaryMachine.initial] using
        BinaryTapeCongruence.padding _ [] (xs.map some) (some b) 0 11

private theorem listBlank_eq_append_blanks_last
    (pre' : List BinaryMachine.Symbol) (b : Bool) (m : Nat)
    (ys : List BinaryMachine.Symbol)
    (h : Turing.ListBlank.mk ys = Turing.ListBlank.mk (pre' ++ [some b] ++ List.replicate m none)) :
    ∃ d : Nat, ys = pre' ++ [some b] ++ List.replicate d none := by
  have hrel : Turing.BlankRel ys (pre' ++ [some b] ++ List.replicate m none) := Quotient.exact h
  rcases hrel with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk' : pre' ++ [some b] ++ List.replicate m none = ys ++ List.replicate k none := hk
    have hkm : k ≤ m := by
      by_contra hlt
      have hm_lt : m < k := Nat.lt_of_not_le hlt
      have hlen := congrArg List.length hk'
      simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
      have hle_pre : ys.length ≤ pre'.length := by omega
      have hk1 := congrArg (fun l => l[pre'.length]?) hk'
      let lhs := pre' ++ [some b] ++ List.replicate m none
      let rhs := ys ++ List.replicate k none
      have hlhs : lhs[pre'.length]? = some (some b) := by
        dsimp only [lhs]
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hrhs : rhs[pre'.length]? = some none := by
        dsimp only [rhs]
        rw [List.getElem?_append_right hle_pre, List.getElem?_replicate]
        have hsub : pre'.length - ys.length < k := by omega
        simp [hsub]
      rw [hlhs, hrhs] at hk1
      cases hk1
    refine ⟨m - k, ?_⟩
    have hlen := congrArg List.length hk'
    simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
    have hys_len : ys.length = pre'.length + 1 + (m - k) := by omega
    have htake := congrArg (List.take ys.length) hk'
    rw [List.take_left] at htake
    have hsub : pre' ++ [some b] ++ List.replicate m none =
        (pre' ++ [some b] ++ List.replicate (m - k) none) ++ List.replicate k none := by
      rw [List.append_assoc (pre' ++ [some b]), ← List.replicate_add, show m - k + k = m by omega]
    have hlen_l : (pre' ++ [some b] ++ List.replicate (m - k) none).length = ys.length := by
      simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
    rw [hsub, ← hlen_l, List.take_left] at htake
    exact htake.symm
  · refine ⟨m + k, ?_⟩
    have hk' : ys = (pre' ++ [some b] ++ List.replicate m none) ++ List.replicate k none := hk
    simp only [hk', List.append_assoc, List.replicate_add]

private theorem cellTape_of_toConfig_eq
    {q_d : Nat} {padL_d padR_d : List BinaryMachine.Symbol}
    {t : CellTape} (hpadL : padL_d = List.replicate padL_d.length none)
    (hpadR : padR_d = List.replicate padR_d.length none)
    (hpreL : ∃ l0 ls, t.leftRev = ls ++ [l0])
    (hpreR : ∃ r0 rs, t.right = rs ++ [r0])
    {c : BinaryMachine.Config}
    (hcfg : BinaryMachine.toConfig c =
      BinaryMachine.toConfig (q_d, bmTapeOfCell padL_d padR_d t)) :
    ∃ nl nr : Nat, c = (q_d, bmTapeOfCell (blanks nl) (blanks nr) t) := by
  have hq : c.1 = q_d := congrArg Turing.TM0.Cfg.q hcfg
  have hhd : c.2.2.1 = some (sym4Bits t.head).1 := congrArg (fun z => z.Tape.head) hcfg
  have hl_mk : Turing.ListBlank.mk c.2.1 =
      Turing.ListBlank.mk (t.leftRev.flatMap encSym4Rev ++ padL_d) :=
    congrArg (fun z => z.Tape.left) hcfg
  have hr_mk : Turing.ListBlank.mk c.2.2.2 =
      Turing.ListBlank.mk (some (sym4Bits t.head).2 :: (t.right.flatMap encSym4 ++ padR_d)) :=
    congrArg (fun z => z.Tape.right) hcfg
  rcases hpreL with ⟨l0, ls, hl⟩
  have hl_eq : t.leftRev.flatMap encSym4Rev ++ padL_d =
      (ls.flatMap encSym4Rev ++ [some (sym4Bits l0).2]) ++
        [some (sym4Bits l0).1] ++ List.replicate padL_d.length none := by
    rw [hl, List.flatMap_append, List.flatMap_singleton, encSym4Rev, ← hpadL]
    simp [List.append_assoc]
  rw [hl_eq] at hl_mk
  obtain ⟨nl, hnl⟩ := listBlank_eq_append_blanks_last _ _ _ c.2.1 hl_mk
  have hnl' : c.2.1 = t.leftRev.flatMap encSym4Rev ++ blanks nl := by
    rw [hnl, hl, List.flatMap_append, List.flatMap_singleton, encSym4Rev]
    simp [blanks, List.append_assoc]
  rcases hpreR with ⟨r0, rs, hr⟩
  have hr_eq : some (sym4Bits t.head).2 :: (t.right.flatMap encSym4 ++ padR_d) =
      (some (sym4Bits t.head).2 :: (rs.flatMap encSym4 ++ [some (sym4Bits r0).1])) ++
        [some (sym4Bits r0).2] ++ List.replicate padR_d.length none := by
    rw [hr, List.flatMap_append, List.flatMap_singleton, encSym4, ← hpadR]
    simp [List.append_assoc]
  rw [hr_eq] at hr_mk
  obtain ⟨nr, hnr⟩ := listBlank_eq_append_blanks_last _ _ _ c.2.2.2 hr_mk
  have hnr' : c.2.2.2 = some (sym4Bits t.head).2 :: (t.right.flatMap encSym4 ++ blanks nr) := by
    rw [hnr, hr, List.flatMap_append, List.flatMap_singleton, encSym4]
    simp [blanks, List.append_assoc]
  refine ⟨nl, nr, ?_⟩
  rcases c with ⟨cq, ⟨cl, ch, cr⟩⟩
  dsimp only at hq hhd hnl' hnr'
  subst hq; subst hhd; rw [hnl', hnr']; rfl

private theorem bmExpSpaceWitness_of_setup_core {k : Nat} {L : Word → Bool} (P : SProg (k + 1))
    (cM kM dM timeC : Nat) (Psetup : SProg 10)
    (hsetup : ∀ x : Word,
      let E₁ := 2 ^ ((kM + 1) * (x.length + 1) ^ (dM + 1))
      ∃ tr mr,
        tr ≤ (4 * dM + 4 * kM + cM + 2 * k + kM + 36) * E₁ ∧
        mr ≤ (4 * cM + kM + 2 * k + 20) * E₁ ∧
        ∃ ts ms, ts ≤ 16 * tr * (mr + 1) ∧ ms ≤ 4 * mr + 6 ∧
        SRuns Psetup (initSState 9 x) ts ms
          (liftR6 (setR6 (arenaExpInitBits k cM kM dM x) [] [] [] [] [])))
    (hspec : ∀ x : Word, ∃ t m s',
      t ≤ 2 ^ (timeC * (cM * 2 ^ (kM * (x.length + 1) ^ dM) + x.length + 1)) ∧
      m ≤ cM * 2 ^ (kM * (x.length + 1) ^ dM) ∧
      SRuns P (initSState k x) t m s' ∧
      (s' ⟨0, Nat.succ_pos k⟩).head?.getD false = L x) :
    InBM_EXPSPACE L := by
  let Bsetup : Block 1 := (compileSProg Psetup).seq ((Block.atom 2).seq (Block.atom 2))
  let Bcell : CellBlock 0 := wrapDeciderCell (compileSProgCell P)
  let cellRows := Bcell.rows 0 Fin.elim0
  have hcell_pos : 0 < cellRows.length := by
    rw [Bcell.rows_len]
    change 0 < (compileSProgCell P).len + (1 + 1)
    omega
  let Mcell := cellTMOfRows cellRows hcell_pos
  let prog := Bsetup.rows 0 (fun _ => Bsetup.len) ++ compileCellTMRows Mcell Bsetup.len
  let C_t := 4 * dM + 4 * kM + cM + 2 * k + kM + 36
  let C_m := 4 * cM + kM + 2 * k + 20
  let C_s := 16 * C_t * (C_m + 1)
  let C_m1 := 4 * C_m + 17
  let B_s := 16 * C_s * C_m1 + cM + k + 10
  let spaceC := 3 * (kM + 1) + B_s
  let spaceD := dM + 1
  refine ⟨⟨prog, spaceC, spaceD, timeC + 7, fun x => ?_⟩⟩
  intro S_wit
  have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  let Q := (x.length + 1) ^ spaceD
  let E₁ := 2 ^ ((kM + 1) * Q)
  have hQ_pos : 1 ≤ Q := Nat.pow_pos hx1
  have hE₁_pos : 1 ≤ E₁ := Nat.one_le_two_pow
  obtain ⟨t₂, m₂, s₂', ht₂, hm₂, hruns₂, hout₂⟩ := hspec x
  obtain ⟨tr, mr, htr, hmr, ts, ms, hts, hms, hsr⟩ := hsetup x
  have hinst_setup : Installed Bsetup prog 0 (fun _ => Bsetup.len) :=
    ⟨by simp [prog, Bsetup.rows_length, compileCellTMRows_len],
     by simp [prog, Bsetup.rows_length, compileCellTMRows_len],
     fun j hj => by rw [Nat.zero_add]; exact List.getElem?_append_left (by rw [Bsetup.rows_length]; exact hj)⟩
  have hinst_cellTM : CellTMInstalled Mcell prog Bsetup.len :=
    ⟨by simp only [prog, List.length_append, Bsetup.rows_length, compileCellTMRows_len, le_refl],
     fun j hj => by rw [List.getElem?_append_right (by rw [Bsetup.rows_length]; exact Nat.le_add_right _ _),
       Bsetup.rows_length, Nat.add_sub_cancel_left]⟩
  have hinst_sp : Installed (compileSProg Psetup) prog 0 (exits1 (compileSProg Psetup).len) := by
    simpa only [entry_of_pos (show 0 < ((Block.atom 2).seq (Block.atom 2)).len from by decide), Nat.zero_add] using
      hinst_setup.seq_left (Or.inl Nat.zero_lt_one)
  have hinst_mv :
      Installed ((Block.atom 2).seq (Block.atom 2)) prog (compileSProg Psetup).len (fun _ => Bsetup.len) := by
    simpa [Nat.zero_add] using hinst_setup.seq_right
  have hinst_mv1 :
      Installed (Block.atom 2) prog (compileSProg Psetup).len (exits1 ((compileSProg Psetup).len + 1)) := by
    simpa only [entry_of_pos (show 0 < (Block.atom 2).len from by decide), show (Block.atom 2).len = 1 from rfl] using
      hinst_mv.seq_left (Or.inl Nat.zero_lt_one)
  have hinst_mv2 : Installed (Block.atom 2) prog ((compileSProg Psetup).len + 1) (fun _ => Bsetup.len) := by
    simpa [Nat.add_assoc] using hinst_mv.seq_right
  obtain ⟨T₁, nl', nr', hT₁, hex_sp⟩ := compileSProg_exec hsr hinst_sp 0 0
  have hent_sp : entry (compileSProg Psetup) 0 (exits1 (compileSProg Psetup).len) = 0 := by
    unfold entry; split_ifs <;> first | assumption | rfl
  rw [hent_sp] at hex_sp
  let E := 2 ^ (kM * (x.length + 1) ^ dM)
  let Cap := cM * E + x.length
  have hmid_warena :
      rView (blanks nl') (warena (stoList (liftR6 (setR6 (arenaExpInitBits k cM kM dM x) [] [] [] [] []))) ++
        blanks (nr' + 1)) =
      (blanks nl', some false,
        some false :: some true :: some true :: ((arenaExpTailBits k cM kM dM x).map some ++ blanks (nr' + 11))) := by
    rw [liftR6_setR6_stoList, warena, wslot, warena_replicate_nil_core, List.append_assoc, List.append_assoc,
      show [none] ++ (blanks 9 ++ blanks (nr' + 1)) = blanks (nr' + 11) by
        unfold blanks; rw [← List.replicate_add, List.singleton_append, ← List.replicate_succ]; congr 1; omega]
    rfl
  rw [hmid_warena] at hex_sp
  have hex_mv1 : Executes (BinaryMachine.step prog)
      ((compileSProg Psetup).len, (blanks nl', some false,
        some false :: some true :: some true :: ((arenaExpTailBits k cM kM dM x).map some ++ blanks (nr' + 11))))
      1 ((compileSProg Psetup).len + 1, (some false :: blanks nl', some false,
        some true :: some true :: ((arenaExpTailBits k cM kM dM x).map some ++ blanks (nr' + 11)))) :=
    Block.atom_exec (op := 2) hinst_mv1 rfl
  have hex_mv2 : Executes (BinaryMachine.step prog)
      ((compileSProg Psetup).len + 1, (some false :: blanks nl', some false,
        some true :: some true :: ((arenaExpTailBits k cM kM dM x).map some ++ blanks (nr' + 11))))
      1 (Bsetup.len, ([some false, some false] ++ blanks nl', some true,
        some true :: ((arenaExpTailBits k cM kM dM x).map some ++ blanks (nr' + 11)))) := by
    have hmv2 := Block.atom_exec (op := 2) hinst_mv2
      (t := (some false :: blanks nl', some false,
        some true :: some true :: ((arenaExpTailBits k cM kM dM x).map some ++ blanks (nr' + 11))))
      (t' := ([some false, some false] ++ blanks nl', some true,
        some true :: ((arenaExpTailBits k cM kM dM x).map some ++ blanks (nr' + 11)))) rfl
    simpa [Bsetup, Block.seq, Nat.add_assoc] using hmv2
  rw [← encSym4_arenaExpTape_eq k cM kM dM nl' (nr' + 11) x] at hex_mv2
  have hex_p1_std : Executes (BinaryMachine.step prog)
      (0, rView (blanks 0) (warena (stoList (initSState 9 x)) ++ blanks 1))
      (T₁ + 2)
      (Bsetup.len, bmTapeOfCell (blanks nl') (blanks (nr' + 11)) (arenaTape Cap (initSState k x))) := by
    simpa [Nat.add_assoc] using execComp (execComp hex_sp hex_mv1) hex_mv2
  obtain ⟨mid, hex_p1, hmid_cfg⟩ := BinaryTapeCongruence.executes prog hex_p1_std
    (initSState_pad_tape_congr x)
  have hbe_p1_raw := boundedExec_of_executes hex_p1
  have hinit_len : (BinaryMachine.initial x).2.1.length + 1 + (BinaryMachine.initial x).2.2.2.length ≤
      x.length + 1 := by
    cases x with
    | nil => decide
    | cons b bs =>
        have hlen_c : (b :: bs).length = bs.length + 1 := rfl
        simp only [BinaryMachine.initial, List.map_cons, List.tail_cons, List.length_nil,
          List.length_map]
        rw [hlen_c]
        omega
  have hT₁_le : T₁ + 2 ≤ (16 * C_s * C_m1 + 2) * E₁ ^ 3 := by
    change tr ≤ C_t * E₁ at htr
    change mr ≤ C_m * E₁ at hmr
    have hm_le : mr + 1 ≤ (C_m + 1) * E₁ := by
      have hmul : (C_m + 1) * E₁ = C_m * E₁ + E₁ := by ring
      omega
    have hts_le : ts ≤ C_s * E₁ ^ 2 := by
      have h1 : 16 * tr * (mr + 1) ≤ 16 * (C_t * E₁) * ((C_m + 1) * E₁) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 htr) hm_le
      have heq : 16 * (C_t * E₁) * ((C_m + 1) * E₁) = C_s * E₁ ^ 2 := by
        dsimp only [C_s]; rw [Nat.pow_two]; ring
      exact le_trans hts (h1.trans_eq heq)
    have hms_le : ms + 11 ≤ C_m1 * E₁ := by
      have hm4 : 4 * mr ≤ 4 * (C_m * E₁) := Nat.mul_le_mul_left 4 hmr
      have h17 : 17 ≤ 17 * E₁ := Nat.le_mul_of_pos_right 17 hE₁_pos
      have hmul : C_m1 * E₁ = 4 * (C_m * E₁) + 17 * E₁ := by dsimp only [C_m1]; ring
      omega
    have hT₁_raw : T₁ ≤ 16 * C_s * C_m1 * E₁ ^ 3 := by
      have h1 : 16 * ts * (ms + 11) ≤ 16 * (C_s * E₁ ^ 2) * (C_m1 * E₁) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 hts_le) hms_le
      have heq : 16 * (C_s * E₁ ^ 2) * (C_m1 * E₁) = 16 * C_s * C_m1 * E₁ ^ 3 := by
        rw [Nat.pow_succ]; ring
      exact le_trans hT₁ (h1.trans_eq heq)
    have hE3 : 1 ≤ E₁ ^ 3 := Nat.pow_pos hE₁_pos
    have h2E3 : 2 ≤ 2 * E₁ ^ 3 := by omega
    have hmul : (16 * C_s * C_m1 + 2) * E₁ ^ 3 = 16 * C_s * C_m1 * E₁ ^ 3 + 2 * E₁ ^ 3 := by ring
    omega
  have hE3_pow : E₁ ^ 3 = 2 ^ (3 * (kM + 1) * Q) := by
    dsimp only [E₁]
    rw [← Nat.pow_mul, show (kM + 1) * Q * 3 = 3 * (kM + 1) * Q by ring]
  have hBs_bound : 16 * C_s * C_m1 + 2 ≤ 2 ^ (B_s * Q) := by
    have h1 : 16 * C_s * C_m1 + 2 ≤ B_s := by dsimp only [B_s]; omega
    have h2 : B_s ≤ 2 ^ B_s := nat_le_two_pow_local B_s
    have h3 : B_s ≤ B_s * Q := Nat.le_mul_of_pos_right B_s hQ_pos
    exact le_trans (le_trans h1 h2) (Nat.pow_le_pow_right (by decide) h3)
  have hT₁_exp : T₁ + 2 ≤ 2 ^ (spaceC * Q) := by
    have hmul := Nat.mul_le_mul hBs_bound hE3_pow.le
    rw [hE3_pow, ← Nat.pow_add,
      show B_s * Q + 3 * (kM + 1) * Q = spaceC * Q by dsimp only [spaceC]; ring] at hmul
    rw [← hE3_pow] at hmul
    exact le_trans hT₁_le hmul
  have hS_p1_le : (BinaryMachine.initial x).2.1.length + 1 + (BinaryMachine.initial x).2.2.2.length +
      (T₁ + 2) ≤ S_wit := by
    dsimp only [S_wit, Q] at hT₁_exp ⊢
    omega
  have hbe_p1 := boundedExec_mono hS_p1_le hbe_p1_raw
  have hpreL : ∃ l0 ls, (arenaTape Cap (initSState k x)).leftRev = ls ++ [l0] :=
    ⟨symBlank, [], rfl⟩
  have hpreR : ∃ r0 rs, (arenaTape Cap (initSState k x)).right = rs ++ [r0] :=
    ⟨symSep, encSlots4 (initSState k x) ++
      List.replicate (Cap - totalLen (initSState k x) + 1) symBlank, rfl⟩
  obtain ⟨nl'', nr'', hmid_eq⟩ := cellTape_of_toConfig_eq
    (by simp [blanks]) (by simp [blanks]) hpreL hpreR hmid_cfg.symm
  have hmid_space : 2 * ((arenaTape Cap (initSState k x)).leftRev.length + 1 +
      (arenaTape Cap (initSState k x)).right.length) +
      (blanks nl'').length + (blanks nr'').length ≤ S_wit := by
    have hs := hbe_p1.2 (T₁ + 2) le_rfl mid hex_p1
    unfold SpaceBounded at hs
    rw [hmid_eq, bmTapeOfCell_len] at hs
    exact hs
  change m₂ ≤ cM * E at hm₂
  obtain ⟨steps_c, hsteps_c, q₁, t_fin, hex_c, hhalt_c⟩ :=
    wrapDeciderCell_exec (Nat.succ_pos k) hruns₂ Cap (by dsimp only [Cap]; omega)
  have hcell_count : (arenaTape Cap (initSState k x)).leftRev.length + 1 +
      (arenaTape Cap (initSState k x)).right.length = Cap + (k + 1) + 4 := by
    refine arenaTape_cell_count Cap (initSState k x) ?_
    have htot : totalLen (initSState k x) = x.length := by
      unfold totalLen; rw [stoList_initSState_core]; simp [List.sum_replicate]
    omega
  have hq0_eq : Bsetup.len + 24 * (cellEntry Bcell 0 Fin.elim0) = Bsetup.len := by
    have hbpos : 0 < Bcell.len := by
      change 0 < (compileSProgCell P).len + (1 + 1); omega
    rw [cellEntry_pos hbpos, Nat.mul_zero, Nat.add_zero]
  obtain ⟨final, bmSteps, hbmSteps, hbe_p2_raw, hhalt_fin⟩ :=
    cellExec_halt_boundedExec hinst_cellTM (blanks nl'') (blanks nr'') hex_c hhalt_c
  rw [hq0_eq, ← hmid_eq] at hbe_p2_raw
  have hbe_p2 := boundedExec_mono hmid_space hbe_p2_raw
  have hbe_all := boundedExec_comp hbe_p1 hbe_p2
  rw [hcell_count] at hmid_space
  have hCap_le_Swit : cM * E + x.length + 1 ≤ S_wit := by
    dsimp only [Cap] at hmid_space
    omega
  have hS_pos : 1 ≤ S_wit := by dsimp only [S_wit]; omega
  have hcell_bound : Cap + (k + 1) + 3 ≤ S_wit := by omega
  have ht₂_le : t₂ ≤ 2 ^ (timeC * S_wit) :=
    le_trans ht₂ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left timeC hCap_le_Swit))
  have hbm_le : T₁ + 2 + bmSteps ≤ 2 ^ ((timeC + 7) * S_wit) := by
    have hSwit_pow : S_wit ≤ 2 ^ S_wit := nat_le_two_pow_local S_wit
    have hmul_pow : 28 * t₂ * S_wit ≤ 2 ^ ((timeC + 6) * S_wit) := by
      have h28 : 28 ≤ 2 ^ 5 := by decide
      have h1 : 28 * S_wit ≤ 2 ^ 5 * 2 ^ S_wit := Nat.mul_le_mul h28 hSwit_pow
      rw [← Nat.pow_add] at h1
      have h5s : 5 + S_wit ≤ 6 * S_wit := by omega
      have h2 : 28 * S_wit ≤ 2 ^ (6 * S_wit) := le_trans h1 (Nat.pow_le_pow_right (by decide) h5s)
      rw [show 28 * t₂ * S_wit = t₂ * (28 * S_wit) by ring]
      have h4 := Nat.mul_le_mul ht₂_le h2
      rw [← Nat.pow_add, show timeC * S_wit + 6 * S_wit = (timeC + 6) * S_wit by ring] at h4
      exact h4
    have hp1_10 : T₁ + 2 + 10 ≤ 2 ^ ((timeC + 6) * S_wit) := by
      have hle_exp : T₁ + 2 + 10 ≤ 16 * S_wit := by
        have : T₁ + 2 ≤ S_wit := by omega
        omega
      have h16 : 16 * S_wit ≤ 2 ^ 4 * 2 ^ S_wit := Nat.mul_le_mul (by decide) hSwit_pow
      rw [← Nat.pow_add] at h16
      have hle2 : 4 + S_wit ≤ (timeC + 6) * S_wit := by
        have : 5 * S_wit ≤ (timeC + 6) * S_wit := Nat.mul_le_mul_right S_wit (by omega)
        omega
      exact le_trans (le_trans hle_exp h16) (Nat.pow_le_pow_right (by decide) hle2)
    have hadd_pows : 2 ^ ((timeC + 6) * S_wit) + 2 ^ ((timeC + 6) * S_wit) ≤
        2 ^ ((timeC + 7) * S_wit) := by
      have heq : 2 ^ ((timeC + 6) * S_wit) + 2 ^ ((timeC + 6) * S_wit) =
          2 ^ ((timeC + 6) * S_wit + 1) := by
        rw [Nat.pow_succ']; ring
      rw [heq]
      exact Nat.pow_le_pow_right (by decide) (by
        have : (timeC + 7) * S_wit = (timeC + 6) * S_wit + S_wit := by ring
        omega)
    have hstep1 : T₁ + 2 + bmSteps ≤ (T₁ + 2 + 10) + 28 * t₂ * S_wit := by
      have hcm : 4 * t₂ * (Cap + (k + 1) + 3) ≤ 4 * t₂ * S_wit :=
        Nat.mul_le_mul_left (4 * t₂) hcell_bound
      have hsteps_c' : steps_c ≤ 4 * t₂ * S_wit + 1 := by
        rw [Nat.succ_eq_add_one] at hsteps_c
        omega
      have hsc := Nat.mul_le_mul_left 7 hsteps_c'
      have h28_mul : 7 * (4 * t₂ * S_wit + 1) = 28 * t₂ * S_wit + 7 := by ring
      omega
    exact le_trans hstep1 (le_trans (Nat.add_le_add hp1_10 hmul_pow) hadd_pows)
  rw [hout₂] at hhalt_fin
  exact ⟨T₁ + 2 + bmSteps, hbm_le, final, hbe_all.1,
    hbe_all.2 _ le_rfl final hbe_all.1, hbe_all.2, hhalt_fin⟩

/-- **Compile Any Exponential-Space Stack Machine `SProg (k + 1)` to `BMExpSpaceWitness`.** -/
theorem bmExpSpaceWitness_of_sprog {k : Nat} {L : Word → Bool} (P : SProg (k + 1))
    (cM kM dM timeC : Nat)
    (hspec : ∀ x : Word, ∃ t m s',
      t ≤ 2 ^ (timeC * (cM * 2 ^ (kM * (x.length + 1) ^ dM) + x.length + 1)) ∧
      m ≤ cM * 2 ^ (kM * (x.length + 1) ^ dM) ∧
      SRuns P (initSState k x) t m s' ∧
      (s' ⟨0, Nat.succ_pos k⟩).head?.getD false = L x) :
    InBM_EXPSPACE L := by
  refine bmExpSpaceWitness_of_setup_core P cM kM dM timeC
    (compileRProg (arenaExpInitRProg k cM kM dM)) (fun x => ?_) hspec
  obtain ⟨tr, mr, htr, hmr, hrr⟩ := arenaExpInitRProg_exp_run k cM kM dM x
  obtain ⟨ts, ms, hts, hms, hsr⟩ := compileRProg_runs hrr
  change SRuns (compileRProg (arenaExpInitRProg k cM kM dM)) (liftR6 (initRState 5 x)) ts ms
    (liftR6 (setR6 (arenaExpInitBits k cM kM dM x) [] [] [] [] [])) at hsr
  have hinit_s : liftR6 (initRState 5 x) = initSState 9 x := by
    funext i; unfold liftR6 initRState initSState
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hn : i.val < 6 <;> simp [h0, hn]
  rw [hinit_s] at hsr
  exact ⟨tr, mr, htr, hmr, ts, ms, hts, hms, hsr⟩

/-- **Compile Any Exponential-Space Register Machine `RProg (n + 1)` to `BMExpSpaceWitness`.** -/
theorem bmExpSpaceWitness_of_rprog {n : Nat} {L : Word → Bool} (P : RProg (n + 1))
    (cM kM dM timeC : Nat)
    (hspec : ∀ x : Word, ∃ t m s',
      t ≤ 2 ^ (timeC * (cM * 2 ^ (kM * (x.length + 1) ^ dM) + x.length + 1)) ∧
      m ≤ cM * 2 ^ (kM * (x.length + 1) ^ dM) ∧
      RRuns P (initRState n x) t m s' ∧
      (s' 0).head?.getD false = L x) :
    InBM_EXPSPACE L := by
  apply bmExpSpaceWitness_of_sprog (k := n + 4) (compileRProg P) (4 * cM + 6) kM dM (timeC + 7)
  intro x
  obtain ⟨t, m, s', ht, hm, hrr, hout⟩ := hspec x
  obtain ⟨T, M, hT, hM, hsr⟩ := compileRProg_runs hrr
  change SRuns (compileRProg P) (liftR6 (initRState n x)) T M (liftR6 s') at hsr
  have hinit : liftR6 (initRState n x) = initSState (n + 4) x := by
    funext i; unfold liftR6 initRState initSState
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hn : i.val < n + 1 <;> simp [h0, hn]
  rw [hinit] at hsr
  have hE : 1 ≤ 2 ^ (kM * (x.length + 1) ^ dM) := Nat.one_le_two_pow
  have hMb : M ≤ (4 * cM + 6) * 2 ^ (kM * (x.length + 1) ^ dM) := by
    have h4 : 4 * m ≤ 4 * (cM * 2 ^ (kM * (x.length + 1) ^ dM)) := Nat.mul_le_mul_left 4 hm
    have h6 : 6 ≤ 6 * 2 ^ (kM * (x.length + 1) ^ dM) := Nat.le_mul_of_pos_right 6 hE
    have hmul : (4 * cM + 6) * 2 ^ (kM * (x.length + 1) ^ dM) =
        4 * (cM * 2 ^ (kM * (x.length + 1) ^ dM)) + 6 * 2 ^ (kM * (x.length + 1) ^ dM) := by ring
    omega
  let S₀ := cM * 2 ^ (kM * (x.length + 1) ^ dM) + x.length + 1
  let S₁ := (4 * cM + 6) * 2 ^ (kM * (x.length + 1) ^ dM) + x.length + 1
  have hS_le : S₀ ≤ S₁ := by
    dsimp only [S₀, S₁]
    have : cM * 2 ^ (kM * (x.length + 1) ^ dM) ≤ (4 * cM + 6) * 2 ^ (kM * (x.length + 1) ^ dM) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hS_pos : 1 ≤ S₁ := by dsimp only [S₁]; omega
  have ht_le : t ≤ 2 ^ (timeC * S₁) :=
    le_trans ht (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left timeC hS_le))
  have hT_le : T ≤ 2 ^ ((timeC + 7) * S₁) := by
    have hm1 : m + 1 ≤ S₁ := by dsimp only [S₁]; omega
    have h2S : S₁ ≤ 2 ^ S₁ := nat_le_two_pow_local S₁
    have h16 : 16 * (m + 1) ≤ 2 ^ (5 * S₁) := by
      have h1 : 16 * S₁ ≤ 2 ^ 4 * 2 ^ S₁ := Nat.mul_le_mul (by decide) h2S
      rw [← Nat.pow_add] at h1
      have hle : 4 + S₁ ≤ 5 * S₁ := by omega
      exact le_trans (by omega) (le_trans h1 (Nat.pow_le_pow_right (by decide) hle))
    have hprod : 16 * t * (m + 1) ≤ 2 ^ ((timeC + 7) * S₁) := by
      rw [show 16 * t * (m + 1) = t * (16 * (m + 1)) by ring]
      have h := Nat.mul_le_mul ht_le h16
      rw [← Nat.pow_add, show timeC * S₁ + 5 * S₁ = (timeC + 5) * S₁ by ring] at h
      exact le_trans h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right S₁ (by omega)))
    exact le_trans hT hprod
  refine ⟨T, M, liftR6 s', hT_le, hMb, hsr, ?_⟩
  have h0 : liftR6 s' ⟨0, Nat.succ_pos (n + 4)⟩ = s' 0 := rfl
  rw [h0, hout]

end ExpSpaceCompiler

/-! ## Section 3: Universal `BinaryMachine` Simulator & `RProg` Compilation Bridges -/

section SimulatorAndCompiler

/-- Compile any `(n + 1)`-register `RProg (n + 1)` directly to a `BinaryMachine.Program`
transducer via `compileSProgToBM (compileRProg P)`. -/
def compileRProgToBM {n : Nat} (P : RProg (n + 1)) : BinaryMachine.Program :=
  compileSProgToBM (compileRProg P)

private theorem haltWordOutput_singleton_to_bmHaltOutput (p : BinaryMachine.Program)
    (c : BinaryMachine.Config) (b : Bool) (h : haltWordOutput p c = some [b]) :
    BinaryMachine.haltOutput p c = some b := by
  unfold haltWordOutput isHaltConfig at h
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl] at h
      split_ifs at h with h0
      have ho : ins.2 = 0 := beq_iff_eq.mp h0
      have htw : tapeWord c.2 = [b] := Option.some.inj h
      unfold tapeWord readTapePrefix at htw
      cases hh : c.2.2.1 with
      | none => rw [hh] at htw; cases htw
      | some b' =>
          rw [hh] at htw
          have hb : b' = b := List.head_eq_of_cons_eq htw
          subst hb
          rw [BinaryMachine.haltOutput, hl, Option.bind_some]
          simp [ho, hh]

private theorem liftRState_initRState_eq {n : Nat} (x : Word) :
    (fun i : Fin (n + 5) => if h : i.val < n + 1 then initRState n x ⟨i.val, h⟩ else []) =
      initSState (n + 4) x := by
  funext i
  unfold initRState initSState
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases hn : i.val < n + 1 <;> simp [h0, hn]

/-- Execute any `RProg (n + 1)` as a `BinaryMachine.Program` under `compileRProgToBM`, converting
any `RRuns` derivation ending with `[b]` in register `0` into an explicit `BinaryMachine.evaluate`
bound. -/
theorem bmEvaluate_of_rprog {n : Nat} (P : RProg (n + 1)) (x : Word)
    {t m : Nat} {s' : RState (n + 1)} {b : Bool}
    (hrr : RRuns P (initRState n x) t m s') (hout : s' 0 = [b]) :
    BinaryMachine.evaluate (compileRProgToBM P) x
      (1024 * (t + 1) * (m + 1) * (m + n + 8)) = some b := by
  let S_prog := compileRProg P
  let prog := compileRProgToBM P
  obtain ⟨T₁, M₁, hT₁, hM₁, hsr⟩ := compileRProg_runs hrr
  have hinst : Installed ((compileSProg S_prog).seq haltTransducerBlock) prog 0 Fin.elim0 :=
    Installed.toProgram _
  have hinstP : Installed (compileSProg S_prog) prog 0 (exits1 (compileSProg S_prog).len) := by
    simpa only [entry_of_pos (show 0 < haltTransducerBlock.len from Nat.zero_lt_one), Nat.zero_add]
      using hinst.seq_left (Or.inr Nat.zero_lt_one)
  have hinstH : Installed haltTransducerBlock prog (compileSProg S_prog).len Fin.elim0 := by
    simpa only [Nat.zero_add] using hinst.seq_right
  have hinit_eq : (fun i : Fin (n + 5) =>
      if h : i.val < n + 1 then initRState n x ⟨i.val, h⟩ else []) = initSState (n + 4) x :=
    liftRState_initRState_eq x
  let s_fin : SState (n + 5) := fun i => if h : i.val < n + 1 then s' ⟨i.val, h⟩ else []
  change SRuns S_prog (fun i : Fin (n + 5) =>
    if h : i.val < n + 1 then initRState n x ⟨i.val, h⟩ else []) T₁ M₁ s_fin at hsr
  rw [hinit_eq] at hsr
  obtain ⟨T₂, nl', nr', hT₂, hex⟩ := compileSProg_exec hsr hinstP 0 0
  have hent : entry (compileSProg S_prog) 0 (exits1 (compileSProg S_prog).len) = 0 := by
    unfold entry exits1; split_ifs <;> first | assumption | rfl
  rw [hent] at hex
  have hstart_cfg : BinaryMachine.toConfig (0,
      rView (blanks 0) (warena (stoList (initSState (n + 4) x)) ++ blanks 1)) =
      BinaryMachine.toConfig (BinaryMachine.initial x) := by
    rw [stoList_initSState_core, warena, wslot, warena_replicate_nil_core, List.append_assoc,
      List.append_assoc,
      show [none] ++ (blanks (n + 4) ++ blanks 1) = List.replicate (n + 6) none by
        simp only [blanks, List.singleton_append, ← List.replicate_add, ← List.replicate_succ]]
    cases x with
    | nil =>
        rw [show ([].map some ++ List.replicate (n + 6) none : List BinaryMachine.Symbol) =
            none :: List.replicate (n + 5) none by simp [List.replicate_succ]]
        simpa [rView, blanks, BinaryMachine.initial] using BinaryTapeCongruence.padding _ [] [] none 0 (n + 5)
    | cons hd xs =>
        simpa [rView, blanks, BinaryMachine.initial] using
          BinaryTapeCongruence.padding _ [] (xs.map some) (some hd) 0 (n + 6)
  obtain ⟨final, hex_f, hcfg_f⟩ := BinaryTapeCongruence.executes prog hex hstart_cfg
  have hhalt_std : haltWordOutput prog ((compileSProg S_prog).len,
      rView (blanks nl') (warena (stoList s_fin) ++ blanks (nr' + 1))) = some [b] := by
    have hrow := Nat.add_zero (compileSProg S_prog).len ▸ hinstH.2.2 0 Nat.zero_lt_one
    have hlk : BinaryMachine.lookup prog (compileSProg S_prog).len
        (rView (blanks nl') (warena (stoList s_fin) ++ blanks (nr' + 1))).2.1 =
        some ((compileSProg S_prog).len, 0) := by
      simp only [BinaryMachine.lookup, hrow, haltTransducerBlock, List.getElem?_cons_zero,
        Option.bind_some, constRow_get]
    have hs0_fin : s_fin ⟨0, Nat.succ_pos _⟩ = [b] := by
      simp [s_fin, hout]
    have hst0 : stoList s_fin = [b] :: (stoList s_fin).tail := by
      have h0 : GetElem?.getElem? (stoList s_fin) 0 = some [b] := by
        rw [List.getElem?_eq_getElem (by simp only [stoList, List.length_map, List.length_finRange]; omega)]
        simp only [stoList, List.getElem_map, List.getElem_finRange]
        exact congrArg some hs0_fin
      cases hst : stoList s_fin with
      | nil => simp [hst] at h0
      | cons w ws => simp [hst] at h0; rw [h0, List.tail_cons]
    have htw : tapeWord (rView (blanks nl') (warena (stoList s_fin) ++ blanks (nr' + 1))) = [b] := by
      rw [hst0, warena, wslot, List.append_assoc, List.append_assoc, List.singleton_append]
      unfold tapeWord rView
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.head?_cons,
        Option.getD_some, List.tail_cons]
      exact congrArg (b :: ·) (by
        change readTapePrefix (none :: (warena (stoList s_fin).tail ++ blanks (nr' + 1))) = []
        rfl)
    simp only [haltWordOutput, isHaltConfig, hlk, beq_self_eq_true, ↓reduceIte, htw]
  have hbm_halt := haltWordOutput_singleton_to_bmHaltOutput prog final b
    ((haltWordOutput_of_toConfig_eq prog hcfg_f.symm).trans hhalt_std)
  have hT_le : T₂ ≤ 1024 * (t + 1) * (m + 1) * (m + n + 8) := by
    have h1 : T₁ ≤ 16 * (t + 1) * (m + 1) := by
      have : 16 * t * (m + 1) ≤ 16 * (t + 1) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) (by omega)
      exact le_trans hT₁ this
    have h2 : M₁ + (n + 5) + 1 ≤ 4 * (m + n + 8) := by omega
    have h3 : 16 * T₁ * (M₁ + (n + 5) + 1) ≤
        16 * (16 * (t + 1) * (m + 1)) * (4 * (m + n + 8)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
    have h4 : 16 * (16 * (t + 1) * (m + 1)) * (4 * (m + n + 8)) =
        1024 * (t + 1) * (m + 1) * (m + n + 8) := by ring
    exact le_trans hT₂ (h3.trans_eq h4)
  exact (BinaryMachine.evaluate_spec prog x _ b).mpr ⟨T₂, hT_le, final, hex_f, hbm_halt⟩

/-- Embed an `m`-register program `P : RProg m` into `n` registers via a map `ι : Fin m → Fin n`. -/
def liftRProg {m n : Nat} (ι : Fin m → Fin n) : RProg m → RProg n
  | .nop => .nop
  | .seq p1 p2 => .seq (liftRProg ι p1) (liftRProg ι p2)
  | .clear r => .clear (ι r)
  | .pushBit r b => .pushBit (ι r) b
  | .popBit r pN p0 p1 => .popBit (ι r) (liftRProg ι pN) (liftRProg ι p0) (liftRProg ι p1)
  | .revMove src dst => .revMove (ι src) (ι dst)
  | .copyTo src dst => .copyTo (ι src) (ι dst)
  | .appendTo src dst => .appendTo (ι src) (ι dst)
  | .pushFrame val st => .pushFrame (ι val) (ι st)
  | .popFrame st out pE pO => .popFrame (ι st) (ι out) (liftRProg ι pE) (liftRProg ι pO)
  | .whilePop r p0 p1 => .whilePop (ι r) (liftRProg ι p0) (liftRProg ι p1)

/-- Combine an outer `RState n` with an inner `RState m` via inverse selector `subInv`. -/
def combineRState {m n : Nat} (subInv : Fin n → Option (Fin m))
    (outer : RState n) (inner : RState m) : RState n :=
  fun j => match subInv j with
    | some i => inner i
    | none => outer j

private theorem combineRState_apply {m n : Nat} {ι : Fin m → Fin n}
    {subInv : Fin n → Option (Fin m)} (h_left : ∀ i, subInv (ι i) = some i)
    (outer : RState n) (inner : RState m) (i : Fin m) :
    combineRState subInv outer inner (ι i) = inner i := by
  simp [combineRState, h_left i]

private theorem supd_combineRState {m n : Nat} {ι : Fin m → Fin n}
    {subInv : Fin n → Option (Fin m)}
    (h_left : ∀ i, subInv (ι i) = some i)
    (h_right : ∀ j i, subInv j = some i → ι i = j)
    (outer : RState n) (inner : RState m) (i : Fin m) (w : Word) :
    supd (combineRState subInv outer inner) (ι i) w =
      combineRState subInv outer (supd inner i w) := by
  funext j
  unfold supd combineRState
  by_cases hj : j = ι i
  · subst hj
    simp [h_left i]
  · cases hs : subInv j with
    | none => simp [hj]
    | some i' =>
        have hi' : i' ≠ i := fun h => by subst h; exact hj (h_right j i' hs).symm
        simp [hj, hi']

private theorem max_add_right_local (a b c : Nat) : max a b + c = max (a + c) (b + c) := by omega

/-- Generic simulation lemma for `liftRProg` preserving untouched outer registers and adding
constant outer register length `outerOff`. -/
theorem liftRProg_runs {m n : Nat} {ι : Fin m → Fin n}
    {subInv : Fin n → Option (Fin m)}
    (h_inj : Function.Injective ι)
    (h_left : ∀ i, subInv (ι i) = some i)
    (h_right : ∀ j i, subInv j = some i → ι i = j)
    (outer : RState n) (outerOff : Nat)
    (htot : ∀ s_in : RState m, rtotalLen (combineRState subInv outer s_in) = rtotalLen s_in + outerOff)
    {P : RProg m} {s s' : RState m} {t l : Nat}
    (hr : RRuns P s t l s') :
    RRuns (liftRProg ι P) (combineRState subInv outer s) t (l + outerOff)
      (combineRState subInv outer s') := by
  induction hr with
  | nop s =>
      rw [← htot s]
      exact RRuns.nop (combineRState subInv outer s)
  | seq _ _ ih1 ih2 =>
      rw [max_add_right_local]
      exact RRuns.seq ih1 ih2
  | @clear r s =>
      rw [← supd_combineRState h_left h_right, ← htot s]
      exact RRuns.clear (ι r) (combineRState subInv outer s)
  | @pushBit r b s =>
      rw [← combineRState_apply h_left outer s r, ← supd_combineRState h_left h_right,
        show rtotalLen s + 1 + outerOff = rtotalLen (combineRState subInv outer s) + 1 by
          rw [htot]; omega]
      exact RRuns.pushBit (ι r) b (combineRState subInv outer s)
  | @popBitNil r pN p0 p1 s s' t m' hr _ ih =>
      have hr' : combineRState subInv outer s (ι r) = [] := by
        rw [combineRState_apply h_left]; exact hr
      rw [max_add_right_local, ← htot s]
      exact RRuns.popBitNil hr' ih
  | @popBitCons r pN p0 p1 b bs s s' t m' hr hp ih =>
      have hr' : combineRState subInv outer s (ι r) = b :: bs := by
        rw [combineRState_apply h_left]; exact hr
      rw [← supd_combineRState h_left h_right] at ih
      have hite : (if b then liftRProg ι p1 else liftRProg ι p0) =
          liftRProg ι (if b then p1 else p0) := by cases b <;> rfl
      rw [max_add_right_local, ← htot s]
      exact RRuns.popBitCons hr' (by rw [hite]; exact ih)
  | @revMove src dst hne s =>
      rw [← combineRState_apply h_left outer s src, ← combineRState_apply h_left outer s dst,
        ← supd_combineRState h_left h_right, ← supd_combineRState h_left h_right, ← htot s]
      exact RRuns.revMove (fun h => hne (h_inj h)) (combineRState subInv outer s)
  | @copyTo src dst hne s =>
      rw [← combineRState_apply h_left outer s src, ← supd_combineRState h_left h_right,
        show rtotalLen s + (combineRState subInv outer s (ι src)).length + outerOff =
          rtotalLen (combineRState subInv outer s) + (combineRState subInv outer s (ι src)).length by
          rw [htot]; omega]
      exact RRuns.copyTo (fun h => hne (h_inj h)) (combineRState subInv outer s)
  | @appendTo src dst hne s =>
      rw [← combineRState_apply h_left outer s src, ← combineRState_apply h_left outer s dst,
        ← supd_combineRState h_left h_right,
        show rtotalLen s + (combineRState subInv outer s (ι src)).length + outerOff =
          rtotalLen (combineRState subInv outer s) + (combineRState subInv outer s (ι src)).length by
          rw [htot]; omega]
      exact RRuns.appendTo (fun h => hne (h_inj h)) (combineRState subInv outer s)
  | @pushFrame val st hne s =>
      rw [← combineRState_apply h_left outer s val, ← combineRState_apply h_left outer s st,
        ← supd_combineRState h_left h_right,
        show rtotalLen s + 2 * (combineRState subInv outer s (ι val)).length + 1 + outerOff =
          rtotalLen (combineRState subInv outer s) +
            2 * (combineRState subInv outer s (ι val)).length + 1 by
          rw [htot]; omega]
      exact RRuns.pushFrame (fun h => hne (h_inj h)) (combineRState subInv outer s)
  | @popFrameEmpty st out hne pE pO s s' t m' hst _ ih =>
      have hst' : combineRState subInv outer s (ι st) = [] := by
        rw [combineRState_apply h_left]; exact hst
      rw [max_add_right_local, ← htot s]
      exact RRuns.popFrameEmpty (fun h => hne (h_inj h)) hst' ih
  | @popFrameOk st out hne pE pO w rest s s' t m' hst hp ih =>
      have hst' : combineRState subInv outer s (ι st) = encWord w ++ rest := by
        rw [combineRState_apply h_left]; exact hst
      rw [← supd_combineRState h_left h_right, ← supd_combineRState h_left h_right] at ih
      rw [max_add_right_local, ← htot s]
      exact RRuns.popFrameOk (fun h => hne (h_inj h)) hst' ih
  | @whileNil r p0 p1 s hr =>
      have hr' : combineRState subInv outer s (ι r) = [] := by
        rw [combineRState_apply h_left]; exact hr
      rw [← htot s]
      exact RRuns.whileNil hr'
  | @whileCons r p0 p1 b bs s s1 s2 t1 t2 m1 m2 hr hb hrest ihb ihrest =>
      have hr' : combineRState subInv outer s (ι r) = b :: bs := by
        rw [combineRState_apply h_left]; exact hr
      rw [← supd_combineRState h_left h_right] at ihb
      have hite : (if b then liftRProg ι p1 else liftRProg ι p0) =
          liftRProg ι (if b then p1 else p0) := by cases b <;> rfl
      rw [max_add_right_local, max_add_right_local, ← htot s]
      exact RRuns.whileCons hr' (by rw [hite]; exact ihb) ihrest

/-- Wrapper of `liftRProg_runs` for `RRun`. -/
theorem liftRProg_run {m n : Nat} {ι : Fin m → Fin n}
    {subInv : Fin n → Option (Fin m)}
    (h_inj : Function.Injective ι)
    (h_left : ∀ i, subInv (ι i) = some i)
    (h_right : ∀ j i, subInv j = some i → ι i = j)
    (outer : RState n) (outerOff : Nat)
    (htot : ∀ s_in : RState m, rtotalLen (combineRState subInv outer s_in) = rtotalLen s_in + outerOff)
    {P : RProg m} {s s' : RState m} {T M : Nat}
    (hr : RRun P s s' T M) :
    RRun (liftRProg ι P) (combineRState subInv outer s) (combineRState subInv outer s')
      T (M + outerOff) :=
  let ⟨t, l, ht, hl, hruns⟩ := hr
  ⟨t, l + outerOff, ht, Nat.add_le_add_right hl outerOff,
    liftRProg_runs h_inj h_left h_right outer outerOff htot hruns⟩

/-- Contiguous slice embedding `i ↦ off + i` from `Fin m` into `Fin n`. -/
def offsetEmbed {m n : Nat} (off : Nat) (hfit : off + m ≤ n) (i : Fin m) : Fin n :=
  ⟨off + i.val, by omega⟩

/-- Partial inverse of `offsetEmbed`. -/
def offsetInv (m n off : Nat) (j : Fin n) : Option (Fin m) :=
  if h : off ≤ j.val ∧ j.val < off + m then some ⟨j.val - off, by omega⟩ else none

private theorem offsetEmbed_inj {m n off : Nat} (hfit : off + m ≤ n) :
    Function.Injective (offsetEmbed off hfit) := by
  intro a b h
  exact Fin.ext (by have := congrArg Fin.val h; simp only [offsetEmbed] at this; omega)

private theorem offsetInv_left {m n off : Nat} (hfit : off + m ≤ n) (i : Fin m) :
    offsetInv m n off (offsetEmbed off hfit i) = some i := by
  unfold offsetInv offsetEmbed
  have hi : off ≤ off + i.val ∧ off + i.val < off + m := ⟨Nat.le_add_right _ _, by omega⟩
  simp only [hi, Nat.add_sub_cancel_left, Fin.eta]
  rfl

private theorem offsetInv_right {m n off : Nat} (hfit : off + m ≤ n) (j : Fin n) (i : Fin m)
    (h : offsetInv m n off j = some i) : offsetEmbed off hfit i = j := by
  unfold offsetInv at h
  split_ifs at h with hj
  have hsub := Option.some.inj h
  subst hsub
  exact Fin.ext (by simp only [offsetEmbed]; omega)

private theorem sum_map_add_offset {α : Type*} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem finRange_sum_slice (m off : Nat) (g : Nat → Nat) :
    ∀ k : Nat,
      ((List.finRange k).map fun i : Fin k =>
        if off ≤ i.val ∧ i.val < off + m then g i.val else 0).sum =
      ((List.finRange (min k (off + m) - off)).map fun j => g (off + j.val)).sum
  | 0 => by
      have h0 : min 0 (off + m) - off = 0 := by omega
      rw [h0]; rfl
  | k + 1 => by
      have ih := finRange_sum_slice m off g k
      rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        List.map_map]
      have hcast : ((List.finRange k).map ((fun i : Fin (k + 1) =>
          if off ≤ i.val ∧ i.val < off + m then g i.val else 0) ∘ Fin.castSucc)).sum =
          ((List.finRange k).map fun i : Fin k =>
            if off ≤ i.val ∧ i.val < off + m then g i.val else 0).sum := by congr 1
      rw [hcast, ih, Fin.val_last]
      by_cases h1 : off ≤ k ∧ k < off + m
      · have heq : min (k + 1) (off + m) - off = (min k (off + m) - off) + 1 := by omega
        have hlo : off + (min k (off + m) - off) = k := by omega
        rw [heq, List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, List.map_map]
        have hr : ((List.finRange (min k (off + m) - off)).map
            ((fun j => g (off + j.val)) ∘ Fin.castSucc)).sum =
            ((List.finRange (min k (off + m) - off)).map fun j => g (off + j.val)).sum := by congr 1
        rw [hr, Fin.val_last, hlo, ite_eq_left_iff.mpr (fun h => absurd h1 h)]
      · have heq : min (k + 1) (off + m) - off = min k (off + m) - off := by omega
        rw [heq, ite_eq_right_iff.mpr (fun h => absurd h h1), Nat.add_zero]

/-- Outer length sum outside a contiguous offset slice `[off, off + m)`. -/
def offsetOuterLen {m n : Nat} (off : Nat) (outer : RState n) : Nat :=
  ((List.finRange n).map fun j : Fin n =>
    if off ≤ j.val ∧ j.val < off + m then 0 else (outer j).length).sum

/-- Specialization of `liftRProg_run` to a contiguous slice `[off, off + m)`. -/
theorem liftRProg_offset_run {m n : Nat} (off : Nat) (hfit : off + m ≤ n)
    (outer : RState n) {P : RProg m} {s s' : RState m} {T M : Nat}
    (hr : RRun P s s' T M) :
    RRun (liftRProg (offsetEmbed off hfit) P)
      (combineRState (offsetInv m n off) outer s)
      (combineRState (offsetInv m n off) outer s')
      T (M + offsetOuterLen (m := m) off outer) := by
  refine liftRProg_run (offsetEmbed_inj hfit) (offsetInv_left hfit) (offsetInv_right hfit)
    outer (offsetOuterLen (m := m) off outer) (fun s_in => ?_) hr
  unfold rtotalLen totalLen stoList offsetOuterLen
  rw [List.map_map]
  have hpoint : (List.length ∘ combineRState (offsetInv m n off) outer s_in) =
      fun j : Fin n =>
        (match offsetInv m n off j with | some i => (s_in i).length | none => 0) +
        (if off ≤ j.val ∧ j.val < off + m then 0 else (outer j).length) := by
    funext j; unfold Function.comp combineRState offsetInv
    by_cases hj : off ≤ j.val ∧ j.val < off + m <;> simp [hj]
  rw [hpoint, sum_map_add_offset]
  let g : Nat → Nat := fun k => if hk : k - off < m then (s_in ⟨k - off, hk⟩).length else 0
  have hL : ((List.finRange n).map (fun j : Fin n =>
      match offsetInv m n off j with | some i => (s_in i).length | none => 0)).sum =
      ((List.finRange n).map fun i : Fin n =>
        if off ≤ i.val ∧ i.val < off + m then g i.val else 0).sum := by
    congr 1; apply List.map_congr_left; intro j _
    unfold offsetInv; dsimp only [g]
    by_cases hj : off ≤ j.val ∧ j.val < off + m
    · simp [hj, show j.val - off < m by omega]
    · simp [hj]
  have hR : ((List.finRange (min n (off + m) - off)).map fun j => g (off + j.val)).sum =
      (((List.finRange m).map s_in).map List.length).sum := by
    have hm_eq : min n (off + m) - off = m := by omega
    rw [hm_eq, List.map_map]
    congr 1; apply List.map_congr_left; intro j _
    dsimp only [Function.comp, g]
    have hj : off + j.val - off < m := by omega
    simp only [hj, ↓reduceDIte]
    exact congrArg (fun idx => (s_in idx).length) (Fin.ext (by simp))
  rw [hL, finRange_sum_slice m off g n, hR]

/-- Binary stack encoding of a 3-symbol `BinaryMachine.Symbol`. -/
def encSym : BinaryMachine.Symbol → Word
  | none => [false, false]
  | some false => [true, false]
  | some true => [true, true]

/-- Concatenated `encSym` encoding of a tape half-list. -/
def encSymList (xs : List BinaryMachine.Symbol) : Word :=
  xs.flatMap encSym

@[simp] private theorem encSymList_nil : encSymList [] = [] := rfl
@[simp] private theorem encSymList_cons (s : BinaryMachine.Symbol) (xs : List BinaryMachine.Symbol) :
    encSymList (s :: xs) = encSym s ++ encSymList xs := rfl

private theorem encSymList_len (xs : List BinaryMachine.Symbol) :
    (encSymList xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
      have hs : (encSym s).length = 2 := by cases s with | none => rfl | some b => cases b <;> rfl
      simp only [encSymList_cons, List.length_append, hs, ih, List.length_cons]
      omega

private def popSymR {n : Nat} (r : Fin n) (onNone onFalse onTrue : RProg n) : RProg n :=
  .popBit r onNone (.popBit r onNone onNone onNone) (.popBit r onNone onFalse onTrue)

private def pushSymR {n : Nat} (r : Fin n) : BinaryMachine.Symbol → RProg n
  | none => .seq (.pushBit r false) (.pushBit r false)
  | some false => .seq (.pushBit r false) (.pushBit r true)
  | some true => .seq (.pushBit r true) (.pushBit r true)

private theorem push2BitsR_run {n : Nat} (r : Fin n) (b1 b2 : Bool) (st : RState n) :
    RRun (.seq (.pushBit r b1) (.pushBit r b2)) st (supd st r (b2 :: b1 :: st r)) 2
      (rtotalLen st + 2) := by
  have h1 := RRun.pushBit r b1 st
  have h2 := RRun.pushBit r b2 (supd st r (b1 :: st r))
  rw [supd_self_local, supd_idem_local] at h2
  have hl : rtotalLen (supd st r (b1 :: st r)) = rtotalLen st + 1 := by
    have ht := totalLen_supd st r (b1 :: st r)
    simp only [List.length_cons] at ht
    change totalLen (supd st r (b1 :: st r)) = totalLen st + 1
    omega
  rw [hl] at h2
  exact (h1.seq h2).mono le_rfl (max_le (by omega) (by omega))

private theorem pushSymR_run {n : Nat} (r : Fin n) (s : BinaryMachine.Symbol) (st : RState n) :
    RRun (pushSymR r s) st (supd st r (encSym s ++ st r)) 2 (rtotalLen st + 2) := by
  rcases s with _ | (_ | _)
  · simpa [pushSymR, encSym] using push2BitsR_run r false false st
  · simpa [pushSymR, encSym] using push2BitsR_run r false true st
  · simpa [pushSymR, encSym] using push2BitsR_run r true true st

private theorem rtotalLen_supd_cons_le {n : Nat} (st : RState n) (r : Fin n)
    (b1 b2 : Bool) (tl : Word) (hst : st r = b1 :: b2 :: tl) :
    rtotalLen (supd st r (b2 :: tl)) ≤ rtotalLen st := by
  have ht := totalLen_supd st r (b2 :: tl)
  rw [hst] at ht
  simp only [List.length_cons] at ht
  change totalLen (supd st r (b2 :: tl)) + (tl.length + 2) = rtotalLen st + (tl.length + 1) at ht
  change totalLen (supd st r (b2 :: tl)) ≤ rtotalLen st
  omega

private theorem popSymR_run_cons {n : Nat} {r : Fin n} {onNone onFalse onTrue : RProg n}
    (sym : BinaryMachine.Symbol) (tl : Word) (st s' : RState n) {T M : Nat}
    (hst : st r = encSym sym ++ tl)
    (hbranch : RRun (match sym with | none => onNone | some false => onFalse | some true => onTrue)
      (supd st r tl) s' T M) :
    RRun (popSymR r onNone onFalse onTrue) st s' (T + 2) (max (rtotalLen st) M) := by
  rcases sym with _ | (_ | _)
  · simp only [encSym, List.cons_append, List.nil_append] at hst
    have hlen := rtotalLen_supd_cons_le st r false false tl hst
    have h2 : RRun (.popBit r onNone onNone onNone) (supd st r (false :: tl)) s' (T + 1)
        (max (rtotalLen (supd st r (false :: tl))) M) := by
      refine RRun.popBitCons (supd_self_local st r (false :: tl)) ?_
      rw [supd_idem_local]; exact hbranch
    exact (RRun.popBitCons hst h2).mono (by omega)
      (max_le (le_max_left _ _) (max_le (by omega) (le_max_right _ _)))
  · simp only [encSym, List.cons_append, List.nil_append] at hst
    have hlen := rtotalLen_supd_cons_le st r true false tl hst
    have h2 : RRun (.popBit r onNone onFalse onTrue) (supd st r (false :: tl)) s' (T + 1)
        (max (rtotalLen (supd st r (false :: tl))) M) := by
      refine RRun.popBitCons (supd_self_local st r (false :: tl)) ?_
      rw [supd_idem_local]; exact hbranch
    exact (RRun.popBitCons hst h2).mono (by omega)
      (max_le (le_max_left _ _) (max_le (by omega) (le_max_right _ _)))
  · simp only [encSym, List.cons_append, List.nil_append] at hst
    have hlen := rtotalLen_supd_cons_le st r true true tl hst
    have h2 : RRun (.popBit r onNone onFalse onTrue) (supd st r (true :: tl)) s' (T + 1)
        (max (rtotalLen (supd st r (true :: tl))) M) := by
      refine RRun.popBitCons (supd_self_local st r (true :: tl)) ?_
      rw [supd_idem_local]; exact hbranch
    exact (RRun.popBitCons hst h2).mono (by omega)
      (max_le (le_max_left _ _) (max_le (by omega) (le_max_right _ _)))

private theorem popSymR_run_list {n : Nat} {r : Fin n} {onNone onFalse onTrue : RProg n}
    (xs : List BinaryMachine.Symbol) (st s' : RState n) {T M : Nat}
    (hst : st r = encSymList xs)
    (hbranch : RRun (match xs.head?.getD none with
      | none => onNone | some false => onFalse | some true => onTrue)
      (supd st r (encSymList xs.tail)) s' T M) :
    RRun (popSymR r onNone onFalse onTrue) st s' (T + 2) (max (rtotalLen st) M) := by
  cases xs with
  | nil =>
      rw [encSymList_nil] at hst
      simp only [List.head?_nil, Option.getD_none, List.tail_nil, encSymList_nil,
        supd_eq_self_local _ hst] at hbranch
      exact (RRun.popBitNil hst hbranch).mono (by omega) le_rfl
  | cons sym tl =>
      rw [encSymList_cons] at hst
      simp only [List.head?_cons, Option.getD_some, List.tail_cons] at hbranch
      exact popSymR_run_cons sym (encSymList tl) st s' hst hbranch

private def initBMTapeProg : RProg 6 :=
  .seq (.whilePop ir0 (.seq (.pushBit ir5 true) (.pushBit ir5 false))
                      (.seq (.pushBit ir5 true) (.pushBit ir5 true))) <|
  .seq (.revMove ir5 ir2) <|
    popSymR ir2
      (pushSymR ir1 none)
      (pushSymR ir1 (some false))
      (pushSymR ir1 (some true))

private theorem whilePop_initBMTape_run :
    ∀ (x b5 f : Word),
      RRun (.whilePop ir0 (.seq (.pushBit ir5 true) (.pushBit ir5 false))
                          (.seq (.pushBit ir5 true) (.pushBit ir5 true)))
        (setR6 x [] [] [] f b5)
        (setR6 [] [] [] [] f (x.reverse.flatMap (fun b => [b, true]) ++ b5))
        (3 * x.length + 1)
        (2 * x.length + b5.length + f.length)
  | [], b5, f => by
      simpa [rtotalLen_setR6] using
        (RRun.whileNil (setR6_0 [] [] [] [] f b5)).mono le_rfl (by simp [rtotalLen_setR6]; omega)
  | b :: bs, b5, f => by
      have hb1 : RRun (.pushBit ir5 true) (setR6 bs [] [] [] f b5)
          (setR6 bs [] [] [] f (true :: b5)) 1 (bs.length + f.length + b5.length + 1) := by
        have h := RRun.pushBit ir5 true (setR6 bs [] [] [] f b5)
        rw [setR6_5, supd_setR6_5, rtotalLen_setR6] at h
        simp only [List.length_nil] at h
        exact h.mono le_rfl (by omega)
      have hb2 : RRun (.pushBit ir5 b) (setR6 bs [] [] [] f (true :: b5))
          (setR6 bs [] [] [] f (b :: true :: b5)) 1 (bs.length + f.length + b5.length + 2) := by
        have h := RRun.pushBit ir5 b (setR6 bs [] [] [] f (true :: b5))
        rw [setR6_5, supd_setR6_5, rtotalLen_setR6] at h
        simp only [List.length_nil, List.length_cons] at h
        exact h.mono le_rfl (by omega)
      have hbody : RRun (if b then (.seq (.pushBit ir5 true) (.pushBit ir5 true))
            else (.seq (.pushBit ir5 true) (.pushBit ir5 false)))
          (supd (setR6 (b :: bs) [] [] [] f b5) ir0 bs)
          (setR6 bs [] [] [] f ([b, true] ++ b5)) 2 (bs.length + f.length + b5.length + 2) := by
        rw [supd_setR6_0]
        cases b <;> exact (hb1.seq hb2).mono le_rfl (max_le (by omega) (by omega))
      have hrest := whilePop_initBMTape_run bs ([b, true] ++ b5) f
      have hw := RRun.whileCons (setR6_0 (b :: bs) [] [] [] f b5) hbody hrest
      have happ : bs.reverse.flatMap (fun z => [z, true]) ++ ([b, true] ++ b5) =
          (b :: bs).reverse.flatMap (fun z => [z, true]) ++ b5 := by
        simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
      rw [happ] at hw
      refine hw.mono (by simp only [List.length_cons]; omega) ?_
      rw [rtotalLen_setR6]
      simp only [List.length_nil, List.length_cons, List.length_append] at hw ⊢
      exact max_le (by omega) (max_le (by omega) (by omega))

private theorem reverse_flatMap_pair (x : Word) :
    (x.reverse.flatMap (fun b => [b, true])).reverse = encSymList (x.map some) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, ih, List.map_cons,
        encSymList_cons]
      cases b <;> rfl

/-- Canonical 6-register layout holding a `BinaryMachine.Config` and loop fuel/flag word `f`. -/
def bmStateR (f : Word) (c : BinaryMachine.Config) : RState 6 :=
  setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) (List.replicate c.1 false) f []

private theorem rtotalLen_bmStateR (f : Word) (c : BinaryMachine.Config) :
    rtotalLen (bmStateR f c) =
      2 * c.2.1.length + 2 + 2 * c.2.2.2.length + c.1 + f.length := by
  have hs : (encSym c.2.2.1).length = 2 := by
    cases c.2.2.1 with | none => rfl | some b => cases b <;> rfl
  rw [bmStateR, rtotalLen_setR6, encSymList_len, hs, encSymList_len, List.length_replicate,
    List.length_nil]
  omega

private theorem initBMTapeProg_run (x f : Word) :
    RRun initBMTapeProg (setR6 x [] [] [] f []) (bmStateR f (BinaryMachine.initial x))
      (3 * x.length + 7) (2 * x.length + f.length + 2) := by
  have h1 := whilePop_initBMTape_run x [] f
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at h1
  have h2 := RRun.revMove (by decide : ir5 ≠ ir2)
    (setR6 [] [] [] [] f (x.reverse.flatMap (fun b => [b, true])))
  rw [setR6_5, setR6_2, supd_setR6_2, supd_setR6_5, List.append_nil, reverse_flatMap_pair,
    rtotalLen_setR6] at h2
  have hfm_len : (x.reverse.flatMap (fun b => [b, true])).length = 2 * x.length := by
    have hr := congrArg List.length (reverse_flatMap_pair x)
    rw [List.length_reverse, encSymList_len, List.length_map] at hr
    exact hr
  simp only [List.length_nil, hfm_len] at h2
  have hbranch : RRun
      (match (x.map some).head?.getD none with
        | none => pushSymR ir1 none
        | some false => pushSymR ir1 (some false)
        | some true => pushSymR ir1 (some true))
      (supd (setR6 [] [] (encSymList (x.map some)) [] f []) ir2 (encSymList (x.map some).tail))
      (bmStateR f (BinaryMachine.initial x))
      2 (2 * x.length + f.length + 2) := by
    rw [supd_setR6_2]
    have hps := pushSymR_run ir1 ((x.map some).head?.getD none)
      (setR6 [] [] (encSymList (x.map some).tail) [] f [])
    rw [setR6_1, supd_setR6_1, List.append_nil, rtotalLen_setR6] at hps
    have heq_bm : setR6 [] (encSym ((x.map some).head?.getD none))
        (encSymList (x.map some).tail) [] f [] = bmStateR f (BinaryMachine.initial x) := rfl
    have htail_len : (x.map some).tail.length ≤ x.length := by
      cases x <;> simp
    have hfin : (match (x.map some).head?.getD none with
        | none => pushSymR ir1 none
        | some false => pushSymR ir1 (some false)
        | some true => pushSymR ir1 (some true)) =
        pushSymR ir1 ((x.map some).head?.getD none) := by
      rcases (x.map some).head?.getD none with _ | (_ | _) <;> rfl
    rw [hfin]
    rw [heq_bm] at hps
    rw [encSymList_len] at hps
    simp only [List.length_nil] at hps
    exact hps.mono le_rfl (by omega)
  have h3 := popSymR_run_list (onNone := pushSymR ir1 none)
    (onFalse := pushSymR ir1 (some false)) (onTrue := pushSymR ir1 (some true))
    (x.map some) (setR6 [] [] (encSymList (x.map some)) [] f [])
    (bmStateR f (BinaryMachine.initial x)) (T := 2) (M := 2 * x.length + f.length + 2)
    (setR6_2 [] [] (encSymList (x.map some)) [] f []) hbranch
  rw [rtotalLen_setR6, encSymList_len, List.length_map] at h3
  simp only [List.length_nil] at h3
  exact (h1.seq (h2.seq h3)).mono (by omega)
    (max_le (by omega) (max_le (by omega) (by omega)))

private def simActionProg (lenP : Nat) (repush : Bool) (q : Nat)
    (s : BinaryMachine.Symbol) : Option BinaryMachine.Instruction → RProg 6
  | none =>
      .seq (pushSymR ir1 s) (.seq (pushConstR ir3 (List.replicate q false)) (.clear ir4))
  | some ins =>
      if ins.1 < lenP then
        if ins.2 = 1 then
          .seq (pushSymR ir2 s) <|
          .seq (popSymR ir0 (pushSymR ir1 none) (pushSymR ir1 (some false)) (pushSymR ir1 (some true))) <|
          .seq (pushConstR ir3 (List.replicate ins.1 false)) <|
            (if repush then .pushBit ir4 true else .nop)
        else if ins.2 = 2 then
          .seq (pushSymR ir0 s) <|
          .seq (popSymR ir2 (pushSymR ir1 none) (pushSymR ir1 (some false)) (pushSymR ir1 (some true))) <|
          .seq (pushConstR ir3 (List.replicate ins.1 false)) <|
            (if repush then .pushBit ir4 true else .nop)
        else if ins.2 = 3 then
          .seq (pushSymR ir1 none) <|
          .seq (pushConstR ir3 (List.replicate ins.1 false)) <|
            (if repush then .pushBit ir4 true else .nop)
        else if ins.2 = 4 then
          .seq (pushSymR ir1 (some false)) <|
          .seq (pushConstR ir3 (List.replicate ins.1 false)) <|
            (if repush then .pushBit ir4 true else .nop)
        else if ins.2 = 5 then
          .seq (pushSymR ir1 (some true)) <|
          .seq (pushConstR ir3 (List.replicate ins.1 false)) <|
            (if repush then .pushBit ir4 true else .nop)
        else
          .seq (pushSymR ir1 s) (.seq (pushConstR ir3 (List.replicate q false)) (.clear ir4))
      else
        .seq (pushSymR ir1 s) (.seq (pushConstR ir3 (List.replicate q false)) (.clear ir4))

private def execRowProg (lenP : Nat) (repush : Bool) (q : Nat)
    (row : List BinaryMachine.Instruction) : RProg 6 :=
  popSymR ir1
    (simActionProg lenP repush q none (row[Encodable.encode (none : BinaryMachine.Symbol)]?))
    (simActionProg lenP repush q (some false) (row[Encodable.encode (some false : BinaryMachine.Symbol)]?))
    (simActionProg lenP repush q (some true) (row[Encodable.encode (some true : BinaryMachine.Symbol)]?))

private def dispatchQProg (lenP : Nat) (repush : Bool) :
    BinaryMachine.Program → Nat → RProg 6
  | [], _ => .seq (pushConstR ir3 (List.replicate lenP false)) (.clear ir4)
  | row :: rest, q =>
      .popBit ir3 (execRowProg lenP repush q row) (dispatchQProg lenP repush rest (q + 1)) .nop

private def readHaltSymProg (row : List BinaryMachine.Instruction)
    (s : BinaryMachine.Symbol) : RProg 6 :=
  match s, row[Encodable.encode s]? with
  | some b, some ins => if ins.2 = 0 then .pushBit ir5 b else .nop
  | _, _ => .nop

private def readHaltRowProg (row : List BinaryMachine.Instruction) : RProg 6 :=
  popSymR ir1
    (readHaltSymProg row none)
    (readHaltSymProg row (some false))
    (readHaltSymProg row (some true))

private def readHaltProg : BinaryMachine.Program → RProg 6
  | [] => .nop
  | row :: rest => .popBit ir3 (readHaltRowProg row) (readHaltProg rest) .nop

private def simFinishProg : RProg 6 :=
  .seq (.clear ir0) <|
  .seq (.clear ir1) <|
  .seq (.clear ir2) <|
  .seq (.clear ir3) <|
  .seq (.clear ir4) <|
    .popBit ir5 (.pushBit ir0 false) (.pushBit ir0 false) (.pushBit ir0 true)

/-- Universal 6-register simulator `bmSimProgR p repush` simulating `p : BinaryMachine.Program`.
When `repush = true`, runs until `BinaryMachine.step p = none`; when `repush = false`, executes
up to the unary fuel initially supplied in register `4`. -/
def bmSimProgR (p : BinaryMachine.Program) (repush : Bool) : RProg 6 :=
  let loop := .whilePop ir4 (dispatchQProg p.length repush p 0) (dispatchQProg p.length repush p 0)
  (if repush then .seq (.pushBit ir4 true) initBMTapeProg else initBMTapeProg) |>.seq <|
    .seq loop (.seq (readHaltProg p) simFinishProg)

private theorem bm_action_len_le {op : Nat} {t t' : BinaryMachine.TapeData}
    (h : BinaryMachine.action op t = some t') :
    t'.1.length + t'.2.2.length ≤ t.1.length + t.2.2.length + 1 := by
  unfold BinaryMachine.action at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> cases h
  · rcases t with ⟨l, c, r⟩; cases l <;>
      simp only [BinaryMachine.left, List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] <;> omega
  · rcases t with ⟨l, c, r⟩; cases r <;>
      simp only [BinaryMachine.right, List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] <;> omega
  · simp only [BinaryMachine.write]; omega
  · simp only [BinaryMachine.write]; omega
  · simp only [BinaryMachine.write]; omega

private theorem bm_boundedRun_tape_len_le (p : BinaryMachine.Program) (x : Word) :
    ∀ m : Nat,
      let c := (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).1
      c.1 ≤ p.length ∧ c.2.1.length + c.2.2.2.length ≤ x.length + m
  | 0 => ⟨Nat.zero_le _, by
      change (BinaryMachine.initial x).2.1.length + (BinaryMachine.initial x).2.2.2.length ≤ x.length + 0
      cases x with
      | nil => simp only [BinaryMachine.initial, List.map_nil, List.tail_nil, List.length_nil, Nat.zero_add, le_rfl]
      | cons _ _ => simp only [BinaryMachine.initial, List.map_cons, List.tail_cons, List.length_nil,
          List.length_cons, List.length_map, Nat.zero_add, Nat.le_succ]⟩
  | m + 1 => by
      have ih := bm_boundedRun_tape_len_le p x m
      rw [BinaryMachine.boundedRun_succ]
      unfold BinaryMachine.tick
      cases hs : BinaryMachine.step p (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).1 with
      | none => exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩
      | some c' =>
          unfold BinaryMachine.step at hs
          obtain ⟨ins, _, hif⟩ := Option.bind_eq_some_iff.mp hs
          split_ifs at hif with hlt
          obtain ⟨t', ha, rfl⟩ := Option.map_eq_some_iff.mp hif
          exact ⟨Nat.le_of_lt hlt, le_trans (bm_action_len_le ha) (Nat.succ_le_succ ih.2)⟩

private theorem simAction_write_run (lenP : Nat) (repush : Bool) (q' : Nat) (hq' : q' ≤ lenP)
    (l r : List BinaryMachine.Symbol) (sym' : BinaryMachine.Symbol) (f : Word) :
    RRun (.seq (pushSymR ir1 sym')
           (.seq (pushConstR ir3 (List.replicate q' false))
             (if repush then .pushBit ir4 true else .nop)))
      (setR6 (encSymList l) [] (encSymList r) [] f [])
      (bmStateR (if repush then true :: f else f) (q', l, sym', r))
      (lenP + 3) (2 * (l.length + 1 + r.length) + lenP + f.length + 2) := by
  have h1 := pushSymR_run ir1 sym' (setR6 (encSymList l) [] (encSymList r) [] f [])
  rw [setR6_1, supd_setR6_1, List.append_nil, rtotalLen_setR6, encSymList_len, encSymList_len] at h1
  simp only [List.length_nil] at h1
  have hs' : (encSym sym').length = 2 := by
    cases sym' with | none => rfl | some b => cases b <;> rfl
  have h2 := pushConstR_run ir3 (List.replicate q' false)
    (setR6 (encSymList l) (encSym sym') (encSymList r) [] f [])
  rw [setR6_3, supd_setR6_3, List.append_nil, rtotalLen_setR6, encSymList_len, encSymList_len,
    hs', List.length_replicate] at h2
  simp only [List.length_nil] at h2
  have h3 : RRun (if repush then .pushBit ir4 true else .nop)
      (setR6 (encSymList l) (encSym sym') (encSymList r) (List.replicate q' false) f [])
      (bmStateR (if repush then true :: f else f) (q', l, sym', r))
      1 (2 * l.length + 2 + 2 * r.length + q' + f.length + 1) := by
    cases repush
    · have h0 := RRun.nop (setR6 (encSymList l) (encSym sym') (encSymList r)
        (List.replicate q' false) f [])
      rw [rtotalLen_setR6, encSymList_len, hs', encSymList_len, List.length_replicate,
        List.length_nil] at h0
      exact h0.mono (by decide) (by omega)
    · have h := RRun.pushBit ir4 true
        (setR6 (encSymList l) (encSym sym') (encSymList r) (List.replicate q' false) f [])
      rw [setR6_4, supd_setR6_4, rtotalLen_setR6, encSymList_len, encSymList_len, hs',
        List.length_replicate, List.length_nil] at h
      exact h
  exact (h1.seq (h2.seq h3)).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))

private theorem simAction_halt_run (lenP : Nat) (q : Nat) (hq : q ≤ lenP)
    (c : BinaryMachine.Config) (hcq : c.1 = q) (f : Word) :
    RRun (.seq (pushSymR ir1 c.2.2.1)
           (.seq (pushConstR ir3 (List.replicate q false)) (.clear ir4)))
      (setR6 (encSymList c.2.1) [] (encSymList c.2.2.2) [] f [])
      (bmStateR [] c)
      (lenP + 3) (2 * (c.2.1.length + 1 + c.2.2.2.length) + lenP + f.length + 2) := by
  have h1 := pushSymR_run ir1 c.2.2.1 (setR6 (encSymList c.2.1) [] (encSymList c.2.2.2) [] f [])
  rw [setR6_1, supd_setR6_1, List.append_nil, rtotalLen_setR6, encSymList_len, encSymList_len] at h1
  simp only [List.length_nil] at h1
  have hs : (encSym c.2.2.1).length = 2 := by
    cases c.2.2.1 with | none => rfl | some b => cases b <;> rfl
  have h2 := pushConstR_run ir3 (List.replicate q false)
    (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f [])
  rw [setR6_3, supd_setR6_3, List.append_nil, rtotalLen_setR6, encSymList_len, encSymList_len,
    hs, List.length_replicate] at h2
  simp only [List.length_nil] at h2
  have h3 := RRun.clear ir4
    (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) (List.replicate q false) f [])
  rw [supd_setR6_4, rtotalLen_setR6, encSymList_len, encSymList_len, hs, List.length_replicate,
    List.length_nil] at h3
  have hst : setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) (List.replicate q false) [] [] =
      bmStateR [] c := by rw [← hcq]; rfl
  rw [hst] at h3
  exact (h1.seq (h2.seq h3)).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))

private theorem sym_match_eq {α : Type*} (s : BinaryMachine.Symbol) (f : BinaryMachine.Symbol → α) :
    (match s with | none => f none | some false => f (some false) | some true => f (some true)) = f s := by
  cases s with | none => rfl | some b => cases b <;> rfl

private theorem simAction_popHead_run (src : Fin 6) (hsrc : src = ir0 ∨ src = ir2)
    (l r : List BinaryMachine.Symbol) (f : Word)
    (xs l0 r0 : List BinaryMachine.Symbol)
    (h0 : src = ir0 → l0 = xs ∧ r0 = r)
    (h2 : src = ir2 → l0 = l ∧ r0 = xs) :
    RRun (popSymR src (pushSymR ir1 none) (pushSymR ir1 (some false)) (pushSymR ir1 (some true)))
      (setR6 (encSymList l0) [] (encSymList r0) [] f [])
      (setR6 (encSymList (if src = ir0 then xs.tail else l))
             (encSym (xs.head?.getD none))
             (encSymList (if src = ir2 then xs.tail else r)) [] f [])
      4 (2 * (l0.length + r0.length) + f.length + 2) := by
  have hxt : xs.tail.length ≤ xs.length := by cases xs <;> simp
  rcases hsrc with rfl | rfl
  · rcases h0 rfl with ⟨rfl, rfl⟩
    simp only [↓reduceIte, show ¬ ir0 = ir2 from by decide]
    have hp := pushSymR_run ir1 (l0.head?.getD none) (setR6 (encSymList l0.tail) [] (encSymList r0) [] f [])
    rw [setR6_1, supd_setR6_1, List.append_nil, rtotalLen_setR6, encSymList_len, encSymList_len] at hp
    simp only [List.length_nil] at hp
    have hbr : RRun (match l0.head?.getD none with
          | none => pushSymR ir1 none | some false => pushSymR ir1 (some false) | some true => pushSymR ir1 (some true))
        (supd (setR6 (encSymList l0) [] (encSymList r0) [] f []) ir0 (encSymList l0.tail))
        (setR6 (encSymList l0.tail) (encSym (l0.head?.getD none)) (encSymList r0) [] f [])
        2 (2 * (l0.length + r0.length) + f.length + 2) := by
      rw [supd_setR6_0, sym_match_eq (l0.head?.getD none) (pushSymR ir1)]
      exact hp.mono le_rfl (by omega)
    have hpop := popSymR_run_list l0 (setR6 (encSymList l0) [] (encSymList r0) [] f [])
      (setR6 (encSymList l0.tail) (encSym (l0.head?.getD none)) (encSymList r0) [] f [])
      (setR6_0 _ _ _ _ _ _) hbr
    rw [rtotalLen_setR6, encSymList_len, encSymList_len] at hpop; simp only [List.length_nil] at hpop
    exact hpop.mono (by omega) (max_le (by omega) (by omega))
  · rcases h2 rfl with ⟨rfl, rfl⟩
    simp only [↓reduceIte, show ¬ ir2 = ir0 from by decide]
    have hp := pushSymR_run ir1 (r0.head?.getD none) (setR6 (encSymList l0) [] (encSymList r0.tail) [] f [])
    rw [setR6_1, supd_setR6_1, List.append_nil, rtotalLen_setR6, encSymList_len, encSymList_len] at hp
    simp only [List.length_nil] at hp
    have hbr : RRun (match r0.head?.getD none with
          | none => pushSymR ir1 none | some false => pushSymR ir1 (some false) | some true => pushSymR ir1 (some true))
        (supd (setR6 (encSymList l0) [] (encSymList r0) [] f []) ir2 (encSymList r0.tail))
        (setR6 (encSymList l0) (encSym (r0.head?.getD none)) (encSymList r0.tail) [] f [])
        2 (2 * (l0.length + r0.length) + f.length + 2) := by
      rw [supd_setR6_2, sym_match_eq (r0.head?.getD none) (pushSymR ir1)]
      exact hp.mono le_rfl (by omega)
    have hpop := popSymR_run_list r0 (setR6 (encSymList l0) [] (encSymList r0) [] f [])
      (setR6 (encSymList l0) (encSym (r0.head?.getD none)) (encSymList r0.tail) [] f [])
      (setR6_2 _ _ _ _ _ _) hbr
    rw [rtotalLen_setR6, encSymList_len, encSymList_len] at hpop; simp only [List.length_nil] at hpop
    exact hpop.mono (by omega) (max_le (by omega) (by omega))

private theorem simAction_move_run (lenP : Nat) (repush : Bool) (q' : Nat) (hq' : q' ≤ lenP)
    (op : Nat) (hop : op = 1 ∨ op = 2) (t t' : BinaryMachine.TapeData)
    (ha : BinaryMachine.action op t = some t') (f : Word) :
    RRun (if op = 1 then
            .seq (pushSymR ir2 t.2.1) <|
            .seq (popSymR ir0 (pushSymR ir1 none) (pushSymR ir1 (some false)) (pushSymR ir1 (some true))) <|
            .seq (pushConstR ir3 (List.replicate q' false)) <|
              (if repush then .pushBit ir4 true else .nop)
          else
            .seq (pushSymR ir0 t.2.1) <|
            .seq (popSymR ir2 (pushSymR ir1 none) (pushSymR ir1 (some false)) (pushSymR ir1 (some true))) <|
            .seq (pushConstR ir3 (List.replicate q' false)) <|
              (if repush then .pushBit ir4 true else .nop))
      (setR6 (encSymList t.1) [] (encSymList t.2.2) [] f [])
      (bmStateR (if repush then true :: f else f) (q', t'))
      (lenP + 7) (2 * (t.1.length + 1 + t.2.2.length) + lenP + f.length + 4) := by
  have ht'_len : t'.1.length + t'.2.2.length ≤ t.1.length + t.2.2.length + 1 := bm_action_len_le ha
  have htail : ∀ (l' r' : List BinaryMachine.Symbol) (hd' : BinaryMachine.Symbol),
      l'.length + r'.length ≤ t.1.length + t.2.2.length + 1 →
      RRun (.seq (pushConstR ir3 (List.replicate q' false))
             (if repush then .pushBit ir4 true else .nop))
        (setR6 (encSymList l') (encSym hd') (encSymList r') [] f [])
        (bmStateR (if repush then true :: f else f) (q', l', hd', r'))
        (lenP + 1) (2 * (t.1.length + 1 + t.2.2.length) + lenP + f.length + 4) := by
    intro l' r' hd' hlen
    have hhs : (encSym hd').length = 2 := by
      cases hd' with | none => rfl | some b => cases b <;> rfl
    have h3 := pushConstR_run ir3 (List.replicate q' false)
      (setR6 (encSymList l') (encSym hd') (encSymList r') [] f [])
    rw [setR6_3, supd_setR6_3, List.append_nil, rtotalLen_setR6, encSymList_len, encSymList_len,
      hhs, List.length_replicate, List.length_nil] at h3
    have h4 : RRun (if repush then .pushBit ir4 true else .nop)
        (setR6 (encSymList l') (encSym hd') (encSymList r') (List.replicate q' false) f [])
        (bmStateR (if repush then true :: f else f) (q', l', hd', r'))
        1 (2 * (t.1.length + 1 + t.2.2.length) + lenP + f.length + 4) := by
      cases repush
      · have h0 := RRun.nop (setR6 (encSymList l') (encSym hd') (encSymList r')
          (List.replicate q' false) f [])
        rw [rtotalLen_setR6, encSymList_len, encSymList_len, hhs, List.length_replicate,
          List.length_nil] at h0
        exact h0.mono (by decide) (by omega)
      · have h := RRun.pushBit ir4 true
          (setR6 (encSymList l') (encSym hd') (encSymList r') (List.replicate q' false) f [])
        rw [setR6_4, supd_setR6_4, rtotalLen_setR6, encSymList_len, encSymList_len, hhs,
          List.length_replicate, List.length_nil] at h
        exact h.mono le_rfl (by omega)
    exact (h3.seq h4).mono (by omega) (max_le (by omega) (by omega))
  rcases hop with rfl | rfl
  · simp only [↓reduceIte]
    have ha1 : t' = BinaryMachine.left t := by
      simp [BinaryMachine.action] at ha; exact ha.symm
    subst ha1
    have h1 := pushSymR_run ir2 t.2.1 (setR6 (encSymList t.1) [] (encSymList t.2.2) [] f [])
    rw [setR6_2, supd_setR6_2, ← encSymList_cons, rtotalLen_setR6, encSymList_len, encSymList_len] at h1
    simp only [List.length_nil] at h1
    have h2 := simAction_popHead_run ir0 (Or.inl rfl) t.1 (t.2.1 :: t.2.2) f
      t.1 t.1 (t.2.1 :: t.2.2) (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h)
    simp only [↓reduceIte, show ¬ ir0 = ir2 from by decide, BinaryMachine.left, List.length_cons] at h2 ⊢
    have h3 := htail t.1.tail (t.2.1 :: t.2.2) (t.1.head?.getD none) (by simpa [BinaryMachine.left] using ht'_len)
    exact (h1.seq (h2.seq h3)).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  · simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    have ha2 : t' = BinaryMachine.right t := by
      simp [BinaryMachine.action] at ha; exact ha.symm
    subst ha2
    have h1 := pushSymR_run ir0 t.2.1 (setR6 (encSymList t.1) [] (encSymList t.2.2) [] f [])
    rw [setR6_0, supd_setR6_0, ← encSymList_cons, rtotalLen_setR6, encSymList_len, encSymList_len] at h1
    simp only [List.length_nil] at h1
    have h2 := simAction_popHead_run ir2 (Or.inr rfl) (t.2.1 :: t.1) t.2.2 f
      t.2.2 (t.2.1 :: t.1) t.2.2 (fun h => by cases h) (fun _ => ⟨rfl, rfl⟩)
    simp only [↓reduceIte, show ¬ ir2 = ir0 from by decide, BinaryMachine.right, List.length_cons] at h2 ⊢
    have h3 := htail (t.2.1 :: t.1) t.2.2.tail (t.2.2.head?.getD none) (by simpa [BinaryMachine.right] using ht'_len)
    exact (h1.seq (h2.seq h3)).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))

private theorem execRowProg_step_run (p : BinaryMachine.Program) (repush : Bool) (q : Nat)
    (row : List BinaryMachine.Instruction) (hrow : p[q]? = some row)
    (c : BinaryMachine.Config) (hcq : c.1 = q) (f : Word) :
    match BinaryMachine.step p c with
    | some c' =>
        RRun (execRowProg p.length repush q row)
          (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f [])
          (bmStateR (if repush then true :: f else f) c')
          (p.length + 9) (2 * (c.2.1.length + 1 + c.2.2.2.length) + p.length + f.length + 4)
    | none =>
        RRun (execRowProg p.length repush q row)
          (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f [])
          (bmStateR [] c)
          (p.length + 9) (2 * (c.2.1.length + 1 + c.2.2.2.length) + p.length + f.length + 4) := by
  have hs_len : (encSym c.2.2.1).length = 2 := by
    cases c.2.2.1 with | none => rfl | some b => cases b <;> rfl
  have hq_lt : q < p.length := List.getElem?_eq_some_iff.mp hrow |>.1
  cases hs : BinaryMachine.step p c with
  | some c' =>
      have hs' := hs
      unfold BinaryMachine.step BinaryMachine.lookup at hs'
      rw [hcq, hrow, Option.bind_some] at hs'
      obtain ⟨ins, hins, hbind⟩ := Option.bind_eq_some_iff.mp hs'
      split_ifs at hbind with hlt
      obtain ⟨t', ha, rfl⟩ := Option.map_eq_some_iff.mp hbind
      dsimp only
      have hbr : RRun
          (match c.2.2.1 with
            | none => simActionProg p.length repush q none (row[Encodable.encode (none : BinaryMachine.Symbol)]?)
            | some false => simActionProg p.length repush q (some false)
                (row[Encodable.encode (some false : BinaryMachine.Symbol)]?)
            | some true => simActionProg p.length repush q (some true)
                (row[Encodable.encode (some true : BinaryMachine.Symbol)]?))
          (supd (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f []) ir1 [])
          (bmStateR (if repush then true :: f else f) (ins.1, t'))
          (p.length + 7) (2 * (c.2.1.length + 1 + c.2.2.2.length) + p.length + f.length + 4) := by
        rw [supd_setR6_1, sym_match_eq c.2.2.1 (fun s => simActionProg p.length repush q s (row[Encodable.encode s]?)),
          hins]
        simp only [simActionProg, hlt, ↓reduceIte]
        have hql : ins.1 ≤ p.length := Nat.le_of_lt hlt
        by_cases h1 : ins.2 = 1
        · simp only [BinaryMachine.action, h1, ↓reduceIte] at ha ⊢
          have hm := simAction_move_run p.length repush ins.1 hql 1 (Or.inl rfl) c.2 t'
            (by simpa [BinaryMachine.action] using ha) f
          simp only [↓reduceIte] at hm; exact hm
        · by_cases h2 : ins.2 = 2
          · simp only [BinaryMachine.action, h2, ↓reduceIte] at ha ⊢
            have hm := simAction_move_run p.length repush ins.1 hql 2 (Or.inr rfl) c.2 t'
              (by simpa [BinaryMachine.action] using ha) f
            simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hm; exact hm
          · by_cases h3 : ins.2 = 3
            · simp only [BinaryMachine.action, h3, ↓reduceIte] at ha ⊢; cases ha
              exact (simAction_write_run p.length repush ins.1 hql c.2.1 c.2.2.2 none f).mono (by omega) (by omega)
            · by_cases h4 : ins.2 = 4
              · simp only [BinaryMachine.action, h4, ↓reduceIte] at ha ⊢; cases ha
                exact (simAction_write_run p.length repush ins.1 hql c.2.1 c.2.2.2 (some false) f).mono
                  (by omega) (by omega)
              · by_cases h5 : ins.2 = 5
                · simp only [BinaryMachine.action, h5, ↓reduceIte] at ha ⊢; cases ha
                  exact (simAction_write_run p.length repush ins.1 hql c.2.1 c.2.2.2 (some true) f).mono
                    (by omega) (by omega)
                · simp [BinaryMachine.action, h1, h2, h3, h4, h5] at ha
      have hpop := popSymR_run_cons c.2.2.1 []
        (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f [])
        (bmStateR (if repush then true :: f else f) (ins.1, t'))
        (by rw [setR6_1, List.append_nil]) hbr
      rw [rtotalLen_setR6, encSymList_len, hs_len, encSymList_len, List.length_nil] at hpop
      exact hpop.mono (by omega) (max_le (by omega) (by omega))
  | none =>
      dsimp only
      have hbr : RRun
          (match c.2.2.1 with
            | none => simActionProg p.length repush q none (row[Encodable.encode (none : BinaryMachine.Symbol)]?)
            | some false => simActionProg p.length repush q (some false)
                (row[Encodable.encode (some false : BinaryMachine.Symbol)]?)
            | some true => simActionProg p.length repush q (some true)
                (row[Encodable.encode (some true : BinaryMachine.Symbol)]?))
          (supd (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f []) ir1 [])
          (bmStateR [] c)
          (p.length + 3) (2 * (c.2.1.length + 1 + c.2.2.2.length) + p.length + f.length + 2) := by
        rw [supd_setR6_1, sym_match_eq c.2.2.1 (fun s => simActionProg p.length repush q s (row[Encodable.encode s]?))]
        have hhalt := simAction_halt_run p.length q (Nat.le_of_lt hq_lt) c hcq f
        rcases hlk : row[Encodable.encode c.2.2.1]? with _ | ins
        · simpa [simActionProg] using hhalt
        · have hb : simActionProg p.length repush q c.2.2.1 (some ins) =
              .seq (pushSymR ir1 c.2.2.1) (.seq (pushConstR ir3 (List.replicate q false)) (.clear ir4)) := by
            unfold simActionProg
            by_cases hlt : ins.1 < p.length
            · have hne : ∀ op, op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 → ins.2 ≠ op := fun op hop heq => by
                subst heq
                have hs_ne : BinaryMachine.step p c ≠ none := by
                  unfold BinaryMachine.step BinaryMachine.lookup
                  rw [hcq, hrow, Option.bind_some, hlk]; simp only [Option.bind_some, hlt, ↓reduceIte]
                  rcases hop with h | h | h | h | h <;> simp [BinaryMachine.action, h]
                exact hs_ne hs
              simp [hlt, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
                hne 4 (by decide), hne 5 (by decide)]
            · simp [hlt]
          rw [hb]; exact hhalt
      have hpop := popSymR_run_cons c.2.2.1 []
        (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f [])
        (bmStateR [] c) (by rw [setR6_1, List.append_nil]) hbr
      rw [rtotalLen_setR6, encSymList_len, hs_len, encSymList_len, List.length_nil] at hpop
      exact hpop.mono (by omega) (max_le (by omega) (by omega))

private theorem dispatchQProg_run (p : BinaryMachine.Program) (repush : Bool) :
    ∀ (rows : BinaryMachine.Program) (i : Nat), i ≤ p.length → rows = p.drop i →
      ∀ (c : BinaryMachine.Config) (f : Word), i ≤ c.1 →
      match BinaryMachine.step p c with
      | some c' =>
          RRun (dispatchQProg p.length repush rows i)
            (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
              (List.replicate (c.1 - i) false) f [])
            (bmStateR (if repush then true :: f else f) c')
            (rows.length + p.length + 9)
            (2 * (c.2.1.length + 1 + c.2.2.2.length) + max c.1 p.length + f.length + 4)
      | none =>
          RRun (dispatchQProg p.length repush rows i)
            (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
              (List.replicate (c.1 - i) false) f [])
            (bmStateR [] c)
            (rows.length + p.length + 9)
            (2 * (c.2.1.length + 1 + c.2.2.2.length) + max c.1 p.length + f.length + 4)
  | [], i, hi, hrows, c, f, hci => by
      have hip : i = p.length := (Nat.le_antisymm hi (List.drop_eq_nil_iff.mp hrows.symm))
      subst hip
      have hs_none : BinaryMachine.step p c = none := by
        unfold BinaryMachine.step BinaryMachine.lookup
        rw [List.getElem?_eq_none hci]
        rfl
      rw [hs_none]
      have hs_len : (encSym c.2.2.1).length = 2 := by
        cases c.2.2.1 with | none => rfl | some b => cases b <;> rfl
      have h1 := pushConstR_run ir3 (List.replicate p.length false)
        (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
          (List.replicate (c.1 - p.length) false) f [])
      rw [setR6_3, supd_setR6_3, ← List.replicate_add, show p.length + (c.1 - p.length) = c.1 by omega,
        rtotalLen_setR6, encSymList_len, hs_len, encSymList_len] at h1
      simp only [List.length_replicate, List.length_nil] at h1
      have h2 := RRun.clear ir4
        (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
          (List.replicate c.1 false) f [])
      rw [supd_setR6_4, rtotalLen_setR6, encSymList_len, hs_len, encSymList_len] at h2
      simp only [List.length_replicate, List.length_nil] at h2
      have hres : RRun (dispatchQProg p.length repush [] p.length)
          (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
            (List.replicate (c.1 - p.length) false) f [])
          (bmStateR [] c)
          (([] : BinaryMachine.Program).length + p.length + 9)
          (2 * (c.2.1.length + 1 + c.2.2.2.length) + max c.1 p.length + f.length + 4) := by
        exact (h1.seq h2).mono (by simp only [List.length_nil]; omega) (max_le (by omega) (by omega))
      exact hres
  | row :: rest, i, hi, hrows, c, f, hci => by
      have hs_len : (encSym c.2.2.1).length = 2 := by
        cases c.2.2.1 with | none => rfl | some b => cases b <;> rfl
      have hrow_p : p[i]? = some row := by
        have h0 := congrArg (·[0]?) hrows
        simpa [List.getElem?_drop] using h0.symm
      by_cases heq : c.1 = i
      · have hzero : c.1 - i = 0 := by omega
        have hr0 := execRowProg_step_run p repush i row hrow_p c heq f
        rw [hzero, List.replicate_zero]
        cases hs : BinaryMachine.step p c <;>
          (rw [hs] at hr0
           have hpb : RRun (dispatchQProg p.length repush (row :: rest) i)
               (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f [])
               _ (p.length + 10)
               (max (rtotalLen (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f []))
                 (2 * (c.2.1.length + 1 + c.2.2.2.length) + p.length + f.length + 4)) :=
             RRun.popBitNil
               (setR6_3 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] f []) hr0
           rw [rtotalLen_setR6, encSymList_len, hs_len, encSymList_len, List.length_nil] at hpb
           exact hpb.mono (by simp only [List.length_cons]; omega) (max_le (by omega) (by omega)))
      · have hlt : i + 1 ≤ c.1 := by omega
        have hsucc : c.1 - i = (c.1 - (i + 1)) + 1 := by omega
        have hi1 : i + 1 ≤ p.length := List.getElem?_eq_some_iff.mp hrow_p |>.1
        have hrest_eq : rest = p.drop (i + 1) := by
          have htl := congrArg List.tail hrows
          have hdt : (p.drop i).tail = p.drop (i + 1) := by
            rw [← List.drop_one, List.drop_drop, Nat.add_comm]
          simpa [hdt] using htl
        have ih := dispatchQProg_run p repush rest (i + 1) hi1 hrest_eq c f hlt
        cases hs : BinaryMachine.step p c <;>
          (rw [hs] at ih
           have hpb : RRun (dispatchQProg p.length repush (row :: rest) i)
               (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
                 (List.replicate (c.1 - i) false) f [])
               _ (rest.length + p.length + 10)
               (max (rtotalLen (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
                 (List.replicate (c.1 - i) false) f []))
                 (2 * (c.2.1.length + 1 + c.2.2.2.length) + max c.1 p.length + f.length + 4)) :=
             RRun.popBitCons (b := false) (bs := List.replicate (c.1 - (i + 1)) false)
               (by rw [setR6_3, hsucc, List.replicate_succ]) (by rw [supd_setR6_3]; exact ih)
           rw [rtotalLen_setR6, encSymList_len, hs_len, encSymList_len, List.length_replicate,
             List.length_nil] at hpb
           exact hpb.mono (by simp only [List.length_cons]; omega) (max_le (by omega) (by omega)))

private theorem whilePop_bmSim_halting_run (p : BinaryMachine.Program) (S : Nat) :
    ∀ (t : Nat) (c final : BinaryMachine.Config),
      Executes (BinaryMachine.step p) c t final →
      BinaryMachine.step p final = none →
      (∀ k ≤ t, ∀ mid, Executes (BinaryMachine.step p) c k mid →
        mid.2.1.length + 1 + mid.2.2.2.length ≤ S ∧ mid.1 ≤ p.length) →
      RRun (.whilePop ir4 (dispatchQProg p.length true p 0) (dispatchQProg p.length true p 0))
        (bmStateR [true] c) (bmStateR [] final)
        ((2 * p.length + 10) * (t + 1) + 1)
        (2 * S + p.length + 6)
  | 0, c, final, hex, hhalt, hinv => by
      obtain rfl : c = final := by cases hex; rfl
      have hs := dispatchQProg_run p true p 0 (Nat.zero_le _) rfl c [] (Nat.zero_le _)
      rw [hhalt] at hs
      have h0 := hinv 0 le_rfl c (Executes.refl c)
      have hfin := RRun.whileNil (r := ir4) (p0 := dispatchQProg p.length true p 0)
        (p1 := dispatchQProg p.length true p 0)
        (setR6_4 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
          (List.replicate c.1 false) [] [])
      change RRun _ (bmStateR [] c) (bmStateR [] c) 1 (rtotalLen (bmStateR [] c)) at hfin
      rw [rtotalLen_bmStateR] at hfin
      have hw := RRun.whileCons (setR6_4 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
          (List.replicate c.1 false) [true] [])
        (by
          rw [supd_setR6_4]
          simpa [bmStateR, Nat.sub_zero] using hs) hfin
      change RRun _ (bmStateR [true] c) (bmStateR [] c) _ (max (rtotalLen (bmStateR [true] c)) _) at hw
      rw [rtotalLen_bmStateR] at hw
      simp only [List.length_nil, List.length_singleton] at hw
      exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  | t + 1, c, final, .next (c' := mid) hstep hrest, hhalt, hinv => by
      have hs := dispatchQProg_run p true p 0 (Nat.zero_le _) rfl c [] (Nat.zero_le _)
      rw [hstep] at hs
      have h0 := hinv 0 (Nat.zero_le _) c (Executes.refl c)
      have hinv' : ∀ k ≤ t, ∀ m', Executes (BinaryMachine.step p) mid k m' →
          m'.2.1.length + 1 + m'.2.2.2.length ≤ S ∧ m'.1 ≤ p.length := by
        intro k hk m' hm'
        exact hinv (k + 1) (by omega) m' (Executes.next hstep hm')
      have ih := whilePop_bmSim_halting_run p S t mid final hrest hhalt hinv'
      have hw := RRun.whileCons (setR6_4 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
          (List.replicate c.1 false) [true] [])
        (by
          rw [supd_setR6_4]
          simpa [bmStateR, Nat.sub_zero] using hs) ih
      change RRun _ (bmStateR [true] c) (bmStateR [] final) _ (max (rtotalLen (bmStateR [true] c)) _) at hw
      rw [rtotalLen_bmStateR] at hw
      simp only [List.length_singleton] at hw
      refine hw.mono ?_ (max_le (by omega) (max_le (by omega) (by omega)))
      have hmul : (2 * p.length + 10) * (t + 1 + 1) =
          (2 * p.length + 10) * (t + 1) + (2 * p.length + 10) := by ring
      omega

private theorem whilePop_bmSim_clocked_run (p : BinaryMachine.Program) :
    ∀ (fuel : Nat) (c : BinaryMachine.Config),
      c.1 ≤ p.length →
      RRun (.whilePop ir4 (dispatchQProg p.length false p 0) (dispatchQProg p.length false p 0))
        (bmStateR (List.replicate fuel true) c)
        (bmStateR [] (BinaryMachine.boundedRun p fuel c).1)
        ((2 * p.length + 10) * (fuel + 1) + 1)
        (2 * (c.2.1.length + 1 + c.2.2.2.length + fuel) + p.length + fuel + 6)
  | 0, c, hq => by
      simp only [List.replicate_zero, BinaryMachine.boundedRun]
      have hw := RRun.whileNil (r := ir4) (p0 := dispatchQProg p.length false p 0)
        (p1 := dispatchQProg p.length false p 0)
        (setR6_4 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
          (List.replicate c.1 false) [] [])
      change RRun _ (bmStateR [] c) (bmStateR [] c) 1 (rtotalLen (bmStateR [] c)) at hw
      rw [rtotalLen_bmStateR] at hw
      simp only [List.length_nil] at hw
      exact hw.mono (by omega) (by omega)
  | fuel + 1, c, hq => by
      have hs := dispatchQProg_run p false p 0 (Nat.zero_le _) rfl c (List.replicate fuel true)
        (Nat.zero_le _)
      rw [BinaryMachine.boundedRun_eq]
      simp only [PNP.ClockedSearch.run]
      cases hstep : BinaryMachine.step p c with
      | none =>
          rw [hstep] at hs
          have hfin := RRun.whileNil (r := ir4) (p0 := dispatchQProg p.length false p 0)
            (p1 := dispatchQProg p.length false p 0)
            (setR6_4 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
              (List.replicate c.1 false) [] [])
          change RRun _ (bmStateR [] c) (bmStateR [] c) 1 (rtotalLen (bmStateR [] c)) at hfin
          rw [rtotalLen_bmStateR] at hfin
          simp only [List.length_nil] at hfin
          have hw := RRun.whileCons (setR6_4 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
              (List.replicate c.1 false) (List.replicate (fuel + 1) true) [])
            (by
              rw [supd_setR6_4]
              simpa [bmStateR, Nat.sub_zero, List.replicate_succ] using hs) hfin
          change RRun _ (bmStateR (List.replicate (fuel + 1) true) c) (bmStateR [] c) _
            (max (rtotalLen (bmStateR (List.replicate (fuel + 1) true) c)) _) at hw
          rw [rtotalLen_bmStateR] at hw
          simp only [List.length_replicate] at hw
          refine hw.mono ?_ (max_le (by omega) (max_le (by omega) (by omega)))
          have hmul : (2 * p.length + 10) * (fuel + 1 + 1) =
              (2 * p.length + 10) * (fuel + 1) + (2 * p.length + 10) := by ring
          omega
      | some c' =>
          rw [hstep] at hs
          have hc' : c'.1 ≤ p.length ∧ c'.2.1.length + c'.2.2.2.length ≤ c.2.1.length + c.2.2.2.length + 1 := by
            unfold BinaryMachine.step at hstep
            obtain ⟨ins, _, hbind⟩ := Option.bind_eq_some_iff.mp hstep
            split_ifs at hbind with hlt
            obtain ⟨t', ha, rfl⟩ := Option.map_eq_some_iff.mp hbind
            exact ⟨Nat.le_of_lt hlt, bm_action_len_le ha⟩
          have ih := whilePop_bmSim_clocked_run p fuel c' hc'.1
          rw [BinaryMachine.boundedRun_eq] at ih
          have hw := RRun.whileCons (setR6_4 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
              (List.replicate c.1 false) (List.replicate (fuel + 1) true) [])
            (by
              rw [supd_setR6_4]
              simpa [bmStateR, Nat.sub_zero, List.replicate_succ] using hs) ih
          change RRun _ (bmStateR (List.replicate (fuel + 1) true) c) _ _
            (max (rtotalLen (bmStateR (List.replicate (fuel + 1) true) c)) _) at hw
          rw [rtotalLen_bmStateR] at hw
          simp only [List.length_replicate] at hw
          refine hw.mono ?_ (max_le (by omega) (max_le (by omega) (by omega)))
          have hmul : (2 * p.length + 10) * (fuel + 1 + 1) =
              (2 * p.length + 10) * (fuel + 1) + (2 * p.length + 10) := by ring
          omega

private theorem readHaltRowProg_run (row : List BinaryMachine.Instruction)
    (l r r3 : Word) (hd : BinaryMachine.Symbol) :
    RRun (readHaltRowProg row)
      (setR6 l (encSym hd) r r3 [] [])
      (setR6 l [] r r3 []
        (match hd, row[Encodable.encode hd]? with
         | some b, some ins => if ins.2 = 0 then [b] else []
         | _, _ => []))
      4 (l.length + 2 + r.length + r3.length + 1) := by
  have hnop : RRun .nop (setR6 l [] r r3 [] []) (setR6 l [] r r3 [] []) 2
      (l.length + r.length + r3.length + 1) := by
    have h0 := RRun.nop (setR6 l [] r r3 [] [])
    rw [rtotalLen_setR6] at h0; simp only [List.length_nil] at h0
    exact h0.mono (by decide) (by omega)
  have hbr : RRun
      (match hd with
        | none => readHaltSymProg row none
        | some false => readHaltSymProg row (some false)
        | some true => readHaltSymProg row (some true))
      (supd (setR6 l (encSym hd) r r3 [] []) ir1 [])
      (setR6 l [] r r3 []
        (match hd, row[Encodable.encode hd]? with
         | some b, some ins => if ins.2 = 0 then [b] else []
         | _, _ => []))
      2 (l.length + r.length + r3.length + 1) := by
    rw [supd_setR6_1, sym_match_eq hd (readHaltSymProg row)]
    cases hd with
    | none => exact hnop
    | some b =>
        cases hlk : row[Encodable.encode (some b : BinaryMachine.Symbol)]? with
        | none => dsimp only [readHaltSymProg]; rw [hlk]; exact hnop
        | some ins =>
            by_cases h0 : ins.2 = 0
            · have hp := RRun.pushBit ir5 b (setR6 l [] r r3 [] [])
              rw [setR6_5, supd_setR6_5, rtotalLen_setR6] at hp
              simp only [readHaltSymProg, hlk, h0, ↓reduceIte, List.length_nil] at hp ⊢
              exact hp.mono (by decide) (by omega)
            · simp only [readHaltSymProg, hlk, h0, ↓reduceIte]; exact hnop
  have hpop := popSymR_run_cons hd [] (setR6 l (encSym hd) r r3 [] []) _
    (by rw [setR6_1, List.append_nil]) hbr
  have hs : (encSym hd).length = 2 := by cases hd with | none => rfl | some b => cases b <;> rfl
  rw [rtotalLen_setR6, hs] at hpop; simp only [List.length_nil] at hpop
  exact hpop.mono (by omega) (max_le (by omega) (by omega))

private theorem readHaltProg_run (p : BinaryMachine.Program) :
    ∀ (rows : BinaryMachine.Program) (i : Nat), i ≤ p.length → rows = p.drop i →
      ∀ (c : BinaryMachine.Config), i ≤ c.1 →
      ∃ r1' r3' : Word, r1'.length ≤ 2 ∧ r3'.length ≤ c.1 - i ∧
        RRun (readHaltProg rows)
          (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
            (List.replicate (c.1 - i) false) [] [])
          (setR6 (encSymList c.2.1) r1' (encSymList c.2.2.2) r3' []
            (match BinaryMachine.haltOutput p c with | some b => [b] | none => []))
          (rows.length + 4)
          (2 * c.2.1.length + 2 + 2 * c.2.2.2.length + (c.1 - i) + 1)
  | [], i, hi, hrows, c, hci => by
      have hip : i = p.length := Nat.le_antisymm hi (List.drop_eq_nil_iff.mp hrows.symm)
      subst hip
      have hh : BinaryMachine.haltOutput p c = none := by
        unfold BinaryMachine.haltOutput BinaryMachine.lookup
        rw [List.getElem?_eq_none hci]; rfl
      rw [hh]
      have hs : (encSym c.2.2.1).length = 2 := by
        cases c.2.2.1 with | none => rfl | some b => cases b <;> rfl
      refine ⟨encSym c.2.2.1, List.replicate (c.1 - p.length) false, hs.le,
        (List.length_replicate ..).le, ?_⟩
      have hn := RRun.nop (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
        (List.replicate (c.1 - p.length) false) [] [])
      rw [rtotalLen_setR6, encSymList_len, hs, encSymList_len, List.length_replicate,
        List.length_nil] at hn
      exact hn.mono (by simp only [List.length_nil]; omega) (by omega)
  | row :: rest, i, hi, hrows, c, hci => by
      have hs : (encSym c.2.2.1).length = 2 := by
        cases c.2.2.1 with | none => rfl | some b => cases b <;> rfl
      have hrow_p : p[i]? = some row := by
        have h0 := congrArg (·[0]?) hrows
        simpa [List.getElem?_drop] using h0.symm
      by_cases heq : c.1 = i
      · have hzero : c.1 - i = 0 := by omega
        have hhalt_eq : BinaryMachine.haltOutput p c =
            (match c.2.2.1, row[Encodable.encode c.2.2.1]? with
              | some b, some ins => if ins.2 = 0 then some b else none
              | _, _ => none) := by
          unfold BinaryMachine.haltOutput BinaryMachine.lookup
          rw [heq, hrow_p, Option.bind_some]
          cases hlk : row[Encodable.encode c.2.2.1]? with
          | none => cases c.2.2.1 <;> rfl
          | some ins =>
              cases c.2.2.1 with
              | none => simp only [Option.bind_some, ite_self]
              | some b => by_cases h0 : ins.2 = 0 <;> simp [h0]
        have hrow_r := readHaltRowProg_run row (encSymList c.2.1) (encSymList c.2.2.2) [] c.2.2.1
        rw [encSymList_len, encSymList_len] at hrow_r
        simp only [List.length_nil, Nat.add_zero] at hrow_r
        have hmatch_eq : (match BinaryMachine.haltOutput p c with | some b => [b] | none => []) =
            (match c.2.2.1, row[Encodable.encode c.2.2.1]? with
              | some b, some ins => if ins.2 = 0 then [b] else []
              | _, _ => []) := by
          rw [hhalt_eq]
          cases c.2.2.1 with
          | none => rfl
          | some b =>
              cases hlk : row[Encodable.encode (some b : BinaryMachine.Symbol)]? with
              | none => rfl
              | some ins => by_cases h0 : ins.2 = 0 <;> simp [h0]
        rw [hzero, List.replicate_zero, hmatch_eq]
        have hpb : RRun (readHaltProg (row :: rest))
            (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] [] [])
            (setR6 (encSymList c.2.1) [] (encSymList c.2.2.2) [] []
              (match c.2.2.1, row[Encodable.encode c.2.2.1]? with
               | some b, some ins => if ins.2 = 0 then [b] else []
               | _, _ => []))
            5
            (max (rtotalLen (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] [] []))
              (2 * c.2.1.length + 2 + 2 * c.2.2.2.length + 1)) :=
          RRun.popBitNil
            (setR6_3 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2) [] [] []) hrow_r
        rw [rtotalLen_setR6, encSymList_len, hs, encSymList_len] at hpb
        simp only [List.length_nil] at hpb
        exact ⟨[], [], by simp, by simp, hpb.mono (by simp only [List.length_cons]; omega)
          (max_le (by omega) (by omega))⟩
      · have hlt : i + 1 ≤ c.1 := by omega
        have hsucc : c.1 - i = (c.1 - (i + 1)) + 1 := by omega
        have hi1 : i + 1 ≤ p.length := List.getElem?_eq_some_iff.mp hrow_p |>.1
        have hrest_eq : rest = p.drop (i + 1) := by
          have htl := congrArg List.tail hrows
          have hdt : (p.drop i).tail = p.drop (i + 1) := by
            rw [← List.drop_one, List.drop_drop, Nat.add_comm]
          simpa [hdt] using htl
        obtain ⟨r1', r3', hr1, hr3, ih⟩ := readHaltProg_run p rest (i + 1) hi1 hrest_eq c hlt
        have hpb : RRun (readHaltProg (row :: rest))
            (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
              (List.replicate (c.1 - i) false) [] [])
            _ (rest.length + 5)
            (max (rtotalLen (setR6 (encSymList c.2.1) (encSym c.2.2.1) (encSymList c.2.2.2)
              (List.replicate (c.1 - i) false) [] []))
              (2 * c.2.1.length + 2 + 2 * c.2.2.2.length + (c.1 - (i + 1)) + 1)) :=
          RRun.popBitCons (b := false) (bs := List.replicate (c.1 - (i + 1)) false)
            (by rw [setR6_3, hsucc, List.replicate_succ]) (by rw [supd_setR6_3]; exact ih)
        rw [rtotalLen_setR6, encSymList_len, hs, encSymList_len, List.length_replicate] at hpb
        simp only [List.length_nil] at hpb
        exact ⟨r1', r3', hr1, by omega, hpb.mono (by simp only [List.length_cons]; omega)
          (max_le (by omega) (by omega))⟩

private theorem simFinishProg_run (a b c d e : Word) (res : Option Bool) :
    RRun simFinishProg (setR6 a b c d e (match res with | some z => [z] | none => []))
      (setR6 [res.getD false] [] [] [] [] []) 7
      (a.length + b.length + c.length + d.length + e.length + 2) := by
  let f := match res with | some z => [z] | none => []
  have hflen : f.length ≤ 1 := by cases res <;> simp [f]
  have hc0 := RRun.clear ir0 (setR6 a b c d e f); rw [supd_setR6_0, rtotalLen_setR6] at hc0
  have hc1 := RRun.clear ir1 (setR6 [] b c d e f); rw [supd_setR6_1, rtotalLen_setR6] at hc1
  have hc2 := RRun.clear ir2 (setR6 [] [] c d e f); rw [supd_setR6_2, rtotalLen_setR6] at hc2
  have hc3 := RRun.clear ir3 (setR6 [] [] [] d e f); rw [supd_setR6_3, rtotalLen_setR6] at hc3
  have hc4 := RRun.clear ir4 (setR6 [] [] [] [] e f); rw [supd_setR6_4, rtotalLen_setR6] at hc4
  have hp5 : RRun (.popBit ir5 (.pushBit ir0 false) (.pushBit ir0 false) (.pushBit ir0 true))
      (setR6 [] [] [] [] [] f) (setR6 [res.getD false] [] [] [] [] []) 2 2 := by
    have hp := RRun.pushBit ir0 (res.getD false) (setR6 [] [] [] [] [] [])
    rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at hp
    cases res with
    | none =>
        have hpb := RRun.popBitNil (p0 := .pushBit ir0 false) (p1 := .pushBit ir0 true)
          (setR6_5 [] [] [] [] [] []) hp
        rw [rtotalLen_setR6] at hpb; exact hpb.mono (by decide) (by simp)
    | some z =>
        cases z with
        | false =>
            have hpb := RRun.popBitCons (pN := .pushBit ir0 false) (p0 := .pushBit ir0 false)
              (p1 := .pushBit ir0 true) (b := false) (bs := [])
              (setR6_5 [] [] [] [] [] [false]) (by rw [supd_setR6_5]; exact hp)
            rw [rtotalLen_setR6] at hpb; exact hpb.mono (by decide) (by simp)
        | true =>
            have hpb := RRun.popBitCons (pN := .pushBit ir0 false) (p0 := .pushBit ir0 false)
              (p1 := .pushBit ir0 true) (b := true) (bs := [])
              (setR6_5 [] [] [] [] [] [true]) (by rw [supd_setR6_5]; exact hp)
            rw [rtotalLen_setR6] at hpb; exact hpb.mono (by decide) (by simp)
  simp only [List.length_nil] at hc0 hc1 hc2 hc3 hc4
  change RRun simFinishProg (setR6 a b c d e f) _ 7 _
  refine (hc0.seq (hc1.seq (hc2.seq (hc3.seq (hc4.seq hp5))))).mono (by omega) ?_
  exact max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))))

/-- Universal halting simulation theorem for `bmSimProgR p true`: whenever `p` halts on input `x`
within `t` transitions visiting only `SpaceBounded S` configurations, `bmSimProgR p true` runs
from `initRState 5 x` to `setR6 [(BinaryMachine.haltOutput p final).getD false] [] [] [] [] []`
in `(2 * p.length + 10) * (t + 1) + 3 * x.length + p.length + 20` steps and peak space
`2 * max S x.length + p.length + 8`. -/
theorem bmSimProgR_halting_run (p : BinaryMachine.Program) (S t : Nat) (x : Word)
    (final : BinaryMachine.Config)
    (hex : Executes (BinaryMachine.step p) (BinaryMachine.initial x) t final)
    (hhalt : BinaryMachine.step p final = none)
    (hinv : ∀ k ≤ t, ∀ mid, Executes (BinaryMachine.step p) (BinaryMachine.initial x) k mid →
      mid.2.1.length + 1 + mid.2.2.2.length ≤ S ∧ mid.1 ≤ p.length) :
    RRun (bmSimProgR p true) (initRState 5 x)
      (setR6 [(BinaryMachine.haltOutput p final).getD false] [] [] [] [] [])
      ((2 * p.length + 10) * (t + 1) + 3 * x.length + p.length + 20)
      (2 * max S x.length + p.length + 8) := by
  rw [initRState5_eq]
  have h0 := RRun.pushBit ir4 true (setR6 x [] [] [] [] [])
  rw [setR6_4, supd_setR6_4, rtotalLen_setR6] at h0
  simp only [List.length_nil] at h0
  have h1 := initBMTapeProg_run x [true]
  simp only [List.length_singleton] at h1
  have h2 := whilePop_bmSim_halting_run p S t (BinaryMachine.initial x) final hex hhalt hinv
  have hfin_q := (hinv t le_rfl final hex).2
  have hfin_s := (hinv t le_rfl final hex).1
  obtain ⟨r1', r3', hr1, hr3, h3⟩ := readHaltProg_run p p 0 (Nat.zero_le _) rfl final (Nat.zero_le _)
  simp only [Nat.sub_zero] at h3 hr3
  have h4 := simFinishProg_run (encSymList final.2.1) r1' (encSymList final.2.2.2) r3' []
    (BinaryMachine.haltOutput p final)
  rw [encSymList_len, encSymList_len] at h4
  have h34 : RRun (.seq (readHaltProg p) simFinishProg) (bmStateR [] final)
      (setR6 [(BinaryMachine.haltOutput p final).getD false] [] [] [] [] [])
      (p.length + 11) (2 * S + p.length + 8) := by
    refine (h3.seq h4).mono (by omega) (max_le ?_ ?_) <;> ((try simp only [List.length_nil]); omega)
  exact ((h0.seq h1).seq (h2.seq h34)).mono (by omega)
    (max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega)))

/-- Universal clocked simulation theorem for `bmSimProgR p false`: starting with input `x` in
register `0` and unary fuel `List.replicate fuel true` in register `4`, `bmSimProgR p false`
computes `[(BinaryMachine.evaluate p x fuel == some true)]` in
`(2 * p.length + 10) * (fuel + 1) + 3 * x.length + p.length + 19` steps and peak space
`2 * (x.length + 1 + fuel) + p.length + fuel + 10`. -/
theorem bmSimProgR_clocked_run (p : BinaryMachine.Program) (fuel : Nat) (x : Word) :
    RRun (bmSimProgR p false) (setR6 x [] [] [] (List.replicate fuel true) [])
      (setR6 [(BinaryMachine.evaluate p x fuel == some true)] [] [] [] [] [])
      ((2 * p.length + 10) * (fuel + 1) + 3 * x.length + p.length + 19)
      (2 * (x.length + 1 + fuel) + p.length + fuel + 10) := by
  have h1 := initBMTapeProg_run x (List.replicate fuel true)
  simp only [List.length_replicate] at h1
  have hinit_len : (BinaryMachine.initial x).2.1.length + 1 + (BinaryMachine.initial x).2.2.2.length ≤
      x.length + 1 := by
    cases x <;> simp [BinaryMachine.initial]; omega
  have h2 := whilePop_bmSim_clocked_run p fuel (BinaryMachine.initial x) (Nat.zero_le _)
  let final := (BinaryMachine.boundedRun p fuel (BinaryMachine.initial x)).1
  have hfin_b := bm_boundedRun_tape_len_le p x fuel
  change final.1 ≤ p.length ∧ final.2.1.length + final.2.2.2.length ≤ x.length + fuel at hfin_b
  obtain ⟨hf1, hf2⟩ := hfin_b
  obtain ⟨r1', r3', hr1, hr3, h3⟩ := readHaltProg_run p p 0 (Nat.zero_le _) rfl final (Nat.zero_le _)
  simp only [Nat.sub_zero] at h3 hr3
  have h4 := simFinishProg_run (encSymList final.2.1) r1' (encSymList final.2.2.2) r3' []
    (BinaryMachine.haltOutput p final)
  rw [encSymList_len, encSymList_len] at h4
  have hres : (BinaryMachine.haltOutput p final).getD false =
      (BinaryMachine.evaluate p x fuel == some true) := by
    change (BinaryMachine.evaluate p x fuel).getD false = (BinaryMachine.evaluate p x fuel == some true)
    cases BinaryMachine.evaluate p x fuel with
    | none => rfl
    | some b => cases b <;> rfl
  rw [hres] at h4
  have h34 : RRun (.seq (readHaltProg p) simFinishProg) (bmStateR [] final)
      (setR6 [(BinaryMachine.evaluate p x fuel == some true)] [] [] [] [] [])
      (p.length + 11) (2 * (x.length + 1 + fuel) + p.length + fuel + 10) := by
    refine (h3.seq h4).mono (by omega) (max_le ?_ ?_) <;> ((try simp only [List.length_nil]); omega)
  exact (h1.seq (h2.seq h34)).mono (by omega)
    (max_le (by omega) (max_le (by omega) (by omega)))

/-- Self-delimiting pairing routine computing `pairWord a b` in register `0` from `a, b`. -/
def makePairR : RProg 6 :=
  .seq (.whilePop ir0 (.seq (.pushBit ir2 false) (.pushBit ir3 true))
          (.seq (.pushBit ir2 true) (.pushBit ir3 true))) <|
  .seq (.revMove ir2 ir0) <|
  .seq (.appendTo ir0 ir1) <|
  .seq (.clear ir0) <|
  .seq (.pushBit ir1 false) <|
  .seq (.appendTo ir3 ir1) <|
  .seq (.clear ir3) <|
  .seq (.copyTo ir1 ir0) (.clear ir1)

private theorem whilePop_makePair_run :
    ∀ (a b r2 r3 r4 r5 : Word),
      RRun (.whilePop ir0 (.seq (.pushBit ir2 false) (.pushBit ir3 true))
              (.seq (.pushBit ir2 true) (.pushBit ir3 true)))
        (setR6 a b r2 r3 r4 r5)
        (setR6 [] b (a.reverse ++ r2) (List.replicate a.length true ++ r3) r4 r5)
        (3 * a.length + 1)
        (2 * a.length + b.length + r2.length + r3.length + r4.length + r5.length)
  | [], b, r2, r3, r4, r5 => by
      simpa [rtotalLen_setR6] using
        (RRun.whileNil (setR6_0 [] b r2 r3 r4 r5)).mono le_rfl (by simp [rtotalLen_setR6])
  | bit :: bs, b, r2, r3, r4, r5 => by
      have h1 := RRun.pushBit ir2 bit (setR6 bs b r2 r3 r4 r5)
      rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at h1
      have h2 := RRun.pushBit ir3 true (setR6 bs b (bit :: r2) r3 r4 r5)
      rw [setR6_3, supd_setR6_3, rtotalLen_setR6] at h2
      simp only [List.length_cons] at h1 h2
      have hbody : RRun (if bit then (.seq (.pushBit ir2 true) (.pushBit ir3 true))
            else (.seq (.pushBit ir2 false) (.pushBit ir3 true)))
          (supd (setR6 (bit :: bs) b r2 r3 r4 r5) ir0 bs)
          (setR6 bs b (bit :: r2) (true :: r3) r4 r5)
          2 (bs.length + b.length + r2.length + r3.length + r4.length + r5.length + 2) := by
        rw [supd_setR6_0]; cases bit <;> exact (h1.seq h2).mono le_rfl (max_le (by omega) (by omega))
      have hrest := whilePop_makePair_run bs b (bit :: r2) (true :: r3) r4 r5
      have hw := RRun.whileCons (setR6_0 (bit :: bs) b r2 r3 r4 r5) hbody hrest
      have hrev : bs.reverse ++ (bit :: r2) = (bit :: bs).reverse ++ r2 := by
        simp [List.reverse_cons, List.append_assoc]
      have hrep : List.replicate bs.length true ++ (true :: r3) =
          List.replicate (bit :: bs).length true ++ r3 := by
        simp only [List.length_cons, List.replicate_succ', List.append_assoc]; rfl
      rw [hrev, hrep, rtotalLen_setR6] at hw; simp only [List.length_cons] at hw ⊢
      exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))

/-- Operational correctness of `makePairR`. -/
theorem makePairR_run (a b r4 r5 : Word) :
    RRun makePairR (setR6 a b [] [] r4 r5) (setR6 (pairWord a b) [] [] [] r4 r5)
      (3 * a.length + 9) (4 * a.length + 2 * b.length + r4.length + r5.length + 2) := by
  have h1 := whilePop_makePair_run a b [] [] r4 r5
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at h1
  have h2 := RRun.revMove (by decide : ir2 ≠ ir0)
    (setR6 [] b a.reverse (List.replicate a.length true) r4 r5)
  rw [setR6_2, setR6_0, supd_setR6_0, supd_setR6_2, List.reverse_reverse, List.append_nil,
    rtotalLen_setR6] at h2
  have h3 := RRun.appendTo (by decide : ir0 ≠ ir1)
    (setR6 a b [] (List.replicate a.length true) r4 r5)
  rw [setR6_0, setR6_1, supd_setR6_1, rtotalLen_setR6] at h3
  have h4 := RRun.clear ir0 (setR6 a (a ++ b) [] (List.replicate a.length true) r4 r5)
  rw [supd_setR6_0, rtotalLen_setR6] at h4
  have h5 := RRun.pushBit ir1 false (setR6 [] (a ++ b) [] (List.replicate a.length true) r4 r5)
  rw [setR6_1, supd_setR6_1, rtotalLen_setR6] at h5
  have h6 := RRun.appendTo (by decide : ir3 ≠ ir1)
    (setR6 [] (false :: (a ++ b)) [] (List.replicate a.length true) r4 r5)
  rw [setR6_3, setR6_1, supd_setR6_1, rtotalLen_setR6] at h6
  have hpw : List.replicate a.length true ++ (false :: (a ++ b)) = pairWord a b := by
    simp [pairWord, OracleCircuit.unary, List.append_assoc]
  rw [hpw] at h6
  have h7 := RRun.clear ir3 (setR6 [] (pairWord a b) [] (List.replicate a.length true) r4 r5)
  rw [supd_setR6_3, rtotalLen_setR6] at h7
  have h8 := RRun.copyTo (by decide : ir1 ≠ ir0) (setR6 [] (pairWord a b) [] [] r4 r5)
  rw [setR6_1, supd_setR6_0, rtotalLen_setR6] at h8
  have h9 := RRun.clear ir1 (setR6 (pairWord a b) (pairWord a b) [] [] r4 r5)
  rw [supd_setR6_1, rtotalLen_setR6] at h9
  simp only [List.length_nil, List.length_replicate, List.length_append, List.length_cons,
    List.length_reverse, pairWord_length] at h2 h3 h4 h5 h6 h7 h8 h9
  refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq h9)))))))).mono
    (by omega) ?_
  repeat' apply max_le
  all_goals omega

private def unpairFailClearR : RProg 6 :=
  .seq (.clear ir0) (.seq (.clear ir1) (.seq (.clear ir2) (.seq (.clear ir3) (.pushBit ir5 true))))

private theorem unpairFailClearR_run (r0 r1 r2 r3 r4 : Word) :
    RRun unpairFailClearR (setR6 r0 r1 r2 r3 r4 []) (setR6 [] [] [] [] r4 [true]) 5
      (r0.length + r1.length + r2.length + r3.length + r4.length + 1) := by
  have h0 := RRun.clear ir0 (setR6 r0 r1 r2 r3 r4 []); rw [supd_setR6_0, rtotalLen_setR6] at h0
  have h1 := RRun.clear ir1 (setR6 [] r1 r2 r3 r4 []); rw [supd_setR6_1, rtotalLen_setR6] at h1
  have h2 := RRun.clear ir2 (setR6 [] [] r2 r3 r4 []); rw [supd_setR6_2, rtotalLen_setR6] at h2
  have h3 := RRun.clear ir3 (setR6 [] [] [] r3 r4 []); rw [supd_setR6_3, rtotalLen_setR6] at h3
  have h4 := RRun.pushBit ir5 true (setR6 [] [] [] [] r4 [])
  rw [setR6_5, supd_setR6_5, rtotalLen_setR6] at h4
  simp only [List.length_nil] at h0 h1 h2 h3 h4
  refine (h0.seq (h1.seq (h2.seq (h3.seq h4)))).mono (by omega) ?_
  repeat' apply max_le
  all_goals omega

private def unpairPrefLoopR : RProg 6 :=
  .whilePop ir5
    (.popBit ir0 (.pushBit ir3 true) .nop (.seq (.pushBit ir1 false) (.pushBit ir5 true)))
    (.popBit ir0 (.pushBit ir3 true) .nop (.seq (.pushBit ir1 false) (.pushBit ir5 true)))

private def unpairBodyLoopR : RProg 6 :=
  .whilePop ir1
    (.popBit ir0 (.pushBit ir3 true) (.pushBit ir2 false) (.pushBit ir2 true))
    (.popBit ir0 (.pushBit ir3 true) (.pushBit ir2 false) (.pushBit ir2 true))

/-- Self-delimiting unpairing routine decomposing `pairWord a b` into `(b, a)`. -/
def unpairR : RProg 6 :=
  .seq (.pushBit ir5 true) <|
  .seq unpairPrefLoopR <|
    .popBit ir3
      (.seq unpairBodyLoopR (.popBit ir3 (.revMove ir2 ir1) unpairFailClearR unpairFailClearR))
      unpairFailClearR unpairFailClearR

private theorem unpairPrefLoopR_run :
    ∀ (z : Word) (m : Nat) (r4 : Word),
      match OracleCircuit.parseUnary z with
      | some (k, rest) =>
          RRun unpairPrefLoopR (setR6 z (List.replicate m false) [] [] r4 [true])
            (setR6 rest (List.replicate (k + m) false) [] [] r4 [])
            (4 * k + 3) (z.length + k + m + r4.length + 2)
      | none =>
          RRun unpairPrefLoopR (setR6 z (List.replicate m false) [] [] r4 [true])
            (setR6 [] (List.replicate (z.length + m) false) [] [true] r4 [])
            (4 * z.length + 4) (z.length + m + r4.length + 2)
  | [], m, r4 => by
      have hp := RRun.pushBit ir3 true (setR6 [] (List.replicate m false) [] [] r4 [])
      rw [setR6_3, supd_setR6_3, rtotalLen_setR6] at hp; simp only [List.length_nil, List.length_replicate] at hp
      have hpop := RRun.popBitNil (p0 := .nop) (p1 := .seq (.pushBit ir1 false) (.pushBit ir5 true))
        (setR6_0 [] (List.replicate m false) [] [] r4 []) hp
      rw [rtotalLen_setR6] at hpop; simp only [List.length_nil, List.length_replicate] at hpop
      have hnil := RRun.whileNil (r := ir5)
        (p0 := .popBit ir0 (.pushBit ir3 true) .nop (.seq (.pushBit ir1 false) (.pushBit ir5 true)))
        (p1 := .popBit ir0 (.pushBit ir3 true) .nop (.seq (.pushBit ir1 false) (.pushBit ir5 true)))
        (setR6_5 [] (List.replicate m false) [] [true] r4 [])
      rw [rtotalLen_setR6] at hnil; simp only [List.length_nil, List.length_replicate, List.length_cons] at hnil
      have hw := RRun.whileCons (setR6_5 [] (List.replicate m false) [] [] r4 [true])
        (by rw [supd_setR6_5]; exact hpop) hnil
      rw [rtotalLen_setR6] at hw
      simp only [OracleCircuit.parseUnary, List.length_nil, List.length_replicate, List.length_cons,
        Nat.zero_add] at hw ⊢
      exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  | false :: rest, m, r4 => by
      have hn : RRun .nop (supd (setR6 (false :: rest) (List.replicate m false) [] [] r4 []) ir0 rest)
          (setR6 rest (List.replicate m false) [] [] r4 []) 0 (rest.length + m + r4.length) := by
        rw [supd_setR6_0]; simpa [rtotalLen_setR6] using RRun.nop (setR6 rest (List.replicate m false) [] [] r4 [])
      have hpop : RRun (.popBit ir0 (.pushBit ir3 true) .nop (.seq (.pushBit ir1 false) (.pushBit ir5 true)))
          (setR6 (false :: rest) (List.replicate m false) [] [] r4 [])
          (setR6 rest (List.replicate m false) [] [] r4 []) 1 (rest.length + 1 + m + r4.length) := by
        have h := RRun.popBitCons (pN := .pushBit ir3 true)
          (p1 := .seq (.pushBit ir1 false) (.pushBit ir5 true))
          (setR6_0 (false :: rest) (List.replicate m false) [] [] r4 []) hn
        rw [rtotalLen_setR6] at h; simp only [List.length_cons, List.length_replicate, List.length_nil] at h
        exact h.mono le_rfl (max_le (by omega) (by omega))
      have hnil := RRun.whileNil (r := ir5)
        (p0 := .popBit ir0 (.pushBit ir3 true) .nop (.seq (.pushBit ir1 false) (.pushBit ir5 true)))
        (p1 := .popBit ir0 (.pushBit ir3 true) .nop (.seq (.pushBit ir1 false) (.pushBit ir5 true)))
        (setR6_5 rest (List.replicate m false) [] [] r4 [])
      rw [rtotalLen_setR6] at hnil; simp only [List.length_replicate, List.length_nil] at hnil
      have hw := RRun.whileCons (setR6_5 (false :: rest) (List.replicate m false) [] [] r4 [true])
        (by rw [supd_setR6_5]; exact hpop) hnil
      rw [rtotalLen_setR6] at hw
      simp only [OracleCircuit.parseUnary, List.length_nil, List.length_cons, List.length_replicate,
        Nat.zero_add] at hw ⊢
      exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  | true :: zs, m, r4 => by
      have hb1 := RRun.pushBit ir1 false (setR6 zs (List.replicate m false) [] [] r4 [])
      rw [setR6_1, supd_setR6_1, ← List.replicate_succ, rtotalLen_setR6] at hb1
      have hb2 := RRun.pushBit ir5 true (setR6 zs (List.replicate (m + 1) false) [] [] r4 [])
      rw [setR6_5, supd_setR6_5, rtotalLen_setR6] at hb2
      simp only [List.length_nil, List.length_replicate] at hb1 hb2
      have hbody : RRun (.seq (.pushBit ir1 false) (.pushBit ir5 true))
          (supd (setR6 (true :: zs) (List.replicate m false) [] [] r4 []) ir0 zs)
          (setR6 zs (List.replicate (m + 1) false) [] [] r4 [true])
          2 (zs.length + (m + 1) + r4.length + 1) := by
        rw [supd_setR6_0]; exact (hb1.seq hb2).mono (by omega) (max_le (by omega) (by omega))
      have hpop := RRun.popBitCons (pN := .pushBit ir3 true) (p0 := .nop)
        (setR6_0 (true :: zs) (List.replicate m false) [] [] r4 []) hbody
      have ih := unpairPrefLoopR_run zs (m + 1) r4
      dsimp only [OracleCircuit.parseUnary]
      cases hp : OracleCircuit.parseUnary zs with
      | none =>
          rw [hp] at ih; dsimp only [Option.map] at ih ⊢
          have hw := RRun.whileCons (setR6_5 (true :: zs) (List.replicate m false) [] [] r4 [true])
            (by rw [supd_setR6_5]; exact hpop) ih
          rw [show zs.length + (m + 1) = zs.length + 1 + m by omega] at hw
          simp only [rtotalLen_setR6, List.length_nil, List.length_replicate, List.length_cons] at hw ⊢
          refine hw.mono ?_ ?_
          · omega
          · exact max_le (by omega) (max_le (by omega) (by omega))
      | some p =>
          rcases p with ⟨k, rest⟩
          rw [hp] at ih; dsimp only [Option.map] at ih ⊢
          have hw := RRun.whileCons (setR6_5 (true :: zs) (List.replicate m false) [] [] r4 [true])
            (by rw [supd_setR6_5]; exact hpop) ih
          rw [show k + (m + 1) = k + 1 + m by omega] at hw
          simp only [rtotalLen_setR6, List.length_nil, List.length_replicate, List.length_cons] at hw ⊢
          refine hw.mono ?_ ?_
          · omega
          · exact max_le (by omega) (max_le (by omega) (by omega))

private theorem unpairBodyLoopR_run :
    ∀ (k : Nat) (rest r2 r3 r4 : Word),
      if _ : k ≤ rest.length then
        RRun unpairBodyLoopR (setR6 rest (List.replicate k false) r2 r3 r4 [])
          (setR6 (rest.drop k) [] ((rest.take k).reverse ++ r2) r3 r4 [])
          (3 * k + 1) (rest.length + k + r2.length + r3.length + k + r4.length)
      else
        ∃ r3' : Word, r3' ≠ [] ∧ r3'.length ≤ r3.length + k ∧
          RRun unpairBodyLoopR (setR6 rest (List.replicate k false) r2 r3 r4 [])
            (setR6 [] [] (rest.reverse ++ r2) r3' r4 [])
            (3 * k + 1) (rest.length + k + r2.length + r3.length + k + r4.length)
  | 0, rest, r2, r3, r4 => by
      simp only [Nat.zero_le, ↓reduceDIte, List.replicate_zero, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append, Nat.mul_zero, Nat.zero_add]
      have hw := RRun.whileNil (p0 := .popBit ir0 (.pushBit ir3 true) (.pushBit ir2 false) (.pushBit ir2 true))
        (p1 := .popBit ir0 (.pushBit ir3 true) (.pushBit ir2 false) (.pushBit ir2 true))
        (setR6_1 rest [] r2 r3 r4 [])
      rw [rtotalLen_setR6] at hw; simp only [List.length_nil] at hw
      exact hw.mono le_rfl (by omega)
  | k + 1, [], r2, r3, r4 => by
      simp only [List.length_nil, show ¬ (k + 1 ≤ 0) by omega, ↓reduceDIte, List.reverse_nil, List.nil_append]
      have hp := RRun.pushBit ir3 true (setR6 [] (List.replicate k false) r2 r3 r4 [])
      rw [setR6_3, supd_setR6_3, rtotalLen_setR6] at hp; simp only [List.length_nil, List.length_replicate] at hp
      have hpop := RRun.popBitNil (p0 := .pushBit ir2 false) (p1 := .pushBit ir2 true)
        (setR6_0 [] (List.replicate k false) r2 r3 r4 []) hp
      rw [rtotalLen_setR6] at hpop; simp only [List.length_nil, List.length_replicate] at hpop
      have ih := unpairBodyLoopR_run k [] r2 (true :: r3) r4
      cases k with
      | zero =>
          simp only [List.replicate_zero, List.drop_zero, List.take_zero,
            List.reverse_nil, List.nil_append] at ih
          have hw := RRun.whileCons (setR6_1 [] (List.replicate 1 false) r2 r3 r4 [])
            (by rw [supd_setR6_1]; exact hpop) ih
          simp only [rtotalLen_setR6, List.length_nil, List.length_replicate, List.length_cons] at hw ⊢
          exact ⟨true :: r3, by simp, by simp, hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))⟩
      | succ k' =>
          simp only [List.length_nil, show ¬ (k' + 1 ≤ 0) by omega, ↓reduceDIte, List.reverse_nil,
            List.nil_append] at ih
          obtain ⟨r3', hne, hlen, hih⟩ := ih
          have hw := RRun.whileCons (setR6_1 [] (List.replicate (k' + 2) false) r2 r3 r4 [])
            (by rw [supd_setR6_1]; exact hpop) hih
          simp only [rtotalLen_setR6, List.length_nil, List.length_replicate, List.length_cons] at hw hlen ⊢
          exact ⟨r3', hne, by omega, hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))⟩
  | k + 1, bit :: bs, r2, r3, r4 => by
      have hp := RRun.pushBit ir2 bit (setR6 bs (List.replicate k false) r2 r3 r4 [])
      rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at hp; simp only [List.length_nil, List.length_replicate] at hp
      have hbody : RRun (if bit then .pushBit ir2 true else .pushBit ir2 false)
          (supd (setR6 (bit :: bs) (List.replicate k false) r2 r3 r4 []) ir0 bs)
          (setR6 bs (List.replicate k false) (bit :: r2) r3 r4 [])
          1 (bs.length + k + r2.length + r3.length + r4.length + 1) := by
        rw [supd_setR6_0]; cases bit <;> exact hp
      have hpop := RRun.popBitCons (pN := .pushBit ir3 true) (p0 := .pushBit ir2 false)
        (p1 := .pushBit ir2 true) (setR6_0 (bit :: bs) (List.replicate k false) r2 r3 r4 []) hbody
      have ih := unpairBodyLoopR_run k bs (bit :: r2) r3 r4
      have hrev : bs.reverse ++ (bit :: r2) = (bit :: bs).reverse ++ r2 := by
        simp [List.reverse_cons, List.append_assoc]
      by_cases hk : k + 1 ≤ (bit :: bs).length
      · have hkb : k ≤ bs.length := by simp at hk; omega
        simp only [hk, ↓reduceDIte]
        simp only [hkb, ↓reduceDIte] at ih
        have hw := RRun.whileCons (setR6_1 (bit :: bs) (List.replicate (k + 1) false) r2 r3 r4 [])
          (by rw [supd_setR6_1]; exact hpop) ih
        have htk : (bs.take k).reverse ++ (bit :: r2) = ((bit :: bs).take (k + 1)).reverse ++ r2 := by
          simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
        rw [htk] at hw
        simp only [rtotalLen_setR6, List.length_nil, List.length_replicate, List.length_cons] at hw ⊢
        exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
      · have hkb : ¬ (k ≤ bs.length) := by simp at hk; omega
        simp only [hk, ↓reduceDIte]
        simp only [hkb, ↓reduceDIte] at ih
        obtain ⟨r3', hne, hlen, hih⟩ := ih
        have hw := RRun.whileCons (setR6_1 (bit :: bs) (List.replicate (k + 1) false) r2 r3 r4 [])
          (by rw [supd_setR6_1]; exact hpop) hih
        rw [hrev] at hw
        simp only [rtotalLen_setR6, List.length_nil, List.length_replicate, List.length_cons] at hw hlen ⊢
        refine ⟨r3', hne, by omega, hw.mono (by omega) (max_le ?_ (max_le ?_ ?_))⟩ <;> omega

/-- Operational correctness of `unpairR` on both valid `pairWord` inputs and malformed inputs. -/
theorem unpairR_run (z r4 : Word) :
    match unpairWord z with
    | some (a, b) =>
        RRun unpairR (setR6 z [] [] [] r4 []) (setR6 b a [] [] r4 [])
          (7 * z.length + 15) (2 * z.length + r4.length + 3)
    | none =>
        RRun unpairR (setR6 z [] [] [] r4 []) (setR6 [] [] [] [] r4 [true])
          (7 * z.length + 15) (2 * z.length + r4.length + 3) := by
  have hp0 := RRun.pushBit ir5 true (setR6 z [] [] [] r4 [])
  rw [setR6_5, supd_setR6_5, rtotalLen_setR6] at hp0; simp only [List.length_nil] at hp0
  have hpref := unpairPrefLoopR_run z 0 r4
  rw [Nat.add_zero, List.replicate_zero] at hpref
  cases hp : OracleCircuit.parseUnary z with
  | none =>
      have hu : unpairWord z = none := by unfold unpairWord; rw [hp]; rfl
      rw [hp] at hpref; dsimp only at hpref; rw [hu]
      have hcl := unpairFailClearR_run [] (List.replicate z.length false) [] [] r4
      have hpop := RRun.popBitCons
        (pN := .seq unpairBodyLoopR (.popBit ir3 (.revMove ir2 ir1) unpairFailClearR unpairFailClearR))
        (p0 := unpairFailClearR) (p1 := unpairFailClearR) (b := true) (bs := [])
        (setR6_3 [] (List.replicate z.length false) [] [true] r4 []) (by rw [supd_setR6_3]; exact hcl)
      rw [rtotalLen_setR6] at hpop
      simp only [List.length_nil, List.length_replicate, List.length_cons] at hp0 hpref hpop
      refine (hp0.seq (hpref.seq hpop)).mono (by omega) ?_
      repeat' apply max_le
      all_goals omega
  | some p =>
      rcases p with ⟨k, rest⟩
      have hz := OracleCircuit.parseUnary_sound z k rest hp
      have hlen_z : z.length = k + 1 + rest.length := by rw [hz]; simp [OracleCircuit.unary_length]
      rw [hp] at hpref; dsimp only at hpref
      have hbody := unpairBodyLoopR_run k rest [] [] r4
      by_cases hk : k ≤ rest.length
      · have hu : unpairWord z = some (rest.take k, rest.drop k) := by
          unfold unpairWord; rw [hp, Option.bind_some]; exact ite_eq_left_iff.mpr (fun hnot => absurd hk hnot)
        rw [hu]
        simp only [hk, ↓reduceDIte, List.append_nil] at hbody
        have h3 := RRun.revMove (by decide : ir2 ≠ ir1) (setR6 (rest.drop k) [] (rest.take k).reverse [] r4 [])
        rw [setR6_2, setR6_1, supd_setR6_1, supd_setR6_2, List.reverse_reverse, List.append_nil,
          rtotalLen_setR6] at h3
        have h23 := RRun.popBitNil (p0 := unpairFailClearR) (p1 := unpairFailClearR)
          (setR6_3 (rest.drop k) [] (rest.take k).reverse [] r4 []) h3
        rw [rtotalLen_setR6] at h23
        have htail := RRun.popBitNil (p0 := unpairFailClearR) (p1 := unpairFailClearR)
          (setR6_3 rest (List.replicate k false) [] [] r4 []) (hbody.seq h23)
        rw [rtotalLen_setR6] at htail
        simp only [List.length_nil, List.length_replicate, List.length_drop, List.length_take,
          List.length_reverse, Nat.min_eq_left hk] at hp0 hpref h23 htail ⊢
        refine (hp0.seq (hpref.seq htail)).mono (by omega) ?_
        repeat' apply max_le
        all_goals omega
      · have hu : unpairWord z = none := by
          unfold unpairWord; rw [hp, Option.bind_some]; exact ite_eq_right_iff.mpr (fun hnot => absurd hnot hk)
        rw [hu]
        simp only [hk, ↓reduceDIte, List.append_nil] at hbody
        obtain ⟨r3', hne, hr3l, hb⟩ := hbody
        cases hr3' : r3' with
        | nil => exact absurd hr3' hne
        | cons b3 bs3 =>
            have hcl := unpairFailClearR_run [] [] rest.reverse bs3 r4
            have hpop2 : RRun (.popBit ir3 (.revMove ir2 ir1) unpairFailClearR unpairFailClearR)
                (setR6 [] [] rest.reverse (b3 :: bs3) r4 []) (setR6 [] [] [] [] r4 [true]) 6
                (rest.length + bs3.length + r4.length + 2) := by
              have hp2 := RRun.popBitCons (pN := .revMove ir2 ir1)
                (p0 := unpairFailClearR) (p1 := unpairFailClearR) (b := b3) (bs := bs3)
                (setR6_3 [] [] rest.reverse (b3 :: bs3) r4 [])
                (by rw [supd_setR6_3]; cases b3 <;> simpa using hcl)
              rw [rtotalLen_setR6] at hp2; simp only [List.length_nil, List.length_reverse, List.length_cons] at hp2
              exact hp2.mono le_rfl (max_le (by omega) (by omega))
            rw [hr3'] at hb
            have hpop1 := RRun.popBitNil (p0 := unpairFailClearR) (p1 := unpairFailClearR)
              (setR6_3 rest (List.replicate k false) [] [] r4 []) (hb.seq hpop2)
            rw [rtotalLen_setR6] at hpop1
            simp only [List.length_nil, List.length_replicate] at hp0 hpref hpop1 hr3l ⊢
            rw [hr3'] at hr3l; simp only [List.length_cons] at hr3l
            refine (hp0.seq (hpref.seq hpop1)).mono (by omega) ?_
            repeat' apply max_le
            all_goals omega

/-- Extract the first component `a` of `pairWord a b` placed in register `0`, clearing all other
registers. -/
def extractPairFstR : RProg 6 :=
  .seq unpairR (.seq (.clear ir0) (.seq (.copyTo ir1 ir0) (.clear ir1)))

/-- Operational correctness of `extractPairFstR`: reduces `pairWord a b` in register `0` to `a`. -/
theorem extractPairFstR_run (a b : Word) :
    RRun extractPairFstR (setR6 (pairWord a b) [] [] [] [] []) (setR6 a [] [] [] [] [])
      (7 * (pairWord a b).length + 18) (2 * (pairWord a b).length + 3) := by
  have h1 := unpairR_run (pairWord a b) []
  rw [unpairWord_pairWord] at h1
  have h2 := RRun.clear ir0 (setR6 b a [] [] [] []); rw [supd_setR6_0, rtotalLen_setR6] at h2
  have h3 := RRun.copyTo (by decide : ir1 ≠ ir0) (setR6 [] a [] [] [] [])
  rw [setR6_1, supd_setR6_0, rtotalLen_setR6] at h3
  have h4 := RRun.clear ir1 (setR6 a a [] [] [] []); rw [supd_setR6_1, rtotalLen_setR6] at h4
  simp only [List.length_nil, pairWord_length] at h1 h2 h3 h4 ⊢
  exact (h1.seq (h2.seq (h3.seq h4))).mono (by omega)
    (max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega))))

end SimulatorAndCompiler

/-! ## Section 4: Complexity Class Inclusions and Translational Padding -/

section PaddingAndInclusions

/-- Every `InBM_PSPACE` language belongs to deterministic `InBM_EXP`: every `BMPSpaceWitness`
runs for at most `2 ^ (timeC * S)` steps, which is `≤ c * 2 ^ (k * (|x| + 1)^d)`. -/
theorem inBM_PSPACE_subset_inBM_EXP {L : Word → Bool} (h : InBM_PSPACE L) :
    InBM_EXP L := by
  rcases h with ⟨w⟩
  let S (n : Nat) := w.spaceCoeff * (n + 1) ^ w.spaceDeg + n + 1
  have hS_le : ∀ n, w.timeCoeff * S n ≤ (w.timeCoeff * (w.spaceCoeff + 1)) * (n + 1) ^ (w.spaceDeg + 1) := fun n => by
    have h1 : 1 ≤ (n + 1) ^ w.spaceDeg := Nat.pow_pos (Nat.succ_pos n)
    have h2 : n + 1 ≤ (n + 1) ^ (w.spaceDeg + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) (n + 1)
    have h3 : (n + 1) ^ w.spaceDeg ≤ (n + 1) ^ (w.spaceDeg + 1) := by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    have h4 : w.spaceCoeff * (n + 1) ^ w.spaceDeg + (n + 1) ≤ (w.spaceCoeff + 1) * (n + 1) ^ (w.spaceDeg + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left _ h3) h2
    calc w.timeCoeff * S n = w.timeCoeff * (w.spaceCoeff * (n + 1) ^ w.spaceDeg + (n + 1)) := by
            dsimp only [S]; rw [Nat.add_assoc]
      _ ≤ w.timeCoeff * ((w.spaceCoeff + 1) * (n + 1) ^ (w.spaceDeg + 1)) := Nat.mul_le_mul_left _ h4
      _ = _ := by rw [Nat.mul_assoc]
  refine ⟨w.prog, 1, w.timeCoeff * (w.spaceCoeff + 1), w.spaceDeg + 1, fun x => ?_⟩
  obtain ⟨t, ht, final, hex, _, _, ho⟩ := w.spec x
  have hbd := le_trans ht (Nat.pow_le_pow_right (by decide) (hS_le x.length))
  rw [Nat.one_mul]
  exact (BinaryMachine.evaluate_spec w.prog x _ (L x)).mpr ⟨t, hbd, final, hex, ho⟩

/-- Tape growth bound for `BinaryMachine.step` execution traces. -/
theorem bm_exec_tape_len_le_local (p : BinaryMachine.Program) (x : Word) :
    ∀ (t : Nat) (mid : BinaryMachine.Config),
      Executes (BinaryMachine.step p) (BinaryMachine.initial x) t mid →
      mid.2.1.length + mid.2.2.2.length ≤ x.length + t ∧ mid.1 ≤ p.length := by
  intro t mid hex
  have hg : ∀ (c : BinaryMachine.Config), c.1 ≤ p.length →
      ∀ (k : Nat) (m : BinaryMachine.Config),
      Executes (BinaryMachine.step p) c k m →
      m.2.1.length + m.2.2.2.length ≤ c.2.1.length + c.2.2.2.length + k ∧ m.1 ≤ p.length := by
    intro c hc k m h
    induction h with
    | refl _ => exact ⟨Nat.le_add_right _ _, hc⟩
    | @next c₀ c₁ _ _ hstep hrest ih =>
        have hstep1 : c₁.1 ≤ p.length ∧
            c₁.2.1.length + c₁.2.2.2.length ≤ c₀.2.1.length + c₀.2.2.2.length + 1 := by
          unfold BinaryMachine.step at hstep
          obtain ⟨ins, _, hbind⟩ := Option.bind_eq_some_iff.mp hstep
          split_ifs at hbind with hlt
          obtain ⟨td, ha, rfl⟩ := Option.map_eq_some_iff.mp hbind
          exact ⟨Nat.le_of_lt hlt, bm_action_len_le ha⟩
        obtain ⟨ih1, ih2⟩ := ih hstep1.1
        exact ⟨by omega, ih2⟩
  have hinit : (BinaryMachine.initial x).2.1.length + (BinaryMachine.initial x).2.2.2.length ≤ x.length := by
    cases x <;> simp [BinaryMachine.initial]
  have h := hg (BinaryMachine.initial x) (Nat.zero_le _) t mid hex
  exact ⟨by omega, h.2⟩

/-- Every deterministic `InBM_EXP` language belongs to `InBM_MAExp` using zero Merlin proof bits
and zero random coins. -/
theorem inBM_EXP_subset_inBM_MAExp {L : Word → Bool} (h : InBM_EXP L) :
    InBM_MAExp L := by
  obtain ⟨p, c, k, d, hp⟩ := h
  let P_v : RProg 6 := .seq extractPairFstR (.seq extractPairFstR (bmSimProgR p true))
  let vprog := compileRProgToBM P_v
  let T_x (n : Nat) : Nat := c * 2 ^ (k * (n + 1) ^ d)
  let steps (n : Nat) : Nat := (2 * p.length + 10) * (T_x n + 1) + 3 * n + p.length + 90 + 42 * n
  let mem (n : Nat) : Nat := 2 * max (n + 1 + T_x n) n + p.length + 8 + 6 * n + 8
  let mt (n : Nat) : Nat := 1024 * (steps n + 1) * (mem n + 1) * (mem n + 13)
  let D := max d 1
  let K := k + 1
  let A := 2 * p.length + 10
  let B := 2 * c + A * c + A + p.length + 135
  let ct := 1024 * (B + 1) * (B + 1) * (B + 14)
  refine ⟨vprog, fun _ => 0, fun _ => 0, mt, 0, 0, 0, 0, 0, 0, ct, 3 * K, D,
    fun _ => by simp, fun _ => by simp, fun n => ?_, fun x => ?_⟩
  · have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hnd : (n + 1) ^ d ≤ (n + 1) ^ D := Nat.pow_le_pow_right hn1 (Nat.le_max_left _ _)
    have hn1D : n + 1 ≤ (n + 1) ^ D := Nat.le_self_pow (by dsimp only [D]; omega) (n + 1)
    let E := 2 ^ (K * (n + 1) ^ D)
    have hE1 : 1 ≤ E := Nat.one_le_two_pow
    have hEd : 2 ^ (k * (n + 1) ^ d) ≤ E :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.le_succ k) hnd)
    have hnE : n + 1 ≤ E :=
      le_trans (nat_le_two_pow_local (n + 1)) (Nat.pow_le_pow_right (by decide)
        (le_trans hn1D (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))))
    have hTx : T_x n ≤ c * E := Nat.mul_le_mul_left c hEd
    have hA_mul : A * T_x n ≤ (A * c) * E :=
      (Nat.mul_le_mul_left A hTx).trans_eq (by ring)
    have hst : steps n ≤ B * E := by
      have hst0 : steps n = A * T_x n + A + 45 * n + p.length + 90 := by dsimp only [steps, A]; ring
      have hB0 : B * E = 2 * (c * E) + A * c * E + A * E + p.length * E + 135 * E := by dsimp only [B]; ring
      have h1 : A ≤ A * E := Nat.le_mul_of_pos_right A hE1
      have h2 : p.length ≤ p.length * E := Nat.le_mul_of_pos_right _ hE1
      have h3 : 45 * n ≤ 45 * E := by omega
      have h4 : 90 ≤ 90 * E := Nat.le_mul_of_pos_right 90 hE1
      omega
    have hm : mem n ≤ B * E := by
      have hmax : max (n + 1 + T_x n) n ≤ c * E + E := by omega
      have hm0 : mem n = 2 * max (n + 1 + T_x n) n + p.length + 6 * n + 16 := by dsimp only [mem]; ring
      have hB0 : B * E = 2 * (c * E) + A * c * E + A * E + p.length * E + 135 * E := by dsimp only [B]; ring
      have h2m : 2 * max (n + 1 + T_x n) n ≤ 2 * (c * E) + 2 * E := by omega
      have h1 : p.length ≤ p.length * E := Nat.le_mul_of_pos_right _ hE1
      have h2_le : 2 * E ≤ A * E := Nat.mul_le_mul_right E (by dsimp only [A]; omega)
      have h4_le : 6 * n + 16 ≤ 20 * E := by omega
      omega
    have hst1 : steps n + 1 ≤ (B + 1) * E := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hm1 : mem n + 1 ≤ (B + 1) * E := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hm13 : mem n + 13 ≤ (B + 14) * E := by rw [Nat.add_mul]; omega
    have hprod1 : (steps n + 1) * (mem n + 1) * (mem n + 13) ≤
        ((B + 1) * E) * ((B + 1) * E) * ((B + 14) * E) :=
      Nat.mul_le_mul (Nat.mul_le_mul hst1 hm1) hm13
    have hmul_E : ((B + 1) * E) * ((B + 1) * E) * ((B + 14) * E) =
        (B + 1) * (B + 1) * (B + 14) * E ^ 3 := by
      rw [show E ^ 3 = E * E * E by ring]; ring
    have hE3 : E ^ 3 = 2 ^ (3 * K * (n + 1) ^ D) := by
      dsimp only [E]; rw [← Nat.pow_mul, show K * (n + 1) ^ D * 3 = 3 * K * (n + 1) ^ D by ring]
    calc mt n = 1024 * ((steps n + 1) * (mem n + 1) * (mem n + 13)) := by dsimp only [mt]; ring
      _ ≤ 1024 * ((B + 1) * (B + 1) * (B + 14) * E ^ 3) := Nat.mul_le_mul_left _ (hprod1.trans_eq hmul_E)
      _ = ct * 2 ^ (3 * K * (n + 1) ^ D) := by dsimp only [ct]; rw [hE3]; ring
  · have heval0 : ∀ u r : Word, u.length ≤ 0 → r.length = 0 →
        BinaryMachine.evaluate vprog (pairWord (pairWord x u) r) (mt x.length) = some (L x) := by
      intro u r hu hr
      obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu)
      obtain rfl : r = [] := List.eq_nil_of_length_eq_zero hr
      obtain ⟨t, ht, final, hex, hhalt⟩ := (BinaryMachine.evaluate_spec p x _ (L x)).mp (hp x)
      have hinv : ∀ k' ≤ t, ∀ mid, Executes (BinaryMachine.step p) (BinaryMachine.initial x) k' mid →
          mid.2.1.length + 1 + mid.2.2.2.length ≤ x.length + 1 + t ∧ mid.1 ≤ p.length := by
        intro k' hk' mid hm; obtain ⟨hm1, hm2⟩ := bm_exec_tape_len_le_local p x k' mid hm; exact ⟨by omega, hm2⟩
      have h1 := extractPairFstR_run (pairWord x []) []
      have h2 := extractPairFstR_run x []
      have h3 := bmSimProgR_halting_run p (x.length + 1 + t) t x final hex
        (BinaryMachine.haltOutput_halts p final hhalt) hinv
      rw [initRState5_eq] at h3
      have hlen_px : (pairWord x []).length = 2 * x.length + 1 := by simp [pairWord_length]
      have hlen_ppx : (pairWord (pairWord x []) []).length = 4 * x.length + 3 := by
        simp [pairWord_length]; omega
      rw [hlen_ppx] at h1
      rw [hlen_px] at h2
      have h123 : RRun P_v (initRState 5 (pairWord (pairWord x []) []))
          (setR6 [(BinaryMachine.haltOutput p final).getD false] [] [] [] [] [])
          (steps x.length) (mem x.length) := by
        rw [initRState5_eq]
        have ht' : t ≤ T_x x.length := ht
        have hsteps_t : (2 * p.length + 10) * (t + 1) ≤ (2 * p.length + 10) * (T_x x.length + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_succ ht')
        have hmax_t : 2 * max (x.length + 1 + t) x.length ≤ 2 * max (x.length + 1 + T_x x.length) x.length :=
          Nat.mul_le_mul_left 2 (max_le_max (by omega) le_rfl)
        have hmax_lo : 2 * (x.length + 1) ≤ 2 * max (x.length + 1 + T_x x.length) x.length := by omega
        refine (h1.seq (h2.seq h3)).mono ?_ (max_le ?_ (max_le ?_ ?_))
        · dsimp only [steps]; omega
        · dsimp only [mem]; omega
        · dsimp only [mem]; omega
        · dsimp only [mem]; omega
      obtain ⟨tR, mR, htR, hmR, hrr⟩ := h123
      have hbm := bmEvaluate_of_rprog P_v (pairWord (pairWord x []) []) hrr rfl
      have hclk : 1024 * (tR + 1) * (mR + 1) * (mR + 5 + 8) ≤ mt x.length := by
        have h1' : tR + 1 ≤ steps x.length + 1 := Nat.succ_le_succ htR
        have h2' : mR + 1 ≤ mem x.length + 1 := Nat.succ_le_succ hmR
        have h3' : mR + 5 + 8 ≤ mem x.length + 13 := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1024 h1') h2') h3'
      exact (bm_evaluate_mono_local vprog (pairWord (pairWord x []) []) hbm hclk).trans
        (by rw [hhalt]; rfl)
    refine ⟨fun hLt => ⟨[], Nat.le_refl 0, ?_⟩, fun hLf u hu => ?_⟩
    · dsimp only
      have hfilt : (ConstructiveKarpLipton.wordsOfLen 0).filter
          (fun r => BinaryMachine.evaluate vprog (pairWord (pairWord x []) r) (mt x.length) == some true) = [[]] := by
        simp [ConstructiveKarpLipton.wordsOfLen, heval0 [] [] (Nat.le_refl 0) rfl, hLt]
      rw [hfilt]; decide
    · dsimp only
      have hfilt : (ConstructiveKarpLipton.wordsOfLen 0).filter
          (fun r => BinaryMachine.evaluate vprog (pairWord (pairWord x u) r) (mt x.length) == some true) = [] := by
        simp [ConstructiveKarpLipton.wordsOfLen, heval0 u [] hu rfl, hLf]
      rw [hfilt]; simp

/-- Every `InBM_PSPACE` language belongs to `InBM_MAExp` (`PSPACE ⊆ EXP ⊆ MA_EXP`). -/
theorem pspace_subset_maexp {L : Word → Bool} (h : InBM_PSPACE L) : InBM_MAExp L :=
  inBM_EXP_subset_inBM_MAExp (inBM_PSPACE_subset_inBM_EXP h)

/-- Every polynomial-time Merlin–Arthur language (`InBM_MA`) lies in `InBM_MAExp`. -/
theorem inBM_MA_subset_inBM_MAExp {L : Word → Bool} (h : InBM_MA L) : InBM_MAExp L := by
  obtain ⟨M, cw, kw, hpb⟩ := h
  let mw (n : Nat) := cw * (n + 1) ^ kw
  let mr (n : Nat) := M.cr * (n + 1) ^ M.kr
  let mt (n : Nat) := M.c * ((2 * (2 * n + 1 + mw n) + 1 + mr n) + 1) ^ M.k
  let K := max (max kw M.kr) 1
  let D := 2 * (2 + 1 + cw) + 1 + M.cr + 1
  let kt := M.c * D ^ M.k + M.k * K
  refine ⟨M.prog, mw, mr, mt, 1, cw + kw, 1, 1, M.cr + M.kr, 1, 1, kt, 1,
    fun n => by simpa [mw, Nat.pow_one] using poly_le_two_pow cw kw n,
    fun n => by simpa [mr, Nat.pow_one] using poly_le_two_pow M.cr M.kr n,
    fun n => ?_, fun x => ?_⟩
  · have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : 1 ≤ (n + 1) ^ K := Nat.one_le_pow _ _ hn1
    have hK : mw n ≤ cw * (n + 1) ^ K :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    have hR : mr n ≤ M.cr * (n + 1) ^ K :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
    have hnK : n ≤ (n + 1) ^ K := le_trans (Nat.le_succ _) (Nat.le_self_pow (by dsimp only [K]; omega) _)
    have harg : 2 * (2 * n + 1 + mw n) + 1 + mr n + 1 ≤ D * (n + 1) ^ K := by
      have hc : 2 * (2 * n + 1 + mw n) + 1 + mr n + 1 = 4 * n + 2 * mw n + mr n + 4 := by omega
      have hD0 : D * (n + 1) ^ K = 4 * (n + 1) ^ K + 2 * (cw * (n + 1) ^ K) + M.cr * (n + 1) ^ K + 4 * (n + 1) ^ K := by
        dsimp only [D]; ring
      omega
    have hpow : (2 * (2 * n + 1 + mw n) + 1 + mr n + 1) ^ M.k ≤ D ^ M.k * (n + 1) ^ (M.k * K) :=
      (Nat.pow_le_pow_left harg M.k).trans_eq (by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K M.k])
    have hsub := (Nat.mul_le_mul_left M.c hpow).trans_eq (by rw [← Nat.mul_assoc])
    simpa only [Nat.one_mul, Nat.pow_one] using le_trans hsub (poly_le_two_pow (M.c * D ^ M.k) (M.k * K) n)
  · constructor
    · intro hLt
      obtain ⟨u, hu, hcnt⟩ := hpb x hLt
      refine ⟨u, hu, ?_⟩
      have hlen : ∀ r ∈ ConstructiveKarpLipton.wordsOfLen (mr x.length),
          BinaryMachine.evaluate M.prog (pairWord (pairWord x u) r) (mt x.length) =
            BinaryMachine.evaluate M.prog (pairWord (pairWord x u) r)
              (M.c * ((pairWord (pairWord x u) r).length + 1) ^ M.k) := by
        intro r hr
        have hrl := (ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr
        have hle : M.c * ((pairWord (pairWord x u) r).length + 1) ^ M.k ≤ mt x.length := by
          refine Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left ?_ M.k)
          change u.length ≤ mw x.length at hu
          simp only [pairWord_length, hrl]; omega
        obtain ⟨b, hb⟩ := M.total (pairWord (pairWord x u) r)
        exact (bm_evaluate_mono_local M.prog (pairWord (pairWord x u) r) hb hle).trans hb.symm
      have hflt : (ConstructiveKarpLipton.wordsOfLen (mr x.length)).filter
            (fun r => BinaryMachine.evaluate M.prog (pairWord (pairWord x u) r) (mt x.length) == some true) =
          (ConstructiveKarpLipton.wordsOfLen (mr x.length)).filter
            (fun r => M.accepts x u r) := by
        refine List.filter_congr fun r hr => ?_
        rw [hlen r hr]; rfl
      rw [hflt]; exact hcnt
    · intro hLf u hu
      have hsnd := M.sound x hLf
      have hsub : ((ConstructiveKarpLipton.wordsOfLen (mr x.length)).filter fun r =>
            BinaryMachine.evaluate M.prog (pairWord (pairWord x u) r) (mt x.length) == some true).length ≤
          ((ConstructiveKarpLipton.wordsOfLen (mr x.length)).filter fun r =>
            @decide (∃ π : Word, BinaryMachine.evaluate M.prog (pairWord (pairWord x π) r)
              (M.c * ((pairWord (pairWord x π) r).length + 1) ^ M.k) = some true)
              (Classical.propDecidable _)).length := by
        refine filter_length_le_of_imp_local _ _ _ fun r hr htrue => ?_
        have hrl := (ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr
        have hle : M.c * ((pairWord (pairWord x u) r).length + 1) ^ M.k ≤ mt x.length := by
          refine Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left ?_ M.k)
          change u.length ≤ mw x.length at hu
          simp only [pairWord_length, hrl]; omega
        obtain ⟨b, hb⟩ := M.total (pairWord (pairWord x u) r)
        have hb' := (bm_evaluate_mono_local M.prog (pairWord (pairWord x u) r) hb hle).trans hb.symm
        rw [hb'] at htrue
        simp only [beq_iff_eq] at htrue
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨u, htrue⟩
      exact le_trans (Nat.mul_le_mul_left 3 hsub) hsnd

end PaddingAndInclusions

end PNP.BFTNonrelativizingMAExpCore
