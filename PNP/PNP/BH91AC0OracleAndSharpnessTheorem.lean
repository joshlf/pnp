/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH91ConstantRoundCollapseCore

/-! # Buss–Hay 1991: `AC⁰(NP)` Oracle-Circuit Equivalence, Super-Constant Round Sharpness & Witnesses

This file completes the core Buss–Hay (1991) theory (*Information and Computation* **91**(1):86–102,
`doi:10.1016/0890-5401(91)90075-d`) built on `PNP.BH91MultiRoundParallelQueryCore` and
`PNP.BH91ConstantRoundCollapseCore`:

1. **Flagship Theorem 3 (`oracle_ac0_eq_one_round_parallel` — `AC⁰(NP) = P_{||1}^{NP}`):**
   Defines concrete layered unbounded-fan-in oracle circuits `OracleAC0Circuit d` over gates
   `constGate`, `inputBit`, `notGate`, `andGate`, `orGate`, and `oracleGate` with base wires
   `false :: true :: x`, together with their concrete `CorePolyTimeFn`-uniform polynomial-size
   encoding (`InUniformOracleAC0 d A L`, `InUniformOracleAC0NP d L`). Proves:
   - `oracle_ac0_subset_multiRoundParallel`: every uniform depth-`d` `AC⁰(A)` family is simulated by
     a `d`-round `MultiRoundParallelMachine d` over oracle `A`;
   - `oracle_ac0_np_subset_oneRoundParallelNP`: via `buss_hay_constant_round_collapse`, every fixed
     constant-depth `AC⁰(NP)` family (`d ≥ 1`) collapses to `P_{||1}^{NP}`;
   - `oneRoundParallelNP_subset_oracle_ac0_depth4`: every `L ∈ P_{||1}^{NP}` is computed by a
     concrete uniform **depth-4** `AC⁰(NP)` circuit `⋁_{c=0}^{m(n)} (C_c ∧ ¬C_{c+1} ∧ Acc_c)` whose
     only oracle queries sit in Layer 0;
   - `oracle_ac0_eq_one_round_parallel` and `oracle_ac0_eq_one_round_parallel_of_ge4`:
     `(∃ d, 1 ≤ d ∧ InUniformOracleAC0NP d L) ↔ InMultiRoundParallelNP 1 L` and, for every `d ≥ 4`,
     `InUniformOracleAC0NP d L ↔ InMultiRoundParallelNP 1 L`.
2. **Flagship Theorem 4 (Exact Query-Product Sharpness & Super-Constant Blowup):**
   - `buss_hay_product_poly_for_fixed_r`: explicit polynomial ceiling `(r + 1) * (c + 1)^r * (n + 1)^(k * r)`
     for fixed `r` rounds;
   - `superconstant_rounds_blowup_sharpness`: `∀ c k, ∃ n, c * (n + 1) ^ k < 2 ^ n`, showing why
     Buss–Hay's product bound explodes super-polynomially once the round count grows as `r(n) = n`;
   - `n_round_adaptive_beats_lt_pow2_one_round` & `pointerChaseDecision_one_round_upper_bound`:
     unconditional black-box separation showing that `n`-step adaptive pointer-chasing (1 query per
     round) cannot be simulated by any 1-round non-adaptive strategy making `< 2 ^ n` queries,
     matched by a `2 ^ (n + 1) - 1`-query 1-round upper bound.
3. **Kernel-Checked Executable `decide` Witnesses:**
   - Exhaustive 2-round-to-1-round collapse verified by `decide` across all `2^4 = 16` Boolean
     oracles `Fin 4 → Bool` (including exact `(c*, d*)` census recovery and query count `20`);
   - Exhaustive 3-round-to-1-round collapse verified by `decide` across all `2^4 = 16` Boolean
     oracles `Fin 4 → Bool`;
   - Concrete propositional `Formula 2` instances evaluated via `FiniteSearch.sat` through both
     2-round and 3-round Buss–Hay collapse, verified by `decide`.

Standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) only; fully proved without
placeholders or direct Mathlib imports. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BH91AC0OracleAndSharpnessTheorem

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList)
open PNP.HeytingFPBinaryBridge
open PNP.ImpagliazzoFiveWorldsCore (InP InNP takeUnary takeUnary_eq core_takeUnary
  dropUnary dropUnary_eq core_dropUnary)
open PNP.OgiwaraWatanabePeqNPTheorem (decodeWordList decodeWordList_encodeWordList
  length_decodeWordList_le encodeWordList_length_le_of_bound
  core_foldWordList core_foldWordList_add core_loopN_bounded
  revWordListW core_revWordListW revWordListW_encodeWordList
  appendWordListW core_appendWordListW appendWordListW_encodeWordList
  mapWordListW core_mapWordListW mapWordListW_encodeWordList
  flatMapWordListW core_flatMapWordListW flatMapWordListW_encodeWordList
  containsWordListW core_containsWordListW containsWordListW_encodeWordList
  countWordListW core_countWordListW countWordListW_eq
  rangeUnaryW core_rangeUnaryW rangeUnaryW_eq
  tailWordListW core_tailWordListW tailWordListW_encodeWordList
  getElemUnaryW core_getElemUnaryW getElemUnaryW_encodeWordList
  unaryWord unaryWord_length)
open PNP.YapThirdLevelCollapseCore (core_headD_false core_isPairWord)
open PNP.SATCertificate (parseUnary parseUnary_sound)
open PNP.BH91MultiRoundParallelQueryCore
open PNP.BH91ConstantRoundCollapseCore
open PNP.FiniteSearch (Formula)

/-! ## Section 1: Concrete Layered `AC⁰(A)` Oracle Circuits & `AC⁰(NP) = P_{||1}^{NP}` -/

/-- A single unbounded-fan-in gate in a layered `AC⁰(A)` oracle circuit.
Wire indices at layer `0` read from `baseWires x := false :: true :: x` (wire `0` = `false`,
wire `1` = `true`, wire `2 + i` = `x.getD i false`), and at layer `k + 1` read from the output
bit-vector of layer `k`. -/
inductive OracleGate : Type
  | constGate (b : Bool)
  | inputBit (idx : Nat)
  | notGate (wire : Nat)
  | andGate (wires : List Nat)
  | orGate (wires : List Nat)
  | oracleGate (wires : List Nat)
  deriving DecidableEq, Repr

/-- Exact semantic evaluation of a single `OracleGate` given oracle `A`, raw input `x`, and
previous-layer wire values `prev`. -/
def evalOracleGate (A : Word → Bool) (x prev : Word) : OracleGate → Bool
  | .constGate b => b
  | .inputBit idx => x.getD idx false
  | .notGate w => !(prev.getD w false)
  | .andGate ws => ws.all fun w => prev.getD w false
  | .orGate ws => ws.any fun w => prev.getD w false
  | .oracleGate ws => A (ws.map fun w => prev.getD w false)

/-- A concrete depth-`d` layered unbounded-fan-in `AC⁰` circuit with oracle gates. -/
structure OracleAC0Circuit (d : Nat) : Type where
  -- Gate list for each layer `i : Fin d` (layer `0` reads `false :: true :: x`).
  layers : Fin d → List OracleGate

/-- Evaluate one layer of `OracleGate`s in parallel against oracle `A`, input `x`, and `prev`. -/
def evalOracleAC0Layer (A : Word → Bool) (x prev : Word) (gs : List OracleGate) : Word :=
  gs.map (evalOracleGate A x prev)

/-- Evaluate layers `0 .. k - 1` of `C` (`k ≤ d`), starting from base wires `false :: true :: x`. -/
def evalOracleAC0UpTo {d : Nat} (C : OracleAC0Circuit d) (A : Word → Bool) (x : Word) :
    (k : Nat) → k ≤ d → Word
  | 0, _ => false :: true :: x
  | k + 1, hk =>
      evalOracleAC0Layer A x (evalOracleAC0UpTo C A x k (Nat.le_of_succ_le hk)) (C.layers ⟨k, hk⟩)

/-- Final Boolean output of an `OracleAC0Circuit d` on input `x` with oracle `A`:
bit `0` of the top layer (defaulting to `false` if the top layer is empty). -/
def evalOracleAC0 {d : Nat} (C : OracleAC0Circuit d) (A : Word → Bool) (x : Word) : Bool :=
  (evalOracleAC0UpTo C A x d (Nat.le_refl d)).headD false

/-- Canonical binary encoding of a single `OracleGate` using 3-bit tags and unary wire indices. -/
def encodeOracleGate : OracleGate → Word
  | .constGate b => pairWord [false, false, false] [b]
  | .inputBit idx => pairWord [false, false, true] (unaryWord idx)
  | .notGate w => pairWord [false, true, false] (unaryWord w)
  | .andGate ws => pairWord [false, true, true] (encodeWordList (ws.map unaryWord))
  | .orGate ws => pairWord [true, false, false] (encodeWordList (ws.map unaryWord))
  | .oracleGate ws => pairWord [true, false, true] (encodeWordList (ws.map unaryWord))

/-- Canonical binary encoding of one circuit layer as an `encodeWordList` of encoded gates. -/
def encodeOracleLayer (gs : List OracleGate) : Word :=
  encodeWordList (gs.map encodeOracleGate)

/-- Canonical binary encoding of a depth-`d` `OracleAC0Circuit d` as an `encodeWordList` of its
`d` encoded layers. -/
def encodeOracleAC0 {d : Nat} (C : OracleAC0Circuit d) : Word :=
  encodeWordList ((List.finRange d).map fun i => encodeOracleLayer (C.layers i))

/-- Uniform polynomial-size depth-`d` `AC⁰(A)` language membership:
there exists a family `fam : Nat → OracleAC0Circuit d` whose canonical encoding
`u ↦ encodeOracleAC0 (fam u.length)` is computable in `CorePolyTimeFn` (hence automatically
uniform and of polynomial circuit size) and decides `L` on every input `x`. -/
def InUniformOracleAC0 (d : Nat) (A L : Word → Bool) : Prop :=
  ∃ fam : Nat → OracleAC0Circuit d,
    CorePolyTimeFn (fun u => encodeOracleAC0 (fam u.length)) ∧
    ∀ x : Word, evalOracleAC0 (fam x.length) A x = L x

/-- Uniform polynomial-size depth-`d` `AC⁰(NP)` language membership: `∃ A ∈ InNP`,
`InUniformOracleAC0 d A L`. -/
def InUniformOracleAC0NP (d : Nat) (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, InNP A ∧ InUniformOracleAC0 d A L

/-! ### `CorePolyTimeFn` Bit-Reversal, Wire-Gathering, and Encoded-Layer Simulation -/

/-- One step of iterative bit-list reversal `pairWord rem acc ↦ pairWord rem.tail (rem.head :: acc)`. -/
def revWordStepW (st : Word) : Word :=
  let rem := fstWord st
  let acc := sndWord st
  match rem with
  | [] => st
  | b :: rs => pairWord rs (b :: acc)

/-- `CorePolyTimeFn`-computable bit-list reversal matching `w.reverse`. -/
def revWordW (w : Word) : Word :=
  sndWord (Nat.repeat revWordStepW w.length (pairWord w []))

private theorem repeat_succ_apply {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (repeat_succ_apply f n x)

private theorem repeat_revWordStepW (n : Nat) :
    ∀ rem acc : Word, rem.length ≤ n →
      sndWord (Nat.repeat revWordStepW n (pairWord rem acc)) = rem.reverse ++ acc := by
  induction n with
  | zero =>
      intro rem acc hle
      have h0 : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
      subst h0; simp [Nat.repeat]
  | succ n ih =>
      intro rem acc hle
      rw [repeat_succ_apply]
      cases rem with
      | nil =>
          simp only [revWordStepW, fstWord_pairWord, sndWord_pairWord]
          exact ih [] acc (Nat.zero_le _)
      | cons b rs =>
          simp only [revWordStepW, fstWord_pairWord, sndWord_pairWord,
            List.reverse_cons, List.append_assoc, List.singleton_append]
          exact ih rs (b :: acc) (by simp only [List.length_cons] at hle; omega)

/-- `revWordW w = w.reverse`. -/
@[simp] theorem revWordW_eq (w : Word) : revWordW w = w.reverse := by
  unfold revWordW
  simpa using repeat_revWordStepW w.length w [] (Nat.le_refl _)

/-- `revWordW` is computable in `CorePolyTimeFn`. -/
theorem core_revWordW {wFn : Word → Word} (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => revWordW (wFn u)) := by
  rcases hw with ⟨ww⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hacc := core_snd_of hst
  have hstep : CorePolyTimeFn (fun p => revWordStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem)
        (core_iteBool (core_headD_false hrem) (core_consBit_of hacc true)
          (core_consBit_of hacc false)))).of_eq fun p => by
      dsimp only [revWordStepW]
      cases h : fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b rs => cases b <;> simp
  have hloop := @core_loopN_bounded wFn (fun u => pairWord (wFn u) [])
    (fun st _ => revWordStepW st) ⟨ww⟩ (core_pair ⟨ww⟩ (core_const [])) hstep
    (fun u st => ∃ r acc : Word, st = pairWord r acc ∧ r.length + acc.length = (wFn u).length)
    (2 * ww.coeff + 2) ww.deg
    (fun u => ⟨wFn u, [], rfl, by simp⟩)
    (fun u _ ⟨r, acc, hst_eq, hsum⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ ww.deg := Nat.pow_pos (Nat.succ_pos _)
      have hlen := ww.len_le u
      have hbd : (pairWord r acc).length ≤ (2 * ww.coeff + 2) * (u.length + 1) ^ ww.deg := by
        rw [pairWord_length]
        have hC : (2 * ww.coeff + 2) * (u.length + 1) ^ ww.deg =
            2 * (ww.coeff * (u.length + 1) ^ ww.deg) + 2 * (u.length + 1) ^ ww.deg := by ring
        omega
      refine ⟨hbd, ?_⟩
      cases r with
      | nil => exact ⟨[], acc, by simp [revWordStepW], hsum⟩
      | cons b rs =>
          refine ⟨rs, b :: acc, by simp [revWordStepW], ?_⟩
          simp only [List.length_cons] at hsum ⊢; omega)
  exact core_snd_of hloop

/-- Gather the bits of `prev` at the unary wire indices encoded in `wsW` (in forward order). -/
def gatherWiresW (prev wsW : Word) : Word :=
  (decodeWordList (revWordListW wsW)).foldl (fun acc wU => getBitUnaryW prev wU :: acc) []

private theorem decodeWordList_revWordListW_eq (w : Word) :
    decodeWordList (revWordListW w) = (decodeWordList w).reverse := by
  unfold revWordListW
  have hfold : ∀ (ws acc : List Word),
      ws.foldl (fun a e => pairWord e a) (encodeWordList acc) = encodeWordList (ws.reverse ++ acc) := by
    intro ws
    induction ws with
    | nil => intro acc; rfl
    | cons e es ih =>
        intro acc
        simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact ih (e :: acc)
  have h := hfold (decodeWordList w) []
  simp only [encodeWordList, List.append_nil] at h
  rw [h, decodeWordList_encodeWordList]

/-- On `encodeWordList (ws.map unaryWord)`, `gatherWiresW prev` returns `ws.map (prev.getD · false)`. -/
@[simp] theorem gatherWiresW_encode (prev : Word) (ws : List Nat) :
    gatherWiresW prev (encodeWordList (ws.map unaryWord)) = ws.map fun w => prev.getD w false := by
  unfold gatherWiresW
  rw [decodeWordList_revWordListW_eq, decodeWordList_encodeWordList]
  have hfold : ∀ (xs : List Word) (acc : Word),
      xs.reverse.foldl (fun a wU => getBitUnaryW prev wU :: a) acc =
        xs.map (fun wU => getBitUnaryW prev wU) ++ acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x xs ih =>
        intro acc
        simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_cons, List.cons_append]
        rw [ih acc]
  have h := hfold (ws.map unaryWord) []
  rw [h, List.append_nil, List.map_map]
  apply List.map_congr_left
  intro w _
  exact getBitUnaryW_eq prev w

/-- `gatherWiresW` is computable in `CorePolyTimeFn`. -/
theorem core_gatherWiresW {prevFn wsFn : Word → Word}
    (hprev : CorePolyTimeFn prevFn) (hws : CorePolyTimeFn wsFn) :
    CorePolyTimeFn (fun u => gatherWiresW (prevFn u) (wsFn u)) := by
  have hstep : CorePolyTimeFn (fun p =>
      getBitUnaryW (prevFn (sndWord (sndWord p))) (fstWord p) :: fstWord (sndWord p)) := by
    have hbit := core_getBitUnaryW (core_comp hprev (core_snd_of core_snd)) core_fst
    have hacc := core_fst_of core_snd
    exact (core_iteBool hbit (core_consBit_of hacc true) (core_consBit_of hacc false)).of_eq fun p => by
      cases getBitUnaryW (prevFn (sndWord (sndWord p))) (fstWord p) <;> rfl
  exact @core_foldWordList_add (fun u => revWordListW (wsFn u)) (fun _ => [])
    (fun wU acc u => getBitUnaryW (prevFn u) wU :: acc)
    (core_revWordListW hws) (core_const []) hstep 1 0
    (fun _ _ acc _ => by simp)

/-- Extract the query word emitted by an encoded gate `gW` on `prev`:
`gatherWiresW prev (sndWord gW)` for `oracleGate`, and `[]` for all Boolean gates. -/
def encodedGateQueryW (prev gW : Word) : Word :=
  if fstWord gW == [true, false, true] then gatherWiresW prev (sndWord gW) else []

/-- On any encoded `g : OracleGate`, `encodedGateQueryW` returns `ws.map (prev.getD · false)` for
`oracleGate ws` and `[]` otherwise. -/
theorem encodedGateQueryW_encode (prev : Word) (g : OracleGate) :
    encodedGateQueryW prev (encodeOracleGate g) =
      match g with
      | .oracleGate ws => ws.map fun w => prev.getD w false
      | _ => [] := by
  cases g <;> simp [encodedGateQueryW, encodeOracleGate]

/-- `encodedGateQueryW` is computable in `CorePolyTimeFn`. -/
theorem core_encodedGateQueryW {prevFn gFn : Word → Word}
    (hprev : CorePolyTimeFn prevFn) (hg : CorePolyTimeFn gFn) :
    CorePolyTimeFn (fun u => encodedGateQueryW (prevFn u) (gFn u)) :=
  (core_iteBool (core_eq (core_fst_of hg) (core_const [true, false, true]))
    (core_gatherWiresW hprev (core_snd_of hg)) (core_const [])).of_eq fun _ => rfl

/-- Evaluate a single encoded gate `gW` on `(x, prev)` given its oracle answer bit `ansBit`. -/
def evalEncodedGateW (x prev gW : Word) (ansBit : Bool) : Bool :=
  let tag := fstWord gW
  let arg := sndWord gW
  if tag == [false, false, false] then arg.headD false
  else if tag == [false, false, true] then getBitUnaryW x arg
  else if tag == [false, true, false] then !(getBitUnaryW prev arg)
  else if tag == [false, true, true] then
    let bits := gatherWiresW prev arg
    (countTrueBitsW bits).length == bits.length
  else if tag == [true, false, false] then
    let bits := gatherWiresW prev arg
    !(countTrueBitsW bits).isEmpty
  else if tag == [true, false, true] then ansBit
  else false

private theorem countTrueBits_eq_length_iff (bits : Word) :
    countTrueBits bits = bits.length ↔ bits.all id = true := by
  induction bits with
  | nil => simp [countTrueBits]
  | cons b bs ih =>
      cases b with
      | true =>
          simp only [countTrueBits, List.filter_cons, id_eq, ↓reduceIte, List.length_cons,
            List.all_cons, Bool.true_and, Nat.add_right_cancel_iff] at ih ⊢
          exact ih
      | false =>
          have hle := countTrueBits_le_length bs
          simp only [countTrueBits, List.filter_cons, id_eq, Bool.false_eq_true, ↓reduceIte,
            List.length_cons, List.all_cons, Bool.false_and, Bool.false_eq_true, iff_false]
          unfold countTrueBits at hle
          omega

private theorem countTrueBits_ne_zero_iff (bits : Word) :
    countTrueBits bits ≠ 0 ↔ bits.any id = true := by
  induction bits with
  | nil => simp [countTrueBits]
  | cons b bs ih =>
      cases b with
      | true => simp [countTrueBits]
      | false =>
          simp [countTrueBits, List.filter_cons, List.any_cons, ih]

/-- On an encoded gate `encodeOracleGate g` with `ansBit = A (encodedGateQueryW prev (encodeOracleGate g))`,
`evalEncodedGateW` agrees exactly with `evalOracleGate A x prev g`. -/
theorem evalEncodedGateW_encode (A : Word → Bool) (x prev : Word) (g : OracleGate) :
    evalEncodedGateW x prev (encodeOracleGate g) (A (encodedGateQueryW prev (encodeOracleGate g))) =
      evalOracleGate A x prev g := by
  cases g with
  | constGate b => simp [evalEncodedGateW, encodeOracleGate, evalOracleGate]
  | inputBit i => simp [evalEncodedGateW, encodeOracleGate, evalOracleGate, getBitUnaryW_eq]
  | notGate w => simp [evalEncodedGateW, encodeOracleGate, evalOracleGate, getBitUnaryW_eq]
  | andGate ws =>
      simp only [evalEncodedGateW, encodeOracleGate, fstWord_pairWord, sndWord_pairWord,
        evalOracleGate, gatherWiresW_encode, countTrueBitsW_eq, unaryWord_length,
        show ([false, true, true] == [false, false, false]) = false from rfl,
        show ([false, true, true] == [false, false, true]) = false from rfl,
        show ([false, true, true] == [false, true, false]) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, countTrueBits_eq_length_iff, List.all_map]
      rfl
  | orGate ws =>
      simp only [evalEncodedGateW, encodeOracleGate, fstWord_pairWord, sndWord_pairWord,
        evalOracleGate, gatherWiresW_encode, countTrueBitsW_eq,
        show ([true, false, false] == [false, false, false]) = false from rfl,
        show ([true, false, false] == [false, false, true]) = false from rfl,
        show ([true, false, false] == [false, true, false]) = false from rfl,
        show ([true, false, false] == [false, true, true]) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
      constructor
      · rintro ⟨_, hmem⟩
        have hpos : countTrueBits (ws.map fun w => prev.getD w false) ≠ 0 := by
          intro h0; rw [h0, unaryWord] at hmem; simp at hmem
        have := (countTrueBits_ne_zero_iff _).mp hpos
        simpa [List.any_map] using this
      · intro hany
        have hpos := (countTrueBits_ne_zero_iff (ws.map fun w => prev.getD w false)).mpr
          (by simpa [List.any_map] using hany)
        cases h : countTrueBits (ws.map fun w => prev.getD w false) with
        | zero => exact absurd h hpos
        | succ k => exact ⟨true, by simp [unaryWord]⟩
  | oracleGate ws =>
      simp [evalEncodedGateW, encodeOracleGate, encodedGateQueryW, evalOracleGate,
        gatherWiresW_encode]

/-- `evalEncodedGateW` is computable in `CorePolyTimeFn`. -/
theorem core_evalEncodedGateW {xFn prevFn gFn ansFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hprev : CorePolyTimeFn prevFn)
    (hg : CorePolyTimeFn gFn) (hans : CorePolyTimeFn ansFn) :
    CorePolyTimeFn (fun u =>
      [evalEncodedGateW (xFn u) (prevFn u) (gFn u) ((ansFn u).headD false)]) := by
  have htag := core_fst_of hg
  have harg := core_snd_of hg
  have hbits := core_gatherWiresW hprev harg
  have hcnt := core_countTrueBitsW hbits
  have h0 : CorePolyTimeFn (fun u => [(sndWord (gFn u)).headD false]) := core_headD_false harg
  have h1 : CorePolyTimeFn (fun u => [getBitUnaryW (xFn u) (sndWord (gFn u))]) :=
    core_getBitUnaryW hx harg
  have h2 : CorePolyTimeFn (fun u => [!(getBitUnaryW (prevFn u) (sndWord (gFn u)))]) :=
    core_notBool (core_getBitUnaryW hprev harg)
  have h3 : CorePolyTimeFn (fun u =>
      [(countTrueBitsW (gatherWiresW (prevFn u) (sndWord (gFn u)))).length ==
        (gatherWiresW (prevFn u) (sndWord (gFn u))).length]) :=
    (core_lenEq hcnt hbits).of_eq fun u =>
      congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, beq_iff_eq]))
  have h4 : CorePolyTimeFn (fun u =>
      [!(countTrueBitsW (gatherWiresW (prevFn u) (sndWord (gFn u)))).isEmpty]) :=
    (core_notBool (core_isNil_of hcnt)).of_eq fun u => by
      cases countTrueBitsW (gatherWiresW (prevFn u) (sndWord (gFn u))) <;> rfl
  have h5 : CorePolyTimeFn (fun u => [(ansFn u).headD false]) := core_headD_false hans
  exact (core_iteBool (core_eq htag (core_const [false, false, false])) h0
    (core_iteBool (core_eq htag (core_const [false, false, true])) h1
      (core_iteBool (core_eq htag (core_const [false, true, false])) h2
        (core_iteBool (core_eq htag (core_const [false, true, true])) h3
          (core_iteBool (core_eq htag (core_const [true, false, false])) h4
            (core_iteBool (core_eq htag (core_const [true, false, true])) h5
              (core_const [false]))))))).of_eq fun u => by
    dsimp only [evalEncodedGateW]
    split_ifs <;> rfl

/-- Evaluate an encoded layer `layerW` on `(x, prev)` given the parallel oracle answer vector `ansW`. -/
def evalEncodedLayerW (x prev layerW ansW : Word) : Word :=
  revWordW (sndWord ((decodeWordList layerW).foldl
    (fun st gW =>
      let ansRem := fstWord st
      let revOut := sndWord st
      pairWord ansRem.tail (evalEncodedGateW x prev gW (ansRem.headD false) :: revOut))
    (pairWord ansW [])))

/-- On `encodeOracleLayer gs` with the layer's exact parallel oracle answer vector,
`evalEncodedLayerW` equals `evalOracleAC0Layer A x prev gs`. -/
theorem evalEncodedLayerW_encode (A : Word → Bool) (x prev : Word) (gs : List OracleGate) :
    evalEncodedLayerW x prev (encodeOracleLayer gs)
      (gs.map fun g => A (encodedGateQueryW prev (encodeOracleGate g))) =
      evalOracleAC0Layer A x prev gs := by
  unfold evalEncodedLayerW encodeOracleLayer evalOracleAC0Layer
  rw [decodeWordList_encodeWordList]
  have hfold : ∀ (gs' : List OracleGate) (revOut : Word),
      sndWord ((gs'.map encodeOracleGate).foldl
        (fun st gW =>
          let ansRem := fstWord st
          let ro := sndWord st
          pairWord ansRem.tail (evalEncodedGateW x prev gW (ansRem.headD false) :: ro))
        (pairWord (gs'.map fun g => A (encodedGateQueryW prev (encodeOracleGate g))) revOut)) =
      (gs'.map (evalOracleGate A x prev)).reverse ++ revOut := by
    intro gs'
    induction gs' with
    | nil => intro revOut; simp
    | cons g gs' ih =>
        intro revOut
        simp only [List.map_cons, List.foldl_cons, fstWord_pairWord, sndWord_pairWord,
          List.headD_cons, List.tail_cons, evalEncodedGateW_encode, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        exact ih (evalOracleGate A x prev g :: revOut)
  rw [hfold gs [], List.append_nil, revWordW_eq, List.reverse_reverse]

/-- `evalEncodedLayerW` is computable in `CorePolyTimeFn`. -/
theorem core_evalEncodedLayerW {xFn prevFn layerFn ansFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (hprev : CorePolyTimeFn prevFn)
    (hlayer : CorePolyTimeFn layerFn) (hans : CorePolyTimeFn ansFn) :
    CorePolyTimeFn (fun u => evalEncodedLayerW (xFn u) (prevFn u) (layerFn u) (ansFn u)) := by
  rcases hlayer with ⟨wl⟩
  rcases hans with ⟨wa⟩
  have hst := core_fst_of core_snd
  have hansRem := core_fst_of hst
  have hrevOut := core_snd_of hst
  have hu := core_snd_of core_snd
  have hbit := core_evalEncodedGateW (core_comp hx hu) (core_comp hprev hu) core_fst hansRem
  have hstep : CorePolyTimeFn (fun p =>
      let gW := fstWord p
      let st := fstWord (sndWord p)
      let u := sndWord (sndWord p)
      pairWord (fstWord st).tail
        (evalEncodedGateW (xFn u) (prevFn u) gW ((fstWord st).headD false) :: sndWord st)) :=
    (core_pair (core_tailW_of hansRem)
      (core_iteBool hbit (core_consBit_of hrevOut true) (core_consBit_of hrevOut false))).of_eq
      fun p => by
        dsimp only
        cases evalEncodedGateW (xFn (sndWord (sndWord p))) (prevFn (sndWord (sndWord p)))
          (fstWord p) ((fstWord (fstWord (sndWord p))).headD false) <;> rfl
  let Cbd := 2 * wa.coeff + wl.coeff + 2
  let Dbd := max wa.deg wl.deg
  have hfold := @core_foldWordList layerFn (fun u => pairWord (ansFn u) [])
    (fun gW st u =>
      pairWord (fstWord st).tail
        (evalEncodedGateW (xFn u) (prevFn u) gW ((fstWord st).headD false) :: sndWord st))
    ⟨wl⟩ (core_pair ⟨wa⟩ (core_const [])) hstep
    (fun u rem st =>
      ∃ ar ro : Word, st = pairWord ar ro ∧ ar.length ≤ (ansFn u).length ∧
        ro.length + rem.length ≤ (layerFn u).length)
    Cbd Dbd
    (fun u => ⟨ansFn u, [], rfl, Nat.le_refl _, by simp⟩)
    (fun u rem st _ hpair ⟨ar, ro, hst_eq, har_le, hsum_le⟩ => by
      subst hst_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ Dbd := Nat.pow_pos hn
      have ha_le : (ansFn u).length ≤ wa.coeff * (u.length + 1) ^ Dbd :=
        Nat.le_trans (wa.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hl_le : (layerFn u).length ≤ wl.coeff * (u.length + 1) ^ Dbd :=
        Nat.le_trans (wl.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      have hbd : (pairWord ar ro).length ≤ Cbd * (u.length + 1) ^ Dbd := by
        rw [pairWord_length]
        have hC : Cbd * (u.length + 1) ^ Dbd =
            2 * (wa.coeff * (u.length + 1) ^ Dbd) + wl.coeff * (u.length + 1) ^ Dbd +
            2 * (u.length + 1) ^ Dbd := by dsimp only [Cbd]; ring
        omega
      refine ⟨hbd, ?_⟩
      have hsnd_lt : (sndWord rem).length < rem.length := by
        have hrem_eq : rem = pairWord (fstWord rem) (sndWord rem) :=
          (beq_iff_eq.mp hpair).symm
        conv_rhs => rw [hrem_eq, pairWord_length]
        omega
      refine ⟨ar.tail,
        evalEncodedGateW (xFn u) (prevFn u) (fstWord rem) (ar.headD false) :: ro,
        by simp, Nat.le_trans (by cases ar <;> simp) har_le, ?_⟩
      simp only [List.length_cons]; omega)
    (fun u rem st _ _ ⟨ar, ro, hst_eq, har_le, hsum_le⟩ => by
      subst hst_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ Dbd := Nat.pow_pos hn
      have ha_le : (ansFn u).length ≤ wa.coeff * (u.length + 1) ^ Dbd :=
        Nat.le_trans (wa.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hl_le : (layerFn u).length ≤ wl.coeff * (u.length + 1) ^ Dbd :=
        Nat.le_trans (wl.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      rw [pairWord_length]
      have hC : Cbd * (u.length + 1) ^ Dbd =
          2 * (wa.coeff * (u.length + 1) ^ Dbd) + wl.coeff * (u.length + 1) ^ Dbd +
          2 * (u.length + 1) ^ Dbd := by dsimp only [Cbd]; ring
      omega)
  exact core_revWordW (core_snd_of hfold)

/-- Replay the first `k` layers of an encoded circuit `encC` on input `x` using encoded oracle-answer
history `histW`. -/
def replayAC0LayersW (x encC histW : Word) : Nat → Word
  | 0 => false :: true :: x
  | k + 1 =>
      let prev := replayAC0LayersW x encC histW k
      let layerW := getElemUnaryW encC (unaryWord k)
      let ansK := getElemUnaryW histW (unaryWord k)
      evalEncodedLayerW x prev layerW ansK

/-- For every fixed constant `k`, `replayAC0LayersW · · · k` is computable in `CorePolyTimeFn`. -/
theorem core_replayAC0LayersW {xFn encFn histFn : Word → Word}
    (hx : CorePolyTimeFn xFn) (henc : CorePolyTimeFn encFn) (hhist : CorePolyTimeFn histFn) :
    ∀ k : Nat, CorePolyTimeFn (fun u => replayAC0LayersW (xFn u) (encFn u) (histFn u) k)
  | 0 => core_consBit_of (core_consBit_of hx true) false
  | k + 1 =>
      core_evalEncodedLayerW hx (core_replayAC0LayersW hx henc hhist k)
        (core_getElemUnaryW henc (core_const (unaryWord k)))
        (core_getElemUnaryW hhist (core_const (unaryWord k)))

/-- **Direction 1 (`AC⁰(A) ⊆ P_{||d}^A`):**
Every uniform polynomial-size depth-`d` `AC⁰(A)` language is decided by a `d`-round
`MultiRoundParallelMachine d` making parallel queries to `A`. -/
theorem oracle_ac0_subset_multiRoundParallel {d : Nat} {A L : Word → Bool}
    (hL : InUniformOracleAC0 d A L) : InMultiRoundParallel d A L := by
  rcases hL with ⟨fam, hfam_poly, hfam_eq⟩
  let gen (x : Word) : Word := encodeOracleAC0 (fam x.length)
  have hgen_poly : CorePolyTimeFn gen := hfam_poly
  let roundGen (i : Fin d) (p : Word) : Word :=
    let x := fstWord p
    let histW := sndWord p
    let prev := replayAC0LayersW x (gen x) histW i.val
    let layerW := getElemUnaryW (gen x) (unaryWord i.val)
    mapWordListW (fun gW pr => encodedGateQueryW pr gW) layerW prev
  have hroundGen_poly : ∀ i : Fin d, CorePolyTimeFn (roundGen i) := by
    intro i
    have hx := core_fst
    have hhist := core_snd
    have hgen := core_comp hgen_poly hx
    have hprev := core_replayAC0LayersW hx hgen hhist i.val
    have hlayer := core_getElemUnaryW hgen (core_const (unaryWord i.val))
    rcases hlayer with ⟨wl⟩
    rcases hprev with ⟨wp⟩
    refine core_mapWordListW ⟨wl⟩ ⟨wp⟩ (core_encodedGateQueryW core_snd core_fst)
      (wl.coeff + 1) wl.deg (fun p gW hgW => ?_)
    have hq_le : (encodedGateQueryW (replayAC0LayersW (fstWord p) (gen (fstWord p)) (sndWord p) i.val) gW).length ≤
        gW.length := by
      unfold encodedGateQueryW
      split_ifs
      · unfold gatherWiresW
        have hfold_len : ∀ (ws : List Word) (acc : Word),
            (ws.foldl (fun a wU =>
              getBitUnaryW (replayAC0LayersW (fstWord p) (gen (fstWord p)) (sndWord p) i.val) wU :: a) acc).length =
            acc.length + ws.length := by
          intro ws; induction ws with
          | nil => intro acc; simp
          | cons _ _ ih => intro acc; simp [ih]; omega
        rw [hfold_len, List.length_nil, Nat.zero_add, decodeWordList_revWordListW_eq,
          List.length_reverse]
        exact Nat.le_trans (length_decodeWordList_le _) (sndWord_length_le gW)
      · simp
    have h1 : 1 ≤ (p.length + 1) ^ wl.deg := Nat.pow_pos (Nat.succ_pos _)
    have hle := Nat.le_trans hq_le (Nat.le_trans hgW (wl.len_le p))
    rw [Nat.add_mul, Nat.one_mul]; omega
  let decOut (p : Word) : Bool :=
    (replayAC0LayersW (fstWord p) (gen (fstWord p)) (sndWord p) d).headD false
  have hdecOut_poly : CorePolyTimeFn (fun p => [decOut p]) :=
    core_headD_false (core_replayAC0LayersW core_fst (core_comp hgen_poly core_fst) core_snd d)
  let M : MultiRoundParallelMachine d :=
    { roundQueryGen := roundGen
      roundQueryGen_poly := hroundGen_poly
      decideOut := decOut
      decideOut_poly := hdecOut_poly }
  refine ⟨M, fun x => ?_⟩
  have hget_layer : ∀ (k : Nat) (hk : k < d),
      getElemUnaryW (gen x) (unaryWord k) = encodeOracleLayer ((fam x.length).layers ⟨k, hk⟩) := by
    intro k hk
    dsimp only [gen, encodeOracleAC0]
    rw [getElemUnaryW_encodeWordList]
    have hlt : k < ((List.finRange d).map fun i => encodeOracleLayer ((fam x.length).layers i)).length := by
      simp [hk]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_map, List.getElem_finRange]
    rfl
  have hreplay : ∀ (k : Nat) (hk : k ≤ d),
      replayAC0LayersW x (gen x) (encodeWordList (execHistory M A x k hk)) k =
        evalOracleAC0UpTo (fam x.length) A x k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hk' : k ≤ d := Nat.le_of_succ_le hk
        have hk_lt : k < d := hk
        have hstep_hist : execHistory M A x (k + 1) hk =
            execHistory M A x k hk' ++
              [((fam x.length).layers ⟨k, hk_lt⟩).map fun g =>
                A (encodedGateQueryW (evalOracleAC0UpTo (fam x.length) A x k hk')
                  (encodeOracleGate g))] := by
          change execHistory M A x k hk' ++ _ = _
          congr 1; congr 1
          dsimp only [M, roundGen]
          rw [fstWord_pairWord, sndWord_pairWord, ih hk', hget_layer k hk_lt, encodeOracleLayer,
            mapWordListW_encodeWordList, decodeWordList_encodeWordList, List.map_map, List.map_map]
          rfl
        have hprefix : ∀ (j : Nat) (hj : j ≤ k),
            replayAC0LayersW x (gen x) (encodeWordList (execHistory M A x (k + 1) hk)) j =
              replayAC0LayersW x (gen x) (encodeWordList (execHistory M A x k hk')) j := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ihj =>
              intro hj
              dsimp only [replayAC0LayersW]
              rw [ihj (Nat.le_of_succ_le hj), getElemUnaryW_encodeWordList,
                getElemUnaryW_encodeWordList, hstep_hist]
              have hlen : (execHistory M A x k hk').length = k := execHistory_length M A x k hk'
              simp only [List.getElem!_eq_getElem?_getD]
              rw [List.getElem?_append_left (by omega : j < (execHistory M A x k hk').length)]
        dsimp only [replayAC0LayersW, evalOracleAC0UpTo]
        rw [hprefix k (Nat.le_refl k), ih hk', hget_layer k hk_lt, getElemUnaryW_encodeWordList,
          hstep_hist]
        have hlen : (execHistory M A x k hk').length = k := execHistory_length M A x k hk'
        rw [List.getElem!_eq_getElem?_getD,
          List.getElem?_append_right (by omega : (execHistory M A x k hk').length ≤ k),
          hlen, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        exact evalEncodedLayerW_encode A x _ _
  unfold MultiRoundParallelMachine.eval
  dsimp only [M, decOut]
  rw [fstWord_pairWord, sndWord_pairWord, hreplay d (Nat.le_refl d)]
  exact hfam_eq x

/-- Corollary: for every fixed constant depth `d ≥ 1`, `AC⁰_d(NP) ⊆ P_{||1}^{NP}`. -/
theorem oracle_ac0_np_subset_oneRoundParallelNP {d : Nat} (hd : 1 ≤ d) {L : Word → Bool}
    (hL : InUniformOracleAC0NP d L) : InMultiRoundParallelNP 1 L := by
  rcases hL with ⟨A, hA, hC⟩
  exact (buss_hay_constant_round_collapse d hd L).mp ⟨A, hA, oracle_ac0_subset_multiRoundParallel hC⟩

/-! ### Direction 2: `P_{||1}^{NP} ⊆ AC⁰_4(NP)` via Uniform Depth-4 Census Circuits -/

/-- Wire indices into `false :: true :: x` (`x.length = n`) that materialize `pairWord prefix x`:
constant prefix bits `(SATCertificate.unary prefix.length ++ prefix)` map to wire `0` (`false`)
or wire `1` (`true`), followed by input wires `2, 3, ..., n + 1`. -/
def pairPrefixWires (pfx : Word) (n : Nat) : List Nat :=
  (SATCertificate.unary pfx.length ++ pfx).map (fun b => if b then 1 else 0) ++
    (List.range n).map (· + 2)

/-- Evaluating `pairPrefixWires pfx x.length` against base wires `false :: true :: x` produces
`pairWord pfx x` verbatim! -/
theorem map_pairPrefixWires_eq (pfx x : Word) :
    (pairPrefixWires pfx x.length).map (fun w => (false :: true :: x).getD w false) =
      pairWord pfx x := by
  unfold pairPrefixWires pairWord
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · conv_rhs => rw [← List.map_id (SATCertificate.unary pfx.length ++ pfx)]
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  · apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range, Function.comp_def,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hi1,
        Option.getD_some]

/-- `CorePolyTimeFn`-computable bit-list-to-unary-wire-list encoder: converts each bit `b` of `w`
into `unaryWord (if b then 1 else 0)` in `encodeWordList` format. -/
def bitsToConstWiresW (w : Word) : Word :=
  (revWordW w).foldl (fun acc b => pairWord (if b then [true] else []) acc) []

private theorem bitsToConstWiresW_eq (w : Word) :
    bitsToConstWiresW w = encodeWordList (w.map fun b => unaryWord (if b then 1 else 0)) := by
  unfold bitsToConstWiresW
  rw [revWordW_eq]
  have hfold : ∀ (xs : Word) (acc : List Word),
      xs.reverse.foldl (fun a b => pairWord (if b then [true] else []) a) (encodeWordList acc) =
        encodeWordList ((xs.map fun b => unaryWord (if b then 1 else 0)) ++ acc) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons b bs ih =>
        intro acc
        simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_cons, List.cons_append]
        have h1 : (if b then [true] else []) = unaryWord (if b then 1 else 0) := by
          cases b <;> rfl
        rw [h1, ih acc]
        rfl
  simpa [encodeWordList] using hfold w []

private theorem core_bitsToConstWiresW {wFn : Word → Word} (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => bitsToConstWiresW (wFn u)) := by
  have hr := core_revWordW hw
  rcases hr with ⟨wr⟩
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hacc := core_snd_of hst
  let stepFn (st : Word) : Word :=
    match fstWord st with
    | [] => st
    | b :: rs => pairWord rs (pairWord (if b then [true] else []) (sndWord st))
  have hstep : CorePolyTimeFn (fun p => stepFn (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst
      (core_pair (core_tailW_of hrem)
        (core_iteBool (core_headD_false hrem)
          (core_pair (core_const [true]) hacc)
          (core_pair (core_const []) hacc)))).of_eq fun p => by
      dsimp only [stepFn]
      cases fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b rs => cases b <;> simp
  have hrepeat_eq : ∀ (n : Nat) (rem acc : Word), rem.length ≤ n →
      sndWord (Nat.repeat stepFn n (pairWord rem acc)) =
        rem.foldl (fun a b => pairWord (if b then [true] else []) a) acc := by
    intro n
    induction n with
    | zero =>
        intro rem acc hle
        have h0 : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
        subst h0; simp [Nat.repeat]
    | succ n ih =>
        intro rem acc hle
        rw [repeat_succ_apply]
        cases rem with
        | nil =>
            simp only [stepFn, fstWord_pairWord, sndWord_pairWord]
            exact ih [] acc (Nat.zero_le _)
        | cons b rs =>
            simp only [stepFn, fstWord_pairWord, sndWord_pairWord, List.foldl_cons]
            exact ih rs (pairWord (if b then [true] else []) acc)
              (by simp only [List.length_cons] at hle; omega)
  have hloop := @core_loopN_bounded (fun u => revWordW (wFn u))
    (fun u => pairWord (revWordW (wFn u)) [])
    (fun st _ => stepFn st) ⟨wr⟩ (core_pair ⟨wr⟩ (core_const [])) hstep
    (fun u st => ∃ r acc : Word, st = pairWord r acc ∧ r.length ≤ (revWordW (wFn u)).length ∧
      3 * r.length + acc.length ≤ 3 * (revWordW (wFn u)).length)
    (5 * wr.coeff + 2) wr.deg
    (fun u => ⟨revWordW (wFn u), [], rfl, Nat.le_refl _, by simp⟩)
    (fun u _ ⟨r, acc, hst_eq, hr_le, hsum_le⟩ => by
      subst hst_eq
      have h1 : 1 ≤ (u.length + 1) ^ wr.deg := Nat.pow_pos (Nat.succ_pos _)
      have hlen := wr.len_le u
      have hbd : (pairWord r acc).length ≤ (5 * wr.coeff + 2) * (u.length + 1) ^ wr.deg := by
        rw [pairWord_length]
        have hC : (5 * wr.coeff + 2) * (u.length + 1) ^ wr.deg =
            5 * (wr.coeff * (u.length + 1) ^ wr.deg) + 2 * (u.length + 1) ^ wr.deg := by ring
        omega
      refine ⟨hbd, ?_⟩
      cases r with
      | nil => exact ⟨[], acc, by simp [stepFn], hr_le, hsum_le⟩
      | cons b rs =>
          refine ⟨rs, pairWord (if b then [true] else []) acc, by simp [stepFn],
            by simp only [List.length_cons] at hr_le; omega, ?_⟩
          rw [pairWord_length]
          have hb : (if b then [true] else []).length ≤ 1 := by cases b <;> simp
          simp only [List.length_cons] at hsum_le
          omega)
  exact (core_snd_of hloop).of_eq fun u => hrepeat_eq _ _ [] (Nat.le_refl _)

/-- `CorePolyTimeFn`-computable verifier for the prefix-first `NP` oracle used by our depth-4
`AC⁰(NP)` circuit simulation of `M : MultiRoundParallelMachine 1`.
- Query `pairWord (pairWord [false] cU) x`: `cU.length ≤ countYes A (qs1 x)`.
- Query `pairWord (pairWord [true] cU) x`: `∃ valid witness batch W` of size `cU.length` with
  `M.decideOut (pairWord x (encodeWordList [charVec ... W])) = true`. -/
def ac0Depth4Ver (M : MultiRoundParallelMachine 1) (verA : Word → Word → Bool)
    (q W : Word) : Bool :=
  isPairWord q && isPairWord (fstWord q) &&
    let hdr := fstWord q
    let tag := fstWord hdr
    let cU := sndWord hdr
    let x := sndWord q
    let qsW := M.roundQueryGen ⟨0, by decide⟩ (pairWord x [])
    if tag == [false] then
      verifyWitnessBatchW verA qsW cU W
    else if tag == [true] then
      verifyWitnessBatchW verA qsW cU W &&
        M.decideOut (pairWord x (pairWord (charVecW (countWordListW qsW) (extractWitIdxsW W)) []))
    else false

/-- `ac0Depth4Ver` is computable in `CorePolyTimeFn`. -/
theorem core_ac0Depth4Ver (M : MultiRoundParallelMachine 1) {verA : Word → Word → Bool}
    (hverA : CorePolyTimeFn (fun p => [verA (fstWord p) (sndWord p)])) :
    CorePolyTimeFn (fun p => [ac0Depth4Ver M verA (fstWord p) (sndWord p)]) := by
  have hq := core_fst; have hW := core_snd
  have hhdr := core_fst_of hq; have hx := core_snd_of hq
  have htag := core_fst_of hhdr; have hcU := core_snd_of hhdr
  have hqs := core_comp (M.roundQueryGen_poly ⟨0, by decide⟩) (core_pair hx (core_const []))
  have hvb := core_verifyWitnessBatchW hverA hqs hcU hW
  have ha := core_charVecW (core_countWordListW hqs) (core_extractWitIdxsW hW)
  have hdec := core_comp M.decideOut_poly (core_pair hx (core_pair ha (core_const [])))
  have hbr : CorePolyTimeFn (fun p =>
      [let q := fstWord p; let W := sndWord p
       let hdr := fstWord q; let tag := fstWord hdr; let cU := sndWord hdr; let x := sndWord q
       let qsW := M.roundQueryGen ⟨0, by decide⟩ (pairWord x [])
       if tag == [false] then verifyWitnessBatchW verA qsW cU W
       else if tag == [true] then
         verifyWitnessBatchW verA qsW cU W &&
           M.decideOut (pairWord x (pairWord (charVecW (countWordListW qsW) (extractWitIdxsW W)) []))
       else false]) :=
    (core_iteBool (core_eq htag (core_const [false])) hvb
      (core_iteBool (core_eq htag (core_const [true])) (core_andBool hvb hdec)
        (core_const [false]))).of_eq fun _ => by dsimp only; split_ifs <;> rfl
  exact (core_andBool (core_andBool (core_isPairWord hq) (core_isPairWord hhdr)) hbr).of_eq fun _ => by
    simp only [ac0Depth4Ver, Bool.and_assoc]

/-- Concrete depth-4 `AC⁰` circuit computing `⋁_{c=0}^{m} (C_c ∧ ¬C_{c+1} ∧ Acc_c)` on `n`-bit
inputs with oracle queries strictly confined to Layer 0:
- Layer 0 (`2m + 3` gates): `C_0, ..., C_{m+1}` followed by `Acc_0, ..., Acc_m`
- Layer 1 (`3m + 3` gates): `[C_0..C_m] ++ [¬C_1..¬C_{m+1}] ++ [Acc_0..Acc_m]`
- Layer 2 (`m + 1` gates): `C_c ∧ ¬C_{c+1} ∧ Acc_c` for `0 ≤ c ≤ m`
- Layer 3 (`1` gate): `⋁_{c=0}^{m} (C_c ∧ ¬C_{c+1} ∧ Acc_c)`. -/
def censusDepth4Circuit (m n : Nat) : OracleAC0Circuit 4 where
  layers
    | ⟨0, _⟩ =>
        ((List.range (m + 2)).map fun c =>
          OracleGate.oracleGate (pairPrefixWires (pairWord [false] (unaryWord c)) n)) ++
        ((List.range (m + 1)).map fun c =>
          OracleGate.oracleGate (pairPrefixWires (pairWord [true] (unaryWord c)) n))
    | ⟨1, _⟩ =>
        ((List.range (m + 1)).map fun c => OracleGate.andGate [c]) ++
        ((List.range (m + 1)).map fun c => OracleGate.notGate (c + 1)) ++
        ((List.range (m + 1)).map fun c => OracleGate.andGate [m + 2 + c])
    | ⟨2, _⟩ =>
        (List.range (m + 1)).map fun c =>
          OracleGate.andGate [c, m + 1 + c, 2 * (m + 1) + c]
    | ⟨3, _⟩ =>
        [OracleGate.orGate (List.range (m + 1))]

/-- Exact evaluation theorem for `censusDepth4Circuit m n`:
whenever oracle `B` answers `C_c = decide (c ≤ c*)` for `0 ≤ c ≤ m + 1` with `c* ≤ m`, the
depth-4 circuit evaluates to `B (pairWord (pairWord [true] (unaryWord c*)) x)`! -/
theorem evalOracleAC0_censusDepth4Circuit (B : Word → Bool) (x : Word) (m cStar : Nat)
    (hcStar : cStar ≤ m)
    (hC : ∀ c : Nat, c ≤ m + 1 →
      B (pairWord (pairWord [false] (unaryWord c)) x) = decide (c ≤ cStar)) :
    evalOracleAC0 (censusDepth4Circuit m x.length) B x =
      B (pairWord (pairWord [true] (unaryWord cStar)) x) := by
  unfold evalOracleAC0 evalOracleAC0UpTo evalOracleAC0Layer
  set L0 := ((censusDepth4Circuit m x.length).layers ⟨0, by decide⟩).map
    (evalOracleGate B x (false :: true :: x))
  set L1 := ((censusDepth4Circuit m x.length).layers ⟨1, by decide⟩).map
    (evalOracleGate B x L0)
  set L2 := ((censusDepth4Circuit m x.length).layers ⟨2, by decide⟩).map
    (evalOracleGate B x L1)
  have hL0_C : ∀ c : Nat, c ≤ m + 1 → L0.getD c false = decide (c ≤ cStar) := by
    intro c hc
    dsimp only [L0, censusDepth4Circuit]
    rw [List.map_append, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getElem?_map, List.getElem?_range (by omega : c < m + 2),
      Option.map_some, Option.getD_some, evalOracleGate, map_pairPrefixWires_eq]
    exact hC c hc
  have hL0_Acc : ∀ c : Nat, c ≤ m →
      L0.getD (m + 2 + c) false = B (pairWord (pairWord [true] (unaryWord c)) x) := by
    intro c hc
    dsimp only [L0, censusDepth4Circuit]
    rw [List.map_append, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.length_map, List.length_range,
      show m + 2 + c - (m + 2) = c by omega,
      List.getElem?_map, List.getElem?_range (by omega : c < m + 1),
      Option.map_some, Option.getD_some, evalOracleGate, map_pairPrefixWires_eq]
  have hL1_0 : ∀ c : Nat, c ≤ m → L1.getD c false = decide (c ≤ cStar) := by
    intro c hc
    dsimp only [L1, censusDepth4Circuit]
    rw [List.map_append, List.map_append, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getElem?_map, List.getElem?_range (by omega : c < m + 1),
      Option.map_some, Option.getD_some, evalOracleGate, List.all_cons, List.all_nil, Bool.and_true]
    exact hL0_C c (by omega)
  have hL1_1 : ∀ c : Nat, c ≤ m → L1.getD (m + 1 + c) false = !(decide (c + 1 ≤ cStar)) := by
    intro c hc
    dsimp only [L1, censusDepth4Circuit]
    rw [List.map_append, List.map_append, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.length_map, List.length_range, show m + 1 + c - (m + 1) = c by omega]
    rw [List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getElem?_map, List.getElem?_range (by omega : c < m + 1),
      Option.map_some, Option.getD_some, evalOracleGate]
    exact congrArg (!·) (hL0_C (c + 1) (by omega))
  have hL1_2 : ∀ c : Nat, c ≤ m →
      L1.getD (2 * (m + 1) + c) false = B (pairWord (pairWord [true] (unaryWord c)) x) := by
    intro c hc
    dsimp only [L1, censusDepth4Circuit]
    rw [List.map_append, List.map_append, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.length_map, List.length_range,
      show 2 * (m + 1) + c - (m + 1) = m + 1 + c by omega]
    rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.length_map, List.length_range, show m + 1 + c - (m + 1) = c by omega,
      List.getElem?_map, List.getElem?_range (by omega : c < m + 1),
      Option.map_some, Option.getD_some, evalOracleGate, List.all_cons, List.all_nil, Bool.and_true]
    exact hL0_Acc c hc
  have hL2_c : ∀ c : Nat, c ≤ m →
      L2.getD c false =
        (decide (c = cStar) && B (pairWord (pairWord [true] (unaryWord c)) x)) := by
    intro c hc
    dsimp only [L2, censusDepth4Circuit]
    rw [List.getD_eq_getElem?_getD]
    simp only [List.getElem?_map, List.getElem?_range (by omega : c < m + 1),
      Option.map_some, Option.getD_some, evalOracleGate, List.all_cons, List.all_nil, Bool.and_true]
    rw [hL1_0 c hc, hL1_1 c hc, hL1_2 c hc]
    by_cases hEq : c = cStar
    · subst hEq
      have h1 : decide (c ≤ c) = true := decide_eq_true (Nat.le_refl _)
      have h2 : decide (c + 1 ≤ c) = false := decide_eq_false (by omega)
      simp [h1, h2]
    · have hfalse : (decide (c ≤ cStar) && !(decide (c + 1 ≤ cStar))) = false := by
        by_cases hle : c ≤ cStar
        · have hle2 : c + 1 ≤ cStar := by omega
          rw [decide_eq_true hle, decide_eq_true hle2]; rfl
        · rw [decide_eq_false hle]; rfl
      rw [← Bool.and_assoc, hfalse, decide_eq_false hEq]
  change (([OracleGate.orGate (List.range (m + 1))].map (evalOracleGate B x L2)).headD false) = _
  simp only [List.map_cons, List.map_nil, List.headD_cons, evalOracleGate]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc_mem, hc_true⟩
    rw [List.mem_range] at hc_mem
    rw [hL2_c c (by omega), Bool.and_eq_true, decide_eq_true_eq] at hc_true
    rcases hc_true with ⟨rfl, hB⟩
    exact hB
  · intro hB
    refine ⟨cStar, List.mem_range.mpr (by omega), ?_⟩
    rw [hL2_c cStar hcStar]
    simp [hB]

/-- `CorePolyTimeFn`-computable encoder of `censusDepth4Circuit (mFn u).length u.length`. -/
theorem core_encodeOracleAC0_censusDepth4Circuit {mFn : Word → Word} (hm : CorePolyTimeFn mFn) :
    CorePolyTimeFn (fun u => encodeOracleAC0 (censusDepth4Circuit (mFn u).length u.length)) := by
  rcases hm with ⟨wm⟩
  have hm' : CorePolyTimeFn mFn := ⟨wm⟩
  -- Input wire list `[unaryWord 2, ..., unaryWord (n + 1)]`.
  let inWiresW (u : Word) : Word :=
    mapWordListW (fun iU _ => true :: true :: iU) (rangeUnaryW u) []
  have hinWires_eq : ∀ u : Word,
      inWiresW u = encodeWordList ((List.range u.length).map fun i => unaryWord (i + 2)) := by
    intro u
    dsimp only [inWiresW]
    rw [rangeUnaryW_eq, mapWordListW_encodeWordList, List.map_map]
    apply congrArg encodeWordList
    apply List.map_congr_left
    intro i _
    simp [Function.comp_def, unaryWord, List.replicate_succ]
  have hinWires_poly : CorePolyTimeFn inWiresW :=
    @core_mapWordListW (fun iU _ => true :: true :: iU) rangeUnaryW (fun _ => [])
      (core_rangeUnaryW core_id) (core_const [])
      (core_consBit_of (core_consBit_of core_fst true) true) 5 2 (fun u e he => by
        have hr : (rangeUnaryW u).length ≤ 3 * (u.length + 1) ^ 2 := by
          rw [rangeUnaryW_eq]
          have hbd := encodeWordList_length_le_of_bound u.length u.length
            ((List.range u.length).map unaryWord) (by simp) (fun w hw => by
              rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
              rw [List.mem_range] at hi; rw [unaryWord_length]; omega)
          have hsq : u.length * (2 * u.length + 1) ≤ 3 * (u.length + 1) ^ 2 := by nlinarith
          omega
        have h1 : 1 ≤ (u.length + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
        simp only [List.length_cons]; omega)
  -- Layer-0 oracle gate block generator for fixed tag (`[false]` or `[true]`).
  have hmkL0Block : ∀ (tag : Word) (cntFn : Word → Word), CorePolyTimeFn cntFn →
      CorePolyTimeFn (fun u =>
        encodeWordList ((List.range (cntFn u).length).map fun c =>
          encodeOracleGate (OracleGate.oracleGate
            (pairPrefixWires (pairWord tag (unaryWord c)) u.length)))) := by
    intro tag cntFn hcnt
    rcases hcnt with ⟨wc⟩
    let gateF (cU u : Word) : Word :=
      let pfx := pairWord tag cU
      let pfxBits := unaryWord pfx.length ++ [false] ++ pfx
      pairWord [true, false, true] (appendWordListW (bitsToConstWiresW pfxBits) (inWiresW u))
    have hgate : CorePolyTimeFn (fun p => gateF (fstWord p) (sndWord p)) := by
      have hcU := core_fst; have hu := core_snd
      have hpfx := core_pair (core_const tag) hcU
      have hpfxBits := core_append (core_append (core_unaryLen hpfx) (core_const [false])) hpfx
      exact core_pair (core_const [true, false, true])
        (core_appendWordListW (core_bitsToConstWiresW hpfxBits) (core_comp hinWires_poly hu))
    rcases hgate with ⟨wg⟩
    have hgate' : CorePolyTimeFn (fun p => gateF (fstWord p) (sndWord p)) := ⟨wg⟩
    have hrc := core_rangeUnaryW ⟨wc⟩
    rcases hrc with ⟨wrc⟩
    have hrc' : CorePolyTimeFn (fun u => rangeUnaryW (cntFn u)) := ⟨wrc⟩
    let Cbd := wg.coeff * (2 * wrc.coeff + 3) ^ wg.deg + 1
    let Dbd := max wrc.deg 1 * wg.deg
    refine (@core_mapWordListW gateF (fun u => rangeUnaryW (cntFn u)) id hrc' core_id hgate'
      Cbd Dbd (fun u cU hcU => ?_)).of_eq fun u => ?_
    · have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1D : 1 ≤ (u.length + 1) ^ max wrc.deg 1 := Nat.pow_pos hn
      have huD : u.length + 1 ≤ (u.length + 1) ^ max wrc.deg 1 := by
        simpa using Nat.pow_le_pow_right hn (le_max_right wrc.deg 1)
      have hc_le : cU.length ≤ wrc.coeff * (u.length + 1) ^ max wrc.deg 1 :=
        Nat.le_trans hcU (Nat.le_trans (wrc.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))))
      have hpair_le : (pairWord cU u).length + 1 ≤ (2 * wrc.coeff + 3) * (u.length + 1) ^ max wrc.deg 1 := by
        rw [pairWord_length]
        have hC : (2 * wrc.coeff + 3) * (u.length + 1) ^ max wrc.deg 1 =
            2 * (wrc.coeff * (u.length + 1) ^ max wrc.deg 1) +
            (u.length + 1) ^ max wrc.deg 1 + 2 * (u.length + 1) ^ max wrc.deg 1 := by ring
        omega
      have hwg : (gateF cU u).length ≤ wg.coeff * ((pairWord cU u).length + 1) ^ wg.deg := by
        simpa [fstWord_pairWord, sndWord_pairWord] using wg.len_le (pairWord cU u)
      have h1 : 1 ≤ (u.length + 1) ^ Dbd := Nat.pow_pos hn
      calc (gateF cU u).length
          ≤ wg.coeff * ((pairWord cU u).length + 1) ^ wg.deg := hwg
        _ ≤ wg.coeff * ((2 * wrc.coeff + 3) * (u.length + 1) ^ max wrc.deg 1) ^ wg.deg :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_le _)
        _ = wg.coeff * (2 * wrc.coeff + 3) ^ wg.deg * (u.length + 1) ^ Dbd := by
              rw [Nat.mul_pow, ← Nat.pow_mul]; dsimp only [Dbd]; ring
        _ ≤ Cbd * (u.length + 1) ^ Dbd := by
              dsimp only [Cbd]; rw [Nat.add_mul, Nat.one_mul]; omega
    · rw [rangeUnaryW_eq, mapWordListW_encodeWordList, List.map_map]
      apply congrArg encodeWordList
      apply List.map_congr_left
      intro c _
      dsimp only [Function.comp_def, gateF, encodeOracleGate, pairPrefixWires]
      have hunary : unaryWord (pairWord tag (unaryWord c)).length ++ [false] =
          SATCertificate.unary (pairWord tag (unaryWord c)).length := rfl
      rw [hunary, bitsToConstWiresW_eq, hinWires_eq, appendWordListW_encodeWordList]
      simp only [List.map_append, List.map_map, Function.comp_def, id_eq]
  -- Layer 0: `C` block (`m + 2`) ++ `Acc` block (`m + 1`).
  have hL0 : CorePolyTimeFn (fun u =>
      encodeOracleLayer ((censusDepth4Circuit (mFn u).length u.length).layers ⟨0, by decide⟩)) :=
    (core_appendWordListW
      (hmkL0Block [false] (fun u => true :: true :: mFn u)
        (core_consBit_of (core_consBit_of hm' true) true))
      (hmkL0Block [true] (fun u => true :: mFn u) (core_consBit_of hm' true))).of_eq fun u => by
      dsimp only [encodeOracleLayer, censusDepth4Circuit]
      rw [List.map_append, List.map_map, List.map_map, appendWordListW_encodeWordList]
      simp [List.length_cons, Function.comp_def]
  -- Layer 1: `[andGate [c]] ++ [notGate (c + 1)] ++ [andGate [m + 2 + c]]`.
  have hrm1 := core_rangeUnaryW (core_consBit_of hm' true)
  rcases hrm1 with ⟨wrm1⟩
  have hrm1' : CorePolyTimeFn (fun u => rangeUnaryW (true :: mFn u)) := ⟨wrm1⟩
  have hL1a : CorePolyTimeFn (fun u =>
      encodeWordList ((List.range ((mFn u).length + 1)).map fun c =>
        encodeOracleGate (OracleGate.andGate [c]))) :=
    (@core_mapWordListW (fun e _ => pairWord [false, true, true] (pairWord e []))
      (fun u => rangeUnaryW (true :: mFn u)) (fun _ => [])
      hrm1' (core_const [])
      (core_pair (core_const [false, true, true]) (core_pair core_fst (core_const [])))
      (4 * wrm1.coeff + 15) wrm1.deg (fun u e he => by
        have h1 : 1 ≤ (u.length + 1) ^ wrm1.deg := Nat.pow_pos (Nat.succ_pos _)
        have hel := Nat.le_trans he (wrm1.len_le u)
        rw [pairWord_length, pairWord_length]; simp only [List.length_cons, List.length_nil]
        have hC : (4 * wrm1.coeff + 15) * (u.length + 1) ^ wrm1.deg =
            4 * (wrm1.coeff * (u.length + 1) ^ wrm1.deg) + 15 * (u.length + 1) ^ wrm1.deg := by ring
        omega)).of_eq fun u => by
      rw [rangeUnaryW_eq, mapWordListW_encodeWordList, List.map_map]
      simp [Function.comp_def, encodeOracleGate, encodeWordList]
  have hL1b : CorePolyTimeFn (fun u =>
      encodeWordList ((List.range ((mFn u).length + 1)).map fun c =>
        encodeOracleGate (OracleGate.notGate (c + 1)))) :=
    (@core_mapWordListW (fun e _ => pairWord [false, true, false] (true :: e))
      (fun u => rangeUnaryW (true :: mFn u)) (fun _ => [])
      hrm1' (core_const [])
      (core_pair (core_const [false, true, false]) (core_consBit_of core_fst true))
      (2 * wrm1.coeff + 15) wrm1.deg (fun u e he => by
        have h1 : 1 ≤ (u.length + 1) ^ wrm1.deg := Nat.pow_pos (Nat.succ_pos _)
        have hel := Nat.le_trans he (wrm1.len_le u)
        rw [pairWord_length]; simp only [List.length_cons, List.length_nil]
        have hC : (2 * wrm1.coeff + 15) * (u.length + 1) ^ wrm1.deg =
            2 * (wrm1.coeff * (u.length + 1) ^ wrm1.deg) + 15 * (u.length + 1) ^ wrm1.deg := by ring
        omega)).of_eq fun u => by
      rw [rangeUnaryW_eq, mapWordListW_encodeWordList, List.map_map]
      apply congrArg encodeWordList; apply List.map_congr_left
      intro c _; simp [Function.comp_def, encodeOracleGate, unaryWord, List.replicate_succ]
  have hmU : CorePolyTimeFn (fun u => unaryWord (mFn u).length) := core_unaryLen hm'
  have hL1c : CorePolyTimeFn (fun u =>
      encodeWordList ((List.range ((mFn u).length + 1)).map fun c =>
        encodeOracleGate (OracleGate.andGate [(mFn u).length + 2 + c]))) :=
    (@core_mapWordListW (fun e env => pairWord [false, true, true] (pairWord (env ++ e) []))
      (fun u => rangeUnaryW (true :: mFn u))
      (fun u => true :: true :: unaryWord (mFn u).length)
      hrm1' (core_consBit_of (core_consBit_of hmU true) true)
      (core_pair (core_const [false, true, true])
        (core_pair (core_append core_snd core_fst) (core_const [])))
      (4 * (wrm1.coeff + wm.coeff) + 20) (max wrm1.deg wm.deg) (fun u e he => by
        have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
        have h1 : 1 ≤ (u.length + 1) ^ max wrm1.deg wm.deg := Nat.pow_pos hn
        have hel : e.length ≤ wrm1.coeff * (u.length + 1) ^ max wrm1.deg wm.deg :=
          Nat.le_trans he (Nat.le_trans (wrm1.len_le u)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))))
        have hml : (mFn u).length ≤ wm.coeff * (u.length + 1) ^ max wrm1.deg wm.deg :=
          Nat.le_trans (wm.len_le u)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
        rw [pairWord_length, pairWord_length, List.length_append]
        simp only [List.length_cons, List.length_nil, unaryWord_length]
        have hC : (4 * (wrm1.coeff + wm.coeff) + 20) * (u.length + 1) ^ max wrm1.deg wm.deg =
            4 * (wrm1.coeff * (u.length + 1) ^ max wrm1.deg wm.deg) +
            4 * (wm.coeff * (u.length + 1) ^ max wrm1.deg wm.deg) +
            20 * (u.length + 1) ^ max wrm1.deg wm.deg := by ring
        omega)).of_eq fun u => by
      rw [rangeUnaryW_eq, mapWordListW_encodeWordList, List.map_map]
      apply congrArg encodeWordList; apply List.map_congr_left
      intro c _
      have hu_eq : (true :: true :: unaryWord (mFn u).length) ++ unaryWord c =
          unaryWord ((mFn u).length + 2 + c) := by
        unfold unaryWord
        rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
      simp only [Function.comp_def, encodeOracleGate, encodeWordList, List.map_cons, List.map_nil]
      rw [hu_eq]
  have hL1 : CorePolyTimeFn (fun u =>
      encodeOracleLayer ((censusDepth4Circuit (mFn u).length u.length).layers ⟨1, by decide⟩)) :=
    (core_appendWordListW (core_appendWordListW hL1a hL1b) hL1c).of_eq fun u => by
      dsimp only [encodeOracleLayer, censusDepth4Circuit]
      rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map,
        appendWordListW_encodeWordList, appendWordListW_encodeWordList]
      rfl
  -- Layer 2: `andGate [c, m + 1 + c, 2 * (m + 1) + c]`.
  have hL2 : CorePolyTimeFn (fun u =>
      encodeOracleLayer ((censusDepth4Circuit (mFn u).length u.length).layers ⟨2, by decide⟩)) := by
    have hwire1 := core_fst
    have hwire2 := core_append (core_consBit_of core_snd true) core_fst
    have hwire3 := core_append (core_append (core_consBit_of core_snd true) (core_consBit_of core_snd true))
      core_fst
    have hgate := core_pair (core_const [false, true, true])
      (core_pair hwire1 (core_pair hwire2 (core_pair hwire3 (core_const []))))
    refine (@core_mapWordListW
      (fun e env => pairWord [false, true, true]
        (pairWord e (pairWord ((true :: env) ++ e)
          (pairWord (((true :: env) ++ (true :: env)) ++ e) []))))
      (fun u => rangeUnaryW (true :: mFn u))
      (fun u => unaryWord (mFn u).length)
      hrm1' hmU hgate
      (16 * (wrm1.coeff + wm.coeff) + 40) (max wrm1.deg wm.deg) (fun u e he => ?_)).of_eq fun u => ?_
    · have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ max wrm1.deg wm.deg := Nat.pow_pos hn
      have hel : e.length ≤ wrm1.coeff * (u.length + 1) ^ max wrm1.deg wm.deg :=
        Nat.le_trans he (Nat.le_trans (wrm1.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))))
      have hml : (mFn u).length ≤ wm.coeff * (u.length + 1) ^ max wrm1.deg wm.deg :=
        Nat.le_trans (wm.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length,
        List.length_append, List.length_append, List.length_append]
      simp only [List.length_cons, List.length_nil, unaryWord_length]
      have hC : (16 * (wrm1.coeff + wm.coeff) + 40) * (u.length + 1) ^ max wrm1.deg wm.deg =
          16 * (wrm1.coeff * (u.length + 1) ^ max wrm1.deg wm.deg) +
          16 * (wm.coeff * (u.length + 1) ^ max wrm1.deg wm.deg) +
          40 * (u.length + 1) ^ max wrm1.deg wm.deg := by ring
      omega
    · dsimp only [encodeOracleLayer, censusDepth4Circuit]
      rw [rangeUnaryW_eq, mapWordListW_encodeWordList, List.map_map, List.map_map]
      apply congrArg encodeWordList; apply List.map_congr_left
      intro c _
      have hw2 : (true :: unaryWord (mFn u).length) ++ unaryWord c =
          unaryWord ((mFn u).length + 1 + c) := by
        unfold unaryWord; rw [← List.replicate_succ, ← List.replicate_add]
      have hw3 : (true :: unaryWord (mFn u).length) ++ (true :: unaryWord (mFn u).length) ++ unaryWord c =
          unaryWord (2 * ((mFn u).length + 1) + c) := by
        unfold unaryWord
        rw [← List.replicate_succ, ← List.replicate_add, ← List.replicate_add]
        congr 1; omega
      simp only [Function.comp_def, encodeOracleGate, encodeWordList, List.map_cons, List.map_nil,
        hw2, hw3]
  -- Layer 3: single gate `[orGate (List.range (m + 1))]`.
  have hL3 : CorePolyTimeFn (fun u =>
      encodeOracleLayer ((censusDepth4Circuit (mFn u).length u.length).layers ⟨3, by decide⟩)) :=
    (core_pair (core_pair (core_const [true, false, false]) hrm1') (core_const [])).of_eq fun u => by
      dsimp only [encodeOracleLayer, censusDepth4Circuit]
      rw [rangeUnaryW_eq]
      simp [encodeOracleGate, encodeWordList]
  exact (core_pair hL0 (core_pair hL1 (core_pair hL2 (core_pair hL3 (core_const []))))).of_eq fun u => by
    simp [encodeOracleAC0, encodeWordList, List.finRange]

/-- **Direction 2 (`P_{||1}^{NP} ⊆ AC⁰_4(NP)`):**
Every language in `P_{||1}^{NP}` is decided by a uniform polynomial-size depth-4 `AC⁰(NP)`
circuit family whose oracle gates appear solely in Layer 0. -/
theorem oneRoundParallelNP_subset_oracle_ac0_depth4 {L : Word → Bool}
    (hL : InMultiRoundParallelNP 1 L) : InUniformOracleAC0NP 4 L := by
  rcases hL with ⟨A, hA, M, hM⟩
  obtain ⟨verA, cw, kw, hverA, hcompA, hsoundA⟩ := inNP_has_core_verifier hA
  let qs1W (x : Word) : Word := M.roundQueryGen ⟨0, by decide⟩ (pairWord x [])
  have hqs1_poly : CorePolyTimeFn qs1W :=
    core_comp (M.roundQueryGen_poly ⟨0, by decide⟩) (core_pair core_id (core_const []))
  rcases hqs1_poly with ⟨wq⟩
  let mBound (n : Nat) : Nat := wq.coeff * (n + 1) ^ wq.deg
  have hmBound_ge : ∀ x : Word, (decodeWordList (qs1W x)).length ≤ mBound x.length := fun x =>
    Nat.le_trans (length_decodeWordList_le (qs1W x)) (wq.len_le x)
  -- Explicit polynomial witness bound for `ac0Depth4Ver M verA`.
  let Cq := wq.coeff + 1
  let Dq := wq.deg
  let Cw := (2 * cw + 7) * Cq ^ (kw + 2)
  let Kw := Dq * (kw + 2)
  let B (q : Word) : Bool :=
    @decide (∃ W : Word, W.length ≤ Cw * (q.length + 1) ^ Kw ∧ ac0Depth4Ver M verA q W = true)
      (Classical.dec _)
  have hB_inNP : InNP B :=
    core_polyVerifier_implies_inNP (ac0Depth4Ver M verA) Cw Kw
      (core_ac0Depth4Ver M hverA) fun q => by
        dsimp only [B]; exact @decide_eq_true_iff _ (Classical.dec _)
  have hW_bd : ∀ (q x W : Word), x.length ≤ q.length →
      W.length ≤ (2 * cw + 7) * ((qs1W x).length + 1) ^ (kw + 2) →
      W.length ≤ Cw * (q.length + 1) ^ Kw := by
    intro q x W hx hW
    have hq_le : (qs1W x).length + 1 ≤ Cq * (q.length + 1) ^ Dq := by
      have h1 : (qs1W x).length ≤ wq.coeff * (q.length + 1) ^ Dq :=
        Nat.le_trans (wq.len_le x)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hx 1) _))
      have h2 : 1 ≤ (q.length + 1) ^ Dq := Nat.pow_pos (Nat.succ_pos _)
      dsimp only [Cq]; rw [Nat.add_mul, Nat.one_mul]; omega
    calc W.length
        ≤ (2 * cw + 7) * ((qs1W x).length + 1) ^ (kw + 2) := hW
      _ ≤ (2 * cw + 7) * (Cq * (q.length + 1) ^ Dq) ^ (kw + 2) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_le _)
      _ = Cw * (q.length + 1) ^ Kw := by
            dsimp only [Cw, Kw]; rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  have hB_C : ∀ (x : Word) (c : Nat),
      B (pairWord (pairWord [false] (unaryWord c)) x) =
        decide (c ≤ countYes A (decodeWordList (qs1W x))) := by
    intro x c
    apply Bool.eq_iff_iff.mpr
    dsimp only [B]; rw [@decide_eq_true_iff _ (Classical.dec _), decide_eq_true_iff]
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [ac0Depth4Ver, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, ↓reduceIte, Bool.true_and] at hW
      have := (verifyWitnessBatchW_sound hsoundA (qs1W x) (unaryWord c) W hW).2.2.2
      simpa [unaryWord_length] using this
    · intro hcnt
      obtain ⟨W, hW_le, hW_ok⟩ := exists_verifyWitnessBatchW_of_le_countYes hcompA (qs1W x) c hcnt
      have hW_poly := witnessBatch_poly_bound (qs1W x) c cw kw
        (Nat.le_trans hcnt (countYes_le_length A _))
      have hx_le : x.length ≤ (pairWord (pairWord [false] (unaryWord c)) x).length := by
        rw [pairWord_length]; omega
      refine ⟨W, hW_bd _ x W hx_le (Nat.le_trans hW_le hW_poly), ?_⟩
      simp only [ac0Depth4Ver, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        beq_self_eq_true, ↓reduceIte, Bool.true_and]
      exact hW_ok
  have hB_Acc : ∀ x : Word,
      let cStar := countYes A (decodeWordList (qs1W x))
      B (pairWord (pairWord [true] (unaryWord cStar)) x) = M.eval A x := by
    intro x cStar
    have hhist1 : execHistory M A x 1 (Nat.le_refl 1) = [(decodeWordList (qs1W x)).map A] := rfl
    apply Bool.eq_iff_iff.mpr
    dsimp only [B]; rw [@decide_eq_true_iff _ (Classical.dec _)]
    constructor
    · rintro ⟨W, _, hW⟩
      simp only [ac0Depth4Ver, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([true] == [false]) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, Bool.true_and, Bool.and_eq_true] at hW
      have ha_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        W (unaryWord_length cStar) hW.1
      rw [ha_eq] at hW
      unfold MultiRoundParallelMachine.eval
      rw [hhist1]
      exact hW.2
    · intro hMeval
      obtain ⟨W, hW_le, hW_ok⟩ :=
        exists_verifyWitnessBatchW_of_le_countYes hcompA (qs1W x) cStar (Nat.le_refl cStar)
      have ha_eq := charVecW_extractWitIdxsW_eq_answers hsoundA (qs1W x) (unaryWord cStar)
        W (unaryWord_length cStar) hW_ok
      have hW_poly := witnessBatch_poly_bound (qs1W x) cStar cw kw (countYes_le_length A _)
      have hx_le : x.length ≤ (pairWord (pairWord [true] (unaryWord cStar)) x).length := by
        rw [pairWord_length]; omega
      refine ⟨W, hW_bd _ x W hx_le (Nat.le_trans hW_le hW_poly), ?_⟩
      simp only [ac0Depth4Ver, isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        show ([true] == [false]) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, Bool.true_and, Bool.and_eq_true]
      rw [ha_eq]
      exact ⟨hW_ok, by unfold MultiRoundParallelMachine.eval at hMeval; rw [hhist1] at hMeval; exact hMeval⟩
  refine ⟨B, hB_inNP, fun n => censusDepth4Circuit (mBound n) n, ?_, fun x => ?_⟩
  · have hm_poly : CorePolyTimeFn (fun u => unaryWord (mBound u.length)) :=
      core_polyUnary wq.coeff wq.deg core_id
    exact (core_encodeOracleAC0_censusDepth4Circuit hm_poly).of_eq fun u => by
      simp only [unaryWord_length]
  · set cStar := countYes A (decodeWordList (qs1W x))
    have hc_le : cStar ≤ mBound x.length := Nat.le_trans (countYes_le_length A _) (hmBound_ge x)
    rw [evalOracleAC0_censusDepth4Circuit B x (mBound x.length) cStar hc_le (fun c _ => hB_C x c),
      hB_Acc x, hM x]

/-- Pad a depth-`d` `OracleAC0Circuit d` (`1 ≤ d`) by appending one identity pass-through layer
`[andGate [0]]`, preserving exact circuit semantics. -/
def padOracleAC0One {d : Nat} (C : OracleAC0Circuit d) : OracleAC0Circuit (d + 1) where
  layers i :=
    if h : i.val < d then C.layers ⟨i.val, h⟩
    else [OracleGate.andGate [0]]

/-- Padding by one pass-through layer preserves `evalOracleAC0` verbatim. -/
theorem evalOracleAC0_padOracleAC0One {d : Nat} (C : OracleAC0Circuit d) (A : Word → Bool) (x : Word) :
    evalOracleAC0 (padOracleAC0One C) A x = evalOracleAC0 C A x := by
  have hup : ∀ (k : Nat) (hk : k ≤ d),
      evalOracleAC0UpTo (padOracleAC0One C) A x k (Nat.le_succ_of_le hk) =
        evalOracleAC0UpTo C A x k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        dsimp only [evalOracleAC0UpTo]
        rw [ih (Nat.le_of_succ_le hk)]
        dsimp only [padOracleAC0One]
        have hk_lt : k < d := hk
        simp only [hk_lt, ↓reduceDIte]
  unfold evalOracleAC0
  change (evalOracleAC0Layer A x
    (evalOracleAC0UpTo (padOracleAC0One C) A x d (Nat.le_succ d))
    ((padOracleAC0One C).layers ⟨d, Nat.lt_succ_self d⟩)).headD false = _
  rw [hup d (Nat.le_refl d)]
  dsimp only [padOracleAC0One, evalOracleAC0Layer]
  simp only [Nat.lt_irrefl, ↓reduceDIte, List.map_cons, List.map_nil, List.headD_cons,
    evalOracleGate, List.all_cons, List.all_nil, Bool.and_true]
  cases evalOracleAC0UpTo C A x d (Nat.le_refl d) <;> rfl

/-- Depth monotonicity for uniform `AC⁰(A)` (`d₁ ≤ d₂ → InUniformOracleAC0 d₁ A L → InUniformOracleAC0 d₂ A L`). -/
theorem inUniformOracleAC0_mono {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) {A L : Word → Bool}
    (hL : InUniformOracleAC0 d₁ A L) : InUniformOracleAC0 d₂ A L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero => simpa using hL
  | succ k ih =>
      rcases ih (by omega) with ⟨fam, hfam_poly, hfam_eq⟩
      refine ⟨fun n => padOracleAC0One (fam n), ?_, fun x => by
        rw [evalOracleAC0_padOracleAC0One]; exact hfam_eq x⟩
      let padLayer : Word := encodeOracleLayer [OracleGate.andGate [0]]
      exact (core_appendWordListW hfam_poly (core_const (encodeWordList [padLayer]))).of_eq fun u => by
        dsimp only [encodeOracleAC0, padOracleAC0One, padLayer]
        rw [appendWordListW_encodeWordList]
        change encodeWordList _ = encodeWordList
          ((List.finRange ((d₁ + k) + 1)).map fun i =>
            encodeOracleLayer (if h : i.val < d₁ + k then (fam u.length).layers ⟨i.val, h⟩
              else [OracleGate.andGate [0]]))
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
        apply congrArg encodeWordList
        congr 1
        · apply List.map_congr_left
          intro i _
          simp [Function.comp_def, i.isLt]
        · simp

/-- **Flagship Theorem 3 (Buss–Hay 1991 — `AC⁰(NP) = P_{||1}^{NP}`):**
Constant-depth polynomial-size uniform `AC⁰(NP)` oracle circuits recognize the EXACT same class of
languages as `1`-round parallel `NP` queries (`P_{||1}^{NP}`), and hence the same class as `r`-round
parallel `NP` queries for every fixed constant `r ≥ 1` and `O(log n)` adaptive `NP` queries. -/
theorem oracle_ac0_eq_one_round_parallel (L : Word → Bool) :
    (∃ d : Nat, 1 ≤ d ∧ InUniformOracleAC0NP d L) ↔ InMultiRoundParallelNP 1 L := by
  constructor
  · rintro ⟨d, hd, hL⟩
    exact oracle_ac0_np_subset_oneRoundParallelNP hd hL
  · intro hL
    exact ⟨4, by decide, oneRoundParallelNP_subset_oracle_ac0_depth4 hL⟩

/-- Fixed-depth specialization of Flagship Theorem 3: for every `d ≥ 4`,
`AC⁰_d(NP) = P_{||1}^{NP}`. -/
theorem oracle_ac0_eq_one_round_parallel_of_ge4 {d : Nat} (hd : 4 ≤ d) (L : Word → Bool) :
    InUniformOracleAC0NP d L ↔ InMultiRoundParallelNP 1 L := by
  constructor
  · exact oracle_ac0_np_subset_oneRoundParallelNP (by omega)
  · intro hL
    rcases oneRoundParallelNP_subset_oracle_ac0_depth4 hL with ⟨A, hA, hC⟩
    exact ⟨A, hA, inUniformOracleAC0_mono hd hC⟩

/-! ## Section 2: Flagship Theorem 4 — Query-Product Sharpness & Super-Constant Blowup -/

/-- For any fixed constant round count `r` and polynomial per-round batch bound `c * (n + 1) ^ k`,
the direct Buss–Hay census-product query count stays strictly polynomial in `n`. -/
theorem buss_hay_product_poly_for_fixed_r (r c k n : Nat) (ms : List Nat)
    (hlen : ms.length = r) (hpoly : ∀ m ∈ ms, m ≤ c * (n + 1) ^ k) :
    bussHayProductQueries ms ≤ (r + 1) * (c + 1) ^ r * (n + 1) ^ (k * r) := by
  have h := (buss_hay_r_round_product_query_bound ms).2.2 c k n hpoly
  simpa [hlen] using h

/-- **Super-Constant Round Blowup Sharpness (`∀ c k, ∃ n, c * (n + 1)^k < 2^n`):**
When the number of parallel rounds grows as `r(n) = n` (even with just `1` query per round, so
`∏_{i=1}^n (1 + 1) = 2^n`), Buss–Hay's product query count strictly exceeds EVERY fixed polynomial
`c * (n + 1) ^ k`. -/
theorem superconstant_rounds_blowup_sharpness (c k : Nat) :
    ∃ n : Nat, c * (n + 1) ^ k < 2 ^ n := by
  have hsq : ∀ q : Nat, 5 ≤ q → q * q < 2 ^ q := by
    intro q hq
    induction q with
    | zero => omega
    | succ q ihq =>
        by_cases hq5 : 5 ≤ q
        · have h1 := ihq hq5
          rw [Nat.pow_succ]
          have h2 : (q + 1) * (q + 1) ≤ 2 * (q * q) := by nlinarith
          omega
        · have : q = 4 := by omega
          subst this; decide
  have hpow : ∀ d : Nat, ∃ M : Nat, ∀ m ≥ M, (m + 1) ^ d < 2 ^ m := by
    intro d
    refine ⟨(d + 1) * (d + 5), fun m hm => ?_⟩
    set q := m / (d + 1)
    have hq_ge : d + 5 ≤ q :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by rw [Nat.mul_comm]; exact hm)
    have hm_lt : m + 1 < 2 ^ q := by
      have hdiv : m < (q + 1) * (d + 1) := by
        have hdm : (d + 1) * q + m % (d + 1) = m := Nat.div_add_mod m (d + 1)
        have hmod : m % (d + 1) < d + 1 := Nat.mod_lt m (Nat.succ_pos d)
        have hcomm : (d + 1) * q = q * (d + 1) := Nat.mul_comm _ _
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hprod : (q + 1) * (d + 1) ≤ q * q := by nlinarith
      have hsqq := hsq q (by omega)
      omega
    have hqd_le : q * d ≤ m :=
      Nat.le_trans (Nat.mul_le_mul_left q (Nat.le_succ d)) (Nat.div_mul_le_self m (d + 1))
    cases d with
    | zero =>
        have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        simp at h1 ⊢; omega
    | succ d' =>
        have h1 : (m + 1) ^ (d' + 1) < (2 ^ q) ^ (d' + 1) :=
          Nat.pow_lt_pow_left hm_lt (Nat.succ_ne_zero d')
        rw [← Nat.pow_mul] at h1
        have h2 : 2 ^ (q * (d' + 1)) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hqd_le
        omega
  obtain ⟨M, hM⟩ := hpow (k + 1)
  let n := max M c
  refine ⟨n, ?_⟩
  have h1 := hM n (le_max_left M c)
  have hc_le : c ≤ n + 1 := Nat.le_trans (le_max_right M c) (Nat.le_succ n)
  have h2 : c * (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm ((n + 1) ^ k)]
    exact Nat.mul_le_mul_right ((n + 1) ^ k) hc_le
  omega

/-- All `2 ^ n` binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` has length `2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- Every word in `wordsOfLen n` has length `n`. -/
theorem mem_wordsOfLen_length {n : Nat} {w : Word} (hw : w ∈ wordsOfLen n) : w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [wordsOfLen, List.mem_singleton] at hw
      subst hw; rfl
  | succ n ih =>
      simp only [wordsOfLen, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih hu]

/-- `wordsOfLen n` has no duplicate words. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
      rw [wordsOfLen, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
        ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
      intro w1 h1 w2 h2 heq
      rcases List.mem_map.mp h1 with ⟨u1, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨u2, _, rfl⟩
      cases heq

/-- Pigeonhole helper: if `xs` is duplicate-free and `qs.length < xs.length`, then some element of
`xs` does not appear in `qs`. -/
theorem exists_not_mem_of_nodup_length_lt {α : Type} [DecidableEq α]
    (xs qs : List α) (hnd : xs.Nodup) (hlt : qs.length < xs.length) :
    ∃ x ∈ xs, x ∉ qs := by
  induction xs generalizing qs with
  | nil => simp at hlt
  | cons a xs ih =>
      rw [List.nodup_cons] at hnd
      by_cases ha : a ∈ qs
      · have hle_erase : (qs.erase a).length + 1 = qs.length := by
          have := List.length_erase_of_mem ha
          have hpos : 0 < qs.length := List.length_pos_of_mem ha
          omega
        have hlt' : (qs.erase a).length < xs.length := by simp only [List.length_cons] at hlt; omega
        obtain ⟨x, hx_mem, hx_not⟩ := ih (qs.erase a) hnd.2 hlt'
        refine ⟨x, List.mem_cons_of_mem a hx_mem, fun hxq => hx_not ?_⟩
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx_mem)
        exact (List.mem_erase_of_ne hne).mpr hxq
      · exact ⟨a, List.mem_cons_self .., ha⟩

/-- Concrete `n`-step adaptive pointer-chasing walk over oracle `O`:
at step `k` (`0 ≤ k < n`), queries the unique prefix `p_k` built from the previous `k` oracle bits
and appends `O p_k`. Total adaptive queries: `n` sequential rounds of 1 query each. -/
def pointerChase : Nat → (Word → Bool) → Word
  | 0, _ => []
  | n + 1, O =>
      let p := pointerChase n O
      p ++ [O p]

/-- Final `(n + 1)`-th adaptive query bit `O (pointerChase n O)`. -/
def pointerChaseDecision (n : Nat) (O : Word → Bool) : Bool :=
  O (pointerChase n O)

/-- **Unconditional Black-Box Sharpness (`n`-Round Adaptive vs. `< 2^n` 1-Round Non-Adaptive):**
For EVERY `n : Nat`, EVERY fixed 1-round non-adaptive query batch `qs : List Word` of size `< 2^n`,
and EVERY Boolean post-processor `post : List Bool → Bool`, there exists an oracle `O : Word → Bool`
on which `post (qs.map O) ≠ pointerChaseDecision n O`.
This demonstrates unconditionally why Buss–Hay's `∏ (m_i + 1)` collapse requires a constant round
count `r = O(1)` and cannot collapse `ω(1)` adaptive rounds into polynomially many 1-round queries. -/
theorem n_round_adaptive_beats_lt_pow2_one_round (n : Nat) (qs : List Word)
    (hlt : qs.length < 2 ^ n) (post : List Bool → Bool) :
    ∃ O : Word → Bool, post (qs.map O) ≠ pointerChaseDecision n O := by
  have hlt' : qs.length < (wordsOfLen n).length := by simpa [wordsOfLen_length] using hlt
  obtain ⟨wStar, hwStar_mem, hwStar_not⟩ :=
    exists_not_mem_of_nodup_length_lt (wordsOfLen n) qs (wordsOfLen_nodup n) hlt'
  have hwStar_len : wStar.length = n := mem_wordsOfLen_length hwStar_mem
  let mkOracle (leafBit : Bool) (w : Word) : Bool :=
    if w == wStar then leafBit
    else if w.length < n && w == wStar.take w.length then wStar.getD w.length false
    else false
  have hchase : ∀ (leafBit : Bool) (k : Nat), k ≤ n →
      pointerChase k (mkOracle leafBit) = wStar.take k := by
    intro leafBit k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hk_lt : k < n := hk
        have hprev := ih (Nat.le_of_succ_le hk)
        dsimp only [pointerChase]
        rw [hprev]
        have hlen_tk : (wStar.take k).length = k := by
          rw [List.length_take, hwStar_len, Nat.min_eq_left (Nat.le_of_lt hk_lt)]
        have hne : (wStar.take k == wStar) = false := by
          apply beq_false_of_ne
          intro heq
          have := congrArg List.length heq
          omega
        have hO : mkOracle leafBit (wStar.take k) = wStar.getD k false := by
          dsimp only [mkOracle]
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte, hlen_tk, hk_lt, decide_true, Bool.true_and,
            beq_self_eq_true]
        rw [hO]
        have hget : wStar.getD k false = wStar[k]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < wStar.length)]
        rw [hget, List.take_succ_eq_append_getElem (by omega : k < wStar.length)]
  have hdec : ∀ leafBit : Bool, pointerChaseDecision n (mkOracle leafBit) = leafBit := by
    intro leafBit
    unfold pointerChaseDecision
    rw [hchase leafBit n (Nat.le_refl n), show wStar.take n = wStar from by
      rw [← hwStar_len, List.take_length]]
    simp [mkOracle, beq_self_eq_true]
  have hmap_eq : qs.map (mkOracle false) = qs.map (mkOracle true) := by
    apply List.map_congr_left
    intro q hq
    have hne : q ≠ wStar := fun heq => hwStar_not (heq ▸ hq)
    simp [mkOracle, hne]
  by_cases hp : post (qs.map (mkOracle false)) = true
  · refine ⟨mkOracle false, ?_⟩
    rw [hp, hdec false]; decide
  · refine ⟨mkOracle true, ?_⟩
    rw [← hmap_eq, hdec true]
    exact hp

/-- All binary words of length `≤ n` (`∑_{k=0}^n 2^k = 2^(n+1) - 1` words). -/
def wordsOfLenLe : Nat → List Word
  | 0 => wordsOfLen 0
  | n + 1 => wordsOfLenLe n ++ wordsOfLen (n + 1)

/-- `wordsOfLenLe n` has exact length `2 ^ (n + 1) - 1`. -/
theorem wordsOfLenLe_length (n : Nat) : (wordsOfLenLe n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsOfLenLe, List.length_append, ih, wordsOfLen_length, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ (n + 1) := Nat.pow_pos (by decide)
      omega

/-- Every word of length `≤ n` belongs to `wordsOfLenLe n`. -/
theorem mem_wordsOfLenLe_of_length_le {n : Nat} {w : Word} (hw : w.length ≤ n) :
    w ∈ wordsOfLenLe n := by
  have hmem_eq : ∀ (k : Nat) (u : Word), u.length = k → u ∈ wordsOfLen k := by
    intro k
    induction k with
    | zero =>
        intro u hu
        have h0 : u = [] := List.eq_nil_of_length_eq_zero hu
        subst h0; simp [wordsOfLen]
    | succ k ih =>
        intro u hu
        cases u with
        | nil => simp at hu
        | cons b us =>
            simp only [List.length_cons] at hu
            have hsub := ih us (by omega)
            cases b <;> simp [wordsOfLen, hsub]
  induction n with
  | zero => exact hmem_eq 0 w (Nat.eq_zero_of_le_zero hw)
  | succ n ih =>
      by_cases hle : w.length ≤ n
      · exact List.mem_append_left _ (ih hle)
      · exact List.mem_append_right _ (hmem_eq (n + 1) w (by omega))

/-- **Matching 1-Round Upper Bound (`2^(n+1) - 1` Non-Adaptive Queries):**
Querying all `2^(n+1) - 1` words of length `≤ n` in a single non-adaptive round suffices to compute
`pointerChaseDecision n O` for EVERY oracle `O : Word → Bool`. -/
theorem pointerChaseDecision_one_round_upper_bound (n : Nat) :
    ∃ (qs : List Word) (post : List Bool → Bool),
      qs.length = 2 ^ (n + 1) - 1 ∧
      ∀ O : Word → Bool, post (qs.map O) = pointerChaseDecision n O := by
  let qs := wordsOfLenLe n
  let lookup (ans : List Bool) (w : Word) : Bool :=
    ((qs.zip ans).find? fun p => p.1 == w).map Prod.snd |>.getD false
  let post (ans : List Bool) : Bool := pointerChaseDecision n (lookup ans)
  refine ⟨qs, post, wordsOfLenLe_length n, fun O => ?_⟩
  have hlookup : ∀ w : Word, w.length ≤ n → lookup (qs.map O) w = O w := by
    intro w hw
    have hmem : w ∈ qs := mem_wordsOfLenLe_of_length_le hw
    dsimp only [lookup]
    have hfind : ∀ (ls : List Word), w ∈ ls →
        ((ls.zip (ls.map O)).find? fun p => p.1 == w) = some (w, O w) := by
      intro ls
      induction ls with
      | nil => intro h; cases h
      | cons a ls ih =>
          intro h
          simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
          by_cases ha : a = w
          · subst ha; simp
          · have hbeq : (a == w) = false := beq_false_of_ne ha
            rw [hbeq]
            simp only [List.mem_cons] at h
            exact ih (h.resolve_left (Ne.symm ha))
    rw [hfind qs hmem]
    rfl
  have hchase_len : ∀ (k : Nat) (O' : Word → Bool), (pointerChase k O').length = k := by
    intro k O'
    induction k with
    | zero => rfl
    | succ k ih => simp [pointerChase, ih]
  have hchase_eq : ∀ k : Nat, k ≤ n → pointerChase k (lookup (qs.map O)) = pointerChase k O := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        dsimp only [pointerChase]
        rw [ih (Nat.le_of_succ_le hk), hlookup (pointerChase k O) (by rw [hchase_len]; omega)]
  dsimp only [post, pointerChaseDecision]
  rw [hchase_eq n (Nat.le_refl n), hlookup (pointerChase n O) (by rw [hchase_len])]

/-! ## Section 3: Kernel-Checked Executable `decide` Witnesses (2-to-1, 3-to-1, and `CNF-SAT`) -/

/-- Round-1 query batch (size `m = 2`) for our executable 2-round Buss–Hay witness over `Fin 4`. -/
def ex2Round1Queries : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩]

/-- Adaptive Round-2 query batch (size `n = 2`) determined by the 2-bit Round-1 answer vector. -/
def ex2Round2Queries : List Bool → List (Fin 4)
  | [false, false] => [⟨2, by decide⟩, ⟨3, by decide⟩]
  | [false, true] => [⟨3, by decide⟩, ⟨0, by decide⟩]
  | [true, false] => [⟨1, by decide⟩, ⟨2, by decide⟩]
  | _ => [⟨2, by decide⟩, ⟨2, by decide⟩]

/-- Nontrivial acceptance predicate on Round-1 + Round-2 answer pairs (XOR-implication). -/
def ex2Decide (a1 a2 : List Bool) : Bool :=
  (a1.getD 0 false != a2.getD 0 false) || (a1.getD 1 false && a2.getD 1 false)

/-- Direct 2-round adaptive execution of the `Fin 4` witness machine on oracle `O`. -/
def ex2RunAdaptive (O : Fin 4 → Bool) : Bool :=
  let a1 := ex2Round1Queries.map O
  let a2 := (ex2Round2Queries a1).map O
  ex2Decide a1 a2

/-- All valid Round-1 witness subsets of size `c` inside `ex2Round1Queries` under oracle `O`. -/
def ex2ValidSets (O : Fin 4 → Bool) (qs : List (Fin 4)) (c : Nat) : List (List Nat) :=
  let allSubsets : List (List Nat) := [[], [0], [1], [0, 1]]
  allSubsets.filter fun s =>
    s.length == c && s.all fun i => (qs.getD i ⟨0, by decide⟩ |> O)

/-- Characteristic 2-bit vector of a subset `s ⊆ {0, 1}`. -/
def ex2CharVec2 (s : List Nat) : List Bool :=
  [s.contains 0, s.contains 1]

/-- Exact 1-round Buss–Hay oracle `B_O` for the `Fin 4` 2-round witness:
- `C c` (`1 ≤ c ≤ 2`): exists valid Round-1 witness set of size `c`;
- `Q c d` (`0 ≤ c, d ≤ 2`): exists valid Round-1 witness set `s1` of size `c` and Round-2 witness
  set `s2` of size `d` on `ex2Round2Queries (ex2CharVec2 s1)`;
- `Acc c d` (`0 ≤ c, d ≤ 2`): exists such `(s1, s2)` with `ex2Decide (ex2CharVec2 s1) (ex2CharVec2 s2) = true`. -/
def ex2BussHayC (O : Fin 4 → Bool) (c : Nat) : Bool :=
  !(ex2ValidSets O ex2Round1Queries c).isEmpty

/-- Round-2 census-pair query `Q_{c, d}` for the executable `Fin 4` witness. -/
def ex2BussHayQ (O : Fin 4 → Bool) (c d : Nat) : Bool :=
  (ex2ValidSets O ex2Round1Queries c).any fun s1 =>
    !(ex2ValidSets O (ex2Round2Queries (ex2CharVec2 s1)) d).isEmpty

/-- Acceptance query `Acc_{c, d}` for the executable `Fin 4` witness. -/
def ex2BussHayAcc (O : Fin 4 → Bool) (c d : Nat) : Bool :=
  (ex2ValidSets O ex2Round1Queries c).any fun s1 =>
    (ex2ValidSets O (ex2Round2Queries (ex2CharVec2 s1)) d).any fun s2 =>
      ex2Decide (ex2CharVec2 s1) (ex2CharVec2 s2)

/-- Complete 1-round Buss–Hay collapsed simulation for the `Fin 4` witness (`m = 2, n = 2`,
total `2 + 2 * 3 * 3 = 20` non-adaptive queries): computes `(c*, d*)` from the `C` and `Q` answers
and returns `Acc_{c*, d*}`. -/
def ex2RunCollapsed (O : Fin 4 → Bool) : Bool × Nat × Nat :=
  let ansC := [ex2BussHayC O 1, ex2BussHayC O 2]
  let cStar := (ansC.filter id).length
  let ansQRow := [ex2BussHayQ O cStar 1, ex2BussHayQ O cStar 2]
  let dStar := (ansQRow.filter id).length
  (ex2BussHayAcc O cStar dStar, cStar, dStar)

/-- Decode a 4-bit natural number `mask < 16` into a Boolean oracle `Fin 4 → Bool`. -/
def maskToOracle4 (mask : Fin 16) (i : Fin 4) : Bool :=
  mask.val.testBit i.val

/-- **Kernel-Checked Exhaustive 2-Round-to-1-Round Witness (`decide` over all `2^4 = 16` oracles):**
Across EVERY Boolean oracle `O : Fin 4 → Bool`, the 1-round Buss–Hay collapsed simulation matches
the 2-round adaptive machine verbatim AND recovers the exact `(c*, d*)` census counts! -/
theorem bh91_two_round_collapse_exhaustive_decide :
    ∀ mask : Fin 16,
      let O := maskToOracle4 mask
      let res := ex2RunCollapsed O
      res.1 = ex2RunAdaptive O ∧
      res.2.1 = ((ex2Round1Queries.map O).filter id).length ∧
      res.2.2 = (((ex2Round2Queries (ex2Round1Queries.map O)).map O).filter id).length := by
  decide

/-- Adaptive Round-2 single query (`m₁ = 1`) for the executable 3-round `Fin 4` witness. -/
def ex3Round2Query (a1 : List Bool) : Fin 4 :=
  match a1 with
  | [false, false] => ⟨2, by decide⟩
  | [false, true] => ⟨3, by decide⟩
  | [true, false] => ⟨3, by decide⟩
  | _ => ⟨2, by decide⟩

/-- Adaptive Round-3 single query (`m₂ = 1`) determined by `(a1, a2)` for the 3-round witness. -/
def ex3Round3Query (a1 : List Bool) (b2 : Bool) : Fin 4 :=
  if b2 then ⟨(a1.filter id).length % 4, by omega⟩
  else ⟨3 - ((a1.filter id).length % 4), by omega⟩

/-- Direct 3-round adaptive execution over oracle `O : Fin 4 → Bool`. -/
def ex3RunAdaptive (O : Fin 4 → Bool) : Bool :=
  let a1 := ex2Round1Queries.map O
  let b2 := O (ex3Round2Query a1)
  let b3 := O (ex3Round3Query a1 b2)
  (a1.getD 0 false != b2) && (b2 || b3)

/-- 1-round Buss–Hay 3-round census-triple query `Q3_{c1, c2}` (`0 ≤ c1 ≤ 2, 0 ≤ c2 ≤ 1`). -/
def ex3BussHayQ2 (O : Fin 4 → Bool) (c1 c2 : Nat) : Bool :=
  (ex2ValidSets O ex2Round1Queries c1).any fun s1 =>
    let b2 := O (ex3Round2Query (ex2CharVec2 s1))
    c2 ≤ (if b2 then 1 else 0)

/-- 1-round Buss–Hay 3-round census-triple query `Q3_{c1, c2, c3}` (`0 ≤ c3 ≤ 1`). -/
def ex3BussHayQ3 (O : Fin 4 → Bool) (c1 c2 c3 : Nat) : Bool :=
  (ex2ValidSets O ex2Round1Queries c1).any fun s1 =>
    let a1 := ex2CharVec2 s1
    let b2 := O (ex3Round2Query a1)
    let ok2 := if c2 == 1 then b2 else true
    let b2Hat := c2 == 1
    ok2 && (c3 ≤ (if O (ex3Round3Query a1 b2Hat) then 1 else 0))

/-- 1-round Buss–Hay 3-round acceptance query `Acc3_{c1, c2, c3}`. -/
def ex3BussHayAcc (O : Fin 4 → Bool) (c1 c2 c3 : Nat) : Bool :=
  (ex2ValidSets O ex2Round1Queries c1).any fun s1 =>
    let a1 := ex2CharVec2 s1
    let b2 := O (ex3Round2Query a1)
    let ok2 := if c2 == 1 then b2 else true
    let b2Hat := c2 == 1
    let b3 := O (ex3Round3Query a1 b2Hat)
    let ok3 := if c3 == 1 then b3 else true
    let b3Hat := c3 == 1
    ok2 && ok3 && ((a1.getD 0 false != b2Hat) && (b2Hat || b3Hat))

/-- Complete 1-round Buss–Hay 3-to-1 collapsed simulation (`m₀ = 2, m₁ = 1, m₂ = 1`,
`3 * 2 * 2 = 12` census-triple acceptance trajectories). -/
def ex3RunCollapsed (O : Fin 4 → Bool) : Bool :=
  let c1 := ([ex2BussHayC O 1, ex2BussHayC O 2].filter id).length
  let c2 := if ex3BussHayQ2 O c1 1 then 1 else 0
  let c3 := if ex3BussHayQ3 O c1 c2 1 then 1 else 0
  ex3BussHayAcc O c1 c2 c3

/-- **Kernel-Checked Exhaustive 3-Round-to-1-Round Witness (`decide` over all `2^4 = 16` oracles):**
Across EVERY Boolean oracle `O : Fin 4 → Bool`, the 1-round Buss–Hay 3-to-1 census-product
simulation agrees verbatim with the 3-round adaptive execution! -/
theorem bh91_three_round_collapse_exhaustive_decide :
    ∀ mask : Fin 16,
      ex3RunCollapsed (maskToOracle4 mask) = ex3RunAdaptive (maskToOracle4 mask) := by
  decide

/-! ### Concrete `Formula 2` / `FiniteSearch.sat` Witnesses Verified by `decide` -/

/-- Concrete satisfiable 2-variable formula `x₀ ∧ ¬x₁`. -/
def exSatFormulaA : Formula 2 :=
  Formula.conj (Formula.var ⟨0, by decide⟩) (Formula.neg (Formula.var ⟨1, by decide⟩))

/-- Concrete unsatisfiable 2-variable formula `x₀ ∧ ¬x₀`. -/
def exUnsatFormulaB : Formula 2 :=
  Formula.conj (Formula.var ⟨0, by decide⟩) (Formula.neg (Formula.var ⟨0, by decide⟩))

/-- Concrete satisfiable 2-variable formula `¬x₀ ∧ x₁`. -/
def exSatFormulaC : Formula 2 :=
  Formula.conj (Formula.neg (Formula.var ⟨0, by decide⟩)) (Formula.var ⟨1, by decide⟩)

/-- Concrete unsatisfiable 2-variable formula `(x₀ ∧ x₁) ∧ ¬x₁`. -/
def exUnsatFormulaD : Formula 2 :=
  Formula.conj (Formula.conj (Formula.var ⟨0, by decide⟩) (Formula.var ⟨1, by decide⟩))
    (Formula.neg (Formula.var ⟨1, by decide⟩))

/-- Four concrete `Formula 2` instances indexed by `Fin 4`, producing a real `SAT` oracle
`i ↦ FiniteSearch.sat (exSatBank i)`. -/
def exSatBank : Fin 4 → Formula 2
  | ⟨0, _⟩ => exSatFormulaA
  | ⟨1, _⟩ => exUnsatFormulaB
  | ⟨2, _⟩ => exSatFormulaC
  | ⟨3, _⟩ => exUnsatFormulaD

/-- Second bank of concrete `Formula 2` instances (unsat, sat, unsat, sat) for a distinct
accepting/rejecting profile under `FiniteSearch.sat`. -/
def exSatBankAlt : Fin 4 → Formula 2
  | ⟨0, _⟩ => exUnsatFormulaB
  | ⟨1, _⟩ => exSatFormulaA
  | ⟨2, _⟩ => exUnsatFormulaD
  | ⟨3, _⟩ => exSatFormulaC

/-- Third bank of concrete `Formula 2` instances (all unsatisfiable) witnessing a concrete
rejecting (`false`) `SAT` execution through both 2-round and 3-round collapse. -/
def exSatBankRej : Fin 4 → Formula 2
  | ⟨0, _⟩ => exUnsatFormulaB
  | ⟨1, _⟩ => exUnsatFormulaD
  | ⟨2, _⟩ => exUnsatFormulaB
  | ⟨3, _⟩ => exUnsatFormulaD

/-- **Kernel-Checked Real `Formula`-`SAT` Witnesses (`decide`):**
Evaluates concrete propositional `Formula 2` instances via `FiniteSearch.sat` through BOTH the
2-round-to-1-round and 3-round-to-1-round Buss–Hay collapse protocols (witnessing both accepting
and rejecting instances), verifying exact agreement and exact `(c*, d*)` census counts directly in
the Lean kernel! -/
theorem bh91_concrete_sat_formula_collapse_decide :
    FiniteSearch.sat exSatFormulaA = true ∧
    FiniteSearch.sat exUnsatFormulaB = false ∧
    FiniteSearch.sat exSatFormulaC = true ∧
    FiniteSearch.sat exUnsatFormulaD = false ∧
    (let O := fun i => FiniteSearch.sat (exSatBank i)
     (ex2RunCollapsed O).1 = ex2RunAdaptive O ∧
     ex2RunCollapsed O = (true, 1, 1) ∧
     ex3RunCollapsed O = ex3RunAdaptive O ∧
     ex3RunAdaptive O = true) ∧
    (let O := fun i => FiniteSearch.sat (exSatBankAlt i)
     (ex2RunCollapsed O).1 = ex2RunAdaptive O ∧
     ex2RunCollapsed O = (true, 1, 1) ∧
     ex3RunCollapsed O = ex3RunAdaptive O ∧
     ex3RunAdaptive O = true) ∧
    (let O := fun i => FiniteSearch.sat (exSatBankRej i)
     (ex2RunCollapsed O).1 = ex2RunAdaptive O ∧
     ex2RunCollapsed O = (false, 0, 0) ∧
     ex3RunCollapsed O = ex3RunAdaptive O ∧
     ex3RunAdaptive O = false) := by
  decide

end PNP.BH91AC0OracleAndSharpnessTheorem

