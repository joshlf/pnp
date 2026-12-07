/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.BigOperators
import PNP.Beigel91AdaptiveParallelAndBHCore

/-!
# Beigel (1991): Relativized Strict Query Hierarchy, Sharpness, and Exhaustive `decide` Witnesses

This module establishes the unconditional relativized oracle separation, exact `2^k - 1` vs.
`2^k` combinatorial sharpness, and exhaustive finite `decide` verifications accompanying
Richard Beigel, *"Bounded Queries to SAT and the Boolean Hierarchy"*, *Theoretical Computer
Science* **84**(2):199–223 (1991), `doi:10.1016/0304-3975(91)90160-4`.

## Main Results

1. **Block-Parity Languages in `BH_{m + 1}(NP^A)` (Section 1).**
   Defines the oracle-relative `(m + 1)`-block parity language `blockParityLang A m` and
   proves `blockParityLang_inBH` (`blockParityLang A m ∈ BH_{m + 1}(NP^A)` for every oracle
   `A` and every `m : Nat`).
2. **Countability of Clocked Oracle Candidates (Section 2).**
   Proves explicit injectivity into `Nat` (and hence `Countable`) for `PolyBound`, `UnaryOp`,
   `BinaryOp`, `OracleProg`, `ParallelQueryMachine`, and diagonalization specifications
   `DiagSpec`.
3. **Adversary Block-Filling Diagonalization and Relativized Oracle Separation (Section 3).**
   Constructs a single limit oracle `beigelDiagOracle` via a stage-by-stage adversary
   block-filling game locking accepting `NP^A` witnesses (`<= m * T_V(n) < 2^n` strings per
   block) while flipping block parity `m + 1` times. Proves simultaneously:
   - `beigel91_exists_oracle_strict_bh_hierarchy`: `∃ A, ∀ m ≥ 1, BH_m(NP^A) ⊊ BH_{m + 1}(NP^A)`,
   - `beigel91_exists_oracle_strict_parallel_hierarchy`:
     `∃ A, ∀ m ≥ 1, P^{NP^A_{||}[m]} ⊊ P^{NP^A_{||}[m + 1]}`,
   - `beigel91_exists_oracle_strict_query_hierarchy`:
     `∃ A, ∀ k ≥ 1, P^{NP^A[k]} ⊊ P^{NP^A[k + 1]}`,
   all realized by the single oracle `beigelDiagOracle`
   (`beigel91_simultaneous_relativized_hierarchy_separation`).
4. **Combinatorial `2^k - 1` vs. `2^k` Sharpness (Section 4).**
   Proves that the `2^k`-variable parity function `parityVec (2 ^ k)` attains
   `maxChainAlt (parityVec (2 ^ k)) (fun _ => true) = 2 ^ k`, yielding `2 ^ k + 1` distinct
   alternation levels — strictly exceeding the `2 ^ k` leaves of any depth-`k` adaptive
   decision tree (`beigel91_parity_maxChainAlt_sharp`).
5. **Exhaustive Kernel-Verified `decide` Witnesses (Section 5).**
   Exhaustively tests all `256` Boolean truth tables on the `k = 2, m = 3` Boolean cube
   `{0, 1}^3` (`256 × 8 = 2048` instances) by `decide`, verifying that `maxChainAlt3 tt v ≤ 3`,
   that `xor (evalTT3 tt 0^3) (maxChainAlt3 tt v % 2 == 1) = evalTT3 tt v`, and that `2`-step
   MSB binary search recovers `evalTT3 tt v` on every instance; plus a concrete `m = 4 = 2^2`
   sharpness witness showing `maxChainAlt` on parity reaches `4 > 3`.
-/

set_option autoImplicit false

namespace PNP.Beigel91

/-! ## Section 1: Disjoint Block-Parity Languages in `BH_{m + 1}(NP^A)` -/

/-- Oracle query word for block `j` and payload `w`. -/
def blockQuery (j : Nat) (w : Word) : Word := pairWord (natToBits j) w

/-- Bit-length bound for `blockQuery j w` when `j ≤ m` and `w.length = n`. -/
theorem blockQuery_length_le (j m n : Nat) (hj : j ≤ m) {w : Word} (hw : w.length = n) :
    (blockQuery j w).length ≤ 2 * m + n + 1 := by
  have h1 := natToBits_length_le j
  simp only [blockQuery, pairWord_length, hw]
  omega

/-- Injectivity of `blockQuery`: distinct `(j, w)` pairs map to distinct oracle strings. -/
theorem blockQuery_injective {j₁ j₂ : Nat} {w₁ w₂ : Word}
    (h : blockQuery j₁ w₁ = blockQuery j₂ w₂) : j₁ = j₂ ∧ w₁ = w₂ := by
  rcases pairWord_injective h with ⟨hj, hw⟩
  exact ⟨natToBits_injective hj, hw⟩

/-- Decidable predicate testing whether block `j` of oracle `A` contains at least one
`x.length`-bit word. -/
def blockNonEmpty (A : Oracle) (j : Nat) (x : Word) : Bool :=
  decide (∃ v : BinVec x.length, A (blockQuery j (binVecToWord v)) = true)

/-- Characterization of `blockNonEmpty` in terms of `Word`s of length `x.length`. -/
theorem blockNonEmpty_iff (A : Oracle) (j : Nat) (x : Word) :
    blockNonEmpty A j x = true ↔ ∃ w : Word, w.length = x.length ∧ A (blockQuery j w) = true := by
  simp only [blockNonEmpty, decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨binVecToWord v, binVecToWord_length v, hv⟩
  · rintro ⟨w, hw, hAw⟩
    refine ⟨wordToBinVec x.length w, ?_⟩
    rwa [binVecToWord_wordToBinVec hw]

/-- Threshold block-count language: accepts `x` iff at least `r` of the `m + 1` blocks
`0, …, m` are non-empty in oracle `A` at length `x.length`. -/
def blockAtLeast (A : Oracle) (m r : Nat) (x : Word) : Bool :=
  decide (r ≤ (List.ofFn fun j : Fin (m + 1) => blockNonEmpty A j.val x).count true)

/-- Parity of how many of the `m + 1` blocks `0, …, m` are non-empty in `A` at length `x.length`. -/
def blockParityLang (A : Oracle) (m : Nat) (x : Word) : Bool :=
  ((List.ofFn fun j : Fin (m + 1) => blockNonEmpty A j.val x).count true % 2 == 1)

/-- For every oracle `A` and every `m, r : Nat`, `blockAtLeast A m r ∈ NP^A`. -/
theorem blockAtLeast_inNP (A : Oracle) (m r : Nat) : InNP A (blockAtLeast A m r) := by
  let xP : OracleProg := .unOp .fst .input
  let witP : OracleProg := .unOp .snd .input
  let maskP : OracleProg := .unOp .fst witP
  let lenMaskOk : OracleProg := .binOp .eqWord (.unOp .wordLen maskP) (progConstNat (m + 1))
  let cntOk : OracleProg := .binOp .leNat (progConstNat r) (.unOp .popcount maskP)
  -- Loop body on `pairWord (pairWord x (pairWord mask witsEnc)) (natToBits j)`:
  let lzP : OracleProg := .unOp .fst .input
  let ljP : OracleProg := .unOp .snd .input
  let lxP : OracleProg := .unOp .fst lzP
  let lMaskP : OracleProg := .unOp .fst (.unOp .snd lzP)
  let lWitsP : OracleProg := .unOp .snd (.unOp .snd lzP)
  let bitJ : OracleProg := .binOp .getBit lMaskP ljP
  let wjP : OracleProg := .binOp .listNth lWitsP ljP
  let wjLenOk : OracleProg := .binOp .eqWord (.unOp .wordLen wjP) (.unOp .wordLen lxP)
  let qjP : OracleProg := .query (.binOp .pair ljP wjP)
  let itemOk : OracleProg := .ite bitJ (progAnd wjLenOk qjP) (progConstBool true)
  let allOk : OracleProg := .allRange (PolyBound.ofConst (m + 1)) (progConstNat (m + 1)) itemOk
  let V : OracleProg := progAnd (progAnd lenMaskOk cntOk) allOk
  let wb : PolyBound := PolyBound.linear (2 * (m + 1)) (4 * (m + 1) + 4)
  refine ⟨V, wb, fun x => ?_⟩
  simp only [blockAtLeast, decide_eq_true_eq]
  constructor
  · intro hcnt
    have hex : ∀ j : Fin (m + 1),
        ∃ wj : Word, wj.length ≤ x.length ∧
          (blockNonEmpty A j.val x = true → wj.length = x.length ∧ A (blockQuery j.val wj) = true) := by
      intro j
      by_cases hj : blockNonEmpty A j.val x = true
      · obtain ⟨wj, hwj_len, hwj_A⟩ := (blockNonEmpty_iff A j.val x).mp hj
        exact ⟨wj, le_of_eq hwj_len, fun _ => ⟨hwj_len, hwj_A⟩⟩
      · exact ⟨[], Nat.zero_le _, fun h => absurd h hj⟩
    choose wFn hwFn using hex
    let mask : Word := List.ofFn fun j : Fin (m + 1) => blockNonEmpty A j.val x
    let wits : List Word := List.ofFn wFn
    refine ⟨pairWord mask (encodeWordList wits), ?_, ?_⟩
    · have hwits_len : (encodeWordList wits).length ≤ (m + 1) * (2 * x.length + 2) := by
        have h1 := encodeWordList_length_le wits x.length (by
          intro u hu
          simp only [wits, List.mem_ofFn] at hu
          rcases hu with ⟨j, rfl⟩
          exact (hwFn j).1)
        simpa [wits] using h1
      simp only [pairWord_length, mask, List.length_ofFn, wb, PolyBound.eval_linear]
      nlinarith
    · simp only [V, lenMaskOk, cntOk, allOk, witP, maskP, progAnd, progConstNat,
        OracleProg.evalBool, OracleProg.eval, UnaryOp.eval, BinaryOp.eval, fstWord_pairWord,
        sndWord_pairWord, natOfBits_natToBits, PolyBound.eval_ofConst, Nat.min_self,
        headBool, List.headD_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨by simp [mask], hcnt⟩, ?_⟩
      rw [List.all_eq_true]
      intro j hj
      rw [List.mem_range] at hj
      simp only [itemOk, bitJ, wjLenOk, qjP, wjP, lzP, ljP, lxP, lMaskP, lWitsP, progAnd,
        OracleProg.eval, UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord,
        natOfBits_natToBits, decodeWordList_encodeWordList]
      have hbit : mask.getD j false = blockNonEmpty A j x := by
        simp only [mask, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte,
          Option.getD_some]
      have hwi : wits.getD j [] = wFn ⟨j, hj⟩ := by
        simp only [wits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte,
          Option.getD_some]
      rw [hbit]
      by_cases hne : blockNonEmpty A j x = true
      · simp only [hne, headBool, List.headD_cons, ↓reduceIte, hwi, Bool.and_eq_true, beq_iff_eq]
        rcases (hwFn ⟨j, hj⟩).2 hne with ⟨hlen_j, hAj⟩
        exact ⟨congrArg natToBits hlen_j, hAj⟩
      · simp [hne, headBool, progConstBool, OracleProg.eval]
  · rintro ⟨w, _, hacc⟩
    simp only [V, lenMaskOk, cntOk, allOk, witP, maskP, progAnd, progConstNat,
      OracleProg.evalBool, OracleProg.eval, UnaryOp.eval, BinaryOp.eval,
      sndWord_pairWord, natOfBits_natToBits, PolyBound.eval_ofConst, Nat.min_self,
      headBool, List.headD_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hacc
    rcases hacc with ⟨⟨hlen_eq, hcnt⟩, hall⟩
    have hmask_len : (fstWord w).length = m + 1 := natToBits_injective hlen_eq
    rw [List.all_eq_true] at hall
    have hle_cnt : ∀ (u v : Word), u.length = v.length →
        (∀ i < u.length, u.getD i false = true → v.getD i false = true) →
        u.count true ≤ v.count true := by
      intro u
      induction u with
      | nil => intro v _ _; simp
      | cons a as ih =>
        intro v hv hpoint
        cases v with
        | nil => simp at hv
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hv
          have hsub := ih bs hv (fun k hk h => hpoint (k + 1) (Nat.succ_lt_succ hk) h)
          have h0 : a = true → b = true := hpoint 0 (Nat.succ_pos _)
          cases a <;> cases b
          · simp [hsub]
          · simp; omega
          · exact absurd (h0 rfl) (by decide)
          · simp; omega
    let target : Word := List.ofFn fun j : Fin (m + 1) => blockNonEmpty A j.val x
    have hpoint : ∀ j < (fstWord w).length,
        (fstWord w).getD j false = true → target.getD j false = true := by
      intro j hj hbj
      have hjm : j < m + 1 := by omega
      have hitem := hall j (List.mem_range.mpr hjm)
      simp only [itemOk, bitJ, wjLenOk, qjP, wjP, lzP, ljP, lxP, lMaskP, lWitsP, progAnd,
        OracleProg.eval, UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord,
        natOfBits_natToBits, hbj, headBool, List.headD_cons, ↓reduceIte, Bool.and_eq_true,
        beq_iff_eq] at hitem
      have hwlen : ((decodeWordList (sndWord w)).getD j []).length = x.length :=
        natToBits_injective hitem.1
      have hne : blockNonEmpty A j x = true :=
        (blockNonEmpty_iff A j x).mpr ⟨(decodeWordList (sndWord w)).getD j [], hwlen, hitem.2⟩
      simp only [target, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjm, ↓reduceDIte,
        Option.getD_some, hne]
    exact le_trans hcnt (hle_cnt (fstWord w) target (by simp [target, hmask_len]) hpoint)

/-- **`blockParityLang A m ∈ BH_{m + 1}(NP^A)`** for every oracle `A` and every `m : Nat`. -/
theorem blockParityLang_inBH (A : Oracle) (m : Nat) :
    InBH A (m + 1) (blockParityLang A m) := by
  rw [beigel91_bh_iff_decreasing_chain]
  let Ds : Fin (m + 1) → Lang := fun r => blockAtLeast A m (r.val + 1)
  refine ⟨Ds, fun r => blockAtLeast_inNP A m (r.val + 1), ?_, fun x => ?_⟩
  · intro i j hij x hj
    simp only [Ds, blockAtLeast, decide_eq_true_eq] at hj ⊢
    exact le_trans (Nat.succ_le_succ hij) hj
  · let cnt := (List.ofFn fun j : Fin (m + 1) => blockNonEmpty A j.val x).count true
    have hcnt_le : cnt ≤ m + 1 := by
      have hc := List.count_le_length
        (l := List.ofFn fun j : Fin (m + 1) => blockNonEmpty A j.val x) (a := true)
      simpa [cnt] using hc
    have hlist : (List.ofFn fun r : Fin (m + 1) => Ds r x).count true = cnt := by
      have hfn : (fun r : Fin (m + 1) => Ds r x) = (fun r : Fin (m + 1) => decide (r.val + 1 ≤ cnt)) := by
        funext r; rfl
      rw [hfn, count_true_ofFn_le, Nat.min_eq_left hcnt_le]
    rw [hlist]
    rfl

/-! ## Section 2: Countability of Clocked Oracle Candidates -/

/-- Injective encoding of `PolyBound` into `Nat`. -/
def encodePolyBound (p : PolyBound) : Nat :=
  Nat.pair p.coeff (Nat.pair p.deg p.const)

/-- Injectivity of `encodePolyBound`. -/
theorem encodePolyBound_injective : Function.Injective encodePolyBound := by
  intro p q h
  unfold encodePolyBound at h
  rcases Nat.pair_eq_pair.mp h with ⟨hc, h2⟩
  rcases Nat.pair_eq_pair.mp h2 with ⟨hd, hk⟩
  cases p; cases q; simp_all

/-- `PolyBound` is countable. -/
instance : Countable PolyBound := encodePolyBound_injective.countable

/-- Injective encoding of `UnaryOp` into `Nat`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .notBool => 0
  | .wordLen => 1
  | .log2Len => 2
  | .fst => 3
  | .snd => 4
  | .listLen => 5
  | .popcount => 6
  | .heapPrefix => 7
  | .incNat => 8
  | .decNat => 9
  | .bitsMSBToNat => 10
  | .lastBool => 11
  | .tail => 12
  | .rev => 13
  | .repFalseOfLen => 14

/-- Injectivity of `encodeUnaryOp`. -/
theorem encodeUnaryOp_injective : Function.Injective encodeUnaryOp := by
  intro a b h; cases a <;> cases b <;> simp_all [encodeUnaryOp]

/-- Injective encoding of `BinaryOp` into `Nat`. -/
def encodeBinaryOp : BinaryOp → Nat
  | .pair => 0
  | .append => 1
  | .eqWord => 2
  | .andBool => 3
  | .orBool => 4
  | .xorBool => 5
  | .bitVecLt => 6
  | .listNth => 7
  | .getBit => 8
  | .addNat => 9
  | .subNat => 10
  | .mulNat => 11
  | .ltNat => 12
  | .leNat => 13
  | .takeWord => 14

/-- Injectivity of `encodeBinaryOp`. -/
theorem encodeBinaryOp_injective : Function.Injective encodeBinaryOp := by
  intro a b h; cases a <;> cases b <;> simp_all [encodeBinaryOp]

/-- Injective encoding of `Word` into `Nat`. -/
def encodeWord : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 2 else 1) (encodeWord bs) + 1

/-- Injectivity of `encodeWord`. -/
theorem encodeWord_injective : Function.Injective encodeWord := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons _ _ => simp [encodeWord] at h
  | cons x xs ih =>
    intro b h
    cases b with
    | nil => simp [encodeWord] at h
    | cons y ys =>
      simp only [encodeWord, Nat.add_right_cancel_iff] at h
      rcases Nat.pair_eq_pair.mp h with ⟨hxy, hrest⟩
      have h1 : x = y := by cases x <;> cases y <;> simp_all
      have h2 : xs = ys := ih hrest
      rw [h1, h2]

/-- Injective encoding of `OracleProg` into `Nat`. -/
def encodeOracleProg : OracleProg → Nat
  | .input => Nat.pair 0 0
  | .constWord w => Nat.pair 1 (encodeWord w)
  | .polyEval p => Nat.pair 2 (encodePolyBound p)
  | .unOp op p => Nat.pair 3 (Nat.pair (encodeUnaryOp op) (encodeOracleProg p))
  | .binOp op p q =>
    Nat.pair 4 (Nat.pair (encodeBinaryOp op) (Nat.pair (encodeOracleProg p) (encodeOracleProg q)))
  | .comp f g => Nat.pair 5 (Nat.pair (encodeOracleProg f) (encodeOracleProg g))
  | .ite c t e =>
    Nat.pair 6 (Nat.pair (encodeOracleProg c) (Nat.pair (encodeOracleProg t) (encodeOracleProg e)))
  | .query sub => Nat.pair 7 (encodeOracleProg sub)
  | .pow2Sub1 b kP => Nat.pair 8 (Nat.pair (encodePolyBound b) (encodeOracleProg kP))
  | .repFalse b nP => Nat.pair 9 (Nat.pair (encodePolyBound b) (encodeOracleProg nP))
  | .mkList b cP eP =>
    Nat.pair 10 (Nat.pair (encodePolyBound b) (Nat.pair (encodeOracleProg cP) (encodeOracleProg eP)))
  | .allRange b cP pP =>
    Nat.pair 11 (Nat.pair (encodePolyBound b) (Nat.pair (encodeOracleProg cP) (encodeOracleProg pP)))
  | .iter sb lb sP iP stP =>
    Nat.pair 12 (Nat.pair (encodePolyBound sb) (Nat.pair (encodePolyBound lb)
      (Nat.pair (encodeOracleProg sP) (Nat.pair (encodeOracleProg iP) (encodeOracleProg stP)))))

/-- Injectivity of `encodeOracleProg`. -/
theorem encodeOracleProg_injective : Function.Injective encodeOracleProg := by
  intro p
  induction p with
  | input =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rfl
  | constWord w =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg OracleProg.constWord (encodeWord_injective h.2)
  | polyEval p =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    exact congrArg OracleProg.polyEval (encodePolyBound_injective h.2)
  | unOp op p ih =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [encodeUnaryOp_injective h.2.1, ih h.2.2]
  | binOp op p r ihp ihr =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [encodeBinaryOp_injective h.2.1, ihp h.2.2.1, ihr h.2.2.2]
  | comp f g ihf ihg =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [ihf h.2.1, ihg h.2.2]
  | ite c t e ihc iht ihe =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [ihc h.2.1, iht h.2.2.1, ihe h.2.2.2]
  | query sub ih =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [ih h.2]
  | pow2Sub1 b kP ih =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [encodePolyBound_injective h.2.1, ih h.2.2]
  | repFalse b nP ih =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [encodePolyBound_injective h.2.1, ih h.2.2]
  | mkList b cP eP ihc ihe =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [encodePolyBound_injective h.2.1, ihc h.2.2.1, ihe h.2.2.2]
  | allRange b cP pP ihc ihp =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [encodePolyBound_injective h.2.1, ihc h.2.2.1, ihp h.2.2.2]
  | iter sb lb sP iP stP ihs ihi ihst =>
    intro q h; cases q <;> simp only [encodeOracleProg, Nat.pair_eq_pair] at h <;> try omega
    rw [encodePolyBound_injective h.2.1, encodePolyBound_injective h.2.2.1,
      ihs h.2.2.2.1, ihi h.2.2.2.2.1, ihst h.2.2.2.2.2]

/-- `OracleProg` is countable. -/
instance : Countable OracleProg := encodeOracleProg_injective.countable

/-- A candidate specification killed at one stage of the oracle diagonalization:
target level `m`, parallel machine `M`, and `NP^A` verifier `(V, wb)`. -/
structure DiagSpec where
  m : Nat
  M : ParallelQueryMachine
  V : OracleProg
  wb : PolyBound
  deriving DecidableEq, Repr

/-- Injective encoding of `DiagSpec` into `Nat`. -/
def encodeDiagSpec (s : DiagSpec) : Nat :=
  Nat.pair s.m (Nat.pair (encodeOracleProg s.M.queryGen)
    (Nat.pair (encodeOracleProg s.M.evalProg)
      (Nat.pair (encodeOracleProg s.V) (encodePolyBound s.wb))))

/-- Injectivity of `encodeDiagSpec`. -/
theorem encodeDiagSpec_injective : Function.Injective encodeDiagSpec := by
  intro a b h
  unfold encodeDiagSpec at h
  rcases Nat.pair_eq_pair.mp h with ⟨hm, h1⟩
  rcases Nat.pair_eq_pair.mp h1 with ⟨hq, h2⟩
  rcases Nat.pair_eq_pair.mp h2 with ⟨he, h3⟩
  rcases Nat.pair_eq_pair.mp h3 with ⟨hv, hwb⟩
  cases a with
  | mk ma Ma Va wba =>
    cases b with
    | mk mb Mb Vb wbb =>
      cases Ma; cases Mb
      simp only [DiagSpec.mk.injEq, ParallelQueryMachine.mk.injEq]
      exact ⟨hm, ⟨encodeOracleProg_injective hq, encodeOracleProg_injective he⟩,
        encodeOracleProg_injective hv, encodePolyBound_injective hwb⟩

/-- `DiagSpec` is countable. -/
instance : Countable DiagSpec := encodeDiagSpec_injective.countable

/-- `DiagSpec` is nonempty. -/
instance : Nonempty DiagSpec :=
  ⟨⟨1, ⟨.constWord [], .constWord []⟩, .constWord [], PolyBound.ofConst 0⟩⟩

/-! ## Section 3: Adversary Block-Filling Diagonalization and Strict Relativized Hierarchy -/

/-- The `NP^A` language accepted by verifier `(V, wb)` relative to oracle `A`. -/
noncomputable def npLangOf (A : Oracle) (V : OracleProg) (wb : PolyBound) : Lang :=
  fun x => by
    classical
    exact decide (∃ w : Word, w.length ≤ wb.eval x.length ∧ V.evalBool A (pairWord x w) = true)

/-- Characterization of `npLangOf`. -/
theorem npLangOf_eq_true_iff (A : Oracle) (V : OracleProg) (wb : PolyBound) (x : Word) :
    npLangOf A V wb x = true ↔
      ∃ w : Word, w.length ≤ wb.eval x.length ∧ V.evalBool A (pairWord x w) = true := by
  unfold npLangOf
  simp

/-- A finite-cutoff partial oracle stage state (`oracle` is `false` on all words of length `≥ cutoff`). -/
structure DiagState where
  oracle : Oracle
  cutoff : Nat

/-- Validity invariant of a diagonalization stage: every word of length `≥ cutoff` is `false`. -/
def DiagState.Valid (st : DiagState) : Prop :=
  ∀ z : Word, st.cutoff ≤ z.length → st.oracle z = false

/-- Polynomial upper bound on `V.polyBound.eval (pairWord q w).length` for any query `q ∈ M.queries x`
and any witness `w` with `w.length ≤ wb.eval q.length`. -/
def stageQueryBound (M : ParallelQueryMachine) (V : OracleProg) (wb : PolyBound) : PolyBound :=
  let qB := M.queryGen.polyBound
  let inB := ((qB.add qB).add (wb.comp qB)).add (PolyBound.ofConst 1)
  V.polyBound.comp inB

/-- Bound lemma for `stageQueryBound`. -/
theorem stageQueryBound_ge (M : ParallelQueryMachine) (V : OracleProg) (wb : PolyBound)
    (x q w : Word) (hq : q ∈ M.queries x) (hw : w.length ≤ wb.eval q.length) :
    V.polyBound.eval (pairWord q w).length ≤ (stageQueryBound M V wb).eval x.length := by
  let qB := M.queryGen.polyBound
  let inB := ((qB.add qB).add (wb.comp qB)).add (PolyBound.ofConst 1)
  have hq_len : q.length ≤ qB.eval x.length :=
    le_trans (decodeWordList_mem_length_le hq) (M.queryGen.eval_length_le emptyOracle x)
  have hw_len : w.length ≤ (wb.comp qB).eval x.length :=
    le_trans hw (le_trans (wb.eval_mono hq_len) (PolyBound.comp_eval_ge wb qB x.length))
  have hin : (pairWord q w).length ≤ inB.eval x.length := by
    have h1 := PolyBound.add_eval_ge ((qB.add qB).add (wb.comp qB)) (PolyBound.ofConst 1) x.length
    have h2 := PolyBound.add_eval_ge (qB.add qB) (wb.comp qB) x.length
    have h3 := PolyBound.add_eval_ge qB qB x.length
    simp only [PolyBound.eval_ofConst] at h1
    simp only [pairWord_length]; dsimp only [inB]; omega
  exact le_trans (V.polyBound.eval_mono hin) (PolyBound.comp_eval_ge V.polyBound inB x.length)

/-- Pigeonhole on monotone subsets of a finite set of size `≤ m`: any non-decreasing chain
`S_0 ⊆ S_1 ⊆ … ⊆ S_{m+1}` of subsets of `Finset.univ` (`card ≤ m`) has an adjacent tie `S_t = S_{t+1}`. -/
private theorem monotone_finset_chain_has_tie {α : Type} [DecidableEq α] [Fintype α]
    {m : Nat} (hm : Fintype.card α ≤ m) (S : Fin (m + 2) → Finset α)
    (hmono : ∀ t : Fin (m + 1), S t.castSucc ⊆ S t.succ) :
    ∃ t : Fin (m + 1), S t.castSucc = S t.succ := by
  by_contra hno
  push Not at hno
  have hstrict : ∀ t : Fin (m + 1), (S t.castSucc).card < (S t.succ).card := by
    intro t
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono t, hno t⟩)
  have hge : ∀ k : Nat, (hk : k ≤ m + 1) → k ≤ (S ⟨k, Nat.lt_succ_of_le hk⟩).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have h1 := ih (Nat.le_of_lt hr)
      have h2 := hstrict ⟨r, hr⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  have htop : m + 1 ≤ (S (Fin.last (m + 1))).card := hge (m + 1) (le_refl _)
  have hcard : (S (Fin.last (m + 1))).card ≤ Fintype.card α := Finset.card_le_univ _
  omega

private def DiagRoundInv (st : DiagState) (m n : Nat) (M : ParallelQueryMachine)
    (V : OracleProg) (wb : PolyBound) (t : Nat) (A_t : Oracle) (locked_t : Finset Word)
    (active_t : Finset (Fin (M.queries (List.replicate n false)).length)) : Prop :=
  let x := List.replicate n false
  let qs := M.queries x
  let TB := stageQueryBound M V wb
  (∀ z : Word, z.length < st.cutoff → A_t z = st.oracle z) ∧
  (∀ j : Nat, j < m + 1 → blockNonEmpty A_t j x = decide (j < t)) ∧
  (∀ z : Word, A_t z = true →
    z.length < st.cutoff ∨ ∃ j < t, ∃ w : Word, w.length = n ∧ z = blockQuery j w) ∧
  (∀ i : Fin qs.length, npLangOf A_t V wb (qs[i.val]) = true ↔ i ∈ active_t) ∧
  (∀ i ∈ active_t, ∃ w : Word, w.length ≤ wb.eval (qs[i.val]).length ∧
    V.evalBool A_t (pairWord (qs[i.val]) w) = true ∧
    ∀ q ∈ V.touchedQueries A_t (pairWord (qs[i.val]) w), q ∈ locked_t) ∧
  locked_t.card ≤ active_t.card * TB.eval n

private theorem diag_lock_extend (n : Nat) (M : ParallelQueryMachine) (V : OracleProg)
    (wb : PolyBound) (A_cur : Oracle) (locked_prev : Finset Word)
    (active_prev : Finset (Fin (M.queries (List.replicate n false)).length))
    (hkeep : ∀ i ∈ active_prev,
      let qs := M.queries (List.replicate n false)
      ∃ w : Word, w.length ≤ wb.eval (qs[i.val]).length ∧
        V.evalBool A_cur (pairWord (qs[i.val]) w) = true ∧
        ∀ q ∈ V.touchedQueries A_cur (pairWord (qs[i.val]) w), q ∈ locked_prev)
    (hcard_prev : locked_prev.card ≤ active_prev.card * (stageQueryBound M V wb).eval n) :
    let qs := M.queries (List.replicate n false)
    let TB := stageQueryBound M V wb
    ∃ (locked_new : Finset Word) (active_new : Finset (Fin qs.length)),
      active_prev ⊆ active_new ∧
      locked_prev ⊆ locked_new ∧
      (∀ i : Fin qs.length, npLangOf A_cur V wb (qs[i.val]) = true ↔ i ∈ active_new) ∧
      (∀ i ∈ active_new, ∃ w : Word, w.length ≤ wb.eval (qs[i.val]).length ∧
        V.evalBool A_cur (pairWord (qs[i.val]) w) = true ∧
        ∀ q ∈ V.touchedQueries A_cur (pairWord (qs[i.val]) w), q ∈ locked_new) ∧
      locked_new.card ≤ active_new.card * TB.eval n := by
  classical
  let x := List.replicate n false
  have hx_len : x.length = n := List.length_replicate
  let qs := M.queries x
  let TB := stageQueryBound M V wb
  let active_new : Finset (Fin qs.length) :=
    Finset.univ.filter fun i : Fin qs.length => npLangOf A_cur V wb (qs[i.val]) = true
  have hsub : active_prev ⊆ active_new := by
    intro i hi
    simp only [active_new, Finset.mem_filter, Finset.mem_univ, true_and, npLangOf_eq_true_iff]
    rcases hkeep i hi with ⟨w, hw, hacc, _⟩
    exact ⟨w, hw, hacc⟩
  let fresh := active_new \ active_prev
  have hex_wit : ∀ i : Fin qs.length,
      ∃ S : Finset Word, S.card ≤ TB.eval n ∧
        (i ∈ fresh → ∃ w : Word, w.length ≤ wb.eval (qs[i.val]).length ∧
          V.evalBool A_cur (pairWord (qs[i.val]) w) = true ∧
          ∀ q ∈ V.touchedQueries A_cur (pairWord (qs[i.val]) w), q ∈ S) := by
    intro i
    by_cases hif : i ∈ fresh
    · have hi_yes : npLangOf A_cur V wb (qs[i.val]) = true := by
        have hmem := (Finset.mem_sdiff.mp hif).1
        exact (Finset.mem_filter.mp hmem).2
      obtain ⟨w, hw, hacc⟩ := (npLangOf_eq_true_iff A_cur V wb (qs[i.val])).mp hi_yes
      let S := (V.touchedQueries A_cur (pairWord (qs[i.val]) w)).toFinset
      have hScard : S.card ≤ TB.eval n := by
        have h1 := List.toFinset_card_le (V.touchedQueries A_cur (pairWord (qs[i.val]) w))
        have h2 := V.touchedQueries_length_le A_cur (pairWord (qs[i.val]) w)
        have h3 := stageQueryBound_ge M V wb x (qs[i.val]) w (List.getElem_mem i.isLt) hw
        rw [hx_len] at h3
        exact le_trans h1 (le_trans h2 h3)
      exact ⟨S, hScard, fun _ => ⟨w, hw, hacc, fun q hq => List.mem_toFinset.mpr hq⟩⟩
    · exact ⟨∅, Nat.zero_le _, fun h => absurd h hif⟩
  choose Sfn hSfn using hex_wit
  let locked_new := locked_prev ∪ fresh.biUnion Sfn
  refine ⟨locked_new, active_new, hsub, Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro i; simp [active_new, qs, x]
  · intro i hi
    by_cases hip : i ∈ active_prev
    · rcases hkeep i hip with ⟨w, hw, hacc, hq⟩
      exact ⟨w, hw, hacc, fun q hqm => Finset.mem_union_left _ (hq q hqm)⟩
    · have hif : i ∈ fresh := Finset.mem_sdiff.mpr ⟨hi, hip⟩
      rcases (hSfn i).2 hif with ⟨w, hw, hacc, hq⟩
      exact ⟨w, hw, hacc, fun q hqm =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hif, hq q hqm⟩)⟩
  · have hu : locked_new.card ≤ locked_prev.card + (fresh.biUnion Sfn).card :=
      Finset.card_union_le _ _
    have hbi : (fresh.biUnion Sfn).card ≤ fresh.card * TB.eval n := by
      calc
        (fresh.biUnion Sfn).card ≤ ∑ i ∈ fresh, (Sfn i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ fresh, TB.eval n := Finset.sum_le_sum fun i _ => (hSfn i).1
        _ = fresh.card * TB.eval n := by simp
    have hsum_card : active_prev.card + fresh.card = active_new.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      change active_prev.card + (active_new \ active_prev).card = active_new.card
      omega
    have hmul_eq : active_prev.card * TB.eval n + fresh.card * TB.eval n =
        active_new.card * TB.eval n := by
      rw [← Nat.add_mul, hsum_card]
    dsimp only [TB] at hbi hmul_eq
    omega

private theorem diag_round_step (st : DiagState) (m n : Nat) (M : ParallelQueryMachine)
    (V : OracleProg) (wb : PolyBound) (hn_cut : st.cutoff ≤ n)
    (hn_pow : m * (stageQueryBound M V wb).eval n < 2 ^ n)
    (hqs_le : (M.queries (List.replicate n false)).length ≤ m)
    {t : Nat} (_ht : t < m + 1) (A_t : Oracle) (L_t : Finset Word)
    (act_t : Finset (Fin (M.queries (List.replicate n false)).length))
    (hinv : DiagRoundInv st m n M V wb t A_t L_t act_t) :
    ∃ (A_n : Oracle) (L_n : Finset Word)
      (act_n : Finset (Fin (M.queries (List.replicate n false)).length)),
      act_t ⊆ act_n ∧ DiagRoundInv st m n M V wb (t + 1) A_n L_n act_n := by
  classical
  let x := List.replicate n false
  have hx_len : x.length = n := List.length_replicate
  let qs := M.queries x
  let TB := stageQueryBound M V wb
  rcases hinv with ⟨hcut, hblk, hsupp, _, hkeep, hcard⟩
  have hlt_pow : L_t.card < 2 ^ n := by
    have hact_le : act_t.card ≤ m := le_trans (Finset.card_le_univ _) (by simpa using hqs_le)
    have hmul : act_t.card * TB.eval n ≤ m * TB.eval n := Nat.mul_le_mul_right _ hact_le
    dsimp only [TB] at hmul
    omega
  let blkImg : Finset Word :=
    Finset.univ.image fun v : BinVec n => blockQuery t (binVecToWord v)
  have hinj : Function.Injective (fun v : BinVec n => blockQuery t (binVecToWord v)) := by
    intro u v h
    have hw := (blockQuery_injective h).2
    have h1 := congrArg (wordToBinVec n) hw
    simpa only [wordToBinVec_binVecToWord] using h1
  have hblk_card : blkImg.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp [BinVec]
  have hex_free : ∃ z ∈ blkImg, z ∉ L_t := by
    by_contra hall
    push Not at hall
    have hsub : blkImg ⊆ L_t := fun z hz => hall z hz
    have hle := Finset.card_le_card hsub
    omega
  rcases hex_free with ⟨z_raw, hz_mem, hz_not_locked⟩
  rcases Finset.mem_image.mp hz_mem with ⟨v_t, _, rfl⟩
  let z_t := blockQuery t (binVecToWord v_t)
  have hzt_not : z_t ∉ L_t := hz_not_locked
  let A_next : Oracle := fun z => if z = z_t then true else A_t z
  have hzt_len : st.cutoff ≤ z_t.length := by
    simp only [z_t, blockQuery, pairWord_length, binVecToWord_length]; omega
  have hkeep_next : ∀ i ∈ act_t, ∃ w : Word, w.length ≤ wb.eval (qs[i.val]).length ∧
      V.evalBool A_next (pairWord (qs[i.val]) w) = true ∧
      ∀ q ∈ V.touchedQueries A_next (pairWord (qs[i.val]) w), q ∈ L_t := by
    intro i hi
    rcases hkeep i hi with ⟨w, hw, hacc, hq⟩
    have hagree : ∀ q ∈ V.touchedQueries A_t (pairWord (qs[i.val]) w), A_next q = A_t q := by
      intro q hqm
      have hqne : q ≠ z_t := by
        intro heq
        have hmem := hq q hqm
        rw [heq] at hmem
        exact hzt_not hmem
      simp [A_next, hqne]
    have hcongr := V.eval_congr_oracle A_t A_next (pairWord (qs[i.val]) w) hagree
    refine ⟨w, hw, ?_, fun q hqm => hq q (hcongr.2 ▸ hqm)⟩
    unfold OracleProg.evalBool at hacc ⊢
    rw [hcongr.1]; exact hacc
  obtain ⟨L_next, act_next, hact_sub, _, hiff_next, hkeep_next', hcard_next⟩ :=
    diag_lock_extend n M V wb A_next L_t act_t hkeep_next hcard
  refine ⟨A_next, L_next, act_next, hact_sub, ?_, ?_, ?_, hiff_next, hkeep_next', hcard_next⟩
  · intro z hz
    have hne : z ≠ z_t := by
      intro heq
      rw [heq] at hz
      omega
    simp only [A_next, hne, ↓reduceIte]
    exact hcut z hz
  · intro j hj
    by_cases hjt : j = t
    · subst hjt
      simp only [Nat.lt_succ_self, decide_true, blockNonEmpty_iff]
      exact ⟨binVecToWord v_t, by simp, by simp [A_next, z_t]⟩
    · have hlt_iff : (j < t + 1) ↔ (j < t) := by omega
      rw [show decide (j < t + 1) = decide (j < t) by simp [hlt_iff], ← hblk j hj]
      apply Bool.eq_iff_iff.mpr
      simp only [blockNonEmpty_iff]
      constructor <;> rintro ⟨w, hw, hAw⟩
      · have hne : blockQuery j w ≠ z_t := fun heq => hjt (blockQuery_injective heq).1
        simp only [A_next, hne, ↓reduceIte] at hAw
        exact ⟨w, hw, hAw⟩
      · have hne : blockQuery j w ≠ z_t := fun heq => hjt (blockQuery_injective heq).1
        exact ⟨w, hw, by simp [A_next, hne, hAw]⟩
  · intro z hAz
    by_cases heq : z = z_t
    · right; exact ⟨t, Nat.lt_succ_self t, binVecToWord v_t, binVecToWord_length v_t, heq⟩
    · simp only [A_next, heq, ↓reduceIte] at hAz
      rcases hsupp z hAz with hshort | ⟨j, hjt, w, hw, hzw⟩
      · exact Or.inl hshort
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjt, w, hw, hzw⟩

private theorem diag_oracle_agree_congr (m n cut' : Nat) (M : ParallelQueryMachine)
    (V : OracleProg) (wb : PolyBound) (A₀ A : Oracle)
    (hcut_blk : 2 * m + n + 2 ≤ cut')
    (hcut_tb : (stageQueryBound M V wb).eval n + 1 ≤ cut')
    (hA : ∀ z : Word, z.length < cut' → A z = A₀ z) :
    M.eval (npLangOf A V wb) (List.replicate n false) =
      M.eval (npLangOf A₀ V wb) (List.replicate n false) ∧
    blockParityLang A m (List.replicate n false) =
      blockParityLang A₀ m (List.replicate n false) := by
  let x := List.replicate n false
  have hx_len : x.length = n := List.length_replicate
  let qs := M.queries x
  have hnp_eq : ∀ i : Fin qs.length, npLangOf A V wb (qs[i.val]) = npLangOf A₀ V wb (qs[i.val]) := by
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [npLangOf_eq_true_iff]
    constructor <;> rintro ⟨w, hw, hacc⟩
    · refine ⟨w, hw, ?_⟩
      have hshort := V.eval_congr_short A₀ A (pairWord (qs[i.val]) w) (fun q hq => by
        have hb := stageQueryBound_ge M V wb x (qs[i.val]) w (List.getElem_mem i.isLt) hw
        rw [hx_len] at hb
        exact hA q (by omega))
      unfold OracleProg.evalBool at hacc ⊢
      rw [← hshort]; exact hacc
    · refine ⟨w, hw, ?_⟩
      have hshort := V.eval_congr_short A₀ A (pairWord (qs[i.val]) w) (fun q hq => by
        have hb := stageQueryBound_ge M V wb x (qs[i.val]) w (List.getElem_mem i.isLt) hw
        rw [hx_len] at hb
        exact hA q (by omega))
      unfold OracleProg.evalBool at hacc ⊢
      rw [hshort]; exact hacc
  constructor
  · unfold ParallelQueryMachine.eval ParallelQueryMachine.answerVec
    apply congrArg (M.evalProg.evalBool emptyOracle)
    apply congrArg (pairWord x)
    apply List.ext_getElem
    · simp
    · intro i h1 _
      simp only [List.length_map] at h1
      simp only [List.getElem_map]
      exact hnp_eq ⟨i, h1⟩
  · unfold blockParityLang
    apply congrArg (fun c => c % 2 == 1)
    apply congrArg (List.count true)
    apply List.ext_getElem
    · simp
    · intro j h1 _
      simp only [List.length_ofFn] at h1
      simp only [List.getElem_ofFn]
      apply Bool.eq_iff_iff.mpr
      simp only [blockNonEmpty_iff]
      have hlen_lt : ∀ w : Word, w.length = x.length → (blockQuery j w).length < cut' := by
        intro w hw
        have hb := blockQuery_length_le j m n (by omega) (by rw [hw, hx_len])
        omega
      constructor <;> rintro ⟨w, hw, hAw⟩
      · exact ⟨w, hw, by rw [← hA _ (hlen_lt w hw)]; exact hAw⟩
      · exact ⟨w, hw, by rw [hA _ (hlen_lt w hw)]; exact hAw⟩

/-- **Core Adversary Block-Filling Lemma (`diag_step_exists`):**
From any valid stage `st` and any candidate `spec = ⟨m, M, V, wb⟩`, there exists a strictly
larger valid stage `st'` extending `st` below `st.cutoff` such that if `1 ≤ m` and `M`
issues at most `m` queries on every input, then some test input `x` witnesses
`M.eval (npLangOf A V wb) x ≠ blockParityLang A m x` for EVERY oracle `A` agreeing with
`st'.oracle` below `st'.cutoff`. -/
theorem diag_step_exists (st : DiagState) (hvalid : st.Valid) (spec : DiagSpec) :
    ∃ st' : DiagState,
      st.cutoff < st'.cutoff ∧
      st'.Valid ∧
      (∀ z : Word, z.length < st.cutoff → st'.oracle z = st.oracle z) ∧
      (1 ≤ spec.m → (∀ x, (spec.M.queries x).length ≤ spec.m) →
        ∃ x : Word, ∀ A : Oracle,
          (∀ z : Word, z.length < st'.cutoff → A z = st'.oracle z) →
          spec.M.eval (npLangOf A spec.V spec.wb) x ≠ blockParityLang A spec.m x) := by
  classical
  rcases spec with ⟨m, M, V, wb⟩
  by_cases hcond : 1 ≤ m ∧ ∀ x, (M.queries x).length ≤ m
  · rcases hcond with ⟨hm1, hqle⟩
    let TB := stageQueryBound M V wb
    let n := max (max st.cutoff 1) (polyBoundBeatPow2 m TB)
    have hn_cut : st.cutoff ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn_pow : m * TB.eval n < 2 ^ n := mul_polyBound_lt_two_pow m TB n (le_max_right _ _)
    let x : Word := List.replicate n false
    have hx_len : x.length = n := List.length_replicate
    let qs := M.queries x
    have hqs_le : qs.length ≤ m := hqle x
    have hround0 : ∃ (A₀ : Oracle) (L₀ : Finset Word) (act₀ : Finset (Fin qs.length)),
        DiagRoundInv st m n M V wb 0 A₀ L₀ act₀ := by
      obtain ⟨L₀, act₀, _, _, hiff, hkeep, hcard⟩ :=
        diag_lock_extend n M V wb st.oracle ∅ ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (by simp)
      refine ⟨st.oracle, L₀, act₀, fun _ _ => rfl, ?_, ?_, hiff, hkeep, hcard⟩
      · intro j _
        simp only [Nat.not_lt_zero, decide_false, Bool.eq_false_iff, ne_eq, blockNonEmpty_iff]
        rintro ⟨w, hw, hAw⟩
        have hlen : st.cutoff ≤ (blockQuery j w).length := by
          simp only [blockQuery, pairWord_length, hw, List.length_replicate]; omega
        exact Bool.noConfusion ((hvalid _ hlen).symm.trans hAw)
      · intro z hAz
        left
        by_contra hge
        exact Bool.noConfusion ((hvalid z (Nat.le_of_not_lt hge)).symm.trans hAz)
    have hchain : ∀ k ≤ m + 1, ∃ seq : Fin (k + 1) → Oracle × Finset Word × Finset (Fin qs.length),
        (∀ i : Fin (k + 1), DiagRoundInv st m n M V wb i.val (seq i).1 (seq i).2.1 (seq i).2.2) ∧
        (∀ i : Fin k, (seq i.castSucc).2.2 ⊆ (seq i.succ).2.2) := by
      intro k
      induction k with
      | zero =>
        intro _
        rcases hround0 with ⟨A₀, L₀, act₀, h0⟩
        exact ⟨fun _ => (A₀, L₀, act₀), fun i => by rw [Fin.eq_zero i]; exact h0, fun i => Fin.elim0 i⟩
      | succ r ih =>
        intro hr
        rcases ih (Nat.le_of_succ_le hr) with ⟨seq, hinv, hsub⟩
        let last := seq (Fin.last r)
        obtain ⟨An, Ln, actn, hact_sub, hinv_n⟩ :=
          diag_round_step st m n M V wb hn_cut hn_pow hqs_le hr last.1 last.2.1 last.2.2 (hinv (Fin.last r))
        let seq' : Fin (r + 1 + 1) → Oracle × Finset Word × Finset (Fin qs.length) := fun i =>
          if hi : i.val ≤ r then seq ⟨i.val, Nat.lt_succ_of_le hi⟩ else (An, Ln, actn)
        refine ⟨seq', fun i => ?_, fun i => ?_⟩
        · by_cases hi : i.val ≤ r
          · simp only [seq', hi, ↓reduceDIte]
            exact hinv ⟨i.val, Nat.lt_succ_of_le hi⟩
          · have hieq : i.val = r + 1 := by omega
            have hseq_eq : seq' i = (An, Ln, actn) := by simp only [seq', hi, ↓reduceDIte]
            rw [hseq_eq, hieq]
            exact hinv_n
        · by_cases hi : i.val < r
          · have h1 : seq' i.castSucc = seq ⟨i.val, by omega⟩ := by simp [seq', Nat.le_of_lt hi]
            have h2 : seq' i.succ = seq ⟨i.val + 1, by omega⟩ := by simp [seq', Nat.succ_le_of_lt hi]
            rw [h1, h2]
            exact hsub ⟨i.val, hi⟩
          · have hieq : i.val = r := by omega
            have h1 : seq' i.castSucc = last := by simp [seq', hieq, last, Fin.last]
            have h2 : seq' i.succ = (An, Ln, actn) := by simp [seq', hieq]
            rw [h1, h2]
            exact hact_sub
    obtain ⟨seq, hinv, hsub⟩ := hchain (m + 1) (le_refl _)
    obtain ⟨t, ht_eq⟩ := monotone_finset_chain_has_tie
      (by simpa using hqs_le : Fintype.card (Fin qs.length) ≤ m)
      (fun i => (seq i).2.2) hsub
    let A1 := (seq t.castSucc).1
    let A2 := (seq t.succ).1
    have hinv1 := hinv t.castSucc
    have hinv2 := hinv t.succ
    have hM_eq : M.eval (npLangOf A1 V wb) x = M.eval (npLangOf A2 V wb) x := by
      unfold ParallelQueryMachine.eval ParallelQueryMachine.answerVec
      apply congrArg (M.evalProg.evalBool emptyOracle)
      apply congrArg (pairWord x)
      apply List.ext_getElem
      · simp
      · intro i h1 _
        simp only [List.length_map] at h1
        simp only [List.getElem_map]
        apply Bool.eq_iff_iff.mpr
        rw [hinv1.2.2.2.1 ⟨i, h1⟩, ht_eq, ← hinv2.2.2.2.1 ⟨i, h1⟩]
    have hpar_eval : ∀ (idx : Fin (m + 2)),
        blockParityLang (seq idx).1 m x = (idx.val % 2 == 1) := by
      intro idx
      have hbl := (hinv idx).2.1
      have hlist : (List.ofFn fun j : Fin (m + 1) => blockNonEmpty (seq idx).1 j.val x).count true =
          idx.val := by
        have hfn : (fun j : Fin (m + 1) => blockNonEmpty (seq idx).1 j.val x) =
            (fun j : Fin (m + 1) => decide (j.val + 1 ≤ idx.val)) := by
          funext j
          rw [hbl j.val j.isLt]
          have : (j.val < idx.val) ↔ (j.val + 1 ≤ idx.val) := by omega
          simp [this]
        rw [hfn, count_true_ofFn_le]
        exact Nat.min_eq_left (Nat.le_of_lt_succ idx.isLt)
      unfold blockParityLang
      rw [hlist]
    have hpar_ne : blockParityLang A1 m x ≠ blockParityLang A2 m x := by
      rw [hpar_eval t.castSucc, hpar_eval t.succ]
      simp only [Fin.val_castSucc, Fin.val_succ]
      rcases Nat.mod_two_eq_zero_or_one t.val with h0 | h1
      · simp [Nat.add_mod, h0]
      · simp [Nat.add_mod, h1]
    have hpick : ∃ idx : Fin (m + 2),
        M.eval (npLangOf (seq idx).1 V wb) x ≠ blockParityLang (seq idx).1 m x := by
      by_cases h1 : M.eval (npLangOf A1 V wb) x = blockParityLang A1 m x
      · refine ⟨t.succ, ?_⟩
        rw [← hM_eq, h1]
        exact hpar_ne
      · exact ⟨t.castSucc, h1⟩
    rcases hpick with ⟨idx, hdisagree⟩
    let cut' := max (st.cutoff + 1) (max (2 * m + n + 2) (TB.eval n + 1))
    let st' : DiagState := ⟨(seq idx).1, cut'⟩
    have hcut_lt : st.cutoff < cut' := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hcut_blk : 2 * m + n + 2 ≤ cut' := le_trans (le_max_left _ _) (le_max_right _ _)
    have hcut_tb : TB.eval n + 1 ≤ cut' := le_trans (le_max_right _ _) (le_max_right _ _)
    have hvalid' : st'.Valid := by
      intro z hz
      have hzc : cut' ≤ z.length := hz
      by_contra htrue
      have hAz : (seq idx).1 z = true := Bool.eq_true_of_not_eq_false htrue
      rcases (hinv idx).2.2.1 z hAz with hshort | ⟨j, hj, w, hw, rfl⟩
      · omega
      · have hjle : j ≤ m := by omega
        have hblen := blockQuery_length_le j m n hjle hw
        omega
    refine ⟨st', hcut_lt, hvalid', (hinv idx).1, fun _ _ => ⟨x, fun A hA => ?_⟩⟩
    obtain ⟨hM_same, hblk_same⟩ :=
      diag_oracle_agree_congr m n cut' M V wb (seq idx).1 A hcut_blk hcut_tb hA
    rw [hM_same, hblk_same]
    exact hdisagree
  · refine ⟨⟨st.oracle, st.cutoff + 1⟩, Nat.lt_succ_self _,
      fun z hz => hvalid z (by dsimp only at hz; omega),
      fun _ _ => rfl, fun hm hq => absurd ⟨hm, hq⟩ hcond⟩

/-- Surjective enumeration of all diagonalization candidate specifications `DiagSpec`. -/
noncomputable def enumDiagSpec : Nat → DiagSpec :=
  Classical.choose (exists_surjective_nat DiagSpec)

/-- Surjectivity of `enumDiagSpec`. -/
theorem enumDiagSpec_surjective : Function.Surjective enumDiagSpec :=
  Classical.choose_spec (exists_surjective_nat DiagSpec)

/-- One stage transition of the oracle diagonalization, preserving `DiagState.Valid`. -/
noncomputable def diagStagePair : Nat → { st : DiagState // st.Valid }
  | 0 => ⟨⟨emptyOracle, 0⟩, fun _ _ => rfl⟩
  | s + 1 =>
    let prev := diagStagePair s
    let h := diag_step_exists prev.val prev.property (enumDiagSpec s)
    ⟨Classical.choose h, (Classical.choose_spec h).2.1⟩

/-- Stage `s` oracle state in the diagonalization. -/
noncomputable def diagStage (s : Nat) : DiagState := (diagStagePair s).val

/-- Stage `s` satisfies `DiagState.Valid`. -/
theorem diagStage_valid (s : Nat) : (diagStage s).Valid := (diagStagePair s).property

/-- Stage cutoffs are strictly increasing: `(diagStage s).cutoff < (diagStage (s + 1)).cutoff`. -/
theorem diagStage_cutoff_lt_succ (s : Nat) :
    (diagStage s).cutoff < (diagStage (s + 1)).cutoff :=
  (Classical.choose_spec (diag_step_exists (diagStage s) (diagStage_valid s) (enumDiagSpec s))).1

/-- Stage `s` cutoff is at least `s`. -/
theorem le_diagStage_cutoff (s : Nat) : s ≤ (diagStage s).cutoff := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ r ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (diagStage_cutoff_lt_succ r))

/-- Stage transitions preserve all oracle values below the previous cutoff. -/
theorem diagStage_agree_succ (s : Nat) (z : Word) (hz : z.length < (diagStage s).cutoff) :
    (diagStage (s + 1)).oracle z = (diagStage s).oracle z :=
  (Classical.choose_spec (diag_step_exists (diagStage s) (diagStage_valid s) (enumDiagSpec s))).2.2.1 z hz

/-- Monotonicity of cutoffs across arbitrary stages `s₁ ≤ s₂`. -/
theorem diagStage_cutoff_mono {s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    (diagStage s₁).cutoff ≤ (diagStage s₂).cutoff := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_refl _
  | succ k ih =>
    exact le_trans (ih (Nat.le_add_right s₁ k)) (Nat.le_of_lt (diagStage_cutoff_lt_succ (s₁ + k)))

/-- Oracle agreement across arbitrary stages `s₁ ≤ s₂` below `(diagStage s₁).cutoff`. -/
theorem diagStage_agree_le {s₁ s₂ : Nat} (h : s₁ ≤ s₂) (z : Word)
    (hz : z.length < (diagStage s₁).cutoff) :
    (diagStage s₂).oracle z = (diagStage s₁).oracle z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => rfl
  | succ k ih =>
    have hlt : z.length < (diagStage (s₁ + k)).cutoff :=
      lt_of_lt_of_le hz (diagStage_cutoff_mono (Nat.le_add_right s₁ k))
    rw [← Nat.add_assoc, diagStage_agree_succ (s₁ + k) z hlt, ih (Nat.le_add_right s₁ k)]

/-- Stage `s + 1` diagonalizes against `enumDiagSpec s` whenever it satisfies the query bound. -/
theorem diagStage_kills (s : Nat) (hm : 1 ≤ (enumDiagSpec s).m)
    (hq : ∀ x, ((enumDiagSpec s).M.queries x).length ≤ (enumDiagSpec s).m) :
    ∃ x : Word, ∀ A : Oracle,
      (∀ z : Word, z.length < (diagStage (s + 1)).cutoff → A z = (diagStage (s + 1)).oracle z) →
      (enumDiagSpec s).M.eval (npLangOf A (enumDiagSpec s).V (enumDiagSpec s).wb) x ≠
        blockParityLang A (enumDiagSpec s).m x :=
  (Classical.choose_spec
    (diag_step_exists (diagStage s) (diagStage_valid s) (enumDiagSpec s))).2.2.2 hm hq

/-- The unconditional limit oracle `beigelDiagOracle` simultaneously separating every level
of `BH`, `P^{NP_{||}[m]}`, and `P^{NP[k]}`. -/
noncomputable def beigelDiagOracle : Oracle :=
  fun z => (diagStage (z.length + 1)).oracle z

/-- `beigelDiagOracle` agrees with `(diagStage s).oracle` on every word below `(diagStage s).cutoff`. -/
theorem beigelDiagOracle_agree (s : Nat) (z : Word) (hz : z.length < (diagStage s).cutoff) :
    beigelDiagOracle z = (diagStage s).oracle z := by
  unfold beigelDiagOracle
  by_cases hle : s ≤ z.length + 1
  · exact diagStage_agree_le hle z hz
  · have hlt : z.length + 1 ≤ s := by omega
    have hz' : z.length < (diagStage (z.length + 1)).cutoff :=
      lt_of_lt_of_le (Nat.lt_succ_self z.length) (le_diagStage_cutoff (z.length + 1))
    exact (diagStage_agree_le hlt z hz').symm

/-- **Core Separation Lemma (`blockParityLang_not_inPParallelNP`):**
For every `m ≥ 1`, `blockParityLang beigelDiagOracle m ∉ P^{NP^{beigelDiagOracle}_{||}[m]}`. -/
theorem blockParityLang_not_inPParallelNP {m : Nat} (hm : 1 ≤ m) :
    ¬ InPParallelNP beigelDiagOracle m (blockParityLang beigelDiagOracle m) := by
  rintro ⟨O, M, ⟨V, wb, hV⟩, hqle, hM⟩
  obtain ⟨s, hs⟩ := enumDiagSpec_surjective ⟨m, M, V, wb⟩
  have hO_eq : O = npLangOf beigelDiagOracle V wb := by
    funext w
    apply Bool.eq_iff_iff.mpr
    rw [hV w, npLangOf_eq_true_iff]
  obtain ⟨x, hx⟩ := diagStage_kills s (by rw [hs]; exact hm) (by rw [hs]; exact hqle)
  have hdisagree := hx beigelDiagOracle (beigelDiagOracle_agree (s + 1))
  rw [hs] at hdisagree
  rw [← hO_eq, hM x] at hdisagree
  exact hdisagree rfl

/-- **Flagship Simultaneous Relativized Hierarchy Separation
(`beigel91_simultaneous_relativized_hierarchy_separation`):**
There exists a single oracle `A` (namely `beigelDiagOracle`) simultaneously separating:
1. every level of the Boolean hierarchy (`∀ m ≥ 1, BH_m(NP^A) ⊊ BH_{m + 1}(NP^A)`),
2. every level of the parallel-query hierarchy
   (`∀ m ≥ 1, P^{NP^A_{||}[m]} ⊊ P^{NP^A_{||}[m + 1]}`), and
3. every level of the adaptive-query hierarchy
   (`∀ k ≥ 1, P^{NP^A[k]} ⊊ P^{NP^A[k + 1]}`). -/
theorem beigel91_simultaneous_relativized_hierarchy_separation :
    ∃ A : Oracle,
      (∀ m ≥ 1, ∃ L : Lang, InBH A (m + 1) L ∧ ¬ InBH A m L) ∧
      (∀ m ≥ 1, ∃ L : Lang, InPParallelNP A (m + 1) L ∧ ¬ InPParallelNP A m L) ∧
      (∀ k ≥ 1, ∃ L : Lang, InPAdaptiveNP A (k + 1) L ∧ ¬ InPAdaptiveNP A k L) := by
  refine ⟨beigelDiagOracle, ?_, ?_, ?_⟩
  · intro m hm
    refine ⟨blockParityLang beigelDiagOracle m, blockParityLang_inBH beigelDiagOracle m, fun h => ?_⟩
    exact blockParityLang_not_inPParallelNP hm (beigel91_bh_subset_parallel h)
  · intro m hm
    exact ⟨blockParityLang beigelDiagOracle m,
      beigel91_bh_subset_parallel (blockParityLang_inBH beigelDiagOracle m),
      blockParityLang_not_inPParallelNP hm⟩
  · intro k hk
    let m := 2 ^ k - 1
    have h2k_ge2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hm1 : 1 ≤ m := by omega
    have hm_succ : m + 1 = 2 ^ k := by omega
    have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      omega
    refine ⟨blockParityLang beigelDiagOracle m, ?_, ?_⟩
    · have hbh : InBH beigelDiagOracle (2 ^ k) (blockParityLang beigelDiagOracle m) :=
        hm_succ ▸ blockParityLang_inBH beigelDiagOracle m
      exact (beigel91_bh_interleaving beigelDiagOracle (k + 1) _).1 (inBH_mono h2k_le hbh)
    · intro hadapt
      have hpar := (beigel91_adaptive_iff_parallel_all_k beigelDiagOracle k _).mp hadapt
      exact blockParityLang_not_inPParallelNP hm1 hpar

/-- **Relativized Strict Adaptive-Query Hierarchy (`beigel91_exists_oracle_strict_query_hierarchy`):**
`∃ A, ∀ k ≥ 1, P^{NP^A[k]} ⊊ P^{NP^A[k + 1]}`. -/
theorem beigel91_exists_oracle_strict_query_hierarchy :
    ∃ A : Oracle, ∀ k ≥ 1, ∃ L : Lang, InPAdaptiveNP A (k + 1) L ∧ ¬ InPAdaptiveNP A k L :=
  let ⟨A, _, _, h⟩ := beigel91_simultaneous_relativized_hierarchy_separation
  ⟨A, h⟩

/-- **Relativized Strict Boolean Hierarchy (`beigel91_exists_oracle_strict_bh_hierarchy`):**
`∃ A, ∀ m ≥ 1, BH_m(NP^A) ⊊ BH_{m + 1}(NP^A)`. -/
theorem beigel91_exists_oracle_strict_bh_hierarchy :
    ∃ A : Oracle, ∀ m ≥ 1, ∃ L : Lang, InBH A (m + 1) L ∧ ¬ InBH A m L :=
  let ⟨A, h, _, _⟩ := beigel91_simultaneous_relativized_hierarchy_separation
  ⟨A, h⟩

/-! ## Section 4: Combinatorial `2^k - 1` vs. `2^k` Sharpness -/

/-- Parity truth table on `{0, 1}^m`: `true` iff `vecWeight v` is odd. -/
def parityVec (m : Nat) (v : BinVec m) : Bool := (vecWeight v % 2 == 1)

/-- Prefix vector `prefixVec m j : BinVec m` having `true` in positions `< j` and `false` elsewhere. -/
def prefixVec (m j : Nat) : BinVec m := fun i => decide (i.val < j)

/-- Exact Hamming weight of `prefixVec m j` for `j ≤ m`. -/
theorem vecWeight_prefixVec (m j : Nat) (hj : j ≤ m) : vecWeight (prefixVec m j) = j := by
  unfold vecWeight prefixVec
  have hsub : (Finset.univ.filter fun i : Fin m => decide (i.val < j) = true) =
      (Finset.range j).attach.image fun x => (⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.property) hj⟩ : Fin m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hi; exact ⟨i.val, hi, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha
  rw [hsub, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Subtype.ext (congrArg Fin.val h)

/-- **Exact Parity Sharpness (`beigel91_parity_maxChainAlt_eq`):**
On `{0, 1}^m`, `parityVec m` attains maximum chain alternation `m` at `1^m` (and exact
alternation `j` at `prefixVec m j` for every `0 ≤ j ≤ m`). -/
theorem beigel91_parity_maxChainAlt_eq (m : Nat) :
    maxChainAlt (parityVec m) (fun _ => true) = m := by
  apply Nat.le_antisymm (maxChainAlt_le _ _)
  rw [le_maxChainAlt_iff_hasAltChain]
  refine ⟨fun j => prefixVec m j.val, ?_, fun _ _ => rfl, fun j => ?_⟩
  · funext i; simp [prefixVec, zeroVec]
  · refine ⟨⟨fun i hi => by
      simp only [prefixVec, Fin.val_castSucc, Fin.val_succ, decide_eq_true_eq] at hi ⊢
      omega, fun heq => ?_⟩, ?_⟩
    · have hj := congrFun heq ⟨j.val, j.isLt⟩
      simp [prefixVec] at hj
    · unfold parityVec
      dsimp only [Fin.val_castSucc, Fin.val_succ]
      rw [vecWeight_prefixVec m j.val (Nat.le_of_lt j.isLt),
        vecWeight_prefixVec m (j.val + 1) j.isLt]
      rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1
      · simp [Nat.add_mod, h0]
      · simp [Nat.add_mod, h1]

/-- **Sharp `2^k - 1` vs. `2^k` Threshold (`beigel91_parity_maxChainAlt_sharp`):**
For every `k : Nat`, the parity function on `2 ^ k` Boolean variables attains
`maxChainAlt = 2 ^ k > 2 ^ k - 1`, taking `2 ^ k + 1` distinct alternation values
`{0, 1, …, 2 ^ k}` — strictly exceeding the `2 ^ k` possible outcomes of `k` adaptive bits. -/
theorem beigel91_parity_maxChainAlt_sharp (k : Nat) :
    maxChainAlt (parityVec (2 ^ k)) (fun _ => true) = 2 ^ k ∧
    2 ^ k - 1 < maxChainAlt (parityVec (2 ^ k)) (fun _ => true) ∧
    ∀ r ≤ 2 ^ k, ∃ v : BinVec (2 ^ k), maxChainAlt (parityVec (2 ^ k)) v = r := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have htop := beigel91_parity_maxChainAlt_eq (2 ^ k)
  refine ⟨htop, by omega, fun r hr => ⟨prefixVec (2 ^ k) r, ?_⟩⟩
  apply Nat.le_antisymm
  · exact le_trans (maxChainAlt_le_weight _ _) (le_of_eq (vecWeight_prefixVec (2 ^ k) r hr))
  · rw [le_maxChainAlt_iff_hasAltChain]
    refine ⟨fun j => prefixVec (2 ^ k) j.val, by funext i; simp [prefixVec, zeroVec],
      fun i hi => by simp only [prefixVec, Fin.val_last, decide_eq_true_eq] at hi ⊢; exact hi,
      fun j => ?_⟩
    refine ⟨⟨fun i hi => by
      simp only [prefixVec, Fin.val_castSucc, Fin.val_succ, decide_eq_true_eq] at hi ⊢
      omega, fun heq => ?_⟩, ?_⟩
    · have hj := congrFun heq ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
      simp [prefixVec] at hj
    · unfold parityVec
      dsimp only [Fin.val_castSucc, Fin.val_succ]
      rw [vecWeight_prefixVec (2 ^ k) j.val (le_trans (Nat.le_of_lt j.isLt) hr),
        vecWeight_prefixVec (2 ^ k) (j.val + 1) (le_trans j.isLt hr)]
      rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1
      · simp [Nat.add_mod, h0]
      · simp [Nat.add_mod, h1]

/-! ## Section 5: Exhaustive Executable `decide` Witnesses (`k = 2, m = 3` and `m = 4`) -/

/-- Decodes an index `idx : Fin 8` into a 3-bit vector `Fin 3 → Bool`. -/
def fin8ToVec3 (idx : Fin 8) : BinVec 3 :=
  fun i => Nat.testBit idx.val i.val

/-- Encodes a 3-bit vector `v : BinVec 3` as an index in `Fin 8`. -/
def vec3ToNat (v : BinVec 3) : Nat :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0)

/-- Evaluates the `tt`-th truth table (`tt : Fin 256`, covering all `2 ^ 8 = 256` Boolean
functions on `{0, 1}^3`) at vector `v : BinVec 3`. -/
def evalTT3 (tt : Fin 256) (v : BinVec 3) : Bool :=
  Nat.testBit tt.val (vec3ToNat v)

/-- Bitwise strict cube order on `Fin 8`, verified below to agree identically with `vecLt`
on `fin8ToVec3`. -/
def cube3Lt (u v : Fin 8) : Bool :=
  ((u.val &&& v.val) == u.val) && (u.val != v.val)

/-- Verification by `decide` that `cube3Lt` agrees identically with `vecLt` on `{0, 1}^3`. -/
theorem cube3Lt_iff_vecLt :
    ∀ u v : Fin 8, cube3Lt u v = true ↔ vecLt (fin8ToVec3 u) (fin8ToVec3 v) := by
  decide

/-- Fast executable `maxChainAlt` on `{0, 1}^3` (unrolled bitwise DP over the 8 cube vertices
for instant `decide` evaluation across all `256 × 8 = 2048` instances). -/
def maxChainAlt3Aux (E : Fin 8 → Bool) : Nat → Fin 8 → Nat
  | 0, _ => 0
  | fuel + 1, idx =>
    (List.finRange 8).foldl (fun acc uIdx =>
      if cube3Lt uIdx idx then
        max acc (maxChainAlt3Aux E fuel uIdx + if E uIdx != E idx then 1 else 0)
      else acc) 0

/-- Executable `maxChainAlt3` for truth table `tt : Fin 256` at vertex `idx : Fin 8`. -/
def maxChainAlt3 (tt : Fin 256) (idx : Fin 8) : Nat :=
  maxChainAlt3Aux (fun i => Nat.testBit tt.val i.val) 3 idx

/-- Executable 2-step adaptive MSB binary search deciding `tt : Fin 256` at vertex `idx : Fin 8`
using ONLY 2 monotone threshold queries `r ≤ maxChainAlt3 tt idx`. -/
def adaptiveBinSearch2 (tt : Fin 256) (idx : Fin 8) : Bool :=
  let alt := maxChainAlt3 tt idx
  let b0 : Bool := decide (2 ≤ alt)
  let q1 : Nat := if b0 then 3 else 1
  let b1 : Bool := decide (q1 ≤ alt)
  xor (Nat.testBit tt.val 0) b1

private theorem cube3_split_all_256 (P : Fin 256 → Fin 8 → Prop)
    (h : ∀ (hi lo : Fin 16) (idx : Fin 8), P ⟨hi.val * 16 + lo.val, by omega⟩ idx) :
    ∀ (tt : Fin 256) (idx : Fin 8), P tt idx := by
  intro tt idx
  have h1 := h ⟨tt.val / 16, by omega⟩ ⟨tt.val % 16, Nat.mod_lt _ (by decide)⟩ idx
  have heq : (⟨tt.val / 16 * 16 + tt.val % 16, by omega⟩ : Fin 256) = tt :=
    Fin.ext (by dsimp only; omega)
  rwa [heq] at h1

private theorem decide_all_256_cube3_bound_split :
    ∀ (hi lo : Fin 16) (idx : Fin 8),
      maxChainAlt3 ⟨hi.val * 16 + lo.val, by omega⟩ idx ≤ 3 := by
  decide

private theorem decide_all_256_cube3_parity_split :
    ∀ (hi lo : Fin 16) (idx : Fin 8),
      xor (Nat.testBit (hi.val * 16 + lo.val) 0)
          (maxChainAlt3 ⟨hi.val * 16 + lo.val, by omega⟩ idx % 2 == 1) =
        Nat.testBit (hi.val * 16 + lo.val) idx.val := by
  decide

private theorem decide_all_256_cube3_binsearch2_split :
    ∀ (hi lo : Fin 16) (idx : Fin 8),
      adaptiveBinSearch2 ⟨hi.val * 16 + lo.val, by omega⟩ idx =
        Nat.testBit (hi.val * 16 + lo.val) idx.val := by
  decide

/-- **Exhaustive `decide` Witness 1 (`beigel91_decide_all_256_cube3_bound`):**
For EVERY one of the `256` Boolean truth tables on `{0, 1}^3` and EVERY vertex `idx ∈ {0, 1}^3`,
`maxChainAlt3 tt idx ≤ 3 = 2^2 - 1`. -/
theorem beigel91_decide_all_256_cube3_bound :
    ∀ (tt : Fin 256) (idx : Fin 8), maxChainAlt3 tt idx ≤ 3 :=
  cube3_split_all_256 _ decide_all_256_cube3_bound_split

/-- **Exhaustive `decide` Witness 2 (`beigel91_decide_all_256_cube3_parity`):**
For EVERY one of the `256` Boolean truth tables on `{0, 1}^3` and EVERY vertex `idx ∈ {0, 1}^3`,
`xor (E 0^3) (maxChainAlt3 tt idx % 2 == 1) = E idx`. -/
theorem beigel91_decide_all_256_cube3_parity :
    ∀ (tt : Fin 256) (idx : Fin 8),
      xor (Nat.testBit tt.val 0) (maxChainAlt3 tt idx % 2 == 1) = Nat.testBit tt.val idx.val :=
  cube3_split_all_256 _ decide_all_256_cube3_parity_split

/-- **Exhaustive `decide` Witness 3 (`beigel91_decide_all_256_cube3_binsearch2`):**
For EVERY one of the `256` Boolean truth tables on `{0, 1}^3` and EVERY vertex `idx ∈ {0, 1}^3`,
the 2-adaptive-query MSB binary search `adaptiveBinSearch2 tt idx` recovers `E idx` identically! -/
theorem beigel91_decide_all_256_cube3_binsearch2 :
    ∀ (tt : Fin 256) (idx : Fin 8), adaptiveBinSearch2 tt idx = Nat.testBit tt.val idx.val :=
  cube3_split_all_256 _ decide_all_256_cube3_binsearch2_split

/-- Concrete 4-bit parity cube witness showing `maxChainAlt` on `{0, 1}^4` hits `4 > 3 = 2^2 - 1`. -/
def parity4AltAtAllOnes : Nat :=
  let evalP4 : Fin 16 → Bool := fun i =>
    ((Nat.testBit i.val 0).toNat + (Nat.testBit i.val 1).toNat +
     (Nat.testBit i.val 2).toNat + (Nat.testBit i.val 3).toNat) % 2 == 1
  let le16 (u v : Fin 16) : Bool := (u.val &&& v.val) == u.val
  let rec dp : Nat → Fin 16 → Nat
    | 0, _ => 0
    | fuel + 1, idx =>
      (List.finRange 16).foldl (fun acc u =>
        if le16 u idx && (u != idx) then
          max acc (dp fuel u + if evalP4 u != evalP4 idx then 1 else 0)
        else acc) 0
  dp 4 ⟨15, by decide⟩

/-- **Executable Sharpness Witness (`beigel91_decide_parity4_exceeds_3`):**
On `{0, 1}^4` (`m = 2^2 = 4`), parity reaches alternation depth `4 > 3 = 2^2 - 1`. -/
theorem beigel91_decide_parity4_exceeds_3 : parity4AltAtAllOnes = 4 ∧ 3 < parity4AltAtAllOnes := by
  decide

end PNP.Beigel91
