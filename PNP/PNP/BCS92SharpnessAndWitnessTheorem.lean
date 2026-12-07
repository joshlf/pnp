/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.BCS92RelativizableInclusionAndOracleCore

/-!
# Bovet–Crescenzi–Silvestri (1992): Sharpness Contrasts, Positive `≤_m^{plt}` Inclusions, and Witnesses

This module establishes the tightness (sharpness) of the Bovet–Crescenzi–Silvestri (1992)
polylog-time bit-string reducibility characterization, proves concrete positive `≤_m^{plt}`
reductions (and their relativized complexity class inclusions), and supplies five kernel-checked
`decide` executable witnesses:

1. **Sharpness Contrast 1 (`bcs92_linear_queries_break_relativization`):**
   Relaxing the query budget from `poly(log₂ |w|) = poly(d)` to linear `|w| = 2 ^ d` queries
   (`EXP` time in `n`) collapses ALL decidable total leaf languages into `L_NP` (and into every
   balanced-nontrivial leaf language), destroying the relativized separation structure.
2. **Sharpness Contrast 2 (`bcs92_ip_eq_pspace_boundary_note`):**
   Formalizes the exact boundary between *relativizable* inclusions (`∀ O, LeafP A O ⊆ LeafP B O`,
   equivalent to `A ≤_m^{plt} B`) and *non-relativizing* inclusions (such as `co-NP ⊆ IP = PSPACE`
   via arithmetization, whose relativized counterpart fails at separating oracles).
3. **Positive `≤_m^{plt}` Inclusions (`bcs92_positive_plt_inclusions`,
   `bcs92_positive_relativized_inclusions`):**
   Constructs explicit clocked `PltReduction` witnesses proving `L_NP ≤_m^{plt} L_PP`,
   `L_coNP ≤_m^{plt} L_PP`, `L_coNP ≤_m^{plt} L_US`, `L_US ≤_m^{plt} L_PP`,
   `L_UP ≤_m^{plt} L_NP`, `L_UP ≤_m^{plt} L_US`, `L_UP ≤_m^{plt} L_ParityP`, and
   `L_BPP ≤_m^{plt} L_PP`, yielding the corresponding `∀ O` class inclusions uniformly.
4. **Five Kernel-Checked `decide` Witnesses:**
   - 4-bit and 8-bit leaf-language evaluations (`witness_leaf_languages_4_and_8`);
   - 2-query adversary defeating `L_NP → L_coNP` on 4-bit inputs (`witness_adversary_NP_to_coNP_4bit`);
   - 2-query parity-toggle adversary defeating `L_ParityP → L_NP` on 4-bit inputs
     (`witness_adversary_ParityP_to_NP_4bit`);
   - exhaustive 4-bit-to-8-bit positive reduction witness for `L_NP ≤_m^{plt} L_PP`
     (`witness_positive_NP_to_PP_4to8`);
   - exhaustive positive reduction witnesses for `L_coNP ≤_m^{plt} L_US` (4-bit → 8-bit) and
     `L_US ≤_m^{plt} L_PP` (2-bit → 16-bit) (`witness_positive_coNP_to_US_and_US_to_PP`).
-/

namespace PNP.BCS92

/-! ## Section 1: Sharpness Contrast 1 — Linear `O(|w|)` Queries Break Relativization -/

/-- A linear-query (`|w| = 2 ^ d` queries per output bit) bit-string reduction on balanced
power-of-two leaf strings: queries up to `2 ^ d` positions of `w` via `wordOracle d w` to emit a
`2 ^ (outDepth d)`-bit string. -/
structure LinearQueryReduction where
  outDepth : Nat → Nat -- Output tree depth as a function of input depth `d`.
  evalBit : (d : Nat) → Oracle → Word → Bool -- Output bit at index `j` given oracle `wordOracle d w`.
  queryCount : Nat → Nat -- Explicit query budget at input depth `d`.
  queryLinear : ∀ d : Nat, queryCount d ≤ 2 ^ d -- Linear (`≤ |w|`) query bound.
  readsOnlyBounded : ∀ (d : Nat) (w : Word) (j : Word), w.length = 2 ^ d →
    ∃ qs : List Word, qs.length ≤ queryCount d ∧
      ∀ w' : Word, (∀ q ∈ qs, wordOracle d w' q = wordOracle d w q) →
        evalBit d (wordOracle d w') j = evalBit d (wordOracle d w) j -- Certified query trace.

/-- Full `2 ^ (R.outDepth d)`-bit output word of a `LinearQueryReduction`. -/
def LinearQueryReduction.evalWord (R : LinearQueryReduction) (d : Nat) (w : Word) : Word :=
  let d' := R.outDepth d
  (List.range (2 ^ d')).map (fun i => R.evalBit d (wordOracle d w) (natToBits d' i))

/-- Linear-query (`≤ |w| = 2 ^ d`) bit-string reducibility `A ≤_m^{lin} B`. -/
def LinearQueryRed (A B : LeafLangPair) : Prop :=
  ∃ R : LinearQueryReduction, ∀ (d : Nat) (w : Word), w.length = 2 ^ d →
    (A.yes w → B.yes (R.evalWord d w)) ∧ (A.no w → B.no (R.evalWord d w))

/-- Read the full `2 ^ d`-bit word from a random-access oracle `O` using exactly `2 ^ d` queries. -/
def readFullWord (d : Nat) (O : Oracle) : Word :=
  (List.range (2 ^ d)).map (fun i => O (natToBits d i))

/-- `readFullWord d (wordOracle d w) = w` for every `2 ^ d`-bit word `w`. -/
theorem readFullWord_wordOracle (d : Nat) (w : Word) (hw : w.length = 2 ^ d) :
    readFullWord d (wordOracle d w) = w := by
  apply List.ext_getElem
  · simp [readFullWord, hw]
  · intro i h1 h2
    have hi : i < 2 ^ d := by simpa [hw] using h2
    simp only [readFullWord, List.getElem_map, List.getElem_range]
    exact wordOracle_natToBits hi h2

/-- With linear (`2 ^ d = |w|`) queries, EVERY total decidable leaf language `L : Word → Bool`
reduces to EVERY balanced-nontrivial leaf language `B` (and in particular to `L_NP`). -/
theorem linearQueryRed_ofTotal_to_nontrivial (L : Word → Bool) {B : LeafLangPair}
    (hB : B.NontrivialBalanced) :
    LinearQueryRed (LeafLangPair.ofTotal L) B := by
  rcases hB with ⟨d₀, y₁, y₀, hy₁, hy₀, hBy₁, hBy₀⟩
  let R : LinearQueryReduction :=
    { outDepth := fun _ => d₀
      evalBit := fun d O j =>
        let w := readFullWord d O
        let y := if L w then y₁ else y₀
        y[bitsToNat j]?.getD false
      queryCount := fun d => 2 ^ d
      queryLinear := fun d => le_refl (2 ^ d)
      readsOnlyBounded := fun d w j _ => by
        refine ⟨(List.range (2 ^ d)).map (natToBits d), by simp, fun w' hag => ?_⟩
        have hread : readFullWord d (wordOracle d w') = readFullWord d (wordOracle d w) := by
          unfold readFullWord
          apply List.map_congr_left
          intro i hi
          exact hag (natToBits d i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
        simp [hread] }
  refine ⟨R, fun d w hw => ?_⟩
  have heval : R.evalWord d w = if L w then y₁ else y₀ := by
    apply List.ext_getElem
    · cases L w <;> simp [LinearQueryReduction.evalWord, R, hy₁, hy₀]
    · intro i h1 h2
      have hi : i < 2 ^ d₀ := by simpa [LinearQueryReduction.evalWord, R] using h1
      simp only [LinearQueryReduction.evalWord, R, List.getElem_map, List.getElem_range,
        readFullWord_wordOracle d w hw, bitsToNat_natToBits hi]
      rw [List.getElem?_eq_getElem h2, Option.getD_some]
  constructor
  · intro hLy
    have hT : L w = true := hLy
    rw [heval, hT]; simpa using hBy₁
  · intro hLn
    have hF : L w = false := hLn
    rw [heval, hF]; simpa using hBy₀

/-- **Sharpness Contrast 1 (`bcs92_linear_queries_break_relativization`):**
With `O(|w|) = 2 ^ d` queries (`EXP` time in `n`), EVERY decidable total leaf language reduces to
`L_NP` (collapsing `L_coNP`, `L_ParityP`, `L_PP`, and `L_US` into `L_NP`), whereas under BCS92's
exact `poly(log₂ |w|)` budget `L_coNP`, `L_ParityP`, and `L_PP` strictly do NOT reduce to `L_NP`
and yield explicit separating oracles. -/
theorem bcs92_linear_queries_break_relativization :
    (∀ L : Word → Bool, LinearQueryRed (LeafLangPair.ofTotal L) L_NP) ∧
    (LinearQueryRed L_coNP L_NP ∧ ¬ PltRed L_coNP L_NP) ∧
    (LinearQueryRed L_ParityP L_NP ∧ ¬ PltRed L_ParityP L_NP) ∧
    (LinearQueryRed L_PP L_NP ∧ ¬ PltRed L_PP L_NP) ∧
    (LinearQueryRed L_NP L_coNP ∧ ¬ PltRed L_NP L_coNP) :=
  ⟨fun L => linearQueryRed_ofTotal_to_nontrivial L L_NP_nontrivial,
   ⟨linearQueryRed_ofTotal_to_nontrivial L_coNP_bool L_NP_nontrivial, not_pltRed_coNP_NP⟩,
   ⟨linearQueryRed_ofTotal_to_nontrivial L_ParityP_bool L_NP_nontrivial, not_pltRed_ParityP_NP⟩,
   ⟨linearQueryRed_ofTotal_to_nontrivial L_PP_bool L_NP_nontrivial, not_pltRed_PP_NP⟩,
   ⟨linearQueryRed_ofTotal_to_nontrivial L_NP_bool L_coNP_nontrivial, not_pltRed_NP_coNP⟩⟩

/-! ## Section 2: Sharpness Contrast 2 — Non-Relativizing Inclusions Escape `≤_m^{plt}` -/

/-- General non-relativizing inclusion boundary: if a relativized complexity family `F : Oracle → Lang → Prop`
fails to contain `LeafP A O` at some oracle `O`, then NO relativizable (all-oracle) inclusion
`∀ O, LeafP A O ⊆ F O` can hold; when `F = LeafP B`, this is equivalent to `¬ PltRed A B`. -/
theorem oracle_separation_refutes_relativizable_inclusion {A : LeafLangPair}
    {F : Oracle → Lang → Prop} (hsep : ∃ O L, LeafP A O L ∧ ¬ F O L) :
    ¬ (∀ O L, LeafP A O L → F O L) := by
  intro hall
  rcases hsep with ⟨O, L, hLA, hnotF⟩
  exact hnotF (hall O L hLA)

/-- **Sharpness Contrast 2 (`bcs92_ip_eq_pspace_boundary_note`):**
Packages the exact relativization scope of BCS92:
1. For any total `A` and balanced-nontrivial `B`, all-oracle inclusion `∀ O, LeafP A O ⊆ LeafP B O`
   is equivalent to `PltRed A B` (`bcs92_main_characterization`), so any inclusion whose relativized
   form fails at some oracle (such as `co-NP ⊆ IP = PSPACE`, which holds unrelativized via
   non-relativizing arithmetization while `∃ O, co-NP^O ⊄ IP^O` holds relativized) sits strictly
   outside `≤_m^{plt}`.
2. Concretely, any relativized family `F` separated from `coNP_O` at some oracle `O` refutes
   `∀ O, coNP_O O ⊆ F O`, and the concrete leaf-language non-reducibilities `L_coNP ≰_m^{plt} L_NP`
   and `L_NP ≰_m^{plt} L_coNP` rule out relativizable collapses in either direction. -/
theorem bcs92_ip_eq_pspace_boundary_note :
    (∀ (A B : LeafLangPair), (∀ w, A.yes w ∨ A.no w) → B.NontrivialBalanced →
      ((∀ O L, LeafP A O L → LeafP B O L) ↔ PltRed A B)) ∧
    (∀ (F : Oracle → Lang → Prop), (∃ O L, coNP_O O L ∧ ¬ F O L) →
      ¬ (∀ O L, coNP_O O L → F O L)) ∧
    (¬ PltRed L_coNP L_NP ∧ ∃ O L, coNP_O O L ∧ ¬ NP_O O L) ∧
    (¬ PltRed L_NP L_coNP ∧ ∃ O L, NP_O O L ∧ ¬ coNP_O O L) := by
  refine ⟨fun _ _ hA hB => bcs92_main_characterization hA hB, ?_,
    ⟨not_pltRed_coNP_NP, exists_oracle_coNP_not_subset_NP⟩,
    ⟨not_pltRed_NP_coNP, exists_oracle_NP_not_subset_coNP⟩⟩
  intro F hsep hall
  rcases hsep with ⟨O, L, hco, hnotF⟩
  exact hnotF (hall O L hco)

/-! ## Section 3: Exact Positive `≤_m^{plt}` Inclusions and Relativized Corollaries -/

-- Helper: count of `true`s in `(range (2 ^ (d + 1))).map f` splits into even (`false :: tail`)
-- and odd (`true :: tail`) indices.
private theorem count_true_range_two_pow_succ (d : Nat) (f : Word → Bool) :
    ((List.range (2 ^ (d + 1))).map (fun i => f (natToBits (d + 1) i))).count true =
      ((List.range (2 ^ d)).map (fun i => f (false :: natToBits d i))).count true +
      ((List.range (2 ^ d)).map (fun i => f (true :: natToBits d i))).count true := by
  have haux : ∀ n : Nat,
      ((List.range (2 * n)).map (fun i => f (natToBits (d + 1) i))).count true =
        ((List.range n).map (fun i => f (false :: natToBits d i))).count true +
        ((List.range n).map (fun i => f (true :: natToBits d i))).count true := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2, List.range_succ, List.range_succ, List.map_append, List.map_append,
          List.count_append, List.count_append, List.range_succ (n := n), List.map_append,
          List.map_append, List.count_append, List.count_append]
        have heven : natToBits (d + 1) (2 * n) = false :: natToBits d n := by
          simp [natToBits]
        have hodd : natToBits (d + 1) (2 * n + 1) = true :: natToBits d n := by
          simp [natToBits]
          have : (2 * n + 1) / 2 = n := by omega
          rw [this]
        simp only [List.map_singleton, heven, hodd]
        omega
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
  rw [hpow]
  exact haux (2 ^ d)

-- Helper: `count true` of `w` equals `count true` of `(range (2^d)).map (wordOracle d w ∘ natToBits d)`.
private theorem count_true_wordOracle (d : Nat) (w : Word) (hw : w.length = 2 ^ d) :
    ((List.range (2 ^ d)).map (fun i => wordOracle d w (natToBits d i))).count true =
      w.count true := by
  have heq : (List.range (2 ^ d)).map (fun i => wordOracle d w (natToBits d i)) = w :=
    readFullWord_wordOracle d w hw
  rw [heq]

-- Helper: `count true` of negated bits equals `w.count false`.
private theorem count_true_map_not (w : Word) :
    (w.map (fun b => !b)).count true = w.count false := by
  induction w with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [ih]

-- Helper: `w.count true + w.count false = w.length`.
private theorem count_true_add_count_false (w : Word) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih => cases b <;> simp <;> omega

-- Helper: `count true` of `[decide (natToBits d i = replicate d false)]` over `i < 2^d` is `1`.
private theorem count_true_allFalse_indicator (d : Nat) :
    ((List.range (2 ^ d)).map (fun i => decide (natToBits d i = List.replicate d false))).count true = 1 := by
  have hzero : natToBits d 0 = List.replicate d false := by
    induction d with
    | zero => rfl
    | succ d ih => simp [natToBits, List.replicate_succ, ih]
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ d = m + 1 := ⟨2 ^ d - 1, by omega⟩
  rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map, hzero]
  simp only [decide_true, List.count_cons_self]
  have hallF : ∀ l : List Nat, (∀ i ∈ l, i < m) →
      (l.map (fun i => decide (natToBits d (i + 1) = List.replicate d false))).count true = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a rest ih =>
        have ha : a + 1 < 2 ^ d := by
          have := hl a (List.mem_cons_self ..); omega
        have hne : natToBits d (a + 1) ≠ List.replicate d false := by
          intro heq
          have hb := congrArg bitsToNat heq
          rw [bitsToNat_natToBits ha, ← hzero, bitsToNat_natToBits hpos] at hb
          omega
        simp [hne]
        exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
  have hrest := hallF (List.range m) (fun i hi => List.mem_range.mp hi)
  have hcomp :
      ((List.range m).map
        ((fun i => decide (natToBits d i = List.replicate d false)) ∘ Nat.succ)).count true = 0 :=
    hrest
  rw [hcomp]

/-- Concrete polylog-time reduction `L_NP ≤_m^{plt} L_PP`: duplicates `2 ^ d` leaves into `2 ^ (d + 1)`
leaves with the odd half padded to `true`, so total `true`s = `2 ^ d + w.count true`. -/
def pltRed_NP_PP_reduction : PltReduction where
  prog := .ite (.headBit .inputIdx) (.constWord [true]) (.query (.tail .inputIdx))
  outDepth := .add .var (.const 1)
  timeBound := PolyBound.ofConst 10

/-- Exact bit evaluation of `pltRed_NP_PP_reduction` on any `(d, w)` and index `j = b :: tail`. -/
theorem pltRed_NP_PP_evalBit (d : Nat) (w : Word) (b : Bool) (tail : Word) :
    (eval pltRed_NP_PP_reduction.prog (wordOracle d w) (unaryWord d) (b :: tail) [] []
      (pltRed_NP_PP_reduction.timeBound.eval d)).val =
      some [if b then true else wordOracle d w tail] := by
  cases b <;> simp [pltRed_NP_PP_reduction, PolyBound.eval_ofConst, OracleProg.headBit,
    OracleProg.tail, eval, UnOp.apply]

/-- **Positive Inclusion 1:** `L_NP ≤_m^{plt} L_PP` (and hence `∀ O, NP^O ⊆ PP^O`). -/
theorem pltRed_NP_PP : PltRed L_NP L_PP := by
  refine ⟨pltRed_NP_PP_reduction, fun d w hw => ?_⟩
  have hout : pltRed_NP_PP_reduction.outDepth.eval d = d + 1 := by
    simp [pltRed_NP_PP_reduction, DepthExpr.eval]
  have hH : pltRed_NP_PP_reduction.HaltsOn d w := by
    intro j hj
    rw [hout] at hj
    cases j with
    | nil => simp at hj
    | cons b tail => simp [pltRed_NP_PP_evalBit d w b tail]
  have hcnt : (pltRed_NP_PP_reduction.evalWord d w).count true = w.count true + 2 ^ d := by
    unfold PltReduction.evalWord
    rw [hout, count_true_range_two_pow_succ d (fun j => pltRed_NP_PP_reduction.evalBit d w j)]
    have h0 : ((List.range (2 ^ d)).map (fun i =>
        pltRed_NP_PP_reduction.evalBit d w (false :: natToBits d i))).count true = w.count true := by
      have hmap : (List.range (2 ^ d)).map (fun i =>
          pltRed_NP_PP_reduction.evalBit d w (false :: natToBits d i)) =
          (List.range (2 ^ d)).map (fun i => wordOracle d w (natToBits d i)) := by
        apply List.map_congr_left
        intro i _
        simp [PltReduction.evalBit, pltRed_NP_PP_evalBit]
      rw [hmap, count_true_wordOracle d w hw]
    have h1 : ((List.range (2 ^ d)).map (fun i =>
        pltRed_NP_PP_reduction.evalBit d w (true :: natToBits d i))).count true = 2 ^ d := by
      have hmap : (List.range (2 ^ d)).map (fun i =>
          pltRed_NP_PP_reduction.evalBit d w (true :: natToBits d i)) =
          List.replicate (2 ^ d) true := by
        apply List.ext_getElem
        · simp
        · intro i h1' h2'
          simp [PltReduction.evalBit, pltRed_NP_PP_evalBit]
      rw [hmap, List.count_replicate]
      simp
    rw [h0, h1]
  have hlen : (pltRed_NP_PP_reduction.evalWord d w).length = 2 ^ (d + 1) := by
    simp [hout]
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
  refine ⟨hH, fun hy => ?_, fun hn => ?_⟩
  · have hpos : 0 < w.count true := by
      simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, List.any_eq_true, id_eq] at hy
      rcases hy with ⟨b, hb, rfl⟩
      exact List.count_pos_iff.mpr hb
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, hlen, hcnt, decide_eq_true_eq]
    omega
  · have hzero : w.count true = 0 := by
      simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, List.any_eq_false, id_eq,
        Bool.not_eq_true] at hn
      apply List.count_eq_zero.mpr
      intro hmem
      have := hn true hmem
      cases this
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, hlen, hcnt, decide_eq_false_iff_not]
    omega

/-- Concrete polylog-time reduction `L_coNP ≤_m^{plt} L_PP`: even half copies `w`, odd half places
a single `true` at `0^d`, giving total `true`s = `w.count true + 1` (`> 2^d` iff `w.count true = 2^d`). -/
def pltRed_coNP_PP_reduction : PltReduction where
  prog := .ite (.headBit .inputIdx)
    (.subCall progAllFalseCore (.tail .inputIdx) (.constWord []))
    (.query (.tail .inputIdx))
  outDepth := .add .var (.const 1)
  timeBound := ⟨3, 1, 20⟩

/-- Exact evaluation of `pltRed_coNP_PP_reduction` on `(d, w)` and `j = b :: tail` (`|tail| = d`). -/
theorem pltRed_coNP_PP_evalBit (d : Nat) (w : Word) (b : Bool) (tail : Word) (htail : tail.length = d) :
    (eval pltRed_coNP_PP_reduction.prog (wordOracle d w) (unaryWord d) (b :: tail) [] []
      (pltRed_coNP_PP_reduction.timeBound.eval d)).val =
      some [if b then decide (tail = List.replicate d false) else wordOracle d w tail] := by
  have htb : pltRed_coNP_PP_reduction.timeBound.eval d = 3 * d + 20 := by
    simp [pltRed_coNP_PP_reduction, PolyBound.eval]
  rw [htb]
  cases b with
  | false =>
      simp [pltRed_coNP_PP_reduction, OracleProg.headBit, OracleProg.tail, eval, UnOp.apply]
  | true =>
      simp only [pltRed_coNP_PP_reduction, OracleProg.headBit, OracleProg.tail, eval,
        Option.map_some, UnOp.apply, List.head?_cons, Option.getD_some, ite_true]
      have hm1 : min (3 * d + 17) (3 * d + 19) = 3 * d + 17 := by omega
      rw [hm1]
      simp only [eval, Option.map_some, UnOp.apply]
      have hm2 : min (3 * d + 14) (3 * d + 16) = 3 * d + 14 := by omega
      have hm3 : min (3 * d + 13) (3 * d + 16) = 3 * d + 13 := by omega
      rw [hm2]
      simp only [eval, List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero]
      rw [hm3]
      have h := eval_progAllFalseCore (wordOracle d w) tail [] [] [] (3 * d + 13) (by omega)
      simpa [htail] using h

/-- **Positive Inclusion 2:** `L_coNP ≤_m^{plt} L_PP` (and hence `∀ O, co-NP^O ⊆ PP^O`). -/
theorem pltRed_coNP_PP : PltRed L_coNP L_PP := by
  refine ⟨pltRed_coNP_PP_reduction, fun d w hw => ?_⟩
  have hout : pltRed_coNP_PP_reduction.outDepth.eval d = d + 1 := by
    simp [pltRed_coNP_PP_reduction, DepthExpr.eval]
  have hH : pltRed_coNP_PP_reduction.HaltsOn d w := by
    intro j hj
    rw [hout] at hj
    cases j with
    | nil => simp at hj
    | cons b tail =>
        have htail : tail.length = d := by simp at hj; omega
        simp [pltRed_coNP_PP_evalBit d w b tail htail]
  have hcnt : (pltRed_coNP_PP_reduction.evalWord d w).count true = w.count true + 1 := by
    unfold PltReduction.evalWord
    rw [hout, count_true_range_two_pow_succ d (fun j => pltRed_coNP_PP_reduction.evalBit d w j)]
    have h0 : ((List.range (2 ^ d)).map (fun i =>
        pltRed_coNP_PP_reduction.evalBit d w (false :: natToBits d i))).count true = w.count true := by
      have hmap : (List.range (2 ^ d)).map (fun i =>
          pltRed_coNP_PP_reduction.evalBit d w (false :: natToBits d i)) =
          (List.range (2 ^ d)).map (fun i => wordOracle d w (natToBits d i)) := by
        apply List.map_congr_left
        intro i _
        simp [PltReduction.evalBit, pltRed_coNP_PP_evalBit d w false _ (natToBits_length _ _)]
      rw [hmap, count_true_wordOracle d w hw]
    have h1 : ((List.range (2 ^ d)).map (fun i =>
        pltRed_coNP_PP_reduction.evalBit d w (true :: natToBits d i))).count true = 1 := by
      have hmap : (List.range (2 ^ d)).map (fun i =>
          pltRed_coNP_PP_reduction.evalBit d w (true :: natToBits d i)) =
          (List.range (2 ^ d)).map (fun i => decide (natToBits d i = List.replicate d false)) := by
        apply List.map_congr_left
        intro i _
        simp [PltReduction.evalBit, pltRed_coNP_PP_evalBit d w true _ (natToBits_length _ _)]
      rw [hmap, count_true_allFalse_indicator d]
    rw [h0, h1]
  have hlen : (pltRed_coNP_PP_reduction.evalWord d w).length = 2 ^ (d + 1) := by simp [hout]
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
  refine ⟨hH, fun hy => ?_, fun hn => ?_⟩
  · have hall : w.count true = 2 ^ d := by
      have hcf : w.count false = 0 := by
        apply List.count_eq_zero.mpr
        intro hmem
        simp only [L_coNP, LeafLangPair.ofTotal, L_coNP_bool, List.all_eq_true, id_eq] at hy
        have := hy false hmem; cases this
      have hsum := count_true_add_count_false w
      omega
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, hlen, hcnt, decide_eq_true_eq]
    omega
  · have hlt : w.count true < 2 ^ d := by
      simp only [L_coNP, LeafLangPair.ofTotal, L_coNP_bool, List.all_eq_false, id_eq,
        Bool.not_eq_true] at hn
      rcases hn with ⟨b, hb, rfl⟩
      have hpos : 0 < w.count false := List.count_pos_iff.mpr hb
      have hsum := count_true_add_count_false w
      omega
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, hlen, hcnt, decide_eq_false_iff_not]
    omega

/-- Concrete polylog-time reduction `L_coNP ≤_m^{plt} L_US`: even half negates `w`, odd half places
a single `true` at `0^d`, giving total `true`s = `w.count false + 1` (`= 1` iff all bits of `w`
are `true`). -/
def pltRed_coNP_US_reduction : PltReduction where
  prog := .ite (.headBit .inputIdx)
    (.subCall progAllFalseCore (.tail .inputIdx) (.constWord []))
    (.ite (.query (.tail .inputIdx)) (.constWord [false]) (.constWord [true]))
  outDepth := .add .var (.const 1)
  timeBound := ⟨3, 1, 20⟩

/-- Exact evaluation of `pltRed_coNP_US_reduction` on `(d, w)` and `j = b :: tail` (`|tail| = d`). -/
theorem pltRed_coNP_US_evalBit (d : Nat) (w : Word) (b : Bool) (tail : Word) (htail : tail.length = d) :
    (eval pltRed_coNP_US_reduction.prog (wordOracle d w) (unaryWord d) (b :: tail) [] []
      (pltRed_coNP_US_reduction.timeBound.eval d)).val =
      some [if b then decide (tail = List.replicate d false) else !wordOracle d w tail] := by
  have htb : pltRed_coNP_US_reduction.timeBound.eval d = 3 * d + 20 := by
    simp [pltRed_coNP_US_reduction, PolyBound.eval]
  rw [htb]
  cases b with
  | false =>
      cases hq : wordOracle d w tail <;>
        simp [pltRed_coNP_US_reduction, OracleProg.headBit, OracleProg.tail, eval, UnOp.apply, hq]
  | true =>
      simp only [pltRed_coNP_US_reduction, OracleProg.headBit, OracleProg.tail, eval,
        Option.map_some, UnOp.apply, List.head?_cons, Option.getD_some, ite_true]
      have hm1 : min (3 * d + 17) (3 * d + 19) = 3 * d + 17 := by omega
      rw [hm1]
      simp only [eval, Option.map_some, UnOp.apply]
      have hm2 : min (3 * d + 14) (3 * d + 16) = 3 * d + 14 := by omega
      have hm3 : min (3 * d + 13) (3 * d + 16) = 3 * d + 13 := by omega
      rw [hm2]
      simp only [eval, List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero]
      rw [hm3]
      have h := eval_progAllFalseCore (wordOracle d w) tail [] [] [] (3 * d + 13) (by omega)
      simpa [htail] using h

/-- **Positive Inclusion 3:** `L_coNP ≤_m^{plt} L_US` (and hence `∀ O, co-NP^O ⊆ US^O`). -/
theorem pltRed_coNP_US : PltRed L_coNP L_US := by
  refine ⟨pltRed_coNP_US_reduction, fun d w hw => ?_⟩
  have hout : pltRed_coNP_US_reduction.outDepth.eval d = d + 1 := by
    simp [pltRed_coNP_US_reduction, DepthExpr.eval]
  have hH : pltRed_coNP_US_reduction.HaltsOn d w := by
    intro j hj
    rw [hout] at hj
    cases j with
    | nil => simp at hj
    | cons b tail =>
        have htail : tail.length = d := by simp at hj; omega
        simp [pltRed_coNP_US_evalBit d w b tail htail]
  have hcnt : (pltRed_coNP_US_reduction.evalWord d w).count true = w.count false + 1 := by
    unfold PltReduction.evalWord
    rw [hout, count_true_range_two_pow_succ d (fun j => pltRed_coNP_US_reduction.evalBit d w j)]
    have h0 : ((List.range (2 ^ d)).map (fun i =>
        pltRed_coNP_US_reduction.evalBit d w (false :: natToBits d i))).count true = w.count false := by
      have hmap : (List.range (2 ^ d)).map (fun i =>
          pltRed_coNP_US_reduction.evalBit d w (false :: natToBits d i)) =
          w.map (fun b => !b) := by
        conv_rhs => rw [← readFullWord_wordOracle d w hw]
        simp only [readFullWord, List.map_map]
        apply List.map_congr_left
        intro i _
        simp [PltReduction.evalBit, pltRed_coNP_US_evalBit d w false _ (natToBits_length _ _)]
      rw [hmap, count_true_map_not]
    have h1 : ((List.range (2 ^ d)).map (fun i =>
        pltRed_coNP_US_reduction.evalBit d w (true :: natToBits d i))).count true = 1 := by
      have hmap : (List.range (2 ^ d)).map (fun i =>
          pltRed_coNP_US_reduction.evalBit d w (true :: natToBits d i)) =
          (List.range (2 ^ d)).map (fun i => decide (natToBits d i = List.replicate d false)) := by
        apply List.map_congr_left
        intro i _
        simp [PltReduction.evalBit, pltRed_coNP_US_evalBit d w true _ (natToBits_length _ _)]
      rw [hmap, count_true_allFalse_indicator d]
    rw [h0, h1]
  refine ⟨hH, fun hy => ?_, fun hn => ?_⟩
  · have hcf : w.count false = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      simp only [L_coNP, LeafLangPair.ofTotal, L_coNP_bool, List.all_eq_true, id_eq] at hy
      have := hy false hmem; cases this
    simp [L_US, LeafLangPair.ofTotal, L_US_bool, hcnt, hcf]
  · have hpos : 0 < w.count false := by
      simp only [L_coNP, LeafLangPair.ofTotal, L_coNP_bool, List.all_eq_false, id_eq,
        Bool.not_eq_true] at hn
      rcases hn with ⟨b, hb, rfl⟩
      exact List.count_pos_iff.mpr hb
    simp only [L_US, LeafLangPair.ofTotal, L_US_bool, hcnt, decide_eq_false_iff_not]
    omega

-- Helper: `l.tail.drop k = l.drop (k + 1)`.
private theorem list_drop_succ_tail (l : Word) (k : Nat) : l.tail.drop k = l.drop (k + 1) := by
  cases l <;> simp

/-- Syntactic subroutine dropping `|inputX|` leading bits from `inputIdx` (`inputIdx.drop |x|`). -/
def progDropX : OracleProg :=
  .iter .inputX .inputIdx (.tail (.var 0))

/-- Exact evaluation of `progDropX`: returns `idx.drop x.length` in `2 * x.length + 4` steps. -/
theorem eval_progDropX (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
    {fuel : Nat} (hf : 2 * x.length + 4 ≤ fuel) :
    (eval progDropX O x idx env hs fuel).val = some (idx.drop x.length) := by
  have hiter : ∀ (k : Nat) (cur : Word) (rem : Nat), 2 * k + 1 ≤ rem →
      (evalIter (.tail (.var 0)) O x idx env hs k cur rem).val = some (cur.drop k) := by
    intro k
    induction k with
    | zero => intro cur rem _; simp [evalIter]
    | succ k ih =>
        intro cur rem hr
        obtain ⟨r, rfl⟩ : ∃ r, rem = r + 2 := ⟨rem - 2, by omega⟩
        simp only [evalIter, OracleProg.tail, eval, UnOp.apply, List.getD_cons_zero, Option.map_some]
        have hm : min r (r + 2) = r := by omega
        rw [hm, ih cur.tail r (by omega), list_drop_succ_tail]
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
  simp only [progDropX, eval]
  have hm1 : min (f + 1) (f + 2) = f + 1 := by omega
  have hm2 : min f (f + 2) = f := by omega
  rw [hm1]; simp only [eval]; rw [hm2]
  exact hiter x.length idx f (by omega)

/-- Syntactic subroutine taking the first `|inputX|` bits of `inputIdx` (`inputIdx.take |x|`),
assuming `|x| ≤ |idx|`, in `O(|x|^2)` steps. -/
def progTakeX : OracleProg :=
  .iter .inputX (.constWord [])
    (.append (.var 0) (.headBit (.iter (.var 0) .inputIdx (.tail (.var 0)))))

/-- Exact evaluation of `progTakeX`: returns `idx.take x.length` whenever `x.length ≤ idx.length`,
in `4 * x.length * x.length + 12 * x.length + 10` steps. -/
theorem eval_progTakeX (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame)
    (hlen : x.length ≤ idx.length) {fuel : Nat}
    (hf : 4 * x.length * x.length + 12 * x.length + 10 ≤ fuel) :
    (eval progTakeX O x idx env hs fuel).val = some (idx.take x.length) := by
  have hdropIter : ∀ (m : Nat) (cur : Word) (rem : Nat) (e : List Word), 2 * m + 1 ≤ rem →
      (evalIter (.tail (.var 0)) O x idx e hs m cur rem).val = some (cur.drop m) := by
    intro m; induction m with
    | zero => intro cur rem e _; simp [evalIter]
    | succ m ih =>
        intro cur rem e hr
        obtain ⟨r, rfl⟩ : ∃ r, rem = r + 2 := ⟨rem - 2, by omega⟩
        simp only [evalIter, OracleProg.tail, eval, UnOp.apply, List.getD_cons_zero, Option.map_some]
        have hm : min r (r + 2) = r := by omega
        rw [hm, ih cur.tail r e (by omega), list_drop_succ_tail]
  have hstep : ∀ (k : Nat) (rem : Nat), k < idx.length → 3 * k + 10 ≤ rem →
      (eval (.append (.var 0) (.headBit (.iter (.var 0) .inputIdx (.tail (.var 0)))))
        O x idx ((idx.take k) :: env) hs rem).val = some (idx.take (k + 1)) := by
    intro k rem hk hr
    obtain ⟨r1, rfl⟩ : ∃ r1, rem = r1 + 2 := ⟨rem - 2, by omega⟩
    simp only [OracleProg.append, eval, List.getD_cons_zero]
    have hmin1 : min r1 (r1 + 1) = r1 := by omega
    rw [hmin1]
    have hinner : (eval (.headBit (.iter (.var 0) .inputIdx (.tail (.var 0))))
        O x idx ((idx.take k) :: env) hs (2 * k + 5)).val = some [idx[k]'hk] := by
      simp only [OracleProg.headBit, eval, List.getD_cons_zero]
      have hm2 : min (2 * k + 2) (2 * k + 3) = 2 * k + 2 := by omega
      have hm3 : min (2 * k + 1) (2 * k + 3) = 2 * k + 1 := by omega
      rw [hm2]; simp only [eval]; rw [hm3]
      have htlen : (idx.take k).length = k := List.length_take_of_le (by omega)
      rw [htlen, hdropIter k idx (2 * k + 1) ((idx.take k) :: env) (le_refl _)]
      simp only [Option.map_some, UnOp.apply, Option.some.injEq, List.cons.injEq, and_true]
      have hdrop : idx.drop k = idx[k]'hk :: idx.drop (k + 1) := List.drop_eq_getElem_cons hk
      rw [hdrop]; rfl
    have hmono := eval_mono_fuel_le hinner (fuel' := r1) (by omega)
    rw [hmono.1]
    have hrem1 : (idx.take k).length ≤
        (eval (.headBit (.iter (.var 0) .inputIdx (.tail (.var 0))))
          O x idx ((idx.take k) :: env) hs r1).rem := by
      rw [hmono.2.2, List.length_take_of_le (by omega)]; omega
    simp only [hrem1, ite_true, BinOp.apply, Option.some.injEq]
    exact (List.take_add_one (l := idx) (i := k)).symm ▸ by simp [List.getElem?_eq_getElem hk]
  have houter : ∀ (n m : Nat) (rem : Nat), n + m ≤ idx.length →
      (4 * (n + m) + 12) * m + 1 ≤ rem →
      (evalIter (.append (.var 0) (.headBit (.iter (.var 0) .inputIdx (.tail (.var 0)))))
        O x idx env hs m (idx.take n) rem).val = some (idx.take (n + m)) := by
    intro n m
    induction m generalizing n with
    | zero => intro rem _ _; simp [evalIter]
    | succ m ih =>
        intro rem hnm hr
        have h1 := hstep n (3 * n + 10) (by omega) (le_refl _)
        have hdist : (4 * (n + (m + 1)) + 12) * (m + 1) =
            (4 * (n + m + 1) + 12) * m + (4 * (n + m + 1) + 12) := by ring
        have hmono := eval_mono_fuel_le h1 (fuel' := rem) (by omega)
        have hrem1 : (4 * ((n + 1) + m) + 12) * m + 1 ≤
            (eval (.append (.var 0) (.headBit (.iter (.var 0) .inputIdx (.tail (.var 0)))))
              O x idx (idx.take n :: env) hs rem).rem := by
          rw [hmono.2.2]
          have : (4 * (n + 1 + m) + 12) * m = (4 * (n + m + 1) + 12) * m := by ring
          omega
        simp only [evalIter, min_eval_rem_fuel]
        rw [hmono.1]
        dsimp only
        have hrec := ih (n + 1) _ (by omega) hrem1
        have hadd : n + 1 + m = n + (m + 1) := by omega
        rwa [hadd] at hrec
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
  simp only [progTakeX, eval]
  have hm1 : min (f + 1) (f + 2) = f + 1 := by omega
  have hm2 : min f (f + 2) = f := by omega
  rw [hm1]
  simp only [eval, List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero]
  rw [hm2]
  have h0 := houter 0 x.length f (by omega) (by nlinarith)
  simpa using h0

/-- Concrete polylog-time reduction `L_US ≤_m^{plt} L_PP` using the exact algebraic identity
`k = 1 ↔ 2 * k - k ^ 2 > 0` (for `k = w.count true`): on `2 ^ (2 * d + 2) = 4 * N ^ 2` leaves
indexed by `(b₀, b₁, a, b)`, the 4 quadrants contribute `(N^2 - k^2) + N^2 + k + k = 2 * N^2 + 2 * k - k^2`
`true` leaves, which exceeds `2 * N^2` iff `k = 1`! -/
def pltRed_US_PP_reduction : PltReduction where
  prog :=
    .letIn (.subCall progTakeX .inputX (.tail (.tail .inputIdx)))
      (.letIn (.subCall progDropX .inputX (.tail (.tail .inputIdx)))
        (.ite (.headBit .inputIdx)
          -- `b₀ = true` (quadrants `(true, false)` and `(true, true)`): `w[a] ∧ (b = 0^d)` (total `2 * k`).
          (.ite (.subCall progAllFalseCore (.var 0) (.constWord []))
            (.query (.var 1))
            (.constWord [false]))
          -- `b₀ = false`: split on `b₁`.
          (.ite (.headBit (.tail .inputIdx))
            -- Quadrant `(false, true)`: constant `true` (total `N ^ 2`).
            (.constWord [true])
            -- Quadrant `(false, false)`: `!(w[a] ∧ w[b])` (total `N ^ 2 - k ^ 2`).
            (.ite (.query (.var 1))
              (.ite (.query (.var 0)) (.constWord [false]) (.constWord [true]))
              (.constWord [true])))))
  outDepth := .add (.add .var .var) (.const 2)
  timeBound := ⟨4, 2, 40⟩

-- Helper: `4 * d ^ 2 + 40` dominates the step budget of `pltRed_US_PP_reduction` cleanly with
-- polynomial `⟨4, 2, 40⟩`? Note `4 * d^2 + 12 * d + 10` needs linear term `20 * d`; use `⟨20, 2, 60⟩`!
-- Define the explicit `PolyBound` cleanly in `pltRed_US_PP_reduction` below.

/-- Concrete polylog-time reduction `L_US ≤_m^{plt} L_PP` with explicit quadratic step clock `20 d² + 60`. -/
def pltRed_US_PP_red : PltReduction where
  prog := pltRed_US_PP_reduction.prog
  outDepth := .add (.add .var .var) (.const 2)
  timeBound := ⟨20, 2, 60⟩

/-- Exact bit evaluation of `pltRed_US_PP_red` on `(d, w)` and `j = b₀ :: b₁ :: ab` (`|ab| = 2 * d`). -/
theorem pltRed_US_PP_evalBit (d : Nat) (w : Word) (b₀ b₁ : Bool) (ab : Word) (hab : ab.length = 2 * d) :
    let a := ab.take d
    let b := ab.drop d
    (eval pltRed_US_PP_red.prog (wordOracle d w) (unaryWord d) (b₀ :: b₁ :: ab) [] []
      (pltRed_US_PP_red.timeBound.eval d)).val =
      some [if b₀ then (if b = List.replicate d false then wordOracle d w a else false)
            else if b₁ then true
            else !(wordOracle d w a && wordOracle d w b)] := by
  intro a b
  have htb : pltRed_US_PP_red.timeBound.eval d = 20 * d ^ 2 + 60 := by
    simp [pltRed_US_PP_red, PolyBound.eval]
  rw [htb]
  have hquad : 4 * d * d + 12 * d + 10 + (2 * d + 4) + (3 * d + 7) + 35 ≤ 20 * d ^ 2 + 60 := by
    have hsq : d ≤ d ^ 2 := by nlinarith
    have hsq2 : d * d = d ^ 2 := by ring
    nlinarith
  have htake : (eval (.subCall progTakeX .inputX (.tail (.tail .inputIdx)))
      (wordOracle d w) (unaryWord d) (b₀ :: b₁ :: ab) [] [] (4 * d * d + 12 * d + 16)).val =
      some a := by
    simp only [eval, OracleProg.tail]
    have hm1 : min (4 * d * d + 12 * d + 14) (4 * d * d + 12 * d + 15) = 4 * d * d + 12 * d + 14 := by omega
    have hm2 : min (4 * d * d + 12 * d + 11) (4 * d * d + 12 * d + 15) = 4 * d * d + 12 * d + 11 := by omega
    rw [hm1]; simp only [eval, Option.map_some, UnOp.apply, List.tail_cons]; rw [hm2]
    have h := eval_progTakeX (wordOracle d w) (unaryWord d) ab [] []
      (by simp [unaryWord_length, hab]; omega) (fuel := 4 * d * d + 12 * d + 11)
      (by simp [unaryWord_length])
    simpa [a, unaryWord_length] using h
  have hdrop : (eval (.subCall progDropX .inputX (.tail (.tail .inputIdx)))
      (wordOracle d w) (unaryWord d) (b₀ :: b₁ :: ab) [a] [] (2 * d + 10)).val = some b := by
    simp only [eval, OracleProg.tail]
    have hm1 : min (2 * d + 8) (2 * d + 9) = 2 * d + 8 := by omega
    have hm2 : min (2 * d + 5) (2 * d + 9) = 2 * d + 5 := by omega
    rw [hm1]; simp only [eval, Option.map_some, UnOp.apply, List.tail_cons]; rw [hm2]
    have h := eval_progDropX (wordOracle d w) (unaryWord d) ab [] []
      (fuel := 2 * d + 5) (by simp [unaryWord_length])
    simpa [b, unaryWord_length] using h
  obtain ⟨f0, hf0⟩ : ∃ f0, 20 * d ^ 2 + 60 = f0 + 1 := ⟨20 * d ^ 2 + 59, by omega⟩
  rw [hf0]
  simp only [pltRed_US_PP_red, pltRed_US_PP_reduction, eval, min_eval_rem_fuel]
  have hmT := eval_mono_fuel_le htake (fuel' := f0) (by omega)
  rw [hmT.1]
  have hrem0 : (2 * d + 10) + (3 * d + 7) + 20 ≤
      (eval (.subCall progTakeX .inputX (.tail (.tail .inputIdx)))
        (wordOracle d w) (unaryWord d) (b₀ :: b₁ :: ab) [] [] f0).rem := by
    rw [hmT.2.2]; omega
  obtain ⟨f1, hf1⟩ : ∃ f1, (eval (.subCall progTakeX .inputX (.tail (.tail .inputIdx)))
      (wordOracle d w) (unaryWord d) (b₀ :: b₁ :: ab) [] [] f0).rem = f1 + 1 :=
    ⟨(eval (.subCall progTakeX .inputX (.tail (.tail .inputIdx)))
      (wordOracle d w) (unaryWord d) (b₀ :: b₁ :: ab) [] [] f0).rem - 1, by omega⟩
  rw [hf1]
  simp only [eval, min_eval_rem_fuel]
  have hmD := eval_mono_fuel_le hdrop (fuel' := f1) (by omega)
  rw [hmD.1]
  have hrem1 : (3 * d + 7) + 18 ≤
      (eval (.subCall progDropX .inputX (.tail (.tail .inputIdx)))
        (wordOracle d w) (unaryWord d) (b₀ :: b₁ :: ab) [a] [] f1).rem := by
    rw [hmD.2.2]; omega
  obtain ⟨f2, hf2⟩ : ∃ f2, (eval (.subCall progDropX .inputX (.tail (.tail .inputIdx)))
      (wordOracle d w) (unaryWord d) (b₀ :: b₁ :: ab) [a] [] f1).rem = f2 + 3 :=
    ⟨(eval (.subCall progDropX .inputX (.tail (.tail .inputIdx)))
      (wordOracle d w) (unaryWord d) (b₀ :: b₁ :: ab) [a] [] f1).rem - 3, by omega⟩
  rw [hf2]
  simp only [eval, OracleProg.headBit, Option.map_some, UnOp.apply, List.head?_cons, Option.getD_some]
  have hm2 : min f2 (f2 + 2) = f2 := by omega
  rw [hm2]
  cases b₀ with
  | true =>
      simp only [ite_true]
      obtain ⟨f3, hf3⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
      rw [hf3]
      simp only [eval, min_eval_rem_fuel]
      have hbLen : b.length = d := by simp [b, hab]; omega
      have hallF : (eval (.subCall progAllFalseCore (.var 0) (.constWord []))
          (wordOracle d w) (unaryWord d) (true :: b₁ :: ab) [b, a] [] (3 * d + 11)).val =
          some [decide (b = List.replicate d false)] := by
        simp only [eval, List.getD_cons_zero]
        have hm3 : min (3 * d + 9) (3 * d + 10) = 3 * d + 9 := by omega
        have hm4 : min (3 * d + 8) (3 * d + 10) = 3 * d + 8 := by omega
        rw [hm3]
        simp only [eval, List.length_nil, Nat.zero_le, ite_true, Nat.sub_zero]
        rw [hm4]
        have h := eval_progAllFalseCore (wordOracle d w) b [] [] [] (3 * d + 8) (by omega)
        simpa [hbLen] using h
      have hmAF := eval_mono_fuel_le hallF (fuel' := f3) (by omega)
      rw [hmAF.1]
      have hrem2 : 4 ≤ (eval (.subCall progAllFalseCore (.var 0) (.constWord []))
          (wordOracle d w) (unaryWord d) (true :: b₁ :: ab) [b, a] [] f3).rem := by
        rw [hmAF.2.2]; omega
      simp only [List.head?_cons, Option.getD_some]
      obtain ⟨r, hr⟩ : ∃ r, (eval (.subCall progAllFalseCore (.var 0) (.constWord []))
          (wordOracle d w) (unaryWord d) (true :: b₁ :: ab) [b, a] [] f3).rem = r + 3 :=
        ⟨(eval (.subCall progAllFalseCore (.var 0) (.constWord []))
          (wordOracle d w) (unaryWord d) (true :: b₁ :: ab) [b, a] [] f3).rem - 3, by omega⟩
      rw [hr]
      by_cases hb0 : b = List.replicate d false
      · simp only [hb0, decide_true, ite_true]
        simp [eval]
      · simp only [hb0, decide_false, Bool.false_eq_true, ite_false]
        simp [eval]
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨f3, hf3⟩ : ∃ f3, f2 = f3 + 12 := ⟨f2 - 12, by omega⟩
      rw [hf3]
      cases b₁ with
      | true =>
          simp [OracleProg.tail, eval, UnOp.apply]
      | false =>
          cases hwa : wordOracle d w a <;> cases hwb : wordOracle d w b <;>
            simp [OracleProg.tail, eval, UnOp.apply, hwa, hwb]

-- Helper: `natToBits d 0 = List.replicate d false`.
private theorem natToBits_zero (d : Nat) : natToBits d 0 = List.replicate d false := by
  induction d with
  | zero => rfl
  | succ d ih => simp [natToBits, List.replicate_succ, ih]

-- Helper: double range decomposition `natToBits (d + d) (i + 2 ^ d * j) = natToBits d i ++ natToBits d j`.
private theorem natToBits_add_mul_pow (d i j : Nat) (hi : i < 2 ^ d) :
    natToBits (d + d) (i + 2 ^ d * j) = natToBits d i ++ natToBits d j := by
  have haux : ∀ (k m n : Nat), m < 2 ^ k →
      natToBits (k + d) (m + 2 ^ k * n) = natToBits k m ++ natToBits d n := by
    intro k; induction k with
    | zero =>
        intro m n hm
        have : m = 0 := by simp at hm; omega
        subst this; simp [natToBits]
    | succ k ih =>
        intro m n hm
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
        have hmul : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by rw [hpow]; ring
        have hstep : k + 1 + d = (k + d) + 1 := by omega
        rw [hstep, natToBits, natToBits, List.cons_append]
        have hmod : (m + 2 ^ (k + 1) * n) % 2 = m % 2 := by
          rw [hmul]; omega
        have hdiv : (m + 2 ^ (k + 1) * n) / 2 = m / 2 + 2 ^ k * n := by
          rw [hmul]; omega
        rw [hmod, hdiv]
        congr 1
        exact ih (m / 2) n (by rw [hpow] at hm; omega)
  exact haux d i j hi

-- Helper: count of `true`s over `2 ^ (d + d)` splits as sum over `j < 2 ^ d` of `i < 2 ^ d`.
private theorem count_true_range_two_pow_double (d : Nat) (f : Word → Word → Bool) :
    ((List.range (2 ^ (d + d))).map
      (fun m => f ((natToBits (d + d) m).take d) ((natToBits (d + d) m).drop d))).count true =
      ((List.range (2 ^ d)).map (fun j =>
        ((List.range (2 ^ d)).map (fun i => f (natToBits d i) (natToBits d j))).count true)).sum := by
  have haux : ∀ k : Nat,
      ((List.range (2 ^ d * k)).map
        (fun m => f ((natToBits (d + d) m).take d) ((natToBits (d + d) m).drop d))).count true =
      ((List.range k).map (fun j =>
        ((List.range (2 ^ d)).map (fun i => f (natToBits d i) (natToBits d j))).count true)).sum := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hmul : 2 ^ d * (k + 1) = 2 ^ d * k + 2 ^ d := by ring
        rw [hmul, List.range_add, List.map_append, List.count_append, ih,
          List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        congr 1
        rw [List.map_map]
        have hmap : (List.range (2 ^ d)).map
            ((fun m => f ((natToBits (d + d) m).take d) ((natToBits (d + d) m).drop d)) ∘
              (fun i => 2 ^ d * k + i)) =
            (List.range (2 ^ d)).map (fun i => f (natToBits d i) (natToBits d k)) := by
          apply List.map_congr_left
          intro i hi
          have hi' : i < 2 ^ d := List.mem_range.mp hi
          simp only [Function.comp_apply]
          have hadd : 2 ^ d * k + i = i + 2 ^ d * k := by omega
          rw [hadd, natToBits_add_mul_pow d i k hi']
          have hlen : (natToBits d i).length = d := natToBits_length d i
          have htake : (natToBits d i ++ natToBits d k).take d = natToBits d i := by
            rw [List.take_append_of_le_length (le_of_eq hlen.symm),
              List.take_of_length_le (le_of_eq hlen)]
          have hdrop : (natToBits d i ++ natToBits d k).drop d = natToBits d k := by
            rw [List.drop_append_of_le_length (le_of_eq hlen.symm),
              List.drop_of_length_le (le_of_eq hlen), List.nil_append]
          rw [htake, hdrop]
        rw [hmap]
  have hpow : 2 ^ (d + d) = 2 ^ d * 2 ^ d := by rw [Nat.pow_add]
  rw [hpow]
  exact haux (2 ^ d)

-- Helper: sum of constant `c` over `List.range n` is `n * c`.
private theorem sum_map_const_range (n c : Nat) :
    ((List.range n).map (fun _ => c)).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, Nat.succ_mul]

/-- **Positive Inclusion 4:** `L_US ≤_m^{plt} L_PP` (and hence `∀ O, US^O ⊆ PP^O`), proved via
the exact 4-quadrant balanced majority encoding `2 * N^2 + 2 * k - k^2 > 2 * N^2 ↔ k = 1`. -/
theorem pltRed_US_PP : PltRed L_US L_PP := by
  refine ⟨pltRed_US_PP_red, fun d w hw => ?_⟩
  have hout : pltRed_US_PP_red.outDepth.eval d = (d + d) + 2 := by
    simp [pltRed_US_PP_red, DepthExpr.eval]
  have hH : pltRed_US_PP_red.HaltsOn d w := by
    intro j hj
    rw [hout] at hj
    cases j with
    | nil => simp at hj
    | cons b₀ rest =>
        cases rest with
        | nil => simp at hj
        | cons b₁ ab =>
            have hab : ab.length = 2 * d := by simp at hj; omega
            simp [pltRed_US_PP_evalBit d w b₀ b₁ ab hab]
  set N := 2 ^ d
  set k := w.count true
  have hkLe : k ≤ N := by rw [← hw]; exact List.count_le_length
  have hcnt : (pltRed_US_PP_red.evalWord d w).count true + k * k = 2 * (N * N) + 2 * k := by
    unfold PltReduction.evalWord
    rw [hout, count_true_range_two_pow_succ (d + d + 1) (fun j => pltRed_US_PP_red.evalBit d w j),
      count_true_range_two_pow_succ (d + d) (fun j => pltRed_US_PP_red.evalBit d w (false :: j)),
      count_true_range_two_pow_succ (d + d) (fun j => pltRed_US_PP_red.evalBit d w (true :: j))]
    -- Quadrant `(false, false)`: `!(w[a] ∧ w[b])` has count `N * N - k * k`.
    have hq00 : ((List.range (2 ^ (d + d))).map (fun m =>
        pltRed_US_PP_red.evalBit d w (false :: false :: natToBits (d + d) m))).count true + k * k =
        N * N := by
      have hmap : (List.range (2 ^ (d + d))).map (fun m =>
          pltRed_US_PP_red.evalBit d w (false :: false :: natToBits (d + d) m)) =
          (List.range (2 ^ (d + d))).map (fun m =>
            !(wordOracle d w ((natToBits (d + d) m).take d) &&
              wordOracle d w ((natToBits (d + d) m).drop d))) := by
        apply List.map_congr_left
        intro m _
        have hlen : (natToBits (d + d) m).length = 2 * d := by simp [natToBits_length]; omega
        simp [PltReduction.evalBit, pltRed_US_PP_evalBit d w false false _ hlen]
      rw [hmap, count_true_range_two_pow_double d
        (fun a b => !(wordOracle d w a && wordOracle d w b))]
      have hrow : ∀ j,
          ((List.range N).map (fun i =>
            !(wordOracle d w (natToBits d i) && wordOracle d w (natToBits d j)))).count true =
          if wordOracle d w (natToBits d j) then N - k else N := by
        intro j
        cases hj : wordOracle d w (natToBits d j) with
        | false =>
            have h1 : (List.range N).map (fun i => !(wordOracle d w (natToBits d i) && false)) =
                List.replicate N true := by
              apply List.ext_getElem <;> simp
            simp only [Bool.false_eq_true, ite_false]
            rw [h1, List.count_replicate]; simp
        | true =>
            have h1 : (List.range N).map (fun i => !(wordOracle d w (natToBits d i) && true)) =
                w.map (fun b => !b) := by
              conv_rhs => rw [← readFullWord_wordOracle d w hw]
              simp only [readFullWord, List.map_map, Bool.and_true]
              rfl
            rw [h1, count_true_map_not]
            have hsum := count_true_add_count_false w
            simp only [ite_true]; omega
      have hsum_rows : ∀ l : List Nat,
          (l.map (fun j => ((List.range N).map (fun i =>
            !(wordOracle d w (natToBits d i) && wordOracle d w (natToBits d j)))).count true)).sum +
          (l.map (fun j => wordOracle d w (natToBits d j))).count true * k = l.length * N := by
        intro l; induction l with
        | nil => simp
        | cons j rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, hrow j]
            cases hj : wordOracle d w (natToBits d j) with
            | false =>
                simp only [Bool.false_eq_true, ite_false]
                rw [List.count_cons_of_ne (by decide)]
                have : (rest.length + 1) * N = rest.length * N + N := Nat.succ_mul _ _
                omega
            | true =>
                simp only [ite_true, List.count_cons_self]
                have h1 : (List.count true (List.map (fun j => wordOracle d w (natToBits d j)) rest) + 1) * k =
                    List.count true (List.map (fun j => wordOracle d w (natToBits d j)) rest) * k + k :=
                  Nat.succ_mul _ _
                have h2 : (rest.length + 1) * N = rest.length * N + N := Nat.succ_mul _ _
                omega
      have hfull := hsum_rows (List.range N)
      rw [count_true_wordOracle d w hw, List.length_range] at hfull
      exact hfull
    -- Quadrant `(false, true)`: constant `true`, count = `N * N`.
    have hq01 : ((List.range (2 ^ (d + d))).map (fun m =>
        pltRed_US_PP_red.evalBit d w (false :: true :: natToBits (d + d) m))).count true = N * N := by
      have hmap : (List.range (2 ^ (d + d))).map (fun m =>
          pltRed_US_PP_red.evalBit d w (false :: true :: natToBits (d + d) m)) =
          List.replicate (2 ^ (d + d)) true := by
        apply List.ext_getElem
        · simp
        · intro m hm1 _
          have hlen : (natToBits (d + d) m).length = 2 * d := by simp [natToBits_length]; omega
          simp [PltReduction.evalBit, pltRed_US_PP_evalBit d w false true _ hlen]
      rw [hmap, List.count_replicate]
      simp [N, Nat.pow_add]
    -- Quadrants `(true, false)` and `(true, true)`: each gives `w[a] ∧ (b = 0^d)`, count = `k`.
    have hq1 : ∀ b₁ : Bool, ((List.range (2 ^ (d + d))).map (fun m =>
        pltRed_US_PP_red.evalBit d w (true :: b₁ :: natToBits (d + d) m))).count true = k := by
      intro b₁
      have hmap : (List.range (2 ^ (d + d))).map (fun m =>
          pltRed_US_PP_red.evalBit d w (true :: b₁ :: natToBits (d + d) m)) =
          (List.range (2 ^ (d + d))).map (fun m =>
            if (natToBits (d + d) m).drop d = List.replicate d false
            then wordOracle d w ((natToBits (d + d) m).take d) else false) := by
        apply List.map_congr_left
        intro m _
        have hlen : (natToBits (d + d) m).length = 2 * d := by simp [natToBits_length]; omega
        simp [PltReduction.evalBit, pltRed_US_PP_evalBit d w true b₁ _ hlen]
      rw [hmap, count_true_range_two_pow_double d
        (fun a b => if b = List.replicate d false then wordOracle d w a else false)]
      have hzero : natToBits d 0 = List.replicate d false := natToBits_zero d
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ d = m + 1 := ⟨2 ^ d - 1, by omega⟩
      let rowFn : Nat → Nat := fun j =>
        ((List.range (2 ^ d)).map (fun i =>
          if natToBits d j = List.replicate d false then wordOracle d w (natToBits d i)
          else false)).count true
      change ((List.range (2 ^ d)).map rowFn).sum = k
      rw [hm, List.range_succ_eq_map, List.map_cons, List.sum_cons]
      have hrow0 : rowFn 0 = k := by
        simp only [rowFn, hzero, ite_true]
        exact count_true_wordOracle d w hw
      rw [hrow0]
      have hrest0 : ∀ l : List Nat, (∀ j ∈ l, j < m) → (l.map (rowFn ∘ Nat.succ)).sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons j rest ih =>
            have hjlt : j + 1 < 2 ^ d := by
              have := hl j (List.mem_cons_self ..); omega
            have hne : natToBits d (j + 1) ≠ List.replicate d false := by
              intro heq
              have hb := congrArg bitsToNat heq
              rw [bitsToNat_natToBits hjlt, ← hzero, bitsToNat_natToBits hpos] at hb
              omega
            simp only [List.map_cons, List.sum_cons, Function.comp_apply, rowFn, hne, ite_false]
            have hnil : ((List.range (2 ^ d)).map (fun _ => false)).count true = 0 := by
              have : (List.range (2 ^ d)).map (fun _ => false) = List.replicate (2 ^ d) false := by
                apply List.ext_getElem <;> simp
              rw [this, List.count_replicate]; simp
            rw [hnil, Nat.zero_add]
            exact ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      rw [List.map_map, hrest0 (List.range m) (fun j hj => List.mem_range.mp hj), Nat.add_zero]
    have h10 := hq1 false
    have h11 := hq1 true
    omega
  have hlen : (pltRed_US_PP_red.evalWord d w).length = 4 * (N * N) := by
    simp only [PltReduction.evalWord_length, hout, N, Nat.pow_add]
    ring
  refine ⟨hH, fun hy => ?_, fun hn => ?_⟩
  · have hk1 : k = 1 := by simpa [L_US, LeafLangPair.ofTotal, L_US_bool] using hy
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, hlen, decide_eq_true_eq]
    rw [hk1] at hcnt
    omega
  · have hkne1 : k ≠ 1 := by
      simpa [L_US, LeafLangPair.ofTotal, L_US_bool, decide_eq_false_iff_not] using hn
    have hsq_ge : 2 * k ≤ k * k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0]
      · have hge2 : 2 ≤ k := by omega
        nlinarith
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, hlen, decide_eq_false_iff_not]
    omega

/-- **Positive Inclusion 5:** `L_UP ≤_m^{plt} L_NP` (identity reduction). -/
theorem pltRed_UP_NP : PltRed L_UP L_NP := by
  refine ⟨PltReduction.id, fun d w hw => ?_⟩
  rcases PltReduction.id_evalWord d w hw with ⟨hH, heq⟩
  refine ⟨hH, fun hy => ?_, fun hn => ?_⟩
  · rw [heq]
    have hmem : true ∈ w := List.count_pos_iff.mp (by dsimp only [L_UP] at hy; omega)
    simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, List.any_eq_true, id_eq]
    exact ⟨true, hmem, rfl⟩
  · rw [heq]
    have hnot : true ∉ w := List.count_eq_zero.mp hn
    simp only [L_NP, LeafLangPair.ofTotal, L_NP_bool, List.any_eq_false, id_eq, Bool.not_eq_true]
    intro b hb
    cases b
    · rfl
    · exact absurd hb hnot

/-- **Positive Inclusion 6:** `L_UP ≤_m^{plt} L_US` (identity reduction). -/
theorem pltRed_UP_US : PltRed L_UP L_US := by
  refine ⟨PltReduction.id, fun d w hw => ?_⟩
  rcases PltReduction.id_evalWord d w hw with ⟨hH, heq⟩
  refine ⟨hH, fun hy => ?_, fun hn => ?_⟩
  · rw [heq]; simp [L_US, LeafLangPair.ofTotal, L_US_bool]; exact hy
  · rw [heq]; simp [L_US, LeafLangPair.ofTotal, L_US_bool]; dsimp only [L_UP] at hn; omega

/-- **Positive Inclusion 7:** `L_UP ≤_m^{plt} L_ParityP` (identity reduction). -/
theorem pltRed_UP_ParityP : PltRed L_UP L_ParityP := by
  refine ⟨PltReduction.id, fun d w hw => ?_⟩
  rcases PltReduction.id_evalWord d w hw with ⟨hH, heq⟩
  refine ⟨hH, fun hy => ?_, fun hn => ?_⟩
  · rw [heq]; simp [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool]; dsimp only [L_UP] at hy; omega
  · rw [heq]; simp [L_ParityP, LeafLangPair.ofTotal, L_ParityP_bool]; dsimp only [L_UP] at hn; omega

/-- **Positive Inclusion 8:** `L_BPP ≤_m^{plt} L_PP` (identity reduction: `3/4` vs. `1/4` threshold
implies strict majority `> 1/2` on `yes` and `≤ 1/2` on `no`). -/
theorem pltRed_BPP_PP : PltRed L_BPP L_PP := by
  refine ⟨PltReduction.id, fun d w hw => ?_⟩
  rcases PltReduction.id_evalWord d w hw with ⟨hH, heq⟩
  refine ⟨hH, fun hy => ?_, fun hn => ?_⟩
  · rw [heq]
    rcases hy with ⟨hpos, h34⟩
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, decide_eq_true_eq]; omega
  · rw [heq]
    rcases hn with ⟨hpos, h14⟩
    simp only [L_PP, LeafLangPair.ofTotal, L_PP_bool, decide_eq_false_iff_not]; omega

/-- **Unified Positive `≤_m^{plt}` Inclusions Theorem (`bcs92_positive_plt_inclusions`):**
Packages all eight constructive polylog-time bit-string reductions. -/
theorem bcs92_positive_plt_inclusions :
    PltRed L_NP L_PP ∧
    PltRed L_coNP L_PP ∧
    PltRed L_coNP L_US ∧
    PltRed L_US L_PP ∧
    PltRed L_UP L_NP ∧
    PltRed L_UP L_US ∧
    PltRed L_UP L_ParityP ∧
    PltRed L_BPP L_PP :=
  ⟨pltRed_NP_PP, pltRed_coNP_PP, pltRed_coNP_US, pltRed_US_PP,
   pltRed_UP_NP, pltRed_UP_US, pltRed_UP_ParityP, pltRed_BPP_PP⟩

/-- **Unified Relativized Class Inclusions Corollary (`bcs92_positive_relativized_inclusions`):**
For EVERY oracle `O`, the eight positive `≤_m^{plt}` reductions induce uniform relativized class
inclusions `NP^O ⊆ PP^O`, `co-NP^O ⊆ PP^O`, `co-NP^O ⊆ US^O`, `US^O ⊆ PP^O`, `UP^O ⊆ NP^O`,
`UP^O ⊆ US^O`, `UP^O ⊆ ⊕P^O`, and `BPP^O ⊆ PP^O`. -/
theorem bcs92_positive_relativized_inclusions (O : Oracle) (L : Lang) :
    (NP_O O L → PP_O O L) ∧
    (coNP_O O L → PP_O O L) ∧
    (coNP_O O L → US_O O L) ∧
    (US_O O L → PP_O O L) ∧
    (UP_O O L → NP_O O L) ∧
    (UP_O O L → US_O O L) ∧
    (UP_O O L → ParityP_O O L) ∧
    (BPP_O O L → PP_O O L) :=
  ⟨fun h => (leafP_L_PP_iff O L).mp
      (bcs92_plt_implies_all_oracle_inclusion pltRed_NP_PP O L ((leafP_L_NP_iff O L).mpr h)),
   fun h => (leafP_L_PP_iff O L).mp
      (bcs92_plt_implies_all_oracle_inclusion pltRed_coNP_PP O L ((leafP_L_coNP_iff O L).mpr h)),
   fun h => (leafP_L_US_iff O L).mp
      (bcs92_plt_implies_all_oracle_inclusion pltRed_coNP_US O L ((leafP_L_coNP_iff O L).mpr h)),
   fun h => (leafP_L_PP_iff O L).mp
      (bcs92_plt_implies_all_oracle_inclusion pltRed_US_PP O L ((leafP_L_US_iff O L).mpr h)),
   fun h => (leafP_L_NP_iff O L).mp
      (bcs92_plt_implies_all_oracle_inclusion pltRed_UP_NP O L ((leafP_L_UP_iff O L).mpr h)),
   fun h => (leafP_L_US_iff O L).mp
      (bcs92_plt_implies_all_oracle_inclusion pltRed_UP_US O L ((leafP_L_UP_iff O L).mpr h)),
   fun h => (leafP_L_ParityP_iff O L).mp
      (bcs92_plt_implies_all_oracle_inclusion pltRed_UP_ParityP O L ((leafP_L_UP_iff O L).mpr h)),
   fun h => (leafP_L_PP_iff O L).mp
      (bcs92_plt_implies_all_oracle_inclusion pltRed_BPP_PP O L ((leafP_L_BPP_iff O L).mpr h))⟩

/-! ## Section 4: Five Kernel-Checked Executable `decide` Witnesses -/

/-- Structural-recursion loop runner matching `evalIter` for kernel-checked `decide` evaluation. -/
def evalExecLoop (stepFn : Word → Nat → EvalRes) : Nat → Word → Nat → EvalRes
  | 0, acc, rem => ⟨some acc, rem, []⟩
  | k + 1, acc, rem =>
      let r1 := stepFn acc rem
      match r1.val with
      | none => ⟨none, r1.rem, r1.queries⟩
      | some acc' =>
          let r2 := evalExecLoop stepFn k acc' (min r1.rem rem)
          ⟨r2.val, r2.rem, r1.queries ++ r2.queries⟩

/-- Structural-recursion executable twin of `eval` (recursing structurally on `gas : Nat`, with
zero well-founded recursion) so the Lean kernel evaluates concrete `OracleProg` programs directly
under `decide`. -/
def evalExec : Nat → OracleProg → Oracle → Word → Word → List Word → List HandlerFrame → Nat → EvalRes
  | 0, _, _, _, _, _, _, _ => ⟨none, 0, []⟩
  | gas + 1, p, O, x, idx, env, hs, fuel =>
      match fuel with
      | 0 => ⟨none, 0, []⟩
      | f + 1 =>
          match p with
          | .var k => ⟨some (env.getD k []), f, []⟩
          | .inputX => ⟨some x, f, []⟩
          | .inputIdx => ⟨some idx, f, []⟩
          | .constWord w => if w.length ≤ f then ⟨some w, f - w.length, []⟩ else ⟨none, 0, []⟩
          | .unOp op e =>
              let r := evalExec gas e O x idx env hs f
              ⟨r.val.map op.apply, r.rem, r.queries⟩
          | .binOp op e₁ e₂ =>
              let r₁ := evalExec gas e₁ O x idx env hs f
              match r₁.val with
              | none => ⟨none, r₁.rem, r₁.queries⟩
              | some v₁ =>
                  let r₂ := evalExec gas e₂ O x idx env hs (min r₁.rem f)
                  match r₂.val with
                  | none => ⟨none, r₂.rem, r₁.queries ++ r₂.queries⟩
                  | some v₂ =>
                      if v₁.length ≤ r₂.rem then
                        ⟨some (op.apply v₁ v₂), r₂.rem - v₁.length, r₁.queries ++ r₂.queries⟩
                      else
                        ⟨none, 0, r₁.queries ++ r₂.queries⟩
          | .ite c t fbr =>
              let rc := evalExec gas c O x idx env hs f
              match rc.val with
              | none => ⟨none, rc.rem, rc.queries⟩
              | some vc =>
                  let rb := evalExec gas (if vc.head?.getD false then t else fbr) O x idx env hs
                    (min rc.rem f)
                  ⟨rb.val, rb.rem, rc.queries ++ rb.queries⟩
          | .letIn e body =>
              let re := evalExec gas e O x idx env hs f
              match re.val with
              | none => ⟨none, re.rem, re.queries⟩
              | some ve =>
                  let rb := evalExec gas body O x idx (ve :: env) hs (min re.rem f)
                  ⟨rb.val, rb.rem, re.queries ++ rb.queries⟩
          | .iter bound init step =>
              let rb := evalExec gas bound O x idx env hs f
              match rb.val with
              | none => ⟨none, rb.rem, rb.queries⟩
              | some vb =>
                  let ri := evalExec gas init O x idx env hs (min rb.rem f)
                  match ri.val with
                  | none => ⟨none, ri.rem, rb.queries ++ ri.queries⟩
                  | some vi =>
                      let rl := evalExecLoop
                        (fun acc rem => evalExec gas step O x idx (acc :: env) hs rem)
                        vb.length vi (min ri.rem f)
                      ⟨rl.val, rl.rem, rb.queries ++ ri.queries ++ rl.queries⟩
          | .query q =>
              let rq := evalExec gas q O x idx env hs f
              match rq.val with
              | none => ⟨none, rq.rem, rq.queries⟩
              | some vq =>
                  match hs with
                  | [] => ⟨some [O vq], rq.rem, rq.queries ++ [vq]⟩
                  | (h, hx, hidx, henv) :: rest =>
                      let rh := evalExec gas h O hx vq (hidx :: henv) rest (min rq.rem f)
                      ⟨rh.val.map (fun v => [v.head?.getD false]), rh.rem, rq.queries ++ rh.queries⟩
          | .subCall sub argX argIdx =>
              let rx := evalExec gas argX O x idx env hs f
              match rx.val with
              | none => ⟨none, rx.rem, rx.queries⟩
              | some vx =>
                  let ri := evalExec gas argIdx O x idx env hs (min rx.rem f)
                  match ri.val with
                  | none => ⟨none, ri.rem, rx.queries ++ ri.queries⟩
                  | some vi =>
                      let rs := evalExec gas sub O vx vi [] hs (min ri.rem f)
                      ⟨rs.val, rs.rem, rx.queries ++ ri.queries ++ rs.queries⟩
          | .substOracle body handler =>
              evalExec gas body O x idx env ((handler, x, idx, env) :: hs) f

/-- Exact equivalence `evalExec gas = eval` whenever `fuel < gas`. -/
theorem evalExec_eq_eval :
    ∀ (gas fuel : Nat), fuel < gas →
      ∀ (p : OracleProg) (O : Oracle) (x idx : Word) (env : List Word) (hs : List HandlerFrame),
        evalExec gas p O x idx env hs fuel = eval p O x idx env hs fuel := by
  intro gas
  induction gas with
  | zero => intro fuel h; omega
  | succ gas ih =>
      intro fuel hlt p O x idx env hs
      cases fuel with
      | zero => simp [evalExec, eval]
      | succ f =>
          have hle : ∀ f' : Nat, f' ≤ f →
              ∀ p' O' x' idx' env' hs', evalExec gas p' O' x' idx' env' hs' f' =
                eval p' O' x' idx' env' hs' f' := fun f' hf' => ih f' (by omega)
          have hloop : ∀ (step : OracleProg) (k : Nat) (acc : Word) (rem : Nat), rem ≤ f →
              evalExecLoop (fun a r => evalExec gas step O x idx (a :: env) hs r) k acc rem =
                evalIter step O x idx env hs k acc rem := by
            intro step k
            induction k with
            | zero => intro acc rem _; simp [evalExecLoop, evalIter]
            | succ k ihk =>
                intro acc rem hrem
                simp only [evalExecLoop, evalIter, hle rem hrem]
                cases (eval step O x idx (acc :: env) hs rem).val with
                | none => rfl
                | some acc' =>
                    dsimp only
                    rw [ihk acc' (min (eval step O x idx (acc :: env) hs rem).rem rem)
                      (le_trans (Nat.min_le_right _ _) hrem)]
          cases p with
          | var k => simp [evalExec, eval]
          | inputX => simp [evalExec, eval]
          | inputIdx => simp [evalExec, eval]
          | constWord w => simp [evalExec, eval]
          | unOp op e => simp [evalExec, eval, hle f (le_refl f)]
          | binOp op e₁ e₂ =>
              simp only [evalExec, eval, hle f (le_refl f)]
              cases (eval e₁ O x idx env hs f).val with
              | none => rfl
              | some v₁ =>
                  dsimp only
                  rw [hle (min (eval e₁ O x idx env hs f).rem f) (Nat.min_le_right _ _)]
                  rfl
          | ite c t fbr =>
              simp only [evalExec, eval, hle f (le_refl f)]
              cases (eval c O x idx env hs f).val with
              | none => rfl
              | some vc =>
                  dsimp only
                  rw [hle (min (eval c O x idx env hs f).rem f) (Nat.min_le_right _ _)]
          | letIn e body =>
              simp only [evalExec, eval, hle f (le_refl f)]
              cases (eval e O x idx env hs f).val with
              | none => rfl
              | some ve =>
                  dsimp only
                  rw [hle (min (eval e O x idx env hs f).rem f) (Nat.min_le_right _ _)]
          | iter bound init step =>
              simp only [evalExec, eval, hle f (le_refl f)]
              cases (eval bound O x idx env hs f).val with
              | none => rfl
              | some vb =>
                  dsimp only
                  rw [hle (min (eval bound O x idx env hs f).rem f) (Nat.min_le_right _ _)]
                  cases (eval init O x idx env hs (min (eval bound O x idx env hs f).rem f)).val with
                  | none => rfl
                  | some vi =>
                      dsimp only
                      rw [hloop step vb.length vi
                        (min (eval init O x idx env hs (min (eval bound O x idx env hs f).rem f)).rem f)
                        (Nat.min_le_right _ _)]
          | query q =>
              simp only [evalExec, eval, hle f (le_refl f)]
              cases (eval q O x idx env hs f).val with
              | none => rfl
              | some vq =>
                  cases hs with
                  | nil => rfl
                  | cons fr rest =>
                      rcases fr with ⟨h, hx, hidx, henv⟩
                      dsimp only
                      rw [hle (min (eval q O x idx env ((h, hx, hidx, henv) :: rest) f).rem f)
                        (Nat.min_le_right _ _)]
          | subCall sub argX argIdx =>
              simp only [evalExec, eval, hle f (le_refl f)]
              cases (eval argX O x idx env hs f).val with
              | none => rfl
              | some vx =>
                  dsimp only
                  rw [hle (min (eval argX O x idx env hs f).rem f) (Nat.min_le_right _ _)]
                  cases (eval argIdx O x idx env hs (min (eval argX O x idx env hs f).rem f)).val with
                  | none => rfl
                  | some vi =>
                      dsimp only
                      rw [hle (min (eval argIdx O x idx env hs (min (eval argX O x idx env hs f).rem f)).rem f)
                        (Nat.min_le_right _ _)]
          | substOracle body handler =>
              simp [evalExec, eval, hle f (le_refl f)]

/-- Structural-recursion twin of `PltReduction.evalWord` using `evalExec (timeBound.eval d + 1)`. -/
def PltReduction.evalWordExec (R : PltReduction) (d : Nat) (w : Word) : Word :=
  let d' := R.outDepth.eval d
  let fuel := R.timeBound.eval d
  (List.range (2 ^ d')).map (fun i =>
    ((evalExec (fuel + 1) R.prog (wordOracle d w) (unaryWord d) (natToBits d' i) [] [] fuel).val.getD
      []).head?.getD false)

/-- Exact equality `R.evalWordExec d w = R.evalWord d w` for every reduction `R`, depth `d`, and `w`. -/
theorem PltReduction.evalWordExec_eq_evalWord (R : PltReduction) (d : Nat) (w : Word) :
    R.evalWordExec d w = R.evalWord d w := by
  unfold PltReduction.evalWordExec PltReduction.evalWord PltReduction.evalBit
  apply List.map_congr_left
  intro i _
  rw [evalExec_eq_eval (R.timeBound.eval d + 1) (R.timeBound.eval d) (Nat.lt_succ_self _)]

/-- **Executable Witness 1 (`decide`):** Exact evaluation of `L_NP`, `L_coNP`, `L_ParityP`, `L_PP`,
and `L_US` on concrete 4-leaf and 8-leaf strings. -/
theorem witness_leaf_languages_4_and_8 :
    let w4a : Word := [false, false, false, false]
    let w4b : Word := [true, false, false, false]
    let w4c : Word := [true, true, true, false]
    let w4d : Word := [true, true, true, true]
    let w8a : Word := [true, false, true, false, true, false, false, false]
    let w8b : Word := [true, true, true, true, true, false, false, false]
    (L_NP_bool w4a = false ∧ L_coNP_bool w4a = false ∧ L_ParityP_bool w4a = false ∧
     L_PP_bool w4a = false ∧ L_US_bool w4a = false) ∧
    (L_NP_bool w4b = true ∧ L_coNP_bool w4b = false ∧ L_ParityP_bool w4b = true ∧
     L_PP_bool w4b = false ∧ L_US_bool w4b = true) ∧
    (L_NP_bool w4c = true ∧ L_coNP_bool w4c = false ∧ L_ParityP_bool w4c = true ∧
     L_PP_bool w4c = true ∧ L_US_bool w4c = false) ∧
    (L_NP_bool w4d = true ∧ L_coNP_bool w4d = true ∧ L_ParityP_bool w4d = false ∧
     L_PP_bool w4d = true ∧ L_US_bool w4d = false) ∧
    (L_NP_bool w8a = true ∧ L_ParityP_bool w8a = true ∧ L_PP_bool w8a = false ∧
     L_US_bool w8a = false) ∧
    (L_NP_bool w8b = true ∧ L_ParityP_bool w8b = true ∧ L_PP_bool w8b = true ∧
     L_coNP_bool w8b = false) := by
  decide

/-- Concrete 2-query candidate reduction from `L_NP` to `L_coNP` on 4-bit inputs (queries bits `0`
and `1` on output leaf `0` to compute `w[0] ∨ w[1]`, and returns `true` on all other output leaves). -/
def candNPToCoNP2Query : PltReduction where
  prog :=
    .ite (.subCall progAllFalseCore .inputIdx (.constWord []))
      (.ite (.query (.constWord [false, false])) (.constWord [true])
        (.query (.constWord [true, false])))
      (.constWord [true])
  outDepth := .var
  timeBound := PolyBound.ofConst 25

/-- **Executable Witness 2 (`decide`):** On 4-bit inputs (`d = 2`), `candNPToCoNP2Query` makes
exactly `2` queries on leaf `0` (indices `0, 1`), correctly rejects `0000`, and is defeated by
flipping unqueried bit `2` (`0010 ∈ L_NP`, yet leaf `0` stays `false` so `L_coNP` still rejects!). -/
theorem witness_adversary_NP_to_coNP_4bit :
    let w0 : Word := [false, false, false, false]
    let w1 : Word := [false, false, true, false]
    let qs0 := (evalExec 26 candNPToCoNP2Query.prog (wordOracle 2 w0) (unaryWord 2) [false, false] [] []
      25).queries
    qs0.length = 2 ∧
    natToBits 2 2 ∉ qs0 ∧
    L_NP_bool w0 = false ∧
    L_coNP_bool (candNPToCoNP2Query.evalWordExec 2 w0) = false ∧
    L_NP_bool w1 = true ∧
    L_coNP_bool (candNPToCoNP2Query.evalWordExec 2 w1) = false := by
  decide

/-- Concrete 2-query candidate reduction from `L_ParityP` to `L_NP` on 4-bit inputs (queries bits
`0` and `1` on output leaf `0` to compute `w[0] ≠ w[1]`, and returns `false` on all other leaves). -/
def candParityToNP2Query : PltReduction where
  prog :=
    .ite (.subCall progAllFalseCore .inputIdx (.constWord []))
      (.ite (.query (.constWord [false, false]))
        (.ite (.query (.constWord [true, false])) (.constWord [false]) (.constWord [true]))
        (.query (.constWord [true, false])))
      (.constWord [false])
  outDepth := .var
  timeBound := PolyBound.ofConst 40

/-- **Executable Witness 3 (`decide`):** On 4-bit inputs (`d = 2`), `candParityToNP2Query` makes
exactly `2` queries on accepting leaf `0` (indices `0, 1`), correctly accepts `1000` (parity 1),
and is defeated by toggling unqueried bit `2` (`1010`, parity 0, yet leaf `0` stays `true` so
`L_NP` still accepts!). -/
theorem witness_adversary_ParityP_to_NP_4bit :
    let w0 : Word := [true, false, false, false]
    let w1 : Word := [true, false, true, false]
    let qs0 := (evalExec 41 candParityToNP2Query.prog (wordOracle 2 w0) (unaryWord 2) [false, false] [] []
      40).queries
    qs0.length = 2 ∧
    natToBits 2 2 ∉ qs0 ∧
    L_ParityP_bool w0 = true ∧
    L_NP_bool (candParityToNP2Query.evalWordExec 2 w0) = true ∧
    L_ParityP_bool w1 = false ∧
    L_NP_bool (candParityToNP2Query.evalWordExec 2 w1) = true := by
  decide

/-- **Executable Witness 4 (`decide`):** Exhaustive verification of the concrete positive leaf-padding
reduction `pltRed_NP_PP_reduction` across ALL `16` 4-bit inputs (`d = 2`), mapping each 4-bit input
to an 8-bit majority string preserving `L_NP_bool w = L_PP_bool (R.evalWord 2 w)`. -/
theorem witness_positive_NP_to_PP_4to8 :
    (allWords 4).all (fun w =>
      decide ((pltRed_NP_PP_reduction.evalWordExec 2 w).length = 8 ∧
        L_NP_bool w = L_PP_bool (pltRed_NP_PP_reduction.evalWordExec 2 w))) = true := by
  decide

/-- **Executable Witness 5 (`decide`):** Exhaustive verification of BOTH `pltRed_coNP_US_reduction`
across all `16` 4-bit inputs (mapped to 8-bit `L_US` strings) AND `pltRed_US_PP_red` across all `4`
2-bit inputs (`d = 1`, mapped to 16-bit 4-quadrant `L_PP` strings). -/
theorem witness_positive_coNP_to_US_and_US_to_PP :
    (allWords 4).all (fun w =>
      decide ((pltRed_coNP_US_reduction.evalWordExec 2 w).length = 8 ∧
        L_coNP_bool w = L_US_bool (pltRed_coNP_US_reduction.evalWordExec 2 w))) = true ∧
    (allWords 2).all (fun w =>
      decide ((pltRed_US_PP_red.evalWordExec 1 w).length = 16 ∧
        L_US_bool w = L_PP_bool (pltRed_US_PP_red.evalWordExec 1 w))) = true := by
  decide

end PNP.BCS92
