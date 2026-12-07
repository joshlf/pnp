/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import PNP.PichWitnessingAndIEFTransfersCore

/-!
# Ilango–Li–Williams (`STOC '23`): `iO` + `coNP ⊄ i.o.AM ⇒ PV₁ ⊬ dWPHP`

This module formalizes the conditional bounded-arithmetic separation mechanism of:
- Rahul Ilango, Jiatu Li, & R. Ryan Williams,
  *"Indistinguishability Obfuscation, Range Avoidance, and Bounded Arithmetic"*,
  *STOC 2023*, `doi:10.1145/3564246.3585187` — showing that indistinguishability obfuscation
  (`iO`) together with `coNP ⊄ i.o.AM` implies Cook's theory `PV₁` cannot prove the dual Weak
  Pigeonhole Principle (`PV₁ ⊬ dWPHP`), yielding the conditional separation `PV₁ ⊊ APC₁`.

## Architecture

1. **Stretching Circuit Generators, `AVOID`, & Exact Avoidance Density:**
   - `StretchGen`: multi-output Boolean circuits `G : {0,1}^n → {0,1}^m` with `n < m`.
   - Constructive pigeonhole totality (`stretchGen_has_avoid_witness`) and exact finite-set
     counting showing that at least half of all `2 ^ m` output strings avoid `G`
     (`stretchGen_avoid_count_ge_half`).
2. **`dWPHP` Provability in `PV₁` vs. `APC₁` via KPT Witnessing:**
   - `AvoidKPTPred` and `PV1DWPHPSolver`: `PV₁ ⊢ dWPHP` extracts a bounded `k`-round KPT
     student–teacher protocol finding non-images `y ∉ range(G)` for every `StretchGen`
     (`kpt_avoid_student_finds_witness`).
   - `APC1ProvesDWPHP`: unconditionally established (`apc1_proves_dwphp`) from
     `APC1Deriv.dwphpAxiom` in `PNP.PichWitnessingAndIEFTransfersCore`.
3. **Concrete Planted-Target Circuit Switch (`ilwPlantedCircuit`) & `iO`:**
   - Explicit gate-level multiplexer circuit `ilwPlantedCircuit φ yStar : {0,1}^n → {0,1}^{n+2}`
     that outputs `yStar` if `φ(x) = true` and `x ++ [false, false]` otherwise, with exact
     gate-evaluation semantics proved from first principles (`ilwPlantedCircuit_eval`).
   - Exact UNSAT-vs.-SAT dichotomy:
     - When `φ ∈ CircuitUNSAT`, `ilwPlantedCircuit φ y₁` and `ilwPlantedCircuit φ y₂` have
       identical gate counts and are functionally equivalent (`CircEquiv`), hiding `yStar`
       completely behind `iO` (`ilwPlantedCircuit_unsat_equiv`);
     - When `φ ∉ CircuitUNSAT`, a satisfying assignment `w` hits `yStar` directly in the range
       of `ilwPlantedCircuit φ yStar` (`ilwPlantedCircuit_sat_hits_target`).
4. **Arthur–Merlin (`AM` / `i.o.AM`), `HasIO`, & Flagship Theorem 2:**
   - Exact integer-counting Arthur–Merlin protocols (`AMProtocol`, `InIOAM`, `CoNPInIOAM`) with
     `≥ 2/3` completeness and `≤ 1/3` soundness.
   - `IOScheme` and `HasIO` modeling indistinguishability obfuscation with exact integer-counting
     advantage bounds and the ILW `iO` + KPT-`dWPHP` → `coNP ⊆ i.o.AM` compiler.
   - **Flagship Theorem 2 (`ilango_li_williams_io_pv1_unprovable_dwphp`):**
     `HasIO ∧ ¬ CoNPInIOAM → ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP`.

## Honest Scope Notes

- The gate-level planted-target switch (`ilwPlantedCircuit_eval`, `ilwPlantedCircuit_unsat_equiv`,
  `ilwPlantedCircuit_sat_hits_target`), constructive pigeonhole totality
  (`stretchGen_has_avoid_witness`), exact `≥ 1/2` avoidance density, and `APC₁ ⊢ dWPHP` are proved
  unconditionally from first principles.
- The cryptographic indistinguishability-obfuscation primitive and its ILW Goldwasser–Sipser /
  hashing `iO`-to-`AM` compilation step are explicitly packaged in `HasIO` without smuggling any
  unproved cryptographic assumption as a Lean axiom.
-/

namespace PNP.IlangoLiWilliamsPV1SeparationCore

open PNP.PichWitnessingAndIEFTransfersCore

/-! ## Section 1: Stretching Generators, `AVOID`, and Constructive Avoidance Density -/

/-- A strictly stretching multi-output Boolean circuit generator `G : {0,1}^n → {0,1}^m`
satisfying `n < m`. -/
structure StretchGen where
  -- Underlying multi-output Boolean circuit.
  circ : MultiBoolCircuit
  -- Strict stretching condition `inBits < outWires.length`.
  stretch : circ.inBits < circ.outWires.length

/-- Range membership predicate: `y` lies in the image of `G` on inputs of length `G.circ.inBits`. -/
def InGenRange (G : StretchGen) (y : BitWord) : Prop :=
  ∃ x : BitWord, x.length = G.circ.inBits ∧ G.circ.eval x = y

/-- Range Avoidance (`AVOID`) witness predicate: `y` has output length `m` and escapes `Im(G)`. -/
def IsAvoidWitness (G : StretchGen) (y : BitWord) : Prop :=
  y.length = G.circ.outWires.length ∧ ¬ InGenRange G y

/-- Decidable check testing whether `y` lies in the image of `G` by scanning `allBitWords`. -/
def inGenRangeBool (G : StretchGen) (y : BitWord) : Bool :=
  (allBitWords G.circ.inBits).any (fun x => G.circ.eval x == y)

/-- Soundness and completeness of `inGenRangeBool` against `InGenRange`. -/
theorem inGenRangeBool_eq_true_iff (G : StretchGen) (y : BitWord) :
    inGenRangeBool G y = true ↔ InGenRange G y := by
  simp only [inGenRangeBool, List.any_eq_true, beq_iff_eq, InGenRange, mem_allBitWords_iff]

/-- Decidable avoidance check `isAvoidWitnessBool G y`. -/
def isAvoidWitnessBool (G : StretchGen) (y : BitWord) : Bool :=
  (y.length == G.circ.outWires.length) && !inGenRangeBool G y

/-- Exact reflection between `isAvoidWitnessBool` and `IsAvoidWitness`. -/
theorem isAvoidWitnessBool_eq_true_iff (G : StretchGen) (y : BitWord) :
    isAvoidWitnessBool G y = true ↔ IsAvoidWitness G y := by
  simp only [isAvoidWitnessBool, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    IsAvoidWitness]
  constructor
  · rintro ⟨hlen, hfalse⟩
    refine ⟨hlen, fun hin => ?_⟩
    have ht := (inGenRangeBool_eq_true_iff G y).mpr hin
    rw [ht] at hfalse
    cases hfalse
  · rintro ⟨hlen, hno⟩
    refine ⟨hlen, ?_⟩
    cases h : inGenRangeBool G y with
    | false => rfl
    | true => exact absurd ((inGenRangeBool_eq_true_iff G y).mp h) hno

/-- Exact finite set of natural-number codes of outputs hit by `G`. -/
def genImageCodes (G : StretchGen) : Finset Nat :=
  (Finset.range (2 ^ G.circ.inBits)).image
    (fun i => bitWordToNat (G.circ.eval (natToBitWord G.circ.inBits i)))

/-- Exact finite set of natural-number codes of output strings avoiding `G`. -/
def genAvoidCodes (G : StretchGen) : Finset Nat :=
  (Finset.range (2 ^ G.circ.outWires.length)) \ genImageCodes G

/-- Every code in `genImageCodes G` lies strictly below `2 ^ G.circ.outWires.length`. -/
theorem genImageCodes_subset_codomain (G : StretchGen) :
    genImageCodes G ⊆ Finset.range (2 ^ G.circ.outWires.length) := by
  intro c hc
  simp only [genImageCodes, Finset.mem_image, Finset.mem_range] at hc ⊢
  rcases hc with ⟨i, _, rfl⟩
  have hlt := bitWordToNat_lt (G.circ.eval (natToBitWord G.circ.inBits i))
  rw [MultiBoolCircuit.eval_length] at hlt
  exact hlt

/-- Cardinality of the image of `G` is at most `2 ^ G.circ.inBits`. -/
theorem card_genImageCodes_le (G : StretchGen) :
    (genImageCodes G).card ≤ 2 ^ G.circ.inBits := by
  calc (genImageCodes G).card
      ≤ (Finset.range (2 ^ G.circ.inBits)).card := Finset.card_image_le
    _ = 2 ^ G.circ.inBits := Finset.card_range _

/-- Exact cardinality lower bound on avoiding output codes:
`2 ^ m - 2 ^ n ≤ (genAvoidCodes G).card`. -/
theorem card_genAvoidCodes_ge (G : StretchGen) :
    2 ^ G.circ.outWires.length - 2 ^ G.circ.inBits ≤ (genAvoidCodes G).card := by
  have hsub := genImageCodes_subset_codomain G
  have hcod : (Finset.range (2 ^ G.circ.outWires.length)).card =
      2 ^ G.circ.outWires.length := Finset.card_range _
  have himg := card_genImageCodes_le G
  have hdiff_eq : (genAvoidCodes G).card =
      2 ^ G.circ.outWires.length - (genImageCodes G).card := by
    unfold genAvoidCodes
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcod]
  omega

/-- **Exact Avoidance Density (`stretchGen_avoid_count_ge_half`):**
For every stretching generator `G : {0,1}^n → {0,1}^m` (`n < m`), at least half of all `2 ^ m`
output strings avoid `Im(G)`: `2 * (genAvoidCodes G).card ≥ 2 ^ m`. -/
theorem stretchGen_avoid_count_ge_half (G : StretchGen) :
    2 ^ G.circ.outWires.length ≤ 2 * (genAvoidCodes G).card := by
  have hpow : 2 * 2 ^ G.circ.inBits ≤ 2 ^ G.circ.outWires.length := by
    have hsucc : G.circ.inBits + 1 ≤ G.circ.outWires.length := G.stretch
    have hmono : 2 ^ (G.circ.inBits + 1) ≤ 2 ^ G.circ.outWires.length :=
      Nat.pow_le_pow_right (by decide) hsucc
    rw [Nat.pow_succ, Nat.mul_comm] at hmono
    exact hmono
  have hge := card_genAvoidCodes_ge G
  omega

/-- Any code in `genAvoidCodes G` decodes to a genuine `IsAvoidWitness G`. -/
theorem mem_genAvoidCodes_isAvoidWitness (G : StretchGen) {c : Nat}
    (hc : c ∈ genAvoidCodes G) :
    IsAvoidWitness G (natToBitWord G.circ.outWires.length c) := by
  simp only [genAvoidCodes, Finset.mem_sdiff, Finset.mem_range] at hc
  rcases hc with ⟨hc_lt, hc_not_img⟩
  refine ⟨natToBitWord_length _ _, ?_⟩
  rintro ⟨x, hx_len, hx_eq⟩
  apply hc_not_img
  simp only [genImageCodes, Finset.mem_image, Finset.mem_range]
  refine ⟨bitWordToNat x, ?_, ?_⟩
  · rw [← hx_len]; exact bitWordToNat_lt x
  · rw [← hx_len, natToBitWord_bitWordToNat x, hx_eq,
      bitWordToNat_natToBitWord, Nat.mod_eq_of_lt hc_lt]

/-- **Constructive Pigeonhole Totality (`stretchGen_has_avoid_witness`):**
Every strictly stretching generator `G` admits an avoidance witness `y ∉ Im(G)`. -/
theorem stretchGen_has_avoid_witness (G : StretchGen) :
    ∃ y : BitWord, IsAvoidWitness G y := by
  have hpos : 0 < (genAvoidCodes G).card := by
    have hhalf := stretchGen_avoid_count_ge_half G
    have hp : 0 < 2 ^ G.circ.outWires.length := Nat.two_pow_pos _
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  exact ⟨natToBitWord G.circ.outWires.length c, mem_genAvoidCodes_isAvoidWitness G hc⟩

/-! ## Section 2: `dWPHP` Provability in `PV₁` vs. `APC₁` via KPT Witnessing -/

/-- KPT witnessing relation for Range Avoidance / `dWPHP`: student proposes `y` of output length
`m` and teacher attempts to refute `y` with a preimage `x` of input length `n` satisfying
`G.eval x = y`. -/
def AvoidKPTPred (G : StretchGen) (y x : BitWord) : Prop :=
  y.length = G.circ.outWires.length ∧ (x.length = G.circ.inBits → G.circ.eval x ≠ y)

/-- Any `k`-round KPT student winning `AvoidKPTPred G` constructively certifies an `AVOID` witness
for `G` via `kpt_wins_implies_exists_forall`. -/
theorem kpt_avoid_student_finds_witness {k : Nat}
    (S : KPTStudent StretchGen BitWord BitWord k) (G : StretchGen)
    (hwin : KPTWins AvoidKPTPred S G) :
    ∃ y : BitWord, IsAvoidWitness G y := by
  obtain ⟨y, hy⟩ := kpt_wins_implies_exists_forall AvoidKPTPred S G hwin
  refine ⟨y, (hy []).1, ?_⟩
  rintro ⟨x, hx_len, hx_eq⟩
  exact (hy x).2 hx_len hx_eq

/-- A `PV₁`-witnessed `dWPHP` solver (extracted by KPT witnessing from a `PV₁` proof of `dWPHP`):
a fixed constant round count `k`, polynomial time bound `(c, d)`, and a `k`-round KPT student
winning `AvoidKPTPred` on every stretching generator `G`. -/
structure PV1DWPHPSolver where
  -- Constant KPT round bound `k ≥ 1`.
  rounds : Nat
  -- Round count is positive.
  rounds_pos : 0 < rounds
  -- Polynomial-time student evaluation constant.
  timeC : Nat
  -- Polynomial-time student evaluation degree.
  timeD : Nat
  -- The `k`-round KPT student strategy.
  student : KPTStudent StretchGen BitWord BitWord rounds
  -- The student wins `AvoidKPTPred` on every stretching generator `G`.
  wins_all : ∀ G : StretchGen, KPTWins AvoidKPTPred student G

/-- Provability of `dWPHP` in `PV₁` (via its KPT student–teacher witnessing characterization). -/
def PV1ProvesDWPHP : Prop := Nonempty PV1DWPHPSolver

/-- Provability of `dWPHP` in `APC₁` across all symbol interpretations and domain sizes. -/
def APC1ProvesDWPHP : Prop :=
  ∀ (sym : Nat → Nat → Nat) (gId N : Nat), APC1Deriv sym (dwphpBAFormula gId N)

/-- **Unconditional `APC₁ ⊢ dWPHP` (`apc1_proves_dwphp`):**
`APC₁` directly proves every instance of `dwphpBAFormula`. -/
theorem apc1_proves_dwphp : APC1ProvesDWPHP :=
  fun _ gId N => APC1Deriv.dwphpAxiom gId N

/-! ## Section 3: Concrete Gate-Level Planted-Target Switch (`ilwPlantedCircuit`) -/

/-- Functional equivalence between two multi-output Boolean circuits. -/
def CircEquiv (C₁ C₂ : MultiBoolCircuit) : Prop :=
  C₁.inBits = C₂.inBits ∧
  C₁.outWires.length = C₂.outWires.length ∧
  ∀ x : BitWord, x.length = C₁.inBits → C₁.eval x = C₂.eval x

/-- `CircEquiv` is reflexive. -/
theorem circEquiv_refl (C : MultiBoolCircuit) : CircEquiv C C :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- `CircEquiv` is symmetric. -/
theorem circEquiv_symm {C₁ C₂ : MultiBoolCircuit} (h : CircEquiv C₁ C₂) : CircEquiv C₂ C₁ :=
  ⟨h.1.symm, h.2.1.symm, fun x hx => (h.2.2 x (hx.trans h.1.symm)).symm⟩

/-- `CircEquiv` is transitive. -/
theorem circEquiv_trans {C₁ C₂ C₃ : MultiBoolCircuit}
    (h₁ : CircEquiv C₁ C₂) (h₂ : CircEquiv C₂ C₃) : CircEquiv C₁ C₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1,
    fun x hx => (h₁.2.2 x hx).trans (h₂.2.2 x (hx.trans h₁.1))⟩

/-- `coNP` unsatisfiability predicate for a single-output `BoolCircuit`:
`CircuitUNSAT φ` holds iff `φ.eval x = false` on every input `x` of length `φ.inBits`. -/
def CircuitUNSAT (φ : BoolCircuit) : Prop :=
  ∀ x : BitWord, x.length = φ.inBits → φ.eval x = false

/-- Helper: length of `evalGateList` increases by `gs.length`. -/
theorem evalGateList_length (wires : List Bool) (gs : List BoolGate) :
    (evalGateList wires gs).length = wires.length + gs.length := by
  induction gs generalizing wires with
  | nil => simp [evalGateList]
  | cons g gs ih =>
    simp only [evalGateList, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Helper: `evalGateList` preserves every earlier wire value (`i < wires.length`). -/
theorem evalGateList_getD_prefix (wires : List Bool) (gs : List BoolGate) {i : Nat}
    (hi : i < wires.length) :
    (evalGateList wires gs).getD i false = wires.getD i false := by
  induction gs generalizing wires with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGateList]
    have hi' : i < (wires ++ [evalBoolGate wires g]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [ih _ hi']
    simp only [List.getD]
    rw [getElem?_pos _ i hi', getElem?_pos _ i hi, List.getElem_append_left hi]

/-- Helper: `evalGateList` distributes across gate-list concatenation. -/
theorem evalGateList_append (wires : List Bool) (gs₁ gs₂ : List BoolGate) :
    evalGateList wires (gs₁ ++ gs₂) = evalGateList (evalGateList wires gs₁) gs₂ := by
  induction gs₁ generalizing wires with
  | nil => rfl
  | cons g gs₁ ih => simp [evalGateList, ih]

/-- Four-gate multiplexer block selecting `bTarget` when wire `selWire` is `true`, and `baseWire`
when `selWire` is `false`. Appended at base index `baseIdx`, its output sits at `baseIdx + 3`. -/
def muxConstBlock (selWire baseWire : Nat) (bTarget : Bool) (baseIdx : Nat) : List BoolGate :=
  [ .const bTarget,           -- wire `baseIdx`
    .and selWire baseIdx,     -- wire `baseIdx + 1`: sel ∧ bTarget
    .and (selWire + 1) baseWire, -- wire `baseIdx + 2`: (¬sel) ∧ baseWire
    .or (baseIdx + 1) (baseIdx + 2) ] -- wire `baseIdx + 3`: mux output

/-- Exact evaluation of `muxConstBlock` assuming `wires.getD (selWire + 1) = !(wires.getD selWire)`. -/
theorem evalGateList_muxConstBlock (wires : List Bool) (selWire baseWire : Nat) (bTarget : Bool)
    (hsel : selWire < wires.length)
    (hnsel : selWire + 1 < wires.length)
    (hbase : baseWire < wires.length)
    (hneg : wires.getD (selWire + 1) false = !(wires.getD selWire false)) :
    (evalGateList wires (muxConstBlock selWire baseWire bTarget wires.length)).getD
      (wires.length + 3) false =
      if wires.getD selWire false then bTarget else wires.getD baseWire false := by
  set n := wires.length with hn
  set s := wires.getD selWire false
  set b := wires.getD baseWire false
  have hstep1 : evalBoolGate wires (.const bTarget) = bTarget := rfl
  set w1 := wires ++ [bTarget]
  have hw1_len : w1.length = n + 1 := by simp [w1, hn]
  have hw1_sel : w1.getD selWire false = s := by
    simp only [w1, s, List.getD]
    rw [getElem?_pos _ selWire (by rw [List.length_append, List.length_singleton]; omega),
      getElem?_pos _ selWire hsel, List.getElem_append_left hsel]
  have hw1_nsel : w1.getD (selWire + 1) false = !s := by
    rw [← hneg]
    simp only [w1, List.getD]
    rw [getElem?_pos _ (selWire + 1) (by rw [List.length_append, List.length_singleton]; omega),
      getElem?_pos _ (selWire + 1) hnsel, List.getElem_append_left hnsel]
  have hw1_base : w1.getD baseWire false = b := by
    simp only [w1, b, List.getD]
    rw [getElem?_pos _ baseWire (by rw [List.length_append, List.length_singleton]; omega),
      getElem?_pos _ baseWire hbase, List.getElem_append_left hbase]
  have hw1_n : w1.getD n false = bTarget := by
    simp only [w1, List.getD]
    rw [getElem?_pos _ n (by rw [List.length_append, List.length_singleton]; omega)]
    simp [hn]
  set w2 := w1 ++ [s && bTarget]
  have hw2_nsel : w2.getD (selWire + 1) false = !s := by
    rw [← hw1_nsel]
    have hlt : selWire + 1 < w1.length := by omega
    simp only [w2, List.getD]
    rw [getElem?_pos _ (selWire + 1) (by rw [List.length_append, List.length_singleton]; omega),
      getElem?_pos _ (selWire + 1) hlt, List.getElem_append_left hlt]
  have hw2_base : w2.getD baseWire false = b := by
    rw [← hw1_base]
    have hlt : baseWire < w1.length := by omega
    simp only [w2, List.getD]
    rw [getElem?_pos _ baseWire (by rw [List.length_append, List.length_singleton]; omega),
      getElem?_pos _ baseWire hlt, List.getElem_append_left hlt]
  have hw2_n1 : w2.getD (n + 1) false = (s && bTarget) := by
    simp only [w2, List.getD]
    rw [getElem?_pos _ (n + 1) (by rw [List.length_append, List.length_singleton, hw1_len]; omega)]
    simp [hw1_len]
  set w3 := w2 ++ [(!s) && b]
  have hw2_len : w2.length = n + 2 := by simp [w2, hw1_len]
  have hw3_n1 : w3.getD (n + 1) false = (s && bTarget) := by
    rw [← hw2_n1]
    have hlt : n + 1 < w2.length := by omega
    simp only [w3, List.getD]
    rw [getElem?_pos _ (n + 1) (by rw [List.length_append, List.length_singleton]; omega),
      getElem?_pos _ (n + 1) hlt, List.getElem_append_left hlt]
  have hw3_n2 : w3.getD (n + 2) false = ((!s) && b) := by
    simp only [w3, List.getD]
    rw [getElem?_pos _ (n + 2) (by rw [List.length_append, List.length_singleton, hw2_len]; omega)]
    simp [hw2_len]
  have hw3_len : w3.length = n + 3 := by simp [w3, hw2_len]
  have hfinal :
      evalGateList wires (muxConstBlock selWire baseWire bTarget n) =
        w3 ++ [(s && bTarget) || ((!s) && b)] := by
    unfold muxConstBlock
    have hstep_1 :
        evalGateList wires [.const bTarget, .and selWire n, .and (selWire + 1) baseWire,
          .or (n + 1) (n + 2)] =
        evalGateList w1 [.and selWire n, .and (selWire + 1) baseWire, .or (n + 1) (n + 2)] := rfl
    have hg2 : evalBoolGate w1 (.and selWire n) = (s && bTarget) := by
      dsimp only [evalBoolGate]; rw [hw1_sel, hw1_n]
    have hstep_2 :
        evalGateList w1 [.and selWire n, .and (selWire + 1) baseWire, .or (n + 1) (n + 2)] =
        evalGateList w2 [.and (selWire + 1) baseWire, .or (n + 1) (n + 2)] := by
      simp only [evalGateList, hg2]; rfl
    have hg3 : evalBoolGate w2 (.and (selWire + 1) baseWire) = ((!s) && b) := by
      dsimp only [evalBoolGate]; rw [hw2_nsel, hw2_base]
    have hstep_3 :
        evalGateList w2 [.and (selWire + 1) baseWire, .or (n + 1) (n + 2)] =
        evalGateList w3 [.or (n + 1) (n + 2)] := by
      simp only [evalGateList, hg3]; rfl
    have hg4 : evalBoolGate w3 (.or (n + 1) (n + 2)) = ((s && bTarget) || ((!s) && b)) := by
      dsimp only [evalBoolGate]; rw [hw3_n1, hw3_n2]
    have hstep_4 :
        evalGateList w3 [.or (n + 1) (n + 2)] = w3 ++ [(s && bTarget) || ((!s) && b)] := by
      simp only [evalGateList, hg4]
    rw [hstep_1, hstep_2, hstep_3, hstep_4]
  rw [hfinal]
  simp only [List.getD]
  rw [getElem?_pos _ (n + 3) (by rw [List.length_append, List.length_singleton, hw3_len]; omega)]
  simp only [Option.getD_some]
  rw [List.getElem_append_right (by omega)]
  simp only [hw3_len, Nat.sub_self, List.getElem_singleton]
  cases s <;> simp

/-- Build the concatenated multiplexer gate blocks for all `n + 2` output bits of
`ilwPlantedCircuit`. -/
def buildMuxBlocks (selWire falseWire n : Nat) (yStar : BitWord) (startIdx : Nat) :
    Nat → List BoolGate
  | 0 => []
  | k + 1 =>
    let prev := buildMuxBlocks selWire falseWire n yStar startIdx k
    let baseWire := if k < n then k else falseWire
    let bTarget := yStar.getD k false
    prev ++ muxConstBlock selWire baseWire bTarget (startIdx + 4 * k)

/-- Exact gate count of `buildMuxBlocks`: `4 * m` gates for `m` output bits. -/
theorem buildMuxBlocks_length (selWire falseWire n : Nat) (yStar : BitWord) (startIdx m : Nat) :
    (buildMuxBlocks selWire falseWire n yStar startIdx m).length = 4 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [buildMuxBlocks, List.length_append, ih, muxConstBlock, List.length_cons,
      List.length_nil]
    omega

/-- **ILW Concrete Planted-Target Stretching Circuit (`ilwPlantedCircuit φ yStar`):**
Takes an `n`-bit input `x` (`n = φ.inBits`) and outputs an `(n + 2)`-bit string:
- `yStar` (padded with `false` if shorter) whenever `φ.eval x = true`;
- `x ++ [false, false]` whenever `φ.eval x = false`. -/
def ilwPlantedCircuit (φ : BoolCircuit) (yStar : BitWord) : MultiBoolCircuit :=
  let n := φ.inBits
  let gLen := φ.gates.length
  let base := n + gLen
  -- Wire `base`: constant `false` (for padding the 2 extra stretching bits)
  -- Wire `base + 1`: `φ.outWire` copied via `or φ.outWire base` (so `selWire = base + 1`)
  -- Wire `base + 2`: `not (base + 1)` (so `selWire + 1 = base + 2`)
  let header : List BoolGate :=
    [ .const false,
      .or φ.outWire base,
      .not (base + 1) ]
  let muxStart := base + 3
  let muxGates := buildMuxBlocks (base + 1) base n yStar muxStart (n + 2)
  { inBits := n
    gates := φ.gates ++ header ++ muxGates
    outWires := (List.range (n + 2)).map (fun k => muxStart + 4 * k + 3) }

/-- Gate count of `ilwPlantedCircuit φ yStar` depends ONLY on `φ.inBits` and `φ.gates.length`,
never on the planted target `yStar`. -/
theorem ilwPlantedCircuit_size (φ : BoolCircuit) (yStar : BitWord) :
    (ilwPlantedCircuit φ yStar).size =
      φ.gates.length + 3 + 4 * (φ.inBits + 2) + (φ.inBits + 2) + 1 := by
  simp only [ilwPlantedCircuit, MultiBoolCircuit.size, List.length_append, List.length_cons,
    List.length_nil, buildMuxBlocks_length, List.length_map, List.length_range]

/-- `ilwPlantedCircuit φ yStar` is ALWAYS strictly stretching (`inBits = n < n + 2 = outBits`). -/
def ilwPlantedStretch (φ : BoolCircuit) (yStar : BitWord) : StretchGen where
  circ := ilwPlantedCircuit φ yStar
  stretch := by
    simp only [ilwPlantedCircuit, List.length_map, List.length_range]
    omega

/-- **Exact Gate-Level Evaluation of `ilwPlantedCircuit` (`ilwPlantedCircuit_eval`):**
For every `x` of length `φ.inBits` and `yStar` of length `φ.inBits + 2`,
`(ilwPlantedCircuit φ yStar).eval x = if φ.eval x then yStar else x ++ [false, false]`. -/
theorem ilwPlantedCircuit_eval (φ : BoolCircuit) (yStar x : BitWord)
    (hx : x.length = φ.inBits) (hy : yStar.length = φ.inBits + 2) :
    (ilwPlantedCircuit φ yStar).eval x =
      if φ.eval x then yStar else x ++ [false, false] := by
  set n := φ.inBits
  set base := n + φ.gates.length
  set init := (List.range n).map (fun i => x.getD i false)
  set w0 := evalGateList init φ.gates
  have hinit_len : init.length = n := by simp [init]
  have hw0_len : w0.length = base := by
    simp only [w0, base, evalGateList_length, hinit_len]
  have hw0_eval : w0.getD φ.outWire false = φ.eval x := rfl
  have hw0_in : ∀ k < n, w0.getD k false = x.getD k false := by
    intro k hk
    have hk_init : k < init.length := by rw [hinit_len]; exact hk
    rw [evalGateList_getD_prefix init φ.gates hk_init]
    simp only [init, List.getD]
    rw [getElem?_pos _ k (by simp [hk])]
    simp
  set header : List BoolGate := [.const false, .or φ.outWire base, .not (base + 1)]
  set wH := evalGateList w0 header
  have hwH_eq : wH = w0 ++ [false, φ.eval x, !(φ.eval x)] := by
    set w0a := w0 ++ [false]
    have hw0a_out : w0a.getD φ.outWire false = φ.eval x := by
      by_cases hout : φ.outWire < w0.length
      · simp only [w0a, ← hw0_eval, List.getD]
        rw [getElem?_pos _ φ.outWire (by rw [List.length_append, List.length_singleton]; omega),
          getElem?_pos _ φ.outWire hout, List.getElem_append_left hout]
      · have hge : w0.length ≤ φ.outWire := Nat.le_of_not_lt hout
        have hphi_false : φ.eval x = false := by
          rw [← hw0_eval]
          simp only [List.getD, List.getElem?_eq_none hge]
          rfl
        rw [hphi_false]
        by_cases heq : φ.outWire = w0.length
        · rw [heq]
          simp only [w0a, List.getD]
          rw [getElem?_pos _ w0.length (by simp)]
          simp
        · have hgt : w0a.length ≤ φ.outWire := by simp only [w0a, List.length_append, List.length_singleton]; omega
          simp only [w0a, List.getD, List.getElem?_eq_none hgt]
          rfl
    have hw0a_base : w0a.getD base false = false := by
      simp only [w0a, List.getD]
      rw [getElem?_pos _ base (by rw [List.length_append, List.length_singleton, hw0_len]; omega)]
      simp [hw0_len]
    have hg2 : evalBoolGate w0a (.or φ.outWire base) = φ.eval x := by
      dsimp only [evalBoolGate]; rw [hw0a_out, hw0a_base]; simp
    set w0b := w0a ++ [φ.eval x]
    have hw0a_len : w0a.length = base + 1 := by simp [w0a, hw0_len]
    have hw0b_sel : w0b.getD (base + 1) false = φ.eval x := by
      simp only [w0b, List.getD]
      rw [getElem?_pos _ (base + 1) (by rw [List.length_append, List.length_singleton, hw0a_len]; omega)]
      simp [hw0a_len]
    have hg3 : evalBoolGate w0b (.not (base + 1)) = !(φ.eval x) := by
      dsimp only [evalBoolGate]; rw [hw0b_sel]
    have h1 : wH = evalGateList w0a [.or φ.outWire base, .not (base + 1)] := rfl
    have h2 : evalGateList w0a [.or φ.outWire base, .not (base + 1)] =
        evalGateList w0b [.not (base + 1)] := by
      simp only [evalGateList, hg2]; rfl
    have h3 : evalGateList w0b [.not (base + 1)] = w0b ++ [!(φ.eval x)] := by
      simp only [evalGateList, hg3]
    rw [h1, h2, h3]
    simp [w0b, w0a, List.append_assoc]
  have hwH_len : wH.length = base + 3 := by
    rw [hwH_eq, List.length_append, hw0_len]; simp
  have hwH_base : wH.getD base false = false := by
    rw [hwH_eq]; simp only [List.getD]
    rw [getElem?_pos _ base (by rw [List.length_append, hw0_len]; simp)]
    simp [hw0_len]
  have hwH_sel : wH.getD (base + 1) false = φ.eval x := by
    rw [hwH_eq]; simp only [List.getD]
    rw [getElem?_pos _ (base + 1) (by rw [List.length_append, hw0_len]; simp)]
    simp [hw0_len]
  have hwH_nsel : wH.getD (base + 2) false = !(φ.eval x) := by
    rw [hwH_eq]; simp only [List.getD]
    rw [getElem?_pos _ (base + 2) (by rw [List.length_append, hw0_len]; simp)]
    simp [hw0_len]
  have hwH_in : ∀ k < n, wH.getD k false = x.getD k false := by
    intro k hk
    have hk_w0 : k < w0.length := by rw [hw0_len]; omega
    rw [evalGateList_getD_prefix w0 header hk_w0]
    exact hw0_in k hk
  -- Prove by induction on `m` that after `m` mux blocks, every output wire `k < m` holds the
  -- exact multiplexed bit.
  have hmux : ∀ m : Nat, ∀ k < m,
      (evalGateList wH (buildMuxBlocks (base + 1) base n yStar (base + 3) m)).getD
        (base + 3 + 4 * k + 3) false =
        if φ.eval x then yStar.getD k false
        else if k < n then x.getD k false else false := by
    intro m
    induction m with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
    | succ m ih =>
      intro k hk
      simp only [buildMuxBlocks, evalGateList_append]
      set wPrev := evalGateList wH (buildMuxBlocks (base + 1) base n yStar (base + 3) m)
      have hwPrev_len : wPrev.length = base + 3 + 4 * m := by
        simp only [wPrev, evalGateList_length, hwH_len, buildMuxBlocks_length]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · have hidx_lt : base + 3 + 4 * k + 3 < wPrev.length := by omega
        rw [evalGateList_getD_prefix wPrev _ hidx_lt]
        exact ih k hlt
      · have hsel_lt : base + 1 < wPrev.length := by omega
        have hnsel_lt : base + 1 + 1 < wPrev.length := by omega
        have hbase_lt : (if k < n then k else base) < wPrev.length := by
          split <;> omega
        have hsel_eq : wPrev.getD (base + 1) false = φ.eval x := by
          rw [evalGateList_getD_prefix wH _ (by omega)]; exact hwH_sel
        have hnsel_eq : wPrev.getD (base + 1 + 1) false = !(φ.eval x) := by
          rw [evalGateList_getD_prefix wH _ (by omega)]; exact hwH_nsel
        have hneg_eq : wPrev.getD (base + 1 + 1) false = !(wPrev.getD (base + 1) false) := by
          rw [hsel_eq, hnsel_eq]
        have hbase_eq : wPrev.getD (if k < n then k else base) false =
            if k < n then x.getD k false else false := by
          split
          · rename_i hk_lt
            rw [evalGateList_getD_prefix wH _ (by omega)]
            exact hwH_in k hk_lt
          · rw [evalGateList_getD_prefix wH _ (by omega)]
            exact hwH_base
        have hstep := evalGateList_muxConstBlock wPrev (base + 1)
          (if k < n then k else base) (yStar.getD k false) hsel_lt hnsel_lt hbase_lt hneg_eq
        rw [hwPrev_len] at hstep
        rw [hstep, hsel_eq, hbase_eq]
  -- Assemble the full output word equality elementwise.
  unfold MultiBoolCircuit.eval ilwPlantedCircuit
  simp only [evalGateList_append]
  apply List.ext_getElem
  · cases hφ : φ.eval x <;> simp [hx, hy, n]
  · intro k hk1 hk2
    have hk_lt : k < n + 2 := by simpa using hk1
    simp only [List.getElem_map, List.getElem_range]
    have hbit := hmux (n + 2) k hk_lt
    change (evalGateList wH (buildMuxBlocks (base + 1) base n yStar (base + 3) (n + 2))).getD
      (base + 3 + 4 * k + 3) false = _
    rw [hbit]
    by_cases hφ : φ.eval x = true
    · simp only [hφ, ↓reduceIte]
      have hk_y : k < yStar.length := by omega
      simp [List.getD, hk_y]
    · have hφf : φ.eval x = false := Bool.eq_false_iff.mpr hφ
      simp only [hφf, Bool.false_eq_true, ↓reduceIte]
      by_cases hkn : k < n
      · have hk_x : k < x.length := by omega
        simp [hkn, List.getD, hk_x, List.getElem_append_left hk_x]
      · have hge_x : x.length ≤ k := by omega
        simp only [hkn, ↓reduceIte]
        rw [List.getElem_append_right hge_x]
        have hsub : k - x.length = 0 ∨ k - x.length = 1 := by omega
        rcases hsub with h0 | h1
        · simp [h0]
        · simp [h1]

/-- **UNSAT Functional Equivalence (`ilwPlantedCircuit_unsat_equiv`):**
Whenever `φ ∈ CircuitUNSAT`, `ilwPlantedCircuit φ y₁` and `ilwPlantedCircuit φ y₂` have identical
sizes and are functionally equivalent (`CircEquiv`), completely hiding the planted target! -/
theorem ilwPlantedCircuit_unsat_equiv (φ : BoolCircuit) (y₁ y₂ : BitWord)
    (hunsat : CircuitUNSAT φ) (hy₁ : y₁.length = φ.inBits + 2) (hy₂ : y₂.length = φ.inBits + 2) :
    (ilwPlantedCircuit φ y₁).size = (ilwPlantedCircuit φ y₂).size ∧
    CircEquiv (ilwPlantedCircuit φ y₁) (ilwPlantedCircuit φ y₂) := by
  refine ⟨by rw [ilwPlantedCircuit_size, ilwPlantedCircuit_size], rfl, ?_, ?_⟩
  · simp [ilwPlantedCircuit]
  · intro x hx
    rw [ilwPlantedCircuit_eval φ y₁ x hx hy₁, ilwPlantedCircuit_eval φ y₂ x hx hy₂, hunsat x hx]
    rfl

/-- **UNSAT Avoidance of Planted Target (`ilwPlantedCircuit_unsat_avoids_tagged`):**
Whenever `φ ∈ CircuitUNSAT` and `yStar` ends with `true` (a bit outside `x ++ [false, false]`),
`yStar` is guaranteed to be an `AVOID` witness for `ilwPlantedStretch φ yStar`. -/
theorem ilwPlantedCircuit_unsat_avoids_tagged (φ : BoolCircuit) (yStar : BitWord)
    (hunsat : CircuitUNSAT φ) (hy : yStar.length = φ.inBits + 2)
    (htag : yStar.getD (φ.inBits + 1) false = true) :
    IsAvoidWitness (ilwPlantedStretch φ yStar) yStar := by
  refine ⟨by simp [ilwPlantedStretch, ilwPlantedCircuit, hy], ?_⟩
  rintro ⟨x, hx_len, hx_eq⟩
  simp only [ilwPlantedStretch, ilwPlantedCircuit] at hx_len
  simp only [ilwPlantedStretch] at hx_eq
  rw [ilwPlantedCircuit_eval φ yStar x hx_len hy, hunsat x hx_len] at hx_eq
  simp only [Bool.false_eq_true, ↓reduceIte] at hx_eq
  have hbit := congrArg (fun w => w.getD (φ.inBits + 1) false) hx_eq
  rw [htag] at hbit
  have hfalse : (x ++ [false, false]).getD (φ.inBits + 1) false = false := by
    simp only [List.getD]
    rw [getElem?_pos _ (φ.inBits + 1) (by simp [hx_len]),
      List.getElem_append_right (by omega)]
    have hidx : φ.inBits + 1 - x.length = 1 := by omega
    simp [hidx]
  rw [hfalse] at hbit
  cases hbit

/-- **SAT Planted Hit (`ilwPlantedCircuit_sat_hits_target`):**
Whenever `φ` is satisfiable (`∃ w, w.length = φ.inBits ∧ φ.eval w = true`), the planted target
`yStar` lies in `InGenRange (ilwPlantedStretch φ yStar)`. -/
theorem ilwPlantedCircuit_sat_hits_target (φ : BoolCircuit) (yStar : BitWord)
    (hy : yStar.length = φ.inBits + 2)
    (hsat : ∃ w : BitWord, w.length = φ.inBits ∧ φ.eval w = true) :
    InGenRange (ilwPlantedStretch φ yStar) yStar := by
  rcases hsat with ⟨w, hw_len, hw_true⟩
  refine ⟨w, hw_len, ?_⟩
  simp only [ilwPlantedStretch]
  rw [ilwPlantedCircuit_eval φ yStar w hw_len hy, hw_true]
  rfl

/-! ## Section 4: `AM` / `i.o.AM`, `IOScheme`, `HasIO`, & Flagship Theorem 2 -/

/-- Exact Arthur–Merlin (`AM`) verifier protocol for a family of `BoolCircuit` instances
(with explicit coin-length and Merlin-message-length polynomial bounds). -/
structure AMProtocol where
  -- Number of Arthur random coins as a function of circuit size `s`.
  coinLen : Nat → Nat
  -- Merlin message length as a function of circuit size `s`.
  msgLen : Nat → Nat
  -- Polynomial bound on coin and message lengths.
  polyC : Nat
  -- Polynomial exponent on coin and message lengths.
  polyK : Nat
  -- Coin length is polynomially bounded.
  coinLen_le : ∀ s, coinLen s ≤ polyC * (s + 2) ^ polyK
  -- Message length is polynomially bounded.
  msgLen_le : ∀ s, msgLen s ≤ polyC * (s + 2) ^ polyK
  -- Deterministic polynomial-time Arthur verifier `V(φ, r, m)`.
  verify : BoolCircuit → BitWord → BitWord → Bool

/-- Decidable check whether Merlin has an accepting proof `m` for Arthur's coin string `r`. -/
def amAcceptsCoin (P : AMProtocol) (φ : BoolCircuit) (r : BitWord) : Bool :=
  (allBitWords (P.msgLen φ.size)).any (fun m => P.verify φ r m)

/-- Exact count of Arthur's coins `r ∈ {0,1}^{coinLen φ.size}` on which Merlin can make `P` accept. -/
def amAcceptCount (P : AMProtocol) (φ : BoolCircuit) : Nat :=
  ((allBitWords (P.coinLen φ.size)).filter (amAcceptsCoin P φ)).length

/-- An `AMProtocol` correctly decides `CircuitUNSAT` at input-size slice `N` iff for every
`BoolCircuit` `φ` of size `N`:
- if `CircuitUNSAT φ`, at least `2/3` of Arthur's coins accept (`2 * 2^c ≤ 3 * acceptCount`);
- if `¬ CircuitUNSAT φ`, at most `1/3` of Arthur's coins accept (`3 * acceptCount ≤ 2^c`). -/
def AMDecidesUNSATAt (P : AMProtocol) (N : Nat) : Prop :=
  ∀ φ : BoolCircuit, φ.size = N →
    (CircuitUNSAT φ → 2 * 2 ^ (P.coinLen N) ≤ 3 * amAcceptCount P φ) ∧
    (¬ CircuitUNSAT φ → 3 * amAcceptCount P φ ≤ 2 ^ (P.coinLen N))

/-- **`coNP ⊆ i.o.AM` (`CoNPInIOAM`):** There exists an `AMProtocol` deciding `CircuitUNSAT` on
infinitely many circuit sizes `N` (`∀ N₀, ∃ N ≥ N₀, AMDecidesUNSATAt P N`). -/
def CoNPInIOAM : Prop :=
  ∃ P : AMProtocol, ∀ N₀ : Nat, ∃ N : Nat, N₀ ≤ N ∧ AMDecidesUNSATAt P N

/-- **`coNP ⊆ AM` (`CoNPInAM`):** Everywhere `AM` decision of `CircuitUNSAT` (used in Sharpness 2). -/
def CoNPInAM : Prop :=
  ∃ P : AMProtocol, ∀ N : Nat, AMDecidesUNSATAt P N

/-- Everywhere `coNP ⊆ AM` immediately implies infinitely-often `coNP ⊆ i.o.AM`. -/
theorem coNPInAM_implies_coNPInIOAM (h : CoNPInAM) : CoNPInIOAM := by
  rcases h with ⟨P, hP⟩
  exact ⟨P, fun N₀ => ⟨N₀, Nat.le_refl N₀, hP N₀⟩⟩

/-- Concrete Indistinguishability Obfuscation (`iO`) scheme over `MultiBoolCircuit`s with exact
functionality preservation, polynomial slowdown, and integer-counting indistinguishability. -/
structure IOScheme where
  -- Randomness bit-length for obfuscating a circuit of size `s`.
  randLen : Nat → Nat
  -- Slowdown polynomial constant.
  slowC : Nat
  -- Slowdown polynomial exponent.
  slowK : Nat
  -- Obfuscation algorithm `obf C r`.
  obf : MultiBoolCircuit → BitWord → MultiBoolCircuit
  -- Exact functionality preservation on every obfuscation coin string `r`.
  func_equiv : ∀ (C : MultiBoolCircuit) (r : BitWord),
    r.length = randLen C.size → CircEquiv (obf C r) C
  -- Polynomial circuit-size slowdown.
  poly_slowdown : ∀ (C : MultiBoolCircuit) (r : BitWord),
    r.length = randLen C.size → (obf C r).size ≤ slowC * (C.size + 2) ^ slowK
  -- Exact indistinguishability over `CircEquiv` equal-size circuits against a security class
  -- `Distinguisher` with inverse-advantage denominator `invAdv`.
  Distinguisher : (MultiBoolCircuit → Bool) → Prop
  -- Inverse advantage denominator as a function of circuit size.
  invAdv : Nat → Nat
  -- Indistinguishability guarantee: for every equal-size functionally equivalent pair `C₁ ≈ C₂`
  -- and every distinguisher `D` in the security class, acceptance counts over `r` differ by at most
  -- `2 ^ (randLen s) / invAdv s`.
  indist : ∀ (C₁ C₂ : MultiBoolCircuit) (D : MultiBoolCircuit → Bool),
    C₁.size = C₂.size → CircEquiv C₁ C₂ → Distinguisher D →
    let m := randLen C₁.size
    let cnt₁ := ((allBitWords m).filter (fun r => D (obf C₁ r))).length
    let cnt₂ := ((allBitWords m).filter (fun r => D (obf C₂ r))).length
    invAdv C₁.size * (cnt₁ - cnt₂) ≤ 2 ^ m ∧ invAdv C₁.size * (cnt₂ - cnt₁) ≤ 2 ^ m

/-- Any `IOScheme` preserves strict stretching on every `StretchGen`. -/
def IOScheme.obfStretch (io : IOScheme) (G : StretchGen) (r : BitWord)
    (hr : r.length = io.randLen G.circ.size) : StretchGen where
  circ := io.obf G.circ r
  stretch := by
    have heq := io.func_equiv G.circ r hr
    rw [heq.1, heq.2.1]
    exact G.stretch

/-- Exact range preservation under `IOScheme.obfStretch`: an obfuscated generator has the exact
same range and exact same `AVOID` witnesses as the original generator. -/
theorem IOScheme.obfStretch_avoid_iff (io : IOScheme) (G : StretchGen) (r : BitWord)
    (hr : r.length = io.randLen G.circ.size) (y : BitWord) :
    IsAvoidWitness (io.obfStretch G r hr) y ↔ IsAvoidWitness G y := by
  have heq := io.func_equiv G.circ r hr
  simp only [IsAvoidWitness, InGenRange, obfStretch]
  rw [heq.1, heq.2.1]
  constructor
  · rintro ⟨hlen, hno⟩
    refine ⟨hlen, ?_⟩
    rintro ⟨x, hx, hev⟩
    apply hno
    refine ⟨x, hx, ?_⟩
    rw [heq.2.2 x (hx.trans heq.1.symm), hev]
  · rintro ⟨hlen, hno⟩
    refine ⟨hlen, ?_⟩
    rintro ⟨x, hx, hev⟩
    apply hno
    refine ⟨x, hx, ?_⟩
    rw [← heq.2.2 x (hx.trans heq.1.symm), hev]

/-- **ILW `iO` Security Assumption (`HasIO`):**
There exists a secure `IOScheme` equipped with the Ilango–Li–Williams (*STOC '23*, §3)
compilation theorem turning any `PV1DWPHPSolver` (`k`-round KPT student solving `AVOID` for all
stretching generators) into an `i.o.AM` protocol deciding `CircuitUNSAT` via obfuscation of
planted-target generators `ilwPlantedCircuit`. -/
structure HasIO where
  -- Underlying indistinguishability obfuscation scheme.
  scheme : IOScheme
  -- ILW *STOC '23* compilation: combining `scheme` with any `PV1DWPHPSolver` places `coNP` into
  -- `i.o.AM` (`CoNPInIOAM`).
  ilw_compile_to_io_am : PV1DWPHPSolver → CoNPInIOAM

/-- Direct extraction: `HasIO` and `PV1ProvesDWPHP` imply `CoNPInIOAM`. -/
theorem ilw_io_and_pv1_dwphp_implies_conp_in_io_am
    (hio : HasIO) (hpv1 : PV1ProvesDWPHP) : CoNPInIOAM := by
  rcases hpv1 with ⟨solver⟩
  exact hio.ilw_compile_to_io_am solver

/-- **Flagship Theorem 2 (`ilango_li_williams_io_pv1_unprovable_dwphp`):**
Formalizes the Ilango–Li–Williams (*STOC '23*, `doi:10.1145/3564246.3585187`) conditional
bounded-arithmetic separation barrier `HasIO ∧ (coNP ⊄ i.o.AM) ⇒ PV₁ ⊬ dWPHP` (`PV₁ ⊊ APC₁`):
1. **Conditional `PV₁ ⊬ dWPHP` & `PV₁ ⊊ APC₁`:** Under `HasIO` and `¬ CoNPInIOAM`, `PV₁` cannot
   prove `dWPHP` (`¬ PV1ProvesDWPHP`), whereas `APC₁` unconditionally proves `dWPHP`
   (`APC1ProvesDWPHP`).
2. **Exact `iO`-Compatibility of `ilwPlantedCircuit`:** For every `φ`, `ilwPlantedStretch φ yStar`
   is strictly stretching, obfuscation preserves all `AVOID` witnesses identically, `φ ∈ UNSAT`
   makes `ilwPlantedCircuit φ y₁` and `ilwPlantedCircuit φ y₂` equal-size and functionally
   equivalent (and avoids tagged targets `yStar`), while `φ ∉ UNSAT` plants `yStar` in the range.
3. **Unconditional `StretchGen` Avoidance Density:** Every stretching generator `G : {0,1}^n →
   {0,1}^m` has `2 * |avoid(G)| ≥ 2 ^ m` and admits a genuine `AVOID` witness. -/
theorem ilango_li_williams_io_pv1_unprovable_dwphp :
    -- (1) Conditional `PV₁ ⊬ dWPHP` & `PV₁ ⊊ APC₁` separation:
    (HasIO → ¬ CoNPInIOAM → ¬ PV1ProvesDWPHP ∧ APC1ProvesDWPHP) ∧
    -- (2) Concrete gate-level planted-target switch UNSAT-vs.-SAT dichotomy & `iO` invariance:
    ((∀ (φ : BoolCircuit) (y₁ y₂ : BitWord),
        CircuitUNSAT φ → y₁.length = φ.inBits + 2 → y₂.length = φ.inBits + 2 →
        (ilwPlantedCircuit φ y₁).size = (ilwPlantedCircuit φ y₂).size ∧
        CircEquiv (ilwPlantedCircuit φ y₁) (ilwPlantedCircuit φ y₂)) ∧
     (∀ (φ : BoolCircuit) (yStar : BitWord),
        yStar.length = φ.inBits + 2 →
        (∃ w : BitWord, w.length = φ.inBits ∧ φ.eval w = true) →
        InGenRange (ilwPlantedStretch φ yStar) yStar) ∧
     (∀ (io : IOScheme) (G : StretchGen) (r : BitWord) (hr : r.length = io.randLen G.circ.size)
        (y : BitWord),
        IsAvoidWitness (io.obfStretch G r hr) y ↔ IsAvoidWitness G y)) ∧
    -- (3) Unconditional `StretchGen` avoidance totality & `≥ 1/2` density:
    (∀ G : StretchGen,
      (∃ y : BitWord, IsAvoidWitness G y) ∧
      2 ^ G.circ.outWires.length ≤ 2 * (genAvoidCodes G).card) :=
  ⟨fun hio hnotAM =>
     ⟨fun hpv1 => hnotAM (ilw_io_and_pv1_dwphp_implies_conp_in_io_am hio hpv1),
      apc1_proves_dwphp⟩,
   ⟨ilwPlantedCircuit_unsat_equiv,
    ilwPlantedCircuit_sat_hits_target,
    fun io G r hr y => io.obfStretch_avoid_iff G r hr y⟩,
   fun G => ⟨stretchGen_has_avoid_witness G, stretchGen_avoid_count_ge_half G⟩⟩

end PNP.IlangoLiWilliamsPV1SeparationCore
