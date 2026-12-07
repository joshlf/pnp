/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gill77PPCompletenessAndClosuresCore

/-!
# Sharpness Contrasts and Executable Witnesses for Gill (1977)

This module proves three sharpness theorems showing that every structural ingredient in our
formalization of John Gill (1977), *"Computational Complexity of Probabilistic Turing Machines"*
(*SIAM J. Comput.* **6**(4):675–695, `doi:10.1137/0206049`; *STOC '74*, pp. 91–95,
`doi:10.1145/800119.803889`), is load-bearing, together with four `decide`-checked executable
witnesses:

1. **Why Gill's `= 1/2` Tie-Breaker Shift Is Essential (`gill77_naive_flip_fails_on_half_tie`):**
   On a concrete 2-coin `PP` machine `halfTieMachine` deciding `firstBitLang`, YES inputs accept
   `3/4 > 1/2` paths while NO inputs hit the exact `2/4 = 1/2` tie. Negating the output bit
   directly leaves the acceptance probability on NO inputs at `1 - 1/2 = 1/2 ≤ 1/2`, failing to
   decide `complLang firstBitLang`, whereas Gill's tie-breaker shift breaks the tie cleanly
   (`2/4 → 3/8 < 1/2 → 5/8 > 1/2` under 1-coin shift; `4/8 → 15/32 < 1/2 → 17/32 > 1/2` under the
   unconditional 2-coin shift).
2. **Why a Constant `BPP` Error Gap Is Essential (`gill77_vanishing_gap_reaches_pp`):**
   Relaxing `BPP`'s constant gap `α > 1/2` to a polynomial-coin vanishing gap
   `1/2 ± 2^{-p(|x|)}` (`InBPPVanishingGap`) collapses upward to all of `InPP` (and in particular
   contains the `PP`-complete language `MAJ_SAT`).
3. **Why Parsimonious Reductions Are Essential for `MAJ_SAT` (`gill77_nonparsimonious_breaks_maj`):**
   Ordinary equisatisfiability does not preserve majority counts in either direction:
   (a) adding one forced auxiliary variable (`addConstrainedAux`) preserves satisfiability for
   every well-formed `CNFFormula` and preserves `satCount`, yet flips the 3-variable YES instance
   `majYes3` (`5/8 > 1/2`) to a NO instance (`5/16 ≤ 1/2`);
   (b) relaxing a single Tseitin gate equivalence to a one-sided equisatisfiable clause flips a
   1-input NO-majority circuit (`1/2 ≤ 1/2`) into a false majority (`3/4 > 1/2`).
4. **Four `decide`-Checked Executable Witnesses:**
   - `gill77_tie_breaker_witness_decide` (exact 1-coin & 2-coin tie-breaker truth tables),
   - `gill77_zpp_rp_corp_witness_decide` (exact 2-coin `ZPP ↔ RP ∩ co-RP` Las Vegas truth table),
   - `gill77_tseitin_unique_extension_witness_decide` (exhaustive 8-entry unique-extension check
     for `AND`/`OR`/`NOT` Tseitin gadgets plus a multi-gate `BoolCirc` exact count match),
   - `gill77_majsat_threshold_witness_decide` (3-variable `MAJ_SAT` YES `5/8` vs NO `4/8` and
     `THRESHOLD_SAT` boundary checks through `encodeCNF`/`encodeThreshold`).
-/

namespace PNP.Gill77SharpnessAndWitnessTheorem

open PNP.Gill77ProbMachineModelCore
open PNP.Gill77ProbMachineAndClassesCore
open PNP.Gill77PPCompletenessAndClosuresCore

/-! ## Section 1: Sharpness Contrast 1 — Naive Output Flip Fails on Exact `1/2` Ties -/

/-- Simple concrete language accepting bitstrings whose first bit is `true`. -/
def firstBitLang (x : Word) : Bool :=
  x.getD 0 false

/-- Concrete 2-coin `ProbProg` deciding `firstBitLang` in `PP` with an exact `2/4 = 1/2` tie on
every NO input (and accepting `0^2 = [false, false]` on every input).
- If `x[0] = true`: evaluates `!(r₀ && r₁)` (`3/4` accepting coins).
- If `x[0] = false`: evaluates `!r₀` (`2/4 = 1/2` accepting coins). -/
def halfTieMachine : ProbProg :=
  ⟨.ite (.inBit 0)
      (.not (.and (.coinBit 0) (.coinBit 1)))
      (.not (.coinBit 0)),
   PolyBound.const 2⟩

/-- Naive output-bit negation of `halfTieMachine` without Gill's tie-breaker shift. -/
def naiveFlipMachine : ProbProg :=
  ⟨.not halfTieMachine.prog, halfTieMachine.coinBound⟩

/-- Gill 1-coin tie-breaker shift applied to `halfTieMachine` (valid because `0^2` accepts). -/
def shiftedOneCoinMachine : ProbProg :=
  ⟨.ite (.coinBit 0)
      (.ite (.coinAllFalse 1 halfTieMachine.coinBound) (.const false)
        (.shiftCoinsPoly (PolyBound.const 1)
          (.takeCoinsPoly halfTieMachine.coinBound halfTieMachine.prog)))
      (.shiftCoinsPoly (PolyBound.const 1)
        (.takeCoinsPoly halfTieMachine.coinBound halfTieMachine.prog)),
   (PolyBound.const 1).add halfTieMachine.coinBound⟩

/-- Flipped Gill 1-coin tie-breaker machine deciding `complLang firstBitLang`. -/
def shiftedOneCoinFlipMachine : ProbProg :=
  ⟨.not shiftedOneCoinMachine.prog, shiftedOneCoinMachine.coinBound⟩

/-- Exact acceptance count of `halfTieMachine`: `3` when `firstBitLang x = true`, `2` otherwise. -/
theorem halfTieMachine_accCount (x : Word) :
    halfTieMachine.accCount x = if firstBitLang x then 3 else 2 := by
  have hc : halfTieMachine.coins x.length = 2 := by
    simp [ProbProg.coins, halfTieMachine, PolyBound.eval_const]
  unfold ProbProg.accCount firstBitLang
  rw [hc]
  cases hx : x.getD 0 false
  · have hval : ∀ r : Fin (2 ^ 2),
        halfTieMachine.prog.eval x (bitsOfFin 2 r) = !((bitsOfFin 2 r).getD 0 false) := by
      intro r; simp only [halfTieMachine, WordProg.eval, hx]; rfl
    simp_rw [hval]
    decide
  · have hval : ∀ r : Fin (2 ^ 2),
        halfTieMachine.prog.eval x (bitsOfFin 2 r) =
          !((bitsOfFin 2 r).getD 0 false && (bitsOfFin 2 r).getD 1 false) := by
      intro r; simp only [halfTieMachine, WordProg.eval, hx]; rfl
    simp_rw [hval]
    decide

/-- Exact acceptance probability of `halfTieMachine`: `3/4` on YES, exact `1/2` tie on NO. -/
theorem halfTieMachine_accProb (x : Word) :
    halfTieMachine.accProb x = if firstBitLang x then (3 / 4 : ℚ) else (1 / 2 : ℚ) := by
  unfold ProbProg.accProb
  rw [halfTieMachine_accCount x]
  have hc : halfTieMachine.coins x.length = 2 := by
    simp [ProbProg.coins, halfTieMachine, PolyBound.eval_const]
  rw [hc]
  cases firstBitLang x <;> norm_num

/-- `halfTieMachine` accepts the all-zeros coin string `[false, false]` on every input `x`. -/
theorem halfTieMachine_accepts_zeros (x : Word) :
    halfTieMachine.prog.eval x (List.replicate (halfTieMachine.coins x.length) false) = true := by
  have hc : halfTieMachine.coins x.length = 2 := by
    simp [ProbProg.coins, halfTieMachine, PolyBound.eval_const]
  rw [hc]
  simp only [halfTieMachine, WordProg.eval, List.replicate, List.getD_cons_zero,
    List.getD_cons_succ]
  cases x.getD 0 false <;> rfl

/-- Exact acceptance probability of `naiveFlipMachine`: `1/4` on YES, STILL `1/2` on NO! -/
theorem naiveFlipMachine_accProb (x : Word) :
    naiveFlipMachine.accProb x = if firstBitLang x then (1 / 4 : ℚ) else (1 / 2 : ℚ) := by
  have h1 : naiveFlipMachine.accProb x = 1 - halfTieMachine.accProb x :=
    ProbProg.accProb_not halfTieMachine x
  rw [h1, halfTieMachine_accProb x]
  cases firstBitLang x <;> norm_num

/-- **Sharpness Contrast 1 (`gill77_naive_flip_fails_on_half_tie`):**
`halfTieMachine` validly decides `firstBitLang` in `InPP`, yet naively negating its output bit
(`naiveFlipMachine`) FAILS to decide `complLang firstBitLang` in `InPP` because on `x = [false]`
the exact `1/2` tie maps to `1 - 1/2 = 1/2 ≤ 1/2`. In contrast, Gill's 1-coin tie-breaker shift
followed by negation gives `5/8 > 1/2` on `x = [false]` and `3/8 ≤ 1/2` on `x = [true]`, deciding
`complLang firstBitLang` cleanly. -/
theorem gill77_naive_flip_fails_on_half_tie :
    (∀ x : Word, firstBitLang x = true ↔ (1 / 2 : ℚ) < halfTieMachine.accProb x) ∧
    halfTieMachine.accProb [false] = 1 / 2 ∧
    naiveFlipMachine.accProb [false] = 1 / 2 ∧
    ¬(∀ x : Word, complLang firstBitLang x = true ↔ (1 / 2 : ℚ) < naiveFlipMachine.accProb x) ∧
    shiftedOneCoinFlipMachine.accProb [false] = 5 / 8 ∧
    shiftedOneCoinFlipMachine.accProb [true] = 3 / 8 ∧
    (∀ x : Word, complLang firstBitLang x = true ↔
      (1 / 2 : ℚ) < shiftedOneCoinFlipMachine.accProb x) := by
  have hM : ∀ x : Word, firstBitLang x = true ↔ (1 / 2 : ℚ) < halfTieMachine.accProb x := by
    intro x
    rw [halfTieMachine_accProb x]
    cases firstBitLang x <;> norm_num
  have hsh : ∀ x : Word,
      shiftedOneCoinMachine.accProb x = if firstBitLang x then (5 / 8 : ℚ) else (3 / 8 : ℚ) := by
    intro x
    have h1 := pp_one_coin_shift_of_zero_accepts halfTieMachine x (halfTieMachine_accepts_zeros x)
    have heq : shiftedOneCoinMachine.accProb x =
        ((2 * halfTieMachine.accCount x - 1 : Nat) : ℚ) /
          (2 ^ (halfTieMachine.coins x.length + 1) : ℚ) := h1
    rw [heq, halfTieMachine_accCount x]
    have hc : halfTieMachine.coins x.length = 2 := by
      simp [ProbProg.coins, halfTieMachine, PolyBound.eval_const]
    rw [hc]
    cases firstBitLang x <;> norm_num
  have hshFlip : ∀ x : Word,
      shiftedOneCoinFlipMachine.accProb x = if firstBitLang x then (3 / 8 : ℚ) else (5 / 8 : ℚ) := by
    intro x
    have h1 : shiftedOneCoinFlipMachine.accProb x = 1 - shiftedOneCoinMachine.accProb x :=
      ProbProg.accProb_not shiftedOneCoinMachine x
    rw [h1, hsh x]
    cases firstBitLang x <;> norm_num
  refine ⟨hM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [halfTieMachine_accProb, firstBitLang]
  · simp [naiveFlipMachine_accProb, firstBitLang]
  · intro hbad
    have h1 := (hbad [false]).mp (by decide : complLang firstBitLang [false] = true)
    have h2 : naiveFlipMachine.accProb [false] = 1 / 2 := by
      simp [naiveFlipMachine_accProb, firstBitLang]
    linarith
  · simp [hshFlip, firstBitLang]
  · simp [hshFlip, firstBitLang]
  · intro x
    rw [hshFlip x]
    simp only [complLang]
    cases firstBitLang x <;> norm_num

/-! ## Section 2: Sharpness Contrast 2 — Vanishing Error Gap Collapses `BPP` to `PP` -/

/-- Bounded-error probabilistic class with an exponentially vanishing input-length-dependent gap
`1/2 ± 2^{-p(|x|)}`: YES inputs accept with probability `≥ 1/2 + 2^{-p(|x|)}` and NO inputs
accept with probability `≤ 1/2 - 2^{-p(|x|)}`. -/
def InBPPVanishingGap (L : Word → Bool) : Prop :=
  ∃ (M : ProbProg) (gapBound : PolyBound), ∀ x : Word,
    (L x = true → (1 / 2 : ℚ) + 1 / (2 ^ gapBound.eval x.length : ℚ) ≤ M.accProb x) ∧
    (L x = false → M.accProb x ≤ (1 / 2 : ℚ) - 1 / (2 ^ gapBound.eval x.length : ℚ))

/-- **Sharpness Contrast 2 (`gill77_vanishing_gap_reaches_pp`):**
Relaxing `BPP`'s constant gap `α > 1/2` to a vanishing gap `1/2 ± 2^{-p(|x|)}` reaches ALL of
`PP` (`InBPPVanishingGap L ↔ InPP L`), and in particular admits the `PP`-complete language
`MAJ_SAT`. This shows why a non-vanishing (constant or `1/poly`) error gap is essential to
distinguish `BPP` from `PP`. -/
theorem gill77_vanishing_gap_reaches_pp (L : Word → Bool) :
    InBPPVanishingGap L ↔ InPP L := by
  constructor
  · rintro ⟨M, gapBound, hM⟩
    refine ⟨M, fun x => ?_⟩
    have hgap : (0 : ℚ) < 1 / (2 ^ gapBound.eval x.length : ℚ) := by positivity
    constructor
    · intro hLt
      linarith [(hM x).1 hLt]
    · intro hgt
      by_contra hne
      have hLf : L x = false := Bool.eq_false_iff.mpr hne
      linarith [(hM x).2 hLf]
  · intro hPP
    rcases hPP with ⟨M, hM⟩
    set m1Bound : PolyBound := M.coinBound.add (PolyBound.const 1)
    set M1 : ProbProg := ⟨.takeCoinsPoly M.coinBound M.prog, m1Bound⟩
    set cBound : PolyBound := (PolyBound.const 2).add m1Bound
    set M' : ProbProg :=
      ⟨.ite (.coinBit 0)
          (.ite (.coinBit 1) (.const false) (.not (.coinAllFalse 2 m1Bound)))
          (.shiftCoinsPoly (PolyBound.const 2) (.takeCoinsPoly m1Bound M1.prog)),
       cBound⟩
    refine ⟨M', cBound, fun x => ?_⟩
    have hshift := pp_tie_breaker_shift M x
    set m := M1.coins x.length
    have hprob : M'.accProb x =
        ((2 * M1.accCount x + (2 ^ m - 1) : Nat) : ℚ) / (2 ^ (m + 2) : ℚ) := hshift.1
    have hgap_le : m + 2 ≤ cBound.eval x.length := by
      have h := PolyBound.eval_add_ge (PolyBound.const 2) m1Bound x.length
      rw [PolyBound.eval_const] at h
      change 2 + m ≤ cBound.eval x.length at h
      omega
    have hinv_le : 1 / (2 ^ cBound.eval x.length : ℚ) ≤ 1 / (2 ^ (m + 2) : ℚ) := by
      have hpow : (2 ^ (m + 2) : ℚ) ≤ (2 ^ cBound.eval x.length : ℚ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hgap_le
      have hpos : (0 : ℚ) < (2 ^ (m + 2) : ℚ) := by positivity
      exact one_div_le_one_div_of_le hpos hpow
    have hhalf_eq : (1 / 2 : ℚ) = (2 ^ (m + 1) : ℚ) / (2 ^ (m + 2) : ℚ) := by
      have hpos : (2 ^ (m + 1) : ℚ) ≠ 0 := by positivity
      have hpow2 : (2 ^ (m + 2) : ℚ) = 2 * (2 ^ (m + 1) : ℚ) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring
      rw [hpow2]
      field_simp [hpos]
    constructor
    · intro hLt
      have hgt : (1 / 2 : ℚ) < M'.accProb x := hshift.2.1 ((hM x).mp hLt)
      rw [hprob, hhalf_eq] at hgt
      have hpos : (0 : ℚ) < (2 ^ (m + 2) : ℚ) := by positivity
      have hltQ : (2 ^ (m + 1) : ℚ) < ((2 * M1.accCount x + (2 ^ m - 1) : Nat) : ℚ) := by
        exact (div_lt_div_iff_of_pos_right hpos).mp hgt
      have hltN : 2 ^ (m + 1) < 2 * M1.accCount x + (2 ^ m - 1) := by
        exact_mod_cast hltQ
      have hgeN : 2 ^ (m + 1) + 1 ≤ 2 * M1.accCount x + (2 ^ m - 1) := by omega
      have hgeQ : (2 ^ (m + 1) : ℚ) + 1 ≤ ((2 * M1.accCount x + (2 ^ m - 1) : Nat) : ℚ) := by
        exact_mod_cast hgeN
      have hstep : (1 / 2 : ℚ) + 1 / (2 ^ (m + 2) : ℚ) ≤ M'.accProb x := by
        rw [hprob, hhalf_eq, ← add_div]
        exact div_le_div_of_nonneg_right hgeQ (le_of_lt hpos)
      linarith
    · intro hLf
      have hle : M.accProb x ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt
        have hLt := (hM x).mpr hgt
        rw [hLf] at hLt; cases hLt
      have hlt : M'.accProb x < 1 / 2 := hshift.2.2 hle
      rw [hprob, hhalf_eq] at hlt
      have hpos : (0 : ℚ) < (2 ^ (m + 2) : ℚ) := by positivity
      have hltQ : ((2 * M1.accCount x + (2 ^ m - 1) : Nat) : ℚ) < (2 ^ (m + 1) : ℚ) := by
        exact (div_lt_div_iff_of_pos_right hpos).mp hlt
      have hltN : 2 * M1.accCount x + (2 ^ m - 1) < 2 ^ (m + 1) := by
        exact_mod_cast hltQ
      have hleN : 2 * M1.accCount x + (2 ^ m - 1) + 1 ≤ 2 ^ (m + 1) := by omega
      have hleQ : ((2 * M1.accCount x + (2 ^ m - 1) : Nat) : ℚ) ≤ (2 ^ (m + 1) : ℚ) - 1 := by
        have h' : ((2 * M1.accCount x + (2 ^ m - 1) : Nat) : ℚ) + 1 ≤ (2 ^ (m + 1) : ℚ) := by
          exact_mod_cast hleN
        linarith
      have hstep : M'.accProb x ≤ (1 / 2 : ℚ) - 1 / (2 ^ (m + 2) : ℚ) := by
        rw [hprob, hhalf_eq, ← sub_div]
        exact div_le_div_of_nonneg_right hleQ (le_of_lt hpos)
      linarith

/-- Corollary: `MAJ_SAT` lies in `InBPPVanishingGap`. -/
theorem majsat_in_bpp_vanishing_gap : InBPPVanishingGap MAJ_SAT :=
  (gill77_vanishing_gap_reaches_pp MAJ_SAT).mpr majsat_in_pp

/-! ## Section 3: Sharpness Contrast 3 — Non-Parsimonious Reductions Break `MAJ_SAT` -/

/-- Concrete 3-variable `MAJ_SAT` YES formula `(x₀ ∨ x₁) ∧ (x₀ ∨ x₁ ∨ x₂)`? Even simpler:
`(x₀ ∨ x₁) ∧ (x₀ ∨ ¬x₁ ∨ x₂)` has `5` satisfying assignments out of `8`:
- `x₀ = true`: all `4` values of `(x₁, x₂)` satisfy both clauses;
- `x₀ = false, x₁ = true`: requires `x₂ = true` (`1` assignment);
- `x₀ = false, x₁ = false`: fails clause 1 (`0` assignments).
Total `satCount = 5`, `2 * 5 = 10 > 8 = 2^3`. -/
def majYes3 : CNFFormula :=
  ⟨3, [[Lit.pos 0, Lit.pos 1], [Lit.pos 0, Lit.negLit 1, Lit.pos 2]]⟩

/-- Concrete 3-variable `MAJ_SAT` NO formula `[Lit.pos 0]` (`x₀`): exactly `4` of `8` assignments
satisfy it (`2 * 4 = 8 ≤ 8`, exact `1/2` boundary). -/
def majNo3 : CNFFormula :=
  ⟨3, [[Lit.pos 0]]⟩

/-- `majYes3` is well-formed. -/
theorem majYes3_wellFormed : majYes3.WellFormed := by
  intro c hc l hl
  simp only [majYes3, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl <;>
    (simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl;
     rcases hl with rfl | rfl | rfl <;> simp [majYes3, Lit.pos, Lit.negLit])

/-- `majNo3` is well-formed. -/
theorem majNo3_wellFormed : majNo3.WellFormed := by
  intro c hc l hl
  simp only [majNo3, List.mem_cons, List.mem_nil_iff, or_false] at hc
  subst hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  subst hl; simp [majNo3, Lit.pos]

/-- Non-parsimonious equisatisfiable transformation adding one constrained auxiliary variable
`y = x_{φ.numVars}` forced to `true` via the unit clause `[Lit.pos φ.numVars]`. It preserves
satisfiability AND exact `satCount` for every well-formed CNF, halving the acceptance density. -/
def addConstrainedAux (φ : CNFFormula) : CNFFormula :=
  ⟨φ.numVars + 1, [Lit.pos φ.numVars] :: φ.clauses⟩

/-- `addConstrainedAux φ` is well-formed whenever `φ` is well-formed. -/
theorem addConstrainedAux_wellFormed {φ : CNFFormula} (hwf : φ.WellFormed) :
    (addConstrainedAux φ).WellFormed := by
  intro c hc l hl
  simp only [addConstrainedAux, List.mem_cons] at hc
  rcases hc with rfl | hc'
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    subst hl; simp [addConstrainedAux, Lit.pos]
  · have := hwf c hc' l hl; dsimp [addConstrainedAux]; omega

/-- `addConstrainedAux φ` is equisatisfiable with `φ` for EVERY well-formed `CNFFormula`. -/
theorem addConstrainedAux_equisatisfiable {φ : CNFFormula} (hwf : φ.WellFormed) :
    (∃ α : Nat → Bool, (addConstrainedAux φ).eval α = true) ↔
    (∃ α : Nat → Bool, φ.eval α = true) := by
  constructor
  · rintro ⟨α, hα⟩
    simp only [CNFFormula.eval, addConstrainedAux, List.all_cons, Bool.and_eq_true] at hα
    exact ⟨α, hα.2⟩
  · rintro ⟨α, hα⟩
    refine ⟨fun i => if i = φ.numVars then true else α i, ?_⟩
    simp only [CNFFormula.eval, addConstrainedAux, List.all_cons, Bool.and_eq_true]
    constructor
    · simp [Clause.eval, Lit.eval, Lit.pos]
    · have hcongr : φ.eval (fun i => if i = φ.numVars then true else α i) = φ.eval α :=
        CNFFormula.eval_congr hwf (fun i hi => by simp [Nat.ne_of_lt hi])
      simpa [CNFFormula.eval] using hcongr.trans hα

/-- Exact `satCount` preservation: `addConstrainedAux φ` keeps the same number of satisfying
assignments while doubling the total assignment space `2^{numVars + 1}`. -/
theorem addConstrainedAux_satCount {φ : CNFFormula} (hwf : φ.WellFormed) :
    satCount (addConstrainedAux φ) = satCount φ := by
  have hwf' : (addConstrainedAux φ).WellFormed := addConstrainedAux_wellFormed hwf
  have hcard_eq : ∀ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
      (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ a, P a ↔ Q (e a)) → (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    intro α β _ _ e P Q _ _ hPQ
    exact Finset.card_bij (fun a _ => e a)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ a).mp (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun b hb => ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hPQ (e.symm b)).mpr (by simpa using (Finset.mem_filter.mp hb).2)⟩, e.apply_symm_apply b⟩)
  have hLHS : satCount (addConstrainedAux φ) =
      (Finset.univ.filter fun r : Fin (2 ^ (φ.numVars + 1)) =>
        (addConstrainedAux φ).eval (fun i => (bitsOfFin (φ.numVars + 1) r).getD i false) = true).card := by
    change (Finset.univ.filter fun r : Fin (2 ^ (φ.numVars + 1)) =>
      (addConstrainedAux φ).eval (fun i => r.val.testBit i) = true).card = _
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    have heq : (addConstrainedAux φ).eval (fun i => r.val.testBit i) =
        (addConstrainedAux φ).eval (fun i => (bitsOfFin (φ.numVars + 1) r).getD i false) :=
      CNFFormula.eval_congr hwf' (fun i hi => by
        have hi' : i < φ.numVars + 1 := hi
        simp only [bitsOfFin_getD, hi', ↓reduceIte])
    rw [heq]
  have hRHS : satCount φ =
      (Finset.univ.filter fun u : Fin (2 ^ φ.numVars) =>
        φ.eval (fun i => (bitsOfFin φ.numVars u).getD i false) = true).card := by
    unfold satCount
    refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
    have heq : φ.eval (fun i => u.val.testBit i) =
        φ.eval (fun i => (bitsOfFin φ.numVars u).getD i false) :=
      CNFFormula.eval_congr hwf (fun i hi => by simp only [bitsOfFin_getD, hi, ↓reduceIte])
    rw [heq]
  rw [hLHS, hRHS]
  have hbij := hcard_eq (splitCoinEquiv φ.numVars 1)
    (fun r : Fin (2 ^ (φ.numVars + 1)) =>
      (addConstrainedAux φ).eval (fun i => (bitsOfFin (φ.numVars + 1) r).getD i false) = true)
    (fun p : Fin (2 ^ φ.numVars) × Fin (2 ^ 1) =>
      (addConstrainedAux φ).eval
        (fun i => (bitsOfFin φ.numVars p.1 ++ bitsOfFin 1 p.2).getD i false) = true)
    (fun r => by
      have hr : r = (splitCoinEquiv φ.numVars 1).symm (splitCoinEquiv φ.numVars 1 r) := by simp
      conv_lhs => rw [hr, bitsOfFin_splitCoinEquiv_symm])
  rw [hbij]
  have hb0 : bitsOfFin 1 ⟨0, by decide⟩ = [false] := by decide
  have hb1 : bitsOfFin 1 ⟨1, by decide⟩ = [true] := by decide
  set S := Finset.univ.filter fun u : Fin (2 ^ φ.numVars) =>
    φ.eval (fun i => (bitsOfFin φ.numVars u).getD i false) = true
  have hpart :
      (Finset.univ.filter fun p : Fin (2 ^ φ.numVars) × Fin (2 ^ 1) =>
        (addConstrainedAux φ).eval
          (fun i => (bitsOfFin φ.numVars p.1 ++ bitsOfFin 1 p.2).getD i false) = true) =
      S ×ˢ {(⟨1, by decide⟩ : Fin (2 ^ 1))} := by
    ext ⟨u, b⟩
    have hlen_u : (bitsOfFin φ.numVars u).length = φ.numVars := bitsOfFin_length _ _
    have hget_n : ∀ bs : Word, (bitsOfFin φ.numVars u ++ bs).getD φ.numVars false = bs.getD 0 false := by
      intro bs
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen_u, Nat.sub_self]
    have hcongr : ∀ bs : Word,
        φ.eval (fun i => (bitsOfFin φ.numVars u ++ bs).getD i false) =
        φ.eval (fun i => (bitsOfFin φ.numVars u).getD i false) := fun bs =>
      CNFFormula.eval_congr hwf (fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)])
    rcases b with ⟨bv, hbv⟩
    rcases bv with _ | _ | bv
    · simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_product,
        Finset.mem_singleton, hb0, addConstrainedAux, CNFFormula.eval, List.all_cons,
        Bool.and_eq_true, Clause.eval, Lit.eval, Lit.pos, List.any_cons, List.any_nil,
        Bool.or_false, hget_n, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte,
        false_and, Fin.mk.injEq, show (0 : Nat) ≠ 1 by decide, and_false]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, hb1, and_true]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [addConstrainedAux, CNFFormula.eval, List.all_cons, Bool.and_eq_true,
        Clause.eval, Lit.eval, Lit.pos, List.any_cons, List.any_nil, Bool.or_false,
        hget_n, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, true_and]
      exact ⟨fun h => by simpa [CNFFormula.eval] using (hcongr [true]).symm.trans h,
        fun h => by simpa [CNFFormula.eval] using (hcongr [true]).trans h⟩
    · omega
  rw [hpart, Finset.card_product, Finset.card_singleton, Nat.mul_one]

/-- Concrete 1-input, 1-gate `NOT` circuit (`out = !x₀`, `accCount = 1` of `2`, NO majority). -/
def notGateCirc : BoolCirc :=
  ⟨1, [.not 0], 1⟩

/-- Non-parsimonious one-sided relaxation of `notGateCirc`: keeps only the clause `[x₀, w]`
(dropping `[¬x₀, ¬w]`, which allows `w = true` when `x₀ = true`), leaving an equisatisfiable CNF
whose `satCount` inflates from `1/4` (and `1/2` circuit majority) to `3/4 > 1/2`! -/
def nonParsimoniousNotCNF : CNFFormula :=
  ⟨2, [[Lit.pos 0, Lit.pos 1]]⟩

/-- `nonParsimoniousNotCNF` is well-formed. -/
theorem nonParsimoniousNotCNF_wellFormed : nonParsimoniousNotCNF.WellFormed := by
  intro c hc l hl
  simp only [nonParsimoniousNotCNF, List.mem_cons, List.mem_nil_iff, or_false] at hc
  subst hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  rcases hl with rfl | rfl <;> simp [nonParsimoniousNotCNF, Lit.pos]

/-- **Sharpness Contrast 3 (`gill77_nonparsimonious_breaks_maj`):**
Ordinary equisatisfiability breaks `MAJ_SAT` in both directions:
1. For EVERY well-formed `φ`, `addConstrainedAux φ` is equisatisfiable with `φ` and keeps
   `satCount (addConstrainedAux φ) = satCount φ`, yet it flips `majYes3` (`5/8 > 1/2`,
   `MAJ_SAT = true`) to a NO instance (`5/16 ≤ 1/2`, `MAJ_SAT = false`).
2. Relaxing the parsimonious Tseitin encoding of `notGateCirc` (`accCount = 1` of `2`,
   `MAJ_SAT (encodeCNF (padMajCNF (tseitinCNF notGateCirc) 1)) = false`) to the equisatisfiable
   one-sided clause `nonParsimoniousNotCNF` inflates `satCount` to `3/4 > 1/2` (`MAJ_SAT = true`).
Hence parsimonious unique-extension Tseitin compilation is structurally indispensable for `PP`. -/
theorem gill77_nonparsimonious_breaks_maj :
    (∀ φ : CNFFormula, φ.WellFormed →
      ((∃ α, (addConstrainedAux φ).eval α = true) ↔ (∃ α, φ.eval α = true)) ∧
      satCount (addConstrainedAux φ) = satCount φ) ∧
    MAJ_SAT (encodeCNF majYes3) = true ∧
    MAJ_SAT (encodeCNF (addConstrainedAux majYes3)) = false ∧
    notGateCirc.accCount = 1 ∧
    satCount (tseitinCNF notGateCirc) = 1 ∧
    MAJ_SAT (encodeCNF (padMajCNF (tseitinCNF notGateCirc) 1)) = false ∧
    satCount nonParsimoniousNotCNF = 3 ∧
    MAJ_SAT (encodeCNF nonParsimoniousNotCNF) = true := by
  refine ⟨fun φ hwf => ⟨addConstrainedAux_equisatisfiable hwf, addConstrainedAux_satCount hwf⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold MAJ_SAT
    rw [decodeCNF_encodeCNF majYes3_wellFormed]
    decide
  · unfold MAJ_SAT
    rw [decodeCNF_encodeCNF (addConstrainedAux_wellFormed majYes3_wellFormed)]
    have hcnt : satCount (addConstrainedAux majYes3) = 5 := by
      rw [addConstrainedAux_satCount majYes3_wellFormed]
      decide
    have hnv : (addConstrainedAux majYes3).numVars = 4 := rfl
    dsimp only
    rw [hcnt, hnv]
    decide
  · decide
  · decide
  · unfold MAJ_SAT
    have hwfC : notGateCirc.WellFormed := by
      refine ⟨?_, by decide⟩
      intro i hi
      simp only [notGateCirc, List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simp [notGateCirc, Gate.WellFormed]
    have hwfT : (tseitinCNF notGateCirc).WellFormed := tseitinCNF_wellFormed hwfC
    have hwfP : (padMajCNF (tseitinCNF notGateCirc) 1).WellFormed :=
      padMajCNF_wellFormed hwfT (by decide) (by decide)
    rw [decodeCNF_encodeCNF hwfP]
    have hnv : (tseitinCNF notGateCirc).numVars = 2 := rfl
    have hcnt : satCount (padMajCNF (tseitinCNF notGateCirc) 1) = 4 := by
      have hp := padMajCNF_satCount hwfT (m := 1) (by decide) (by decide)
      have hts : satCount (tseitinCNF notGateCirc) = 1 := by decide
      rw [hts, hnv] at hp
      exact hp
    have hnum : (padMajCNF (tseitinCNF notGateCirc) 1).numVars = 3 := rfl
    dsimp only
    rw [hcnt, hnum]
    decide
  · decide
  · unfold MAJ_SAT
    rw [decodeCNF_encodeCNF nonParsimoniousNotCNF_wellFormed]
    decide

/-! ## Section 4: Executable `decide`-Checked Witnesses -/

/-- Concrete 1-coin `RP` machine for `firstBitLang`: accepts on `x[0] = true ∧ r[0] = true`
(`1/2` on YES, `0` on NO). -/
def rpWitness : ProbProg :=
  ⟨.and (.inBit 0) (.coinBit 0), PolyBound.const 1⟩

/-- Concrete 1-coin `co-RP` machine for `firstBitLang` (i.e., `RP` for `complLang firstBitLang`):
accepts on `x[0] = false ∧ r[0] = true` (`1/2` on NO, `0` on YES). -/
def corpWitness : ProbProg :=
  ⟨.and (.not (.inBit 0)) (.coinBit 0), PolyBound.const 1⟩

/-- Count coin paths on which `Z : ZPPProg` produces a given ternary outcome `out : ZPPOut`. -/
def zppOutcomeCount (Z : ZPPProg) (x : Word) (out : ZPPOut) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ Z.coinBound.eval x.length) =>
    Z.evalOut x (bitsOfFin (Z.coinBound.eval x.length) r) = out).card

/-- Concrete 2-coin Las Vegas `ZPPProg` compiled from `rpWitness` and `corpWitness` via the exact
`ZPP = RP ∩ co-RP` construction of `gill77_zpp_eq_rp_inter_corp`. -/
def zppWitness : ZPPProg :=
  ⟨.takeCoinsPoly rpWitness.coinBound rpWitness.prog,
   .shiftCoinsPoly rpWitness.coinBound (.takeCoinsPoly corpWitness.coinBound corpWitness.prog),
   rpWitness.coinBound.add corpWitness.coinBound⟩

/-- Structurally recursive Boolean truth-table mirror of `halfTieMachine` on input bit `x₀` and
2-bit coin pair `(r₀, r₁)`. -/
def halfTieBool (x₀ r₀ r₁ : Bool) : Bool :=
  if x₀ then !(r₀ && r₁) else !r₀

/-- Structurally recursive Boolean truth-table mirror of Gill's 1-coin tie-breaker shift on
`halfTieBool`: rejects only when `sel = true ∧ r₀ = false ∧ r₁ = false`. -/
def shiftedOneCoinBool (x₀ sel r₀ r₁ : Bool) : Bool :=
  if sel then
    if !r₀ && !r₁ then false else halfTieBool x₀ r₀ r₁
  else halfTieBool x₀ r₀ r₁

/-- Structurally recursive Boolean truth-table mirror of Gill's unconditional 2-coin tie-breaker
shift on `(b₀, b₁, r₀, r₁)` (total `16` paths). -/
def shiftedTwoCoinBool (x₀ b₀ b₁ r₀ r₁ : Bool) : Bool :=
  if b₀ then
    if b₁ then false else !(!r₀ && !r₁)
  else halfTieBool x₀ r₀ r₁

/-- Structurally recursive Boolean truth-table mirror of the 2-coin Las Vegas `ZPP = RP ∩ co-RP`
combiner (`r₀` drives `rpWitness`, `r₁` drives `corpWitness`). -/
def zppCombinerBool (x₀ r₀ r₁ : Bool) : ZPPOut :=
  if x₀ && r₀ then .accept
  else if !x₀ && r₁ then .reject
  else .dunno

/-- Count accepting entries of a 2-coin Boolean truth table. -/
def count2 (f : Bool → Bool → Bool) : Nat :=
  (Finset.univ.filter fun p : Bool × Bool => f p.1 p.2 = true).card

/-- Count accepting entries of a 3-coin Boolean truth table. -/
def count3 (f : Bool → Bool → Bool → Bool) : Nat :=
  (Finset.univ.filter fun p : Bool × Bool × Bool => f p.1 p.2.1 p.2.2 = true).card

/-- Count accepting entries of a 4-coin Boolean truth table. -/
def count4 (f : Bool → Bool → Bool → Bool → Bool) : Nat :=
  (Finset.univ.filter fun p : Bool × Bool × Bool × Bool => f p.1 p.2.1 p.2.2.1 p.2.2.2 = true).card

/-- Count ternary outcome occurrences of a 2-coin `ZPPOut` truth table. -/
def countZpp2 (f : Bool → Bool → ZPPOut) (out : ZPPOut) : Nat :=
  (Finset.univ.filter fun p : Bool × Bool => f p.1 p.2 = out).card

/-- Concrete 2-input, 3-gate `BoolCirc` computing `(!x₀ && x₁) || x₀` (`accCount = 3` of `4`). -/
def threeGateWitnessCirc : BoolCirc :=
  ⟨2, [.not 0, .and 2 1, .or 3 0], 4⟩

/-- **Executable Witness 1 (`gill77_tie_breaker_witness_decide`):**
Directly verifies via `decide` the exact truth-table counts for `halfTieBool` (`2/4` tie on
`false`, `3/4` on `true`), naive negation (`2/4` still tied on `false`), Gill's 1-coin shift
(`3/8 < 4/8` on `false`, `5/8 > 4/8` on `true`; flipped `5/8 > 4/8` vs `3/8 ≤ 4/8`), and Gill's
unconditional 2-coin shift (`7/16 < 8/16` on `false`, `9/16 > 8/16` on `true`; flipped
`9/16 > 8/16` vs `7/16 ≤ 8/16`). -/
theorem gill77_tie_breaker_witness_decide :
    count2 (halfTieBool false) = 2 ∧
    count2 (halfTieBool true) = 3 ∧
    count2 (fun r₀ r₁ => !halfTieBool false r₀ r₁) = 2 ∧
    count2 (fun r₀ r₁ => !halfTieBool true r₀ r₁) = 1 ∧
    count3 (shiftedOneCoinBool false) = 3 ∧
    count3 (shiftedOneCoinBool true) = 5 ∧
    count3 (fun s r₀ r₁ => !shiftedOneCoinBool false s r₀ r₁) = 5 ∧
    count3 (fun s r₀ r₁ => !shiftedOneCoinBool true s r₀ r₁) = 3 ∧
    count4 (shiftedTwoCoinBool false) = 7 ∧
    count4 (shiftedTwoCoinBool true) = 9 ∧
    count4 (fun b₀ b₁ r₀ r₁ => !shiftedTwoCoinBool false b₀ b₁ r₀ r₁) = 9 ∧
    count4 (fun b₀ b₁ r₀ r₁ => !shiftedTwoCoinBool true b₀ b₁ r₀ r₁) = 7 := by
  decide

/-- **Executable Witness 2 (`gill77_zpp_rp_corp_witness_decide`):**
Directly verifies via `decide` the concrete 2-coin Las Vegas `ZPP = RP ∩ co-RP` combiner truth
table on `x₀ = true` (`2` accept / `0` reject / `2` dunno, zero error) and `x₀ = false`
(`0` accept / `2` reject / `2` dunno, zero error). -/
theorem gill77_zpp_rp_corp_witness_decide :
    countZpp2 (zppCombinerBool true) .accept = 2 ∧
    countZpp2 (zppCombinerBool true) .reject = 0 ∧
    countZpp2 (zppCombinerBool true) .dunno = 2 ∧
    countZpp2 (zppCombinerBool false) .accept = 0 ∧
    countZpp2 (zppCombinerBool false) .reject = 2 ∧
    countZpp2 (zppCombinerBool false) .dunno = 2 := by
  decide

/-- `zppWitness` agrees coin-for-coin with `zppCombinerBool` on every input `x`. -/
theorem zppWitness_evalOut_eq_combiner (x : Word) (r : Fin (2 ^ 2)) :
    zppWitness.evalOut x (bitsOfFin 2 r) =
      zppCombinerBool (x.getD 0 false)
        ((bitsOfFin 2 r).getD 0 false) ((bitsOfFin 2 r).getD 1 false) := by
  simp only [ZPPProg.evalOut, zppWitness, rpWitness, corpWitness, WordProg.eval,
    PolyBound.eval_const, zppCombinerBool]
  have hlen : (bitsOfFin 2 r).length = 2 := bitsOfFin_length 2 r
  have htake0 : ((bitsOfFin 2 r).take 1).getD 0 false = (bitsOfFin 2 r).getD 0 false := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 0 < 1)]
  have hdrop0 : (((bitsOfFin 2 r).drop 1).take 1).getD 0 false = (bitsOfFin 2 r).getD 1 false := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 0 < 1), List.getElem?_drop, Nat.add_zero]
  rw [htake0, hdrop0]

/-- Exact Las Vegas zero-error and `dunnoCount = 2` verification for `zppWitness` on `[true]`
and `[false]`. -/
theorem zppWitness_exact_counts :
    zppOutcomeCount zppWitness [true] .accept = 2 ∧
    zppOutcomeCount zppWitness [true] .reject = 0 ∧
    zppWitness.dunnoCount [true] = 2 ∧
    zppOutcomeCount zppWitness [false] .accept = 0 ∧
    zppOutcomeCount zppWitness [false] .reject = 2 ∧
    zppWitness.dunnoCount [false] = 2 := by
  have hc : zppWitness.coinBound.eval 1 = 2 := by decide
  have hcnt : ∀ (b : Bool) (out : ZPPOut),
      zppOutcomeCount zppWitness [b] out =
        (Finset.univ.filter fun r : Fin (2 ^ 2) =>
          zppCombinerBool b ((bitsOfFin 2 r).getD 0 false) ((bitsOfFin 2 r).getD 1 false) = out).card := by
    intro b out
    unfold zppOutcomeCount
    change (Finset.univ.filter fun r : Fin (2 ^ zppWitness.coinBound.eval 1) =>
      zppWitness.evalOut [b] (bitsOfFin (zppWitness.coinBound.eval 1) r) = out).card = _
    rw [hc]
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    rw [zppWitness_evalOut_eq_combiner [b] r]
    rfl
  have hdun : ∀ b : Bool, zppWitness.dunnoCount [b] = zppOutcomeCount zppWitness [b] .dunno := by
    intro b; rfl
  rw [hdun true, hdun false, hcnt true .accept, hcnt true .reject, hcnt true .dunno,
    hcnt false .accept, hcnt false .reject, hcnt false .dunno]
  decide

/-- **Executable Witness 3 (`gill77_tseitin_unique_extension_witness_decide`):**
Exhaustively checks by `decide` over all `8` Boolean triples `(a, b, out) ∈ Bool × Bool × Bool`
that `tseitinGateClauses` holds iff `out = g.eval` for `Gate.and`, `Gate.or`, and `Gate.not`,
and checks exact parsimonious preservation `satCount (tseitinCNF threeGateWitnessCirc) = 3 =
threeGateWitnessCirc.accCount` on the concrete 2-input, 3-gate circuit `threeGateWitnessCirc`. -/
theorem gill77_tseitin_unique_extension_witness_decide :
    (∀ a b out : Bool,
      let env : Nat → Bool := fun i => if i = 0 then a else if i = 1 then b else out
      (tseitinGateClauses 2 (.and 0 1)).all (Clause.eval env) = decide (out = (a && b))) ∧
    (∀ a b out : Bool,
      let env : Nat → Bool := fun i => if i = 0 then a else if i = 1 then b else out
      (tseitinGateClauses 2 (.or 0 1)).all (Clause.eval env) = decide (out = (a || b))) ∧
    (∀ a b out : Bool,
      let env : Nat → Bool := fun i => if i = 0 then a else if i = 1 then b else out
      (tseitinGateClauses 2 (.not 0)).all (Clause.eval env) = decide (out = !a)) ∧
    threeGateWitnessCirc.accCount = 3 ∧
    satCount (tseitinCNF threeGateWitnessCirc) = 3 := by
  decide

/-- **Executable Witness 4 (`gill77_majsat_threshold_witness_decide`):**
Directly verifies via `decide` the 3-variable `MAJ_SAT` YES (`5/8 > 4/8`) vs NO (`4/8 ≤ 4/8`)
instances and `THRESHOLD_SAT` boundary flips across `encodeCNF`/`decodeCNF` and
`encodeThreshold`/`decodeThreshold`. -/
theorem gill77_majsat_threshold_witness_decide :
    satCount majYes3 = 5 ∧
    satCount majNo3 = 4 ∧
    MAJ_SAT (encodeCNF majYes3) = true ∧
    MAJ_SAT (encodeCNF majNo3) = false ∧
    THRESHOLD_SAT (encodeThreshold majYes3 4) = true ∧
    THRESHOLD_SAT (encodeThreshold majYes3 5) = false ∧
    THRESHOLD_SAT (encodeThreshold majNo3 3) = true ∧
    THRESHOLD_SAT (encodeThreshold majNo3 4) = false := by
  decide

/-- **Unified Sharpness & Executable-Witness Package for Gill (1977):**
Bundles all three sharpness contrasts (naive output flip failure on `1/2` ties, vanishing-gap
`BPP` collapse to `PP`, and non-parsimonious `MAJ_SAT` distortion) with all four `decide`-checked
executable witnesses. -/
theorem gill77_sharpness_and_witnesses :
    (¬(∀ x : Word, complLang firstBitLang x = true ↔
        (1 / 2 : ℚ) < naiveFlipMachine.accProb x) ∧
     (∀ x : Word, complLang firstBitLang x = true ↔
        (1 / 2 : ℚ) < shiftedOneCoinFlipMachine.accProb x)) ∧
    (∀ L : Word → Bool, InBPPVanishingGap L ↔ InPP L) ∧
    (MAJ_SAT (encodeCNF majYes3) = true ∧
     MAJ_SAT (encodeCNF (addConstrainedAux majYes3)) = false ∧
     MAJ_SAT (encodeCNF (padMajCNF (tseitinCNF notGateCirc) 1)) = false ∧
     MAJ_SAT (encodeCNF nonParsimoniousNotCNF) = true) ∧
    (count3 (fun s r₀ r₁ => !shiftedOneCoinBool false s r₀ r₁) = 5 ∧
     zppOutcomeCount zppWitness [true] .accept = 2 ∧
     satCount (tseitinCNF threeGateWitnessCirc) = threeGateWitnessCirc.accCount ∧
     MAJ_SAT (encodeCNF majNo3) = false) := by
  have h1 := gill77_naive_flip_fails_on_half_tie
  have h3 := gill77_nonparsimonious_breaks_maj
  have hw1 := gill77_tie_breaker_witness_decide
  have hzw := zppWitness_exact_counts
  have hw3 := gill77_tseitin_unique_extension_witness_decide
  have hw4 := gill77_majsat_threshold_witness_decide
  exact ⟨⟨h1.2.2.2.1, h1.2.2.2.2.2.2⟩,
    gill77_vanishing_gap_reaches_pp,
    ⟨h3.2.1, h3.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩,
    ⟨hw1.2.2.2.2.2.2.1, hzw.1, by rw [hw3.2.2.2.1, hw3.2.2.2.2], hw4.2.2.2.1⟩⟩

end PNP.Gill77SharpnessAndWitnessTheorem
