/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lynch75OracleCostAndBiImmunityCore
import PNP.Lynch75OracleSpeedupAndSparseReductionCore
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lynch (1975): Sharpness Contrasts and Executable `decide` Witnesses

This module proves three sharp boundary results clarifying why every hypothesis in Nancy A. Lynch
(1975), *"On Reducibility to Complex or Sparse Sets"*, *Journal of the ACM* **22**(3):341–345
(`doi:10.1145/321892.321895`), is mathematically necessary, together with four concrete
`decide`-verified executable witnesses over `OracleWordProg`.

## Main Results

1. **Sharpness Contrast 1 — Why `2` Non-Adaptive XOR Queries Beat `1`-Query Prefix/Invertible `≤_m^p`
   (`lynch75_invertible_manyOne_preserves_p_bi_immunity`,
   `lynch75_one_query_prefix_preserves_p_bi_immunity`,
   `lynch75_one_query_vs_two_query_sharpness`):**
   - If `B` is `P`-bi-immune and `A ≤_m^p B` via a polynomial-time reduction `g` admitting a
     polynomial-time left-inverse `inv` and `InP` range (in particular any single-bit prefix
     reduction `A(x) = B(b :: x)`), then `A` itself must be `P`-bi-immune (hence `A ∉ InP`).
   - By contrast, `2`-query `A(x) = B(0x) ⊕ B(1x)` recovers **every** `A ∈ InP` from an `a.e.`
     `DTIME(2^{2^n})`-complex `P`-bi-immune oracle `B`.
2. **Sharpness Contrast 2 — Tally Non-Bi-Immunity vs. `1`-Sparse `P`-Bi-Immune Existence
   (`lynch75_tally_not_p_bi_immune`, `lynch75_exists_one_sparse_p_bi_immune`):**
   - Every tally set `T` (`IsTally T`) fails `P`-bi-immunity because the concrete linear-time
     language `allOnesLang` (`1^+`, decided by `allOnesProg`) is an infinite `InP` subset of `Tᶜ`.
   - Conversely, `IsTally` cannot be weakened to `IsSparse`: an explicit length-indexed
     diagonalization builds a `1`-sparse language `oneSparseBiImmune` (`|S ∩ {0,1}^n| ≤ 1`) that
     is `P`-bi-immune, proving why density or fiber bounds are genuinely needed for sparse
     reducibility obstructions.
3. **Sharpness Contrast 3 — Polynomial-Time Oracle Ceiling `P^B = P` for `B ∈ P`
   (`lynch75_poly_oracle_cannot_speedup_beyond_poly`, `lynch75_hard_lang_needs_nonP_oracle`):**
   - Concrete oracle-inlining compiler `inlineOracleProg` compiles any `OracleWordProg` with oracle
     `B ∈ InP` into an oracle-free polynomial-time `OracleWordProg`, proving `InP B → InPRel B A →
     InP A`.
   - Hence no `B ∈ InP` can help decide any `A ∉ InP`, whereas `maskedComplexOracle A doubleExp`
     is `a.e.` `DTIME(2^{2^n})`-complex yet decides `A` in `2` linear-time queries.
4. **Executable `decide` Witnesses (`≥ 4` concrete `decide`-checked theorems):**
   - `lynch75_witness_twoTTXor_len3`: exact 2-query XOR masking recovery over all `8` words in
     `{0,1}³` via `evalOracleProg twoTTXorProg`;
   - `lynch75_witness_fiber_pigeonhole`: exact fiber-concentration pigeonhole witness mapping `4`
     words of `{0,1}²` into `2` sparse slots;
   - `lynch75_witness_tally_disjoint_allOnes`: exact disjointness of `{0^n}` and `allOnesProg`
     on lengths `1..4`;
   - `lynch75_witness_core_diagonalizer_len3`: exact 1-step `DTIME`-core diagonalizer defeating
     `[.haltConst true]` on all `8` length-`3` strings.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Lynch75

/-! ## Section 1: Sharpness Contrast 1 — `1`-Query Prefix/Invertible `≤_m^p` vs. `2`-Query XOR -/

/-- **Invertible Many-One Immunity Preservation (`lynch75_invertible_manyOne_preserves_p_bi_immunity`):**
If `B` is `P`-bi-immune and `A ≤_m^p B` via `g : PolyTimeFn` that has a `PolyTimeFn` left-inverse
`inv` (`∀ x, inv.fn (g.fn x) = x`) and a `P`-decidable range predicate `R`, then `A` itself must
be `P`-bi-immune (and therefore `¬ InP A`). -/
theorem lynch75_invertible_manyOne_preserves_p_bi_immunity {A B : Lang}
    (hbi : IsPBiImmune B) (g inv : PolyTimeFn) (R : Lang)
    (hred : ∀ x : Word, A x = B (g.fn x))
    (hinv : ∀ x : Word, inv.fn (g.fn x) = x)
    (hR_inP : InP R)
    (hR_spec : ∀ y : Word, R y = true ↔ ∃ x : Word, g.fn x = y) :
    IsPBiImmune A ∧ ¬ InP A := by
  have hinj : Function.Injective g.fn := fun x₁ x₂ h => by
    have := congrArg inv.fn h
    rwa [hinv x₁, hinv x₂] at this
  have hmono : ∀ (out : Bool) (S : Lang), InP S →
      (∀ x, S x = true → A x = out) → {x : Word | S x = true}.Finite := by
    intro out S hS hsub
    let T : Lang := fun y => R y && S (inv.fn y)
    have hT_inP : InP T := inP_and hR_inP (inP_of_manyOneReduces ⟨inv, fun _ => rfl⟩ hS)
    have hT_sub : ∀ y : Word, T y = true → B y = out := by
      intro y hy
      simp only [T, Bool.and_eq_true] at hy
      obtain ⟨x, rfl⟩ := (hR_spec y).mp hy.1
      rw [hinv x] at hy
      rw [← hred x]
      exact hsub x hy.2
    have hT_fin : {y : Word | T y = true}.Finite := by
      cases out
      · exact hbi.2.2.2 T hT_inP hT_sub
      · exact hbi.2.2.1 T hT_inP hT_sub
    have hpre : {x : Word | S x = true} ⊆ g.fn ⁻¹' {y : Word | T y = true} := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Bool.and_eq_true, hinv x]
      exact ⟨(hR_spec (g.fn x)).mpr ⟨x, rfl⟩, hx⟩
    exact (hT_fin.preimage (hinj.injOn)).subset hpre
  have hinfT : {x : Word | A x = true}.Infinite := by
    intro hfin
    have hAc := inP_of_cofinite (L := complLang A) (by
      convert hfin using 1; ext x; simp [complLang])
    have hcfin := hmono false (complLang A) hAc (fun x hx => by simpa [complLang] using hx)
    have huniv : (Set.univ : Set Word) ⊆ {x | A x = true} ∪ {x | complLang A x = true} := by
      intro x _
      cases hAx : A x
      · exact Or.inr (by simp [complLang, hAx])
      · exact Or.inl hAx
    exact set_univ_word_infinite ((hfin.union hcfin).subset huniv)
  have hinfF : {x : Word | A x = false}.Infinite := by
    intro hfin
    have hAP := inP_of_cofinite hfin
    have htfin := hmono true A hAP (fun _ hx => hx)
    have huniv : (Set.univ : Set Word) ⊆ {x | A x = true} ∪ {x | A x = false} := by
      intro x _
      cases hAx : A x
      · exact Or.inr hAx
      · exact Or.inl hAx
    exact set_univ_word_infinite ((htfin.union hfin).subset huniv)
  have hbiA : IsPBiImmune A := ⟨hinfT, hinfF, hmono true, hmono false⟩
  exact ⟨hbiA, isPBiImmune_not_inP hbiA⟩

/-- Concrete `PolyTimeFn` prepending a fixed bit `b` (`x ↦ b :: x`). -/
def prependBitFn (b : Bool) : PolyTimeFn where
  fn := fun x => b :: x
  prog := [.pushBit 0 b 1, .haltConst true]
  oracleFree := by
    intro ins hmem q f t heq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl <;> cases heq
  coeff := 2
  deg := 0
  computes := fun x => by
    unfold runOracleProg
    simp only [Nat.pow_zero, Nat.mul_one]
    rw [runOracleProgAux_succ]
    simp only [stepOracleProg, initState, List.getElem?_cons_zero, stepCost, getReg,
      List.getD_cons_zero, show ¬ (2 < 1) by omega, ↓reduceIte]
    rw [show 2 - 1 = 0 + 1 by omega, runOracleProgAux_succ]
    simp [stepOracleProg, stepCost, getReg, setReg]

/-- Concrete `PolyTimeFn` dropping the head bit (`w ↦ w.tail`). -/
def tailWordFn : PolyTimeFn where
  fn := List.tail
  prog := [.popBranch 0 1 1 1, .haltConst true]
  oracleFree := by
    intro ins hmem q f t heq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl <;> cases heq
  coeff := 2
  deg := 0
  computes := fun x => by
    unfold runOracleProg
    simp only [Nat.pow_zero, Nat.mul_one]
    rw [runOracleProgAux_succ]
    cases x with
    | nil =>
        simp only [stepOracleProg, initState, List.getElem?_cons_zero, stepCost, getReg,
          List.getD_cons_zero, show ¬ (2 < 1) by omega, ↓reduceIte]
        rw [show 2 - 1 = 0 + 1 by omega, runOracleProgAux_succ]
        simp [stepOracleProg, stepCost, getReg]
    | cons b tl =>
        cases b <;>
        · simp only [stepOracleProg, initState, List.getElem?_cons_zero, stepCost, getReg,
            List.getD_cons_zero, show ¬ (2 < 1) by omega, ↓reduceIte]
          rw [show 2 - 1 = 0 + 1 by omega, runOracleProgAux_succ]
          simp [stepOracleProg, stepCost, getReg, setReg]

/-- Concrete oracle-free program deciding whether a word starts with bit `b`. -/
def startsWithBitProg (b : Bool) : OracleWordProg :=
  if b then [.popBranch 0 1 1 2, .haltConst false, .haltConst true]
  else [.popBranch 0 1 2 1, .haltConst false, .haltConst true]

/-- Deciding whether a word starts with bit `b` lies in `InP` (constant `2` steps). -/
theorem inP_startsWithBit (b : Bool) : InP (fun w => w.head? == some b) := by
  refine ⟨2, 0, startsWithBitProg b, ?_, fun w => ?_⟩
  · intro ins hmem q f t heq
    cases b <;> simp only [startsWithBitProg, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.mem_nil_iff, or_false] at hmem <;> rcases hmem with rfl | rfl | rfl <;> cases heq
  · unfold evalOracleProg runOracleProg
    simp only [Nat.pow_zero, Nat.mul_one]
    cases b <;> cases w with
    | nil =>
        rw [runOracleProgAux_succ]
        simp only [startsWithBitProg, Bool.false_eq_true, ↓reduceIte, stepOracleProg, initState,
          List.getElem?_cons_zero, stepCost, getReg, List.getD_cons_zero,
          show ¬ (2 < 1) by omega]
        rw [show 2 - 1 = 0 + 1 by omega, runOracleProgAux_succ]
        simp [stepOracleProg, stepCost]
    | cons c tl =>
        cases c <;>
        · rw [runOracleProgAux_succ]
          simp only [startsWithBitProg, Bool.false_eq_true, ↓reduceIte, stepOracleProg, initState,
            List.getElem?_cons_zero, stepCost, getReg, List.getD_cons_zero,
            show ¬ (2 < 1) by omega]
          rw [show 2 - 1 = 0 + 1 by omega, runOracleProgAux_succ]
          simp [stepOracleProg, stepCost]

/-- **Single-Bit Prefix `1`-Query Obstruction (`lynch75_one_query_prefix_preserves_p_bi_immunity`):**
If `B` is `P`-bi-immune and `A` reduces to `B` by a single-bit prefix query `∀ x, A x = B (b :: x)`,
then `A` MUST also be `P`-bi-immune (and hence `¬ InP A`). -/
theorem lynch75_one_query_prefix_preserves_p_bi_immunity {A B : Lang} (b : Bool)
    (hbi : IsPBiImmune B) (hred : ∀ x : Word, A x = B (b :: x)) :
    IsPBiImmune A ∧ ¬ InP A :=
  lynch75_invertible_manyOne_preserves_p_bi_immunity hbi (prependBitFn b) tailWordFn
    (fun w => w.head? == some b) hred (fun _ => rfl) (inP_startsWithBit b) (fun w => by
      cases w with
      | nil => simp [prependBitFn]
      | cons c tl =>
          simp only [List.head?_cons, beq_iff_eq, Option.some.injEq, prependBitFn]
          constructor
          · intro h; subst h; exact ⟨tl, rfl⟩
          · rintro ⟨x, hx⟩; exact (List.cons.inj hx).1.symm)

/-- **Sharpness Contrast 1 (`lynch75_one_query_vs_two_query_sharpness`):**
For every `A ∈ InP`:
1. `A` NEVER reduces via `1`-query prefix padding `A(x) = B(b :: x)` to ANY `P`-bi-immune `B`;
2. Yet `A` DOES reduce via `2`-query XOR masking `A(x) = B(0x) ⊕ B(1x)` (`KTTReduces 2 A B`,
   `InPRel B A`) to an `a.e.` `DTIME(2^{2^n})`-complex `P`-bi-immune oracle `B`. -/
theorem lynch75_one_query_vs_two_query_sharpness {A : Lang} (hA : InP A) :
    (∀ (B : Lang) (b : Bool), IsPBiImmune B → ¬ (∀ x : Word, A x = B (b :: x))) ∧
    (∃ B : Lang, IsWholeDomainCore doubleExp B ∧ IsPBiImmune B ∧
      TwoTTXorReduces A B ∧ KTTReduces 2 A B ∧ InPRel B A) := by
  refine ⟨fun B b hbi hred => (lynch75_one_query_prefix_preserves_p_bi_immunity b hbi hred).2 hA,
    ?_⟩
  obtain ⟨B, h2, hk, hp, hcore, _, hbi, _, _, _, _, _, _⟩ :=
    lynch75_master_oracle_speedup_and_sparse_separation A
  exact ⟨B, hcore, hbi, h2, hk, hp⟩

/-! ## Section 2: Sharpness Contrast 2 — Tally Non-Bi-Immunity vs. `1`-Sparse `P`-Bi-Immunity -/

/-- The language `1^+` of all nonempty all-`true` words. -/
def allOnesLang (w : Word) : Bool :=
  match w with
  | [] => false
  | _ => w.all id

/-- Concrete 4-instruction linear-time oracle-free program deciding `allOnesLang` (`1^+`). -/
def allOnesProg : OracleWordProg :=
  [.popBranch 0 3 3 1, .popBranch 0 2 3 1, .haltConst true, .haltConst false]

/-- `allOnesProg` is oracle-free. -/
theorem isOracleFree_allOnesProg : IsOracleFree allOnesProg := by
  intro ins hmem q f t heq
  simp only [allOnesProg, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> cases heq

private theorem run_allOnesProg_loop :
    ∀ (w : Word) (st : OracleWordState) (t : ℕ),
      st.pc = 1 → getReg st.regs 0 = w → w.length + 2 ≤ t →
      (runOracleProgAux allOnesProg emptyOracle t st).output = some (w.all id) := by
  intro w
  induction w with
  | nil =>
      intro st t hpc hreg ht
      have hp1 : allOnesProg[1]? = some (.popBranch 0 2 3 1) := rfl
      have hp2 : allOnesProg[2]? = some (.haltConst true) := rfl
      rw [show t = (t - 1) + 1 by omega, runOracleProgAux_succ]
      simp only [stepOracleProg, hpc, hp1, stepCost, hreg, show ¬ (t - 1 + 1 < 1) by omega,
        ↓reduceIte]
      rw [show t - 1 + 1 - 1 = (t - 2) + 1 by omega, runOracleProgAux_succ]
      simp [stepOracleProg, hp2, stepCost, show ¬ (t - 2 + 1 < 1) by omega]
  | cons b tl ih =>
      intro st t hpc hreg ht
      have hp1 : allOnesProg[1]? = some (.popBranch 0 2 3 1) := rfl
      have hp3 : allOnesProg[3]? = some (.haltConst false) := rfl
      cases b
      · rw [show t = (t - 1) + 1 by omega, runOracleProgAux_succ]
        simp only [stepOracleProg, hpc, hp1, stepCost, hreg, show ¬ (t - 1 + 1 < 1) by omega,
          ↓reduceIte]
        rw [show t - 1 + 1 - 1 = (t - 2) + 1 by omega, runOracleProgAux_succ]
        simp [stepOracleProg, hp3, stepCost, show ¬ (t - 2 + 1 < 1) by omega]
      · rw [show t = (t - 1) + 1 by omega, runOracleProgAux_succ]
        simp only [stepOracleProg, hpc, hp1, stepCost, hreg, show ¬ (t - 1 + 1 < 1) by omega,
          ↓reduceIte]
        have hrec := ih { st with pc := 1, regs := setReg st.regs 0 tl, stepsUsed := st.stepsUsed + 1 }
          (t - 1 + 1 - 1) rfl (getReg_setReg_self _ 0 tl) (by simp at ht; omega)
        simpa [List.all_cons] using hrec

/-- `allOnesLang` (`1^+`) is decided by `allOnesProg` in linear time `|w| + 2`, hence lies in `InP`. -/
theorem inP_allOnesLang : InP allOnesLang := by
  refine ⟨2, 1, allOnesProg, isOracleFree_allOnesProg, fun w => ?_⟩
  have hp0 : allOnesProg[0]? = some (.popBranch 0 3 3 1) := rfl
  have hp3 : allOnesProg[3]? = some (.haltConst false) := rfl
  unfold evalOracleProg runOracleProg
  simp only [Nat.pow_one]
  cases w with
  | nil =>
      rw [show 2 * ([].length + 1) = 1 + 1 by decide, runOracleProgAux_succ]
      simp only [stepOracleProg, initState, hp0, stepCost, getReg, List.getD_cons_zero,
        show ¬ (1 + 1 < 1) by omega, ↓reduceIte]
      rw [show 1 + 1 - 1 = 0 + 1 by decide, runOracleProgAux_succ]
      simp [stepOracleProg, hp3, stepCost, allOnesLang]
  | cons b tl =>
      cases b
      · rw [show 2 * ((false :: tl).length + 1) = (2 * tl.length + 3) + 1 by simp; omega,
          runOracleProgAux_succ]
        simp only [stepOracleProg, initState, hp0, stepCost, getReg, List.getD_cons_zero,
          show ¬ (2 * tl.length + 3 + 1 < 1) by omega, ↓reduceIte]
        rw [show 2 * tl.length + 3 + 1 - 1 = (2 * tl.length + 2) + 1 by omega, runOracleProgAux_succ]
        simp [stepOracleProg, hp3, stepCost, allOnesLang, show ¬ (2 * tl.length + 2 + 1 < 1) by omega]
      · rw [show 2 * ((true :: tl).length + 1) = (2 * tl.length + 3) + 1 by simp; omega,
          runOracleProgAux_succ]
        simp only [stepOracleProg, initState, hp0, stepCost, getReg, List.getD_cons_zero,
          show ¬ (2 * tl.length + 3 + 1 < 1) by omega, ↓reduceIte]
        have hloop := run_allOnesProg_loop tl
          { initState (true :: tl) with
            pc := 1
            regs := setReg (initState (true :: tl)).regs 0 tl
            stepsUsed := 1 }
          (2 * tl.length + 3 + 1 - 1) rfl (getReg_setReg_self (initState (true :: tl)).regs 0 tl)
          (by omega)
        simpa [allOnesLang, initState] using hloop

/-- **Tally Non-Bi-Immunity (`lynch75_tally_not_p_bi_immune`):**
No tally language `T` (`IsTally T`) is `P`-bi-immune, because `1^+` (`allOnesLang ∈ InP`) is
infinite and completely contained in `Tᶜ`. -/
theorem lynch75_tally_not_p_bi_immune {T : Lang} (hT : IsTally T) : ¬ IsPBiImmune T := by
  intro hbi
  have hsub : ∀ w : Word, allOnesLang w = true → T w = false := by
    intro w hw
    cases w with
    | nil => cases hw
    | cons b tl =>
        simp only [allOnesLang, List.all_cons, Bool.and_eq_true, id_eq] at hw
        by_contra hne
        have htrue : T (b :: tl) = true := Bool.eq_true_of_not_eq_false hne
        have hbf := hT (b :: tl) htrue b List.mem_cons_self
        rw [hw.1] at hbf; cases hbf
  have hfin := hbi.2.2.2 allOnesLang inP_allOnesLang hsub
  have hinf : {w : Word | allOnesLang w = true}.Infinite := by
    rw [set_infinite_iff_forall_exists_ge]
    intro N
    refine ⟨List.replicate (N + 1) true, ?_, by simp⟩
    simp [allOnesLang]
  exact hinf hfin

/-- Decode a natural number index into `(e, c, k)` enumerating all clocked polynomial-time
oracle-free deciders. -/
def decodeTriple (idx : ℕ) : ℕ × ℕ × ℕ :=
  let (e, r1) := unpairNat idx
  let (c, k) := unpairNat r1
  (e, c, k)

/-- Encode `(e, c, k)` into `ℕ`. -/
def encodeTriple (e c k : ℕ) : ℕ :=
  pairNat e (pairNat c k)

/-- Exact round-trip law for `decodeTriple ∘ encodeTriple`. -/
@[simp] theorem decodeTriple_encodeTriple (e c k : ℕ) :
    decodeTriple (encodeTriple e c k) = (e, c, k) := by
  simp [decodeTriple, encodeTriple]

/-- Find the first word `w ∈ wordsOfLen n` accepted by the `idx`-th clocked polynomial decider. -/
def findAcceptAtLen (idx n : ℕ) : Option Word :=
  let (e, c, k) := decodeTriple idx
  (wordsOfLen n).find? (fun w =>
    evalOracleProg (decodeDetProg e) emptyOracle w (c * (n + 1) ^ k) == some true)

/-- Readiness predicate at length stage `n` for building a `1`-sparse `P`-bi-immune set:
- `r % 3 = 0`: defeat `Q_{r/3} ⊆ Sᶜ` by putting `findAcceptAtLen (r/3) n` into `S`;
- `r % 3 = 1`: defeat `Q_{r/3} ⊆ S` by keeping `S ∩ {0,1}^n = ∅`;
- `r % 3 = 2`: place `List.replicate n false` into `S` to guarantee `S` is infinite. -/
def sparseReqReady (n r : ℕ) : Bool :=
  match r % 3 with
  | 0 => (findAcceptAtLen (r / 3) n).isSome
  | 1 => (findAcceptAtLen (r / 3) n).isSome
  | _ => true

/-- Requirements already canceled strictly before length stage `n`. -/
def sparseCanceled : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
      let prev := sparseCanceled n
      match firstReady (fun r => decide (r ∉ prev) && sparseReqReady n r) (n + 1) with
      | none => prev
      | some r => r :: prev

/-- Requirement picked at length stage `n`. -/
def sparsePick (n : ℕ) : Option ℕ :=
  firstReady (fun r => decide (r ∉ sparseCanceled n) && sparseReqReady n r) (n + 1)

private theorem sparseCanceled_mono {m n : ℕ} (hle : m ≤ n) {r : ℕ}
    (hr : r ∈ sparseCanceled m) : r ∈ sparseCanceled n := by
  induction hle with
  | refl => exact hr
  | step _ ih =>
      dsimp only [sparseCanceled]
      split
      · exact ih
      · exact List.mem_cons_of_mem _ ih

private theorem sparsePick_unique {n₁ n₂ r : ℕ}
    (h₁ : sparsePick n₁ = some r) (h₂ : sparsePick n₂ = some r) : n₁ = n₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hm1 : r ∈ sparseCanceled (n₁ + 1) := by
      change r ∈ match sparsePick n₁ with | none => _ | some r' => r' :: _
      rw [h₁]; exact List.mem_cons_self
    have hm2 : r ∈ sparseCanceled n₂ := sparseCanceled_mono hlt hm1
    have hp := (firstReady_eq_some h₂).2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1 hm2
  · have hm2 : r ∈ sparseCanceled (n₂ + 1) := by
      change r ∈ match sparsePick n₂ with | none => _ | some r' => r' :: _
      rw [h₂]; exact List.mem_cons_self
    have hm1 : r ∈ sparseCanceled n₁ := sparseCanceled_mono hgt hm2
    have hp := (firstReady_eq_some h₁).2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1 hm1

private theorem exists_sparsePick_of_mem {n r : ℕ} (hr : r ∈ sparseCanceled n) :
    ∃ k < n, sparsePick k = some r := by
  induction n with
  | zero => cases hr
  | succ m ih =>
      change r ∈ match sparsePick m with | none => sparseCanceled m | some r' => r' :: sparseCanceled m at hr
      cases hp : sparsePick m with
      | none =>
          rw [hp] at hr
          obtain ⟨k, hk, hpk⟩ := ih hr
          exact ⟨k, Nat.lt_succ_of_lt hk, hpk⟩
      | some r' =>
          rw [hp] at hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | htl
          · exact ⟨m, Nat.lt_succ_self m, hp⟩
          · obtain ⟨k, hk, hpk⟩ := ih htl
            exact ⟨k, Nat.lt_succ_of_lt hk, hpk⟩

private theorem sparsePick_lt_eventually_none (r : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r' < r, sparsePick n ≠ some r' := by
  induction r with
  | zero => exact ⟨0, fun _ _ _ hr' => by omega⟩
  | succ r ih =>
      obtain ⟨N₀, hN₀⟩ := ih
      by_cases hex : ∃ k : ℕ, sparsePick k = some r
      · obtain ⟨k, hk⟩ := hex
        refine ⟨max N₀ (k + 1), fun n hn r' hr' hpick => ?_⟩
        by_cases hlt : r' < r
        · exact hN₀ n (le_trans (le_max_left _ _) hn) r' hlt hpick
        · have heq : r' = r := by omega
          subst heq
          have hnk := sparsePick_unique hpick hk
          have : k + 1 ≤ n := le_trans (le_max_right _ _) hn
          omega
      · refine ⟨N₀, fun n hn r' hr' hpick => ?_⟩
        by_cases hlt : r' < r
        · exact hN₀ n hn r' hlt hpick
        · have heq : r' = r := by omega
          subst heq
          exact hex ⟨n, hpick⟩

/-- At each length `n`, the unique optional word chosen to belong to `oneSparseBiImmune`. -/
def sparseChosenAt (n : ℕ) : Option Word :=
  match sparsePick n with
  | none => none
  | some r =>
      match r % 3 with
      | 0 => findAcceptAtLen (r / 3) n
      | 1 => none
      | _ => some (List.replicate n false)

/-- Explicit `1`-sparse `P`-bi-immune language: `w` is accepted iff `some w = sparseChosenAt |w|`. -/
def oneSparseBiImmune (w : Word) : Bool :=
  sparseChosenAt w.length == some w

/-- `oneSparseBiImmune` accepts at most `1` word of every length `n`, hence is `IsSparse`. -/
theorem oneSparseBiImmune_isSparse : IsSparse oneSparseBiImmune := by
  have hlen1 : ∀ n : ℕ, ((wordsOfLen n).filter oneSparseBiImmune).length ≤ 1 := by
    intro n
    have hnd : ((wordsOfLen n).filter oneSparseBiImmune).Nodup := (wordsOfLen_nodup n).filter _
    cases h : (wordsOfLen n).filter oneSparseBiImmune with
    | nil => simp
    | cons a rest =>
        cases rest with
        | nil => simp
        | cons b tl =>
            exfalso
            have ha : a ∈ (wordsOfLen n).filter oneSparseBiImmune := by rw [h]; exact List.mem_cons_self
            have hb : b ∈ (wordsOfLen n).filter oneSparseBiImmune := by
              rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self
            simp only [List.mem_filter, mem_wordsOfLen_iff, oneSparseBiImmune, beq_iff_eq] at ha hb
            rw [ha.1] at ha; rw [hb.1] at hb
            have hab : a = b := Option.some.inj (ha.2.symm.trans hb.2)
            rw [h] at hnd
            exact (List.nodup_cons.mp hnd).1 (hab ▸ List.mem_cons_self)
  refine ⟨1, 1, fun n => ?_⟩
  simp only [Nat.one_mul, Nat.pow_one]
  induction n with
  | zero => simpa [wordsUpTo, wordsOfLen] using hlen1 0
  | succ m ih =>
      simp only [wordsUpTo, List.filter_append, List.length_append]
      have h := hlen1 (m + 1)
      omega

/-- **Sharpness Companion (`lynch75_exists_one_sparse_p_bi_immune`):**
`IsTally` cannot be weakened to `IsSparse` in `lynch75_tally_not_p_bi_immune`: the explicit
`1`-sparse language `oneSparseBiImmune` is both `IsSparse` and `IsPBiImmune`. -/
theorem lynch75_exists_one_sparse_p_bi_immune :
    ∃ S : Lang, IsSparse S ∧ IsPBiImmune S := by
  refine ⟨oneSparseBiImmune, oneSparseBiImmune_isSparse, ?_, ?_, ?_, ?_⟩
  · -- Infinite positive set via requirements `r = 3 * m + 2`.
    rw [set_infinite_iff_forall_exists_ge]
    intro N
    let r := 3 * N + 2
    have hfired : ∃ n : ℕ, sparsePick n = some r := by
      by_contra hnever
      have hnotmem : ∀ n, r ∉ sparseCanceled n := fun n hm =>
        let ⟨k, _, hk⟩ := exists_sparsePick_of_mem hm
        hnever ⟨k, hk⟩
      obtain ⟨M, hM⟩ := sparsePick_lt_eventually_none r
      let n := max M r
      have hready : sparseReqReady n r = true := by
        simp [sparseReqReady, show r % 3 = 2 by omega]
      have hp : (decide (r ∉ sparseCanceled n) && sparseReqReady n r) = true := by
        simp [hnotmem n, hready]
      obtain ⟨r', hr'le, hpick⟩ := firstReady_some_le
        (p := fun j => decide (j ∉ sparseCanceled n) && sparseReqReady n j)
        (Nat.lt_succ_of_le (le_max_right M r)) hp
      rcases Nat.lt_or_eq_of_le hr'le with hlt | rfl
      · exact hM n (le_max_left _ _) r' hlt hpick
      · exact hnever ⟨n, hpick⟩
    obtain ⟨n, hpick⟩ := hfired
    have hge : N ≤ n := by
      have hlt := (firstReady_eq_some hpick).1
      omega
    refine ⟨List.replicate n false, ?_, by simp; omega⟩
    simp only [Set.mem_ofPred_eq, oneSparseBiImmune, List.length_replicate, sparseChosenAt, hpick,
      show r % 3 = 2 by omega, beq_self_eq_true]
  · -- Infinite negative set: at every length `n ≥ 1`, `wordsOfLen n` has `2^n ≥ 2` words while
    -- `oneSparseBiImmune` accepts at most `1`.
    rw [set_infinite_iff_forall_exists_ge]
    intro N
    let n := max N 1
    have hn1 : 1 ≤ n := le_max_right N 1
    let a := List.replicate n false
    let b := true :: List.replicate (n - 1) false
    have hne : a ≠ b := by
      intro h
      obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have h' : List.replicate (k + 1) false = true :: List.replicate k false := by
        simpa [a, b, hk] using h
      simp only [List.replicate_succ] at h'
      cases (List.cons.inj h').1
    have hlen_a : a.length = n := by simp [a]
    have hlen_b : b.length = n := by simp [b]; omega
    by_cases ha : oneSparseBiImmune a = false
    · exact ⟨a, ha, by omega⟩
    · have haT : oneSparseBiImmune a = true := Bool.eq_true_of_not_eq_false ha
      refine ⟨b, ?_, by omega⟩
      simp only [oneSparseBiImmune, hlen_a, beq_iff_eq] at haT
      simp only [oneSparseBiImmune, hlen_b, beq_eq_false_iff_ne]
      intro hb
      rw [hlen_b] at hb
      exact hne (Option.some.inj (haT.symm.trans hb))
  · -- No infinite `S ∈ InP` is contained in `oneSparseBiImmune`.
    intro Q ⟨c, k, prog, hfree, hdec⟩ hsub
    let idx := encodeTriple (encodeProg prog) c k
    let r := 3 * idx + 1
    by_contra hinf
    have hQinf : {w : Word | Q w = true}.Infinite := hinf
    rw [set_infinite_iff_forall_exists_ge] at hQinf
    have hfired : ∃ n : ℕ, sparsePick n = some r := by
      by_contra hnever
      have hnotmem : ∀ n, r ∉ sparseCanceled n := fun n hm =>
        let ⟨j, _, hj⟩ := exists_sparsePick_of_mem hm
        hnever ⟨j, hj⟩
      obtain ⟨M, hM⟩ := sparsePick_lt_eventually_none r
      obtain ⟨w, hwQ, hlen⟩ := hQinf (max M r)
      let n := w.length
      have hfind_some : (findAcceptAtLen idx n).isSome = true := by
        unfold findAcceptAtLen
        simp only [idx, decodeTriple_encodeTriple, decodeDetProg_encodeProg hfree]
        cases hfind : (wordsOfLen n).find? (fun w =>
            evalOracleProg prog emptyOracle w (c * (n + 1) ^ k) == some true) with
        | some _ => rfl
        | none =>
            exfalso
            have hfalse := List.find?_eq_none.mp hfind w ((mem_wordsOfLen_iff n w).mpr rfl)
            have htrue : (evalOracleProg prog emptyOracle w (c * (n + 1) ^ k) == some true) = true := by
              simp only [beq_iff_eq]
              exact (hdec w).trans (by rw [hwQ])
            exact hfalse htrue
      have hready : sparseReqReady n r = true := by
        unfold sparseReqReady
        simp only [show r % 3 = 1 by omega, show r / 3 = idx by omega, hfind_some]
      have hp : (decide (r ∉ sparseCanceled n) && sparseReqReady n r) = true := by
        simp [hnotmem n, hready]
      obtain ⟨r', hr'le, hpick⟩ := firstReady_some_le
        (p := fun j => decide (j ∉ sparseCanceled n) && sparseReqReady n j)
        (Nat.lt_succ_of_le (le_trans (le_max_right M r) hlen)) hp
      rcases Nat.lt_or_eq_of_le hr'le with hlt | rfl
      · exact hM n (le_trans (le_max_left _ _) hlen) r' hlt hpick
      · exact hnever ⟨n, hpick⟩
    obtain ⟨n, hpick⟩ := hfired
    have hp := (firstReady_eq_some hpick).2.1
    simp only [Bool.and_eq_true] at hp
    have hr := hp.2
    unfold sparseReqReady at hr
    simp only [show r % 3 = 1 by omega, show r / 3 = idx by omega] at hr
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hr
    unfold findAcceptAtLen at hw
    simp only [idx, decodeTriple_encodeTriple, decodeDetProg_encodeProg hfree] at hw
    have hw_mem := List.mem_of_find?_eq_some hw
    have hw_pred := List.find?_some hw
    have hw_len : w.length = n := (mem_wordsOfLen_iff n w).mp hw_mem
    simp only [beq_iff_eq] at hw_pred
    rw [← hw_len, hdec w] at hw_pred
    have hwQ : Q w = true := Option.some.inj hw_pred
    have hwS := hsub w hwQ
    simp only [oneSparseBiImmune, hw_len, sparseChosenAt, hpick, show r % 3 = 1 by omega] at hwS
    cases hwS
  · -- No infinite `Q ∈ InP` is contained in `oneSparseBiImmuneᶜ`.
    intro Q ⟨c, k, prog, hfree, hdec⟩ hsub
    let idx := encodeTriple (encodeProg prog) c k
    let r := 3 * idx
    by_contra hinf
    have hQinf : {w : Word | Q w = true}.Infinite := hinf
    rw [set_infinite_iff_forall_exists_ge] at hQinf
    have hfired : ∃ n : ℕ, sparsePick n = some r := by
      by_contra hnever
      have hnotmem : ∀ n, r ∉ sparseCanceled n := fun n hm =>
        let ⟨j, _, hj⟩ := exists_sparsePick_of_mem hm
        hnever ⟨j, hj⟩
      obtain ⟨M, hM⟩ := sparsePick_lt_eventually_none r
      obtain ⟨w, hwQ, hlen⟩ := hQinf (max M r)
      let n := w.length
      have hfind_some : (findAcceptAtLen idx n).isSome = true := by
        unfold findAcceptAtLen
        simp only [idx, decodeTriple_encodeTriple, decodeDetProg_encodeProg hfree]
        cases hfind : (wordsOfLen n).find? (fun w =>
            evalOracleProg prog emptyOracle w (c * (n + 1) ^ k) == some true) with
        | some _ => rfl
        | none =>
            exfalso
            have hfalse := List.find?_eq_none.mp hfind w ((mem_wordsOfLen_iff n w).mpr rfl)
            have htrue : (evalOracleProg prog emptyOracle w (c * (n + 1) ^ k) == some true) = true := by
              simp only [beq_iff_eq]
              exact (hdec w).trans (by rw [hwQ])
            exact hfalse htrue
      have hready : sparseReqReady n r = true := by
        unfold sparseReqReady
        simp only [show r % 3 = 0 by omega, show r / 3 = idx by omega, hfind_some]
      have hp : (decide (r ∉ sparseCanceled n) && sparseReqReady n r) = true := by
        simp [hnotmem n, hready]
      obtain ⟨r', hr'le, hpick⟩ := firstReady_some_le
        (p := fun j => decide (j ∉ sparseCanceled n) && sparseReqReady n j)
        (Nat.lt_succ_of_le (le_trans (le_max_right M r) hlen)) hp
      rcases Nat.lt_or_eq_of_le hr'le with hlt | rfl
      · exact hM n (le_trans (le_max_left _ _) hlen) r' hlt hpick
      · exact hnever ⟨n, hpick⟩
    obtain ⟨n, hpick⟩ := hfired
    have hp := (firstReady_eq_some hpick).2.1
    simp only [Bool.and_eq_true] at hp
    have hr := hp.2
    unfold sparseReqReady at hr
    simp only [show r % 3 = 0 by omega, show r / 3 = idx by omega] at hr
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hr
    have hw_find : findAcceptAtLen idx n = some w := hw
    unfold findAcceptAtLen at hw
    simp only [idx, decodeTriple_encodeTriple, decodeDetProg_encodeProg hfree] at hw
    have hw_mem := List.mem_of_find?_eq_some hw
    have hw_pred := List.find?_some hw
    have hw_len : w.length = n := (mem_wordsOfLen_iff n w).mp hw_mem
    simp only [beq_iff_eq] at hw_pred
    rw [← hw_len, hdec w] at hw_pred
    have hwQ : Q w = true := Option.some.inj hw_pred
    have hwS := hsub w hwQ
    simp only [oneSparseBiImmune, hw_len, sparseChosenAt, hpick, show r % 3 = 0 by omega,
      show r / 3 = idx by omega, hw_find, beq_self_eq_true] at hwS
    cases hwS

/-! ## Section 3: Sharpness Contrast 3 — Easy Oracle Ceiling `P^B = P` for `B ∈ P` -/

/-- Generate a sequence of `count` `clearReg` instructions clearing registers `startReg + 0 ..
startReg + count - 1`, starting at PC `pc`. -/
def clearRegsProg (startReg : ℕ) : ℕ → ℕ → OracleWordProg
  | 0, _ => []
  | count + 1, pc =>
      .clearReg startReg (pc + 1) :: clearRegsProg (startReg + 1) count (pc + 1)

@[simp] private theorem clearRegsProg_length (startReg count pc : ℕ) :
    (clearRegsProg startReg count pc).length = count := by
  induction count generalizing startReg pc with
  | zero => rfl
  | succ c ih => simp [clearRegsProg, ih]

private theorem isOracleFree_clearRegsProg (startReg count pc : ℕ) :
    IsOracleFree (clearRegsProg startReg count pc) := by
  induction count generalizing startReg pc with
  | zero => intro _ h; cases h
  | succ c ih =>
      intro ins hmem q f t heq
      simp only [clearRegsProg, List.mem_cons] at hmem
      rcases hmem with rfl | htl
      · cases heq
      · exact ih (startReg + 1) (pc + 1) ins htl q f t heq

private theorem run_clearRegsProg (P : OracleWordProg) (O : Lang) :
    ∀ (count startReg pc rest : ℕ) (st : OracleWordState),
      st.pc = pc →
      (∀ i < count, P[pc + i]? = (clearRegsProg startReg count pc)[i]?) →
      ∃ st',
        runOracleProgAux P O (count + rest) st = runOracleProgAux P O rest st' ∧
        st'.pc = pc + count ∧
        st'.flag = st.flag ∧
        (∀ r, startReg ≤ r → r < startReg + count → getReg st'.regs r = []) ∧
        (∀ r, r < startReg ∨ startReg + count ≤ r → getReg st'.regs r = getReg st.regs r) := by
  intro count
  induction count with
  | zero =>
      intro startReg pc rest st hpc _
      exact ⟨st, by simp, by omega, rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ c ih =>
      intro startReg pc rest st hpc hcode
      have h0 : P[st.pc]? = some (.clearReg startReg (pc + 1)) := by
        rw [hpc]; simpa [clearRegsProg] using hcode 0 (by omega)
      let st1 : OracleWordState :=
        { st with
          pc := pc + 1
          regs := setReg st.regs startReg []
          stepsUsed := st.stepsUsed + 1 }
      have hcode' : ∀ i < c, P[(pc + 1) + i]? = (clearRegsProg (startReg + 1) c (pc + 1))[i]? := by
        intro i hi
        have h := hcode (i + 1) (by omega)
        simpa [clearRegsProg, show pc + (i + 1) = pc + 1 + i by omega] using h
      obtain ⟨st', hrun, hpc', hfl', hclr, hout⟩ := ih (startReg + 1) (pc + 1) rest st1 rfl hcode'
      refine ⟨st', ?_, by omega, hfl', ?_, ?_⟩
      · rw [show c + 1 + rest = (c + rest) + 1 by omega, runOracleProgAux_succ]
        simp only [stepOracleProg, h0, stepCost, show ¬ (c + rest + 1 < 1) by omega, ↓reduceIte,
          show c + rest + 1 - 1 = c + rest by omega]
        exact hrun
      · intro r hr1 hr2
        by_cases hreq : r = startReg
        · subst hreq
          rw [hout r (Or.inl (by omega))]
          exact getReg_setReg_self _ r []
        · exact hclr r (by omega) (by omega)
      · intro r hror
        rw [hout r (by rcases hror with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        exact getReg_setReg_ne _ (by rcases hror with h | h <;> omega) []

/-- Fixed slot stride used by `inlineOracleProg progA progB`:
every instruction of `progA` occupies a slot of uniform width `slotW := maxRegProg progB + progB.length + 4`. -/
def inlineSlotWidth (progB : OracleWordProg) : ℕ :=
  maxRegProg progB + progB.length + 4

/-- Compile a single instruction of `progA` at slot index `idx` into a block of length `inlineSlotWidth progB`,
inlining oracle-free `progB` at register offset `regB := maxRegProg progA` whenever `ins` is `.queryOracle`. -/
def compileInlineSlot (lenA regB : ℕ) (progB : OracleWordProg) (idx : ℕ)
    (ins : WordInstr) : OracleWordProg :=
  let W := inlineSlotWidth progB
  let base := idx * W
  let tgt := fun k => min k lenA * W
  let pad := fun (body : OracleWordProg) =>
    body ++ List.replicate (W - body.length) (.haltConst false)
  match ins with
  | .haltConst b => pad [.haltConst b]
  | .haltFlag => pad [.haltFlag]
  | .copyReg s d n => pad [.copyReg s d (tgt n)]
  | .pushBit d b n => pad [.pushBit d b (tgt n)]
  | .popBranch s e f t => pad [.popBranch s (tgt e) (tgt f) (tgt t)]
  | .appendReg d s n => pad [.appendReg d s (tgt n)]
  | .clearReg d n => pad [.clearReg d (tgt n)]
  | .eqBranch r₁ r₂ e ne => pad [.eqBranch r₁ r₂ (tgt e) (tgt ne)]
  | .xorFlag b n => pad [.xorFlag b (tgt n)]
  | .branchFlag f t => pad [.branchFlag (tgt f) (tgt t)]
  | .setFlag b n => pad [.setFlag b (tgt n)]
  | .revReg d n => pad [.revReg d (tgt n)]
  | .queryOracle q f t =>
      -- Layout inside slot `base`:
      -- base + 0: copyReg q regB (base + 1)
      -- base + 1 .. base + maxRegProg progB: clearRegsProg (regB + 1) (maxRegProg progB - 1) ...
      -- Wait: clear all `maxRegProg progB` registers starting at `regB + 1` (covers `1 .. maxRegProg progB`)!
      -- Then setFlag false (base + 1 + maxRegProg progB + 1)
      -- Then redirectProg progB regB (base + maxRegProg progB + 2) (tgt f) (tgt t) (len = progB.length + 1)
      -- Total length: 1 + maxRegProg progB + 1 + (progB.length + 1) = maxRegProg progB + progB.length + 3 ≤ W!
      let rB := maxRegProg progB
      let clrStart := base + 1
      let setFPC := clrStart + rB
      let subBase := setFPC + 1
      pad ([.copyReg q regB clrStart] ++
        clearRegsProg (regB + 1) rB clrStart ++
        [.setFlag false subBase] ++
        redirectProg progB regB subBase (tgt f) (tgt t))

private theorem compileInlineSlot_length (lenA regB : ℕ) (progB : OracleWordProg)
    (idx : ℕ) (ins : WordInstr) :
    (compileInlineSlot lenA regB progB idx ins).length = inlineSlotWidth progB := by
  cases ins <;> (simp [compileInlineSlot, inlineSlotWidth]; try omega)

private theorem list_sum_replicate (n w : ℕ) : (List.replicate n w).sum = n * w := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

private theorem isOracleFree_compileInlineSlot (lenA regB : ℕ) {progB : OracleWordProg}
    (hfB : IsOracleFree progB) (idx : ℕ) (ins : WordInstr) :
    IsOracleFree (compileInlineSlot lenA regB progB idx ins) := by
  cases ins with
  | queryOracle q f t =>
      intro i hi q' f' t' heq
      unfold compileInlineSlot at hi
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
        List.mem_replicate] at hi
      rcases hi with (((rfl | h) | rfl) | h) | ⟨_, rfl⟩
      · cases heq
      · exact isOracleFree_clearRegsProg _ _ _ i h q' f' t' heq
      · cases heq
      · exact isOracleFree_redirectProg hfB _ _ _ _ i h q' f' t' heq
      · cases heq
  | haltConst _ | haltFlag | copyReg _ _ _ | pushBit _ _ _ | popBranch _ _ _ _
  | appendReg _ _ _ | clearReg _ _ | eqBranch _ _ _ _ | xorFlag _ _
  | branchFlag _ _ | setFlag _ _ | revReg _ _ =>
      intro i hi q' f' t' heq
      unfold compileInlineSlot at hi
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
        List.mem_replicate] at hi
      rcases hi with rfl | ⟨_, rfl⟩ <;> cases heq

/-- Compile an entire oracle program `progA` into an oracle-free program by inlining `progB` at
every `.queryOracle` slot, followed by a `.haltConst false` fall-off sentinel at `progA.length * W`. -/
def inlineOracleProg (progA progB : OracleWordProg) : OracleWordProg :=
  (List.range progA.length).flatMap (fun i =>
    compileInlineSlot progA.length (maxRegProg progA) progB i (progA.getD i (.haltConst false))) ++
    [.haltConst false]

/-- `inlineOracleProg progA progB` is oracle-free whenever `progB` is oracle-free. -/
theorem isOracleFree_inlineOracleProg (progA : OracleWordProg) {progB : OracleWordProg}
    (hfB : IsOracleFree progB) : IsOracleFree (inlineOracleProg progA progB) := by
  intro ins hmem q f t heq
  unfold inlineOracleProg at hmem
  simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at hmem
  rcases hmem with ⟨i, _, hi⟩ | rfl
  · exact isOracleFree_compileInlineSlot progA.length (maxRegProg progA) hfB i _ ins hi q f t heq
  · cases heq

private theorem flatMap_const_len_getElem? {α β : Type} (l : List α) (f : α → List β) (W : ℕ)
    (hlen : ∀ a ∈ l, (f a).length = W) (idx offset : ℕ)
    (hidx : idx < l.length) (hoff : offset < W) :
    (l.flatMap f)[idx * W + offset]? = (f (l[idx]'hidx))[offset]? := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a as ih =>
      simp only [List.flatMap_cons]
      cases idx with
      | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem?_append_left (by rw [hlen a List.mem_cons_self]; exact hoff)]
      | succ j =>
          have ha_len : (f a).length = W := hlen a List.mem_cons_self
          have hj : j < as.length := by simp at hidx; omega
          rw [show (j + 1) * W + offset = (f a).length + (j * W + offset) by rw [ha_len]; ring]
          rw [List.getElem?_append_right (by omega)]
          simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ]
          exact ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)) j hj

private theorem inlineOracleProg_slot_get (progA progB : OracleWordProg)
    {i offset : ℕ} (hi : i < progA.length) (hoff : offset < inlineSlotWidth progB) :
    (inlineOracleProg progA progB)[i * inlineSlotWidth progB + offset]? =
      (compileInlineSlot progA.length (maxRegProg progA) progB i (progA[i]'hi))[offset]? := by
  set W := inlineSlotWidth progB
  let f : ℕ → OracleWordProg := fun j =>
    compileInlineSlot progA.length (maxRegProg progA) progB j (progA.getD j (.haltConst false))
  have hflen : ∀ j ∈ List.range progA.length, (f j).length = W := fun j _ =>
    compileInlineSlot_length progA.length (maxRegProg progA) progB j _
  have htot : ((List.range progA.length).flatMap f).length = progA.length * W := by
    rw [List.length_flatMap]
    have hmap : (List.range progA.length).map (fun j => (f j).length) =
        List.replicate progA.length W := by
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact hflen j (List.mem_range.mpr (by simpa using hj))
    rw [hmap, list_sum_replicate]
  unfold inlineOracleProg
  rw [List.getElem?_append_left (by rw [htot]; nlinarith)]
  have hget := flatMap_const_len_getElem? (List.range progA.length) f W hflen i offset
    (by simp [hi]) hoff
  simpa [f, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hget

private theorem inlineOracleProg_falloff (progA progB : OracleWordProg) :
    (inlineOracleProg progA progB)[progA.length * inlineSlotWidth progB]? = some (.haltConst false) := by
  set W := inlineSlotWidth progB
  let f : ℕ → OracleWordProg := fun j =>
    compileInlineSlot progA.length (maxRegProg progA) progB j (progA.getD j (.haltConst false))
  have htot : ((List.range progA.length).flatMap f).length = progA.length * W := by
    rw [List.length_flatMap]
    have hmap : (List.range progA.length).map (fun j => (f j).length) =
        List.replicate progA.length W := by
      apply List.ext_getElem (by simp)
      intro j hj _
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact compileInlineSlot_length progA.length (maxRegProg progA) progB j _
    rw [hmap, list_sum_replicate]
  unfold inlineOracleProg
  change ((List.range progA.length).flatMap f ++ [.haltConst false])[progA.length * W]? = _
  rw [List.getElem?_append_right (by rw [htot])]
  simp [htot]

private theorem getReg_drop (regs : List Word) (k r : ℕ) :
    getReg (regs.drop k) r = getReg regs (r + k) := by
  unfold getReg
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

private theorem runOracleProgAux_agree_below_maxReg (prog : OracleWordProg) (O : Lang) :
    ∀ (budget : ℕ) (st₁ st₂ : OracleWordState),
      st₁.pc = st₂.pc →
      st₁.flag = st₂.flag →
      (∀ r < maxRegProg prog, getReg st₁.regs r = getReg st₂.regs r) →
      (runOracleProgAux prog O budget st₁).output =
        (runOracleProgAux prog O budget st₂).output := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
      intro st₁ st₂ hpc hfl hreg
      by_cases hpc_lt : st₁.pc < prog.length
      · have hsome₁ : prog[st₁.pc]? = some (prog[st₁.pc]'hpc_lt) := List.getElem?_eq_getElem hpc_lt
        have hsome₂ : prog[st₂.pc]? = some (prog[st₁.pc]'hpc_lt) := by rw [← hpc]; exact hsome₁
        set ins := prog[st₁.pc]'hpc_lt
        have hmax : maxRegInstr ins ≤ maxRegProg prog :=
          maxRegInstr_le_maxRegProg (List.mem_of_getElem? hsome₁)
        have hcost : stepCost st₁.regs ins = stepCost st₂.regs ins := by
          cases hins : ins with
          | copyReg s d _ =>
              rw [hins] at hmax
              have hs : s < maxRegProg prog := by simp [maxRegInstr] at hmax; omega
              simp [stepCost, hreg s hs]
          | queryOracle s _ _ | revReg s _ =>
              rw [hins] at hmax
              have hs : s < maxRegProg prog := by simp [maxRegInstr] at hmax; omega
              simp [stepCost, hreg s hs]
          | appendReg d s _ | eqBranch d s _ _ =>
              rw [hins] at hmax
              have hd : d < maxRegProg prog := by simp [maxRegInstr] at hmax; omega
              have hs : s < maxRegProg prog := by simp [maxRegInstr] at hmax; omega
              simp [stepCost, hreg d hd, hreg s hs]
          | haltConst _ | haltFlag | pushBit _ _ _ | popBranch _ _ _ _
          | clearReg _ _ | xorFlag _ _ | branchFlag _ _ | setFlag _ _ => rfl
        cases budget with
        | zero => rw [runOracleProgAux, runOracleProgAux]; simp [hsome₁, hsome₂]
        | succ k =>
            have hpos := stepCost_pos st₂.regs ins
            rw [runOracleProgAux_succ, runOracleProgAux_succ]
            simp only [stepOracleProg, hsome₁, hsome₂, hcost]
            by_cases hlt : k + 1 < stepCost st₂.regs ins
            · simp [hlt]
            · simp only [hlt, ↓reduceIte]
              have hrem : k + 1 - stepCost st₂.regs ins < k + 1 := by omega
              cases hins : ins with
              | haltConst _ => rfl
              | haltFlag => simp [hfl]
              | copyReg s d n =>
                  rw [hins] at hmax hrem
                  have hs : s < maxRegProg prog := by simp [maxRegInstr, Nat.max_le] at hmax; omega
                  exact ih _ hrem _ _ rfl hfl (fun r hr => by
                    rw [hreg s hs]
                    by_cases h : r = d
                    · subst h; rw [getReg_setReg_self, getReg_setReg_self]
                    · rw [getReg_setReg_ne _ h, getReg_setReg_ne _ h, hreg r hr])
              | pushBit d b n =>
                  rw [hins] at hmax hrem
                  have hd : d < maxRegProg prog := by simp [maxRegInstr] at hmax; omega
                  exact ih _ hrem _ _ rfl hfl (fun r hr => by
                    rw [hreg d hd]
                    by_cases h : r = d
                    · subst h; rw [getReg_setReg_self, getReg_setReg_self]
                    · rw [getReg_setReg_ne _ h, getReg_setReg_ne _ h, hreg r hr])
              | popBranch s onE onF onT =>
                  rw [hins] at hmax hrem
                  have hs : s < maxRegProg prog := by simp [maxRegInstr] at hmax; omega
                  dsimp only []
                  rw [hreg s hs]
                  cases getReg st₂.regs s with
                  | nil => exact ih _ hrem _ _ rfl hfl hreg
                  | cons bit tl =>
                      cases bit <;> exact ih _ hrem _ _ rfl hfl (fun r hr => by
                        by_cases h : r = s
                        · subst h; rw [getReg_setReg_self, getReg_setReg_self]
                        · rw [getReg_setReg_ne _ h, getReg_setReg_ne _ h, hreg r hr])
              | appendReg d s n =>
                  rw [hins] at hmax hrem
                  have hd : d < maxRegProg prog := by simp [maxRegInstr, Nat.max_le] at hmax; omega
                  have hs : s < maxRegProg prog := by simp [maxRegInstr, Nat.max_le] at hmax; omega
                  exact ih _ hrem _ _ rfl hfl (fun r hr => by
                    rw [hreg d hd, hreg s hs]
                    by_cases h : r = d
                    · subst h; rw [getReg_setReg_self, getReg_setReg_self]
                    · rw [getReg_setReg_ne _ h, getReg_setReg_ne _ h, hreg r hr])
              | clearReg d n =>
                  rw [hins] at hrem
                  exact ih _ hrem _ _ rfl hfl (fun r hr => by
                    by_cases h : r = d
                    · subst h; rw [getReg_setReg_self, getReg_setReg_self]
                    · rw [getReg_setReg_ne _ h, getReg_setReg_ne _ h, hreg r hr])
              | eqBranch r₁ r₂ e ne =>
                  rw [hins] at hmax hrem
                  have hr₁ : r₁ < maxRegProg prog := by simp [maxRegInstr, Nat.max_le] at hmax; omega
                  have hr₂ : r₂ < maxRegProg prog := by simp [maxRegInstr, Nat.max_le] at hmax; omega
                  dsimp only []
                  rw [hreg r₁ hr₁, hreg r₂ hr₂]
                  exact ih _ hrem _ _ rfl hfl hreg
              | queryOracle q f t =>
                  rw [hins] at hmax hrem
                  have hq : q < maxRegProg prog := by simp [maxRegInstr] at hmax; omega
                  dsimp only []
                  rw [hreg q hq]
                  exact ih _ hrem _ _ rfl rfl hreg
              | xorFlag b n =>
                  rw [hins] at hrem
                  exact ih _ hrem _ _ rfl (by simp [hfl]) hreg
              | branchFlag f t =>
                  rw [hins] at hrem
                  rw [hfl]; exact ih _ hrem _ _ rfl rfl hreg
              | setFlag b n =>
                  rw [hins] at hrem
                  exact ih _ hrem _ _ rfl rfl hreg
              | revReg d n =>
                  rw [hins] at hmax hrem
                  have hd : d < maxRegProg prog := by simp [maxRegInstr] at hmax; omega
                  exact ih _ hrem _ _ rfl hfl (fun r hr => by
                    rw [hreg d hd]
                    by_cases h : r = d
                    · subst h; rw [getReg_setReg_self, getReg_setReg_self]
                    · rw [getReg_setReg_ne _ h, getReg_setReg_ne _ h, hreg r hr])
      · have hnone₁ : prog[st₁.pc]? = none := List.getElem?_eq_none (by omega)
        have hnone₂ : prog[st₂.pc]? = none := by rw [← hpc]; exact hnone₁
        cases budget with
        | zero => rw [runOracleProgAux, runOracleProgAux]; simp [hnone₁, hnone₂]
        | succ k =>
            rw [runOracleProgAux_succ, runOracleProgAux_succ]
            simp [stepOracleProg, hnone₁, hnone₂]

private theorem step_inlineOracleProg_nonOracle (progA progB : OracleWordProg) (B : Lang)
    {stA stC : OracleWordState} {budgetA budgetC : ℕ} {ins : WordInstr}
    (hpc_lt : stA.pc < progA.length) (hsome : progA[stA.pc]? = some ins)
    (hnotq : ∀ q f t, ins ≠ .queryOracle q f t)
    (hpcC : stC.pc = stA.pc * inlineSlotWidth progB) (hfl : stC.flag = stA.flag)
    (hreg : ∀ r < maxRegProg progA, getReg stC.regs r = getReg stA.regs r)
    (hleA : stepCost stA.regs ins ≤ budgetA) (hleC : stepCost stA.regs ins ≤ budgetC) :
    (∃ out stA' stC',
      stepOracleProg progA B budgetA stA = .halted out stA' ∧
      stepOracleProg (inlineOracleProg progA progB) emptyOracle budgetC stC = .halted out stC') ∨
    (∃ stA' stC' insC,
      (inlineOracleProg progA progB)[stC.pc]? = some insC ∧
      stepCost stC.regs insC = stepCost stA.regs ins ∧
      stepOracleProg progA B budgetA stA = .stepped stA' ∧
      stepOracleProg (inlineOracleProg progA progB) emptyOracle budgetC stC = .stepped stC' ∧
      stC'.pc = min stA'.pc progA.length * inlineSlotWidth progB ∧
      stC'.flag = stA'.flag ∧
      (∀ r < maxRegProg progA, getReg stC'.regs r = getReg stA'.regs r)) := by
  set P := inlineOracleProg progA progB
  set regB := maxRegProg progA
  set W := inlineSlotWidth progB
  have hmax : maxRegInstr ins ≤ regB := maxRegInstr_le_maxRegProg (List.mem_of_getElem? hsome)
  have hW_pos : 0 < W := by simp [W, inlineSlotWidth]
  have hslot0 : P[stC.pc]? = (compileInlineSlot progA.length regB progB stA.pc ins)[0]? := by
    rw [hpcC]
    have hget := inlineOracleProg_slot_get progA progB hpc_lt hW_pos
    have hins_eq : progA[stA.pc]'hpc_lt = ins := Option.some.inj ((List.getElem?_eq_getElem hpc_lt).symm.trans hsome)
    simpa [P, regB, W, hins_eq] using hget
  have hnotA : ¬ (budgetA < stepCost stA.regs ins) := by omega
  have hnotC : ¬ (budgetC < stepCost stA.regs ins) := by omega
  cases ins with
  | queryOracle q f t => exact absurd rfl (hnotq q f t)
  | haltConst out =>
      left
      have hP0 : P[stC.pc]? = some (.haltConst out) := by rw [hslot0]; simp [compileInlineSlot]
      have hcost : stepCost stC.regs (.haltConst out) = stepCost stA.regs (.haltConst out) := rfl
      refine ⟨out, { stA with stepsUsed := stA.stepsUsed + stepCost stA.regs (.haltConst out) },
        { stC with stepsUsed := stC.stepsUsed + stepCost stC.regs (.haltConst out) }, ?_, ?_⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte]
  | haltFlag =>
      left
      have hP0 : P[stC.pc]? = some .haltFlag := by rw [hslot0]; simp [compileInlineSlot]
      have hcost : stepCost stC.regs .haltFlag = stepCost stA.regs .haltFlag := rfl
      refine ⟨stA.flag, { stA with stepsUsed := stA.stepsUsed + stepCost stA.regs .haltFlag },
        { stC with stepsUsed := stC.stepsUsed + stepCost stC.regs .haltFlag }, ?_, ?_⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hfl, hnotC, ↓reduceIte]
  | copyReg s d n =>
      right
      have hs : s < regB := by simp [maxRegInstr, Nat.max_le] at hmax; omega
      have hP0 : P[stC.pc]? = some (.copyReg s d (min n progA.length * W)) := by
        rw [hslot0]; simp [compileInlineSlot, W]
      have hcost : stepCost stC.regs (.copyReg s d (min n progA.length * W)) =
          stepCost stA.regs (.copyReg s d n) := by simp [stepCost, hreg s hs]
      refine ⟨{ stA with
          pc := n
          regs := setReg stA.regs d (getReg stA.regs s)
          stepsUsed := stA.stepsUsed + stepCost stA.regs (.copyReg s d n) },
        { stC with
          pc := min n progA.length * W
          regs := setReg stC.regs d (getReg stC.regs s)
          stepsUsed := stC.stepsUsed + stepCost stC.regs (.copyReg s d (min n progA.length * W)) },
        .copyReg s d (min n progA.length * W), hP0, hcost, ?_, ?_, rfl, hfl, fun r hr => ?_⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte]
      · dsimp only []
        rw [hreg s hs]
        by_cases hrd : r = d
        · subst hrd; rw [getReg_setReg_self, getReg_setReg_self]
        · rw [getReg_setReg_ne _ hrd, getReg_setReg_ne _ hrd, hreg r hr]
  | pushBit d bit n =>
      right
      have hd : d < regB := by simp [maxRegInstr] at hmax; omega
      have hP0 : P[stC.pc]? = some (.pushBit d bit (min n progA.length * W)) := by
        rw [hslot0]; simp [compileInlineSlot, W]
      have hcost : stepCost stC.regs (.pushBit d bit (min n progA.length * W)) =
          stepCost stA.regs (.pushBit d bit n) := rfl
      refine ⟨{ stA with
          pc := n
          regs := setReg stA.regs d (bit :: getReg stA.regs d)
          stepsUsed := stA.stepsUsed + stepCost stA.regs (.pushBit d bit n) },
        { stC with
          pc := min n progA.length * W
          regs := setReg stC.regs d (bit :: getReg stC.regs d)
          stepsUsed := stC.stepsUsed + stepCost stC.regs (.pushBit d bit (min n progA.length * W)) },
        .pushBit d bit (min n progA.length * W), hP0, hcost, ?_, ?_, rfl, hfl, fun r hr => ?_⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte]
      · dsimp only []
        rw [hreg d hd]
        by_cases hrd : r = d
        · subst hrd; rw [getReg_setReg_self, getReg_setReg_self]
        · rw [getReg_setReg_ne _ hrd, getReg_setReg_ne _ hrd, hreg r hr]
  | popBranch s onE onF onT =>
      right
      have hs : s < regB := by simp [maxRegInstr] at hmax; omega
      let insC := WordInstr.popBranch s (min onE progA.length * W)
        (min onF progA.length * W) (min onT progA.length * W)
      have hP0 : P[stC.pc]? = some insC := by
        rw [hslot0]; simp [compileInlineSlot, insC, W]
      have hcost : stepCost stC.regs insC = stepCost stA.regs (.popBranch s onE onF onT) := rfl
      cases hget : getReg stA.regs s with
      | nil =>
          refine ⟨{ stA with
              pc := onE
              stepsUsed := stA.stepsUsed + stepCost stA.regs (.popBranch s onE onF onT) },
            { stC with
              pc := min onE progA.length * W
              stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
            insC, hP0, hcost, ?_, ?_, rfl, hfl, hreg⟩
          · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte, hget]
          · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC, hreg s hs, hget]
      | cons bit tl =>
          cases bit with
          | false =>
              refine ⟨{ stA with
                  pc := onF
                  regs := setReg stA.regs s tl
                  stepsUsed := stA.stepsUsed + stepCost stA.regs (.popBranch s onE onF onT) },
                { stC with
                  pc := min onF progA.length * W
                  regs := setReg stC.regs s tl
                  stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
                insC, hP0, hcost, ?_, ?_, rfl, hfl, fun r hr => ?_⟩
              · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte, hget]
              · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC, hreg s hs, hget]
              · dsimp only []
                by_cases hrs : r = s
                · subst hrs; rw [getReg_setReg_self, getReg_setReg_self]
                · rw [getReg_setReg_ne _ hrs, getReg_setReg_ne _ hrs, hreg r hr]
          | true =>
              refine ⟨{ stA with
                  pc := onT
                  regs := setReg stA.regs s tl
                  stepsUsed := stA.stepsUsed + stepCost stA.regs (.popBranch s onE onF onT) },
                { stC with
                  pc := min onT progA.length * W
                  regs := setReg stC.regs s tl
                  stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
                insC, hP0, hcost, ?_, ?_, rfl, hfl, fun r hr => ?_⟩
              · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte, hget]
              · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC, hreg s hs, hget]
              · dsimp only []
                by_cases hrs : r = s
                · subst hrs; rw [getReg_setReg_self, getReg_setReg_self]
                · rw [getReg_setReg_ne _ hrs, getReg_setReg_ne _ hrs, hreg r hr]
  | appendReg d s n =>
      right
      have hd : d < regB := by simp [maxRegInstr, Nat.max_le] at hmax; omega
      have hs : s < regB := by simp [maxRegInstr, Nat.max_le] at hmax; omega
      let insC := WordInstr.appendReg d s (min n progA.length * W)
      have hP0 : P[stC.pc]? = some insC := by
        rw [hslot0]; simp [compileInlineSlot, insC, W]
      have hcost : stepCost stC.regs insC = stepCost stA.regs (.appendReg d s n) := by
        simp [stepCost, insC, hreg d hd, hreg s hs]
      refine ⟨{ stA with
          pc := n
          regs := setReg stA.regs d (getReg stA.regs d ++ getReg stA.regs s)
          stepsUsed := stA.stepsUsed + stepCost stA.regs (.appendReg d s n) },
        { stC with
          pc := min n progA.length * W
          regs := setReg stC.regs d (getReg stC.regs d ++ getReg stC.regs s)
          stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
        insC, hP0, hcost, ?_, ?_, rfl, hfl, fun r hr => ?_⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC]
      · dsimp only []
        rw [hreg d hd, hreg s hs]
        by_cases hrd : r = d
        · subst hrd; rw [getReg_setReg_self, getReg_setReg_self]
        · rw [getReg_setReg_ne _ hrd, getReg_setReg_ne _ hrd, hreg r hr]
  | clearReg d n =>
      right
      let insC := WordInstr.clearReg d (min n progA.length * W)
      have hP0 : P[stC.pc]? = some insC := by
        rw [hslot0]; simp [compileInlineSlot, insC, W]
      have hcost : stepCost stC.regs insC = stepCost stA.regs (.clearReg d n) := rfl
      refine ⟨{ stA with
          pc := n
          regs := setReg stA.regs d []
          stepsUsed := stA.stepsUsed + stepCost stA.regs (.clearReg d n) },
        { stC with
          pc := min n progA.length * W
          regs := setReg stC.regs d []
          stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
        insC, hP0, hcost, ?_, ?_, rfl, hfl, fun r hr => ?_⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC]
      · dsimp only []
        by_cases hrd : r = d
        · subst hrd; rw [getReg_setReg_self, getReg_setReg_self]
        · rw [getReg_setReg_ne _ hrd, getReg_setReg_ne _ hrd, hreg r hr]
  | eqBranch r₁ r₂ e ne =>
      right
      have hr₁ : r₁ < regB := by simp [maxRegInstr, Nat.max_le] at hmax; omega
      have hr₂ : r₂ < regB := by simp [maxRegInstr, Nat.max_le] at hmax; omega
      let insC := WordInstr.eqBranch r₁ r₂ (min e progA.length * W) (min ne progA.length * W)
      have hP0 : P[stC.pc]? = some insC := by
        rw [hslot0]; simp [compileInlineSlot, insC, W]
      have hcost : stepCost stC.regs insC = stepCost stA.regs (.eqBranch r₁ r₂ e ne) := by
        simp [stepCost, insC, hreg r₁ hr₁, hreg r₂ hr₂]
      refine ⟨{ stA with
          pc := if getReg stA.regs r₁ == getReg stA.regs r₂ then e else ne
          stepsUsed := stA.stepsUsed + stepCost stA.regs (.eqBranch r₁ r₂ e ne) },
        { stC with
          pc := if getReg stC.regs r₁ == getReg stC.regs r₂ then min e progA.length * W
            else min ne progA.length * W
          stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
        insC, hP0, hcost, ?_, ?_, ?_, hfl, hreg⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC]
      · dsimp only []
        simp only [hreg r₁ hr₁, hreg r₂ hr₂]
        split_ifs <;> rfl
  | xorFlag bit n =>
      right
      let insC := WordInstr.xorFlag bit (min n progA.length * W)
      have hP0 : P[stC.pc]? = some insC := by
        rw [hslot0]; simp [compileInlineSlot, insC, W]
      have hcost : stepCost stC.regs insC = stepCost stA.regs (.xorFlag bit n) := rfl
      refine ⟨{ stA with
          pc := n
          flag := xor stA.flag bit
          stepsUsed := stA.stepsUsed + stepCost stA.regs (.xorFlag bit n) },
        { stC with
          pc := min n progA.length * W
          flag := xor stC.flag bit
          stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
        insC, hP0, hcost, ?_, ?_, rfl, by simp [hfl], hreg⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC]
  | branchFlag f t =>
      right
      let insC := WordInstr.branchFlag (min f progA.length * W) (min t progA.length * W)
      have hP0 : P[stC.pc]? = some insC := by
        rw [hslot0]; simp [compileInlineSlot, insC, W]
      have hcost : stepCost stC.regs insC = stepCost stA.regs (.branchFlag f t) := rfl
      refine ⟨{ stA with
          pc := if stA.flag then t else f
          stepsUsed := stA.stepsUsed + stepCost stA.regs (.branchFlag f t) },
        { stC with
          pc := if stC.flag then min t progA.length * W else min f progA.length * W
          stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
        insC, hP0, hcost, ?_, ?_, ?_, hfl, hreg⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC]
      · dsimp only []
        rw [hfl]; split_ifs <;> rfl
  | setFlag bit n =>
      right
      let insC := WordInstr.setFlag bit (min n progA.length * W)
      have hP0 : P[stC.pc]? = some insC := by
        rw [hslot0]; simp [compileInlineSlot, insC, W]
      have hcost : stepCost stC.regs insC = stepCost stA.regs (.setFlag bit n) := rfl
      refine ⟨{ stA with
          pc := n
          flag := bit
          stepsUsed := stA.stepsUsed + stepCost stA.regs (.setFlag bit n) },
        { stC with
          pc := min n progA.length * W
          flag := bit
          stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
        insC, hP0, hcost, ?_, ?_, rfl, rfl, hreg⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC]
  | revReg d n =>
      right
      have hd : d < regB := by simp [maxRegInstr] at hmax; omega
      let insC := WordInstr.revReg d (min n progA.length * W)
      have hP0 : P[stC.pc]? = some insC := by
        rw [hslot0]; simp [compileInlineSlot, insC, W]
      have hcost : stepCost stC.regs insC = stepCost stA.regs (.revReg d n) := by
        simp [stepCost, insC, hreg d hd]
      refine ⟨{ stA with
          pc := n
          regs := setReg stA.regs d (getReg stA.regs d).reverse
          stepsUsed := stA.stepsUsed + stepCost stA.regs (.revReg d n) },
        { stC with
          pc := min n progA.length * W
          regs := setReg stC.regs d (getReg stC.regs d).reverse
          stepsUsed := stC.stepsUsed + stepCost stC.regs insC },
        insC, hP0, hcost, ?_, ?_, rfl, hfl, fun r hr => ?_⟩
      · simp only [stepOracleProg, hsome, hnotA, ↓reduceIte]
      · simp only [stepOracleProg, hP0, hcost, hnotC, ↓reduceIte, insC]
      · dsimp only []
        rw [hreg d hd]
        by_cases hrd : r = d
        · subst hrd; rw [getReg_setReg_self, getReg_setReg_self]
        · rw [getReg_setReg_ne _ hrd, getReg_setReg_ne _ hrd, hreg r hr]

private theorem runOracleProgAux_queryLog_sub_local (prog : OracleWordProg) (O : Lang) :
    ∀ (budget : ℕ) (st : OracleWordState) (q : Word),
      q ∈ st.queryLog → q ∈ (runOracleProgAux prog O budget st).finalState.queryLog := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
      intro st q hq
      cases budget with
      | zero =>
          unfold runOracleProgAux
          cases prog[st.pc]? <;> exact hq
      | succ b =>
          rw [runOracleProgAux_succ]
          cases hpc : prog[st.pc]? with
          | none => simp [stepOracleProg, hpc]; exact hq
          | some ins =>
              have hpos := stepCost_pos st.regs ins
              by_cases hlt : b + 1 < stepCost st.regs ins
              · simp [stepOracleProg, hpc, hlt]; exact hq
              · simp only [stepOracleProg, hpc, hlt, ↓reduceIte]
                have hrem : b + 1 - stepCost st.regs ins < b + 1 := by omega
                cases ins with
                | haltConst _ | haltFlag => exact hq
                | copyReg _ _ _ | pushBit _ _ _ | appendReg _ _ _ | clearReg _ _
                | eqBranch _ _ _ _ | xorFlag _ _ | branchFlag _ _ | setFlag _ _ | revReg _ _ =>
                    exact ih _ hrem _ q hq
                | popBranch s _ _ _ =>
                    cases hget : getReg st.regs s with
                    | nil =>
                        simp only [hget]
                        exact ih _ hrem _ q hq
                    | cons bit _ =>
                        cases bit <;> (simp only [hget]; exact ih _ hrem _ q hq)
                | queryOracle qreg _ _ =>
                    exact ih _ hrem _ q (List.mem_append_left _ hq)

private theorem run_inlineOracleProg_sim (progA progB : OracleWordProg) (hfB : IsOracleFree progB)
    (B : Lang) (tB : ℕ → ℕ) (hB_mono : ∀ m₁ m₂, m₁ ≤ m₂ → tB m₁ ≤ tB m₂)
    (hB_dec : ∀ q : Word, evalOracleProg progB emptyOracle q (tB q.length) = some (B q)) :
    ∀ (budgetA : ℕ) (stA stC : OracleWordState) (QMax : ℕ) (b : Bool),
      stC.pc = min stA.pc progA.length * inlineSlotWidth progB →
      stC.flag = stA.flag →
      (∀ r < maxRegProg progA, getReg stC.regs r = getReg stA.regs r) →
      (∀ q ∈ (runOracleProgAux progA B budgetA stA).finalState.queryLog, q.length ≤ QMax) →
      (runOracleProgAux progA B budgetA stA).output = some b →
      (runOracleProgAux (inlineOracleProg progA progB) emptyOracle
        ((budgetA + 1) * (tB QMax + QMax + maxRegProg progB + 4)) stC).output = some b := by
  set P := inlineOracleProg progA progB
  set regB := maxRegProg progA
  set rB := maxRegProg progB
  set W := inlineSlotWidth progB
  intro budgetA
  induction budgetA using Nat.strong_induction_on with
  | _ budgetA ih =>
      intro stA stC QMax b hpc hfl hreg hqmax hout
      let stepFactor := tB QMax + QMax + rB + 4
      have hsf_ge : 1 ≤ stepFactor := by omega
      by_cases hpc_lt : stA.pc < progA.length
      · have hsome : progA[stA.pc]? = some (progA[stA.pc]'hpc_lt) := List.getElem?_eq_getElem hpc_lt
        set ins := progA[stA.pc]'hpc_lt
        have hmem_ins : ins ∈ progA := List.mem_of_getElem? hsome
        have hmax_ins : maxRegInstr ins ≤ regB := maxRegInstr_le_maxRegProg hmem_ins
        have hmin : min stA.pc progA.length = stA.pc := Nat.min_eq_left (Nat.le_of_lt hpc_lt)
        have hpcC : stC.pc = stA.pc * W := by rw [hpc, hmin]
        cases budgetA with
        | zero =>
            rw [runOracleProgAux] at hout
            simp [hsome] at hout
        | succ k =>
            have hpos := stepCost_pos stA.regs ins
            have hle : stepCost stA.regs ins ≤ k + 1 := by
              by_contra hlt
              have hlt' : k + 1 < stepCost stA.regs ins := Nat.lt_of_not_ge hlt
              rw [runOracleProgAux_succ] at hout
              simp [stepOracleProg, hsome, hlt'] at hout
            have hnotlt : ¬ (k + 1 < stepCost stA.regs ins) := by omega
            have hrem_lt : k + 1 - stepCost stA.regs ins < k + 1 := by omega
            have hbig_ge_step : stepCost stA.regs ins ≤ (k + 1 + 1) * stepFactor := by
              have : k + 1 ≤ (k + 1 + 1) * stepFactor := by nlinarith
              omega
            have hrem_budget : (k + 1 - stepCost stA.regs ins + 1) * stepFactor ≤
                (k + 1 + 1) * stepFactor - stepCost stA.regs ins := by
              have h1 : (k + 1 - stepCost stA.regs ins + 1) * stepFactor +
                  stepCost stA.regs ins * stepFactor = (k + 1 + 1) * stepFactor := by
                have hadd : (k + 1 - stepCost stA.regs ins + 1) + stepCost stA.regs ins =
                    k + 1 + 1 := by omega
                rw [← Nat.add_mul, hadd]
              have h2 : stepCost stA.regs ins ≤ stepCost stA.regs ins * stepFactor := by nlinarith
              omega
            by_cases hqcase : ∃ qreg onF onT, ins = .queryOracle qreg onF onT
            · obtain ⟨qreg, onF, onT, hins⟩ := hqcase
              have hprogA_eq : progA[stA.pc]'hpc_lt = .queryOracle qreg onF onT := hins
              have hW_pos : 0 < W := by simp [W, inlineSlotWidth]
              have hslot0 : P[stA.pc * W]? =
                  (compileInlineSlot progA.length regB progB stA.pc (.queryOracle qreg onF onT))[0]? := by
                have hg := inlineOracleProg_slot_get progA progB hpc_lt hW_pos
                rw [hprogA_eq] at hg
                exact hg
              rw [hins] at hmax_ins hpos hle hnotlt hrem_lt hbig_ge_step hrem_budget
              have hq_lt : qreg < regB := by simp [maxRegInstr] at hmax_ins; omega
              let q := getReg stA.regs qreg
              have hqC : getReg stC.regs qreg = q := hreg qreg hq_lt
              have hq_in_log : q ∈ (runOracleProgAux progA B (k + 1) stA).finalState.queryLog := by
                rw [runOracleProgAux_succ]
                simp only [stepOracleProg, hsome, hins, hnotlt, ↓reduceIte]
                exact runOracleProgAux_queryLog_sub_local progA B _ _ q (by simp [q])
              have hq_len : q.length ≤ QMax := hqmax q hq_in_log
              have htBq : tB q.length ≤ tB QMax := hB_mono _ _ hq_len
              let base := stA.pc * W
              let clrStart := base + 1
              let setFPC := clrStart + rB
              let subBase := setFPC + 1
              let remA := k + 1 - stepCost stA.regs (.queryOracle qreg onF onT)
              let restBudget := (remA + 1) * stepFactor
              have htot_ge : (1 + q.length) + rB + 1 + (tB q.length + 1) + restBudget ≤
                  (k + 1 + 1) * stepFactor := by
                have hmul : (remA + 1) * stepFactor + stepFactor ≤ (k + 1 + 1) * stepFactor := by
                  have : (remA + 1) + 1 ≤ k + 1 + 1 := by omega
                  have := Nat.mul_le_mul_right stepFactor this
                  linarith
                dsimp only [restBudget, stepFactor] at hmul ⊢
                omega
              have hP_copy : P[stC.pc]? = some (.copyReg qreg regB clrStart) := by
                rw [hpcC, hslot0]; simp [compileInlineSlot, clrStart, base, W]
              have hcost_copy : stepCost stC.regs (.copyReg qreg regB clrStart) = 1 + q.length := by
                simp [stepCost, hqC]
              let st1 : OracleWordState :=
                { stC with
                  pc := clrStart
                  regs := setReg stC.regs regB q
                  stepsUsed := stC.stepsUsed + (1 + q.length) }
              have hslot_unfold :
                  compileInlineSlot progA.length regB progB stA.pc (.queryOracle qreg onF onT) =
                    [WordInstr.copyReg qreg regB clrStart] ++
                    (clearRegsProg (regB + 1) rB clrStart ++
                    ([WordInstr.setFlag false subBase] ++
                    (redirectProg progB regB subBase (min onF progA.length * W)
                      (min onT progA.length * W) ++
                    List.replicate (W - ([WordInstr.copyReg qreg regB clrStart] ++
                      clearRegsProg (regB + 1) rB clrStart ++
                      [WordInstr.setFlag false subBase] ++
                      redirectProg progB regB subBase (min onF progA.length * W)
                        (min onT progA.length * W)).length) (.haltConst false)))) := by
                simp [compileInlineSlot, clrStart, setFPC, subBase, base, rB, W, List.append_assoc]
              have hclr_code : ∀ i < rB,
                  P[clrStart + i]? = (clearRegsProg (regB + 1) rB clrStart)[i]? := by
                intro i hi
                have hoff : 1 + i < W := by simp [W, inlineSlotWidth, rB]; omega
                rw [show clrStart + i = stA.pc * W + (1 + i) by omega,
                  inlineOracleProg_slot_get progA progB hpc_lt hoff, hprogA_eq, hslot_unfold]
                rw [List.getElem?_append_right (by simp), List.length_singleton,
                  show 1 + i - 1 = i by omega]
                rw [List.getElem?_append_left (by simp [hi])]
              obtain ⟨st2, hrun_clr, hpc2, -, hclr_zero, hclr_out⟩ :=
                run_clearRegsProg P emptyOracle rB (regB + 1) clrStart
                  (1 + (tB q.length + 1) + restBudget) st1 rfl hclr_code
              have hP_setF : P[st2.pc]? = some (.setFlag false subBase) := by
                rw [hpc2]
                have hoff : 1 + rB < W := by simp [W, inlineSlotWidth, rB]; omega
                rw [show clrStart + rB = stA.pc * W + (1 + rB) by omega,
                  inlineOracleProg_slot_get progA progB hpc_lt hoff, hprogA_eq, hslot_unfold]
                rw [List.getElem?_append_right (by simp), List.length_singleton,
                  show 1 + rB - 1 = rB by omega]
                rw [List.getElem?_append_right (by simp), clearRegsProg_length, Nat.sub_self]
                rfl
              let st3 : OracleWordState :=
                { st2 with pc := subBase, flag := false, stepsUsed := st2.stepsUsed + 1 }
              have hsub_code : ∀ i (hi : i < progB.length),
                  P[subBase + i]? = some (redirectInstr progB.length regB subBase
                    (min onF progA.length * W) (min onT progA.length * W) (progB[i]'hi)) := by
                intro i hi
                have hoff : 1 + rB + 1 + i < W := by simp [W, inlineSlotWidth, rB]; omega
                rw [show subBase + i = stA.pc * W + (1 + rB + 1 + i) by omega,
                  inlineOracleProg_slot_get progA progB hpc_lt hoff, hprogA_eq, hslot_unfold]
                rw [List.getElem?_append_right (by simp; omega), List.length_singleton,
                  show 1 + rB + 1 + i - 1 = rB + (1 + i) by omega]
                rw [List.getElem?_append_right (by simp), clearRegsProg_length,
                  show rB + (1 + i) - rB = 1 + i by omega]
                rw [List.getElem?_append_right (by simp), List.length_singleton,
                  show 1 + i - 1 = i by omega]
                rw [List.getElem?_append_left (by simp [redirectProg]; omega)]
                unfold redirectProg
                rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map,
                  List.getElem?_eq_getElem hi]
                rfl
              have hsub_fall : P[subBase + progB.length]? =
                  some (.setFlag false (min onF progA.length * W)) := by
                have hoff : 1 + rB + 1 + progB.length < W := by
                  simp [W, inlineSlotWidth, rB]; omega
                rw [show subBase + progB.length = stA.pc * W + (1 + rB + 1 + progB.length) by omega,
                  inlineOracleProg_slot_get progA progB hpc_lt hoff, hprogA_eq, hslot_unfold]
                rw [List.getElem?_append_right (by simp; omega), List.length_singleton,
                  show 1 + rB + 1 + progB.length - 1 = rB + (1 + progB.length) by omega]
                rw [List.getElem?_append_right (by simp), clearRegsProg_length,
                  show rB + (1 + progB.length) - rB = 1 + progB.length by omega]
                rw [List.getElem?_append_right (by simp), List.length_singleton,
                  show 1 + progB.length - 1 = progB.length by omega]
                rw [List.getElem?_append_left (by simp [redirectProg])]
                unfold redirectProg
                rw [List.getElem?_append_right (by simp)]
                simp
              let stB_init : OracleWordState :=
                { initState q with regs := st3.regs.drop regB }
              have hreg_B_drop : ∀ r, getReg st3.regs (r + regB) = getReg stB_init.regs r :=
                fun r => (getReg_drop st3.regs regB r).symm
              have hreg_B_agree : ∀ r < rB,
                  getReg stB_init.regs r = getReg (initState q).regs r := by
                intro r hr
                rw [← hreg_B_drop r]
                cases r with
                | zero =>
                    have hst2 : getReg st3.regs (0 + regB) = getReg st1.regs regB := by
                      simpa [st3] using hclr_out regB (Or.inl (by omega))
                    rw [hst2]
                    dsimp only [st1]
                    rw [getReg_setReg_self]
                    rfl
                | succ j =>
                    have hst2 : getReg st3.regs (j + 1 + regB) = [] :=
                      hclr_zero (j + 1 + regB) (by omega) (by omega)
                    rw [hst2]
                    simp [initState, getReg]
              have houtB : (runOracleProgAux progB emptyOracle (tB q.length) stB_init).output =
                  some (B q) := by
                rw [runOracleProgAux_agree_below_maxReg progB emptyOracle (tB q.length)
                  stB_init (initState q) rfl rfl hreg_B_agree]
                exact hB_dec q
              obtain ⟨stEnd, extra, hrun_sub, hpcE, hflE, hbelE, _, _⟩ :=
                runOracleProgAux_subroutine progB P hfB emptyOracle regB subBase
                  (min onF progA.length * W) (min onT progA.length * W) hsub_code hsub_fall
                  (tB q.length) stB_init st3 restBudget (B q)
                  (by simp [st3, stB_init, initState]) rfl hreg_B_drop houtB
              rw [runOracleProgAux_succ] at hout
              simp only [stepOracleProg, hsome, hins, hnotlt, ↓reduceIte] at hout
              have hih := ih remA hrem_lt
                { stA with
                  pc := if B q then onT else onF
                  flag := B q
                  stepsUsed := stA.stepsUsed + stepCost stA.regs (.queryOracle qreg onF onT)
                  queriesIssued := stA.queriesIssued + 1
                  maxQueryLen := max stA.maxQueryLen q.length
                  queryLog := stA.queryLog ++ [q] }
                stEnd QMax b
                (by cases hBq : B q <;> simpa [hBq] using hpcE)
                hflE
                (fun r hr => by
                  rw [hbelE r hr]
                  have h1 : getReg st3.regs r = getReg st1.regs r :=
                    hclr_out r (Or.inl (by omega))
                  rw [h1]
                  simpa [st1] using (getReg_setReg_ne stC.regs (by omega) q).trans (hreg r hr))
                (fun u hu => hqmax u (by
                  rw [runOracleProgAux_succ]
                  simpa [stepOracleProg, hsome, hins, hnotlt, q, remA] using hu))
                (by simpa [q, remA] using hout)
              have hsub_out :
                  (runOracleProgAux P emptyOracle (restBudget + extra) stEnd).output =
                    some b := by
                have hm := runOracleProgAux_mono P emptyOracle restBudget stEnd
                  (restBudget + extra) b (by omega) hih
                exact (congrArg RunResult.output hm).trans hih
              have hchain :
                  (runOracleProgAux P emptyOracle
                    ((1 + q.length) + rB + 1 + (tB q.length + 1) + restBudget) stC).output =
                    some b := by
                have hstep1 :
                    runOracleProgAux P emptyOracle
                      ((1 + q.length) + rB + 1 + (tB q.length + 1) + restBudget) stC =
                    runOracleProgAux P emptyOracle
                      (rB + (1 + (tB q.length + 1) + restBudget)) st1 := by
                  rw [show (1 + q.length) + rB + 1 + (tB q.length + 1) + restBudget =
                      (q.length + rB + 1 + (tB q.length + 1) + restBudget) + 1 by omega,
                    runOracleProgAux_succ]
                  simp only [stepOracleProg, hP_copy, hcost_copy,
                    show ¬ (q.length + rB + 1 + (tB q.length + 1) + restBudget + 1 <
                      1 + q.length) by omega, ↓reduceIte]
                  have hrem_eq : q.length + rB + 1 + (tB q.length + 1) + restBudget + 1 -
                      (1 + q.length) = rB + (1 + (tB q.length + 1) + restBudget) := by omega
                  rw [hrem_eq, hqC]
                have hstep3 :
                    runOracleProgAux P emptyOracle (1 + (tB q.length + 1) + restBudget) st2 =
                    runOracleProgAux P emptyOracle (tB q.length + 1 + restBudget) st3 := by
                  rw [show 1 + (tB q.length + 1) + restBudget =
                      ((tB q.length + 1) + restBudget) + 1 by omega,
                    runOracleProgAux_succ]
                  simp only [stepOracleProg, hP_setF, stepCost,
                    show ¬ ((tB q.length + 1) + restBudget + 1 < 1) by omega, ↓reduceIte]
                  have hrem_eq : tB q.length + 1 + restBudget + 1 - 1 =
                      tB q.length + 1 + restBudget := by omega
                  rw [hrem_eq]
                rw [hstep1, hrun_clr, hstep3, hrun_sub]
                exact hsub_out
              have hmono := runOracleProgAux_mono P emptyOracle _ stC
                ((k + 1 + 1) * stepFactor) b htot_ge hchain
              exact (congrArg RunResult.output hmono).trans hchain
            · have hnotq : ∀ q f t, ins ≠ .queryOracle q f t := fun q f t h =>
                hqcase ⟨q, f, t, h⟩
              have hpos_tot : 1 ≤ (k + 1 + 1) * stepFactor := by nlinarith
              rcases step_inlineOracleProg_nonOracle progA progB B hpc_lt hsome hnotq hpcC hfl hreg
                  hle hbig_ge_step with
                ⟨out, stA', stC', hstepA, hstepC⟩ |
                ⟨stA', stC', insC, hP0, hcostC, hstepA, hstepC, hpc', hfl', hreg'⟩
              · rw [runOracleProgAux_succ] at hout
                rw [hstepA] at hout
                have hb : out = b := Option.some.inj hout
                subst hb
                rw [show (k + 1 + 1) * stepFactor = ((k + 1 + 1) * stepFactor - 1) + 1 by omega,
                  runOracleProgAux_succ]
                rw [show ((k + 1 + 1) * stepFactor - 1) + 1 = (k + 1 + 1) * stepFactor by omega,
                  hstepC]
              · rw [runOracleProgAux_succ] at hout
                rw [hstepA, hsome] at hout
                dsimp only [] at hout
                have hih := ih _ hrem_lt stA' stC' QMax b hpc' hfl' hreg'
                  (fun q hq => hqmax q (by
                    rw [runOracleProgAux_succ, hstepA, hsome]; simpa using hq))
                  hout
                rw [show (k + 1 + 1) * stepFactor = ((k + 1 + 1) * stepFactor - 1) + 1 by omega,
                  runOracleProgAux_succ]
                rw [show ((k + 1 + 1) * stepFactor - 1) + 1 = (k + 1 + 1) * stepFactor by omega,
                  hstepC, hP0]
                dsimp only []
                rw [hcostC]
                have hm := runOracleProgAux_mono P emptyOracle _ stC' _ b hrem_budget hih
                exact (congrArg RunResult.output hm).trans hih
      · have hnone : progA[stA.pc]? = none := List.getElem?_eq_none (by omega)
        have hmin : min stA.pc progA.length = progA.length := Nat.min_eq_right (by omega)
        have hpcC : stC.pc = progA.length * W := by rw [hpc, hmin]
        have hb : b = false := by
          cases budgetA with
          | zero => rw [runOracleProgAux] at hout; simp [hnone] at hout; exact hout
          | succ k => rw [runOracleProgAux_succ] at hout; simp [stepOracleProg, hnone] at hout; exact hout
        subst hb
        have hfall : P[stC.pc]? = some (.haltConst false) := by
          rw [hpcC]
          exact inlineOracleProg_falloff progA progB
        have hpos_tot : 1 ≤ (budgetA + 1) * stepFactor := by nlinarith
        rw [show (budgetA + 1) * stepFactor = ((budgetA + 1) * stepFactor - 1) + 1 by omega,
          runOracleProgAux_succ]
        rw [show ((budgetA + 1) * stepFactor - 1) + 1 = (budgetA + 1) * stepFactor by omega]
        simp only [stepOracleProg, hfall, stepCost,
          show ¬ ((budgetA + 1) * stepFactor < 1) by omega, ↓reduceIte]

/-- **Sharpness Contrast 3 (`lynch75_poly_oracle_cannot_speedup_beyond_poly`):**
Easy oracles give zero super-polynomial speedup: if `B ∈ P` and `A ∈ P^B`, then `A ∈ P`.
Equivalently, `P^B = P` whenever `B ∈ P`. -/
theorem lynch75_poly_oracle_cannot_speedup_beyond_poly {B A : Lang}
    (hB : InP B) (hA : InPRel B A) : InP A := by
  obtain ⟨cB, kB, progB, hfB, hdecB⟩ := hB
  obtain ⟨cA, kA, progA, hdecA⟩ := hA
  let rB := maxRegProg progB
  let C : ℕ := (cA + 1) * (cB * (cA + 1) ^ kB + cA + rB + 4)
  let K : ℕ := kA + (kA * kB + kA)
  refine ⟨C, K, inlineOracleProg progA progB, isOracleFree_inlineOracleProg progA hfB, fun x => ?_⟩
  let n := x.length
  let tA := cA * (n + 1) ^ kA
  let tB := fun m => cB * (m + 1) ^ kB
  have htB_mono : ∀ m₁ m₂, m₁ ≤ m₂ → tB m₁ ≤ tB m₂ := fun m₁ m₂ hle =>
    Nat.mul_le_mul_left cB (Nat.pow_le_pow_left (by omega) kB)
  have hqmax : ∀ q ∈ (runOracleProgAux progA B tA (initState x)).finalState.queryLog, q.length ≤ tA :=
    (runOracleProg_resource_bounds progA B x tA).2.2.2
  have hsim := run_inlineOracleProg_sim progA progB hfB B tB htB_mono hdecB
    tA (initState x) (initState x) tA (A x)
    (by simp [initState]) rfl (fun _ _ => rfl) hqmax (hdecA x)
  have hbound : (tA + 1) * (tB tA + tA + rB + 4) ≤ C * (n + 1) ^ K := by
    have hpow_ge1 : 1 ≤ (n + 1) ^ kA := Nat.one_le_pow kA (n + 1) (by omega)
    have h1 : tA + 1 ≤ (cA + 1) * (n + 1) ^ kA := by
      have : tA + 1 = cA * (n + 1) ^ kA + 1 := rfl
      nlinarith
    have h2 : tB tA ≤ cB * (cA + 1) ^ kB * (n + 1) ^ (kA * kB) := by
      calc tB tA = cB * (tA + 1) ^ kB := rfl
        _ ≤ cB * ((cA + 1) * (n + 1) ^ kA) ^ kB :=
            Nat.mul_le_mul_left cB (Nat.pow_le_pow_left h1 kB)
        _ = cB * ((cA + 1) ^ kB * ((n + 1) ^ kA) ^ kB) := by rw [Nat.mul_pow]
        _ = cB * (cA + 1) ^ kB * (n + 1) ^ (kA * kB) := by rw [← Nat.pow_mul, Nat.mul_assoc]
    have hpow_le1 : (n + 1) ^ (kA * kB) ≤ (n + 1) ^ (kA * kB + kA) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_le2 : (n + 1) ^ kA ≤ (n + 1) ^ (kA * kB + kA) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow_ge1' : 1 ≤ (n + 1) ^ (kA * kB + kA) := Nat.one_le_pow _ _ (by omega)
    have h3 : tB tA + tA + rB + 4 ≤
        (cB * (cA + 1) ^ kB + cA + rB + 4) * (n + 1) ^ (kA * kB + kA) := by
      have ha : tB tA ≤ cB * (cA + 1) ^ kB * (n + 1) ^ (kA * kB + kA) :=
        le_trans h2 (Nat.mul_le_mul_left _ hpow_le1)
      have hb : tA ≤ cA * (n + 1) ^ (kA * kB + kA) :=
        Nat.mul_le_mul_left cA hpow_le2
      have hc : rB + 4 ≤ (rB + 4) * (n + 1) ^ (kA * kB + kA) := by nlinarith
      calc tB tA + tA + rB + 4
          ≤ cB * (cA + 1) ^ kB * (n + 1) ^ (kA * kB + kA) +
            cA * (n + 1) ^ (kA * kB + kA) + (rB + 4) * (n + 1) ^ (kA * kB + kA) := by omega
        _ = (cB * (cA + 1) ^ kB + cA + rB + 4) * (n + 1) ^ (kA * kB + kA) := by ring
    calc (tA + 1) * (tB tA + tA + rB + 4)
        ≤ ((cA + 1) * (n + 1) ^ kA) *
            ((cB * (cA + 1) ^ kB + cA + rB + 4) * (n + 1) ^ (kA * kB + kA)) :=
            Nat.mul_le_mul h1 h3
      _ = C * ((n + 1) ^ kA * (n + 1) ^ (kA * kB + kA)) := by dsimp only [C]; ring
      _ = C * (n + 1) ^ K := by rw [← Nat.pow_add]
  have hm := runOracleProgAux_mono (inlineOracleProg progA progB) emptyOracle _ (initState x)
    (C * (n + 1) ^ K) (A x) hbound hsim
  exact (congrArg RunResult.output hm).trans hsim

/-- **Hard-Language Oracle Dichotomy (`lynch75_hard_lang_needs_nonP_oracle`):**
If `A ∉ P`, then NO oracle `B ∈ P` can decide `A` in `P^B`, yet there STILL exists a
`DTIME(2^{2^n})`-complex, `P`-bi-immune, non-sparse oracle `B` (`≰_1^p SPARSE`) such that
`A ≤_{2-tt,⊕}^p B` and `A ∈ P^B`. -/
theorem lynch75_hard_lang_needs_nonP_oracle (A : Lang) (hnotP : ¬ InP A) :
    (∀ B : Lang, InP B → ¬ InPRel B A) ∧
    ∃ B : Lang,
      IsWholeDomainCore doubleExp B ∧
      IsPBiImmune B ∧
      ¬ IsSparse B ∧
      (∀ S : Lang, IsSparse S → ¬ OneOneReduces B S) ∧
      TwoTTXorReduces A B ∧
      InPRel B A := by
  refine ⟨fun B hB hAB => hnotP (lynch75_poly_oracle_cannot_speedup_beyond_poly hB hAB), ?_⟩
  obtain ⟨B, h2, _, hp, hcore, _, hbi, _, _, hns, _, hno1, _⟩ :=
    lynch75_master_oracle_speedup_and_sparse_separation A
  exact ⟨B, hcore, hbi, hns, hno1, h2, hp⟩

/-- **Master Sharpness Suite (`lynch75_master_sharpness_suite`):**
Combines all three exact sharpness boundaries of Lynch (1975) in a single theorem:
1. `1`-query prefix reductions preserve `P`-bi-immunity (whereas `2`-query XOR reductions collapse
   every `A` to a `P`-bi-immune oracle).
2. Tally sets are never `P`-bi-immune, whereas `1`-sparse sets can be `P`-bi-immune.
3. Easy oracles `B ∈ P` satisfy `P^B = P` (zero super-polynomial speedup). -/
theorem lynch75_master_sharpness_suite :
    (∀ A B : Lang, IsPBiImmune B → (∀ b : Bool, (∀ x, A x = B (b :: x)) → IsPBiImmune A)) ∧
    (∀ T : Lang, IsTally T → ¬ IsPBiImmune T) ∧
    (∃ S : Lang, IsSparse S ∧ IsPBiImmune S) ∧
    (∀ B A : Lang, InP B → InPRel B A → InP A) :=
  ⟨fun _ _ hB b h => (lynch75_one_query_prefix_preserves_p_bi_immunity b hB h).1,
    fun _ hT => lynch75_tally_not_p_bi_immune hT,
    lynch75_exists_one_sparse_p_bi_immune,
    fun _ _ hB hA => lynch75_poly_oracle_cannot_speedup_beyond_poly hB hA⟩

/-! ## Section 4: Executable `decide`-Checked Finite Witnesses -/

/-- Structurally recursive evaluator agreeing identically with `runOracleProgAux` whenever
`budget ≤ fuel`, enabling kernel-checked `decide` execution on concrete finite witnesses. -/
def runOracleProgFuel (prog : OracleWordProg) (O : Lang) :
    ℕ → ℕ → OracleWordState → RunResult
  | 0, _, st =>
      match prog[st.pc]? with
      | none => ⟨some false, st⟩
      | some _ => ⟨none, st⟩
  | fuel + 1, budget, st =>
      match budget with
      | 0 =>
          match prog[st.pc]? with
          | none => ⟨some false, st⟩
          | some _ => ⟨none, st⟩
      | b + 1 =>
          match stepOracleProg prog O (b + 1) st with
          | .halted out st' => ⟨some out, st'⟩
          | .outOfTime st' => ⟨none, st'⟩
          | .stepped st' =>
              match prog[st.pc]? with
              | none => ⟨some false, st'⟩
              | some ins =>
                  runOracleProgFuel prog O fuel (b + 1 - max 1 (stepCost st.regs ins)) st'

/-- Kernel equivalence between structural `runOracleProgFuel` and well-founded `runOracleProgAux`. -/
theorem runOracleProgFuel_eq (prog : OracleWordProg) (O : Lang) :
    ∀ (budget fuel : ℕ) (st : OracleWordState),
      budget ≤ fuel →
      runOracleProgFuel prog O fuel budget st = runOracleProgAux prog O budget st := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ budget ih =>
      intro fuel st hle
      cases budget with
      | zero =>
          cases fuel <;> (rw [runOracleProgFuel, runOracleProgAux]; rfl)
      | succ b =>
          obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
          rw [runOracleProgAux_succ]
          simp only [runOracleProgFuel]
          cases hstep : stepOracleProg prog O (b + 1) st with
          | halted out st' => rfl
          | outOfTime st' => rfl
          | stepped st' =>
              cases hpc : prog[st.pc]? with
              | none => simp [stepOracleProg, hpc] at hstep
              | some ins =>
                  have hpos := stepCost_pos st.regs ins
                  have hlt : b + 1 - stepCost st.regs ins < b + 1 := by omega
                  have hle' : b + 1 - stepCost st.regs ins ≤ f := by omega
                  simpa [max_one_stepCost] using ih _ hlt f st' hle'

/-- Structural `evalOracleProg` wrapper reducing directly under `decide`. -/
def evalOracleProgExec (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) : Option Bool :=
  (runOracleProgFuel prog O budget budget (initState x)).output

/-- Structural `queriesOracleProg` wrapper reducing directly under `decide`. -/
def queriesOracleProgExec (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) : ℕ :=
  (runOracleProgFuel prog O budget budget (initState x)).finalState.queriesIssued

/-- `evalOracleProgExec` equals `evalOracleProg` on every input and budget. -/
theorem evalOracleProgExec_eq (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) :
    evalOracleProgExec prog O x budget = evalOracleProg prog O x budget :=
  congrArg RunResult.output (runOracleProgFuel_eq prog O budget budget (initState x) (le_refl _))

/-- `queriesOracleProgExec` equals `queriesOracleProg` on every input and budget. -/
theorem queriesOracleProgExec_eq (prog : OracleWordProg) (O : Lang) (x : Word) (budget : ℕ) :
    queriesOracleProgExec prog O x budget = queriesOracleProg prog O x budget :=
  congrArg (fun r => r.finalState.queriesIssued)
    (runOracleProgFuel_eq prog O budget budget (initState x) (le_refl _))

/-- Concrete finite test target language `A(x) = (|x| % 2 == 1)` for executable witnesses. -/
def sampleTargetLang (w : Word) : Bool := w.length % 2 == 1

/-- Concrete masked oracle `B(0 :: x) = (|x| == 2)`, `B(1 :: x) = xor (|x| == 2) (sampleTargetLang x)`. -/
def sampleMaskedOracle : Lang
  | [] => false
  | false :: x => x.length == 2
  | true :: x => xor (x.length == 2) (sampleTargetLang x)

/-- **Executable Witness 1 (`lynch75_witness_twoTTXor_len3`):**
On all `15` binary words `w ∈ wordsUpTo 3`, `twoTTXorProg` with oracle `sampleMaskedOracle`
decides `sampleTargetLang w` in `3 * |w| + 10` steps while issuing exactly `2` queries. -/
theorem lynch75_witness_twoTTXor_len3 :
    (wordsUpTo 3).all (fun w =>
      evalOracleProgExec twoTTXorProg sampleMaskedOracle w (3 * w.length + 10) ==
        some (sampleTargetLang w) &&
      queriesOracleProgExec twoTTXorProg sampleMaskedOracle w (3 * w.length + 10) == 2) = true := by
  decide

/-- **Executable Witness 2 (`lynch75_witness_pigeonhole_sparse_fiber`):**
Mapping the `8` words of length `3` into the `2`-element sparse target `[[false], [true]]`
via head-bit projection produces a fiber of size `4 ≥ 2^3 / 2`. -/
theorem lynch75_witness_pigeonhole_sparse_fiber :
    let proj : Word → Word := fun w => [w.headD false]
    let targets : List Word := [[false], [true]]
    targets.any (fun y => 4 ≤ ((wordsOfLen 3).filter (fun w => proj w == y)).length) = true := by
  decide

/-- **Executable Witness 3 (`lynch75_witness_tally_disjoint_allOnes`):**
On all `31` binary words `w ∈ wordsUpTo 4`, `allOnesProg` decides `allOnesLang w` in
`2 * (|w| + 1)` steps, and every accepted word is non-empty and contains `true` (disjoint from
`0^*`). -/
theorem lynch75_witness_tally_disjoint_allOnes :
    (wordsUpTo 4).all (fun w =>
      evalOracleProgExec allOnesProg emptyOracle w (2 * (w.length + 1)) ==
        some (allOnesLang w) &&
      (!allOnesLang w || (w != [] && w.any id))) = true := by
  decide

/-- **Executable Witness 4 (`lynch75_witness_inline_oracle_exec`):**
The oracle-free compiled program `inlineOracleProg twoTTXorProg allOnesProg` running against
`emptyOracle` produces the exact same Boolean answer as `twoTTXorProg` running with oracle
`allOnesLang` across all `7` binary words of length `≤ 2`. -/
theorem lynch75_witness_inline_oracle_exec :
    (wordsUpTo 2).all (fun w =>
      evalOracleProgExec (inlineOracleProg twoTTXorProg allOnesProg) emptyOracle w 120 ==
        evalOracleProgExec twoTTXorProg allOnesLang w (3 * w.length + 10)) = true := by
  decide

/-- **Executable Witness 5 (`lynch75_witness_startsWithBit_len3`):**
On all `15` binary words `w ∈ wordsUpTo 3` and both bits `b ∈ {false, true}`, `startsWithBitProg b`
decides whether `w` begins with bit `b` in at most `2` steps. -/
theorem lynch75_witness_startsWithBit_len3 :
    [false, true].all (fun b =>
      (wordsUpTo 3).all (fun w =>
        evalOracleProgExec (startsWithBitProg b) emptyOracle w 2 ==
          some (w.head? == some b))) = true := by
  decide

end PNP.Lynch75
