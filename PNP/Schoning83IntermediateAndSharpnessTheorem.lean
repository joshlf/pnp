/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Schoning83BPPAndCollapseCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schöning (1983): Delayed-Diagonalization `NP \ (LH ∪ HH)` & Sharpness Witnesses

This module completes the core formalization of Uwe Schöning, *"A low and a high hierarchy within
`NP`"*, *Journal of Computer and System Sciences* **27**(1):14–28 (August 1983),
`doi:10.1016/0022-0000(83)90027-2`, focusing on §4's delayed-diagonalization construction of
intermediate degrees outside `L_k ∪ H_k` and `LH ∪ HH`, sharpness under collapse, and
kernel-checked finite witnesses.

## Credit & Attribution
The **General Uniform Diagonalization Theorem** (`schoning83_uniform_diagonalization`, Section 3)
was originally proved by Uwe Schöning, *"A uniform approach to obtain diagonal sets in complexity
classes"*, *Theoretical Computer Science* **18**(1):95–103 (1982), and applied by Schöning (1983,
Theorem 3.1 / §4) to separate `NP` from `L_k ∪ H_k` and `LH ∪ HH` under non-collapse of the
polynomial hierarchy.

## Main Results

1. **Finite-Variation Patching & Closure (Section 1):**
   - `patchOracleProg` and `polyTuringRed_of_finiteVar`: any two languages differing on finitely
     many words are mutually polynomial-time Turing reducible (`B ≤_T^p A`).
   - `finiteVarClosed_inP`, `finiteVarClosed_inNP`, `finiteVarClosed_inCoNP`,
     `finiteVarClosed_lowLevel`, `finiteVarClosed_highLevel`, `finiteVarClosed_lowHierarchy`,
     and `finiteVarClosed_highHierarchy`.
2. **Concrete Lexicographic Enumeration & Step-Clocked Deciders/Presentations (Section 2):**
   - `nextWord`, `wordIdx`, `wordOfIdx`, `revProg`, and `nextWordProg`: concrete oracle-free
     uniformly polynomial-time `OracleProg` stepping through all binary words in bijective
     order (`Nat.iterate nextWord (wordIdx w) [] = w`).
   - `HasStepDecider`, `StepPresentation`, and unconditional theorems `hasStepDecider_of_inP`
     and `hasStepDecider_of_inNP` (exhaustive `nextWordProg` witness search).
3. **Schöning's Delayed-Diagonalization Gap Engine & `NP \ (LH ∪ HH)` (Section 3, Flagship 4):**
   - Concrete polynomial-time `gapStageProg` and `schoningGapSet` (`InP`) interpolating between
     `A₁ ∈ NP` and `A₂ ∈ NP` across self-clocked gap intervals (`schoningGapLang`).
   - `schoning83_uniform_diagonalization`: constructs `D ∈ NP \ (C₁ ∪ C₂)` for any two
     finite-variation-closed step-presentable classes `C₁, C₂` with `A₁ ∉ C₁` and `A₂ ∉ C₂`.
   - `schoning83_ladner_k0` (`P ≠ NP` specialization recovering Ladner's `NP`-intermediate theorem
     outside `L_0 ∪ H_0`), `schoning83_intermediate_outside_Lk_Hk`, and
     `schoning83_intermediate_outside_low_high` (`PHInfinite` → `∃ D ∈ NP, D ∉ LH ∧ D ∉ HH`).
4. **Sharpness & Kernel-Checked `decide`/`rfl` Witnesses (Section 4, Flagship 5):**
   - Concrete `P`-decidable witness `firstBitLang ∈ L_0 ⊆ L_1 ⊆ L_2` and `InBPP firstBitLang`.
   - `schoning83_collapse_sharpness`: under `PHCollapsesTo 0` (`P = NP`), `L_0 = H_0 = NP` and
     `NP \ (LH ∪ HH) = ∅`, establishing necessity of the non-collapse hypothesis.
   - Kernel-checked `decide`/`rfl` witnesses: finite `gapDelay` evaluation on lengths `0..15`,
     concrete 3-bit `NP ∩ co-NP` query-table witness elimination via `tableLookupProg` /
     `tableHasKeyProg` / `tableAllEntriesOkProg`, and concrete `A ⊕ B` join truth tables.
-/

set_option autoImplicit false

namespace PNP.Schoning83

/-! ## Section 1: Finite-Variation Patching & Class Closure -/

/-- `FiniteVar` is reflexive. -/
theorem finiteVar_refl (A : Lang) : FiniteVar A A :=
  ⟨0, fun _ _ => rfl⟩

/-- `FiniteVar` is symmetric. -/
theorem finiteVar_symm {A B : Lang} (h : FiniteVar A B) : FiniteVar B A := by
  rcases h with ⟨N, hN⟩; exact ⟨N, fun x hx => (hN x hx).symm⟩

/-- `FiniteVar` is transitive. -/
theorem finiteVar_trans {A B C : Lang} (h₁ : FiniteVar A B) (h₂ : FiniteVar B C) :
    FiniteVar A C := by
  rcases h₁ with ⟨N₁, hN₁⟩; rcases h₂ with ⟨N₂, hN₂⟩
  exact ⟨max N₁ N₂, fun x hx =>
    (hN₁ x (Nat.le_trans (Nat.le_max_left _ _) hx)).trans
      (hN₂ x (Nat.le_trans (Nat.le_max_right _ _) hx))⟩

/-- `FiniteVar` is preserved by language complementation. -/
theorem finiteVar_compLang {A B : Lang} (h : FiniteVar A B) :
    FiniteVar (compLang A) (compLang B) := by
  rcases h with ⟨N, hN⟩
  exact ⟨N, fun x hx => by simp [compLang, hN x hx]⟩

/-- Oracle program that queries the oracle on `x` and flips the answer on every word in the finite
exception list `diffs`. -/
def patchOracleProg : List Word → OracleProg
  | [] => .query .id
  | w :: ws => .ite (.eqWord .id (.const w)) (.notB (.query .id)) (patchOracleProg ws)

/-- `patchOracleProg diffs` is uniformly polynomial-time clocked for every fixed list `diffs`. -/
theorem uniformPolyClocked_patchOracleProg :
    ∀ diffs : List Word, ∃ T : PolyBound, UniformPolyClocked (patchOracleProg diffs) T
  | [] => by
    refine ⟨(PolyBound.lin.scale 2).add (PolyBound.const 2), fun O x => ?_⟩
    simp only [patchOracleProg, runProg]
    have h := (PolyBound.lin.scale 2).eval_add_le (PolyBound.const 2) x.length
    rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at h; omega
  | w :: ws => by
    obtain ⟨Tws, hTws⟩ := uniformPolyClocked_patchOracleProg ws
    have hq : UniformPolyClocked (.query .id) ((PolyBound.lin.scale 2).add (PolyBound.const 2)) := by
      intro O x; simp only [runProg]
      have h := (PolyBound.lin.scale 2).eval_add_le (PolyBound.const 2) x.length
      rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at h; omega
    exact ⟨_, uniformPolyClocked_ite
      (uniformPolyClocked_eqWord uniformPolyClocked_id (uniformPolyClocked_const w))
      (uniformPolyClocked_notB hq) hTws⟩

/-- Semantics of `patchOracleProg diffs`: returns `!O x` if `x ∈ diffs` and `O x` otherwise. -/
theorem runProg_patchOracleProg_val (O : Oracle) (x : Word) :
    ∀ diffs : List Word,
      wordToBool (runProg O (patchOracleProg diffs) x).val = if x ∈ diffs then !O x else O x
  | [] => by simp [patchOracleProg, runProg]
  | w :: ws => by
    simp only [patchOracleProg, runProg, wordToBool_singleton, List.mem_cons]
    by_cases hxw : x = w
    · subst hxw; simp
    · simp only [hxw, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
      exact runProg_patchOracleProg_val O x ws

/-- **Finite-Variation Turing Reducibility:** If `A` and `B` differ on only finitely many inputs,
then `B ≤_T^p A` (and symmetrically `A ≤_T^p B`). -/
theorem polyTuringRed_of_finiteVar {A B : Lang} (h : FiniteVar A B) : PolyTuringRed B A := by
  rcases h with ⟨N, hN⟩
  let diffs : List Word := (wordsUpTo N).filter (fun w => A w != B w)
  obtain ⟨T, hT⟩ := uniformPolyClocked_patchOracleProg diffs
  refine ⟨patchOracleProg diffs, T, hT, fun x => ?_⟩
  rw [runProg_patchOracleProg_val]
  by_cases hmem : x ∈ diffs
  · simp only [hmem, ↓reduceIte]
    simp only [diffs, List.mem_filter, bne_iff_ne] at hmem
    cases hAx : A x <;> cases hBx : B x <;> simp_all
  · simp only [hmem, ↓reduceIte]
    by_cases hle : x.length ≤ N
    · have hnot : ¬ (A x != B x) := fun hne =>
        hmem (List.mem_filter.mpr ⟨mem_wordsUpTo_iff.mpr hle, hne⟩)
      cases hAx : A x <;> cases hBx : B x <;> simp_all
    · exact hN x (by omega)

/-- Oracle-free `OracleProg` deciding membership in a fixed finite list `ws : List Word`. -/
def memListProg : List Word → OracleProg
  | [] => .const [false]
  | w :: ws => .ite (.eqWord .id (.const w)) (.const [true]) (memListProg ws)

/-- `memListProg ws` is oracle-free. -/
theorem memListProg_isOracleFree : ∀ ws : List Word, (memListProg ws).isOracleFree = true
  | [] => rfl
  | w :: ws => by simp [memListProg, OracleProg.isOracleFree, memListProg_isOracleFree ws]

/-- `memListProg ws` is uniformly polynomial-time clocked. -/
theorem uniformPolyClocked_memListProg :
    ∀ ws : List Word, ∃ T : PolyBound, UniformPolyClocked (memListProg ws) T
  | [] => ⟨PolyBound.const 2, uniformPolyClocked_const [false]⟩
  | w :: ws => by
    obtain ⟨Tws, hTws⟩ := uniformPolyClocked_memListProg ws
    exact ⟨_, uniformPolyClocked_ite
      (uniformPolyClocked_eqWord uniformPolyClocked_id (uniformPolyClocked_const w))
      (uniformPolyClocked_const [true]) hTws⟩

/-- Semantics of `memListProg ws`: returns `decide (x ∈ ws)`. -/
theorem runProg_memListProg_val (O : Oracle) (x : Word) :
    ∀ ws : List Word, wordToBool (runProg O (memListProg ws) x).val = decide (x ∈ ws)
  | [] => by simp [memListProg, runProg]
  | w :: ws => by
    simp only [memListProg, runProg, wordToBool_singleton, List.mem_cons]
    by_cases hxw : x = w
    · subst hxw; simp
    · simp only [hxw, decide_false, Bool.false_eq_true, ↓reduceIte, false_or]
      exact runProg_memListProg_val O x ws

/-- `P` is closed under finite variations. -/
theorem finiteVarClosed_inP : FiniteVarClosed InP :=
  fun _ _ hfv hA => inPOracle_trans hA (polyTuringRed_of_finiteVar hfv)

/-- `NP^O` is closed under finite variations for every oracle `O`. -/
theorem finiteVarClosed_inNPOracle (O : Oracle) : FiniteVarClosed (InNPOracle O) := by
  intro A B hfv hA
  rcases hfv with ⟨N, hN⟩
  rcases hA with ⟨vA, tA, wbA, htA, hvA⟩
  let posFin : List Word := (wordsUpTo N).filter (fun w => B w)
  obtain ⟨Tpos, hTpos⟩ := uniformPolyClocked_memListProg posFin
  let vB : OracleProg :=
    .ite (.lenLe (.fst .id) (.const (unaryWord N)))
      (.comp (memListProg posFin) (.fst .id))
      vA
  have hvB := uniformPolyClocked_ite
    (uniformPolyClocked_lenLe uniformPolyClocked_fst_id (uniformPolyClocked_const (unaryWord N)))
    (uniformPolyClocked_comp hTpos uniformPolyClocked_fst_id) htA
  refine ⟨vB, _, wbA, hvB, fun x => ?_⟩
  by_cases hle : x.length ≤ N
  · constructor
    · intro hBx
      refine ⟨[], Nat.zero_le _, ?_⟩
      simp only [vB, runProg, fstWord_pairWord, unaryWord_length, hle, decide_true,
        wordToBool_singleton, ↓reduceIte]
      rw [runProg_memListProg_val]
      simp [posFin, mem_wordsUpTo_iff, hle, hBx]
    · rintro ⟨w, _, hacc⟩
      simp only [vB, runProg, fstWord_pairWord, unaryWord_length, hle, decide_true,
        wordToBool_singleton, ↓reduceIte] at hacc
      rw [runProg_memListProg_val] at hacc
      simp only [posFin, decide_eq_true_eq, List.mem_filter] at hacc
      exact hacc.2
  · have hge : N ≤ x.length := by omega
    rw [← hN x hge, hvA x]
    have hnotle : decide (x.length ≤ N) = false := decide_eq_false hle
    constructor
    · rintro ⟨w, hw, hacc⟩
      refine ⟨w, hw, ?_⟩
      simp only [vB, runProg, fstWord_pairWord, unaryWord_length, hnotle, wordToBool_singleton,
        Bool.false_eq_true, ↓reduceIte]
      exact hacc
    · rintro ⟨w, hw, hacc⟩
      simp only [vB, runProg, fstWord_pairWord, unaryWord_length, hnotle, wordToBool_singleton,
        Bool.false_eq_true, ↓reduceIte] at hacc
      exact ⟨w, hw, hacc⟩

/-- `NP` is closed under finite variations. -/
theorem finiteVarClosed_inNP : FiniteVarClosed InNP :=
  finiteVarClosed_inNPOracle emptyOracle

/-- `co-NP` is closed under finite variations. -/
theorem finiteVarClosed_inCoNP : FiniteVarClosed InCoNP :=
  fun _ _ hfv hA => finiteVarClosed_inNP _ _ (finiteVar_compLang hfv) hA

/-- Every level `L_k` of Schöning's Low Hierarchy is closed under finite variations. -/
theorem finiteVarClosed_lowLevel (k : Nat) : FiniteVarClosed (LowLevel k) :=
  fun _ _ hfv hA =>
    lowLevel_downward_turing (finiteVarClosed_inNP _ _ hfv hA.1) hA (polyTuringRed_of_finiteVar hfv)

/-- Every level `H_k` of Schöning's High Hierarchy is closed under finite variations. -/
theorem finiteVarClosed_highLevel (k : Nat) : FiniteVarClosed (HighLevel k) :=
  fun _ _ hfv hA =>
    highLevel_upward_turing hA (finiteVarClosed_inNP _ _ hfv hA.1)
      (polyTuringRed_of_finiteVar (finiteVar_symm hfv))

/-- The full Low Hierarchy `LH` is closed under finite variations. -/
theorem finiteVarClosed_lowHierarchy : FiniteVarClosed LowHierarchy := by
  rintro A B hfv ⟨k, hk⟩; exact ⟨k, finiteVarClosed_lowLevel k A B hfv hk⟩

/-- The full High Hierarchy `HH` is closed under finite variations. -/
theorem finiteVarClosed_highHierarchy : FiniteVarClosed HighHierarchy := by
  rintro A B hfv ⟨k, hk⟩; exact ⟨k, finiteVarClosed_highLevel k A B hfv hk⟩

/-! ## Section 2: Concrete Lexicographic Enumeration & Step-Clocked Deciders -/

/-- Bijective successor on binary words (ordered by length, then reverse-lexicographically):
`[] → [false] → [true] → [false, false] → [true, false] → [false, true] → [true, true] → ...`. -/
def nextWord : Word → Word
  | [] => [false]
  | false :: xs => true :: xs
  | true :: xs => false :: nextWord xs

/-- Length growth of `nextWord`: at most `+ 1`. -/
theorem nextWord_length_le : ∀ w : Word, (nextWord w).length ≤ w.length + 1
  | [] => by simp [nextWord]
  | false :: xs => by simp [nextWord]
  | true :: xs => by
    simp only [nextWord, List.length_cons]
    have := nextWord_length_le xs; omega

/-- Bijective base-2 natural-number index of a binary word. -/
def wordIdx : Word → Nat
  | [] => 0
  | false :: xs => 2 * wordIdx xs + 1
  | true :: xs => 2 * wordIdx xs + 2

/-- `nextWord` increments `wordIdx` by exactly `1`. -/
theorem wordIdx_nextWord : ∀ w : Word, wordIdx (nextWord w) = wordIdx w + 1
  | [] => rfl
  | false :: xs => by simp [nextWord, wordIdx]
  | true :: xs => by
    simp only [nextWord, wordIdx, wordIdx_nextWord xs]; omega

/-- Upper bound on `wordIdx w` in terms of `w.length`: `wordIdx w + 1 < 2 ^ (w.length + 1)`. -/
theorem wordIdx_lt_two_pow : ∀ w : Word, wordIdx w + 1 < 2 ^ (w.length + 1)
  | [] => by decide
  | false :: xs => by
    have ih := wordIdx_lt_two_pow xs
    simp only [wordIdx, List.length_cons, pow_succ]
    omega
  | true :: xs => by
    have ih := wordIdx_lt_two_pow xs
    simp only [wordIdx, List.length_cons, pow_succ]
    omega

/-- Inverse bijective decoding `Nat → Word` of `wordIdx`. -/
def wordOfIdx : Nat → Word
  | 0 => []
  | n + 1 =>
    if n % 2 = 0 then false :: wordOfIdx (n / 2) else true :: wordOfIdx (n / 2)
termination_by n => n

/-- `wordOfIdx 0 = []`. -/
@[simp] theorem wordOfIdx_zero : wordOfIdx 0 = [] := by
  rw [wordOfIdx]

/-- `wordOfIdx` is a left inverse to `wordIdx`. -/
theorem wordOfIdx_wordIdx : ∀ w : Word, wordOfIdx (wordIdx w) = w
  | [] => wordOfIdx_zero
  | false :: xs => by
    have h1 : wordIdx (false :: xs) = (2 * wordIdx xs) + 1 := rfl
    rw [h1, wordOfIdx]
    have hmod : (2 * wordIdx xs) % 2 = 0 := by omega
    have hdiv : (2 * wordIdx xs) / 2 = wordIdx xs := by omega
    simp only [hmod, ↓reduceIte, hdiv, wordOfIdx_wordIdx xs]
  | true :: xs => by
    have h1 : wordIdx (true :: xs) = (2 * wordIdx xs + 1) + 1 := rfl
    rw [h1, wordOfIdx]
    have hmod : (2 * wordIdx xs + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * wordIdx xs + 1) / 2 = wordIdx xs := by omega
    simp only [hmod, ↓reduceIte, hdiv, wordOfIdx_wordIdx xs]

/-- `wordIdx` is a left inverse to `wordOfIdx`. -/
theorem wordIdx_wordOfIdx : ∀ n : Nat, wordIdx (wordOfIdx n) = n
  | 0 => by simp [wordOfIdx_zero, wordIdx]
  | n + 1 => by
    rw [wordOfIdx]
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte, wordIdx, wordIdx_wordOfIdx (n / 2)]; omega
    · simp only [h, ↓reduceIte, wordIdx, wordIdx_wordOfIdx (n / 2)]; omega

/-- `nextWord` advances `wordOfIdx k` to `wordOfIdx (k + 1)`. -/
theorem nextWord_wordOfIdx (k : Nat) : nextWord (wordOfIdx k) = wordOfIdx (k + 1) := by
  have h := wordOfIdx_wordIdx (nextWord (wordOfIdx k))
  rw [wordIdx_nextWord, wordIdx_wordOfIdx] at h
  exact h.symm

/-- Iterating `nextWord` `k` times from `[]` yields `wordOfIdx k`. -/
theorem iterate_nextWord_nil : ∀ k : Nat, Nat.iterate nextWord k [] = wordOfIdx k
  | 0 => by simp [wordOfIdx_zero]
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_nextWord_nil k, nextWord_wordOfIdx]

/-- Every word `w` is reached by `wordIdx w` iterations of `nextWord` from `[]`. -/
theorem iterate_nextWord_wordIdx (w : Word) : Nat.iterate nextWord (wordIdx w) [] = w := by
  rw [iterate_nextWord_nil, wordOfIdx_wordIdx]

/-- Length monotonicity along `wordOfIdx`: `|wordOfIdx k| ≤ k`. -/
theorem wordOfIdx_length_le : ∀ k : Nat, (wordOfIdx k).length ≤ k
  | 0 => by simp
  | k + 1 => by
    rw [← nextWord_wordOfIdx k]
    exact Nat.le_trans (nextWord_length_le _) (Nat.succ_le_succ (wordOfIdx_length_le k))

/-- Single step of list reversal in `OracleProg`: moves `head rem` onto `revOut`. -/
def revStepProg : OracleProg :=
  let acc : OracleProg := .snd .id
  let revOut : OracleProg := .fst acc
  let rem : OracleProg := .snd acc
  .ite (.isNil rem) acc
    (.ite (.head rem)
      (OracleProg.pair (.cons true revOut) (.tail rem))
      (OracleProg.pair (.cons false revOut) (.tail rem)))

/-- Oracle-free `OracleProg` computing `w.reverse`. -/
def revProg : OracleProg :=
  .fst (.iter .id (OracleProg.pair (.const []) .id) revStepProg)

/-- `revProg` is oracle-free. -/
theorem revProg_isOracleFree : revProg.isOracleFree = true := rfl

private theorem runIter_revStep_val (O : Oracle) (x : Word) :
    ∀ (k : Nat) (revOut rem : Word),
      (runProg.runIter O revStepProg x k (pairWord revOut rem)).val =
        pairWord ((rem.take k).reverse ++ revOut) (rem.drop k)
  | 0, revOut, rem => by simp [runProg.runIter]
  | k + 1, revOut, rem => by
    cases rem with
    | nil =>
      have hst : (runProg O revStepProg (pairWord x (pairWord revOut []))).val =
          pairWord revOut [] := by simp [revStepProg, runProg]
      rw [runProg.runIter, hst, runIter_revStep_val O x k revOut []]
      simp
    | cons b bs =>
      have hst : (runProg O revStepProg (pairWord x (pairWord revOut (b :: bs)))).val =
          pairWord (b :: revOut) bs := by
        cases b <;> simp [revStepProg, runProg, runProg_pair_val]
      rw [runProg.runIter, hst, runIter_revStep_val O x k (b :: revOut) bs]
      simp [List.reverse_cons, List.append_assoc]

/-- Exact semantics of `revProg`: `(runProg O revProg w).val = w.reverse`. -/
@[simp] theorem runProg_revProg_val (O : Oracle) (w : Word) :
    (runProg O revProg w).val = w.reverse := by
  simp only [revProg, runProg, runProg_pair_val, runIter_revStep_val, fstWord_pairWord,
    List.take_length, List.append_nil]

/-- `revProg` is uniformly polynomial-time clocked. -/
theorem uniformPolyClocked_revProg : ∃ T : PolyBound, UniformPolyClocked revProg T := by
  have hacc := uniformPolyClocked_snd_id
  have hrev := uniformPolyClocked_fst hacc
  have hrem := uniformPolyClocked_snd hacc
  have hstep := uniformPolyClocked_ite (uniformPolyClocked_isNil hrem) hacc
    (uniformPolyClocked_ite (uniformPolyClocked_head hrem)
      (uniformPolyClocked_pair (uniformPolyClocked_cons true hrev) (uniformPolyClocked_tail hrem))
      (uniformPolyClocked_pair (uniformPolyClocked_cons false hrev) (uniformPolyClocked_tail hrem)))
  have hi := uniformPolyClocked_pair (uniformPolyClocked_const []) uniformPolyClocked_id
  let accB : PolyBound := (PolyBound.lin.scale 3).add (PolyBound.const 4)
  have hstep' : UniformPolyClocked revStepProg _ := hstep
  obtain ⟨Tit, hTit⟩ := uniformPolyClocked_iter_bounded uniformPolyClocked_id hi hstep'
    (accBound := accB) (fun O x k _ => by
      simp only [runProg_pair_val, runProg]
      rw [runIter_revStep_val]
      simp only [pairWord_length, List.length_append, List.length_reverse, List.length_take,
        List.length_drop, List.length_nil]
      have h1 := (PolyBound.lin.scale 3).eval_add_le (PolyBound.const 4) x.length
      rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at h1
      dsimp only [accB]; omega)
  exact ⟨_, uniformPolyClocked_fst hTit⟩

/-- Single step of `nextWordProg` operating on `pairWord (pairWord [carry] revOut) rem`. -/
def nextWordStepProg : OracleProg :=
  let acc : OracleProg := .snd .id
  let left : OracleProg := .fst acc
  let carry : OracleProg := .fst left
  let revOut : OracleProg := .snd left
  let rem : OracleProg := .snd acc
  .ite carry
    (.ite (.isNil rem)
      (OracleProg.pair (OracleProg.pair (.const [false]) (.cons false revOut)) (.const []))
      (.ite (.head rem)
        (OracleProg.pair (OracleProg.pair (.const [true]) (.cons false revOut)) (.tail rem))
        (OracleProg.pair (OracleProg.pair (.const [false]) (.cons true revOut)) (.tail rem))))
    (.ite (.isNil rem)
      acc
      (.ite (.head rem)
        (OracleProg.pair (OracleProg.pair (.const [false]) (.cons true revOut)) (.tail rem))
        (OracleProg.pair (OracleProg.pair (.const [false]) (.cons false revOut)) (.tail rem))))

/-- Concrete oracle-free `OracleProg` computing `nextWord w`. -/
def nextWordProg : OracleProg :=
  .comp revProg
    (.snd (.fst (.iter (.cons true .id)
      (OracleProg.pair (OracleProg.pair (.const [true]) (.const [])) .id)
      nextWordStepProg)))

/-- `nextWordProg` is oracle-free. -/
theorem nextWordProg_isOracleFree : nextWordProg.isOracleFree = true := rfl

private theorem runIter_nextWordStep_false (O : Oracle) (x : Word) :
    ∀ (k : Nat) (revOut rem : Word),
      rem.length ≤ k →
      ∃ rem' : Word,
        (runProg.runIter O nextWordStepProg x k (pairWord (pairWord [false] revOut) rem)).val =
          pairWord (pairWord [false] (rem.reverse ++ revOut)) rem'
  | 0, revOut, rem, hle => by
    cases rem with
    | nil => exact ⟨[], by simp [runProg.runIter]⟩
    | cons _ _ => simp at hle
  | k + 1, revOut, rem, hle => by
    cases rem with
    | nil =>
      have hst : (runProg O nextWordStepProg
          (pairWord x (pairWord (pairWord [false] revOut) []))).val =
          pairWord (pairWord [false] revOut) [] := by simp [nextWordStepProg, runProg]
      rw [runProg.runIter, hst]
      simpa using runIter_nextWordStep_false O x k revOut [] (Nat.zero_le k)
    | cons b bs =>
      have hst : (runProg O nextWordStepProg
          (pairWord x (pairWord (pairWord [false] revOut) (b :: bs)))).val =
          pairWord (pairWord [false] (b :: revOut)) bs := by
        cases b <;> simp [nextWordStepProg, runProg, runProg_pair_val]
      rw [runProg.runIter, hst]
      have hle' : bs.length ≤ k := by simp at hle; omega
      obtain ⟨rem', hrem'⟩ := runIter_nextWordStep_false O x k (b :: revOut) bs hle'
      refine ⟨rem', ?_⟩
      simpa [List.reverse_cons, List.append_assoc] using hrem'

private theorem runIter_nextWordStep_true (O : Oracle) (x : Word) :
    ∀ (k : Nat) (revOut rem : Word),
      rem.length + 1 ≤ k →
      ∃ c' : Bool, ∃ rem' : Word,
        (runProg.runIter O nextWordStepProg x k (pairWord (pairWord [true] revOut) rem)).val =
          pairWord (pairWord [c'] ((nextWord rem).reverse ++ revOut)) rem'
  | 0, _, _, hle => by omega
  | k + 1, revOut, rem, hle => by
    cases rem with
    | nil =>
      have hst : (runProg O nextWordStepProg
          (pairWord x (pairWord (pairWord [true] revOut) []))).val =
          pairWord (pairWord [false] (false :: revOut)) [] := by
        simp [nextWordStepProg, runProg, runProg_pair_val]
      rw [runProg.runIter, hst]
      obtain ⟨rem', hrem'⟩ := runIter_nextWordStep_false O x k (false :: revOut) [] (Nat.zero_le k)
      exact ⟨false, rem', by simpa [nextWord] using hrem'⟩
    | cons b bs =>
      have hle' : bs.length + 1 ≤ k := by simp at hle; omega
      cases b with
      | false =>
        have hst : (runProg O nextWordStepProg
            (pairWord x (pairWord (pairWord [true] revOut) (false :: bs)))).val =
            pairWord (pairWord [false] (true :: revOut)) bs := by
          simp [nextWordStepProg, runProg, runProg_pair_val]
        rw [runProg.runIter, hst]
        obtain ⟨rem', hrem'⟩ := runIter_nextWordStep_false O x k (true :: revOut) bs (by omega)
        exact ⟨false, rem', by simpa [nextWord, List.reverse_cons, List.append_assoc] using hrem'⟩
      | true =>
        have hst : (runProg O nextWordStepProg
            (pairWord x (pairWord (pairWord [true] revOut) (true :: bs)))).val =
            pairWord (pairWord [true] (false :: revOut)) bs := by
          simp [nextWordStepProg, runProg, runProg_pair_val]
        rw [runProg.runIter, hst]
        obtain ⟨c', rem', hrem'⟩ := runIter_nextWordStep_true O x k (false :: revOut) bs hle'
        exact ⟨c', rem', by simpa [nextWord, List.reverse_cons, List.append_assoc] using hrem'⟩

private theorem runIter_nextWordStep_len (O : Oracle) (x : Word) :
    ∀ (k : Nat) (c : Bool) (revOut rem : Word),
      ∃ c' : Bool, ∃ revOut' rem' : Word,
        (runProg.runIter O nextWordStepProg x k (pairWord (pairWord [c] revOut) rem)).val =
          pairWord (pairWord [c'] revOut') rem' ∧
        revOut'.length ≤ revOut.length + k ∧ rem'.length ≤ rem.length
  | 0, c, revOut, rem => ⟨c, revOut, rem, by simp [runProg.runIter], by omega, Nat.le_refl _⟩
  | k + 1, c, revOut, rem => by
    have hstep : ∃ c1 : Bool, ∃ rev1 rem1 : Word,
        (runProg O nextWordStepProg (pairWord x (pairWord (pairWord [c] revOut) rem))).val =
          pairWord (pairWord [c1] rev1) rem1 ∧
        rev1.length ≤ revOut.length + 1 ∧ rem1.length ≤ rem.length := by
      cases c with
      | false =>
        cases rem with
        | nil =>
          exact ⟨false, revOut, [], by simp [nextWordStepProg, runProg], by omega, by omega⟩
        | cons b bs =>
          cases b with
          | false =>
            exact ⟨false, false :: revOut, bs, by simp [nextWordStepProg, runProg, runProg_pair_val],
              by simp, by simp⟩
          | true =>
            exact ⟨false, true :: revOut, bs, by simp [nextWordStepProg, runProg, runProg_pair_val],
              by simp, by simp⟩
      | true =>
        cases rem with
        | nil =>
          exact ⟨false, false :: revOut, [], by simp [nextWordStepProg, runProg, runProg_pair_val],
            by simp, by simp⟩
        | cons b bs =>
          cases b with
          | false =>
            exact ⟨false, true :: revOut, bs, by simp [nextWordStepProg, runProg, runProg_pair_val],
              by simp, by simp⟩
          | true =>
            exact ⟨true, false :: revOut, bs, by simp [nextWordStepProg, runProg, runProg_pair_val],
              by simp, by simp⟩
    obtain ⟨c1, rev1, rem1, hst, hrv1, hrm1⟩ := hstep
    rw [runProg.runIter, hst]
    obtain ⟨c', rev', rem', hval, hrv, hrm⟩ := runIter_nextWordStep_len O x k c1 rev1 rem1
    exact ⟨c', rev', rem', hval, by omega, by omega⟩

/-- Exact semantics of `nextWordProg`: `(runProg O nextWordProg w).val = nextWord w`. -/
@[simp] theorem runProg_nextWordProg_val (O : Oracle) (w : Word) :
    (runProg O nextWordProg w).val = nextWord w := by
  simp only [nextWordProg, runProg, runProg_pair_val, runProg_revProg_val, List.length_cons]
  obtain ⟨c', rem', hval⟩ := runIter_nextWordStep_true O w (w.length + 1) [] w (Nat.le_refl _)
  rw [hval]
  simp

/-- `nextWordProg` is uniformly polynomial-time clocked. -/
theorem uniformPolyClocked_nextWordProg : ∃ T : PolyBound, UniformPolyClocked nextWordProg T := by
  obtain ⟨Trev, hTrev⟩ := uniformPolyClocked_revProg
  have hacc := uniformPolyClocked_snd_id
  have hleft := uniformPolyClocked_fst hacc
  have hcar := uniformPolyClocked_fst hleft
  have hrev := uniformPolyClocked_snd hleft
  have hrem := uniformPolyClocked_snd hacc
  have hstep := uniformPolyClocked_ite hcar
    (uniformPolyClocked_ite (uniformPolyClocked_isNil hrem)
      (uniformPolyClocked_pair (uniformPolyClocked_pair (uniformPolyClocked_const [false])
        (uniformPolyClocked_cons false hrev)) (uniformPolyClocked_const []))
      (uniformPolyClocked_ite (uniformPolyClocked_head hrem)
        (uniformPolyClocked_pair (uniformPolyClocked_pair (uniformPolyClocked_const [true])
          (uniformPolyClocked_cons false hrev)) (uniformPolyClocked_tail hrem))
        (uniformPolyClocked_pair (uniformPolyClocked_pair (uniformPolyClocked_const [false])
          (uniformPolyClocked_cons true hrev)) (uniformPolyClocked_tail hrem))))
    (uniformPolyClocked_ite (uniformPolyClocked_isNil hrem) hacc
      (uniformPolyClocked_ite (uniformPolyClocked_head hrem)
        (uniformPolyClocked_pair (uniformPolyClocked_pair (uniformPolyClocked_const [false])
          (uniformPolyClocked_cons true hrev)) (uniformPolyClocked_tail hrem))
        (uniformPolyClocked_pair (uniformPolyClocked_pair (uniformPolyClocked_const [false])
          (uniformPolyClocked_cons false hrev)) (uniformPolyClocked_tail hrem))))
  have hb := uniformPolyClocked_cons true uniformPolyClocked_id
  have hi := uniformPolyClocked_pair
    (uniformPolyClocked_pair (uniformPolyClocked_const [true]) (uniformPolyClocked_const []))
    uniformPolyClocked_id
  let accB : PolyBound := (PolyBound.lin.scale 5).add (PolyBound.const 16)
  have hstep' : UniformPolyClocked nextWordStepProg _ := hstep
  obtain ⟨Tit, hTit⟩ := uniformPolyClocked_iter_bounded hb hi hstep' (accBound := accB)
    (fun O x k hk => by
      simp only [runProg, runProg_pair_val, List.length_cons] at hk ⊢
      obtain ⟨c', rev', rem', hval, hrv, hrm⟩ := runIter_nextWordStep_len O x k true [] x
      rw [hval, pairWord_length, pairWord_length, List.length_singleton]
      simp only [List.length_nil, Nat.zero_add] at hrv
      have h1 := (PolyBound.lin.scale 5).eval_add_le (PolyBound.const 16) x.length
      rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at h1
      dsimp only [accB]; omega)
  exact ⟨_, uniformPolyClocked_comp hTrev (uniformPolyClocked_snd (uniformPolyClocked_fst hTit))⟩

/-- A language `A` has a **concrete step-clocked decider** (`HasStepDecider A`) if there exists an
oracle-free uniformly polynomial-time `OracleProg` `dec` taking `pairWord w budget` that returns
`[true, b]` only when `b = A w`, and on every word `w` stabilizes at `[true, A w]` for all
sufficiently large budgets `budget.length ≥ B0`. -/
def HasStepDecider (A : Lang) : Prop :=
  ∃ (dec : OracleProg) (tDec : PolyBound),
    dec.isOracleFree = true ∧
    UniformPolyClocked dec tDec ∧
    (∀ w bIn b, (runProg emptyOracle dec (pairWord w bIn)).val = [true, b] → b = A w) ∧
    (∀ w, ∃ B0 : Nat, ∀ bIn : Word, B0 ≤ bIn.length →
      (runProg emptyOracle dec (pairWord w bIn)).val = [true, A w])

/-- A class `C : Lang → Prop` has a **concrete step-clocked presentation** (`StepPresentation C`)
if `C` is enumerated by `enum : Nat → Lang` together with an oracle-free uniformly polynomial-time
`OracleProg` step-evaluator `eval` on `pairWord (pairWord iU w) budget` that returns `[true, b]`
only when `b = enum iU.length w`, and stabilizes at `[true, enum i w]` for all sufficiently large
budgets `budget.length ≥ B0`. -/
def StepPresentation (C : Lang → Prop) : Prop :=
  ∃ (enum : Nat → Lang) (eval : OracleProg) (tEval : PolyBound),
    (∀ L : Lang, C L ↔ ∃ i : Nat, L = enum i) ∧
    eval.isOracleFree = true ∧
    UniformPolyClocked eval tEval ∧
    (∀ iU w bIn b,
      (runProg emptyOracle eval (pairWord (pairWord iU w) bIn)).val = [true, b] →
        b = enum iU.length w) ∧
    (∀ i w, ∃ B0 : Nat, ∀ iU bIn : Word, iU.length = i → B0 ≤ bIn.length →
      (runProg emptyOracle eval (pairWord (pairWord iU w) bIn)).val = [true, enum i w])

/-- Every `P`-decidable language unconditionally has a concrete step-clocked decider. -/
theorem hasStepDecider_of_inP {A : Lang} (hA : InP A) : HasStepDecider A := by
  obtain ⟨p, tp, hpFree, htp, hval⟩ := (inP_iff_oracleFree A).mp hA
  let dec : OracleProg :=
    .cons true (.ite (.comp p (.fst .id)) (.const [true]) (.const [false]))
  have hfree : dec.isOracleFree = true := by
    simp [dec, OracleProg.isOracleFree, hpFree]
  have hclk := uniformPolyClocked_cons true
    (uniformPolyClocked_ite (uniformPolyClocked_comp htp uniformPolyClocked_fst_id)
      (uniformPolyClocked_const [true]) (uniformPolyClocked_const [false]))
  refine ⟨dec, _, hfree, hclk, ?_, ?_⟩
  · intro w bIn b hb
    simp only [dec, runProg, fstWord_pairWord, hval] at hb
    cases hAw : A w <;> simp [hAw] at hb <;> exact hb
  · intro w
    refine ⟨0, fun bIn _ => ?_⟩
    simp only [dec, runProg, fstWord_pairWord, hval]
    cases A w <;> rfl

/-- Every `NP` language unconditionally has a concrete step-clocked decider via exhaustive
`nextWordProg` search over witnesses of length `≤ wb(|x|)`. -/
theorem hasStepDecider_of_inNP {A : Lang} (hA : InNP A) : HasStepDecider A := by
  rcases hA with ⟨v, tv, wb, htv, hv⟩
  -- Replace every `.query` in `v` with `false` since `A ∈ NP = NP^emptyOracle`.
  let vPure : OracleProg := inlineOracle (.const [false]) v
  have hvPure_free : vPure.isOracleFree = true := inlineOracle_isOracleFree _ v rfl
  obtain ⟨TvPure, hTvPure⟩ := uniformPolyClocked_inlineOracle htv (uniformPolyClocked_const [false])
  have hvPure_val : ∀ z, (runProg emptyOracle vPure z).val = (runProg emptyOracle v z).val := by
    intro z
    rw [runProg_inlineOracle_val]
    have hfun : (fun w => wordToBool (runProg emptyOracle (.const [false]) w).val) = emptyOracle := by
      funext w; simp [runProg, emptyOracle]
    rw [hfun]
  obtain ⟨TuWb, hTuWb⟩ := uniformPolyClocked_polyUnary wb
  obtain ⟨Tnx, hTnx⟩ := uniformPolyClocked_nextWordProg
  -- Search step on `pairWord (pairWord x bIn) (pairWord [found] curW)`:
  -- checks if `|curW| ≤ wb(|x|) ∧ vPure(x, curW) = true`, and advances `curW := nextWord curW`.
  let xP : OracleProg := .fst (.fst .id)
  let foundP : OracleProg := .fst (.snd .id)
  let curWP : OracleProg := .snd (.snd .id)
  let hitP : OracleProg :=
    .andB (.lenLe curWP (.comp (polyUnaryProg wb) xP)) (.comp vPure (OracleProg.pair xP curWP))
  let searchStep : OracleProg :=
    OracleProg.pair (OracleProg.orB foundP hitP) (.comp nextWordProg curWP)
  let loopProg : OracleProg :=
    .iter (.snd .id) (OracleProg.pair (.const [false]) (.const [])) searchStep
  let dec : OracleProg :=
    .ite (.fst loopProg) (.const [true, true])
      (.ite (.lenLe (.snd loopProg) (.comp (polyUnaryProg wb) (.fst .id)))
        (.const [false]) (.const [true, false]))
  have hdec_free : dec.isOracleFree = true := by
    simp [dec, loopProg, searchStep, hitP, xP, foundP, curWP, OracleProg.isOracleFree,
      OracleProg.isOracleFree_pair, OracleProg.isOracleFree_orB, polyUnaryProg_isOracleFree,
      nextWordProg_isOracleFree, hvPure_free]
  have hstep_clk : ∃ Ts, UniformPolyClocked searchStep Ts := by
    have hx := uniformPolyClocked_fst uniformPolyClocked_fst_id
    have hf := uniformPolyClocked_fst uniformPolyClocked_snd_id
    have hw := uniformPolyClocked_snd uniformPolyClocked_snd_id
    have hhit := uniformPolyClocked_andB
      (uniformPolyClocked_lenLe hw (uniformPolyClocked_comp hTuWb hx))
      (uniformPolyClocked_comp hTvPure (uniformPolyClocked_pair hx hw))
    exact ⟨_, uniformPolyClocked_pair (uniformPolyClocked_orB hf hhit)
      (uniformPolyClocked_comp hTnx hw)⟩
  rcases hstep_clk with ⟨Ts, hTs⟩
  have hiter_spec : ∀ (O : Oracle) (inp : Word) (k : Nat) (f0 : Bool) (w0 : Word),
      ∃ f1 : Bool,
        (runProg.runIter O searchStep inp k (pairWord [f0] w0)).val =
          pairWord [f1] (Nat.iterate nextWord k w0) ∧
        (f1 = true ↔ f0 = true ∨ ∃ j < k,
          (Nat.iterate nextWord j w0).length ≤ wb.eval (fstWord inp).length ∧
          wordToBool (runProg O vPure (pairWord (fstWord inp) (Nat.iterate nextWord j w0))).val = true) := by
    intro O inp k
    induction k with
    | zero =>
      intro f0 w0
      refine ⟨f0, by simp [runProg.runIter], by simp⟩
    | succ k ih =>
      intro f0 w0
      let hit0 := decide (w0.length ≤ wb.eval (fstWord inp).length) &&
        wordToBool (runProg O vPure (pairWord (fstWord inp) w0)).val
      have hst : (runProg O searchStep (pairWord inp (pairWord [f0] w0))).val =
          pairWord [f0 || hit0] (nextWord w0) := by
        simp [searchStep, hitP, xP, foundP, curWP, runProg, runProg_pair_val, runProg_orB_val,
          runProg_polyUnary_length, runProg_nextWordProg_val, hit0]
      rw [runProg.runIter, hst]
      obtain ⟨f1, hval, hiff⟩ := ih (f0 || hit0) (nextWord w0)
      refine ⟨f1, ?_, ?_⟩
      · rw [hval, Function.iterate_succ_apply]
      · rw [hiff]
        simp only [Bool.or_eq_true, hit0, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((hf | ⟨hl, hv0⟩) | ⟨j, hj, hlj, hvj⟩)
          · exact Or.inl hf
          · exact Or.inr ⟨0, Nat.zero_lt_succ k, hl, hv0⟩
          · exact Or.inr ⟨j + 1, Nat.succ_lt_succ hj, by simpa [Function.iterate_succ_apply] using hlj,
              by simpa [Function.iterate_succ_apply] using hvj⟩
        · rintro (hf | ⟨j, hj, hlj, hvj⟩)
          · exact Or.inl (Or.inl hf)
          · cases j with
            | zero => exact Or.inl (Or.inr ⟨hlj, hvj⟩)
            | succ j =>
              exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj,
                by simpa [Function.iterate_succ_apply] using hlj,
                by simpa [Function.iterate_succ_apply] using hvj⟩
  let accB : PolyBound := PolyBound.lin.add (PolyBound.const 6)
  obtain ⟨Tlp, hTlp⟩ := uniformPolyClocked_iter_bounded uniformPolyClocked_snd_id
    (uniformPolyClocked_pair (uniformPolyClocked_const [false]) (uniformPolyClocked_const []))
    hTs (accBound := accB) (fun O inp k hk => by
      simp only [runProg, runProg_pair_val] at hk ⊢
      obtain ⟨f1, hval, _⟩ := hiter_spec O inp k false []
      rw [hval, pairWord_length, List.length_singleton, iterate_nextWord_nil]
      have h1 := wordOfIdx_length_le k
      have h2 := sndWord_length_le inp
      have h3 := PolyBound.lin.eval_add_le (PolyBound.const 6) inp.length
      rw [PolyBound.eval_lin, PolyBound.eval_const] at h3
      dsimp only [accB]; omega)
  have hdec_clk := uniformPolyClocked_ite (uniformPolyClocked_fst hTlp)
    (uniformPolyClocked_const [true, true])
    (uniformPolyClocked_ite
      (uniformPolyClocked_lenLe (uniformPolyClocked_snd hTlp)
        (uniformPolyClocked_comp hTuWb uniformPolyClocked_fst_id))
      (uniformPolyClocked_const [false]) (uniformPolyClocked_const [true, false]))
  refine ⟨dec, _, hdec_free, hdec_clk, ?_, ?_⟩
  · intro x bIn b hb
    obtain ⟨f1, hval, hiff⟩ := hiter_spec emptyOracle (pairWord x bIn) bIn.length false []
    simp only [dec, loopProg, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
      runProg_polyUnary_length, hval, wordToBool_singleton] at hb
    cases hf1 : f1 with
    | true =>
      simp only [hf1, ↓reduceIte, List.cons.injEq, true_and, and_true] at hb
      subst hb
      have hex := hiff.mp hf1
      rcases hex with hbot | ⟨j, _, hlj, hvj⟩
      · cases hbot
      · rw [fstWord_pairWord] at hlj hvj
        rw [hvPure_val] at hvj
        exact ((hv x).mpr ⟨Nat.iterate nextWord j [], hlj, hvj⟩).symm
    | false =>
      simp only [hf1, Bool.false_eq_true, ↓reduceIte] at hb
      by_cases hle : (Nat.iterate nextWord bIn.length []).length ≤ wb.eval x.length
      · simp [hle] at hb
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons.injEq,
          true_and, and_true] at hb
        subst hb
        cases hAx : A x with
        | false => rfl
        | true =>
          obtain ⟨w, hw, hvw⟩ := (hv x).mp hAx
          have hlt : wordIdx w < bIn.length := by
            by_contra hge
            have hge' : bIn.length ≤ wordIdx w := by omega
            have hbig : ∀ u : Word, 2 ^ u.length ≤ wordIdx u + 1 := by
              intro u
              induction u with
              | nil => simp [wordIdx]
              | cons bit rest ih =>
                cases bit <;> simp only [wordIdx, List.length_cons, pow_succ] <;> omega
            have h1 := hbig (Nat.iterate nextWord bIn.length [])
            rw [iterate_nextWord_nil, wordIdx_wordOfIdx] at h1
            have h2 : 2 ^ (wb.eval x.length + 1) ≤ 2 ^ (wordOfIdx bIn.length).length :=
              Nat.pow_le_pow_right (by omega) (by rw [← iterate_nextWord_nil]; omega)
            have h3 := wordIdx_lt_two_pow w
            have h4 : 2 ^ (w.length + 1) ≤ 2 ^ (wb.eval x.length + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have htrue : f1 = true := hiff.mpr (Or.inr ⟨wordIdx w, hlt,
            by rw [fstWord_pairWord, iterate_nextWord_wordIdx]; exact hw,
            by rw [fstWord_pairWord, iterate_nextWord_wordIdx, hvPure_val]; exact hvw⟩)
          rw [hf1] at htrue; cases htrue
  · intro x
    refine ⟨2 ^ (wb.eval x.length + 1), fun bIn hbIn => ?_⟩
    obtain ⟨f1, hval, hiff⟩ := hiter_spec emptyOracle (pairWord x bIn) bIn.length false []
    simp only [dec, loopProg, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
      runProg_polyUnary_length, hval, wordToBool_singleton]
    cases hAx : A x with
    | true =>
      obtain ⟨w, hw, hvw⟩ := (hv x).mp hAx
      have hlt : wordIdx w < bIn.length := by
        have h1 := wordIdx_lt_two_pow w
        have h2 : 2 ^ (w.length + 1) ≤ 2 ^ (wb.eval x.length + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hf1 : f1 = true := hiff.mpr (Or.inr ⟨wordIdx w, hlt,
        by rw [fstWord_pairWord, iterate_nextWord_wordIdx]; exact hw,
        by rw [fstWord_pairWord, iterate_nextWord_wordIdx, hvPure_val]; exact hvw⟩)
      simp [hf1]
    | false =>
      have hf1 : f1 = false := by
        cases hf : f1 with
        | false => rfl
        | true =>
          rcases hiff.mp hf with hbot | ⟨j, _, hlj, hvj⟩
          · cases hbot
          · rw [fstWord_pairWord] at hlj hvj
            rw [hvPure_val] at hvj
            have hAt := (hv x).mpr ⟨Nat.iterate nextWord j [], hlj, hvj⟩
            rw [hAx] at hAt; cases hAt
      have hgt : wb.eval x.length < (Nat.iterate nextWord bIn.length []).length := by
        by_contra hle
        have h1 := wordIdx_lt_two_pow (Nat.iterate nextWord bIn.length [])
        rw [iterate_nextWord_nil, wordIdx_wordOfIdx] at h1
        have h2 : 2 ^ ((wordOfIdx bIn.length).length + 1) ≤ 2 ^ (wb.eval x.length + 1) :=
          Nat.pow_le_pow_right (by omega) (by rw [← iterate_nextWord_nil]; omega)
        omega
      have hnotle : decide ((Nat.iterate nextWord bIn.length []).length ≤ wb.eval x.length) = false :=
        decide_eq_false (by omega)
      simp [hf1, hnotle]

/-! ## Section 3: Schöning's Delayed-Diagonalization Engine & `NP \ (LH ∪ HH)` (Flagship 4) -/

/-- Exact disagreement test on two step-evaluator outputs `r₁, r₂`: true iff one equals
`[true, true]` and the other equals `[true, false]`. -/
def outputsDisagree (r₁ r₂ : Word) : Bool :=
  (r₁ == [true, true] && r₂ == [true, false]) || (r₁ == [true, false] && r₂ == [true, true])

/-- `OracleProg` computing `outputsDisagree r₁ r₂`. -/
def outputsDisagreeProg (p₁ p₂ : OracleProg) : OracleProg :=
  OracleProg.orB
    (.andB (.eqWord p₁ (.const [true, true])) (.eqWord p₂ (.const [true, false])))
    (.andB (.eqWord p₁ (.const [true, false])) (.eqWord p₂ (.const [true, true])))

/-- Inner witness-search step of Schöning's delayed-diagonalization engine:
given outer state `st = pairWord (pairWord iU [par]) (pairWord bStartU kU)` and inner state
`pairWord [found] w`, checks whether `bStartU.length ≤ w.length ≤ kU.length` and `dec/eval`
disagree on `w` within budget `kU`, then advances `w := nextWordProg w`. -/
def gapInnerStepProg (dec₁ dec₂ eval₁ eval₂ : OracleProg) : OracleProg :=
  let st : OracleProg := .fst .id
  let stageP : OracleProg := .fst st
  let iUP : OracleProg := .fst stageP
  let parP : OracleProg := .snd stageP
  let boundsP : OracleProg := .snd st
  let bStartP : OracleProg := .fst boundsP
  let kUP : OracleProg := .snd boundsP
  let acc : OracleProg := .snd .id
  let foundP : OracleProg := .fst acc
  let wP : OracleProg := .snd acc
  let inRange : OracleProg := .andB (.lenLe bStartP wP) (.lenLe wP kUP)
  let r1Even : OracleProg := .comp dec₁ (OracleProg.pair wP kUP)
  let r2Even : OracleProg := .comp eval₁ (OracleProg.pair (OracleProg.pair iUP wP) kUP)
  let r1Odd : OracleProg := .comp dec₂ (OracleProg.pair wP kUP)
  let r2Odd : OracleProg := .comp eval₂ (OracleProg.pair (OracleProg.pair iUP wP) kUP)
  let disP : OracleProg :=
    .ite parP (outputsDisagreeProg r1Odd r2Odd) (outputsDisagreeProg r1Even r2Even)
  OracleProg.pair (OracleProg.orB foundP (.andB inRange disP)) (.comp nextWordProg wP)

/-- Outer step of Schöning's delayed-diagonalization engine: runs `k` inner witness-search steps;
if a witness is found, advances `(i, par)` by 1 and resets `bStart := k + 1`; always increments `k`. -/
def gapOuterStepProg (dec₁ dec₂ eval₁ eval₂ : OracleProg) : OracleProg :=
  let st : OracleProg := .snd .id
  let stageP : OracleProg := .fst st
  let iUP : OracleProg := .fst stageP
  let parP : OracleProg := .snd stageP
  let boundsP : OracleProg := .snd st
  let bStartP : OracleProg := .fst boundsP
  let kUP : OracleProg := .snd boundsP
  let nextK : OracleProg := .cons true kUP
  let foundBit : OracleProg :=
    .fst (.comp (.iter (.snd (.snd .id)) (OracleProg.pair (.const [false]) (.const []))
      (gapInnerStepProg dec₁ dec₂ eval₁ eval₂)) st)
  let nextStage : OracleProg :=
    .ite parP (OracleProg.pair (.cons true iUP) (.const [false]))
      (OracleProg.pair iUP (.const [true]))
  .ite foundBit
    (OracleProg.pair nextStage (OracleProg.pair nextK nextK))
    (OracleProg.pair stageP (OracleProg.pair bStartP nextK))

/-- Concrete polynomial-time `OracleProg` computing the final delayed-diagonalization state
`pairWord (pairWord iU [par]) (pairWord bStartU nU)` on input `x` of length `n = |x|`. -/
def gapStageProg (dec₁ dec₂ eval₁ eval₂ : OracleProg) : OracleProg :=
  .iter .id
    (OracleProg.pair (OracleProg.pair (.const []) (.const [false]))
      (OracleProg.pair (.const []) (.const [])))
    (gapOuterStepProg dec₁ dec₂ eval₁ eval₂)

/-- Concrete polynomial-time gap set `G`: accepts `x` iff `gapStageProg` lands in an even stage
(`par = false`, selecting `A₁`). -/
def schoningGapSetProg (dec₁ dec₂ eval₁ eval₂ : OracleProg) : OracleProg :=
  .notB (.snd (.fst (gapStageProg dec₁ dec₂ eval₁ eval₂)))

/-- Functional specification of the witness search at stage `(i, par)`, block start `bStart`,
and step `k`. -/
def gapSearchFound (dec₁ dec₂ eval₁ eval₂ : OracleProg)
    (i : Nat) (par : Bool) (bStart k : Nat) : Bool :=
  (List.range k).any fun j =>
    let w := Nat.iterate nextWord j []
    decide (bStart ≤ w.length) && decide (w.length ≤ k) &&
      if par then
        outputsDisagree
          (runProg emptyOracle dec₂ (pairWord w (unaryWord k))).val
          (runProg emptyOracle eval₂ (pairWord (pairWord (unaryWord i) w) (unaryWord k))).val
      else
        outputsDisagree
          (runProg emptyOracle dec₁ (pairWord w (unaryWord k))).val
          (runProg emptyOracle eval₁ (pairWord (pairWord (unaryWord i) w) (unaryWord k))).val

/-- Functional specification of Schöning's delayed-diagonalization state `(i, par, bStart)` after
`n` steps. -/
def gapState (dec₁ dec₂ eval₁ eval₂ : OracleProg) : Nat → Nat × Bool × Nat
  | 0 => (0, false, 0)
  | n + 1 =>
    let (i, par, bStart) := gapState dec₁ dec₂ eval₁ eval₂ n
    if gapSearchFound dec₁ dec₂ eval₁ eval₂ i par bStart n then
      (if par then i + 1 else i, !par, n + 1)
    else
      (i, par, bStart)

/-- Integer stage counter `2 * i + (if par then 1 else 0)` of a `(i, par)` pair. -/
def stageNum (i : Nat) (par : Bool) : Nat :=
  2 * i + if par then 1 else 0

/-- The gap set `G` defined by `gapState`: `true` on even stages (`par = false`), `false` on odd
stages (`par = true`). -/
def schoningGapSet (dec₁ dec₂ eval₁ eval₂ : OracleProg) : Lang :=
  fun x => !(gapState dec₁ dec₂ eval₁ eval₂ x.length).2.1

/-- Schöning's interpolated language `D = (A₁ ∩ G) ∪ (A₂ ∩ Gᶜ)`. -/
def schoningGapLang (A₁ A₂ : Lang) (dec₁ dec₂ eval₁ eval₂ : OracleProg) : Lang :=
  fun x => if schoningGapSet dec₁ dec₂ eval₁ eval₂ x then A₁ x else A₂ x

private theorem runProg_outputsDisagreeProg_val (O : Oracle) (p₁ p₂ : OracleProg) (x : Word) :
    wordToBool (runProg O (outputsDisagreeProg p₁ p₂) x).val =
      outputsDisagree (runProg O p₁ x).val (runProg O p₂ x).val := by
  simp only [outputsDisagreeProg, outputsDisagree, runProg_orB_val, runProg, wordToBool_singleton]
  have heq : ∀ a b : Word, decide (a = b) = (a == b) := fun a b => by
    cases h : (a == b) with
    | true => exact decide_eq_true (beq_iff_eq.mp h)
    | false => exact decide_eq_false (fun he => by rw [he, beq_self_eq_true] at h; cases h)
  simp only [heq]

private theorem runIter_gapInner_spec (dec₁ dec₂ eval₁ eval₂ : OracleProg)
    (i : Nat) (par : Bool) (bStart k : Nat) :
    ∀ (m : Nat) (f0 : Bool) (j0 : Nat),
      let st := pairWord (pairWord (unaryWord i) [par]) (pairWord (unaryWord bStart) (unaryWord k))
      ∃ f1 : Bool,
        (runProg.runIter emptyOracle (gapInnerStepProg dec₁ dec₂ eval₁ eval₂) st m
          (pairWord [f0] (wordOfIdx j0))).val =
          pairWord [f1] (wordOfIdx (j0 + m)) ∧
        (f1 = true ↔ f0 = true ∨ ∃ d < m,
          let w := wordOfIdx (j0 + d)
          bStart ≤ w.length ∧ w.length ≤ k ∧
          (if par then
            outputsDisagree
              (runProg emptyOracle dec₂ (pairWord w (unaryWord k))).val
              (runProg emptyOracle eval₂ (pairWord (pairWord (unaryWord i) w) (unaryWord k))).val
          else
            outputsDisagree
              (runProg emptyOracle dec₁ (pairWord w (unaryWord k))).val
              (runProg emptyOracle eval₁ (pairWord (pairWord (unaryWord i) w) (unaryWord k))).val) = true)
  | 0, f0, j0 => ⟨f0, by simp [runProg.runIter], by simp⟩
  | m + 1, f0, j0 => by
    let st := pairWord (pairWord (unaryWord i) [par]) (pairWord (unaryWord bStart) (unaryWord k))
    let w := wordOfIdx j0
    let hit0 := (decide (bStart ≤ w.length) && decide (w.length ≤ k)) &&
      if par then
        outputsDisagree
          (runProg emptyOracle dec₂ (pairWord w (unaryWord k))).val
          (runProg emptyOracle eval₂ (pairWord (pairWord (unaryWord i) w) (unaryWord k))).val
      else
        outputsDisagree
          (runProg emptyOracle dec₁ (pairWord w (unaryWord k))).val
          (runProg emptyOracle eval₁ (pairWord (pairWord (unaryWord i) w) (unaryWord k))).val
    have hstep : (runProg emptyOracle (gapInnerStepProg dec₁ dec₂ eval₁ eval₂)
        (pairWord st (pairWord [f0] w))).val =
        pairWord [f0 || hit0] (wordOfIdx (j0 + 1)) := by
      cases par with
      | false =>
        simp only [gapInnerStepProg, st, runProg, runProg_pair_val, runProg_orB_val,
          fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
          runProg_outputsDisagreeProg_val, runProg_nextWordProg_val, nextWord_wordOfIdx,
          unaryWord_length, hit0, w]
      | true =>
        simp only [gapInnerStepProg, st, runProg, runProg_pair_val, runProg_orB_val,
          fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, ↓reduceIte,
          runProg_outputsDisagreeProg_val, runProg_nextWordProg_val, nextWord_wordOfIdx,
          unaryWord_length, hit0, w]
    change ∃ f1 : Bool,
      (runProg.runIter emptyOracle (gapInnerStepProg dec₁ dec₂ eval₁ eval₂) st (m + 1)
        (pairWord [f0] w)).val = pairWord [f1] (wordOfIdx (j0 + (m + 1))) ∧ _
    rw [runProg.runIter, hstep]
    obtain ⟨f1, hval, hiff⟩ :=
      runIter_gapInner_spec dec₁ dec₂ eval₁ eval₂ i par bStart k m (f0 || hit0) (j0 + 1)
    refine ⟨f1, ?_, ?_⟩
    · rw [hval, show j0 + 1 + m = j0 + (m + 1) by omega]
    · rw [hiff]
      simp only [Bool.or_eq_true, hit0, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((hf | ⟨⟨hb, hk⟩, hd⟩) | ⟨d, hdlt, hb, hk, hd⟩)
        · exact Or.inl hf
        · exact Or.inr ⟨0, Nat.zero_lt_succ m, hb, hk, hd⟩
        · exact Or.inr ⟨d + 1, Nat.succ_lt_succ hdlt,
            by simpa [show j0 + 1 + d = j0 + (d + 1) by omega] using hb,
            by simpa [show j0 + 1 + d = j0 + (d + 1) by omega] using hk,
            by simpa [show j0 + 1 + d = j0 + (d + 1) by omega] using hd⟩
      · rintro (hf | ⟨d, hdlt, hb, hk, hd⟩)
        · exact Or.inl (Or.inl hf)
        · cases d with
          | zero => exact Or.inl (Or.inr ⟨⟨hb, hk⟩, hd⟩)
          | succ d =>
            exact Or.inr ⟨d, Nat.lt_of_succ_lt_succ hdlt,
              by simpa [show j0 + (d + 1) = j0 + 1 + d by omega] using hb,
              by simpa [show j0 + (d + 1) = j0 + 1 + d by omega] using hk,
              by simpa [show j0 + (d + 1) = j0 + 1 + d by omega] using hd⟩

private theorem runProg_gapOuterStep_val (dec₁ dec₂ eval₁ eval₂ : OracleProg)
    (x : Word) (i : Nat) (par : Bool) (bStart k : Nat) :
    let st := pairWord (pairWord (unaryWord i) [par]) (pairWord (unaryWord bStart) (unaryWord k))
    (runProg emptyOracle (gapOuterStepProg dec₁ dec₂ eval₁ eval₂) (pairWord x st)).val =
      if gapSearchFound dec₁ dec₂ eval₁ eval₂ i par bStart k then
        pairWord (pairWord (unaryWord (if par then i + 1 else i)) [!par])
          (pairWord (unaryWord (k + 1)) (unaryWord (k + 1)))
      else
        pairWord (pairWord (unaryWord i) [par])
          (pairWord (unaryWord bStart) (unaryWord (k + 1))) := by
  intro st
  obtain ⟨f1, hval, hiff⟩ :=
    runIter_gapInner_spec dec₁ dec₂ eval₁ eval₂ i par bStart k k false 0
  have hfEq : f1 = gapSearchFound dec₁ dec₂ eval₁ eval₂ i par bStart k := by
    apply Bool.eq_iff_iff.mpr
    rw [hiff]
    simp only [Bool.false_eq_true, false_or, Nat.zero_add, gapSearchFound, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, iterate_nextWord_nil]
    constructor
    · rintro ⟨d, hd, hb, hk, hdis⟩; exact ⟨d, hd, ⟨hb, hk⟩, hdis⟩
    · rintro ⟨d, hd, ⟨hb, hk⟩, hdis⟩; exact ⟨d, hd, hb, hk, hdis⟩
  have hconsU : ∀ m, true :: unaryWord m = unaryWord (m + 1) := fun _ => rfl
  have hval' : (runProg.runIter emptyOracle (gapInnerStepProg dec₁ dec₂ eval₁ eval₂) st k
      (pairWord [false] [])).val = pairWord [f1] (wordOfIdx (0 + k)) := by
    simpa only [wordOfIdx_zero] using hval
  simp only [gapOuterStepProg, runProg, runProg_pair_val, fstWord_pairWord, sndWord_pairWord,
    unaryWord_length, hval', wordToBool_singleton, hfEq, hconsU, st]
  cases gapSearchFound dec₁ dec₂ eval₁ eval₂ i par bStart k <;> cases par <;> simp

private theorem runIter_gapStage_val (dec₁ dec₂ eval₁ eval₂ : OracleProg) (x : Word) :
    ∀ n : Nat,
      let (i, par, bStart) := gapState dec₁ dec₂ eval₁ eval₂ n
      (runProg.runIter emptyOracle (gapOuterStepProg dec₁ dec₂ eval₁ eval₂) x n
        (pairWord (pairWord [] [false]) (pairWord [] []))).val =
        pairWord (pairWord (unaryWord i) [par]) (pairWord (unaryWord bStart) (unaryWord n)) := by
  intro n
  have hrunAdd : ∀ (O : Oracle) (step : OracleProg) (a b : Nat) (acc : Word),
      (runProg.runIter O step x (a + b) acc).val =
        (runProg.runIter O step x b (runProg.runIter O step x a acc).val).val := by
    intro O step a
    induction a with
    | zero => intro b acc; simp [runProg.runIter]
    | succ a ih =>
      intro b acc
      rw [Nat.succ_add, runProg.runIter, runProg.runIter, ih]
  induction n with
  | zero =>
    simp [gapState, runProg.runIter, unaryWord]
  | succ n ih =>
    rw [hrunAdd emptyOracle _ n 1, ih]
    rcases hg : gapState dec₁ dec₂ eval₁ eval₂ n with ⟨i, par, bStart⟩
    simp only [hg] at ih ⊢
    rw [gapState, hg]
    simp only [runProg.runIter]
    rw [runProg_gapOuterStep_val dec₁ dec₂ eval₁ eval₂ x i par bStart n]
    cases gapSearchFound dec₁ dec₂ eval₁ eval₂ i par bStart n <;> simp

/-- Exact semantics of `schoningGapSetProg`: decides `schoningGapSet`. -/
theorem runProg_schoningGapSetProg_val (dec₁ dec₂ eval₁ eval₂ : OracleProg) (x : Word) :
    wordToBool (runProg emptyOracle (schoningGapSetProg dec₁ dec₂ eval₁ eval₂) x).val =
      schoningGapSet dec₁ dec₂ eval₁ eval₂ x := by
  have h := runIter_gapStage_val dec₁ dec₂ eval₁ eval₂ x x.length
  simp only [schoningGapSetProg, gapStageProg, schoningGapSet, runProg, runProg_pair_val, h,
    fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]

private theorem runIter_gapInner_len (O : Oracle) (dec₁ dec₂ eval₁ eval₂ : OracleProg)
    (st : Word) :
    ∀ (m : Nat) (b : Bool) (w : Word),
      ∃ b' : Bool, ∃ w' : Word,
        (runProg.runIter O (gapInnerStepProg dec₁ dec₂ eval₁ eval₂) st m (pairWord [b] w)).val =
          pairWord [b'] w' ∧ w'.length ≤ w.length + m
  | 0, b, w => ⟨b, w, by simp [runProg.runIter], by omega⟩
  | m + 1, b, w => by
    have hst : ∃ b1 : Bool,
        (runProg O (gapInnerStepProg dec₁ dec₂ eval₁ eval₂) (pairWord st (pairWord [b] w))).val =
          pairWord [b1] (nextWord w) := by
      let b1 := b || ((decide ((fstWord (sndWord st)).length ≤ w.length) &&
          decide (w.length ≤ (sndWord (sndWord st)).length)) &&
        wordToBool (runProg O (.ite (.snd (.fst (.fst .id)))
          (outputsDisagreeProg (.comp dec₂ (OracleProg.pair (.snd (.snd .id)) (.snd (.snd (.fst .id)))))
            (.comp eval₂ (OracleProg.pair (OracleProg.pair (.fst (.fst (.fst .id))) (.snd (.snd .id)))
              (.snd (.snd (.fst .id))))))
          (outputsDisagreeProg (.comp dec₁ (OracleProg.pair (.snd (.snd .id)) (.snd (.snd (.fst .id)))))
            (.comp eval₁ (OracleProg.pair (OracleProg.pair (.fst (.fst (.fst .id))) (.snd (.snd .id)))
              (.snd (.snd (.fst .id))))))) (pairWord st (pairWord [b] w))).val)
      refine ⟨b1, ?_⟩
      simp [gapInnerStepProg, runProg, runProg_pair_val, runProg_orB_val, runProg_nextWordProg_val, b1]
    obtain ⟨b1, hst⟩ := hst
    rw [runProg.runIter, hst]
    obtain ⟨b', w', hval, hw'⟩ := runIter_gapInner_len O dec₁ dec₂ eval₁ eval₂ st m b1 (nextWord w)
    have hnx := nextWord_length_le w
    exact ⟨b', w', hval, by omega⟩

private theorem runIter_gapOuter_len (O : Oracle) (dec₁ dec₂ eval₁ eval₂ : OracleProg) (x : Word) :
    ∀ (n : Nat) (iU bStartU kU : Word) (par : Bool),
      ∃ iU' bStartU' kU' : Word, ∃ par' : Bool,
        (runProg.runIter O (gapOuterStepProg dec₁ dec₂ eval₁ eval₂) x n
          (pairWord (pairWord iU [par]) (pairWord bStartU kU))).val =
          pairWord (pairWord iU' [par']) (pairWord bStartU' kU') ∧
        iU'.length ≤ iU.length + n ∧
        bStartU'.length ≤ max bStartU.length (kU.length + n) ∧
        kU'.length = kU.length + n
  | 0, iU, bStartU, kU, par =>
    ⟨iU, bStartU, kU, par, by simp [runProg.runIter], by omega, by omega, by omega⟩
  | n + 1, iU, bStartU, kU, par => by
    let st := pairWord (pairWord iU [par]) (pairWord bStartU kU)
    have hst : ∃ i1 b1 : Word, ∃ p1 : Bool,
        (runProg O (gapOuterStepProg dec₁ dec₂ eval₁ eval₂) (pairWord x st)).val =
          pairWord (pairWord i1 [p1]) (pairWord b1 (true :: kU)) ∧
        i1.length ≤ iU.length + 1 ∧ b1.length ≤ max bStartU.length (kU.length + 1) := by
      simp only [gapOuterStepProg, st, runProg, runProg_pair_val, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton]
      split_ifs
      · exact ⟨true :: iU, true :: kU, false, rfl, by simp, by simp⟩
      · exact ⟨iU, true :: kU, true, rfl, by omega, by simp⟩
      · exact ⟨iU, bStartU, par, rfl, by omega, by simp⟩
    obtain ⟨i1, b1, p1, hstep, hi1, hb1⟩ := hst
    rw [runProg.runIter, hstep]
    obtain ⟨i', b', k', p', hval, hi', hb', hk'⟩ :=
      runIter_gapOuter_len O dec₁ dec₂ eval₁ eval₂ x n i1 b1 (true :: kU) p1
    simp only [List.length_cons] at hk' hb'
    exact ⟨i', b', k', p', hval, by omega, by omega, by omega⟩

/-- **Polynomial-Time Computability of Schöning's Gap Set (`schoningGapSet ∈ P`):**
Whenever `dec₁, dec₂, eval₁, eval₂` are uniformly polynomial-time clocked oracle-free programs,
the gap set `schoningGapSet dec₁ dec₂ eval₁ eval₂` belongs to `InP`. -/
theorem inP_schoningGapSet {dec₁ dec₂ eval₁ eval₂ : OracleProg} {td₁ td₂ te₁ te₂ : PolyBound}
    (htd₁ : UniformPolyClocked dec₁ td₁) (htd₂ : UniformPolyClocked dec₂ td₂)
    (hte₁ : UniformPolyClocked eval₁ te₁) (hte₂ : UniformPolyClocked eval₂ te₂) :
    InP (schoningGapSet dec₁ dec₂ eval₁ eval₂) := by
  obtain ⟨Tnx, hTnx⟩ := uniformPolyClocked_nextWordProg
  have hinner_clk : ∃ Tin, UniformPolyClocked (gapInnerStepProg dec₁ dec₂ eval₁ eval₂) Tin := by
    have hst := uniformPolyClocked_fst_id
    have hstg := uniformPolyClocked_fst hst
    have hiU := uniformPolyClocked_fst hstg
    have hpar := uniformPolyClocked_snd hstg
    have hbnd := uniformPolyClocked_snd hst
    have hbSt := uniformPolyClocked_fst hbnd
    have hkU := uniformPolyClocked_snd hbnd
    have hacc := uniformPolyClocked_snd_id
    have hfnd := uniformPolyClocked_fst hacc
    have hwP := uniformPolyClocked_snd hacc
    have hinR := uniformPolyClocked_andB (uniformPolyClocked_lenLe hbSt hwP)
      (uniformPolyClocked_lenLe hwP hkU)
    have hr1E := uniformPolyClocked_comp htd₁ (uniformPolyClocked_pair hwP hkU)
    have hr2E := uniformPolyClocked_comp hte₁
      (uniformPolyClocked_pair (uniformPolyClocked_pair hiU hwP) hkU)
    have hr1O := uniformPolyClocked_comp htd₂ (uniformPolyClocked_pair hwP hkU)
    have hr2O := uniformPolyClocked_comp hte₂
      (uniformPolyClocked_pair (uniformPolyClocked_pair hiU hwP) hkU)
    have mkDis : ∀ {p₁ p₂ : OracleProg} {t₁ t₂ : PolyBound},
        UniformPolyClocked p₁ t₁ → UniformPolyClocked p₂ t₂ →
        ∃ T, UniformPolyClocked (outputsDisagreeProg p₁ p₂) T := fun hp1 hp2 =>
      ⟨_, uniformPolyClocked_orB
        (uniformPolyClocked_andB (uniformPolyClocked_eqWord hp1 (uniformPolyClocked_const [true, true]))
          (uniformPolyClocked_eqWord hp2 (uniformPolyClocked_const [true, false])))
        (uniformPolyClocked_andB (uniformPolyClocked_eqWord hp1 (uniformPolyClocked_const [true, false]))
          (uniformPolyClocked_eqWord hp2 (uniformPolyClocked_const [true, true])))⟩
    obtain ⟨TdE, hTdE⟩ := mkDis hr1E hr2E
    obtain ⟨TdO, hTdO⟩ := mkDis hr1O hr2O
    have hdis := uniformPolyClocked_ite hpar hTdO hTdE
    exact ⟨_, uniformPolyClocked_pair (uniformPolyClocked_orB hfnd (uniformPolyClocked_andB hinR hdis))
      (uniformPolyClocked_comp hTnx hwP)⟩
  rcases hinner_clk with ⟨Tin, hTin⟩
  have houter_clk : ∃ Tout, UniformPolyClocked (gapOuterStepProg dec₁ dec₂ eval₁ eval₂) Tout := by
    have hst := uniformPolyClocked_snd_id
    have hstg := uniformPolyClocked_fst hst
    have hiU := uniformPolyClocked_fst hstg
    have hpar := uniformPolyClocked_snd hstg
    have hbnd := uniformPolyClocked_snd hst
    have hbSt := uniformPolyClocked_fst hbnd
    have hkU := uniformPolyClocked_snd hbnd
    have hnk := uniformPolyClocked_cons true hkU
    have hinnerB := uniformPolyClocked_snd uniformPolyClocked_snd_id
    have hinnerI := uniformPolyClocked_pair (uniformPolyClocked_const [false])
      (uniformPolyClocked_const [])
    let innerAccB : PolyBound := PolyBound.lin.add (PolyBound.const 6)
    obtain ⟨Tiloop, hTiloop⟩ := uniformPolyClocked_iter_bounded hinnerB hinnerI hTin
      (accBound := innerAccB) (fun O st m hm => by
        simp only [runProg, runProg_pair_val] at hm ⊢
        obtain ⟨b', w', hval, hw'⟩ := runIter_gapInner_len O dec₁ dec₂ eval₁ eval₂ st m false []
        rw [hval, pairWord_length, List.length_singleton]
        simp only [List.length_nil, Nat.zero_add] at hw'
        have hsl : (sndWord (sndWord st)).length ≤ st.length :=
          Nat.le_trans (sndWord_length_le _) (sndWord_length_le _)
        have ha := PolyBound.lin.eval_add_le (PolyBound.const 6) st.length
        rw [PolyBound.eval_lin, PolyBound.eval_const] at ha
        dsimp only [innerAccB]; omega)
    have hfnd := uniformPolyClocked_fst (uniformPolyClocked_comp hTiloop hst)
    have hnextStg := uniformPolyClocked_ite hpar
      (uniformPolyClocked_pair (uniformPolyClocked_cons true hiU) (uniformPolyClocked_const [false]))
      (uniformPolyClocked_pair hiU (uniformPolyClocked_const [true]))
    exact ⟨_, uniformPolyClocked_ite hfnd
      (uniformPolyClocked_pair hnextStg (uniformPolyClocked_pair hnk hnk))
      (uniformPolyClocked_pair hstg (uniformPolyClocked_pair hbSt hnk))⟩
  rcases houter_clk with ⟨Tout, hTout⟩
  let outerAccB : PolyBound := (PolyBound.lin.scale 12).add (PolyBound.const 24)
  have hinit := uniformPolyClocked_pair
    (uniformPolyClocked_pair (uniformPolyClocked_const []) (uniformPolyClocked_const [false]))
    (uniformPolyClocked_pair (uniformPolyClocked_const []) (uniformPolyClocked_const []))
  obtain ⟨Tg, hTg⟩ := uniformPolyClocked_iter_bounded uniformPolyClocked_id hinit hTout
    (accBound := outerAccB) (fun O x k hk => by
      simp only [runProg, runProg_pair_val] at hk ⊢
      obtain ⟨i', b', k', p', hval, hi', hb', hk'⟩ :=
        runIter_gapOuter_len O dec₁ dec₂ eval₁ eval₂ x k [] [] [] false
      rw [hval, pairWord_length, pairWord_length, pairWord_length, List.length_singleton]
      simp only [List.length_nil, Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)] at hi' hb' hk'
      have h1 := (PolyBound.lin.scale 12).eval_add_le (PolyBound.const 24) x.length
      rw [PolyBound.eval_scale, PolyBound.eval_lin, PolyBound.eval_const] at h1
      dsimp only [outerAccB]; omega)
  refine ⟨schoningGapSetProg dec₁ dec₂ eval₁ eval₂, _,
    uniformPolyClocked_notB (uniformPolyClocked_snd (uniformPolyClocked_fst hTg)), fun x => ?_⟩
  exact runProg_schoningGapSetProg_val dec₁ dec₂ eval₁ eval₂ x

/-- Conditional combination of two `NP` languages via a `P`-decidable selector `G` stays in `NP`. -/
theorem inNP_ite_of_inP {G A₁ A₂ : Lang} (hG : InP G) (hA₁ : InNP A₁) (hA₂ : InNP A₂) :
    InNP (fun x => if G x then A₁ x else A₂ x) := by
  rcases hG with ⟨pG, tG, htG, hvG⟩
  rcases hA₁ with ⟨v₁, t₁, wb₁, ht₁, hv₁⟩
  rcases hA₂ with ⟨v₂, t₂, wb₂, ht₂, hv₂⟩
  obtain ⟨Tu₁, hTu₁⟩ := uniformPolyClocked_polyUnary wb₁
  obtain ⟨Tu₂, hTu₂⟩ := uniformPolyClocked_polyUnary wb₂
  let br₁ : OracleProg :=
    .andB (.lenLe (.snd .id) (.comp (polyUnaryProg wb₁) (.fst .id))) v₁
  let br₂ : OracleProg :=
    .andB (.lenLe (.snd .id) (.comp (polyUnaryProg wb₂) (.fst .id))) v₂
  let v : OracleProg := .ite (.comp pG (.fst .id)) br₁ br₂
  have hvClk := uniformPolyClocked_ite (uniformPolyClocked_comp htG uniformPolyClocked_fst_id)
    (uniformPolyClocked_andB
      (uniformPolyClocked_lenLe uniformPolyClocked_snd_id
        (uniformPolyClocked_comp hTu₁ uniformPolyClocked_fst_id)) ht₁)
    (uniformPolyClocked_andB
      (uniformPolyClocked_lenLe uniformPolyClocked_snd_id
        (uniformPolyClocked_comp hTu₂ uniformPolyClocked_fst_id)) ht₂)
  refine ⟨v, _, wb₁.add wb₂, hvClk, fun x => ?_⟩
  by_cases hGx : G x = true
  · simp only [hGx, ↓reduceIte, hv₁ x]
    constructor
    · rintro ⟨w, hw, hacc⟩
      have hw' : w.length ≤ (wb₁.add wb₂).eval x.length := by
        have := wb₁.eval_add_le wb₂ x.length; omega
      exact ⟨w, hw', by simp [v, br₁, runProg, hvG x, hGx, runProg_polyUnary_length, hw, hacc]⟩
    · rintro ⟨w, _, hacc⟩
      simp only [v, br₁, runProg, fstWord_pairWord, sndWord_pairWord, hvG x, hGx, ↓reduceIte,
        runProg_polyUnary_length, wordToBool_singleton, Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact ⟨w, hacc.1, hacc.2⟩
  · have hGxf : G x = false := Bool.eq_false_iff.mpr hGx
    simp only [hGxf, Bool.false_eq_true, ↓reduceIte, hv₂ x]
    constructor
    · rintro ⟨w, hw, hacc⟩
      have hw' : w.length ≤ (wb₁.add wb₂).eval x.length := by
        have := wb₁.eval_add_le wb₂ x.length; omega
      exact ⟨w, hw', by simp [v, br₂, runProg, hvG x, hGxf, runProg_polyUnary_length, hw, hacc]⟩
    · rintro ⟨w, _, hacc⟩
      simp only [v, br₂, runProg, fstWord_pairWord, sndWord_pairWord, hvG x, hGxf,
        Bool.false_eq_true, ↓reduceIte, runProg_polyUnary_length, wordToBool_singleton,
        Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact ⟨w, hacc.1, hacc.2⟩

/-- Block-start invariant of `gapState`: for every `n`, `bStart ≤ n`, and every `m` with
`bStart ≤ m ≤ n` has the exact same `(i, par)` stage as `gapState ... n`. -/
private theorem gapState_block_invariant (dec₁ dec₂ eval₁ eval₂ : OracleProg) :
    ∀ n : Nat,
      let (i, par, bStart) := gapState dec₁ dec₂ eval₁ eval₂ n
      bStart ≤ n ∧
      ∀ m : Nat, bStart ≤ m → m ≤ n →
        (gapState dec₁ dec₂ eval₁ eval₂ m).1 = i ∧
        (gapState dec₁ dec₂ eval₁ eval₂ m).2.1 = par := by
  intro n
  induction n with
  | zero =>
    refine ⟨Nat.le_refl 0, fun m _ hle => ?_⟩
    have hm : m = 0 := by omega
    subst hm; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rcases hg : gapState dec₁ dec₂ eval₁ eval₂ n with ⟨i, par, bStart⟩
    simp only [hg] at ih
    rw [gapState, hg]
    by_cases hf : gapSearchFound dec₁ dec₂ eval₁ eval₂ i par bStart n = true
    · simp only [hf, ↓reduceIte]
      refine ⟨Nat.le_refl (n + 1), fun m h1 h2 => ?_⟩
      have hm : m = n + 1 := by omega
      subst hm
      rw [gapState, hg]; simp [hf]
    · simp only [hf]
      refine ⟨Nat.le_trans ih.1 (Nat.le_succ n), fun m h1 h2 => ?_⟩
      by_cases hm : m = n + 1
      · subst hm; rw [gapState, hg]; simp [hf]
      · exact ih.2 m h1 (by omega)

/-- Single-step stage progression: `stageNum` increases by `1` on a transition and `0` otherwise. -/
private theorem stageNum_gapState_step (dec₁ dec₂ eval₁ eval₂ : OracleProg) (n : Nat) :
    stageNum (gapState dec₁ dec₂ eval₁ eval₂ (n + 1)).1
        (gapState dec₁ dec₂ eval₁ eval₂ (n + 1)).2.1 =
      stageNum (gapState dec₁ dec₂ eval₁ eval₂ n).1
        (gapState dec₁ dec₂ eval₁ eval₂ n).2.1 +
        if gapSearchFound dec₁ dec₂ eval₁ eval₂
          (gapState dec₁ dec₂ eval₁ eval₂ n).1
          (gapState dec₁ dec₂ eval₁ eval₂ n).2.1
          (gapState dec₁ dec₂ eval₁ eval₂ n).2.2 n then 1 else 0 := by
  rcases hg : gapState dec₁ dec₂ eval₁ eval₂ n with ⟨i, par, bStart⟩
  rw [gapState, hg]
  cases hf : gapSearchFound dec₁ dec₂ eval₁ eval₂ i par bStart n <;> cases par <;>
    (simp only [hf, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, stageNum];
      try omega)

/-- **Schöning's General Uniform Diagonalization Theorem (Schöning 1982; Schöning 1983, Thm 3.1):**
Given two languages `A₁, A₂ ∈ NP` and two finite-variation-closed step-presentable classes
`C₁, C₂` with `¬ C₁ A₁` and `¬ C₂ A₂`, there exists a concrete `P`-decidable gap set `G` such
that the interpolated language `D = (A₁ ∩ G) ∪ (A₂ ∩ Gᶜ)` satisfies `D ∈ NP`, `¬ C₁ D`, and
`¬ C₂ D`. -/
theorem schoning83_uniform_diagonalization {A₁ A₂ : Lang} {C₁ C₂ : Lang → Prop}
    (hA₁ : InNP A₁) (hA₂ : InNP A₂)
    (hFV₁ : FiniteVarClosed C₁) (hFV₂ : FiniteVarClosed C₂)
    (hP₁ : StepPresentation C₁) (hP₂ : StepPresentation C₂)
    (hNot₁ : ¬ C₁ A₁) (hNot₂ : ¬ C₂ A₂) :
    ∃ G : Lang, InP G ∧
      let D : Lang := fun x => if G x then A₁ x else A₂ x
      InNP D ∧ ¬ C₁ D ∧ ¬ C₂ D := by
  obtain ⟨dec₁, td₁, _, htd₁, hd₁Sound, hd₁Comp⟩ := hasStepDecider_of_inNP hA₁
  obtain ⟨dec₂, td₂, _, htd₂, hd₂Sound, hd₂Comp⟩ := hasStepDecider_of_inNP hA₂
  rcases hP₁ with ⟨enum₁, eval₁, te₁, henum₁, _, hte₁, he₁Sound, he₁Comp⟩
  rcases hP₂ with ⟨enum₂, eval₂, te₂, henum₂, _, hte₂, he₂Sound, he₂Comp⟩
  let G := schoningGapSet dec₁ dec₂ eval₁ eval₂
  let D := schoningGapLang A₁ A₂ dec₁ dec₂ eval₁ eval₂
  have hGP : InP G := inP_schoningGapSet htd₁ htd₂ hte₁ hte₂
  have hDNP : InNP D := inNP_ite_of_inP hGP hA₁ hA₂
  let S (n : Nat) : Nat :=
    stageNum (gapState dec₁ dec₂ eval₁ eval₂ n).1 (gapState dec₁ dec₂ eval₁ eval₂ n).2.1
  have hS_step : ∀ n, S (n + 1) = S n ∨ S (n + 1) = S n + 1 := by
    intro n
    have h := stageNum_gapState_step dec₁ dec₂ eval₁ eval₂ n
    dsimp only [S]; rw [h]
    cases gapSearchFound dec₁ dec₂ eval₁ eval₂ _ _ _ n <;> simp
  have hS_mono : ∀ {a b}, a ≤ b → S a ≤ S b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      change S a ≤ S (m + 1)
      rcases hS_step m with h | h <;> omega
  -- Key claim: `S` is unbounded (`∀ target, ∃ n, target ≤ S n`).
  have hS_unbounded : ∀ target : Nat, ∃ n : Nat, target ≤ S n := by
    intro target
    induction target with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨n₀, hn₀⟩ := ih
      by_contra hnone
      push Not at hnone
      have hconst : ∀ m, n₀ ≤ m → S m = t := fun m hm => by
        have h1 : t ≤ S m := Nat.le_trans hn₀ (hS_mono hm)
        have h2 : S m < t + 1 := hnone m
        omega
      rcases hg0 : gapState dec₁ dec₂ eval₁ eval₂ n₀ with ⟨i, par, bStart⟩
      have hst_frozen : ∀ m, n₀ ≤ m → gapState dec₁ dec₂ eval₁ eval₂ m = (i, par, bStart) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact hg0
        | succ m hm ih_m =>
          have hstep := stageNum_gapState_step dec₁ dec₂ eval₁ eval₂ m
          have hSm : S m = t := hconst m hm
          have hSm1 : S (m + 1) = t := hconst (m + 1) (Nat.le_succ_of_le hm)
          have hnf : gapSearchFound dec₁ dec₂ eval₁ eval₂ i par bStart m = false := by
            cases hf : gapSearchFound dec₁ dec₂ eval₁ eval₂ i par bStart m with
            | false => rfl
            | true =>
              dsimp only [S] at hSm hSm1
              rw [ih_m] at hSm hstep
              rw [hf] at hstep
              simp only [↓reduceIte] at hSm hstep
              omega
          rw [gapState, ih_m]; simp [hnf]
      cases par with
      | false =>
        have hnotFV : ¬ FiniteVar (enum₁ i) A₁ := fun hfv =>
          hNot₁ (hFV₁ (enum₁ i) A₁ hfv ((henum₁ (enum₁ i)).mpr ⟨i, rfl⟩))
        have hexW : ∃ w : Word, bStart ≤ w.length ∧ A₁ w ≠ enum₁ i w := by
          by_contra hall
          push Not at hall
          exact hnotFV ⟨bStart, fun w hw => (hall w hw).symm⟩
        obtain ⟨w, hwb, hneq⟩ := hexW
        obtain ⟨B₁, hB₁⟩ := hd₁Comp w
        obtain ⟨B₂, hB₂⟩ := he₁Comp i w
        let k := max (max n₀ (max w.length (wordIdx w + 1))) (max B₁ B₂)
        have hk_n0 : n₀ ≤ k := by omega
        have hk_B1 : B₁ ≤ (unaryWord k).length := by rw [unaryWord_length]; omega
        have hk_B2 : B₂ ≤ (unaryWord k).length := by rw [unaryWord_length]; omega
        have hfound : gapSearchFound dec₁ dec₂ eval₁ eval₂ i false bStart k = true := by
          simp only [gapSearchFound, List.any_eq_true, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, iterate_nextWord_nil]
          refine ⟨wordIdx w, by omega, ?_, ?_⟩
          · rw [wordOfIdx_wordIdx]; exact ⟨hwb, by omega⟩
          · rw [wordOfIdx_wordIdx, hB₁ (unaryWord k) hk_B1,
              hB₂ (unaryWord i) (unaryWord k) (unaryWord_length i) hk_B2]
            cases h1 : A₁ w <;> cases h2 : enum₁ i w
            · rw [h1, h2] at hneq; exact absurd rfl hneq
            · rfl
            · rfl
            · rw [h1, h2] at hneq; exact absurd rfl hneq
        have hstep := stageNum_gapState_step dec₁ dec₂ eval₁ eval₂ k
        have hSk := hconst k hk_n0
        have hSk1 := hconst (k + 1) (Nat.le_succ_of_le hk_n0)
        dsimp only [S] at hSk hSk1
        rw [hst_frozen k hk_n0] at hSk hstep
        rw [hfound] at hstep
        simp only [↓reduceIte] at hSk hstep
        omega
      | true =>
        have hnotFV : ¬ FiniteVar (enum₂ i) A₂ := fun hfv =>
          hNot₂ (hFV₂ (enum₂ i) A₂ hfv ((henum₂ (enum₂ i)).mpr ⟨i, rfl⟩))
        have hexW : ∃ w : Word, bStart ≤ w.length ∧ A₂ w ≠ enum₂ i w := by
          by_contra hall
          push Not at hall
          exact hnotFV ⟨bStart, fun w hw => (hall w hw).symm⟩
        obtain ⟨w, hwb, hneq⟩ := hexW
        obtain ⟨B₁, hB₁⟩ := hd₂Comp w
        obtain ⟨B₂, hB₂⟩ := he₂Comp i w
        let k := max (max n₀ (max w.length (wordIdx w + 1))) (max B₁ B₂)
        have hk_n0 : n₀ ≤ k := by omega
        have hk_B1 : B₁ ≤ (unaryWord k).length := by rw [unaryWord_length]; omega
        have hk_B2 : B₂ ≤ (unaryWord k).length := by rw [unaryWord_length]; omega
        have hfound : gapSearchFound dec₁ dec₂ eval₁ eval₂ i true bStart k = true := by
          simp only [gapSearchFound, List.any_eq_true, List.mem_range, Bool.and_eq_true,
            decide_eq_true_eq, ↓reduceIte, iterate_nextWord_nil]
          refine ⟨wordIdx w, by omega, ?_, ?_⟩
          · rw [wordOfIdx_wordIdx]; exact ⟨hwb, by omega⟩
          · rw [wordOfIdx_wordIdx, hB₁ (unaryWord k) hk_B1,
              hB₂ (unaryWord i) (unaryWord k) (unaryWord_length i) hk_B2]
            cases h1 : A₂ w <;> cases h2 : enum₂ i w
            · rw [h1, h2] at hneq; exact absurd rfl hneq
            · rfl
            · rfl
            · rw [h1, h2] at hneq; exact absurd rfl hneq
        have hstep := stageNum_gapState_step dec₁ dec₂ eval₁ eval₂ k
        have hSk := hconst k hk_n0
        have hSk1 := hconst (k + 1) (Nat.le_succ_of_le hk_n0)
        dsimp only [S] at hSk hSk1
        rw [hst_frozen k hk_n0] at hSk hstep
        rw [hfound] at hstep
        simp only [↓reduceIte] at hSk hstep
        omega
  -- Helper: since `S 0 = 0`, `S` increments by at most 1, and `S` is unbounded, every `t` has
  -- a transition step `k` with `S k = t` and `S (k + 1) = t + 1`.
  have hS_transition : ∀ t : Nat, ∃ k : Nat, S k = t ∧ S (k + 1) = t + 1 := by
    intro t
    obtain ⟨N, hN⟩ := hS_unbounded (t + 1)
    -- Find the least `m ≤ N` with `t + 1 ≤ S m`; since `S 0 = 0`, `m = k + 1` works.
    have haux : ∀ m : Nat, t + 1 ≤ S m → ∃ k : Nat, S k = t ∧ S (k + 1) = t + 1 := by
      intro m
      induction m with
      | zero => intro h0; simp [S, gapState, stageNum] at h0
      | succ m ih =>
        intro hm1
        by_cases hm : t + 1 ≤ S m
        · exact ih hm
        · rcases hS_step m with h | h
          · omega
          · exact ⟨m, by omega, by omega⟩
    exact haux N hN
  -- Now prove `¬ C₁ D` and `¬ C₂ D`!
  have hNotC1 : ¬ C₁ D := by
    intro hDC1
    obtain ⟨i, hi⟩ := (henum₁ D).mp hDC1
    obtain ⟨k, hSk, hSk1⟩ := hS_transition (2 * i)
    rcases hg : gapState dec₁ dec₂ eval₁ eval₂ k with ⟨i', par', bStart⟩
    have hstage_eq : stageNum i' par' = 2 * i := by simpa [S, hg] using hSk
    have hi'_eq : i' = i ∧ par' = false := by
      cases par' with
      | false => simp [stageNum] at hstage_eq; exact ⟨by omega, rfl⟩
      | true => simp [stageNum] at hstage_eq; omega
    obtain ⟨rfl, rfl⟩ := hi'_eq
    have hfound : gapSearchFound dec₁ dec₂ eval₁ eval₂ i' false bStart k = true := by
      have hstep := stageNum_gapState_step dec₁ dec₂ eval₁ eval₂ k
      dsimp only [S] at hSk hSk1
      rw [hg] at hSk hstep
      cases hf : gapSearchFound dec₁ dec₂ eval₁ eval₂ i' false bStart k with
      | true => rfl
      | false => rw [hf] at hstep; simp at hSk hstep; omega
    simp only [gapSearchFound, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, iterate_nextWord_nil] at hfound
    rcases hfound with ⟨j, _, ⟨hwb, hwk⟩, hdis⟩
    let w := wordOfIdx j
    have hinv := (gapState_block_invariant dec₁ dec₂ eval₁ eval₂ k)
    rw [hg] at hinv
    have hGw : G w = true := by
      have hparW := (hinv.2 w.length hwb hwk).2
      simp [G, schoningGapSet, hparW]
    have hDw : D w = A₁ w := by simp [D, schoningGapLang, G, hGw]
    simp only [outputsDisagree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdis
    rcases hdis with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · have ha1 := hd₁Sound w (unaryWord k) true hr1
      have he1 := he₁Sound (unaryWord i') w (unaryWord k) false hr2
      rw [unaryWord_length] at he1
      have heq := congrFun hi w
      rw [hDw, ← ha1, ← he1] at heq; cases heq
    · have ha1 := hd₁Sound w (unaryWord k) false hr1
      have he1 := he₁Sound (unaryWord i') w (unaryWord k) true hr2
      rw [unaryWord_length] at he1
      have heq := congrFun hi w
      rw [hDw, ← ha1, ← he1] at heq; cases heq
  have hNotC2 : ¬ C₂ D := by
    intro hDC2
    obtain ⟨i, hi⟩ := (henum₂ D).mp hDC2
    obtain ⟨k, hSk, hSk1⟩ := hS_transition (2 * i + 1)
    rcases hg : gapState dec₁ dec₂ eval₁ eval₂ k with ⟨i', par', bStart⟩
    have hstage_eq : stageNum i' par' = 2 * i + 1 := by simpa [S, hg] using hSk
    have hi'_eq : i' = i ∧ par' = true := by
      cases par' with
      | false => simp [stageNum] at hstage_eq; omega
      | true => simp [stageNum] at hstage_eq; exact ⟨by omega, rfl⟩
    obtain ⟨rfl, rfl⟩ := hi'_eq
    have hfound : gapSearchFound dec₁ dec₂ eval₁ eval₂ i' true bStart k = true := by
      have hstep := stageNum_gapState_step dec₁ dec₂ eval₁ eval₂ k
      dsimp only [S] at hSk hSk1
      rw [hg] at hSk hstep
      cases hf : gapSearchFound dec₁ dec₂ eval₁ eval₂ i' true bStart k with
      | true => rfl
      | false => rw [hf] at hstep; simp at hSk hstep; omega
    simp only [gapSearchFound, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, ↓reduceIte, iterate_nextWord_nil] at hfound
    rcases hfound with ⟨j, _, ⟨hwb, hwk⟩, hdis⟩
    let w := wordOfIdx j
    have hinv := (gapState_block_invariant dec₁ dec₂ eval₁ eval₂ k)
    rw [hg] at hinv
    have hGw : G w = false := by
      have hparW := (hinv.2 w.length hwb hwk).2
      simp [G, schoningGapSet, hparW]
    have hDw : D w = A₂ w := by simp [D, schoningGapLang, G, hGw]
    simp only [outputsDisagree, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdis
    rcases hdis with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · have ha2 := hd₂Sound w (unaryWord k) true hr1
      have he2 := he₂Sound (unaryWord i') w (unaryWord k) false hr2
      rw [unaryWord_length] at he2
      have heq := congrFun hi w
      rw [hDw, ← ha2, ← he2] at heq; cases heq
    · have ha2 := hd₂Sound w (unaryWord k) false hr1
      have he2 := he₂Sound (unaryWord i') w (unaryWord k) true hr2
      rw [unaryWord_length] at he2
      have heq := congrFun hi w
      rw [hDw, ← ha2, ← he2] at heq; cases heq
  exact ⟨G, hGP, hDNP, hNotC1, hNotC2⟩

/-- **Level-`k` Intermediate Degree Theorem (Schöning 1983, §4):**
For any `k ≥ 0`, if `PH` does not collapse to `Σ_k^P`, `A₁ ∈ H_0` is an `NP`-complete language,
and `L_k, H_k` have step-clocked presentations, then there exists an intermediate language
`D ∈ NP \ (L_k ∪ H_k)`. -/
theorem schoning83_intermediate_outside_Lk_Hk (k : Nat) {A₁ : Lang}
    (hNoCol : ¬ PHCollapsesTo k) (hH0 : HighLevel 0 A₁)
    (hPLk : StepPresentation (LowLevel k)) (hPHk : StepPresentation (HighLevel k)) :
    ∃ D : Lang, InNP D ∧ ¬ LowLevel k D ∧ ¬ HighLevel k D := by
  have hDisj : ¬ ∃ A, LowLevel k A ∧ HighLevel k A :=
    fun h => hNoCol ((schoning83_low_high_disjoint_iff k).mp h)
  have hNotLk : ¬ LowLevel k A₁ :=
    fun hL => hDisj ⟨A₁, hL, highLevel_mono_le (Nat.zero_le k) hH0⟩
  have hEmptyL0 : LowLevel 0 emptyOracle :=
    (lowLevel_zero_iff_inP emptyOracle).mpr (inPOracle_emptyOracle emptyOracle)
  have hNotHk : ¬ HighLevel k emptyOracle :=
    fun hH => hDisj ⟨emptyOracle, lowLevel_mono_le (Nat.zero_le k) hEmptyL0, hH⟩
  obtain ⟨G, _, hDNP, hDL, hDH⟩ :=
    schoning83_uniform_diagonalization hH0.1 hEmptyL0.1
      (finiteVarClosed_lowLevel k) (finiteVarClosed_highLevel k) hPLk hPHk hNotLk hNotHk
  exact ⟨_, hDNP, hDL, hDH⟩

/-- **Ladner `k = 0` Specialization (`P ≠ NP` → `∃ D ∈ NP \ (P ∪ H_0)`):**
Specializing `schoning83_intermediate_outside_Lk_Hk` to `k = 0` recovers Ladner's intermediate
degree theorem inside `NP` outside both `L_0 = P` and `H_0` (`≤_T^p`-complete `NP` sets). -/
theorem schoning83_ladner_k0 {A₁ : Lang}
    (hPneNP : ∃ L : Lang, InNP L ∧ ¬ InP L) (hH0 : HighLevel 0 A₁)
    (hPL0 : StepPresentation (LowLevel 0)) (hPH0 : StepPresentation (HighLevel 0)) :
    ∃ D : Lang, InNP D ∧ ¬ InP D ∧ ¬ HighLevel 0 D := by
  have hNoCol0 : ¬ PHCollapsesTo 0 := by
    intro hcol
    rcases hPneNP with ⟨L, hLnp, hLnotP⟩
    exact hLnotP ((inSigmaP_zero_iff emptyOracle L).mp
      ((phCollapsesTo_iff_step 0).mp hcol L ((inSigmaP_one_iff emptyOracle L).mpr hLnp)))
  obtain ⟨D, hDNP, hNotL0, hNotH0⟩ :=
    schoning83_intermediate_outside_Lk_Hk 0 hNoCol0 hH0 hPL0 hPH0
  exact ⟨D, hDNP, fun hP => hNotL0 ((lowLevel_zero_iff_inP D).mpr hP), hNotH0⟩

/-- **Flagship Theorem 4 (`NP \ (LH ∪ HH)` — Schöning 1983, §4, Theorem 3.3):**
If the polynomial hierarchy is strictly infinite (`PHInfinite`), `A₁ ∈ H_0` is an `NP`-complete
language, and `LH, HH` have step-clocked presentations, then there exists a concrete language
`D ∈ NP` belonging to neither the Low Hierarchy `LH` nor the High Hierarchy `HH`. -/
theorem schoning83_intermediate_outside_low_high {A₁ : Lang}
    (hInf : PHInfinite) (hH0 : HighLevel 0 A₁)
    (hPLH : StepPresentation LowHierarchy) (hPHH : StepPresentation HighHierarchy) :
    ∃ D : Lang, InNP D ∧ ¬ LowHierarchy D ∧ ¬ HighHierarchy D := by
  have hDisj : ¬ ∃ A, LowHierarchy A ∧ HighHierarchy A :=
    schoning83_lh_hh_disjoint_iff_ph_infinite.mpr hInf
  have hNotLH : ¬ LowHierarchy A₁ := fun hL => hDisj ⟨A₁, hL, ⟨0, hH0⟩⟩
  have hEmptyL0 : LowLevel 0 emptyOracle :=
    (lowLevel_zero_iff_inP emptyOracle).mpr (inPOracle_emptyOracle emptyOracle)
  have hNotHH : ¬ HighHierarchy emptyOracle := fun hH => hDisj ⟨emptyOracle, ⟨0, hEmptyL0⟩, hH⟩
  obtain ⟨G, _, hDNP, hDL, hDH⟩ :=
    schoning83_uniform_diagonalization hH0.1 hEmptyL0.1
      finiteVarClosed_lowHierarchy finiteVarClosed_highHierarchy hPLH hPHH hNotLH hNotHH
  exact ⟨_, hDNP, hDL, hDH⟩

/-! ## Section 4: Sharpness & Kernel-Checked `decide` / `rfl` Witnesses (Flagship 5) -/

/-- Concrete nontrivial `P`-decidable language: accepts binary words whose first bit is `true`. -/
def firstBitLang : Lang := fun w => w.headD false

/-- `firstBitLang` belongs to `P`. -/
theorem inP_firstBitLang : InP firstBitLang := by
  refine ⟨.head .id, PolyBound.lin.add (PolyBound.const 2), ?_, fun x => by
    simp [firstBitLang, runProg]⟩
  intro O x
  simp only [runProg]
  have h := PolyBound.lin.eval_add_le (PolyBound.const 2) x.length
  rw [PolyBound.eval_lin, PolyBound.eval_const] at h; omega

/-- Concrete membership chain `firstBitLang ∈ L_0 ⊆ L_1 ⊆ L_2` and `firstBitLang ∈ BPP ∩ NP`. -/
theorem firstBitLang_hierarchy_chain :
    LowLevel 0 firstBitLang ∧ LowLevel 1 firstBitLang ∧ LowLevel 2 firstBitLang ∧
    InBPP firstBitLang ∧ InNP firstBitLang := by
  have hL0 : LowLevel 0 firstBitLang := (lowLevel_zero_iff_inP firstBitLang).mpr inP_firstBitLang
  have hL1 : LowLevel 1 firstBitLang := lowLevel_mono hL0
  have hL2 : LowLevel 2 firstBitLang := lowLevel_mono hL1
  exact ⟨hL0, hL1, hL2, inP_sub_inBPP inP_firstBitLang, hL0.1⟩

/-- **Flagship Theorem 5a (Sharpness Under `P = NP` Collapse):**
Under `PHCollapsesTo 0` (`P = NP`), every `NP` language lies simultaneously in `L_0` and `H_0`,
so `L_0 = H_0 = NP` and `NP \ (LH ∪ HH) = ∅` (proving the non-collapse hypothesis in Flagship 4
is strictly necessary). -/
theorem schoning83_collapse_sharpness (hPeqNP : PHCollapsesTo 0) :
    (∀ A : Lang, InNP A ↔ LowLevel 0 A) ∧
    (∀ A : Lang, InNP A ↔ HighLevel 0 A) ∧
    (¬ ∃ D : Lang, InNP D ∧ ¬ LowHierarchy D ∧ ¬ HighHierarchy D) := by
  have hstep : ∀ L : Lang, InNP L → InP L := fun L hL =>
    (inSigmaP_zero_iff emptyOracle L).mp
      ((phCollapsesTo_iff_step 0).mp hPeqNP L ((inSigmaP_one_iff emptyOracle L).mpr hL))
  have hL0eq : ∀ A : Lang, InNP A ↔ LowLevel 0 A := fun A =>
    ⟨fun hA => (lowLevel_zero_iff_inP A).mpr (hstep A hA), fun hL => hL.1⟩
  have hH0eq : ∀ A : Lang, InNP A ↔ HighLevel 0 A := fun A =>
    ⟨fun hA => ⟨hA, fun L hL =>
      inSigmaP_empty_sub A 0 ((phCollapsesTo_iff_step 0).mp hPeqNP L hL)⟩, fun hH => hH.1⟩
  refine ⟨hL0eq, hH0eq, ?_⟩
  rintro ⟨D, hDNP, hNotLH, _⟩
  exact hNotLH ⟨0, (hL0eq D).mp hDNP⟩

/-- Concrete deterministic 1-step decider returning `[true, true]` everywhere (used for
kernel-checked `gapState` witnesses). -/
def witnessDec1 : OracleProg := .const [true, true]

/-- Concrete deterministic 1-step decider returning `[true, false]` everywhere. -/
def witnessDec2 : OracleProg := .const [true, false]

/-- Concrete deterministic evaluator always returning `[true, false]` (disagrees with `witnessDec1`
on every word). -/
def witnessEval1 : OracleProg := .const [true, false]

/-- Concrete deterministic evaluator always returning `[true, true]` (disagrees with `witnessDec2`
on every word). -/
def witnessEval2 : OracleProg := .const [true, true]

/-- Concrete finite `gapDelay` stage sequence on input lengths `0..15` under the toy deciders
`(witnessDec1, witnessDec2, witnessEval1, witnessEval2)`. -/
def concreteGapStages16 : List (Nat × Bool × Nat) :=
  (List.range 16).map (gapState witnessDec1 witnessDec2 witnessEval1 witnessEval2)

/-- Pure structural evaluator for `gapState` on the four constant witness programs. -/
private def witnessGapState : Nat → Nat × Bool × Nat
  | 0 => (0, false, 0)
  | n + 1 =>
    let (i, par, bStart) := witnessGapState n
    let found := (List.range n).any fun j =>
      let w := Nat.iterate nextWord j []
      decide (bStart ≤ w.length) && decide (w.length ≤ n)
    if found then (if par then i + 1 else i, !par, n + 1) else (i, par, bStart)

private theorem gapState_witness_eq :
    ∀ n : Nat, gapState witnessDec1 witnessDec2 witnessEval1 witnessEval2 n = witnessGapState n
  | 0 => rfl
  | n + 1 => by
    rw [gapState, witnessGapState, gapState_witness_eq n]
    rcases witnessGapState n with ⟨i, par, bStart⟩
    have hf : gapSearchFound witnessDec1 witnessDec2 witnessEval1 witnessEval2 i par bStart n =
        (List.range n).any fun j =>
          let w := Nat.iterate nextWord j []
          decide (bStart ≤ w.length) && decide (w.length ≤ n) := by
      unfold gapSearchFound
      congr 1; funext j
      cases par <;> simp [witnessDec1, witnessDec2, witnessEval1, witnessEval2, runProg,
        outputsDisagree]
    dsimp only; rw [hf]

/-- **Kernel-Checked Witness 1 (`decide`):**
Exact evaluation of Schöning's concrete `gapState` on input lengths `0..15`, demonstrating genuine
alternating stage transitions and exponentially widening gap blocks (`0 → 2 → 5 → ...`). -/
theorem concreteGapStages16_witness :
    concreteGapStages16 =
      [(0, false, 0), (0, false, 0), (0, true, 2), (0, true, 2),
       (0, true, 2), (1, false, 5), (1, false, 5), (1, false, 5),
       (1, false, 5), (1, false, 5), (1, false, 5), (1, false, 5),
       (1, false, 5), (1, false, 5), (1, false, 5), (1, false, 5)] := by
  have heq : concreteGapStages16 = (List.range 16).map witnessGapState := by
    unfold concreteGapStages16
    exact List.map_congr_left fun n _ => gapState_witness_eq n
  rw [heq]
  decide

/-- Concrete 3-bit `NP ∩ co-NP` predicate (`threeBitEvenParity`): accepts 3-bit words with an even
number of `true` bits. -/
def threeBitEvenParity (w : Word) : Bool :=
  match w with
  | [b₀, b₁, b₂] => !(xor (xor b₀ b₁) b₂)
  | _ => false

/-- Concrete 3-bit query-table entries for `threeBitEvenParity` on four 3-bit queries. -/
def concreteL1Entries : List (Word × Bool × Word) :=
  [([false, false, false], true, [true]),
   ([false, false, true], false, [false]),
   ([true, true, false], true, [true]),
   ([true, true, true], false, [false])]

/-- Concrete 3-bit query-table witness encoding exact answers and certificates for
`threeBitEvenParity`. -/
def concreteL1Table : Word :=
  encodeTable concreteL1Entries

/-- **Kernel-Checked Witness 2 (`decide`):**
Concrete `L_1` oracle-call query-table verification on `concreteL1Table`: `tableLookupProg` and
`tableHasKeyProg` faithfully recover every recorded 3-bit `threeBitEvenParity` answer and reject
unrecorded keys. -/
theorem concreteL1Table_witness :
    wordToBool (runProg emptyOracle tableLookupProg (pairWord concreteL1Table [false, false, false])).val =
      threeBitEvenParity [false, false, false] ∧
    wordToBool (runProg emptyOracle tableLookupProg (pairWord concreteL1Table [false, false, true])).val =
      threeBitEvenParity [false, false, true] ∧
    wordToBool (runProg emptyOracle tableLookupProg (pairWord concreteL1Table [true, true, false])).val =
      threeBitEvenParity [true, true, false] ∧
    wordToBool (runProg emptyOracle tableLookupProg (pairWord concreteL1Table [true, true, true])).val =
      threeBitEvenParity [true, true, true] ∧
    wordToBool (runProg emptyOracle tableHasKeyProg (pairWord concreteL1Table [true, true, false])).val =
      true ∧
    wordToBool (runProg emptyOracle tableHasKeyProg (pairWord concreteL1Table [true, false, false])).val =
      false := by
  simp only [concreteL1Table, runProg_tableLookup_val, runProg_tableHasKey_val, wordToBool_singleton]
  decide

/-- **Kernel-Checked Witness 3 (`rfl` / `decide`):**
Concrete `A ⊕ B` disjoint-union truth table and `xorWord` shift-involution witnesses on
`firstBitLang ⊕ threeBitEvenParity`. -/
theorem concreteJoinAndXor_witness :
    disjointUnionLang firstBitLang threeBitEvenParity [] = false ∧
    disjointUnionLang firstBitLang threeBitEvenParity [false, true, false] = true ∧
    disjointUnionLang firstBitLang threeBitEvenParity [false, false, true] = false ∧
    disjointUnionLang firstBitLang threeBitEvenParity [true, false, false, false] = true ∧
    disjointUnionLang firstBitLang threeBitEvenParity [true, true, true, true] = false ∧
    xorWord (xorWord [true, false, true, true] [false, true, true, false]) [false, true, true, false] =
      [true, false, true, true] := by
  decide

end PNP.Schoning83
