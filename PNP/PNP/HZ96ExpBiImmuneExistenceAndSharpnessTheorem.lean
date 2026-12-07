/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import PNP.HZ96ImmunityAndStrongSelfRedCore
import PNP.HZ96ProfileCollisionAndPreclusionCore

/-!
# Exponential-Time Strongly `P`-Bi-Immune Existence, Non-Self-Reducibility, and Sharpness

This module completes the core structural dichotomy of Lane A. Hemaspaandra and Marius Zimand
(1996), *"Strong Self-Reducibility Precludes Strong Immunity"*, *Mathematical Systems Theory*
29(5):535–548 (doi:10.1007/bf01184814):

1. **Exact Pair-Collision Characterization (`not_hasInfinitePEquivPairs_iff_isStronglyPBiImmune`):**
   A language `L` is strongly `P`-bi-immune (`IsStronglyPBiImmune L`) if and only if no `InP`
   binary relation `R` witnesses infinitely many distinct equivalent pairs `x ≠ y` with `L x = L y`.
2. **Constructive Stage Diagonalization in `EXP` (`hz96_exists_strongly_p_bi_immune_in_exp`):**
   We construct an explicit language `diagLang : Lang` via a finite-injury priority stage
   diagonalization over all Gödel-coded `HZProg` binary relations `R`, proving both
   `IsStronglyPBiImmune diagLang` and `InEXP diagLang` (via an explicit `OracleFree` `HZProg`
   `diagProg` running in `2 ^ (26 * (x.length + 1) + 26)` steps).
3. **Unconditional Non-Strong-Self-Reducibility in `EXP` (`hz96_exp_not_all_strongly_self_reducible`):**
   Combining the existence theorem with the adaptive and bounded truth-table preclusion theorems
   from `PNP.HZ96ProfileCollisionAndPreclusionCore` and the paddable-cylinder obstruction from
   `PNP.HZ96ImmunityAndStrongSelfRedCore`, we prove that `InEXP` contains a language admitting
   neither adaptive ultra-short strong self-reducibility, nor logarithmic-shrinkage `k-tt`
   self-reducibility (for any `k`), nor a paddable cylinder structure.
4. **Sharpness Separations and Finite `decide` Witnesses:**
   - **Sparse `P`-Immune vs. `P`-Bi-Immune (`sparse_p_immune_not_bi_immune_in_exp`):**
     The tally slice `sparseDiag x := (x == 1^{|x|}) && diagLang x` belongs to `InEXP`, has at most
     one string per length, is `P`-immune, yet its complement contains the infinite `InP` language
     `{00} · {0, 1}^*`, so `¬ IsPBiImmune sparseDiag`.
   - **`P`-Bi-Immune vs. Strongly `P`-Bi-Immune (`p_bi_immune_not_strongly_bi_immune_in_exp`):**
     The bit-insensitive double `doubleDiag` belongs to `InEXP` and is `P`-bi-immune, yet admits
     infinitely many `InP` equivalent pairs `(0w, 1w)`, so `¬ IsStronglyPBiImmune doubleDiag`.
   - **Concrete Finite `decide` Witnesses:**
     Kernel-decided pigeonhole witnesses for profile collisions (`|U| = 1`, `4` unary profiles,
     `5` inputs) and `1-tt` formula collisions (`|U| ≤ 1`, `16` length-`4` inputs over `12` forms).
-/

namespace PNP.HZ96ExpBiImmuneExistenceAndSharpnessTheorem

open PNP.HZ96ImmunityAndStrongSelfRedCore
open PNP.HZ96ProfileCollisionAndPreclusionCore

/-! ## Section 1: Exact Equivalence Characterization of Strong `P`-Bi-Immunity -/

/-- If `L` admits no infinite `InP` pair-equivalence relation, then every polynomial-time many-one
reduction `f` from `L` to any language `B` is `AlmostOneToOne`. -/
theorem not_hasInfinitePEquivPairs_implies_almostOneToOne {L : Lang}
    (hNoPairs : ¬ HasInfinitePEquivPairs L) :
    ∀ (B : Lang) (f : Word → Word), PolyManyOneRed L B f → AlmostOneToOne f := by
  intro B f ⟨hfP, hred⟩
  by_contra hNotA11
  unfold AlmostOneToOne at hNotA11
  push Not at hNotA11
  let R : Lang := fun z =>
    (!(fstWord z == sndWord z)) && (f (fstWord z) == f (sndWord z))
  have hRP : InP R :=
    inP_and
      (inP_compl (inP_eq_polyFn polyFn_fst polyFn_snd))
      (inP_eq_polyFn (polyFn_comp hfP polyFn_fst) (polyFn_comp hfP polyFn_snd))
  apply hNoPairs
  refine ⟨R, hRP, ?_, ?_⟩
  · intro x y hR
    simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq] at hR
    exact ⟨hR.1, by rw [hred x, hred y, hR.2]⟩
  · intro N
    rcases hNotA11 N with ⟨x, y, hlen, hfeq, hne⟩
    refine ⟨x, y, ?_, ?_⟩
    · rcases hlen with hx | hy <;> omega
    · simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq]
      exact ⟨hne, hfeq⟩

/-- **Exact Pair-Equivalence Characterization of Strong `P`-Bi-Immunity:** a language `L` is
strongly `P`-bi-immune if and only if it admits no infinite `InP` pair-equivalence relation. -/
theorem not_hasInfinitePEquivPairs_iff_isStronglyPBiImmune (L : Lang) :
    IsStronglyPBiImmune L ↔ ¬ HasInfinitePEquivPairs L := by
  constructor
  · exact fun h => h.2.1
  · intro hNoPairs
    have hA11 := not_hasInfinitePEquivPairs_implies_almostOneToOne hNoPairs
    exact ⟨bs85_almost_one_to_one_implies_bi_immune hA11, hNoPairs, hA11⟩

/-! ## Section 2: Pure Priority Stage Diagonalization and Semantic Correctness -/

/-- Stage simulation budget `2 ^ (3 * m + 1)` at word length `m`. -/
def stageBudget (m : Nat) : Nat :=
  2 ^ (3 * m + 1)

/-- Bounded oracle-free simulation acceptance test: returns `true` iff `decodeProg e` halts on
single input `[z]` within `budLen` steps and yields a word with `headBool = true`. -/
def simAccepts (e : Nat) (z : Word) (budLen : Nat) : Bool :=
  match evalHZ (fun _ => false) (decodeProg e) [z] budLen with
  | none => false
  | some (vr, _, _) => headBool vr

/-- If an oracle-free program `p` evaluates on `[z]` to `v` in `s ≤ budLen` steps with
`headBool v = true`, then `simAccepts (encodeProg p) z budLen = true`. -/
theorem simAccepts_eq_true_of_eval {p : HZProg} {z v : Word} {s budLen : Nat}
    (hs : s ≤ budLen) (hev : EvalTo (fun _ => false) p [z] v s []) (hhead : headBool v = true) :
    simAccepts (encodeProg p) z budLen = true := by
  unfold simAccepts
  rw [decodeProg_encodeProg, hev.eval_ge hs]
  exact hhead

/-- Soundness of `simAccepts` against any total decider `p` for `R`: whenever
`simAccepts (encodeProg p) z budLen = true`, we have `R z = true`. -/
theorem simAccepts_sound_of_total {R : Lang} {p : HZProg}
    (hrun : ∀ z : Word, ∃ (v : Word) (s : Nat),
      EvalTo (fun _ => false) p [z] v s [] ∧ headBool v = R z)
    {z : Word} {budLen : Nat} (hacc : simAccepts (encodeProg p) z budLen = true) :
    R z = true := by
  unfold simAccepts at hacc
  rw [decodeProg_encodeProg] at hacc
  cases hev : evalHZ (fun _ => false) p [z] budLen with
  | none => simp [hev] at hacc
  | some r =>
      rcases r with ⟨vr, sr, qsr⟩
      simp only [hev] at hacc
      rcases hrun z with ⟨v, s, hevP, hhead⟩
      have hEq := evalHZ_unique hev hevP
      have hvr : vr = v := (Prod.mk.inj hEq).1
      rw [← hhead, ← hvr, hacc]

/-- Pure step transition for scanning prior history `hist` to detect whether program `eWord`
accepts `(u, w)` or `(w, u)` for some earlier word `u` with `dyadicIdx u < hist.length`.
Accumulator layout: `pairWord u (pairWord [found] [outBit])`. -/
def histScanStep (eWord w : Word) (budLen : Nat) (acc : Word) (b : Bool) : Word :=
  let u := fstWord acc
  let rest := sndWord acc
  let found := headBool (fstWord rest)
  let outBit := headBool (sndWord rest)
  if found then
    pairWord (incDyadic u) (pairWord [true] [outBit])
  else if simAccepts (dyadicIdx eWord) (pairWord u w) budLen ||
          simAccepts (dyadicIdx eWord) (pairWord w u) budLen then
    pairWord (incDyadic u) (pairWord [true] [!b])
  else
    pairWord (incDyadic u) (pairWord [false] [false])

/-- Scan history `hist` for the first earlier word `u = ofDyadicIdx j` (`j < hist.length`) paired
with `w` accepted by `decodeProg (dyadicIdx eWord)` within `budLen` steps; returns
`pairWord [found] [outBit]` where `outBit = !(hist[j])` when `found = true`. -/
def histScan (eWord w : Word) (budLen : Nat) (hist : Word) : Word :=
  sndWord (hist.foldl (histScanStep eWord w budLen) (pairWord [] (pairWord [false] [false])))

private theorem ofDyadicIdx_zero : ofDyadicIdx 0 = [] := by
  simp [ofDyadicIdx]

private theorem evalVar0 {env : List Word} {idx : Nat} {v : Word}
    (h : env.getD idx [] = v := by rfl) :
    EvalTo (fun _ => false) (.var idx) env v 1 [] := by
  rw [← h]; exact EvalTo.var (fun _ => false) env idx

private theorem histScanStep_fold_spec (eWord w : Word) (budLen : Nat) :
    ∀ (bs : Word) (k : Nat) (found outBit : Bool),
      let init := pairWord (ofDyadicIdx k) (pairWord [found] [outBit])
      let res := bs.foldl (histScanStep eWord w budLen) init
      fstWord res = ofDyadicIdx (k + bs.length) ∧
      (found = true → sndWord res = pairWord [true] [outBit]) ∧
      (found = false →
        ((∃ j : Nat, ∃ _ : j < bs.length,
            simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx (k + j)) w) budLen = true ∨
            simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx (k + j))) budLen = true) →
          ∃ j : Nat, ∃ hj : j < bs.length,
            (simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx (k + j)) w) budLen = true ∨
             simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx (k + j))) budLen = true) ∧
            sndWord res = pairWord [true] [!(bs[j]'hj)])) ∧
      (found = false → outBit = false →
        ((∀ j : Nat, j < bs.length →
            simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx (k + j)) w) budLen = false ∧
            simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx (k + j))) budLen = false) →
          sndWord res = pairWord [false] [false]))
  | [], k, found, outBit => by
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero, fstWord_pairWord, sndWord_pairWord]
      refine ⟨trivial, fun hf => by rw [hf], fun _ hex => ?_, fun hf ho _ => by rw [hf, ho]⟩
      rcases hex with ⟨j, hj, _⟩; omega
  | b :: bs, k, found, outBit => by
      simp only [List.foldl_cons, histScanStep, fstWord_pairWord, sndWord_pairWord,
        headBool_singleton, incDyadic_ofDyadicIdx, List.length_cons]
      cases found with
      | true =>
          have ih := histScanStep_fold_spec eWord w budLen bs (k + 1) true outBit
          simp only [↓reduceIte]
          refine ⟨by rw [ih.1]; congr 1; omega, fun _ => ih.2.1 rfl,
            (fun h _ => by cases h), (fun h _ _ => by cases h)⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hhit :
              (simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx k) w) budLen ||
               simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx k)) budLen) = true
          · simp only [hhit, ↓reduceIte]
            have ih := histScanStep_fold_spec eWord w budLen bs (k + 1) true (!b)
            have hdisj :
                simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx k) w) budLen = true ∨
                simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx k)) budLen = true := by
              simpa [Bool.or_eq_true] using hhit
            refine ⟨by rw [ih.1]; congr 1; omega, (fun h => by cases h), fun _ _ => ?_,
              fun _ _ hno => ?_⟩
            · refine ⟨0, Nat.zero_lt_succ _, ?_, ?_⟩
              · simpa using hdisj
              · simpa using ih.2.1 rfl
            · have h0 := hno 0 (Nat.zero_lt_succ _)
              simp only [Nat.add_zero] at h0
              rcases hdisj with h1 | h2
              · rw [h1] at h0; cases h0.1
              · rw [h2] at h0; cases h0.2
          · have hfalse :
                (simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx k) w) budLen ||
                 simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx k)) budLen) = false := by
              cases h : simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx k) w) budLen ||
                        simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx k)) budLen
              · rfl
              · exact False.elim (hhit h)
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
            have hbothF :
                simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx k) w) budLen = false ∧
                simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx k)) budLen = false := by
              simpa [Bool.or_eq_false_iff] using hfalse
            have ih := histScanStep_fold_spec eWord w budLen bs (k + 1) false false
            refine ⟨by rw [ih.1]; congr 1; omega, (fun h => by cases h), fun _ hex => ?_,
              fun _ _ hno => ?_⟩
            · rcases hex with ⟨j, hj, hjAcc⟩
              cases j with
              | zero =>
                  simp only [Nat.add_zero] at hjAcc
                  rcases hjAcc with h1 | h2
                  · rw [h1] at hbothF; cases hbothF.1
                  · rw [h2] at hbothF; cases hbothF.2
              | succ j' =>
                  have hj' : j' < bs.length := by omega
                  have hjAcc' :
                      simAccepts (dyadicIdx eWord)
                        (pairWord (ofDyadicIdx (k + 1 + j')) w) budLen = true ∨
                      simAccepts (dyadicIdx eWord)
                        (pairWord w (ofDyadicIdx (k + 1 + j'))) budLen = true := by
                    have hadd : k + 1 + j' = k + (j' + 1) := by omega
                    rw [hadd]; exact hjAcc
                  rcases ih.2.2.1 rfl ⟨j', hj', hjAcc'⟩ with ⟨j₀, hj₀, hj₀Acc, hsnd⟩
                  refine ⟨j₀ + 1, by omega, ?_, ?_⟩
                  · have hadd : k + (j₀ + 1) = k + 1 + j₀ := by omega
                    rw [hadd]; exact hj₀Acc
                  · simpa using hsnd
            · exact ih.2.2.2 rfl rfl (fun j hj => by
                have hadd : k + 1 + j = k + (j + 1) := by omega
                rw [hadd]; exact hno (j + 1) (by omega))

/-- Exact functional specification of `histScan`: returns `pairWord [true] [!(hist[j])]` for some
witness `j < hist.length` whenever any earlier word `ofDyadicIdx j` triggers `simAccepts`, and
`pairWord [false] [false]` otherwise. -/
theorem histScan_spec (eWord w : Word) (budLen : Nat) (hist : Word) :
    ((∃ j : Nat, ∃ _ : j < hist.length,
        simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx j) w) budLen = true ∨
        simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx j)) budLen = true) →
      ∃ j : Nat, ∃ hj : j < hist.length,
        (simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx j) w) budLen = true ∨
         simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx j)) budLen = true) ∧
        histScan eWord w budLen hist = pairWord [true] [!(hist[j]'hj)]) ∧
    ((∀ j : Nat, j < hist.length →
        simAccepts (dyadicIdx eWord) (pairWord (ofDyadicIdx j) w) budLen = false ∧
        simAccepts (dyadicIdx eWord) (pairWord w (ofDyadicIdx j)) budLen = false) →
      histScan eWord w budLen hist = pairWord [false] [false]) := by
  have h := histScanStep_fold_spec eWord w budLen hist 0 false false
  simp only [ofDyadicIdx_zero, Nat.zero_add] at h
  exact ⟨h.2.2.1 trivial, h.2.2.2 trivial trivial⟩

/-- Convenience predicate testing whether `histScan` finds a witness for code `e` at word `w`. -/
def histTriggered (e : Nat) (w : Word) (budLen : Nat) (hist : Word) : Bool :=
  headBool (fstWord (histScan (ofDyadicIdx e) w budLen hist))

/-- `histTriggered` holds iff some earlier index `j < hist.length` triggers `simAccepts`. -/
theorem histTriggered_eq_true_iff (e : Nat) (w : Word) (budLen : Nat) (hist : Word) :
    histTriggered e w budLen hist = true ↔
      ∃ j : Nat, j < hist.length ∧
        (simAccepts e (pairWord (ofDyadicIdx j) w) budLen = true ∨
         simAccepts e (pairWord w (ofDyadicIdx j)) budLen = true) := by
  have hspec := histScan_spec (ofDyadicIdx e) w budLen hist
  simp only [dyadicIdx_ofDyadicIdx] at hspec
  constructor
  · intro ht
    by_contra hno
    push Not at hno
    have hno' : ∀ j : Nat, j < hist.length →
        simAccepts e (pairWord (ofDyadicIdx j) w) budLen = false ∧
        simAccepts e (pairWord w (ofDyadicIdx j)) budLen = false := by
      intro j hj
      have hpair := hno j hj
      constructor
      · cases h1 : simAccepts e (pairWord (ofDyadicIdx j) w) budLen
        · rfl
        · exact False.elim (hpair.1 h1)
      · cases h2 : simAccepts e (pairWord w (ofDyadicIdx j)) budLen
        · rfl
        · exact False.elim (hpair.2 h2)
    have hres := hspec.2 hno'
    unfold histTriggered at ht
    rw [hres] at ht
    simp at ht
  · rintro ⟨j, hj, hacc⟩
    rcases hspec.1 ⟨j, hj, hacc⟩ with ⟨j₀, hj₀, _, hres⟩
    unfold histTriggered
    rw [hres]; simp

/-- Whenever `histTriggered e w budLen hist = true`, there exists `j < hist.length` witnessing
acceptance such that the output bit of `histScan` equals `!(hist[j])`. -/
theorem histScan_witness_of_triggered {e : Nat} {w : Word} {budLen : Nat} {hist : Word}
    (ht : histTriggered e w budLen hist = true) :
    ∃ j : Nat, ∃ hj : j < hist.length,
      (simAccepts e (pairWord (ofDyadicIdx j) w) budLen = true ∨
       simAccepts e (pairWord w (ofDyadicIdx j)) budLen = true) ∧
      histScan (ofDyadicIdx e) w budLen hist = pairWord [true] [!(hist[j]'hj)] := by
  rcases (histTriggered_eq_true_iff e w budLen hist).mp ht with ⟨j, hj, hacc⟩
  have hspec := (histScan_spec (ofDyadicIdx e) w budLen hist).1
  simp only [dyadicIdx_ofDyadicIdx] at hspec
  exact hspec ⟨j, hj, hacc⟩

/-- Pure step transition for the requirement-index scan over `e = 0, …, w.length - 1`.
Accumulator layout:
`pairWord (pairWord eWord remCanc) (pairWord newCanc (pairWord [triggered] [ansBit]))`. -/
def reqScanStep (w : Word) (budLen : Nat) (hist : Word) (acc : Word) (_b : Bool) : Word :=
  let p1 := fstWord acc
  let eWord := fstWord p1
  let remCanc := sndWord p1
  let p2 := sndWord acc
  let newCanc := fstWord p2
  let p3 := sndWord p2
  let triggered := headBool (fstWord p3)
  let ansBit := headBool (sndWord p3)
  let isCanc := headBool remCanc
  if triggered then
    pairWord (pairWord (incDyadic eWord) remCanc.tail)
      (pairWord (newCanc ++ [isCanc]) (pairWord [true] [ansBit]))
  else if isCanc then
    pairWord (pairWord (incDyadic eWord) remCanc.tail)
      (pairWord (newCanc ++ [true]) (pairWord [false] [false]))
  else
    let res := histScan eWord w budLen hist
    if headBool (fstWord res) then
      pairWord (pairWord (incDyadic eWord) remCanc.tail)
        (pairWord (newCanc ++ [true]) (pairWord [true] [headBool (sndWord res)]))
    else
      pairWord (pairWord (incDyadic eWord) remCanc.tail)
        (pairWord (newCanc ++ [false]) (pairWord [false] [false]))

/-- Scan requirement indices `0, …, w.length - 1`, cancelling at most the first uncancelled index
that triggers on `w` against `hist`. Returns `pairWord newCanc (pairWord [triggered] [ansBit])`. -/
def reqScan (w : Word) (budLen : Nat) (hist canc : Word) : Word :=
  let init := pairWord (pairWord [] canc) (pairWord [] (pairWord [false] [false]))
  sndWord (w.foldl (reqScanStep w budLen hist) init)

private theorem headBool_drop_eq_getD (l : Word) (k : Nat) :
    headBool (l.drop k) = l.getD k false := by
  induction l generalizing k with
  | nil => simp [headBool]
  | cons a as ih =>
      cases k with
      | zero => cases a <;> rfl
      | succ k' => simpa using ih k'

private theorem tail_drop_eq_drop_succ (l : Word) (k : Nat) :
    (l.drop k).tail = l.drop (k + 1) := by
  induction l generalizing k with
  | nil => simp
  | cons a as ih =>
      cases k with
      | zero => simp
      | succ k' => simp [ih k']

private theorem getD_append_singleton (l : Word) (b : Bool) (i : Nat) :
    (l ++ [b]).getD i false = if i < l.length then l.getD i false else if i = l.length then b else false := by
  by_cases hlt : i < l.length
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD]
    by_cases heq : i = l.length
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      rw [List.getElem?_append_right (by omega)]
      have hgt : 1 ≤ i - l.length := by omega
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl

private theorem reqScanStep_fold_spec (w : Word) (budLen : Nat) (hist canc : Word) :
    ∀ (bs : Word) (k : Nat) (newCanc : Word) (triggered ansBit : Bool),
      newCanc.length = k →
      let init := pairWord (pairWord (ofDyadicIdx k) (canc.drop k))
        (pairWord newCanc (pairWord [triggered] [ansBit]))
      let res := bs.foldl (reqScanStep w budLen hist) init
      let outNewCanc := fstWord (sndWord res)
      let outP3 := sndWord (sndWord res)
      fstWord res = pairWord (ofDyadicIdx (k + bs.length)) (canc.drop (k + bs.length)) ∧
      outNewCanc.length = k + bs.length ∧
      (∀ i < k, outNewCanc.getD i false = newCanc.getD i false) ∧
      (triggered = true →
        outP3 = pairWord [true] [ansBit] ∧
        ∀ i, k ≤ i → i < k + bs.length → outNewCanc.getD i false = canc.getD i false) ∧
      (triggered = false → ansBit = false →
        (∀ i, k ≤ i → i < k + bs.length →
          canc.getD i false = false → histTriggered i w budLen hist = false) →
        outP3 = pairWord [false] [false] ∧
        ∀ i, k ≤ i → i < k + bs.length → outNewCanc.getD i false = canc.getD i false) ∧
      (triggered = false →
        (∃ i, k ≤ i ∧ i < k + bs.length ∧
          canc.getD i false = false ∧ histTriggered i w budLen hist = true) →
        ∃ e₀, k ≤ e₀ ∧ e₀ < k + bs.length ∧
          canc.getD e₀ false = false ∧
          histTriggered e₀ w budLen hist = true ∧
          (∀ j, k ≤ j → j < e₀ →
            canc.getD j false = false → histTriggered j w budLen hist = false) ∧
          outP3 = pairWord [true] [headBool (sndWord (histScan (ofDyadicIdx e₀) w budLen hist))] ∧
          outNewCanc.getD e₀ false = true ∧
          ∀ i, k ≤ i → i < k + bs.length → i ≠ e₀ → outNewCanc.getD i false = canc.getD i false)
  | [], k, newCanc, triggered, ansBit, hlen => by
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero, fstWord_pairWord, sndWord_pairWord]
      refine ⟨trivial, hlen, fun _ _ => trivial,
        fun ht => ⟨by rw [ht], fun _ h1 h2 => by omega⟩,
        fun hf ha _ => ⟨by rw [hf, ha], fun _ h1 h2 => by omega⟩,
        fun _ hex => by rcases hex with ⟨i, h1, h2, _⟩; omega⟩
  | _ :: bs, k, newCanc, triggered, ansBit, hlen => by
      simp only [List.foldl_cons, reqScanStep, fstWord_pairWord, sndWord_pairWord,
        headBool_singleton, incDyadic_ofDyadicIdx, headBool_drop_eq_getD, tail_drop_eq_drop_succ,
        List.length_cons]
      cases triggered with
      | true =>
          simp only [↓reduceIte]
          have ih := reqScanStep_fold_spec w budLen hist canc bs (k + 1)
            (newCanc ++ [canc.getD k false]) true ansBit (by simp [hlen])
          refine ⟨by rw [ih.1]; congr 1; congr 1; omega; congr 1; omega,
            by rw [ih.2.1]; omega,
            fun i hi => by
              rw [ih.2.2.1 i (by omega), getD_append_singleton]
              simp [hlen, hi],
            fun _ => ⟨(ih.2.2.2.1 rfl).1, fun i hi1 hi2 => by
              by_cases hik : i = k
              · subst hik
                rw [ih.2.2.1 i (by omega), getD_append_singleton]
                simp [hlen]
              · exact (ih.2.2.2.1 rfl).2 i (by omega) (by omega)⟩,
            (fun h _ _ => by cases h),
            (fun h _ => by cases h)⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hck : canc.getD k false with
          | true =>
              simp only [↓reduceIte]
              have ih := reqScanStep_fold_spec w budLen hist canc bs (k + 1)
                (newCanc ++ [true]) false false (by simp [hlen])
              refine ⟨by rw [ih.1]; congr 1; congr 1; omega; congr 1; omega,
                by rw [ih.2.1]; omega,
                fun i hi => by
                  rw [ih.2.2.1 i (by omega), getD_append_singleton]
                  simp [hlen, hi],
                (fun h => by cases h),
                (fun _ _ hnone => by
                  have hsub := ih.2.2.2.2.1 rfl rfl (fun i hi1 hi2 => hnone i (by omega) (by omega))
                  refine ⟨hsub.1, fun i hi1 hi2 => ?_⟩
                  by_cases hik : i = k
                  · subst hik
                    rw [ih.2.2.1 i (by omega), getD_append_singleton, hck]
                    simp [hlen]
                  · exact hsub.2 i (by omega) (by omega)),
                (fun _ hex => by
                  rcases hex with ⟨i, hi1, hi2, hci, hti⟩
                  have hik : i ≠ k := fun heq => by subst heq; rw [hck] at hci; cases hci
                  rcases ih.2.2.2.2.2 rfl ⟨i, by omega, by omega, hci, hti⟩ with
                    ⟨e₀, he1, he2, hce₀, hte₀, hmin, hp3, hnewe₀, hother⟩
                  refine ⟨e₀, by omega, by omega, hce₀, hte₀, fun j hj1 hj2 hcj => ?_,
                    hp3, hnewe₀, fun m hm1 hm2 hme => ?_⟩
                  · by_cases hjk : j = k
                    · subst hjk; rw [hck] at hcj; cases hcj
                    · exact hmin j (by omega) hj2 hcj
                  · by_cases hmk : m = k
                    · subst hmk
                      rw [ih.2.2.1 m (by omega), getD_append_singleton, hck]
                      simp [hlen]
                    · exact hother m (by omega) (by omega) hme)⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hht : histTriggered k w budLen hist with
              | true =>
                  have hht' : headBool (fstWord (histScan (ofDyadicIdx k) w budLen hist)) = true := hht
                  simp only [hht', ↓reduceIte]
                  have ih := reqScanStep_fold_spec w budLen hist canc bs (k + 1)
                    (newCanc ++ [true]) true
                    (headBool (sndWord (histScan (ofDyadicIdx k) w budLen hist)))
                    (by simp [hlen])
                  refine ⟨by rw [ih.1]; congr 1; congr 1; omega; congr 1; omega,
                    by rw [ih.2.1]; omega,
                    fun i hi => by
                      rw [ih.2.2.1 i (by omega), getD_append_singleton]
                      simp [hlen, hi],
                    (fun h => by cases h),
                    (fun _ _ hnone => by
                      have hcontra := hnone k (le_refl k) (by omega) hck
                      rw [hht] at hcontra; cases hcontra),
                    (fun _ _ => by
                      have hsub := ih.2.2.2.1 rfl
                      refine ⟨k, le_refl k, by omega, hck, hht, fun j hj1 hj2 _ => by omega,
                        hsub.1, ?_, fun m hm1 hm2 hmk => hsub.2 m (by omega) (by omega)⟩
                      rw [ih.2.2.1 k (by omega), getD_append_singleton]
                      simp [hlen])⟩
              | false =>
                  have hht' : headBool (fstWord (histScan (ofDyadicIdx k) w budLen hist)) = false := hht
                  simp only [hht', Bool.false_eq_true, ↓reduceIte]
                  have ih := reqScanStep_fold_spec w budLen hist canc bs (k + 1)
                    (newCanc ++ [false]) false false (by simp [hlen])
                  refine ⟨by rw [ih.1]; congr 1; congr 1; omega; congr 1; omega,
                    by rw [ih.2.1]; omega,
                    fun i hi => by
                      rw [ih.2.2.1 i (by omega), getD_append_singleton]
                      simp [hlen, hi],
                    (fun h => by cases h),
                    (fun _ _ hnone => by
                      have hsub := ih.2.2.2.2.1 rfl rfl (fun i hi1 hi2 => hnone i (by omega) (by omega))
                      refine ⟨hsub.1, fun i hi1 hi2 => ?_⟩
                      by_cases hik : i = k
                      · subst hik
                        rw [ih.2.2.1 i (by omega), getD_append_singleton, hck]
                        simp [hlen]
                      · exact hsub.2 i (by omega) (by omega)),
                    (fun _ hex => by
                      rcases hex with ⟨i, hi1, hi2, hci, hti⟩
                      have hik : i ≠ k := fun heq => by subst heq; rw [hht] at hti; cases hti
                      rcases ih.2.2.2.2.2 rfl ⟨i, by omega, by omega, hci, hti⟩ with
                        ⟨e₀, he1, he2, hce₀, hte₀, hmin, hp3, hnewe₀, hother⟩
                      refine ⟨e₀, by omega, by omega, hce₀, hte₀, fun j hj1 hj2 hcj => ?_,
                        hp3, hnewe₀, fun m hm1 hm2 hme => ?_⟩
                      · by_cases hjk : j = k
                        · subst hjk; exact hht
                        · exact hmin j (by omega) hj2 hcj
                      · by_cases hmk : m = k
                        · subst hmk
                          rw [ih.2.2.1 m (by omega), getD_append_singleton, hck]
                          simp [hlen]
                        · exact hother m (by omega) (by omega) hme)⟩

/-- Exact functional specification of `reqScan` assuming `canc.length ≤ w.length`. -/
theorem reqScan_spec (w : Word) (budLen : Nat) (hist canc : Word) (hcLen : canc.length ≤ w.length) :
    let out := reqScan w budLen hist canc
    let newCanc := fstWord out
    let p3 := sndWord out
    newCanc.length = w.length ∧
    (∀ e : Nat, canc.getD e false = true → newCanc.getD e false = true) ∧
    ((∀ i < w.length, canc.getD i false = false → histTriggered i w budLen hist = false) →
      p3 = pairWord [false] [false] ∧
      ∀ e : Nat, newCanc.getD e false = canc.getD e false) ∧
    ((∃ i < w.length, canc.getD i false = false ∧ histTriggered i w budLen hist = true) →
      ∃ e₀ < w.length,
        canc.getD e₀ false = false ∧
        histTriggered e₀ w budLen hist = true ∧
        (∀ j < e₀, canc.getD j false = false → histTriggered j w budLen hist = false) ∧
        p3 = pairWord [true] [headBool (sndWord (histScan (ofDyadicIdx e₀) w budLen hist))] ∧
        newCanc.getD e₀ false = true ∧
        ∀ e : Nat, e ≠ e₀ → newCanc.getD e false = canc.getD e false) := by
  have h := reqScanStep_fold_spec w budLen hist canc w 0 [] false false rfl
  simp only [ofDyadicIdx_zero, List.drop_zero, Nat.zero_add] at h
  have hnewLen : (fstWord (reqScan w budLen hist canc)).length = w.length := h.2.1
  have hOOB : ∀ (l : Word) (e : Nat), l.length ≤ e → l.getD e false = false := by
    intro l e he
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none he]; rfl
  have hNoBranch :
      (∀ i < w.length, canc.getD i false = false → histTriggered i w budLen hist = false) →
      sndWord (reqScan w budLen hist canc) = pairWord [false] [false] ∧
      ∀ e : Nat, (fstWord (reqScan w budLen hist canc)).getD e false = canc.getD e false := by
    intro hnone
    have hsub := h.2.2.2.2.1 trivial trivial (fun i _ hi => hnone i hi)
    refine ⟨hsub.1, fun e => ?_⟩
    by_cases hlt : e < w.length
    · exact hsub.2 e (Nat.zero_le _) hlt
    · rw [hOOB _ e (by omega), hOOB _ e (by omega)]
  have hYesBranch :
      (∃ i < w.length, canc.getD i false = false ∧ histTriggered i w budLen hist = true) →
      ∃ e₀ < w.length,
        canc.getD e₀ false = false ∧
        histTriggered e₀ w budLen hist = true ∧
        (∀ j < e₀, canc.getD j false = false → histTriggered j w budLen hist = false) ∧
        sndWord (reqScan w budLen hist canc) =
          pairWord [true] [headBool (sndWord (histScan (ofDyadicIdx e₀) w budLen hist))] ∧
        (fstWord (reqScan w budLen hist canc)).getD e₀ false = true ∧
        ∀ e : Nat, e ≠ e₀ →
          (fstWord (reqScan w budLen hist canc)).getD e false = canc.getD e false := by
    rintro ⟨i, hi, hci, hti⟩
    rcases h.2.2.2.2.2 trivial ⟨i, Nat.zero_le _, hi, hci, hti⟩ with
      ⟨e₀, _, he2, hce₀, hte₀, hmin, hp3, hnewe₀, hother⟩
    refine ⟨e₀, he2, hce₀, hte₀, fun j hj => hmin j (Nat.zero_le _) hj, hp3, hnewe₀, fun e hne => ?_⟩
    by_cases hlt : e < w.length
    · exact hother e (Nat.zero_le _) hlt hne
    · rw [hOOB _ e (by omega), hOOB _ e (by omega)]
  refine ⟨hnewLen, ?_, hNoBranch, hYesBranch⟩
  intro e hce
  by_cases hex : ∃ i < w.length, canc.getD i false = false ∧ histTriggered i w budLen hist = true
  · rcases hYesBranch hex with ⟨e₀, _, _, _, _, _, hnewe₀, hother⟩
    by_cases heq : e = e₀
    · subst heq; exact hnewe₀
    · rw [hother e heq, hce]
  · push Not at hex
    have hnone : ∀ i < w.length, canc.getD i false = false →
        histTriggered i w budLen hist = false := by
      intro i hi hci
      cases ht : histTriggered i w budLen hist
      · rfl
      · exact False.elim (hex i hi hci ht)
    rw [(hNoBranch hnone).2 e, hce]

/-- Pure one-stage transition advancing `(w, hist, canc)` from stage `s` to stage `s + 1`. -/
def stageStepPure (state : Word) (_b : Bool) : Word :=
  let w := fstWord state
  let rest := sndWord state
  let hist := fstWord rest
  let canc := sndWord rest
  let out := reqScan w (stageBudget w.length) hist canc
  let newCanc := fstWord out
  let ansBit := headBool (sndWord (sndWord out))
  pairWord (incDyadic w) (pairWord (hist ++ [ansBit]) newCanc)

/-- Stage state after processing stages `0, 1, …, s - 1`. -/
def stageState (s : Nat) : Word :=
  (List.replicate s true).foldl stageStepPure (pairWord [] (pairWord [] []))

/-- Word history table of length `s` after processing stages `0, …, s - 1`. -/
def stageHist (s : Nat) : Word :=
  fstWord (sndWord (stageState s))

/-- Cancellation bitmask after processing stages `0, …, s - 1`. -/
def stageCanc (s : Nat) : Word :=
  sndWord (sndWord (stageState s))

/-- The bit assigned to `w = ofDyadicIdx s` during stage `s`. -/
def stageBit (s : Nat) : Bool :=
  headBool (sndWord (sndWord (reqScan (ofDyadicIdx s) (stageBudget (ofDyadicIdx s).length)
    (stageHist s) (stageCanc s))))

/-- Constructive strongly `P`-bi-immune diagonalization language `diagLang ∈ InEXP`. -/
def diagLang (x : Word) : Bool :=
  stageBit (dyadicIdx x)

private theorem foldl_replicate_succ {α β : Type} (f : α → β → α) (b : β) (n : Nat) (init : α) :
    (List.replicate (n + 1) b).foldl f init = f ((List.replicate n b).foldl f init) b := by
  have hrep : List.replicate (n + 1) b = List.replicate n b ++ [b] := by
    rw [← List.replicate_one, ← List.replicate_add]
  rw [hrep, List.foldl_append]
  rfl

/-- Recurrence equations for `stageState`, `stageHist`, and `stageCanc`. -/
theorem stageState_succ (s : Nat) :
    stageState (s + 1) = stageStepPure (stageState s) true := by
  unfold stageState
  exact foldl_replicate_succ stageStepPure true s _

/-- Structural invariants of `stageState s`: current word is `ofDyadicIdx s`, history has length
`s`, and cancellation mask has length at most `(ofDyadicIdx s).length`. -/
theorem stageState_invariants (s : Nat) :
    fstWord (stageState s) = ofDyadicIdx s ∧
    (stageHist s).length = s ∧
    (stageCanc s).length ≤ (ofDyadicIdx s).length := by
  induction s with
  | zero =>
      simp [stageState, stageHist, stageCanc, ofDyadicIdx]
  | succ k ih =>
      rcases ih with ⟨hw, hhist, hcanc⟩
      have hsucc := stageState_succ k
      have hwLen : (ofDyadicIdx k).length ≤ (ofDyadicIdx (k + 1)).length := by
        apply length_le_of_dyadicIdx_le
        simp
      have hreq := reqScan_spec (ofDyadicIdx k) (stageBudget (ofDyadicIdx k).length)
        (stageHist k) (stageCanc k) hcanc
      refine ⟨?_, ?_, ?_⟩
      · rw [hsucc]; simp [stageStepPure, hw]
      · unfold stageHist; rw [hsucc]
        simp only [stageStepPure, fstWord_pairWord, sndWord_pairWord, hw]
        change (stageHist k ++ [_]).length = k + 1
        simp [hhist]
      · unfold stageCanc; rw [hsucc]
        simp only [stageStepPure, sndWord_pairWord, hw]
        have hlenEq : (fstWord (reqScan (ofDyadicIdx k) (stageBudget (ofDyadicIdx k).length)
            (stageHist k) (stageCanc k))).length = (ofDyadicIdx k).length := hreq.1
        change (fstWord (reqScan (ofDyadicIdx k) (stageBudget (ofDyadicIdx k).length)
            (stageHist k) (stageCanc k))).length ≤ (ofDyadicIdx (k + 1)).length
        omega

/-- One-step history update: `stageHist (s + 1) = stageHist s ++ [stageBit s]`. -/
theorem stageHist_succ (s : Nat) :
    stageHist (s + 1) = stageHist s ++ [stageBit s] := by
  have hw := (stageState_invariants s).1
  unfold stageHist stageBit
  rw [stageState_succ s]
  simp only [stageStepPure, fstWord_pairWord, sndWord_pairWord, hw]
  rfl

/-- One-step cancellation update. -/
theorem stageCanc_succ (s : Nat) :
    stageCanc (s + 1) =
      fstWord (reqScan (ofDyadicIdx s) (stageBudget (ofDyadicIdx s).length)
        (stageHist s) (stageCanc s)) := by
  have hw := (stageState_invariants s).1
  unfold stageCanc
  rw [stageState_succ s]
  simp only [stageStepPure, sndWord_pairWord, hw]
  rfl

/-- Every entry `j < s` of `stageHist s` equals `diagLang (ofDyadicIdx j)`. -/
theorem stageHist_getElem (s j : Nat) (hj : j < (stageHist s).length) :
    (stageHist s)[j]'hj = diagLang (ofDyadicIdx j) := by
  induction s with
  | zero =>
      have h0 : (stageHist 0).length = 0 := (stageState_invariants 0).2.1
      omega
  | succ k ih =>
      have hlenK : (stageHist k).length = k := (stageState_invariants k).2.1
      have hlenS : (stageHist (k + 1)).length = k + 1 := (stageState_invariants (k + 1)).2.1
      have hsucc := stageHist_succ k
      have hget : (stageHist (k + 1))[j]'hj = (stageHist k ++ [stageBit k])[j]'(by simpa [hsucc] using hj) := by
        congr 1
      rw [hget]
      by_cases hlt : j < k
      · rw [List.getElem_append_left (by omega)]
        exact ih (by omega)
      · have hjk : j = k := by omega
        subst hjk
        rw [List.getElem_append_right (by omega)]
        simp [hlenK, diagLang]

/-- Cancellation monotonicity: once requirement `e` is cancelled at stage `s₁`, it remains
cancelled at every stage `s₂ ≥ s₁`. -/
theorem stageCanc_mono {s₁ s₂ e : Nat} (hle : s₁ ≤ s₂)
    (hc : (stageCanc s₁).getD e false = true) :
    (stageCanc s₂).getD e false = true := by
  induction s₂ with
  | zero =>
      have h0 : s₁ = 0 := by omega
      subst h0; exact hc
  | succ k ih =>
      by_cases heq : s₁ = k + 1
      · subst heq; exact hc
      · have hprev := ih (by omega)
        rw [stageCanc_succ k]
        exact (reqScan_spec (ofDyadicIdx k) (stageBudget (ofDyadicIdx k).length)
          (stageHist k) (stageCanc k) (stageState_invariants k).2.2).2.1 e hprev

/-- Finite-injury prefix stabilization: for every `k : Nat`, there exists a stage `S₀` after which
the cancellation status of all requirements `i < k` never changes. -/
theorem exists_stage_prefix_stable (k : Nat) :
    ∃ S₀ : Nat, ∀ s : Nat, S₀ ≤ s → ∀ i < k,
      (stageCanc s).getD i false = (stageCanc S₀).getD i false := by
  induction k with
  | zero =>
      exact ⟨0, fun _ _ i hi => by omega⟩
  | succ k ih =>
      rcases ih with ⟨S₁, hS₁⟩
      by_cases hsome : ∃ s : Nat, (stageCanc s).getD k false = true
      · rcases hsome with ⟨sk, hsk⟩
        refine ⟨max S₁ sk, fun s hs i hi => ?_⟩
        by_cases hik : i < k
        · rw [hS₁ s (le_trans (le_max_left _ _) hs) i hik,
              hS₁ (max S₁ sk) (le_max_left _ _) i hik]
        · have heq : i = k := by omega
          subst heq
          rw [stageCanc_mono (le_trans (le_max_right _ _) hs) hsk,
              stageCanc_mono (le_max_right _ _) hsk]
      · push Not at hsome
        refine ⟨S₁, fun s hs i hi => ?_⟩
        by_cases hik : i < k
        · exact hS₁ s hs i hik
        · have heq : i = k := by omega
          subst i
          have hf1 : (stageCanc s).getD k false = false := by
            cases h : (stageCanc s).getD k false
            · rfl
            · exact False.elim (hsome s h)
          have hf2 : (stageCanc S₁).getD k false = false := by
            cases h : (stageCanc S₁).getD k false
            · rfl
            · exact False.elim (hsome S₁ h)
          rw [hf1, hf2]

/-- If requirement `e` is cancelled at some stage, then there exists a first transition stage `s`
where `(stageCanc s).getD e false = false` and `(stageCanc (s + 1)).getD e false = true`. -/
private theorem exists_first_cancel_stage {e s : Nat}
    (hc : (stageCanc s).getD e false = true) :
    ∃ s₀ : Nat, (stageCanc s₀).getD e false = false ∧ (stageCanc (s₀ + 1)).getD e false = true := by
  induction s with
  | zero =>
      simp [stageCanc, stageState] at hc
  | succ k ih =>
      cases hk : (stageCanc k).getD e false with
      | false => exact ⟨k, hk, hc⟩
      | true => exact ih hk

/-- `diagLang` admits no infinite `InP` pair-equivalence relation. -/
theorem diagLang_not_hasInfinitePEquivPairs : ¬ HasInfinitePEquivPairs diagLang := by
  rintro ⟨R, ⟨p, T, _, hrun⟩, hRspec, hRinf⟩
  let e := encodeProg p
  have hrunSimple : ∀ z : Word, ∃ (v : Word) (s : Nat),
      EvalTo (fun _ => false) p [z] v s [] ∧ headBool v = R z := fun z => by
    rcases hrun z with ⟨v, s, _, hev, hhb⟩
    exact ⟨v, s, hev, hhb⟩
  by_cases hCanc : ∃ s : Nat, (stageCanc s).getD e false = true
  · -- Case A: code `e` was cancelled at some transition stage `s₀`.
    rcases hCanc with ⟨s, hs⟩
    rcases exists_first_cancel_stage hs with ⟨s₀, hpreF, hpostT⟩
    let w := ofDyadicIdx s₀
    have hreq := reqScan_spec w (stageBudget w.length) (stageHist s₀) (stageCanc s₀)
      (stageState_invariants s₀).2.2
    rw [stageCanc_succ s₀] at hpostT
    have hex : ∃ i < w.length, (stageCanc s₀).getD i false = false ∧
        histTriggered i w (stageBudget w.length) (stageHist s₀) = true := by
      by_contra hno
      push Not at hno
      have hnone : ∀ i < w.length, (stageCanc s₀).getD i false = false →
          histTriggered i w (stageBudget w.length) (stageHist s₀) = false := by
        intro i hi hci
        cases ht : histTriggered i w (stageBudget w.length) (stageHist s₀)
        · rfl
        · exact False.elim (hno i hi hci ht)
      have heq := (hreq.2.2.1 hnone).2 e
      rw [hpostT, hpreF] at heq
      cases heq
    rcases hreq.2.2.2 hex with ⟨e₀, _, _, hte₀, _, hp3, _, hother⟩
    have hee₀ : e = e₀ := by
      by_contra hne
      have heq := hother e hne
      rw [hpostT, hpreF] at heq
      cases heq
    subst hee₀
    rcases histScan_witness_of_triggered hte₀ with ⟨j, hj, hacc, hscanEq⟩
    have hbit : diagLang w = !((stageHist s₀)[j]'hj) := by
      unfold diagLang stageBit
      simp only [w, dyadicIdx_ofDyadicIdx]
      rw [hp3, hscanEq]
      simp
    rw [stageHist_getElem s₀ j hj] at hbit
    let u := ofDyadicIdx j
    rcases hacc with h1 | h2
    · have hR1 : R (pairWord u w) = true := simAccepts_sound_of_total hrunSimple h1
      have hEq := (hRspec u w hR1).2
      dsimp only [u] at hEq
      rw [hbit] at hEq
      cases hdu : diagLang (ofDyadicIdx j) <;> simp [hdu] at hEq
    · have hR2 : R (pairWord w u) = true := simAccepts_sound_of_total hrunSimple h2
      have hEq := (hRspec w u hR2).2
      dsimp only [u] at hEq
      rw [hbit] at hEq
      cases hdu : diagLang (ofDyadicIdx j) <;> simp [hdu] at hEq
  · -- Case B: code `e` was never cancelled; force cancellation at a large witness pair.
    push Not at hCanc
    rcases exists_stage_prefix_stable e with ⟨S₀, hS₀⟩
    rcases exp_dominates_poly T with ⟨N_T, hNT⟩
    let N := max (e + 1) (max N_T ((ofDyadicIdx S₀).length + 1))
    rcases hRinf N with ⟨x, y, hNxy, hRxy⟩
    have hne : x ≠ y := (hRspec x y hRxy).1
    have hidxNe : dyadicIdx x ≠ dyadicIdx y := fun h => hne (dyadicIdx_inj h)
    -- Order `(x, y)` as `(u, w)` with `dyadicIdx u < dyadicIdx w`.
    have hordered : ∃ u w : Word,
        dyadicIdx u < dyadicIdx w ∧
        N ≤ w.length ∧
        (R (pairWord u w) = true ∨ R (pairWord w u) = true) := by
      rcases Nat.lt_or_gt_of_ne hidxNe with hlt | hgt
      · have hle : x.length ≤ y.length := length_le_of_dyadicIdx_le (le_of_lt hlt)
        exact ⟨x, y, hlt, by omega, Or.inl hRxy⟩
      · have hle : y.length ≤ x.length := length_le_of_dyadicIdx_le (le_of_lt hgt)
        exact ⟨y, x, hgt, by omega, Or.inr hRxy⟩
    rcases hordered with ⟨u, w, huw, hNw, hRor⟩
    let s := dyadicIdx w
    let j := dyadicIdx u
    have hjs : j < s := huw
    have hulen : u.length ≤ w.length := length_le_of_dyadicIdx_le (le_of_lt huw)
    have hS₀lt : S₀ < s := by
      have hlenLt : (ofDyadicIdx S₀).length < w.length := by dsimp [N] at hNw; omega
      have hlt := dyadicIdx_lt_of_length_lt hlenLt
      simpa [s] using hlt
    have heLt : e < w.length := by dsimp [N] at hNw; omega
    have h3mGe : N_T ≤ 3 * w.length + 1 := by dsimp [N] at hNw; omega
    have hdom : T.eval (3 * w.length + 1) < stageBudget w.length := hNT _ h3mGe
    have hAcc : simAccepts e (pairWord u w) (stageBudget w.length) = true ∨
        simAccepts e (pairWord w u) (stageBudget w.length) = true := by
      rcases hRor with hR1 | hR2
      · left
        rcases hrun (pairWord u w) with ⟨v, st, hst, hev, hhb⟩
        have hplen : (pairWord u w).length ≤ 3 * w.length + 1 := by simp; omega
        have hstLe : st ≤ stageBudget w.length :=
          le_trans hst (le_trans (T.mono hplen) (le_of_lt hdom))
        exact simAccepts_eq_true_of_eval hstLe hev (hhb.trans hR1)
      · right
        rcases hrun (pairWord w u) with ⟨v, st, hst, hev, hhb⟩
        have hplen : (pairWord w u).length ≤ 3 * w.length + 1 := by simp; omega
        have hstLe : st ≤ stageBudget w.length :=
          le_trans hst (le_trans (T.mono hplen) (le_of_lt hdom))
        exact simAccepts_eq_true_of_eval hstLe hev (hhb.trans hR2)
    have htrigE : histTriggered e w (stageBudget w.length) (stageHist s) = true := by
      rw [histTriggered_eq_true_iff]
      refine ⟨j, by rw [(stageState_invariants s).2.1]; exact hjs, ?_⟩
      simpa [j] using hAcc
    have hcEfalse : (stageCanc s).getD e false = false := by
      cases h : (stageCanc s).getD e false
      · rfl
      · exact False.elim (hCanc s h)
    have hwEq : ofDyadicIdx s = w := ofDyadicIdx_dyadicIdx w
    have hreq := reqScan_spec w (stageBudget w.length) (stageHist s) (stageCanc s)
      (by simpa [hwEq] using (stageState_invariants s).2.2)
    rcases hreq.2.2.2 ⟨e, heLt, hcEfalse, htrigE⟩ with
      ⟨e₀, _, hce₀, _, hmin, _, hnewe₀, _⟩
    have hnotLt : ¬ e₀ < e := by
      intro hlt
      have hpost : (stageCanc (s + 1)).getD e₀ false = true := by
        rw [stageCanc_succ s, hwEq]; exact hnewe₀
      have hstab1 := hS₀ s (by omega) e₀ hlt
      have hstab2 := hS₀ (s + 1) (by omega) e₀ hlt
      rw [hstab1] at hce₀
      rw [hstab2] at hpost
      rw [hce₀] at hpost; cases hpost
    have hnotGt : ¬ e < e₀ := by
      intro hgt
      have hcontra := hmin e hgt hcEfalse
      rw [htrigE] at hcontra; cases hcontra
    have hee₀ : e₀ = e := by omega
    subst e₀
    have hpost : (stageCanc (s + 1)).getD e false = true := by
      rw [stageCanc_succ s, hwEq]; exact hnewe₀
    exact hCanc (s + 1) hpost

/-- `diagLang` is strongly `P`-bi-immune. -/
theorem diagLang_strongly_p_bi_immune : IsStronglyPBiImmune diagLang :=
  (not_hasInfinitePEquivPairs_iff_isStronglyPBiImmune diagLang).mpr
    diagLang_not_hasInfinitePEquivPairs

/-! ## Section 3: Explicit `HZProg` Realization of `diagLang` in `InEXP` -/

/-- Oracle-free `HZProg` computing `List.replicate (2 ^ (3 * w.length + 1)) true` from `w` at
environment index `0`. -/
def pow8BudProg : HZProg :=
  .loopBits (.var 0) (.const [true, true])
    (.letE (.binary .appendW (.var 1) (.var 1))
      (.letE (.binary .appendW (.var 0) (.var 0))
        (.binary .appendW (.var 0) (.var 0))))

/-- `pow8BudProg` is oracle-free. -/
theorem pow8BudProg_oracleFree : OracleFree pow8BudProg := by
  simp [pow8BudProg, OracleFree]

private theorem replicate_append_self (n : Nat) (b : Bool) :
    List.replicate n b ++ List.replicate n b = List.replicate (2 * n) b := by
  rw [← List.replicate_add]
  congr 1; omega

/-- Evaluation and step bound for `pow8BudProg` on `[w] ++ rest`. -/
theorem eval_pow8BudProg (w : Word) (rest : List Word) :
    ∃ s ≤ (w.length + 1) * (32 * stageBudget w.length + 20) + 10,
      EvalTo (fun _ => false) pow8BudProg (w :: rest)
        (List.replicate (stageBudget w.length) true) s [] := by
  let f : Word → Bool → Word := fun acc _ =>
    let b2 := acc ++ acc
    let b4 := b2 ++ b2
    b4 ++ b4
  have hfold : ∀ (ws : Word) (k : Nat),
      ws.foldl f (List.replicate (2 ^ (3 * k + 1)) true) =
        List.replicate (2 ^ (3 * (k + ws.length) + 1)) true := by
    intro ws
    induction ws with
    | nil => intro k; simp
    | cons _ bs ih =>
        intro k
        simp only [List.foldl_cons, f, replicate_append_self, List.length_cons]
        have hpow : 2 * (2 * (2 * 2 ^ (3 * k + 1))) = 2 ^ (3 * (k + 1) + 1) := by
          have h1 : 3 * (k + 1) + 1 = (3 * k + 1) + 3 := by omega
          have h2 : (2 : Nat) ^ 3 = 8 := by decide
          rw [h1, Nat.pow_add 2 (3 * k + 1) 3, h2]; omega
        rw [hpow, ih (k + 1)]
        congr 2; omega
  let B := 32 * stageBudget w.length + 20
  have hloop := evalLoop_spec_indexed (O := fun _ => false)
    (step := .letE (.binary .appendW (.var 1) (.var 1))
      (.letE (.binary .appendW (.var 0) (.var 0))
        (.binary .appendW (.var 0) (.var 0))))
    (env := w :: rest)
    (Inv := fun k acc => acc = List.replicate (2 ^ (3 * k + 1)) true)
    (f := f) (B := B) (n := w.length)
    (fun k b acc hk hinv => by
      subst hinv
      set L := 2 ^ (3 * k + 1)
      have hLle : 8 * L ≤ stageBudget w.length := by
        unfold stageBudget
        have h3 : 3 * k + 4 ≤ 3 * w.length + 1 := by omega
        have hpow : 2 ^ (3 * k + 4) ≤ 2 ^ (3 * w.length + 1) := Nat.pow_le_pow_right (by omega) h3
        have h8 : 8 * L = 2 ^ (3 * k + 4) := by
          have h2 : (2 : Nat) ^ 3 = 8 := by decide
          dsimp [L]; rw [show 3 * k + 4 = (3 * k + 1) + 3 by omega, Nat.pow_add 2 (3 * k + 1) 3, h2]
          omega
        omega
      let env0 := [b] :: List.replicate L true :: w :: rest
      let b2 := List.replicate L true ++ List.replicate L true
      let b4 := b2 ++ b2
      have h1 := EvalTo.binary (op := .appendW)
        (evalVar0 (env := env0) (idx := 1) (v := List.replicate L true))
        (evalVar0 (env := env0) (idx := 1) (v := List.replicate L true))
      have h2 := EvalTo.binary (op := .appendW)
        (evalVar0 (env := b2 :: env0) (idx := 0) (v := b2))
        (evalVar0 (env := b2 :: env0) (idx := 0) (v := b2))
      have h3 := EvalTo.binary (op := .appendW)
        (evalVar0 (env := b4 :: b2 :: env0) (idx := 0) (v := b4))
        (evalVar0 (env := b4 :: b2 :: env0) (idx := 0) (v := b4))
      have htot := EvalTo.letE h1 (EvalTo.letE h2 h3)
      refine ⟨_, ?_, by simpa only [f, b2, b4, evalBinOp, List.append_nil] using htot, ?_⟩
      · simp only [binOpCost, List.length_append, List.length_replicate, B]
        omega
      · dsimp only [f, b2, b4]
        simp only [replicate_append_self]
        congr 1
        dsimp only [L]
        have h2 : (2 : Nat) ^ 3 = 8 := by decide
        rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by omega, Nat.pow_add 2 (3 * k + 1) 3, h2]
        omega)
    w 0 [true, true] (by omega) rfl
  rcases hloop with ⟨sLoop, hsLoop, hloopEv, _⟩
  have hfoldW := hfold w 0
  simp only [Nat.zero_add] at hfoldW
  have hrep2 : List.replicate (2 ^ (3 * 0 + 1)) true = [true, true] := rfl
  rw [hrep2] at hfoldW
  rw [hfoldW] at hloopEv
  have htop := EvalTo.loopBits (EvalTo.var (fun _ => false) (w :: rest) 0)
    (EvalTo.const (fun _ => false) (w :: rest) [true, true]) hloopEv
  refine ⟨1 + ([true, true].length + 1) + sLoop + 1, ?_,
    by simpa only [pow8BudProg, stageBudget, List.append_nil] using htop⟩
  simp only [List.length_cons, List.length_nil, B] at hsLoop ⊢
  have : w.length * (32 * stageBudget w.length + 20) ≤
      (w.length + 1) * (32 * stageBudget w.length + 20) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

/-- Oracle-free `HZProg` computing `List.replicate (2 ^ (x.length + 1)) true` from `x` at index `0`. -/
def pow2IterProg : HZProg :=
  .loopBits (.unary (.consBit true) (.var 0)) (.const [true])
    (.binary .appendW (.var 1) (.var 1))

/-- `pow2IterProg` is oracle-free. -/
theorem pow2IterProg_oracleFree : OracleFree pow2IterProg := by
  simp [pow2IterProg, OracleFree]

/-- Evaluation and step bound for `pow2IterProg` on `[x] ++ rest`. -/
theorem eval_pow2IterProg (x : Word) (rest : List Word) :
    ∃ s ≤ (x.length + 1) * (2 * 2 ^ (x.length + 1) + 10) + 10,
      EvalTo (fun _ => false) pow2IterProg (x :: rest)
        (List.replicate (2 ^ (x.length + 1)) true) s [] := by
  let f : Word → Bool → Word := fun acc _ => acc ++ acc
  have hfold : ∀ (ws : Word) (k : Nat),
      ws.foldl f (List.replicate (2 ^ k) true) = List.replicate (2 ^ (k + ws.length)) true := by
    intro ws
    induction ws with
    | nil => intro k; simp
    | cons _ bs ih =>
        intro k
        simp only [List.foldl_cons, f, replicate_append_self, List.length_cons]
        have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        rw [hpow, ih (k + 1)]
        congr 2; omega
  let B := 2 * 2 ^ (x.length + 1) + 10
  have hloop := evalLoop_spec_indexed (O := fun _ => false)
    (step := .binary .appendW (.var 1) (.var 1))
    (env := x :: rest)
    (Inv := fun k acc => acc = List.replicate (2 ^ k) true)
    (f := f) (B := B) (n := x.length + 1)
    (fun k b acc hk hinv => by
      subst hinv
      have hpow : 2 ^ k ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      let env0 := [b] :: List.replicate (2 ^ k) true :: x :: rest
      have h1 := EvalTo.binary (op := .appendW)
        (evalVar0 (env := env0) (idx := 1) (v := List.replicate (2 ^ k) true))
        (evalVar0 (env := env0) (idx := 1) (v := List.replicate (2 ^ k) true))
      refine ⟨_, ?_, by simpa only [f, evalBinOp, List.append_nil] using h1, ?_⟩
      · simp only [binOpCost, List.length_replicate, B]; omega
      · dsimp only [f]; rw [replicate_append_self]; congr 1; rw [Nat.pow_succ]; omega)
    (true :: x) 0 [true] (by simp) rfl
  rcases hloop with ⟨sLoop, hsLoop, hloopEv, _⟩
  have hfoldX := hfold (true :: x) 0
  simp only [Nat.zero_add, List.length_cons, Nat.pow_zero, List.replicate_one] at hfoldX
  rw [hfoldX] at hloopEv
  have hcons := EvalTo.unary (op := .consBit true) (EvalTo.var (fun _ => false) (x :: rest) 0)
  have htop := EvalTo.loopBits hcons (EvalTo.const (fun _ => false) (x :: rest) [true]) hloopEv
  refine ⟨_, ?_, by simpa only [pow2IterProg, evalUnaryOp, List.append_nil] using htop⟩
  simp only [unaryOpCost, List.length_cons, List.length_nil, B] at hsLoop ⊢
  omega

/-- Oracle-free `HZProg` computing `histScan eWord w budW.length hist` in environment
`eWord :: budW :: w :: hist :: rest`. -/
def histScanProg : HZProg :=
  .unary .sndW
    (.loopBits (.var 3)
      (.binary .pairW (.const []) (.binary .pairW (.const [false]) (.const [false])))
      (.letE (.unary .fstW (.var 1))
        (.letE (.unary .sndW (.var 2))
          (.ite (.unary .fstW (.var 0))
            (.binary .pairW (.unary .incDyadic (.var 1))
              (.binary .pairW (.const [true]) (.unary .sndW (.var 0))))
            (.ite (.unary .tailW (.simProg (.var 4) (.binary .pairW (.var 1) (.var 6)) (.var 5)))
              (.binary .pairW (.unary .incDyadic (.var 1))
                (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
              (.ite (.unary .tailW (.simProg (.var 4) (.binary .pairW (.var 6) (.var 1)) (.var 5)))
                (.binary .pairW (.unary .incDyadic (.var 1))
                  (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
                (.binary .pairW (.unary .incDyadic (.var 1))
                  (.binary .pairW (.const [false]) (.const [false])))))))))

/-- `histScanProg` is oracle-free. -/
theorem histScanProg_oracleFree : OracleFree histScanProg := by
  simp [histScanProg, OracleFree]

private theorem headBool_tail_simProg (eWord z budW : Word) :
    headBool
      (evalUnaryOp .tailW
        (match evalHZ (fun _ => false) (decodeProg (dyadicIdx eWord)) [z] budW.length with
         | none => []
         | some (vr, _, _) => true :: vr)) =
    simAccepts (dyadicIdx eWord) z budW.length := by
  unfold simAccepts
  cases evalHZ (fun _ => false) (decodeProg (dyadicIdx eWord)) [z] budW.length with
  | none => rfl
  | some r => rcases r with ⟨vr, _, _⟩; rfl

/-- Evaluation and step bound for `histScanProg` on `eWord :: budW :: w :: hist :: rest` when
`hist.length ≤ dyadicIdx w`. -/
theorem eval_histScanProg (eWord budW w hist : Word) (rest : List Word)
    (hHistLe : hist.length ≤ dyadicIdx w) :
    ∃ s ≤ hist.length * (4 * budW.length + 40 * w.length + 120) + 2 * w.length + 60,
      EvalTo (fun _ => false) histScanProg (eWord :: budW :: w :: hist :: rest)
        (histScan eWord w budW.length hist) s [] := by
  let env := eWord :: budW :: w :: hist :: rest
  let B := 4 * budW.length + 40 * w.length + 120
  let stepP : HZProg :=
    .letE (.unary .fstW (.var 1))
      (.letE (.unary .sndW (.var 2))
        (.ite (.unary .fstW (.var 0))
          (.binary .pairW (.unary .incDyadic (.var 1))
            (.binary .pairW (.const [true]) (.unary .sndW (.var 0))))
          (.ite (.unary .tailW (.simProg (.var 4) (.binary .pairW (.var 1) (.var 6)) (.var 5)))
            (.binary .pairW (.unary .incDyadic (.var 1))
              (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
            (.ite (.unary .tailW (.simProg (.var 4) (.binary .pairW (.var 6) (.var 1)) (.var 5)))
              (.binary .pairW (.unary .incDyadic (.var 1))
                (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
              (.binary .pairW (.unary .incDyadic (.var 1))
                (.binary .pairW (.const [false]) (.const [false])))))))
  have hloop := evalLoop_spec_indexed (O := fun _ => false)
    (step := stepP) (env := env)
    (Inv := fun k acc => ∃ found outBit : Bool,
      acc = pairWord (ofDyadicIdx k) (pairWord [found] [outBit]))
    (f := histScanStep eWord w budW.length) (B := B) (n := hist.length)
    (fun k b acc hk hinv => by
      rcases hinv with ⟨found, outBit, rfl⟩
      let u := ofDyadicIdx k
      let r := pairWord [found] [outBit]
      have huLen : u.length ≤ w.length := by
        apply length_le_of_dyadicIdx_le
        simp only [u, dyadicIdx_ofDyadicIdx]; omega
      have hincLen : (incDyadic u).length ≤ w.length + 1 :=
        le_trans (incDyadic_length_le u) (by omega)
      have hrLen : r.length = 4 := by simp [r]
      have haccLen : (pairWord u r).length = 2 * u.length + 5 := by simp [r]
      let env0 := [b] :: pairWord u r :: env
      let env1 := u :: env0
      let env2 := r :: env1
      have hU : EvalTo (fun _ => false) (.unary .fstW (.var 1)) env0 u
          (1 + (pairWord u r).length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost] using
          EvalTo.unary (op := .fstW) (evalVar0 (env := env0) (idx := 1) (v := pairWord u r))
      have hR : EvalTo (fun _ => false) (.unary .sndW (.var 2)) env1 r
          (1 + (pairWord u r).length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost] using
          EvalTo.unary (op := .sndW) (evalVar0 (env := env1) (idx := 2) (v := pairWord u r))
      have hFnd : EvalTo (fun _ => false) (.unary .fstW (.var 0)) env2 [found]
          (1 + r.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, r] using
          EvalTo.unary (op := .fstW) (evalVar0 (env := env2) (idx := 0) (v := r))
      have hIncU : EvalTo (fun _ => false) (.unary .incDyadic (.var 1)) env2 (incDyadic u)
          (1 + u.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost] using
          EvalTo.unary (op := .incDyadic) (evalVar0 (env := env2) (idx := 1) (v := u))
      have hNotB : EvalTo (fun _ => false) (.unary .notBit (.var 2)) env2 [!b]
          (1 + 0 + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost] using
          EvalTo.unary (op := .notBit) (evalVar0 (env := env2) (idx := 2) (v := [b]))
      have hTrueNotB := EvalTo.binary (op := .pairW)
        (EvalTo.const (fun _ => false) env2 [true]) hNotB
      have hHitOut := EvalTo.binary (op := .pairW) hIncU hTrueNotB
      have hMissOut := EvalTo.binary (op := .pairW) hIncU
        (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env2 [false])
          (EvalTo.const (fun _ => false) env2 [false]))
      cases found with
      | true =>
          have hSndR : EvalTo (fun _ => false) (.unary .sndW (.var 0)) env2 [outBit]
              (1 + r.length + 1) [] := by
            simpa [evalUnaryOp, unaryOpCost, r] using
              EvalTo.unary (op := .sndW) (evalVar0 (env := env2) (idx := 0) (v := r))
          have hThen := EvalTo.binary (op := .pairW) hIncU
            (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env2 [true]) hSndR)
          have hIte := EvalTo.ite_true
            (f := .ite (.unary .tailW (.simProg (.var 4) (.binary .pairW (.var 1) (.var 6)) (.var 5)))
              (.binary .pairW (.unary .incDyadic (.var 1))
                (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
              (.ite (.unary .tailW (.simProg (.var 4) (.binary .pairW (.var 6) (.var 1)) (.var 5)))
                (.binary .pairW (.unary .incDyadic (.var 1))
                  (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
                (.binary .pairW (.unary .incDyadic (.var 1))
                  (.binary .pairW (.const [false]) (.const [false])))))
            hFnd rfl hThen
          have hTot := EvalTo.letE hU (EvalTo.letE hR hIte)
          have hEq : histScanStep eWord w budW.length (pairWord u r) b =
              pairWord (incDyadic u) (pairWord [true] [outBit]) := by
            simp [histScanStep, r]
          rw [hEq]
          refine ⟨_, ?_, by simpa only [stepP, evalBinOp, List.append_nil] using hTot,
            ⟨true, outBit, by simp [u]⟩⟩
          simp only [binOpCost, pairWord_length, List.length_singleton, haccLen, hrLen, B]
          omega
      | false =>
          have hPair1 := EvalTo.binary (op := .pairW)
            (evalVar0 (env := env2) (idx := 1) (v := u))
            (evalVar0 (env := env2) (idx := 6) (v := w))
          have hSim1 := EvalTo.unary (op := .tailW)
            (EvalTo.simProg (evalVar0 (env := env2) (idx := 4) (v := eWord)) hPair1
              (evalVar0 (env := env2) (idx := 5) (v := budW)))
          have hSim1Head :
              headBool (evalUnaryOp .tailW
                (match evalHZ (fun _ => false) (decodeProg (dyadicIdx eWord))
                    [evalBinOp .pairW u w] budW.length with
                 | none => []
                 | some (vr, _, _) => true :: vr)) =
              simAccepts (dyadicIdx eWord) (pairWord u w) budW.length :=
            headBool_tail_simProg eWord (pairWord u w) budW
          cases hs1 : simAccepts (dyadicIdx eWord) (pairWord u w) budW.length with
          | true =>
              have hIte1 := EvalTo.ite_true
                (f := .ite (.unary .tailW (.simProg (.var 4) (.binary .pairW (.var 6) (.var 1)) (.var 5)))
                  (.binary .pairW (.unary .incDyadic (.var 1))
                    (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
                  (.binary .pairW (.unary .incDyadic (.var 1))
                    (.binary .pairW (.const [false]) (.const [false]))))
                hSim1 (hSim1Head.trans hs1) hHitOut
              have hIte0 := EvalTo.ite_false
                (t := .binary .pairW (.unary .incDyadic (.var 1))
                  (.binary .pairW (.const [true]) (.unary .sndW (.var 0))))
                hFnd rfl hIte1
              have hTot := EvalTo.letE hU (EvalTo.letE hR hIte0)
              have hEq : histScanStep eWord w budW.length (pairWord u r) b =
                  pairWord (incDyadic u) (pairWord [true] [!b]) := by
                simp [histScanStep, r, hs1]
              rw [hEq]
              refine ⟨_, ?_, by simpa only [stepP, evalBinOp, List.append_nil] using hTot,
                ⟨true, !b, by simp [u]⟩⟩
              simp only [binOpCost, unaryOpCost, pairWord_length,
                List.length_singleton, haccLen, hrLen, B]
              omega
          | false =>
              have hPair2 := EvalTo.binary (op := .pairW)
                (evalVar0 (env := env2) (idx := 6) (v := w))
                (evalVar0 (env := env2) (idx := 1) (v := u))
              have hSim2 := EvalTo.unary (op := .tailW)
                (EvalTo.simProg (evalVar0 (env := env2) (idx := 4) (v := eWord)) hPair2
                  (evalVar0 (env := env2) (idx := 5) (v := budW)))
              have hSim2Head :
                  headBool (evalUnaryOp .tailW
                    (match evalHZ (fun _ => false) (decodeProg (dyadicIdx eWord))
                        [evalBinOp .pairW w u] budW.length with
                     | none => []
                     | some (vr, _, _) => true :: vr)) =
                  simAccepts (dyadicIdx eWord) (pairWord w u) budW.length :=
                headBool_tail_simProg eWord (pairWord w u) budW
              cases hs2 : simAccepts (dyadicIdx eWord) (pairWord w u) budW.length with
              | true =>
                  have hIte2 := EvalTo.ite_true
                    (f := .binary .pairW (.unary .incDyadic (.var 1))
                      (.binary .pairW (.const [false]) (.const [false])))
                    hSim2 (hSim2Head.trans hs2) hHitOut
                  have hIte1 := EvalTo.ite_false
                    (t := .binary .pairW (.unary .incDyadic (.var 1))
                      (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
                    hSim1 (hSim1Head.trans hs1) hIte2
                  have hIte0 := EvalTo.ite_false
                    (t := .binary .pairW (.unary .incDyadic (.var 1))
                      (.binary .pairW (.const [true]) (.unary .sndW (.var 0))))
                    hFnd rfl hIte1
                  have hTot := EvalTo.letE hU (EvalTo.letE hR hIte0)
                  have hEq : histScanStep eWord w budW.length (pairWord u r) b =
                      pairWord (incDyadic u) (pairWord [true] [!b]) := by
                    simp [histScanStep, r, hs1, hs2]
                  rw [hEq]
                  refine ⟨_, ?_, by simpa only [stepP, evalBinOp, List.append_nil] using hTot,
                    ⟨true, !b, by simp [u]⟩⟩
                  simp only [binOpCost, unaryOpCost, pairWord_length,
                    List.length_singleton, haccLen, hrLen, B]
                  omega
              | false =>
                  have hIte2 := EvalTo.ite_false
                    (t := .binary .pairW (.unary .incDyadic (.var 1))
                      (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
                    hSim2 (hSim2Head.trans hs2) hMissOut
                  have hIte1 := EvalTo.ite_false
                    (t := .binary .pairW (.unary .incDyadic (.var 1))
                      (.binary .pairW (.const [true]) (.unary .notBit (.var 2))))
                    hSim1 (hSim1Head.trans hs1) hIte2
                  have hIte0 := EvalTo.ite_false
                    (t := .binary .pairW (.unary .incDyadic (.var 1))
                      (.binary .pairW (.const [true]) (.unary .sndW (.var 0))))
                    hFnd rfl hIte1
                  have hTot := EvalTo.letE hU (EvalTo.letE hR hIte0)
                  have hEq : histScanStep eWord w budW.length (pairWord u r) b =
                      pairWord (incDyadic u) (pairWord [false] [false]) := by
                    simp [histScanStep, r, hs1, hs2]
                  rw [hEq]
                  refine ⟨_, ?_, by simpa only [stepP, evalBinOp, List.append_nil] using hTot,
                    ⟨false, false, by simp [u]⟩⟩
                  simp only [binOpCost, unaryOpCost, pairWord_length,
                    List.length_singleton, haccLen, hrLen, B]
                  omega)
    hist 0 (pairWord [] (pairWord [false] [false])) (by omega)
    ⟨false, false, by simp [ofDyadicIdx_zero]⟩
  rcases hloop with ⟨sLoop, hsLoop, hloopEv, ⟨fFin, oFin, hFinEq⟩⟩
  have hInit := EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env [])
    (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env [false])
      (EvalTo.const (fun _ => false) env [false]))
  have hLoopTop := EvalTo.loopBits (evalVar0 (env := env) (idx := 3) (v := hist)) hInit hloopEv
  have hTop := EvalTo.unary (op := .sndW) hLoopTop
  have hFinLen : (hist.foldl (histScanStep eWord w budW.length)
      (pairWord [] (pairWord [false] [false]))).length ≤ 2 * w.length + 5 := by
    rw [hFinEq]
    have hL : (ofDyadicIdx hist.length).length ≤ w.length := by
      apply length_le_of_dyadicIdx_le
      simp only [dyadicIdx_ofDyadicIdx]; omega
    simp; omega
  refine ⟨_, ?_, by simpa only [histScanProg, histScan, evalUnaryOp, evalBinOp,
    List.append_nil] using hTop⟩
  simp only [unaryOpCost, binOpCost, pairWord_length, List.length_nil,
    List.length_singleton, B] at hsLoop ⊢
  omega

/-- Oracle-free `HZProg` computing `reqScan w budW.length hist canc` in environment
`budW :: w :: hist :: canc :: rest`. -/
def reqScanProg : HZProg :=
  .unary .sndW
    (.loopBits (.var 1)
      (.binary .pairW
        (.binary .pairW (.const []) (.var 3))
        (.binary .pairW (.const []) (.binary .pairW (.const [false]) (.const [false]))))
      (.letE (.unary .fstW (.var 1))
        (.letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.letE (.unary .sndW (.var 4))
              (.letE (.unary .fstW (.var 0))
                (.letE (.unary .sndW (.var 1))
                  (.letE (.binary .pairW (.unary .incDyadic (.var 4)) (.unary .tailW (.var 3)))
                    (.ite (.unary .fstW (.var 1))
                      (.binary .pairW (.var 0)
                        (.binary .pairW
                          (.binary .appendW (.var 2) (.ite (.var 4) (.const [true]) (.const [false])))
                          (.binary .pairW (.const [true]) (.unary .sndW (.var 1)))))
                      (.ite (.var 4)
                        (.binary .pairW (.var 0)
                          (.binary .pairW
                            (.binary .appendW (.var 2) (.const [true]))
                            (.binary .pairW (.const [false]) (.const [false]))))
                        (.letE
                          (.letE (.var 11)
                            (.letE (.var 11)
                              (.letE (.var 11)
                                (.letE (.var 8) histScanProg))))
                          (.ite (.unary .fstW (.var 0))
                            (.binary .pairW (.var 1)
                              (.binary .pairW
                                (.binary .appendW (.var 3) (.const [true]))
                                (.binary .pairW (.const [true]) (.unary .sndW (.var 0)))))
                            (.binary .pairW (.var 1)
                              (.binary .pairW
                                (.binary .appendW (.var 3) (.const [false]))
                                (.binary .pairW (.const [false]) (.const [false]))))))))))))))))

/-- `reqScanProg` is oracle-free. -/
theorem reqScanProg_oracleFree : OracleFree reqScanProg := by
  simp [reqScanProg, histScanProg_oracleFree, OracleFree]

/-- Evaluation and step bound for `reqScanProg` on `budW :: w :: hist :: canc :: rest` when
`hist.length ≤ dyadicIdx w` and `canc.length ≤ w.length`. -/
theorem eval_reqScanProg (budW w hist canc : Word) (rest : List Word)
    (hHistLe : hist.length ≤ dyadicIdx w) (hCancLe : canc.length ≤ w.length) :
    ∃ s ≤ w.length * (hist.length * (4 * budW.length + 40 * w.length + 120) +
            60 * w.length + 250) + 40 * w.length + 120,
      EvalTo (fun _ => false) reqScanProg (budW :: w :: hist :: canc :: rest)
        (reqScan w budW.length hist canc) s [] := by
  let env := budW :: w :: hist :: canc :: rest
  let B := hist.length * (4 * budW.length + 40 * w.length + 120) + 60 * w.length + 250
  let stepP : HZProg :=
    .letE (.unary .fstW (.var 1))
      (.letE (.unary .fstW (.var 0))
        (.letE (.unary .sndW (.var 1))
          (.letE (.unary .sndW (.var 4))
            (.letE (.unary .fstW (.var 0))
              (.letE (.unary .sndW (.var 1))
                (.letE (.binary .pairW (.unary .incDyadic (.var 4)) (.unary .tailW (.var 3)))
                  (.ite (.unary .fstW (.var 1))
                    (.binary .pairW (.var 0)
                      (.binary .pairW
                        (.binary .appendW (.var 2) (.ite (.var 4) (.const [true]) (.const [false])))
                        (.binary .pairW (.const [true]) (.unary .sndW (.var 1)))))
                    (.ite (.var 4)
                      (.binary .pairW (.var 0)
                        (.binary .pairW
                          (.binary .appendW (.var 2) (.const [true]))
                          (.binary .pairW (.const [false]) (.const [false]))))
                      (.letE
                        (.letE (.var 11)
                          (.letE (.var 11)
                            (.letE (.var 11)
                              (.letE (.var 8) histScanProg))))
                        (.ite (.unary .fstW (.var 0))
                          (.binary .pairW (.var 1)
                            (.binary .pairW
                              (.binary .appendW (.var 3) (.const [true]))
                              (.binary .pairW (.const [true]) (.unary .sndW (.var 0)))))
                          (.binary .pairW (.var 1)
                            (.binary .pairW
                              (.binary .appendW (.var 3) (.const [false]))
                              (.binary .pairW (.const [false]) (.const [false]))))))))))))))
  have hloop := evalLoop_spec_indexed (O := fun _ => false)
    (step := stepP) (env := env)
    (Inv := fun k acc => ∃ (newCanc : Word) (trig ansBit : Bool),
      newCanc.length = k ∧
      acc = pairWord (pairWord (ofDyadicIdx k) (canc.drop k))
        (pairWord newCanc (pairWord [trig] [ansBit])))
    (f := reqScanStep w budW.length hist) (B := B) (n := w.length)
    (fun k b acc hk hinv => by
      rcases hinv with ⟨newCanc, trig, ansBit, hncLen, rfl⟩
      let eW := ofDyadicIdx k
      let remC := canc.drop k
      let p1 := pairWord eW remC
      let p3 := pairWord [trig] [ansBit]
      let p2 := pairWord newCanc p3
      let accW := pairWord p1 p2
      have heLen : eW.length ≤ w.length := by
        have := ofDyadicIdx_length_le k; dsimp only [eW]; omega
      have hincLen : (incDyadic eW).length ≤ w.length + 1 :=
        le_trans (incDyadic_length_le eW) (by omega)
      have hremLen : remC.length ≤ w.length := by simp only [remC, List.length_drop]; omega
      have hremTailLen : remC.tail.length ≤ w.length := by
        cases hrc : remC with
        | nil => simp
        | cons _ _ => rw [hrc] at hremLen; simp at hremLen ⊢; omega
      have hp1Len : p1.length ≤ 3 * w.length + 1 := by simp [p1]; omega
      have hp3Len : p3.length = 4 := by simp [p3]
      have hp2Len : p2.length ≤ 2 * w.length + 5 := by simp [p2, hp3Len, hncLen]; omega
      have haccLen : accW.length ≤ 8 * w.length + 8 := by simp [accW]; omega
      let nextP1 := pairWord (incDyadic eW) remC.tail
      have hnextP1Len : nextP1.length ≤ 3 * w.length + 3 := by simp [nextP1]; omega
      let e0 := [b] :: accW :: env
      let e1 := p1 :: e0
      let e2 := eW :: e1
      let e3 := remC :: e2
      let e4 := p2 :: e3
      let e5 := newCanc :: e4
      let e6 := p3 :: e5
      let e7 := nextP1 :: e6
      have hP1 : EvalTo (fun _ => false) (.unary .fstW (.var 1)) e0 p1 (1 + accW.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, accW] using
          EvalTo.unary (op := .fstW) (evalVar0 (env := e0) (idx := 1) (v := accW))
      have hEW : EvalTo (fun _ => false) (.unary .fstW (.var 0)) e1 eW (1 + p1.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, p1] using
          EvalTo.unary (op := .fstW) (evalVar0 (env := e1) (idx := 0) (v := p1))
      have hRem : EvalTo (fun _ => false) (.unary .sndW (.var 1)) e2 remC (1 + p1.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, p1] using
          EvalTo.unary (op := .sndW) (evalVar0 (env := e2) (idx := 1) (v := p1))
      have hP2 : EvalTo (fun _ => false) (.unary .sndW (.var 4)) e3 p2 (1 + accW.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, accW] using
          EvalTo.unary (op := .sndW) (evalVar0 (env := e3) (idx := 4) (v := accW))
      have hNC : EvalTo (fun _ => false) (.unary .fstW (.var 0)) e4 newCanc (1 + p2.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, p2] using
          EvalTo.unary (op := .fstW) (evalVar0 (env := e4) (idx := 0) (v := p2))
      have hP3 : EvalTo (fun _ => false) (.unary .sndW (.var 1)) e5 p3 (1 + p2.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, p2] using
          EvalTo.unary (op := .sndW) (evalVar0 (env := e5) (idx := 1) (v := p2))
      have hNextP1 : EvalTo (fun _ => false)
          (.binary .pairW (.unary .incDyadic (.var 4)) (.unary .tailW (.var 3))) e6 nextP1
          ((1 + eW.length + 1) + (1 + 0 + 1) + (2 * (incDyadic eW).length + remC.tail.length) + 1) [] := by
        simpa [evalBinOp, binOpCost, evalUnaryOp, unaryOpCost, nextP1] using
          EvalTo.binary (op := .pairW)
            (EvalTo.unary (op := .incDyadic) (evalVar0 (env := e6) (idx := 4) (v := eW)))
            (EvalTo.unary (op := .tailW) (evalVar0 (env := e6) (idx := 3) (v := remC)))
      have hTrigTest : EvalTo (fun _ => false) (.unary .fstW (.var 1)) e7 [trig]
          (1 + p3.length + 1) [] := by
        simpa [evalUnaryOp, unaryOpCost, p3] using
          EvalTo.unary (op := .fstW) (evalVar0 (env := e7) (idx := 1) (v := p3))
      cases trig with
      | true =>
          have hIsCancBit : ∃ sb ≤ 5, EvalTo (fun _ => false)
              (.ite (.var 4) (.const [true]) (.const [false])) e7 [headBool remC] sb [] := by
            cases hrc : headBool remC with
            | true =>
                exact ⟨_, by simp, EvalTo.ite_true (evalVar0 (env := e7) (idx := 4) (v := remC)) hrc
                  (EvalTo.const (fun _ => false) e7 [true])⟩
            | false =>
                exact ⟨_, by simp, EvalTo.ite_false (evalVar0 (env := e7) (idx := 4) (v := remC)) hrc
                  (EvalTo.const (fun _ => false) e7 [false])⟩
          rcases hIsCancBit with ⟨sb, hsb, hBitEv⟩
          have hApp := EvalTo.binary (op := .appendW)
            (evalVar0 (env := e7) (idx := 2) (v := newCanc)) hBitEv
          have hSndP3 : EvalTo (fun _ => false) (.unary .sndW (.var 1)) e7 [ansBit]
              (1 + p3.length + 1) [] := by
            simpa [evalUnaryOp, unaryOpCost, p3] using
              EvalTo.unary (op := .sndW) (evalVar0 (env := e7) (idx := 1) (v := p3))
          have hThen := EvalTo.binary (op := .pairW) (evalVar0 (env := e7) (idx := 0) (v := nextP1))
            (EvalTo.binary (op := .pairW) hApp
              (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) e7 [true]) hSndP3))
          have hIte := EvalTo.ite_true
            (f := .ite (.var 4)
              (.binary .pairW (.var 0)
                (.binary .pairW
                  (.binary .appendW (.var 2) (.const [true]))
                  (.binary .pairW (.const [false]) (.const [false]))))
              (.letE
                (.letE (.var 11)
                  (.letE (.var 11)
                    (.letE (.var 11)
                      (.letE (.var 8) histScanProg))))
                (.ite (.unary .fstW (.var 0))
                  (.binary .pairW (.var 1)
                    (.binary .pairW
                      (.binary .appendW (.var 3) (.const [true]))
                      (.binary .pairW (.const [true]) (.unary .sndW (.var 0)))))
                  (.binary .pairW (.var 1)
                    (.binary .pairW
                      (.binary .appendW (.var 3) (.const [false]))
                      (.binary .pairW (.const [false]) (.const [false])))))))
            hTrigTest rfl hThen
          have hTot := EvalTo.letE hP1 (EvalTo.letE hEW (EvalTo.letE hRem
            (EvalTo.letE hP2 (EvalTo.letE hNC (EvalTo.letE hP3 (EvalTo.letE hNextP1 hIte))))))
          have hEq : reqScanStep w budW.length hist accW b =
              pairWord nextP1 (pairWord (newCanc ++ [headBool remC]) (pairWord [true] [ansBit])) := by
            simp [reqScanStep, accW, p1, p2, p3, nextP1]
          rw [hEq]
          refine ⟨_, ?_, by simpa only [stepP, evalBinOp, List.append_nil] using hTot,
            ⟨newCanc ++ [headBool remC], true, ansBit, by simp [hncLen], by
              simp [nextP1, eW, remC]⟩⟩
          simp only [binOpCost, pairWord_length, List.length_append,
            List.length_singleton, B]
          omega
      | false =>
          cases hrc : headBool remC with
          | true =>
              have hApp := EvalTo.binary (op := .appendW)
                (evalVar0 (env := e7) (idx := 2) (v := newCanc))
                (EvalTo.const (fun _ => false) e7 [true])
              have hBranch := EvalTo.binary (op := .pairW)
                (evalVar0 (env := e7) (idx := 0) (v := nextP1))
                (EvalTo.binary (op := .pairW) hApp
                  (EvalTo.binary (op := .pairW)
                    (EvalTo.const (fun _ => false) e7 [false])
                    (EvalTo.const (fun _ => false) e7 [false])))
              have hIte1 := EvalTo.ite_true
                (f := .letE
                  (.letE (.var 11)
                    (.letE (.var 11)
                      (.letE (.var 11)
                        (.letE (.var 8) histScanProg))))
                  (.ite (.unary .fstW (.var 0))
                    (.binary .pairW (.var 1)
                      (.binary .pairW
                        (.binary .appendW (.var 3) (.const [true]))
                        (.binary .pairW (.const [true]) (.unary .sndW (.var 0)))))
                    (.binary .pairW (.var 1)
                      (.binary .pairW
                        (.binary .appendW (.var 3) (.const [false]))
                        (.binary .pairW (.const [false]) (.const [false]))))))
                (evalVar0 (env := e7) (idx := 4) (v := remC)) hrc hBranch
              have hIte0 := EvalTo.ite_false
                (t := .binary .pairW (.var 0)
                  (.binary .pairW
                    (.binary .appendW (.var 2) (.ite (.var 4) (.const [true]) (.const [false])))
                    (.binary .pairW (.const [true]) (.unary .sndW (.var 1)))))
                hTrigTest rfl hIte1
              have hTot := EvalTo.letE hP1 (EvalTo.letE hEW (EvalTo.letE hRem
                (EvalTo.letE hP2 (EvalTo.letE hNC (EvalTo.letE hP3 (EvalTo.letE hNextP1 hIte0))))))
              have hEq : reqScanStep w budW.length hist accW b =
                  pairWord nextP1 (pairWord (newCanc ++ [true]) (pairWord [false] [false])) := by
                simp [reqScanStep, accW, p1, p2, p3, nextP1, hrc]
              rw [hEq]
              refine ⟨_, ?_, by simpa only [stepP, evalBinOp, List.append_nil] using hTot,
                ⟨newCanc ++ [true], false, false, by simp [hncLen], by
                  simp [nextP1, eW, remC]⟩⟩
              simp only [binOpCost, pairWord_length, List.length_append,
                List.length_singleton, B]
              omega
          | false =>
              rcases eval_histScanProg eW budW w hist e7 hHistLe with
                ⟨sHS, hsHS, hHSEv⟩
              have hCallHS : EvalTo (fun _ => false)
                  (.letE (.var 11) (.letE (.var 11) (.letE (.var 11) (.letE (.var 8) histScanProg))))
                  e7 (histScan eW w budW.length hist) (1 + (1 + (1 + (1 + sHS + 1) + 1) + 1) + 1) [] := by
                simpa only [List.append_nil] using
                  EvalTo.letE (evalVar0 (env := e7) (idx := 11) (v := hist))
                    (EvalTo.letE (evalVar0 (env := hist :: e7) (idx := 11) (v := w))
                      (EvalTo.letE (evalVar0 (env := w :: hist :: e7) (idx := 11) (v := budW))
                        (EvalTo.letE (evalVar0 (env := budW :: w :: hist :: e7) (idx := 8) (v := eW)) hHSEv)))
              set hsRes := histScan eW w budW.length hist
              have hhsPair : ∃ fBit oBit : Bool, hsRes = pairWord [fBit] [oBit] := by
                have hsp := histScan_spec eW w budW.length hist
                by_cases hex : ∃ j : Nat, ∃ _ : j < hist.length,
                    simAccepts (dyadicIdx eW) (pairWord (ofDyadicIdx j) w) budW.length = true ∨
                    simAccepts (dyadicIdx eW) (pairWord w (ofDyadicIdx j)) budW.length = true
                · rcases hsp.1 hex with ⟨j, hj, _, heq⟩
                  exact ⟨true, !(hist[j]'hj), heq⟩
                · push Not at hex
                  have hno : ∀ j : Nat, j < hist.length →
                      simAccepts (dyadicIdx eW) (pairWord (ofDyadicIdx j) w) budW.length = false ∧
                      simAccepts (dyadicIdx eW) (pairWord w (ofDyadicIdx j)) budW.length = false := by
                    intro j hj
                    have hp := hex j hj
                    constructor
                    · cases h1 : simAccepts (dyadicIdx eW) (pairWord (ofDyadicIdx j) w) budW.length
                      · rfl
                      · exact False.elim (hp.1 h1)
                    · cases h2 : simAccepts (dyadicIdx eW) (pairWord w (ofDyadicIdx j)) budW.length
                      · rfl
                      · exact False.elim (hp.2 h2)
                  exact ⟨false, false, hsp.2 hno⟩
              rcases hhsPair with ⟨fBit, oBit, hhsEq⟩
              have hhsLen : hsRes.length = 4 := by rw [hhsEq]; simp
              let e8 := hsRes :: e7
              have hHsFst : EvalTo (fun _ => false) (.unary .fstW (.var 0)) e8 [fBit]
                  (1 + hsRes.length + 1) [] := by
                simpa [evalUnaryOp, unaryOpCost, hhsEq] using
                  EvalTo.unary (op := .fstW) (evalVar0 (env := e8) (idx := 0) (v := hsRes))
              cases fBit with
              | true =>
                  have hHsSnd : EvalTo (fun _ => false) (.unary .sndW (.var 0)) e8 [oBit]
                      (1 + hsRes.length + 1) [] := by
                    simpa [evalUnaryOp, unaryOpCost, hhsEq] using
                      EvalTo.unary (op := .sndW) (evalVar0 (env := e8) (idx := 0) (v := hsRes))
                  have hApp := EvalTo.binary (op := .appendW)
                    (evalVar0 (env := e8) (idx := 3) (v := newCanc))
                    (EvalTo.const (fun _ => false) e8 [true])
                  have hThen := EvalTo.binary (op := .pairW)
                    (evalVar0 (env := e8) (idx := 1) (v := nextP1))
                    (EvalTo.binary (op := .pairW) hApp
                      (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) e8 [true]) hHsSnd))
                  have hIte2 := EvalTo.ite_true
                    (f := .binary .pairW (.var 1)
                      (.binary .pairW
                        (.binary .appendW (.var 3) (.const [false]))
                        (.binary .pairW (.const [false]) (.const [false]))))
                    hHsFst rfl hThen
                  have hLetHS := EvalTo.letE hCallHS hIte2
                  have hIte1 := EvalTo.ite_false
                    (t := .binary .pairW (.var 0)
                      (.binary .pairW
                        (.binary .appendW (.var 2) (.const [true]))
                        (.binary .pairW (.const [false]) (.const [false]))))
                    (evalVar0 (env := e7) (idx := 4) (v := remC)) hrc hLetHS
                  have hIte0 := EvalTo.ite_false
                    (t := .binary .pairW (.var 0)
                      (.binary .pairW
                        (.binary .appendW (.var 2) (.ite (.var 4) (.const [true]) (.const [false])))
                        (.binary .pairW (.const [true]) (.unary .sndW (.var 1)))))
                    hTrigTest rfl hIte1
                  have hTot := EvalTo.letE hP1 (EvalTo.letE hEW (EvalTo.letE hRem
                    (EvalTo.letE hP2 (EvalTo.letE hNC (EvalTo.letE hP3 (EvalTo.letE hNextP1 hIte0))))))
                  have hEq : reqScanStep w budW.length hist accW b =
                      pairWord nextP1 (pairWord (newCanc ++ [true]) (pairWord [true] [oBit])) := by
                    simp [reqScanStep, accW, p1, p2, p3, nextP1, hrc, hsRes, hhsEq]
                  rw [hEq]
                  refine ⟨_, ?_, by simpa only [stepP, evalBinOp, List.append_nil] using hTot,
                    ⟨newCanc ++ [true], true, oBit, by simp [hncLen], by
                      simp [nextP1, eW, remC]⟩⟩
                  simp only [binOpCost, pairWord_length, List.length_append,
                    List.length_singleton, hhsLen, B] at hsHS ⊢
                  omega
              | false =>
                  have hApp := EvalTo.binary (op := .appendW)
                    (evalVar0 (env := e8) (idx := 3) (v := newCanc))
                    (EvalTo.const (fun _ => false) e8 [false])
                  have hElse := EvalTo.binary (op := .pairW)
                    (evalVar0 (env := e8) (idx := 1) (v := nextP1))
                    (EvalTo.binary (op := .pairW) hApp
                      (EvalTo.binary (op := .pairW)
                        (EvalTo.const (fun _ => false) e8 [false])
                        (EvalTo.const (fun _ => false) e8 [false])))
                  have hIte2 := EvalTo.ite_false
                    (t := .binary .pairW (.var 1)
                      (.binary .pairW
                        (.binary .appendW (.var 3) (.const [true]))
                        (.binary .pairW (.const [true]) (.unary .sndW (.var 0)))))
                    hHsFst rfl hElse
                  have hLetHS := EvalTo.letE hCallHS hIte2
                  have hIte1 := EvalTo.ite_false
                    (t := .binary .pairW (.var 0)
                      (.binary .pairW
                        (.binary .appendW (.var 2) (.const [true]))
                        (.binary .pairW (.const [false]) (.const [false]))))
                    (evalVar0 (env := e7) (idx := 4) (v := remC)) hrc hLetHS
                  have hIte0 := EvalTo.ite_false
                    (t := .binary .pairW (.var 0)
                      (.binary .pairW
                        (.binary .appendW (.var 2) (.ite (.var 4) (.const [true]) (.const [false])))
                        (.binary .pairW (.const [true]) (.unary .sndW (.var 1)))))
                    hTrigTest rfl hIte1
                  have hTot := EvalTo.letE hP1 (EvalTo.letE hEW (EvalTo.letE hRem
                    (EvalTo.letE hP2 (EvalTo.letE hNC (EvalTo.letE hP3 (EvalTo.letE hNextP1 hIte0))))))
                  have hEq : reqScanStep w budW.length hist accW b =
                      pairWord nextP1 (pairWord (newCanc ++ [false]) (pairWord [false] [false])) := by
                    simp [reqScanStep, accW, p1, p2, p3, nextP1, hrc, hsRes, hhsEq]
                  rw [hEq]
                  refine ⟨_, ?_, by simpa only [stepP, evalBinOp, List.append_nil] using hTot,
                    ⟨newCanc ++ [false], false, false, by simp [hncLen], by
                      simp [nextP1, eW, remC]⟩⟩
                  simp only [binOpCost, pairWord_length, List.length_append,
                    List.length_singleton, hhsLen, B] at hsHS ⊢
                  omega)
    w 0 (pairWord (pairWord [] canc) (pairWord [] (pairWord [false] [false])))
    (by omega) ⟨[], false, false, rfl, by simp [ofDyadicIdx]⟩
  rcases hloop with ⟨sLoop, hsLoop, hloopEv, ⟨ncFin, tFin, aFin, hncFinL, hFinEq⟩⟩
  have hInit := EvalTo.binary (op := .pairW)
    (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env [])
      (evalVar0 (env := env) (idx := 3) (v := canc)))
    (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env [])
      (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) env [false])
        (EvalTo.const (fun _ => false) env [false])))
  have hLoopTop := EvalTo.loopBits (evalVar0 (env := env) (idx := 1) (v := w)) hInit hloopEv
  have hTop := EvalTo.unary (op := .sndW) hLoopTop
  have hFinLen : (w.foldl (reqScanStep w budW.length hist)
      (pairWord (pairWord [] canc) (pairWord [] (pairWord [false] [false])))).length ≤
      8 * w.length + 10 := by
    rw [hFinEq]
    have hL1 : (ofDyadicIdx w.length).length ≤ w.length := ofDyadicIdx_length_le w.length
    simp [hncFinL]; omega
  refine ⟨_, ?_, by simpa only [reqScanProg, reqScan, evalUnaryOp, evalBinOp,
    List.append_nil] using hTop⟩
  simp only [unaryOpCost, binOpCost, pairWord_length, List.length_nil,
    List.length_singleton, B] at hsLoop ⊢
  omega

/-- Pure outer stage step tracking `savedRes` alongside `(w, hist, canc)` for target word `x`. -/
def diagOuterStep (x : Word) (acc : Word) (_b : Bool) : Word :=
  let left := fstWord acc
  let w := fstWord left
  let saved := sndWord left
  let right := sndWord acc
  let hist := fstWord right
  let canc := sndWord right
  let out := reqScan w (stageBudget w.length) hist canc
  let newCanc := fstWord out
  let ansBitW := sndWord (sndWord out)
  let newHist := hist ++ ansBitW
  let newSaved := if w == x then ansBitW else saved
  pairWord (pairWord (incDyadic w) newSaved) (pairWord newHist newCanc)

private theorem diagOuterStep_fold_spec (x : Word) :
    ∀ (s : Nat),
      let final := (List.replicate s true).foldl (diagOuterStep x)
        (pairWord (pairWord [] [false]) (pairWord [] []))
      fstWord (fstWord final) = ofDyadicIdx s ∧
      sndWord final = pairWord (stageHist s) (stageCanc s) ∧
      (dyadicIdx x < s → sndWord (fstWord final) = [diagLang x]) ∧
      (s ≤ dyadicIdx x → sndWord (fstWord final) = [false])
  | 0 => by
      simp [stageHist, stageCanc, stageState, ofDyadicIdx]
  | k + 1 => by
      have ih := diagOuterStep_fold_spec x k
      rw [foldl_replicate_succ]
      set prev := (List.replicate k true).foldl (diagOuterStep x)
        (pairWord (pairWord [] [false]) (pairWord [] []))
      have hW : fstWord (fstWord prev) = ofDyadicIdx k := ih.1
      have hH : fstWord (sndWord prev) = stageHist k := by rw [ih.2.1]; simp
      have hC : sndWord (sndWord prev) = stageCanc k := by rw [ih.2.1]; simp
      have hOutBit : ∃ b : Bool,
          sndWord (sndWord (reqScan (ofDyadicIdx k) (stageBudget (ofDyadicIdx k).length)
            (stageHist k) (stageCanc k))) = [b] := by
        have hreq := reqScan_spec (ofDyadicIdx k) (stageBudget (ofDyadicIdx k).length)
          (stageHist k) (stageCanc k) (stageState_invariants k).2.2
        by_cases hex : ∃ i < (ofDyadicIdx k).length,
            (stageCanc k).getD i false = false ∧
            histTriggered i (ofDyadicIdx k) (stageBudget (ofDyadicIdx k).length) (stageHist k) = true
        · rcases hreq.2.2.2 hex with ⟨e₀, _, _, _, _, hp3, _, _⟩
          exact ⟨headBool (sndWord (histScan (ofDyadicIdx e₀) (ofDyadicIdx k)
            (stageBudget (ofDyadicIdx k).length) (stageHist k))), by rw [hp3]; simp⟩
        · push Not at hex
          have hnone : ∀ i < (ofDyadicIdx k).length, (stageCanc k).getD i false = false →
              histTriggered i (ofDyadicIdx k) (stageBudget (ofDyadicIdx k).length) (stageHist k) = false := by
            intro i hi hci
            cases ht : histTriggered i (ofDyadicIdx k) (stageBudget (ofDyadicIdx k).length) (stageHist k)
            · rfl
            · exact False.elim (hex i hi hci ht)
          exact ⟨false, by rw [(hreq.2.2.1 hnone).1]; simp⟩
      rcases hOutBit with ⟨ansB, hansEq⟩
      have hsb : stageBit k = ansB := by
        unfold stageBit; rw [hansEq]; exact headBool_singleton ansB
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [diagOuterStep, hW]
      · simp only [diagOuterStep, sndWord_pairWord, hW, hH, hC]
        rw [stageHist_succ k, stageCanc_succ k, hansEq, hsb]
      · intro hlt
        simp only [diagOuterStep, fstWord_pairWord, sndWord_pairWord, hW, hH, hC]
        by_cases hkeq : k = dyadicIdx x
        · subst hkeq
          rw [hansEq]
          simp only [ofDyadicIdx_dyadicIdx, beq_self_eq_true, ↓reduceIte]
          rw [← hsb]; rfl
        · have hne : (ofDyadicIdx k == x) = false := by
            apply beq_eq_false_iff_ne.mpr
            intro heq
            have := congrArg dyadicIdx heq
            simp at this; exact hkeq this
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih.2.2.1 (by omega)
      · intro hle
        simp only [diagOuterStep, fstWord_pairWord, sndWord_pairWord, hW, hH, hC]
        have hne : (ofDyadicIdx k == x) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro heq
          have := congrArg dyadicIdx heq
          simp at this; omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih.2.2.2 (by omega)

/-- One-stage outer loop body program advancing `(w, savedRes, hist, canc)`. -/
def diagOuterStepProg : HZProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .fstW (.var 0))
      (.letE (.unary .sndW (.var 1))
        (.letE (.unary .sndW (.var 4))
          (.letE (.unary .fstW (.var 0))
            (.letE (.unary .sndW (.var 1))
              (.letE (.letE (.var 4) pow8BudProg)
                (.letE
                  (.letE (.var 1)
                    (.letE (.var 3)
                      (.letE (.var 7)
                        (.letE (.var 3) reqScanProg))))
                  (.letE (.unary .sndW (.unary .sndW (.var 0)))
                    (.binary .pairW
                      (.binary .pairW
                        (.unary .incDyadic (.var 7))
                        (.ite (.binary .eqWord (.var 7) (.var 11)) (.var 0) (.var 6)))
                      (.binary .pairW
                        (.binary .appendW (.var 4) (.var 0))
                        (.unary .fstW (.var 1))))))))))))

/-- Oracle-free exponential-time `HZProg` deciding `diagLang`. -/
def diagProg : HZProg :=
  .unary .sndW (.unary .fstW
    (.loopBits pow2IterProg
      (.binary .pairW
        (.binary .pairW (.const []) (.const [false]))
        (.binary .pairW (.const []) (.const [])))
      diagOuterStepProg))

/-- `diagProg` is oracle-free. -/
theorem diagProg_oracleFree : OracleFree diagProg := by
  simp [diagProg, diagOuterStepProg, pow2IterProg_oracleFree, pow8BudProg_oracleFree,
    reqScanProg_oracleFree, OracleFree]

private theorem ofDyadicIdx_len_le_succ_of_lt_pow {s n : Nat} (h : s < 2 ^ (n + 1)) :
    (ofDyadicIdx s).length ≤ n + 1 := by
  have hb := (dyadicIdx_bounds (ofDyadicIdx s)).1
  rw [dyadicIdx_ofDyadicIdx] at hb
  by_contra hgt
  have hge : n + 2 ≤ (ofDyadicIdx s).length := by omega
  have hpow : 2 ^ (n + 2) ≤ 2 ^ (ofDyadicIdx s).length := Nat.pow_le_pow_right (by omega) hge
  have h2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
  have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  omega

private theorem reqScan_isPair (w : Word) (budLen : Nat) (hist canc : Word) :
    reqScan w budLen hist canc =
      pairWord (fstWord (reqScan w budLen hist canc)) (sndWord (reqScan w budLen hist canc)) := by
  have haux : ∀ (bs : Word) (init : Word),
      (∃ a b, sndWord init = pairWord a b) →
      ∃ a b, sndWord (bs.foldl (reqScanStep w budLen hist) init) = pairWord a b := by
    intro bs
    induction bs with
    | nil => intro init h0; exact h0
    | cons _ cs ihb =>
        intro init _
        apply ihb
        dsimp only [reqScanStep]
        split_ifs <;> exact ⟨_, _, sndWord_pairWord _ _⟩
  unfold reqScan
  rcases haux w _ ⟨[], pairWord [false] [false], sndWord_pairWord _ _⟩ with ⟨a, b, hab⟩
  rw [hab, fstWord_pairWord, sndWord_pairWord]

private theorem diagOuterStep_bound_arith (n k wLen sBud sReq sSav accLen leftLen rightLen
    reqLen incLen : Nat)
    (hk : k < 2 ^ (n + 1)) (hwLen : wLen ≤ n + 1) (hincLen : incLen ≤ n + 2)
    (hleftLen : leftLen ≤ 2 * n + 4) (hrightLen : rightLen ≤ 2 * 2 ^ (n + 1) + n + 3)
    (haccLen : accLen ≤ 2 * 2 ^ (n + 1) + 5 * n + 12) (hReqLen : reqLen ≤ 2 * n + 8)
    (hsSav : sSav ≤ 2 * n + 10)
    (hsBud : sBud ≤ (wLen + 1) * (32 * stageBudget wLen + 20) + 10)
    (hsReq : sReq ≤ wLen * (k * (4 * stageBudget wLen + 40 * wLen + 120) + 60 * wLen + 250) +
      40 * wLen + 120) :
    1 + accLen + 1 +
      (1 + leftLen + 1 +
        (1 + leftLen + 1 +
          (1 + accLen + 1 +
            (1 + rightLen + 1 +
              (1 + rightLen + 1 +
                (1 + sBud + 1 +
                  (1 + (1 + (1 + (1 + sReq + 1) + 1) + 1) + 1 +
                    (1 + reqLen + 1 + 4 + 1 +
                      (1 + wLen + 1 + sSav + (2 * incLen + 1) + 1 +
                        (1 + 1 + (k + 1) + 1 + (1 + reqLen + 1) +
                          (2 * (k + 1) + wLen) + 1) +
                        (2 * (2 * incLen + 1 + 1) + (2 * (k + 1) + wLen + 1)) + 1) +
                      1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 ≤
      2 ^ (6 * n + 24) := by
  have hbudLe : stageBudget wLen ≤ 2 ^ (3 * n + 4) := by
    unfold stageBudget; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2n1 : n + 2 ≤ 2 ^ (n + 1) := add_one_le_two_pow (n + 1)
  have hBudBnd : sBud ≤ 2 ^ (4 * n + 12) := by
    have hpos : 1 ≤ 2 ^ (3 * n + 4) := Nat.one_le_two_pow
    have hpos2 : 1 ≤ 2 ^ (4 * n + 5) := Nat.one_le_two_pow
    have hm : (wLen + 1) * (32 * stageBudget wLen + 20) ≤
        2 ^ (n + 1) * (52 * 2 ^ (3 * n + 4)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 ^ (n + 1) * (52 * 2 ^ (3 * n + 4)) = 52 * 2 ^ (4 * n + 5) := by
      have : 2 ^ (n + 1) * 2 ^ (3 * n + 4) = 2 ^ (4 * n + 5) := by
        rw [← Nat.pow_add]; congr 1; omega
      nlinarith
    have h3 : 62 * 2 ^ (4 * n + 5) ≤ 2 ^ (4 * n + 12) := by
      have h7 : (2 : Nat) ^ 7 = 128 := by decide
      rw [show 4 * n + 12 = (4 * n + 5) + 7 by omega, Nat.pow_add 2 (4 * n + 5) 7, h7]
      omega
    omega
  have hReqBnd : sReq ≤ 2 ^ (5 * n + 16) := by
    have hpos3 : 1 ≤ 2 ^ (3 * n + 4) := Nat.one_le_two_pow
    have hpos4 : 1 ≤ 2 ^ (4 * n + 5) := Nat.one_le_two_pow
    have hpos5 : 1 ≤ 2 ^ (5 * n + 6) := Nat.one_le_two_pow
    have hw3 : wLen ≤ 2 ^ (3 * n + 4) := le_trans (by omega)
      (Nat.pow_le_pow_right (by omega) (show n + 1 ≤ 3 * n + 4 by omega))
    have hinner : 4 * stageBudget wLen + 40 * wLen + 120 ≤ 164 * 2 ^ (3 * n + 4) := by omega
    have hkMul : k * (4 * stageBudget wLen + 40 * wLen + 120) ≤ 164 * 2 ^ (4 * n + 5) := by
      have hm := Nat.mul_le_mul (show k ≤ 2 ^ (n + 1) by omega) hinner
      have hpow : 2 ^ (n + 1) * 2 ^ (3 * n + 4) = 2 ^ (4 * n + 5) := by
        rw [← Nat.pow_add]; congr 1; omega
      nlinarith
    have hw4 : wLen ≤ 2 ^ (4 * n + 5) := le_trans (by omega)
      (Nat.pow_le_pow_right (by omega) (show n + 1 ≤ 4 * n + 5 by omega))
    have hmid : k * (4 * stageBudget wLen + 40 * wLen + 120) + 60 * wLen + 250 ≤
        474 * 2 ^ (4 * n + 5) := by omega
    have hwMul : wLen * (k * (4 * stageBudget wLen + 40 * wLen + 120) + 60 * wLen + 250) ≤
        474 * 2 ^ (5 * n + 6) := by
      have hm := Nat.mul_le_mul (show wLen ≤ 2 ^ (n + 1) by omega) hmid
      have hpow : 2 ^ (n + 1) * 2 ^ (4 * n + 5) = 2 ^ (5 * n + 6) := by
        rw [← Nat.pow_add]; congr 1; omega
      nlinarith
    have hw5 : wLen ≤ 2 ^ (5 * n + 6) := le_trans (by omega)
      (Nat.pow_le_pow_right (by omega) (show n + 1 ≤ 5 * n + 6 by omega))
    have hfin : 634 * 2 ^ (5 * n + 6) ≤ 2 ^ (5 * n + 16) := by
      have h10 : (2 : Nat) ^ 10 = 1024 := by decide
      rw [show 5 * n + 16 = (5 * n + 6) + 10 by omega, Nat.pow_add 2 (5 * n + 6) 10, h10]
      omega
    omega
  have hOuterSmall : 2 ^ (n + 1) ≤ 2 ^ (5 * n + 16) := Nat.pow_le_pow_right (by omega) (by omega)
  have hBudSmall : 2 ^ (4 * n + 12) ≤ 2 ^ (5 * n + 16) := Nat.pow_le_pow_right (by omega) (by omega)
  have hPos16 : 1 ≤ 2 ^ (5 * n + 16) := Nat.one_le_two_pow
  have hBigB : 256 * 2 ^ (5 * n + 16) ≤ 2 ^ (6 * n + 24) := by
    have h8 : (2 : Nat) ^ 8 = 256 := by decide
    have h2 : 256 * 2 ^ (5 * n + 16) = 2 ^ (5 * n + 24) := by
      rw [show 5 * n + 24 = (5 * n + 16) + 8 by omega, Nat.pow_add 2 (5 * n + 16) 8, h8]; omega
    rw [h2]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem eval_diagOuterStepProg (x : Word) (k : Nat) (b savedB : Bool)
    (hk : k < 2 ^ (x.length + 1)) :
    let accW := pairWord (pairWord (ofDyadicIdx k) [savedB]) (pairWord (stageHist k) (stageCanc k))
    ∃ st ≤ 2 ^ (6 * x.length + 24),
      EvalTo (fun _ => false) diagOuterStepProg ([b] :: accW :: [x]) (diagOuterStep x accW b) st [] ∧
      ∃ savedB' : Bool,
        diagOuterStep x accW b =
          pairWord (pairWord (ofDyadicIdx (k + 1)) [savedB'])
            (pairWord (stageHist (k + 1)) (stageCanc (k + 1))) := by
  let n := x.length
  let outerN := 2 ^ (n + 1)
  have hkOuter : k < outerN := hk
  let w := ofDyadicIdx k
  let hist := stageHist k
  let canc := stageCanc k
  let leftP := pairWord w [savedB]
  let rightP := pairWord hist canc
  let accW := pairWord leftP rightP
  have hwLen : w.length ≤ n + 1 := ofDyadicIdx_len_le_succ_of_lt_pow hk
  have hincLen : (incDyadic w).length ≤ n + 2 := le_trans (incDyadic_length_le w) (by omega)
  have hhistLen : hist.length = k := (stageState_invariants k).2.1
  have hhistLe : hist.length ≤ dyadicIdx w := by simp [hhistLen, w]
  have hcancLe : canc.length ≤ w.length := (stageState_invariants k).2.2
  have hleftLen : leftP.length ≤ 2 * n + 4 := by simp [leftP]; omega
  have hrightLen : rightP.length ≤ 2 * outerN + n + 3 := by simp [rightP, hhistLen]; omega
  have haccLen : accW.length ≤ 2 * outerN + 5 * n + 12 := by simp [accW]; omega
  let e0 := [b] :: accW :: [x]
  let e1 := leftP :: e0
  let e2 := w :: e1
  let e3 := [savedB] :: e2
  let e4 := rightP :: e3
  let e5 := hist :: e4
  let e6 := canc :: e5
  have hLeft : EvalTo (fun _ => false) (.unary .fstW (.var 1)) e0 leftP (1 + accW.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, accW] using
      EvalTo.unary (op := .fstW) (evalVar0 (env := e0) (idx := 1) (v := accW))
  have hW : EvalTo (fun _ => false) (.unary .fstW (.var 0)) e1 w (1 + leftP.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, leftP] using
      EvalTo.unary (op := .fstW) (evalVar0 (env := e1) (idx := 0) (v := leftP))
  have hSav : EvalTo (fun _ => false) (.unary .sndW (.var 1)) e2 [savedB] (1 + leftP.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, leftP] using
      EvalTo.unary (op := .sndW) (evalVar0 (env := e2) (idx := 1) (v := leftP))
  have hRight : EvalTo (fun _ => false) (.unary .sndW (.var 4)) e3 rightP (1 + accW.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, accW] using
      EvalTo.unary (op := .sndW) (evalVar0 (env := e3) (idx := 4) (v := accW))
  have hHist : EvalTo (fun _ => false) (.unary .fstW (.var 0)) e4 hist (1 + rightP.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, rightP] using
      EvalTo.unary (op := .fstW) (evalVar0 (env := e4) (idx := 0) (v := rightP))
  have hCanc : EvalTo (fun _ => false) (.unary .sndW (.var 1)) e5 canc (1 + rightP.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, rightP] using
      EvalTo.unary (op := .sndW) (evalVar0 (env := e5) (idx := 1) (v := rightP))
  rcases eval_pow8BudProg w e6 with ⟨sBud, hsBud, hBudEv⟩
  let budW := List.replicate (stageBudget w.length) true
  have hCallBud : EvalTo (fun _ => false) (.letE (.var 4) pow8BudProg) e6 budW (1 + sBud + 1) [] := by
    simpa only [List.append_nil] using EvalTo.letE (evalVar0 (env := e6) (idx := 4) (v := w)) hBudEv
  let e7 := budW :: e6
  rcases eval_reqScanProg budW w hist canc e7 hhistLe hcancLe with ⟨sReq, hsReq, hReqEv⟩
  have hbudLenEq : budW.length = stageBudget w.length := List.length_replicate
  let reqRes := reqScan w (stageBudget w.length) hist canc
  have hReqEv' : EvalTo (fun _ => false) reqScanProg (budW :: w :: hist :: canc :: e7) reqRes sReq [] := by
    simpa only [reqRes, hbudLenEq] using hReqEv
  have hCallReq : EvalTo (fun _ => false)
      (.letE (.var 1) (.letE (.var 3) (.letE (.var 7) (.letE (.var 3) reqScanProg)))) e7
      reqRes (1 + (1 + (1 + (1 + sReq + 1) + 1) + 1) + 1) [] := by
    simpa only [List.append_nil] using
      EvalTo.letE (evalVar0 (env := e7) (idx := 1) (v := canc))
        (EvalTo.letE (evalVar0 (env := canc :: e7) (idx := 3) (v := hist))
          (EvalTo.letE (evalVar0 (env := hist :: canc :: e7) (idx := 7) (v := w))
            (EvalTo.letE (evalVar0 (env := w :: hist :: canc :: e7) (idx := 3) (v := budW)) hReqEv')))
  let e8 := reqRes :: e7
  have hReqShape : ∃ (newCanc : Word) (tB ansB : Bool),
      newCanc.length = w.length ∧ reqRes = pairWord newCanc (pairWord [tB] [ansB]) := by
    have hsp := reqScan_spec w (stageBudget w.length) hist canc hcancLe
    have hpair := reqScan_isPair w (stageBudget w.length) hist canc
    by_cases hex : ∃ i < w.length, canc.getD i false = false ∧
        histTriggered i w (stageBudget w.length) hist = true
    · rcases hsp.2.2.2 hex with ⟨e₀, _, _, _, _, hp3, _, _⟩
      refine ⟨fstWord reqRes, true,
        headBool (sndWord (histScan (ofDyadicIdx e₀) w (stageBudget w.length) hist)), hsp.1, ?_⟩
      rw [← hp3]; exact hpair
    · push Not at hex
      have hnone : ∀ i < w.length, canc.getD i false = false →
          histTriggered i w (stageBudget w.length) hist = false := by
        intro i hi hci
        cases ht : histTriggered i w (stageBudget w.length) hist
        · rfl
        · exact False.elim (hex i hi hci ht)
      have hp3 := (hsp.2.2.1 hnone).1
      refine ⟨fstWord reqRes, false, false, hsp.1, ?_⟩
      rw [← hp3]; exact hpair
  rcases hReqShape with ⟨newCanc, tB, ansB, hnewCancL, hReqEq⟩
  have hReqLen : reqRes.length ≤ 2 * n + 8 := by rw [hReqEq]; simp [hnewCancL]; omega
  have hAnsBitEv : EvalTo (fun _ => false) (.unary .sndW (.unary .sndW (.var 0))) e8 [ansB]
      ((1 + reqRes.length + 1) + 4 + 1) [] := by
    have h1 : EvalTo (fun _ => false) (.unary .sndW (.var 0)) e8 (pairWord [tB] [ansB])
        (1 + reqRes.length + 1) [] := by
      simpa [evalUnaryOp, unaryOpCost, hReqEq] using
        EvalTo.unary (op := .sndW) (evalVar0 (env := e8) (idx := 0) (v := reqRes))
    simpa [evalUnaryOp, unaryOpCost] using EvalTo.unary (op := .sndW) h1
  let e9 := [ansB] :: e8
  have hIncW : EvalTo (fun _ => false) (.unary .incDyadic (.var 7)) e9 (incDyadic w)
      (1 + w.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost] using
      EvalTo.unary (op := .incDyadic) (evalVar0 (env := e9) (idx := 7) (v := w))
  have hEqWX := EvalTo.binary (op := .eqWord)
    (evalVar0 (env := e9) (idx := 7) (v := w)) (evalVar0 (env := e9) (idx := 11) (v := x))
  have hNewSav : ∃ ss ≤ 2 * n + 10,
      EvalTo (fun _ => false) (.ite (.binary .eqWord (.var 7) (.var 11)) (.var 0) (.var 6)) e9
        (if w == x then [ansB] else [savedB]) ss [] := by
    cases hwx : (w == x) with
    | true =>
        refine ⟨1 + 1 + binOpCost .eqWord w x + 1 + 1 + 1, by simp only [binOpCost]; omega, ?_⟩
        simpa [hwx] using EvalTo.ite_true (f := .var 6) hEqWX
          (by simp [evalBinOp, hwx]) (evalVar0 (env := e9) (idx := 0) (v := [ansB]))
    | false =>
        refine ⟨1 + 1 + binOpCost .eqWord w x + 1 + 1 + 1, by simp only [binOpCost]; omega, ?_⟩
        simpa [hwx] using EvalTo.ite_false (t := .var 0) hEqWX
          (by simp [evalBinOp, hwx]) (evalVar0 (env := e9) (idx := 6) (v := [savedB]))
  rcases hNewSav with ⟨sSav, hsSav, hSavEv⟩
  have hPairLeft := EvalTo.binary (op := .pairW) hIncW hSavEv
  have hNewHist := EvalTo.binary (op := .appendW)
    (evalVar0 (env := e9) (idx := 4) (v := hist))
    (evalVar0 (env := e9) (idx := 0) (v := [ansB]))
  have hNewCanc : EvalTo (fun _ => false) (.unary .fstW (.var 1)) e9 newCanc
      (1 + reqRes.length + 1) [] := by
    simpa [evalUnaryOp, unaryOpCost, hReqEq] using
      EvalTo.unary (op := .fstW) (evalVar0 (env := e9) (idx := 1) (v := reqRes))
  have hPairRight := EvalTo.binary (op := .pairW) hNewHist hNewCanc
  have hPairAll := EvalTo.binary (op := .pairW) hPairLeft hPairRight
  have hTot := EvalTo.letE hLeft (EvalTo.letE hW (EvalTo.letE hSav
    (EvalTo.letE hRight (EvalTo.letE hHist (EvalTo.letE hCanc
      (EvalTo.letE hCallBud (EvalTo.letE hCallReq (EvalTo.letE hAnsBitEv hPairAll))))))))
  have hEqOut : diagOuterStep x accW b =
      pairWord (pairWord (incDyadic w) (if w == x then [ansB] else [savedB]))
        (pairWord (hist ++ [ansB]) newCanc) := by
    simp [diagOuterStep, accW, leftP, rightP, reqRes, hReqEq]
  have hNextSav : ∃ sb' : Bool, (if w == x then [ansB] else [savedB]) = [sb'] := by
    split_ifs
    · exact ⟨ansB, rfl⟩
    · exact ⟨savedB, rfl⟩
  rcases hNextSav with ⟨sb', hsb'⟩
  have hSavLen : (if w == x then [ansB] else [savedB]).length = 1 := by rw [hsb']; rfl
  have hNextHist : hist ++ [ansB] = stageHist (k + 1) := by
    rw [stageHist_succ k]
    have hsbEq : stageBit k = ansB := by
      unfold stageBit; change headBool (sndWord (sndWord reqRes)) = ansB
      rw [hReqEq]; simp
    rw [hsbEq]
  have hNextCanc : newCanc = stageCanc (k + 1) := by
    rw [stageCanc_succ k]; change newCanc = fstWord reqRes; rw [hReqEq]; simp
  have hStepEv : ∃ st,
      EvalTo (fun _ => false) diagOuterStepProg ([b] :: accW :: [x]) (diagOuterStep x accW b) st [] ∧
      st ≤ 2 ^ (6 * x.length + 24) := by
    refine ⟨1 + accW.length + 1 + (1 + leftP.length + 1 + (1 + leftP.length + 1 +
      (1 + accW.length + 1 + (1 + rightP.length + 1 + (1 + rightP.length + 1 +
        (1 + sBud + 1 + (1 + (1 + (1 + (1 + sReq + 1) + 1) + 1) + 1 +
          (1 + reqRes.length + 1 + 4 + 1 + (1 + w.length + 1 + sSav +
            binOpCost .pairW (incDyadic w) (if w == x then [ansB] else [savedB]) + 1 +
            (1 + 1 + binOpCost .appendW hist [ansB] + 1 + (1 + reqRes.length + 1) +
              binOpCost .pairW (evalBinOp .appendW hist [ansB]) newCanc + 1) +
            binOpCost .pairW
              (evalBinOp .pairW (incDyadic w) (if w == x then [ansB] else [savedB]))
              (evalBinOp .pairW (evalBinOp .appendW hist [ansB]) newCanc) + 1) +
          1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1, ?_, ?_⟩
    · rw [hEqOut]
      simpa only [diagOuterStepProg, evalBinOp, List.append_nil] using hTot
    · simp only [binOpCost, evalBinOp, pairWord_length, List.length_append,
        List.length_singleton, hSavLen, hhistLen, hnewCancL]
      rw [hbudLenEq, hhistLen] at hsReq
      exact diagOuterStep_bound_arith n k w.length sBud sReq sSav accW.length leftP.length
        rightP.length reqRes.length (incDyadic w).length hk hwLen hincLen hleftLen hrightLen
        haccLen hReqLen hsSav hsBud hsReq
  rcases hStepEv with ⟨st, hstEv, hstB⟩
  exact ⟨st, hstB, hstEv, ⟨sb', by rw [hEqOut, hsb', hNextHist, hNextCanc]; simp [w]⟩⟩

private theorem diagProg_bound_arith (n sIter sLoop finalLen fstLen : Nat)
    (hsIter : sIter ≤ (n + 1) * (2 * 2 ^ (n + 1) + 10) + 10)
    (hsLoop : sLoop ≤ 2 ^ (n + 1) * 2 ^ (6 * n + 24))
    (hFinalLen : finalLen ≤ 4 * 2 ^ (n + 1) + 8 * n + 20)
    (hFstLen : fstLen ≤ 2 * n + 6) :
    sIter + (0 + 1 + (1 + 1) + (2 * 0 + 1) + 1 + (0 + 1 + (0 + 1) + (2 * 0 + 0) + 1) +
        (2 * (2 * 0 + 1 + 1) + (2 * 0 + 0 + 1)) + 1) +
      sLoop + 1 + finalLen + 1 + fstLen + 1 ≤
    2 ^ (26 * (n + 1) + 26) := by
  have hLoopPow : sLoop ≤ 2 ^ (7 * n + 25) := by
    have hp : 2 ^ (n + 1) * 2 ^ (6 * n + 24) = 2 ^ (7 * n + 25) := by
      rw [← Nat.pow_add 2 (n + 1) (6 * n + 24), show (n + 1) + (6 * n + 24) = 7 * n + 25 by omega]
    exact hp ▸ hsLoop
  have hIterPow : sIter ≤ 2 ^ (2 * n + 8) := by
    have h1 : n + 1 ≤ 2 ^ (n + 1) :=
      le_trans (add_one_le_two_pow n) (Nat.pow_le_pow_right (by omega) (by omega))
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have h2 : (n + 1) * (2 * 2 ^ (n + 1) + 10) ≤ 2 ^ (n + 1) * (12 * 2 ^ (n + 1)) :=
      Nat.mul_le_mul h1 (by omega)
    have h3 : 2 ^ (n + 1) * (12 * 2 ^ (n + 1)) = 12 * 2 ^ (2 * n + 2) := by
      have hp : 2 ^ (n + 1) * 2 ^ (n + 1) = 2 ^ (2 * n + 2) := by
        rw [← Nat.pow_add 2 (n + 1) (n + 1), show (n + 1) + (n + 1) = 2 * n + 2 by omega]
      rw [Nat.mul_left_comm, hp]
    have h4 : 12 * 2 ^ (2 * n + 2) + 10 ≤ 2 ^ (2 * n + 8) := by
      have hpos2 : 1 ≤ 2 ^ (2 * n + 2) := Nat.one_le_two_pow
      have h6 : (2 : Nat) ^ 6 = 64 := by decide
      have hp : 2 ^ (2 * n + 8) = 2 ^ (2 * n + 2) * 64 := by
        rw [show 2 * n + 8 = (2 * n + 2) + 6 by omega, Nat.pow_add 2 (2 * n + 2) 6, h6]
      omega
    have hstep : (n + 1) * (2 * 2 ^ (n + 1) + 10) + 10 ≤ 12 * 2 ^ (2 * n + 2) + 10 := by
      rw [← h3]; omega
    exact le_trans hsIter (le_trans hstep h4)
  have hLe2 : 2 ^ (2 * n + 8) ≤ 2 ^ (7 * n + 25) := Nat.pow_le_pow_right (by omega) (by omega)
  have hLe3 : 2 ^ (n + 1) ≤ 2 ^ (7 * n + 25) := Nat.pow_le_pow_right (by omega) (by omega)
  have hLe4 : n ≤ 2 ^ (7 * n + 25) := by
    have h0 := add_one_le_two_pow n
    have h1 : 2 ^ n ≤ 2 ^ (7 * n + 25) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hPos25 : 1 ≤ 2 ^ (7 * n + 25) := Nat.one_le_two_pow
  have hFinalExp : 64 * 2 ^ (7 * n + 25) ≤ 2 ^ (26 * (n + 1) + 26) := by
    have h6 : (2 : Nat) ^ 6 = 64 := by decide
    have h64 : 64 * 2 ^ (7 * n + 25) = 2 ^ (7 * n + 31) := by
      rw [show 7 * n + 31 = (7 * n + 25) + 6 by omega, Nat.pow_add 2 (7 * n + 25) 6, h6,
        Nat.mul_comm]
    rw [h64]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  generalize hP : 2 ^ (7 * n + 25) = P at hLoopPow hLe2 hLe3 hLe4 hPos25 hFinalExp
  generalize hQ : 2 ^ (2 * n + 8) = Q at hIterPow hLe2
  generalize hO : 2 ^ (n + 1) = O at hFinalLen hLe3
  generalize hR : 2 ^ (26 * (n + 1) + 26) = R at hFinalExp ⊢
  omega

/-- **`diagLang` Belongs to `InEXP` (`DTIME(2^{O(n)})`):** `diagProg` decides `diagLang x` on every
input `x` in at most `2 ^ (26 * (x.length + 1) + 26)` steps. -/
theorem diagLang_inEXP : InEXP diagLang := by
  refine ⟨diagProg, 26, diagProg_oracleFree, fun x => ?_⟩
  let n := x.length
  let outerN := 2 ^ (n + 1)
  let B := 2 ^ (6 * n + 24)
  have hloop := evalLoop_spec_indexed (O := fun _ => false)
    (step := diagOuterStepProg) (env := [x])
    (Inv := fun k acc => ∃ savedB : Bool,
      acc = pairWord (pairWord (ofDyadicIdx k) [savedB]) (pairWord (stageHist k) (stageCanc k)))
    (f := diagOuterStep x) (B := B) (n := outerN)
    (fun k b acc hk hinv => by
      rcases hinv with ⟨savedB, rfl⟩
      exact eval_diagOuterStepProg x k b savedB hk)
    (List.replicate outerN true) 0
    (pairWord (pairWord [] [false]) (pairWord [] []))
    (by simp) ⟨false, by simp [ofDyadicIdx_zero, stageHist, stageCanc, stageState]⟩
  rcases hloop with ⟨sLoop, hsLoop, hloopEv, _⟩
  rcases eval_pow2IterProg x [] with ⟨sIter, hsIter, hIterEv⟩
  have hInit := EvalTo.binary (op := .pairW)
    (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) [x] [])
      (EvalTo.const (fun _ => false) [x] [false]))
    (EvalTo.binary (op := .pairW) (EvalTo.const (fun _ => false) [x] [])
      (EvalTo.const (fun _ => false) [x] []))
  have hLoopTop := EvalTo.loopBits hIterEv hInit hloopEv
  have hFinalSpec := diagOuterStep_fold_spec x outerN
  have hFinalLen : ((List.replicate outerN true).foldl (diagOuterStep x)
      (pairWord (pairWord [] [false]) (pairWord [] []))).length ≤ 4 * outerN + 8 * n + 20 := by
    have hshape : ∀ (s : Nat),
        let f := (List.replicate s true).foldl (diagOuterStep x)
          (pairWord (pairWord [] [false]) (pairWord [] []))
        f = pairWord (pairWord (fstWord (fstWord f)) (sndWord (fstWord f))) (sndWord f) := by
      intro s
      cases s with
      | zero => simp
      | succ k => rw [foldl_replicate_succ]; simp [diagOuterStep]
    have hsEq := hshape outerN
    have hWlen : (ofDyadicIdx outerN).length ≤ n + 2 := by
      have hb := (dyadicIdx_bounds (ofDyadicIdx outerN)).1
      rw [dyadicIdx_ofDyadicIdx] at hb
      by_contra hgt
      have hge : n + 3 ≤ (ofDyadicIdx outerN).length := by omega
      have hpow : 2 ^ (n + 3) ≤ 2 ^ (ofDyadicIdx outerN).length := Nat.pow_le_pow_right (by omega) hge
      have h4 : 2 ^ (n + 3) = 4 * outerN := by
        have h22 : (2 : Nat) ^ 2 = 4 := by decide
        dsimp only [outerN]
        rw [show n + 3 = (n + 1) + 2 by omega, Nat.pow_add 2 (n + 1) 2, h22]; omega
      have hpos : 1 ≤ outerN := Nat.one_le_two_pow
      omega
    have hdxLt : dyadicIdx x < outerN := by
      have hb := (dyadicIdx_bounds x).2
      dsimp only [outerN, n]; omega
    have hSndL : (sndWord (fstWord ((List.replicate outerN true).foldl (diagOuterStep x)
        (pairWord (pairWord [] [false]) (pairWord [] []))))).length = 1 := by
      rw [hFinalSpec.2.2.1 hdxLt]; rfl
    have hRightL : (sndWord ((List.replicate outerN true).foldl (diagOuterStep x)
        (pairWord (pairWord [] [false]) (pairWord [] [])))).length ≤ 2 * outerN + n + 4 := by
      rw [hFinalSpec.2.1]
      have hH := (stageState_invariants outerN).2.1
      have hC := (stageState_invariants outerN).2.2
      simp [hH]; omega
    conv_lhs => rw [hsEq]
    simp only [pairWord_length, hFinalSpec.1, hSndL]
    omega
  have hdxLt : dyadicIdx x < outerN := by
    have hb := (dyadicIdx_bounds x).2
    dsimp only [outerN, n]; omega
  have hFstTop := EvalTo.unary (op := .fstW) hLoopTop
  have hFstEq : fstWord ((List.replicate outerN true).foldl (diagOuterStep x)
      (pairWord (pairWord [] [false]) (pairWord [] []))) =
      pairWord (ofDyadicIdx outerN) [diagLang x] := by
    have hshape : ∀ (s : Nat),
        let f := (List.replicate s true).foldl (diagOuterStep x)
          (pairWord (pairWord [] [false]) (pairWord [] []))
        fstWord f = pairWord (fstWord (fstWord f)) (sndWord (fstWord f)) := by
      intro s
      cases s with
      | zero => simp
      | succ k => rw [foldl_replicate_succ]; simp [diagOuterStep]
    rw [hshape outerN, hFinalSpec.1, hFinalSpec.2.2.1 hdxLt]
  have hSndTop := EvalTo.unary (op := .sndW) hFstTop
  have hOutVal : evalUnaryOp .sndW (evalUnaryOp .fstW
      ((List.replicate outerN true).foldl (diagOuterStep x)
        (pairWord (pairWord [] [false]) (pairWord [] [])))) = [diagLang x] := by
    simp [evalUnaryOp, hFstEq]
  have hFstLen : (evalUnaryOp .fstW ((List.replicate outerN true).foldl (diagOuterStep x)
      (pairWord (pairWord [] [false]) (pairWord [] [])))).length ≤ 2 * n + 6 := by
    simp only [evalUnaryOp, hFstEq, pairWord_length, List.length_singleton]
    have hWlen : (ofDyadicIdx outerN).length ≤ n + 2 := by
      have hb := (dyadicIdx_bounds (ofDyadicIdx outerN)).1
      rw [dyadicIdx_ofDyadicIdx] at hb
      by_contra hgt
      have hge : n + 3 ≤ (ofDyadicIdx outerN).length := by omega
      have hpow : 2 ^ (n + 3) ≤ 2 ^ (ofDyadicIdx outerN).length := Nat.pow_le_pow_right (by omega) hge
      have h4 : 2 ^ (n + 3) = 4 * outerN := by
        have h22 : (2 : Nat) ^ 2 = 4 := by decide
        dsimp only [outerN]
        rw [show n + 3 = (n + 1) + 2 by omega, Nat.pow_add 2 (n + 1) 2, h22]; omega
      have hpos : 1 ≤ outerN := Nat.one_le_two_pow
      omega
    omega
  refine ⟨[diagLang x], _, ?_,
    by simpa only [diagProg, hOutVal, List.append_nil] using hSndTop,
    headBool_singleton _⟩
  simp only [unaryOpCost, binOpCost, evalBinOp, pairWord_length, List.length_nil,
    List.length_singleton, List.length_replicate] at hsLoop hsIter ⊢
  exact diagProg_bound_arith n sIter sLoop _ _ hsIter hsLoop hFinalLen hFstLen

/-- **Hemaspaandra–Zimand Existence Theorem (`hz96_exists_strongly_p_bi_immune_in_exp`):**
there exists a language `L ∈ InEXP` (`DTIME(2^{O(n)})`) that is strongly `P`-bi-immune. -/
theorem hz96_exists_strongly_p_bi_immune_in_exp :
    ∃ L : Lang, InEXP L ∧ IsStronglyPBiImmune L :=
  ⟨diagLang, diagLang_inEXP, diagLang_strongly_p_bi_immune⟩

/-! ## Section 4: Unconditional Non-Strong-Self-Reducibility Corollary in `EXP` -/

/-- **Unconditional Non-Strong-Self-Reducibility in `EXP`:**
there exists an explicit language `L ∈ InEXP` that is strongly `P`-bi-immune and therefore admits
neither an adaptive ultra-short strong self-reduction (`IsAdaptiveStrongSelfRed`), nor a
logarithmic-shrinkage `k-tt` self-reduction (`IsBTTLogSelfRed k`) for any `k`, nor a paddable
cylinder structure (`IsPaddableCylinder`). -/
theorem hz96_exp_not_all_strongly_self_reducible :
    ∃ L : Lang,
      InEXP L ∧
      IsStronglyPBiImmune L ∧
      ¬ IsAdaptiveStrongSelfRed L ∧
      (∀ k : Nat, ¬ IsBTTLogSelfRed k L) ∧
      IsEmpty (IsPaddableCylinder L) := by
  refine ⟨diagLang, diagLang_inEXP, diagLang_strongly_p_bi_immune, ?_, ?_, ?_⟩
  · intro hAd
    exact hz96_adaptive_strong_self_red_not_strongly_bi_immune hAd diagLang_strongly_p_bi_immune
  · intro k hBTT
    exact hz96_btt_log_self_red_not_strongly_bi_immune hBTT diagLang_strongly_p_bi_immune
  · exact ⟨fun hCyl => paddableCylinder_not_strongly_p_bi_immune hCyl diagLang_strongly_p_bi_immune⟩

/-- Direct corollary alias emphasizing that `InEXP` contains a language lacking both adaptive and
bounded truth-table strong self-reducibility. -/
theorem hz96_exp_contains_non_strongly_self_reducible :
    ∃ L : Lang, InEXP L ∧ ¬ IsAdaptiveStrongSelfRed L ∧ ∀ k : Nat, ¬ IsBTTLogSelfRed k L := by
  rcases hz96_exp_not_all_strongly_self_reducible with ⟨L, hExp, _, hAd, hBTT, _⟩
  exact ⟨L, hExp, hAd, hBTT⟩

/-! ## Section 5: Sharpness Separations (`P`-Immune ⊋ `P`-Bi-Immune ⊋ Strongly `P`-Bi-Immune) -/

/-- A language `L` is length-1 sparse (`IsAtMostOnePerLength L`) if at most one word of each length
belongs to `L`. -/
def IsAtMostOnePerLength (L : Lang) : Prop :=
  ∀ x y : Word, x.length = y.length → L x = true → L y = true → x = y

/-- Sparse tally restriction of `diagLang`: accepts `x` iff `x = 1^{|x|}` and `diagLang x = true`. -/
def sparseDiag (x : Word) : Bool :=
  (x == List.replicate x.length true) && diagLang x

/-- The tally language `{1^n | n ∈ ℕ}` belongs to `InP`. -/
theorem inP_allTrue : InP (fun x : Word => x == List.replicate x.length true) :=
  inP_eq_polyFn polyFn_id polyFn_replicateTrue

/-- The prefix language `{00} · {0, 1}^*` belongs to `InP`. -/
def prefix00 (x : Word) : Bool :=
  match x with
  | false :: false :: _ => true
  | _ => false

/-- `prefix00` belongs to `InP`. -/
theorem inP_prefix00 : InP prefix00 := by
  let pInner : HZProg :=
    .ite (.var 0) (.const [false])
      (.letE (.unary .tailW (.var 0))
        (.ite (.unary .isNil (.var 0)) (.const [false])
          (.ite (.var 0) (.const [false]) (.const [true]))))
  let pTailBody : HZProg :=
    .ite (.unary .isNil (.var 0)) (.const [false])
      (.ite (.var 0) (.const [false]) (.const [true]))
  let p : HZProg := .ite (.unary .isNil (.var 0)) (.const [false]) pInner
  refine ⟨p, PolyBound.const 20, by simp [p, pInner, OracleFree], fun x => ?_⟩
  cases x with
  | nil =>
      have h0 := EvalTo.unary (op := .isNil) (EvalTo.var (fun _ => false) [[]] 0)
      have ht := EvalTo.ite_true (f := pInner) h0 rfl (EvalTo.const (fun _ => false) [[]] [false])
      refine ⟨[false], _, ?_, by simpa [p, List.append_nil] using ht, rfl⟩
      simp [PolyBound.const, PolyBound.eval, unaryOpCost]
  | cons b1 xs =>
      have h0 := EvalTo.unary (op := .isNil) (EvalTo.var (fun _ => false) [b1 :: xs] 0)
      cases b1 with
      | true =>
          have h1 := EvalTo.ite_true (f := .letE (.unary .tailW (.var 0)) pTailBody)
            (EvalTo.var (fun _ => false) [true :: xs] 0) rfl
            (EvalTo.const (fun _ => false) [true :: xs] [false])
          have htot := EvalTo.ite_false (t := .const [false]) h0 rfl h1
          refine ⟨[false], _, ?_, by simpa [p, pInner, pTailBody, List.append_nil] using htot, rfl⟩
          simp [PolyBound.const, PolyBound.eval, unaryOpCost]
      | false =>
          have htail := EvalTo.unary (op := .tailW) (EvalTo.var (fun _ => false) [false :: xs] 0)
          cases xs with
          | nil =>
              have h2 := EvalTo.unary (op := .isNil) (EvalTo.var (fun _ => false) [[], [false]] 0)
              have h3 := EvalTo.ite_true (f := .ite (.var 0) (.const [false]) (.const [true]))
                h2 rfl (EvalTo.const (fun _ => false) [[], [false]] [false])
              have hlet := EvalTo.letE htail h3
              have h1 := EvalTo.ite_false (t := .const [false])
                (EvalTo.var (fun _ => false) [[false]] 0) rfl hlet
              have htot := EvalTo.ite_false (t := .const [false]) h0 rfl h1
              refine ⟨[false], _, ?_,
                by simpa [p, pInner, evalUnaryOp, List.append_nil] using htot, rfl⟩
              simp [PolyBound.const, PolyBound.eval, unaryOpCost]
          | cons b2 ys =>
              have h2 := EvalTo.unary (op := .isNil)
                (EvalTo.var (fun _ => false) [b2 :: ys, false :: b2 :: ys] 0)
              cases b2 with
              | true =>
                  have h3 := EvalTo.ite_true (f := .const [true])
                    (EvalTo.var (fun _ => false) [true :: ys, false :: true :: ys] 0) rfl
                    (EvalTo.const (fun _ => false) [true :: ys, false :: true :: ys] [false])
                  have h4 := EvalTo.ite_false (t := .const [false]) h2 rfl h3
                  have hlet := EvalTo.letE htail h4
                  have h1 := EvalTo.ite_false (t := .const [false])
                    (EvalTo.var (fun _ => false) [false :: true :: ys] 0) rfl hlet
                  have htot := EvalTo.ite_false (t := .const [false]) h0 rfl h1
                  refine ⟨[false], _, ?_,
                    by simpa [p, pInner, evalUnaryOp, List.append_nil] using htot, rfl⟩
                  simp [PolyBound.const, PolyBound.eval, unaryOpCost]
              | false =>
                  have h3 := EvalTo.ite_false (t := .const [false])
                    (EvalTo.var (fun _ => false) [false :: ys, false :: false :: ys] 0) rfl
                    (EvalTo.const (fun _ => false) [false :: ys, false :: false :: ys] [true])
                  have h4 := EvalTo.ite_false (t := .const [false]) h2 rfl h3
                  have hlet := EvalTo.letE htail h4
                  have h1 := EvalTo.ite_false (t := .const [false])
                    (EvalTo.var (fun _ => false) [false :: false :: ys] 0) rfl hlet
                  have htot := EvalTo.ite_false (t := .const [false]) h0 rfl h1
                  refine ⟨[true], _, ?_,
                    by simpa [p, pInner, evalUnaryOp, List.append_nil] using htot, rfl⟩
                  simp [PolyBound.const, PolyBound.eval, unaryOpCost]

/-- Conjunction of an `InP` language with an `InEXP` language remains in `InEXP`. -/
theorem inEXP_and_inP {A L : Lang} (hA : InP A) (hL : InEXP L) :
    InEXP (fun x => A x && L x) := by
  rcases hA with ⟨pA, TA, hofA, hrunA⟩
  rcases TA.le_exp with ⟨cA, hcA⟩
  rcases hL with ⟨pL, cL, hofL, hrunL⟩
  refine ⟨.ite pA pL (.const [false]), max cA cL + 3, ⟨hofA, hofL, trivial⟩, fun x => ?_⟩
  rcases hrunA x with ⟨vA, sA, hsA, hevA, hhbA⟩
  have h1 : sA ≤ 2 ^ (max cA cL * (x.length + 1) + max cA cL) :=
    le_trans hsA (le_trans (hcA x.length)
      (Nat.pow_le_pow_right (by omega) (by have := le_max_left cA cL; nlinarith)))
  cases hAx : A x with
  | true =>
      rcases hrunL x with ⟨vL, sL, hsL, hevL, hhbL⟩
      have h2 : sL ≤ 2 ^ (max cA cL * (x.length + 1) + max cA cL) :=
        le_trans hsL (Nat.pow_le_pow_right (by omega) (by have := le_max_right cA cL; nlinarith))
      rw [hAx] at hhbA
      refine ⟨vL, sA + sL + 1, ?_, by simpa using EvalTo.ite_true hevA hhbA hevL,
        by simp [hAx, hhbL]⟩
      set M := max cA cL
      have hpos : 1 ≤ 2 ^ (M * (x.length + 1) + M) := Nat.one_le_two_pow
      have hpow : 4 * 2 ^ (M * (x.length + 1) + M) ≤ 2 ^ ((M + 3) * (x.length + 1) + (M + 3)) := by
        have h4 : 4 * 2 ^ (M * (x.length + 1) + M) = 2 ^ (M * (x.length + 1) + M + 2) := by
          have h22 : (2 : Nat) ^ 2 = 4 := by decide
          rw [Nat.pow_add 2 (M * (x.length + 1) + M) 2, h22]; omega
        rw [h4]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      omega
  | false =>
      rw [hAx] at hhbA
      refine ⟨[false], sA + 2 + 1, ?_,
        by simpa using EvalTo.ite_false hevA hhbA (EvalTo.const (fun _ => false) [x] [false]),
        by simp [hAx]⟩
      set M := max cA cL
      have hpos : 1 ≤ 2 ^ (M * (x.length + 1) + M) := Nat.one_le_two_pow
      have hpow : 4 * 2 ^ (M * (x.length + 1) + M) ≤ 2 ^ ((M + 3) * (x.length + 1) + (M + 3)) := by
        have h4 : 4 * 2 ^ (M * (x.length + 1) + M) = 2 ^ (M * (x.length + 1) + M + 2) := by
          have h22 : (2 : Nat) ^ 2 = 4 := by decide
          rw [Nat.pow_add 2 (M * (x.length + 1) + M) 2, h22]; omega
        rw [h4]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      omega

/-- **Sharpness 1 (`P`-Immune ⊋ `P`-Bi-Immune via Sparse Tally Slice):**
`sparseDiag` belongs to `InEXP`, contains at most one word per length (`IsAtMostOnePerLength`),
is `P`-immune (`IsPImmune sparseDiag`), yet its complement contains the infinite `InP` language
`{00} · {0, 1}^*`, so `¬ IsPBiImmune sparseDiag`. -/
theorem sparse_p_immune_not_bi_immune_in_exp :
    InEXP sparseDiag ∧
    IsAtMostOnePerLength sparseDiag ∧
    IsPImmune sparseDiag ∧
    SubsetLang prefix00 (complLang sparseDiag) ∧
    ¬ IsPBiImmune sparseDiag := by
  have hExp : InEXP sparseDiag := inEXP_and_inP inP_allTrue diagLang_inEXP
  have hSparse : IsAtMostOnePerLength sparseDiag := by
    intro x y hlen hx hy
    simp only [sparseDiag, Bool.and_eq_true, beq_iff_eq] at hx hy
    rw [hx.1, hy.1, hlen]
  have hInf : IsInfiniteLang sparseDiag := by
    intro N
    by_contra hnone
    push Not at hnone
    let tailTally : Lang := fun x =>
      (!decide (x.length < N)) && (x == List.replicate x.length true)
    have hP : InP tailTally := inP_and (inP_compl (inP_length_lt N)) inP_allTrue
    have hInfT : IsInfiniteLang tailTally := fun M =>
      ⟨List.replicate (max M N) true, by simp, by
        simp only [tailTally, List.length_replicate, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, beq_self_eq_true, and_true]
        omega⟩
    have hSub : SubsetLang tailTally (complLang diagLang) := by
      intro x hx
      simp only [tailTally, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        beq_iff_eq] at hx
      have hge : N ≤ x.length := by omega
      have hF : sparseDiag x = false := by
        cases hs : sparseDiag x
        · rfl
        · exact False.elim (hnone x hge hs)
      simp only [sparseDiag, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hF
      have hdf : diagLang x = false := by
        rcases hF with hne | hdf
        · exact False.elim (hne hx.2)
        · exact hdf
      simp [complLang, hdf]
    exact diagLang_strongly_p_bi_immune.1.2.2 tailTally hP hInfT hSub
  have hImm : IsPImmune sparseDiag := by
    refine ⟨hInf, fun A hAP hAinf hAsub => ?_⟩
    apply diagLang_strongly_p_bi_immune.1.1.2 A hAP hAinf
    intro x hx
    have hs := hAsub x hx
    simp only [sparseDiag, Bool.and_eq_true] at hs
    exact hs.2
  have hPrefSub : SubsetLang prefix00 (complLang sparseDiag) := by
    intro x hx
    cases x with
    | nil => simp [prefix00] at hx
    | cons b1 xs =>
        cases b1 with
        | true => simp [prefix00] at hx
        | false =>
            simp [complLang, sparseDiag, List.replicate_succ]
  have hPrefInf : IsInfiniteLang prefix00 := fun N =>
    ⟨false :: false :: List.replicate N false, by simp; omega, rfl⟩
  have hNotBi : ¬ IsPBiImmune sparseDiag := fun hBi =>
    hBi.2.2 prefix00 inP_prefix00 hPrefInf hPrefSub
  exact ⟨hExp, hSparse, hImm, hPrefSub, hNotBi⟩

/-- Bit-insensitive double of `diagLang`: `doubleDiag [] = false`, `doubleDiag (_ :: rest) = diagLang rest`. -/
def doubleDiag : Lang
  | [] => false
  | _ :: rest => diagLang rest

/-- `doubleDiag` belongs to `InEXP`. -/
theorem doubleDiag_inEXP : InEXP doubleDiag := by
  rcases diagLang_inEXP with ⟨p, c, hof, hrun⟩
  let q : HZProg := .ite (.unary .isNil (.var 0)) (.const [false])
    (.letE (.unary .tailW (.var 0)) (shiftProg 1 1 p))
  refine ⟨q, c + 2, ⟨trivial, trivial, trivial, shiftProg_oracleFree 1 1 p hof⟩, fun x => ?_⟩
  cases x with
  | nil =>
      have h0 := EvalTo.unary (op := .isNil) (EvalTo.var (fun _ => false) [[]] 0)
      have htot := EvalTo.ite_true (f := .letE (.unary .tailW (.var 0)) (shiftProg 1 1 p))
        h0 rfl (EvalTo.const (fun _ => false) [[]] [false])
      refine ⟨[false], _, ?_, by simpa [q, List.append_nil] using htot, rfl⟩
      have h4 : 4 ≤ 2 ^ 2 := by decide
      have hle : 2 ^ 2 ≤ 2 ^ ((c + 2) * (0 + 1) + (c + 2)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      simp only [unaryOpCost, List.length_nil, List.length_singleton] at *
      have h8 : 8 ≤ 2 ^ ((c + 2) * (0 + 1) + (c + 2)) := by
        have h3 : (2 : Nat) ^ 3 = 8 := by decide
        have hle3 : 2 ^ 3 ≤ 2 ^ ((c + 2) * (0 + 1) + (c + 2)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
  | cons b rest =>
      have h0 := EvalTo.unary (op := .isNil) (EvalTo.var (fun _ => false) [b :: rest] 0)
      have htail := EvalTo.unary (op := .tailW) (EvalTo.var (fun _ => false) [b :: rest] 0)
      rcases hrun rest with ⟨v, s, hs, hev, hhb⟩
      have hev' : EvalTo (fun _ => false) (shiftProg 1 1 p) [rest, b :: rest] v s [] := by
        unfold EvalTo
        have h := evalHZ_extend_env (O := fun _ => false) p rest [b :: rest] s
        simpa using h.trans hev
      have htot := EvalTo.ite_false (t := .const [false]) h0 rfl (EvalTo.letE htail hev')
      refine ⟨v, _, ?_, by simpa [q, evalUnaryOp, List.append_nil] using htot,
        by simpa [doubleDiag] using hhb⟩
      have hpos : 1 ≤ 2 ^ (c * (rest.length + 1) + c) := Nat.one_le_two_pow
      have hle : 8 * 2 ^ (c * (rest.length + 1) + c) ≤
          2 ^ ((c + 2) * (rest.length + 1 + 1) + (c + 2)) := by
        have h23 : (2 : Nat) ^ 3 = 8 := by decide
        have h8 : 8 * 2 ^ (c * (rest.length + 1) + c) =
            2 ^ (c * (rest.length + 1) + c + 3) := by
          rw [Nat.pow_add 2 (c * (rest.length + 1) + c) 3, h23]; omega
        rw [h8]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      simp only [unaryOpCost, List.length_cons]
      omega

/-- **Sharpness 2 (`P`-Bi-Immune ⊋ Strongly `P`-Bi-Immune):**
`doubleDiag` belongs to `InEXP` and is `P`-bi-immune, yet admits an infinite `InP`
pair-equivalence relation (`(false :: w, true :: w)`), so `¬ IsStronglyPBiImmune doubleDiag`. -/
theorem p_bi_immune_not_strongly_bi_immune_in_exp :
    InEXP doubleDiag ∧ IsPBiImmune doubleDiag ∧ ¬ IsStronglyPBiImmune doubleDiag := by
  have hBi : IsPBiImmune doubleDiag := by
    apply isPBiImmune_of_no_infinite_p_subsets
    · intro A hAP hAinf hAsub
      let A' : Lang := fun w => A (false :: w) || A (true :: w)
      have hA'P : InP A' :=
        inP_or (inP_precomp hAP (polyFn_consBit false polyFn_id))
          (inP_precomp hAP (polyFn_consBit true polyFn_id))
      have hA'inf : IsInfiniteLang A' := fun N => by
        rcases hAinf (N + 1) with ⟨x, hxLen, hxA⟩
        cases x with
        | nil => simp at hxLen
        | cons b rest =>
            refine ⟨rest, by simp at hxLen; omega, ?_⟩
            cases b <;> simp [A', hxA]
      have hA'sub : SubsetLang A' diagLang := by
        intro w hw
        simp only [A', Bool.or_eq_true] at hw
        rcases hw with h0 | h1
        · simpa [doubleDiag] using hAsub (false :: w) h0
        · simpa [doubleDiag] using hAsub (true :: w) h1
      exact diagLang_strongly_p_bi_immune.1.1.2 A' hA'P hA'inf hA'sub
    · intro A hAP hAinf hAsub
      let A' : Lang := fun w => A (false :: w) || A (true :: w)
      have hA'P : InP A' :=
        inP_or (inP_precomp hAP (polyFn_consBit false polyFn_id))
          (inP_precomp hAP (polyFn_consBit true polyFn_id))
      have hA'inf : IsInfiniteLang A' := fun N => by
        rcases hAinf (N + 1) with ⟨x, hxLen, hxA⟩
        cases x with
        | nil => simp at hxLen
        | cons b rest =>
            refine ⟨rest, by simp at hxLen; omega, ?_⟩
            cases b <;> simp [A', hxA]
      have hA'sub : SubsetLang A' (complLang diagLang) := by
        intro w hw
        simp only [A', Bool.or_eq_true] at hw
        rcases hw with h0 | h1
        · simpa [complLang, doubleDiag] using hAsub (false :: w) h0
        · simpa [complLang, doubleDiag] using hAsub (true :: w) h1
      exact diagLang_strongly_p_bi_immune.1.2.2 A' hA'P hA'inf hA'sub
  have hNotStrong : ¬ IsStronglyPBiImmune doubleDiag := by
    intro hS
    apply hS.2.1
    let R : Lang := fun z =>
      (!(fstWord z == sndWord z)) &&
      (!(fstWord z == [])) &&
      (!(sndWord z == [])) &&
      ((fstWord z).tail == (sndWord z).tail)
    have hTailP : PolyFn (fun w : Word => w.tail) :=
      ⟨.unary .tailW (.var 0), PolyBound.const 2, trivial, fun w =>
        ⟨1 + 0 + 1, by simp [PolyBound.const, PolyBound.eval],
         by simpa [evalUnaryOp, unaryOpCost] using
           EvalTo.unary (op := .tailW) (EvalTo.var (fun _ => false) [w] 0)⟩⟩
    have hRP : InP R :=
      inP_and
        (inP_and
          (inP_and (inP_compl (inP_eq_polyFn polyFn_fst polyFn_snd))
            (inP_compl (inP_eq_polyFn polyFn_fst (polyFn_const []))))
          (inP_compl (inP_eq_polyFn polyFn_snd (polyFn_const []))))
        (inP_eq_polyFn (polyFn_comp hTailP polyFn_fst) (polyFn_comp hTailP polyFn_snd))
    refine ⟨R, hRP, ?_, ?_⟩
    · intro x y hR
      simp only [R, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, beq_iff_eq] at hR
      rcases hR with ⟨⟨⟨hne, hxne⟩, hyne⟩, htail⟩
      refine ⟨hne, ?_⟩
      cases x with
      | nil => exact False.elim (hxne rfl)
      | cons bx rx =>
          cases y with
          | nil => exact False.elim (hyne rfl)
          | cons by_ ry =>
              simp only [List.tail_cons] at htail
              simp [doubleDiag, htail]
    · intro N
      let w := List.replicate N false
      refine ⟨false :: w, true :: w, by simp [w], ?_⟩
      simp [R]
  exact ⟨doubleDiag_inEXP, hBi, hNotStrong⟩

/-! ## Section 6: Finite `decide` Pigeonhole Witnesses -/

/-- Decidable evaluation of a unary Boolean profile code `c : Fin 4` on oracle bit `b : Bool`. -/
def evalUnaryProfile (c : Fin 4) (b : Bool) : Bool :=
  match c.val with
  | 0 => false
  | 1 => b
  | 2 => !b
  | _ => true

/-- Index lookup into a 5-tuple of values `(a0, a1, a2, a3, a4)`. -/
def tuple5At {α : Type} (a0 a1 a2 a3 a4 : α) : Fin 5 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4

/-- **Profile Pigeonhole Witness (`|U| = 1`, `4` Unary Profiles, `5` Inputs — `decide`):**
every 5-tuple of unary Boolean profile codes in `Fin 4` contains two indices `i < j` agreeing
identically on every oracle bit `b : Bool`, verified directly by `decide`. -/
theorem profile_pigeonhole_tuple5_decide :
    ∀ a0 a1 a2 a3 a4 : Fin 4, ∃ i j : Fin 5, i < j ∧
      ∀ b : Bool,
        evalUnaryProfile (tuple5At a0 a1 a2 a3 a4 i) b =
        evalUnaryProfile (tuple5At a0 a1 a2 a3 a4 j) b := by
  decide

/-- **Profile Pigeonhole Witness (`|U| = 1`, `4` Unary Profiles, `5` Inputs — Function Form):**
every assignment `f : Fin 5 → Fin 4` forces two distinct inputs `i < j` to have identical unary
oracle profiles. -/
theorem profile_pigeonhole_five_inputs_decide :
    ∀ f : Fin 5 → Fin 4, ∃ i j : Fin 5, i < j ∧
      ∀ b : Bool, evalUnaryProfile (f i) b = evalUnaryProfile (f j) b := by
  intro f
  rcases profile_pigeonhole_tuple5_decide (f 0) (f 1) (f 2) (f 3) (f 4) with ⟨i, j, hij, heq⟩
  have hAt : ∀ k : Fin 5, tuple5At (f 0) (f 1) (f 2) (f 3) (f 4) k = f k := by
    intro k
    rcases k with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  exact ⟨i, j, hij, fun b => by simpa [hAt i, hAt j] using heq b⟩

/-- Concrete `1-tt` self-reduction generator on `{0, 1}^4` (`16` inputs) querying a single word of
length `≤ 1` (`3` candidate queries: `[]`, `[false]`, `[true]`) combined with one of the `4` unary
truth tables (`3 * 4 = 12 < 16` canonical forms). -/
def sampleOneTTGen (x : Fin 16) : Fin 3 × Fin 4 :=
  (⟨x.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨(x.val / 3) % 4, Nat.mod_lt _ (by decide)⟩)

/-- **Concrete `1-tt` Formula Collision Witness (`16` Length-`4` Inputs Over `12` Forms):**
deterministic scan locates distinct colliding inputs `i < j` (`i = 0`, `j = 12`) whose `1-tt`
canonical forms match identically, forcing equal language membership under every oracle `O`,
verified directly by `decide`. -/
theorem sampleOneTT_collision_decide :
    ∃ i j : Fin 16, i < j ∧
      sampleOneTTGen i = sampleOneTTGen j ∧
      ∀ O : Fin 3 → Bool,
        evalUnaryProfile (sampleOneTTGen i).2 (O (sampleOneTTGen i).1) =
        evalUnaryProfile (sampleOneTTGen j).2 (O (sampleOneTTGen j).1) := by
  decide

/-- **Universal `1-tt` Pigeonhole Witness (`|U| = 1`, `4` Forms, `5` Inputs — `decide`):**
every 5-tuple of `1-tt` forms in `Fin 1 × Fin 4` collides on some `i < j`, forcing identical
evaluation under every oracle, verified directly by `decide`. -/
theorem oneTT_pigeonhole_tuple5_decide :
    ∀ g0 g1 g2 g3 g4 : Fin 1 × Fin 4, ∃ i j : Fin 5, i < j ∧
      tuple5At g0 g1 g2 g3 g4 i = tuple5At g0 g1 g2 g3 g4 j ∧
      ∀ b : Bool,
        evalUnaryProfile (tuple5At g0 g1 g2 g3 g4 i).2 b =
        evalUnaryProfile (tuple5At g0 g1 g2 g3 g4 j).2 b := by
  decide

/-- **Universal `1-tt` Pigeonhole Witness (`|U| = 1`, `4` Forms, `5` Inputs — Function Form):**
every `1-tt` generator `g : Fin 5 → Fin 1 × Fin 4` collides on some `i < j`, forcing identical
evaluation under every oracle `O : Fin 1 → Bool`. -/
theorem oneTT_pigeonhole_five_inputs_decide :
    ∀ g : Fin 5 → Fin 1 × Fin 4, ∃ i j : Fin 5, i < j ∧
      g i = g j ∧
      ∀ O : Fin 1 → Bool,
        evalUnaryProfile (g i).2 (O (g i).1) = evalUnaryProfile (g j).2 (O (g j).1) := by
  intro g
  rcases oneTT_pigeonhole_tuple5_decide (g 0) (g 1) (g 2) (g 3) (g 4) with ⟨i, j, hij, hge, hev⟩
  have hAt : ∀ k : Fin 5, tuple5At (g 0) (g 1) (g 2) (g 3) (g 4) k = g k := by
    intro k
    rcases k with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
  rw [hAt i, hAt j] at hge hev
  exact ⟨i, j, hij, hge, fun O => by rw [hge]⟩

end PNP.HZ96ExpBiImmuneExistenceAndSharpnessTheorem
