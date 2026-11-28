import PNP.HeytingFPBinaryBridgeCore

/-!
# Bidirectional `WordExpr ↔ BinaryMachine` Equivalence and Physical Heyting Refutation Lattice

This module completes the bidirectional polynomial-time equivalence between pure functional
`WordExpr` programs (`CorePolyTimeFn`) and physical clocked `BinaryMachine` transducers
(`BMPolyTimeFn`), building on `PNP.HeytingFPBinaryBridgeCore`, and lifts the main theorems of
`PNP.HeytingRefutationLattice` directly onto physical `BinaryMachine` `FP` with zero dependence
on `OracleRAM`.

## Main Components

1. **Word-Register Arithmetic & Pairing Gadgets (`Section 4b`):**
   Implements word equality (`eqWordR`), binary successor (`incBinR`), binary length (`binLenR`),
   self-delimiting pairing (`pairWordR`), and unpairing (`unpairWordR`) in `RProg 12`.
2. **Direction 2 (`CoreWordExpr → BinaryMachine`) & Universal Simulator (`Section 5`):**
   Compiles every pure functional `WordExpr` into `RProg 12` (`compileCoreExpr`), establishing
   `coreWordExpr_to_bm_polyTimeFn` and the exact bidirectional characterization
   `corePolyTimeFn_iff_bmPolyTimeFn : CorePolyTimeFn f ↔ BMPolyTimeFn f`, full closure properties
   of `BMPolyTimeFn`, the physical universal clocked simulator `evalBMCodeBounded`
   (`bmPolyTimeFn_evalBMCodeBounded`), and the prefix-specializer `prependPrefixBM`
   (`bmPolyTimeFn_encBMProg_prepend`).
3. **Physical `BinaryMachine` Heyting Refutation Lattice (`Section 6`):**
   Defines `BMVerifiableSearchProblem`, `bmSearchImplDeg`, `bmSearchNegDeg`, and `BMSearchIdeal`
   with its choice-free `HeytingAlgebra` instance, proving:
   - `bm_verifiable_searchMeet_le_iff_exists_searchImplDeg` and
     `bm_reduces_to_both_and_refute_implies_bm_fp`;
   - `bm_ipc_sound_on_search_lattice`, `bm_constructive_search_or_refute_window_dichotomy`, and
     `bm_search_or_refute_in_fp_poly_io`;
   - unconditional physical refutation failure `bm_diagSearch_negDeg_not_inBMFP` (for all degrees
     `d : Nat` via the hardcoded lookup machine `bmDiagLookupBM`), `bm_lem_fails_on_search_lattice`,
     `bm_peirce_fails_on_search_lattice`, and the unified synthesis
     `bm_heyting_search_lattice_synthesis`.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HeytingFPBinaryBridge

open PNP.BinaryBlock
open PNP.BinaryTapeCongruence
open PNP.ClockedSearch
open PNP.HeytingRefutationLattice

/-! ## Section 4b: Word-Register Arithmetic & Self-Delimiting Pairing Gadgets -/

section RegisterWordGadgets

private def r0 : Fin 12 := 0
private def r1 : Fin 12 := 1
private def r2 : Fin 12 := 2
private def r3 : Fin 12 := 3
private def r4 : Fin 12 := 4
private def r5 : Fin 12 := 5
private def r6 : Fin 12 := 6
private def r7 : Fin 12 := 7
private def r8 : Fin 12 := 8
private def r9 : Fin 12 := 9
private def r10 : Fin 12 := 10
private def r11 : Fin 12 := 11

private def set4 (s : RState 12) (a b c d : Word) : RState 12 :=
  fun i => if i = r0 then a else if i = r1 then b else if i = r2 then c else if i = r3 then d else s i
private def baseLen4 (s : RState 12) : Nat := rtotalLen (set4 s [] [] [] [])

private theorem set4_r0 (s : RState 12) (a b c d : Word) : set4 s a b c d r0 = a := rfl
private theorem set4_r1 (s : RState 12) (a b c d : Word) : set4 s a b c d r1 = b := rfl
private theorem set4_r2 (s : RState 12) (a b c d : Word) : set4 s a b c d r2 = c := rfl
private theorem set4_r3 (s : RState 12) (a b c d : Word) : set4 s a b c d r3 = d := rfl
private theorem supd_set4_0 (s : RState 12) (a b c d x : Word) : supd (set4 s a b c d) r0 x = set4 s x b c d := by
  funext i; unfold supd set4; by_cases h : i = r0 <;> simp [h]
private theorem supd_set4_1 (s : RState 12) (a b c d x : Word) : supd (set4 s a b c d) r1 x = set4 s a x c d := by
  funext i; unfold supd set4; by_cases h1 : i = r1
  · subst h1; rfl
  · simp [h1]
private theorem supd_set4_2 (s : RState 12) (a b c d x : Word) : supd (set4 s a b c d) r2 x = set4 s a b x d := by
  funext i; unfold supd set4; by_cases h2 : i = r2
  · subst h2; rfl
  · simp [h2]
private theorem supd_set4_3 (s : RState 12) (a b c d x : Word) : supd (set4 s a b c d) r3 x = set4 s a b c x := by
  funext i; unfold supd set4; by_cases h3 : i = r3
  · subst h3; rfl
  · simp [h3]
private theorem set4_self (s : RState 12) : set4 s (s r0) (s r1) (s r2) (s r3) = s := by
  funext i; unfold set4; split_ifs with h0 h1 h2 h3
  · subst h0; rfl
  · subst h1; rfl
  · subst h2; rfl
  · subst h3; rfl
  · rfl
private theorem rtotalLen_set4 (s : RState 12) (a b c d : Word) :
    rtotalLen (set4 s a b c d) = baseLen4 s + a.length + b.length + c.length + d.length := by
  have h1 := totalLen_supd (set4 s [] [] [] []) r0 a; rw [supd_set4_0, set4_r0] at h1
  have h2 := totalLen_supd (set4 s a [] [] []) r1 b; rw [supd_set4_1, set4_r1] at h2
  have h3 := totalLen_supd (set4 s a b [] []) r2 c; rw [supd_set4_2, set4_r2] at h3
  have h4 := totalLen_supd (set4 s a b c []) r3 d; rw [supd_set4_3, set4_r3] at h4
  change totalLen (set4 s a b c d) = totalLen (set4 s [] [] [] []) + a.length + b.length + c.length + d.length
  simp only [List.length_nil] at h1 h2 h3 h4; omega

/-- Word equality gadget on `RProg 12`: compares `r0` and `r1` using scratch `r2`, leaving
`[w0 == w1]` in `r0` and `[]` in `r1, r2`. -/
def eqWordR : RProg 12 :=
  .seq (.pushBit r2 true) <|
  .seq (.whilePop r0 (.popBit r1 (.clear r2) .nop (.clear r2)) (.popBit r1 (.clear r2) (.clear r2) .nop)) <|
  .seq (.seq (.popBit r1 .nop (.clear r2) (.clear r2)) (.clear r1))
    (.popBit r2 (.pushBit r0 false) (.pushBit r0 true) (.pushBit r0 true))

private theorem eqWordR_run (s : RState 12) (w0 w1 : Word) :
    RRun eqWordR (set4 s w0 w1 [] []) (set4 s [w0 == w1] [] [] [])
      (3 * w0.length + 7) (baseLen4 s + w0.length + w1.length + 2) := by
  let lp := RProg.whilePop r0 (.popBit r1 (.clear r2) .nop (.clear r2)) (.popBit r1 (.clear r2) (.clear r2) .nop)
  have hlp : ∀ (a b fl : Word),
      RRun lp (set4 s a b fl []) (set4 s [] (b.drop a.length) (if a == b.take a.length then fl else []) [])
        (3 * a.length + 1) (baseLen4 s + a.length + b.length + fl.length) := by
    intro a; induction a with
    | nil => intro b fl; simpa [rtotalLen_set4] using RRun.whileNil (r := r0) (p0 := _) (p1 := _) (set4_r0 s [] b fl [])
    | cons x xs ih =>
        intro b fl; cases b with
        | nil =>
            have hb : RRun (if x then .popBit r1 (.clear r2) (.clear r2) .nop else .popBit r1 (.clear r2) .nop (.clear r2))
                (set4 s xs [] fl []) (set4 s xs [] [] []) 2 (baseLen4 s + xs.length + fl.length) := by
              cases x <;> exact (RRun.popBitNil (set4_r1 s xs [] fl [])
                (by simpa [supd_set4_2] using RRun.clear r2 (set4 s xs [] fl []))).mono (by omega)
                (by simp only [rtotalLen_set4, List.length_nil]; omega)
            have hr := ih [] []; simp only [List.drop_nil, List.take_nil, ite_self] at hr
            exact (RRun.whileCons (set4_r0 s (x :: xs) [] fl []) (by rw [supd_set4_0]; exact hb) hr).mono
              (by simp only [List.length_cons]; omega) (by simp only [rtotalLen_set4, List.length_cons, List.length_nil]; omega)
        | cons y ys =>
            let fl' := if x == y then fl else []
            have hfl' : fl'.length ≤ fl.length := by dsimp only [fl']; split_ifs <;> simp
            have hb : RRun (if x then .popBit r1 (.clear r2) (.clear r2) .nop else .popBit r1 (.clear r2) .nop (.clear r2))
                (set4 s xs (y :: ys) fl []) (set4 s xs ys fl' []) 2 (baseLen4 s + xs.length + (y :: ys).length + fl.length) := by
              cases x <;> cases y <;> simp only [fl', beq_self_eq_true, show (false == true) = false from rfl,
                show (true == false) = false from rfl, ↓reduceIte, Bool.false_eq_true]
              · exact (RRun.popBitCons (set4_r1 s xs (false :: ys) fl []) (by rw [supd_set4_1]; exact RRun.nop _)).mono (by omega)
                  (by simp only [rtotalLen_set4, List.length_cons, List.length_nil]; omega)
              · exact (RRun.popBitCons (set4_r1 s xs (true :: ys) fl [])
                  (by rw [supd_set4_1]; simpa [supd_set4_2] using RRun.clear r2 (set4 s xs ys fl []))).mono (by omega)
                  (by simp only [rtotalLen_set4, List.length_cons, List.length_nil]; omega)
              · exact (RRun.popBitCons (set4_r1 s xs (false :: ys) fl [])
                  (by rw [supd_set4_1]; simpa [supd_set4_2] using RRun.clear r2 (set4 s xs ys fl []))).mono (by omega)
                  (by simp only [rtotalLen_set4, List.length_cons, List.length_nil]; omega)
              · exact (RRun.popBitCons (set4_r1 s xs (true :: ys) fl []) (by rw [supd_set4_1]; exact RRun.nop _)).mono (by omega)
                  (by simp only [rtotalLen_set4, List.length_cons, List.length_nil]; omega)
            have hr := ih ys fl'
            have hcond : (if xs == ys.take xs.length then fl' else []) =
              (if (x :: xs) == (y :: ys).take (x :: xs).length then fl else []) := by
              simp only [List.length_cons, List.take_succ_cons, List.cons_beq_cons, fl']
              by_cases hxs : (xs == ys.take xs.length) = true <;> cases x <;> cases y <;> simp [hxs]
            rw [hcond] at hr
            exact (RRun.whileCons (set4_r0 s (x :: xs) (y :: ys) fl []) (by rw [supd_set4_0]; exact hb) hr).mono
              (by simp only [List.length_cons]; omega) (by simp only [rtotalLen_set4, List.length_cons, List.length_nil]; omega)
  have h1 : RRun (.pushBit r2 true) (set4 s w0 w1 [] []) (set4 s w0 w1 [true] []) 1 (baseLen4 s + w0.length + w1.length + 1) := by
    simpa [supd_set4_2, set4_r2, rtotalLen_set4] using RRun.pushBit r2 true (set4 s w0 w1 [] [])
  have h2 := hlp w0 w1 [true]
  have heq_iff : (w0 == w1.take w0.length && (w1.drop w0.length).isEmpty) = (w0 == w1) := by
    by_cases h : w0 = w1; · simp [h]
    · rw [beq_false_of_ne h]; cases h1 : (w0 == w1.take w0.length) <;> cases h2 : (w1.drop w0.length).isEmpty <;> try rfl
      exfalso; apply h; rw [← List.take_append_drop w0.length w1, List.isEmpty_iff.mp h2, List.append_nil]; exact beq_iff_eq.mp h1
  have h34 : RRun (.seq (.popBit r1 .nop (.clear r2) (.clear r2)) (.clear r1))
      (set4 s [] (w1.drop w0.length) (if w0 == w1.take w0.length then [true] else []) [])
      (set4 s [] [] (if w0 == w1 then [true] else []) []) 3 (baseLen4 s + w1.length + 1) := by
    have hdr_le : (w1.drop w0.length).length ≤ w1.length := by simp
    have hfl_le : (if w0 == w1.take w0.length then ([true] : Word) else []).length ≤ 1 := by split_ifs <;> simp
    cases hdr : w1.drop w0.length with
    | nil =>
        have hfl_eq : (if w0 == w1.take w0.length then ([true] : Word) else []) = (if w0 == w1 then [true] else []) := by
          rw [← heq_iff, hdr]; simp
        rw [hfl_eq]
        have hfl_le' : (if w0 == w1 then ([true] : Word) else []).length ≤ 1 := by split_ifs <;> simp
        have hcl : RRun (.clear r1) (set4 s [] [] (if w0 == w1 then [true] else []) []) (set4 s [] []
          (if w0 == w1 then [true] else []) []) 1 (baseLen4 s + w1.length + 1) := by
          simpa [supd_set4_1] using (RRun.clear r1 (set4 s [] [] (if w0 == w1 then [true] else []) [])).mono le_rfl
            (by simp only [rtotalLen_set4, List.length_nil]; omega)
        exact ((RRun.popBitNil (pN := .nop) (p0 := .clear r2) (p1 := .clear r2) (set4_r1 ..) (RRun.nop _)).seq hcl).mono (by omega)
          (by simp only [rtotalLen_set4, List.length_nil]; omega)
    | cons d ds =>
        have hne : (w0 == w1) = false := by rw [← heq_iff, hdr]; simp
        have hp : RRun (.popBit r1 .nop (.clear r2) (.clear r2))
            (set4 s [] (d :: ds) (if w0 == w1.take w0.length then [true] else []) []) (set4 s [] ds [] []) 2 (baseLen4 s + w1.length +
              1) :=
          (RRun.popBitCons (set4_r1 ..)
            (by rw [supd_set4_1]
                cases d <;> simpa [supd_set4_2] using RRun.clear r2 (set4 s [] ds
            (if w0 == w1.take w0.length then [true] else []) []))).mono (by omega)
            (by rw [hdr] at hdr_le; simp only [rtotalLen_set4, List.length_nil, List.length_cons, beq_iff_eq] at hdr_le hfl_le ⊢; omega)
        have hcl : RRun (.clear r1) (set4 s [] ds [] []) (set4 s [] [] (if w0 == w1 then [true] else []) []) 1 (baseLen4 s + w1.length +
          1) := by
          simpa [supd_set4_1, hne] using (RRun.clear r1 (set4 s [] ds [] [])).mono le_rfl
            (by simp only [rtotalLen_set4, List.length_nil]; rw [hdr] at hdr_le; simp only [List.length_cons] at hdr_le; omega)
        exact (hp.seq hcl).mono (by omega) (by omega)
  have h5 : RRun (.popBit r2 (.pushBit r0 false) (.pushBit r0 true) (.pushBit r0 true))
      (set4 s [] [] (if w0 == w1 then [true] else []) []) (set4 s [w0 == w1] [] [] []) 2 (baseLen4 s + 2) := by
    cases he : (w0 == w1)
    · have hp : RRun (.popBit r2 (.pushBit r0 false) (.pushBit r0 true) (.pushBit r0 true)) (set4 s [] [] [] [])
        (set4 s [false] [] [] []) 2 (baseLen4 s + 2) :=
        (RRun.popBitNil (set4_r2 ..) (by simpa [supd_set4_0, set4_r0] using RRun.pushBit r0 false (set4 s [] [] [] []))).mono (by omega)
          (by simp only [rtotalLen_set4, List.length_nil]; omega)
      simpa using hp
    · have hp : RRun (.popBit r2 (.pushBit r0 false) (.pushBit r0 true) (.pushBit r0 true)) (set4 s [] [] [true] [])
        (set4 s [true] [] [] []) 2 (baseLen4 s + 2) :=
        (RRun.popBitCons (set4_r2 ..)
          (by rw [supd_set4_2]; simpa [supd_set4_0, set4_r0] using RRun.pushBit r0 true (set4 s [] [] [] []))).mono (by omega)
          (by simp only [rtotalLen_set4, List.length_nil, List.length_singleton]; omega)
      simpa using hp
  exact (h1.seq (h2.seq (h34.seq h5))).mono (by omega) (by simp only [List.length_singleton]; omega)

/-- LSB-first binary increment matching `WindowCollapseAndMetaComplexity.natToBits`. -/
def incBits : Word → Word
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBits bs

private theorem incBits_natToBits :
    ∀ m : Nat, incBits (WindowCollapseAndMetaComplexity.natToBits m) = WindowCollapseAndMetaComplexity.natToBits (m + 1) := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => simp [incBits, WindowCollapseAndMetaComplexity.natToBits]
      | succ k =>
          rw [WindowCollapseAndMetaComplexity.natToBits, WindowCollapseAndMetaComplexity.natToBits]
          by_cases he : (k + 1) % 2 = 1
          · simp only [he, decide_true, incBits,
              show (k + 2) % 2 = 0 by omega, show ¬ (0 : Nat) = 1 by decide, decide_false, show (k + 2) / 2 = (k + 1) / 2 + 1 by omega]
            rw [ih ((k + 1) / 2) (by omega)]
          · simp only [he, decide_false, incBits, show (k + 2) % 2 = 1 by omega, decide_true, show (k + 2) / 2 = (k + 1) / 2 by omega]

private theorem incBits_len_le : ∀ w : Word, (incBits w).length ≤ w.length + 1
  | [] => le_rfl | false :: _ => Nat.le_succ _ | true :: bs => Nat.succ_le_succ (incBits_len_le bs)

/-- Binary increment gadget on `RProg 12`: replaces `r0` by `incBits (s r0)` using scratch `r1, r2`. -/
def incBinR : RProg 12 :=
  .seq (.pushBit r2 true) <|
  .seq (.whilePop r2
    (.popBit r0 (.pushBit r1 true) (.pushBit r1 true) (.seq (.pushBit r1 false) (.pushBit r2 true)))
    (.popBit r0 (.pushBit r1 true) (.pushBit r1 true) (.seq (.pushBit r1 false) (.pushBit r2 true))))
    (.revMove r1 r0)

private theorem incBinR_run (s : RState 12) (w d : Word) :
    RRun incBinR (set4 s w [] [] d) (set4 s (incBits w) [] [] d)
      (4 * w.length + 6) (baseLen4 s + w.length + d.length + 2) := by
  let step := RProg.popBit r0 (.pushBit r1 true) (.pushBit r1 true) (.seq (.pushBit r1 false) (.pushBit r2 true))
  have hlp : ∀ (a acc : Word),
      RRun (.whilePop r2 step step) (set4 s a acc [true] d)
        (set4 s (a.dropWhile id).tail (((incBits a).take ((a.takeWhile id).length + 1)).reverse ++ acc) [] d)
        (4 * a.length + 4) (baseLen4 s + a.length + acc.length + d.length + 2) := by
    intro a; induction a with
    | nil =>
        intro acc
        have hb : RRun step (set4 s [] acc [] d) (set4 s [] (true :: acc) [] d) 2 (baseLen4 s + acc.length + d.length + 1) :=
          (RRun.popBitNil (set4_r0 s [] acc [] d) (by simpa [supd_set4_1, set4_r1] using RRun.pushBit r1 true (set4 s [] acc [] d))).mono
            (by omega) (by simp only [rtotalLen_set4, List.length_nil]; omega)
        exact (RRun.whileCons (set4_r2 s [] acc [true] d) (by rw [supd_set4_2]; exact hb) (RRun.whileNil (set4_r2 ..))).mono
          (by simp only [List.length_nil]; omega)
          (by simp only [rtotalLen_set4, List.length_nil, List.length_cons, List.length_singleton, List.dropWhile_nil, List.takeWhile_nil,
               incBits, List.tail_nil, List.take_succ_cons, List.take_zero, List.reverse_singleton, List.singleton_append]; omega)
    | cons b bs ih =>
        intro acc; cases b with
        | false =>
            have hb : RRun step (set4 s (false :: bs) acc [] d) (set4 s bs (true :: acc) [] d) 2 (baseLen4 s + (false :: bs).length +
              acc.length + d.length + 1) :=
              (RRun.popBitCons (set4_r0 s (false :: bs) acc [] d)
                (by rw [supd_set4_0]; simpa [supd_set4_1, set4_r1] using RRun.pushBit r1 true (set4 s bs acc [] d))).mono (by omega)
                (by simp only [rtotalLen_set4, List.length_cons, List.length_nil]; omega)
            have hw : RRun (.whilePop r2 step step) (set4 s (false :: bs) acc [true] d) (set4 s bs (true :: acc) [] d)
                (4 * (false :: bs).length + 4) (baseLen4 s + (false :: bs).length + acc.length + d.length + 2) :=
              (RRun.whileCons (set4_r2 s (false :: bs) acc [true] d) (by rw [supd_set4_2]; exact hb) (RRun.whileNil (set4_r2 ..))).mono
                (by simp only [List.length_cons]; omega)
                (by simp only [rtotalLen_set4, List.length_cons, List.length_nil, List.length_singleton]; omega)
            simpa only [incBits, List.dropWhile_cons, List.takeWhile_cons, id_eq, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
              List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero, List.reverse_singleton, List.singleton_append] using hw
        | true =>
            have hb : RRun step (set4 s (true :: bs) acc [] d) (set4 s bs (false :: acc) [true] d) 3 (baseLen4 s + (true :: bs).length +
              acc.length + d.length + 1) := by
              have hp1 : RRun (.pushBit r1 false) (set4 s bs acc [] d) (set4 s bs (false :: acc) [] d) 1 (baseLen4 s + bs.length +
                acc.length + d.length + 1) :=
                RRun.mono (by simpa [supd_set4_1, set4_r1] using RRun.pushBit r1 false (set4 s bs acc [] d)) le_rfl
                  (by simp only [rtotalLen_set4, List.length_nil]; omega)
              have hp2 : RRun (.pushBit r2 true) (set4 s bs (false :: acc) [] d) (set4 s bs (false :: acc) [true] d) 1 (baseLen4 s +
                bs.length + acc.length + d.length + 2) :=
                RRun.mono (by simpa [supd_set4_2, set4_r2] using RRun.pushBit r2 true (set4 s bs (false :: acc) [] d)) le_rfl
                  (by simp only [rtotalLen_set4, List.length_cons, List.length_nil]; omega)
              exact (RRun.popBitCons (set4_r0 s (true :: bs) acc [] d) (by rw [supd_set4_0]; exact hp1.seq hp2)).mono (by omega)
                (by simp only [rtotalLen_set4, List.length_cons, List.length_nil]; omega)
            have hr := ih (false :: acc)
            have hw : RRun (.whilePop r2 step step) (set4 s (true :: bs) acc [true] d)
                (set4 s (bs.dropWhile id).tail (((incBits bs).take ((bs.takeWhile id).length + 1)).reverse ++ false :: acc) [] d)
                (4 * (true :: bs).length + 4) (baseLen4 s + (true :: bs).length + acc.length + d.length + 2) :=
              (RRun.whileCons (set4_r2 s (true :: bs) acc [true] d) (by rw [supd_set4_2]; exact hb) hr).mono
                (by simp only [List.length_cons]; omega)
                (by simp only [rtotalLen_set4, List.length_cons, List.length_nil, List.length_singleton]; omega)
            simpa only [incBits, List.dropWhile_cons, List.takeWhile_cons, id_eq, ↓reduceIte, List.length_cons, List.take_succ_cons,
              List.reverse_cons, List.append_assoc, List.singleton_append] using hw
  have hsp : ∀ a : Word, (incBits a).take ((a.takeWhile id).length + 1) ++ (a.dropWhile id).tail = incBits a := by
    intro a; induction a with | nil => rfl | cons b bs ih => cases b <;> simp [incBits, ih]
  have h1 : RRun (.pushBit r2 true) (set4 s w [] [] d) (set4 s w [] [true] d) 1 (baseLen4 s + w.length + d.length + 1) := by
    simpa [supd_set4_2, set4_r2, rtotalLen_set4] using RRun.pushBit r2 true (set4 s w [] [] d)
  have h2 := hlp w []
  have h3 := RRun.revMove (show r1 ≠ r0 by decide) (set4 s (w.dropWhile id).tail (((incBits w).take ((w.takeWhile id).length +
    1)).reverse ++ []) [] d)
  simp only [List.append_nil, supd_set4_0, supd_set4_1, set4_r0, set4_r1, List.reverse_reverse, hsp, rtotalLen_set4,
    List.length_nil] at h2 h3
  have hle := incBits_len_le w; have hspl := congrArg List.length (hsp w); simp only [List.length_append] at hspl
  exact (h1.seq (h2.seq h3)).mono (by omega) (by simp only [List.length_reverse]; omega)

/-- Binary length gadget on `RProg 12`: replaces `r0` by `natToBits (s r0).length` using scratch `r1, r2, r3`. -/
def binLenR : RProg 12 := .seq (.revMove r0 r3) (.whilePop r3 incBinR incBinR)

private theorem binLenR_run (s : RState 12) (w : Word) :
    RRun binLenR (set4 s w [] [] []) (set4 s (WindowCollapseAndMetaComplexity.natToBits w.length) [] [] [])
      (w.length * (4 * w.length + 7) + 2) (baseLen4 s + w.length + 2) := by
  have hlp : ∀ (xs : Word) (m : Nat), (WindowCollapseAndMetaComplexity.natToBits m).length ≤ m →
      RRun (.whilePop r3 incBinR incBinR) (set4 s (WindowCollapseAndMetaComplexity.natToBits m) [] [] xs)
        (set4 s (WindowCollapseAndMetaComplexity.natToBits (m + xs.length)) [] [] [])
        (xs.length * (4 * (m + xs.length) + 7) + 1) (baseLen4 s + m + xs.length + 2) := by
    intro xs; induction xs with
    | nil => intro m hm; exact (RRun.whileNil (set4_r3 ..)).mono (by omega) (by simp [rtotalLen_set4]; omega)
    | cons b bs ih =>
        intro m hm
        have hb0 := incBinR_run s (WindowCollapseAndMetaComplexity.natToBits m) bs; rw [incBits_natToBits] at hb0
        have hm1 : (WindowCollapseAndMetaComplexity.natToBits (m + 1)).length ≤ m + 1 := by
          rw [← incBits_natToBits]; exact le_trans (incBits_len_le _) (by omega)
        have hr := ih (m + 1) hm1; rw [show m + 1 + bs.length = m + (b :: bs).length by simp; omega] at hr
        have hmul : bs.length * (4 * (m + 1 + bs.length) + 7) = bs.length * (4 * (m + (bs.length + 1)) + 7) := by congr 1; omega
        exact (RRun.whileCons (set4_r3 ..) (by rw [supd_set4_3]; cases b <;> exact hb0) hr).mono
          (by rw [List.length_cons, Nat.add_mul, Nat.one_mul, ← hmul]; omega) (by simp [rtotalLen_set4]; omega)
  have h1 := RRun.revMove (show r0 ≠ r3 by decide) (set4 s w [] [] [])
  simp only [supd_set4_3, supd_set4_0, set4_r0, set4_r3, List.append_nil, rtotalLen_set4, List.length_nil] at h1
  have h2 := hlp w.reverse 0 (by simp [WindowCollapseAndMetaComplexity.natToBits])
  simp only [List.length_reverse, Nat.zero_add, WindowCollapseAndMetaComplexity.natToBits] at h2
  exact (h1.seq h2).mono (by omega) (by omega)

/-- Word-pairing gadget on `RProg 12`: computes `pairWord (s r1) (s r0)` into `r0` and clears `r1`. -/
def pairWordR : RProg 12 :=
  .seq (.appendTo r1 r0) (.seq (.pushBit r0 false) (.whilePop r1 (.pushBit r0 true) (.pushBit r0 true)))

private theorem pairWordR_run (s : RState 12) (x y : Word) :
    RRun pairWordR (set4 s y x [] []) (set4 s (pairWord x y) [] [] [])
      (2 * x.length + 3) (baseLen4 s + 2 * x.length + y.length + 1) := by
  have hlp : ∀ (a acc : Word),
      RRun (.whilePop r1 (.pushBit r0 true) (.pushBit r0 true)) (set4 s acc a [] [])
        (set4 s (List.replicate a.length true ++ acc) [] [] []) (2 * a.length + 1) (baseLen4 s + acc.length + a.length) := by
    intro a; induction a with
    | nil => intro acc; simpa [rtotalLen_set4] using RRun.whileNil (r := r1) (p0 := _) (p1 := _) (set4_r1 s acc [] [] [])
    | cons b bs ih =>
        intro acc
        have hb : RRun (if b then .pushBit r0 true else .pushBit r0 true) (set4 s acc bs [] []) (set4 s (true :: acc) bs [] []) 1
          (baseLen4 s + acc.length + bs.length + 1) := by
          cases b <;> simpa [supd_set4_0, set4_r0, rtotalLen_set4] using RRun.pushBit r0 true (set4 s acc bs [] [])
        simpa [List.replicate_succ', List.append_assoc] using (RRun.whileCons (set4_r1 ..)
          (by rw [supd_set4_1]; exact hb) (ih (true :: acc))).mono (by simp; omega) (by simp [rtotalLen_set4]; omega)
  have h1 := RRun.appendTo (show r1 ≠ r0 by decide) (set4 s y x [] [])
  have h2 := RRun.pushBit r0 false (set4 s (x ++ y) x [] [])
  simp only [supd_set4_0, set4_r0, set4_r1, rtotalLen_set4, List.length_append, List.length_nil] at h1 h2
  have h3 := hlp x (false :: (x ++ y))
  simp only [List.length_cons, List.length_append] at h3
  have hpw : List.replicate x.length true ++ false :: (x ++ y) = pairWord x y := by
    simp [pairWord, SATCertificate.unary, List.append_assoc]
  rw [hpw] at h3; exact (h1.seq (h2.seq h3)).mono (by omega) (by omega)

/-- Word-unpairing gadget on `RProg 12`: splits `r0` into `r1 := fstWord (s r0)` and
`r0 := sndWord (s r0)`, using scratch `r2, r3`. -/
def unpairWordR : RProg 12 :=
  .seq (.pushBit r3 true) <|
  .seq (.whilePop r3 (.popBit r0 (.clear r2) (.pushBit r1 true) (.seq (.pushBit r2 true) (.pushBit r3 true)))
                     (.popBit r0 (.clear r2) (.pushBit r1 true) (.seq (.pushBit r2 true) (.pushBit r3 true)))) <|
  .popBit r1 (.clear r2) .nop
    (.seq (.pushBit r1 true) <|
     .seq (.whilePop r2 (.popBit r0 (.clear r1) (.pushBit r3 false) (.pushBit r3 true))
                        (.popBit r0 (.clear r1) (.pushBit r3 false) (.pushBit r3 true))) <|
     .popBit r1 (.clear r3) (.revMove r3 r1) (.revMove r3 r1))

private theorem unpairWordR_run (s : RState 12) (u : Word) :
    RRun unpairWordR (set4 s u [] [] []) (set4 s (sndWord u) (fstWord u) [] [])
      (8 * u.length + 14) (baseLen4 s + u.length + 2) := by
  let scanStep := RProg.popBit r0 (.clear r2) (.pushBit r1 true) (.seq (.pushBit r2 true) (.pushBit r3 true))
  have hscan : ∀ (a : Word) (n : Nat),
      match SATCertificate.parseUnary a with
      | none => RRun (.whilePop r3 scanStep scanStep) (set4 s a [] (List.replicate n true) [true]) (set4 s [] [] [] [])
          (4 * a.length + 4) (baseLen4 s + a.length + n + 2)
      | some (k, rest) => RRun (.whilePop r3 scanStep scanStep) (set4 s a [] (List.replicate n true) [true])
          (set4 s rest [true] (List.replicate (n + k) true) []) (4 * a.length + 4) (baseLen4 s + a.length + n + 2) := by
    intro a; induction a with
    | nil =>
        intro n; simp only [SATCertificate.parseUnary]
        have hb : RRun scanStep (set4 s [] [] (List.replicate n true) []) (set4 s [] [] [] []) 2 (baseLen4 s + n) :=
          (RRun.popBitNil (set4_r0 s [] [] (List.replicate n true) [])
            (by simpa [supd_set4_2] using RRun.clear r2 (set4 s [] [] (List.replicate n true) []))).mono (by omega)
            (by simp only [rtotalLen_set4, List.length_nil, List.length_replicate]; omega)
        exact (RRun.whileCons (set4_r3 ..) (by rw [supd_set4_3]; exact hb) (RRun.whileNil (set4_r3 ..))).mono
          (by simp only [List.length_nil]; omega)
          (by simp only [rtotalLen_set4, List.length_nil, List.length_replicate, List.length_singleton]; omega)
    | cons b bs ih =>
        intro n; cases b with
        | false =>
            simp only [SATCertificate.parseUnary, Nat.add_zero]
            have hb : RRun scanStep (set4 s (false :: bs) [] (List.replicate n true) []) (set4 s bs [true] (List.replicate n true) []) 2
              (baseLen4 s + (false :: bs).length + n) :=
              (RRun.popBitCons (set4_r0 s (false :: bs) [] (List.replicate n true) [])
                (by rw [supd_set4_0]
                    simpa [supd_set4_1, set4_r1] using RRun.pushBit r1 true (set4 s bs [] (List.replicate n true) []))).mono (by omega)
                (by simp only [rtotalLen_set4, List.length_cons, List.length_nil, List.length_replicate]; omega)
            exact (RRun.whileCons (set4_r3 ..) (by rw [supd_set4_3]; exact hb) (RRun.whileNil (set4_r3 ..))).mono
              (by simp only [List.length_cons]; omega)
              (by simp only [rtotalLen_set4, List.length_cons, List.length_nil, List.length_replicate, List.length_singleton]; omega)
        | true =>
            have hb : RRun scanStep (set4 s (true :: bs) [] (List.replicate n true) []) (set4 s bs [] (List.replicate (n +
              1) true) [true]) 3 (baseLen4 s + (true :: bs).length + n + 1) := by
              have hp1 : RRun (.pushBit r2 true) (set4 s bs [] (List.replicate n true) []) (set4 s bs [] (List.replicate (n +
                1) true) []) 1 (baseLen4 s + bs.length + n + 1) :=
                RRun.mono (by simpa [supd_set4_2, set4_r2,
                               List.replicate_succ] using RRun.pushBit r2 true (set4 s bs [] (List.replicate n true) [])) le_rfl
                  (by simp only [rtotalLen_set4, List.length_nil, List.length_replicate]; omega)
              have hp2 : RRun (.pushBit r3 true) (set4 s bs [] (List.replicate (n + 1) true) []) (set4 s bs [] (List.replicate (n +
                1) true) [true]) 1 (baseLen4 s + bs.length + n + 2) :=
                RRun.mono (by simpa [supd_set4_3,
                               set4_r3] using RRun.pushBit r3 true (set4 s bs [] (List.replicate (n + 1) true) [])) le_rfl
                  (by simp only [rtotalLen_set4, List.length_nil, List.length_replicate]; omega)
              exact (RRun.popBitCons (set4_r0 s (true :: bs) [] (List.replicate n true) [])
                (by rw [supd_set4_0]; exact hp1.seq hp2)).mono (by omega)
                (by simp only [rtotalLen_set4, List.length_cons, List.length_nil, List.length_replicate]; omega)
            have hr := ih (n + 1); simp only [SATCertificate.parseUnary]
            cases hp : SATCertificate.parseUnary bs with
            | none =>
                rw [hp] at hr
                exact (RRun.whileCons (set4_r3 ..) (by rw [supd_set4_3]; exact hb) hr).mono
                  (by simp only [List.length_cons]; omega)
                  (by simp only [rtotalLen_set4, List.length_cons, List.length_nil, List.length_replicate,
                        List.length_singleton]; omega)
            | some p =>
                rcases p with ⟨k, rest⟩; rw [hp] at hr; simp only [Option.map_some, show n + 1 + k = n + (k + 1) by omega] at hr ⊢
                exact (RRun.whileCons (set4_r3 ..) (by rw [supd_set4_3]; exact hb) hr).mono (by simp only [List.length_cons]; omega)
                  (by simp only [rtotalLen_set4, List.length_cons, List.length_nil, List.length_replicate, List.length_singleton]; omega)
  let takeStep := RProg.popBit r0 (.clear r1) (.pushBit r3 false) (.pushBit r3 true)
  have htake : ∀ (k : Nat) (rest acc fl : Word),
      RRun (.whilePop r2 takeStep takeStep) (set4 s rest fl (List.replicate k true) acc)
        (set4 s (rest.drop k) (if k ≤ rest.length then fl else []) [] ((rest.take k).reverse ++ acc))
        (3 * k + 1) (baseLen4 s + rest.length + fl.length + k + acc.length) := by
    intro k; induction k with
    | zero => intro rest acc fl; simpa [rtotalLen_set4] using RRun.whileNil (r := r2) (p0 := _) (p1 := _) (set4_r2 s rest fl [] acc)
    | succ k ih =>
        intro rest acc fl; cases rest with
        | nil =>
            have hb : RRun takeStep (set4 s [] fl (List.replicate k true) acc) (set4 s [] [] (List.replicate k true) acc) 2 (baseLen4 s +
              fl.length + k + acc.length) :=
              (RRun.popBitNil (set4_r0 s [] fl (List.replicate k true) acc)
                (by simpa [supd_set4_1] using RRun.clear r1 (set4 s [] fl (List.replicate k true) acc))).mono (by omega)
                (by simp only [rtotalLen_set4, List.length_nil, List.length_replicate]; omega)
            have hr := ih [] acc []; simp only [List.drop_nil, List.take_nil, ite_self] at hr
            exact (RRun.whileCons (by simpa [List.replicate_succ] using set4_r2 s [] fl (List.replicate (k + 1) true) acc)
              (by rw [supd_set4_2]; exact hb) hr).mono (by omega)
              (by simp only [rtotalLen_set4, List.length_nil, List.length_replicate]; omega)
        | cons b bs =>
            have hb : RRun takeStep (set4 s (b :: bs) fl (List.replicate k true) acc) (set4 s bs fl (List.replicate k true) (b :: acc)) 2
              (baseLen4 s + (b :: bs).length + fl.length + k + acc.length) :=
              (RRun.popBitCons (set4_r0 s (b :: bs) fl (List.replicate k true) acc) (by
                rw [supd_set4_0]; cases b
                · simpa [supd_set4_3, set4_r3] using RRun.pushBit r3 false (set4 s bs fl (List.replicate k true) acc)
                · simpa [supd_set4_3, set4_r3] using RRun.pushBit r3 true (set4 s bs fl (List.replicate k true) acc))).mono (by omega)
                    (by simp only [rtotalLen_set4, List.length_cons, List.length_replicate]; omega)
            simpa [List.append_assoc] using (RRun.whileCons
              (by simpa [List.replicate_succ] using set4_r2 s (b :: bs) fl (List.replicate (k + 1) true) acc)
              (by rw [supd_set4_2]; exact hb) (ih bs (b :: acc) fl)).mono (by omega)
              (by simp only [rtotalLen_set4, List.length_cons, List.length_replicate]; omega)
  have h1 : RRun (.pushBit r3 true) (set4 s u [] [] []) (set4 s u [] [] [true]) 1 (baseLen4 s + u.length + 1) := by
    simpa [supd_set4_3, set4_r3, rtotalLen_set4] using RRun.pushBit r3 true (set4 s u [] [] [])
  have hsc := hscan u 0
  cases hpu : SATCertificate.parseUnary u with
  | none =>
      rw [hpu] at hsc
      let pRest := RProg.seq (.pushBit r1 true) (.seq (.whilePop r2 takeStep takeStep) (.popBit r1 (.clear r3) (.revMove r3 r1)
        (.revMove r3 r1)))
      have h3 : RRun (.popBit r1 (.clear r2) .nop pRest) (set4 s [] [] [] []) (set4 s [] [] [] []) 2 (baseLen4 s) :=
        (RRun.popBitNil (set4_r1 s [] [] [] []) (by simpa [supd_set4_2] using RRun.clear r2 (set4 s [] [] [] []))).mono (by omega)
          (by simp only [rtotalLen_set4, List.length_nil]; omega)
      dsimp only [unpairWordR]; simpa [fstWord, sndWord, unpairWord, hpu] using (h1.seq (hsc.seq h3)).mono (by omega) (by omega)
  | some p =>
      rcases p with ⟨k, rest⟩; rw [hpu] at hsc; simp only [Nat.zero_add] at hsc
      have hlen_u : k + 1 + rest.length = u.length := by
        have := congrArg List.length (SATCertificate.parseUnary_sound hpu)
        simp only [List.length_append, SATCertificate.unary_length] at this; omega
      have hpush : RRun (.pushBit r1 true) (set4 s rest [] (List.replicate k true) []) (set4 s rest [true] (List.replicate k true) []) 1
        (baseLen4 s + rest.length + k + 1) := by
        simpa [supd_set4_1, set4_r1, rtotalLen_set4] using RRun.pushBit r1 true (set4 s rest [] (List.replicate k true) [])
      have ht := htake k rest [] [true]; simp only [List.append_nil, List.length_nil, List.length_singleton] at ht
      have hfin : RRun (.popBit r1 (.clear r3) (.revMove r3 r1) (.revMove r3 r1))
          (set4 s (rest.drop k) (if k ≤ rest.length then [true] else []) [] (rest.take k).reverse)
          (set4 s (sndWord u) (fstWord u) [] []) 2 (baseLen4 s + u.length + 1) := by
        by_cases hle : k ≤ rest.length
        · simp only [hle, ↓reduceIte]
          have hp : RRun (.popBit r1 (.clear r3) (.revMove r3 r1) (.revMove r3 r1))
              (set4 s (rest.drop k) [true] [] (rest.take k).reverse) (set4 s (rest.drop k) (rest.take k) [] []) 2 (baseLen4 s + u.length +
                1) :=
            (RRun.popBitCons (set4_r1 ..)
              (by rw [supd_set4_1]
                  simpa [supd_set4_1, supd_set4_3, set4_r1, set4_r3,
              List.reverse_reverse] using RRun.revMove (show r3 ≠ r1 by decide) (set4 s (rest.drop k) [] [] (rest.take k).reverse))).mono
              (by omega) (by simp [rtotalLen_set4]; omega)
          simpa [fstWord, sndWord, unpairWord, hpu, hle] using hp
        · simp only [hle, ↓reduceIte]
          have hdn : rest.drop k = [] := List.drop_eq_nil_of_le (by omega)
          have hp : RRun (.popBit r1 (.clear r3) (.revMove r3 r1) (.revMove r3 r1))
              (set4 s (rest.drop k) [] [] (rest.take k).reverse) (set4 s (rest.drop k) [] [] []) 2 (baseLen4 s + u.length + 1) :=
            (RRun.popBitNil (set4_r1 ..)
              (by simpa [supd_set4_3] using RRun.clear r3 (set4 s (rest.drop k) [] [] (rest.take k).reverse))).mono (by omega)
              (by simp [rtotalLen_set4]; omega)
          simpa [fstWord, sndWord, unpairWord, hpu, hle, hdn] using hp
      have h3 := RRun.popBitCons (pN := .clear r2) (p0 := .nop) (set4_r1 s rest [true] (List.replicate k true) [])
        (by rw [supd_set4_1]; exact hpush.seq (ht.seq hfin))
      dsimp only [unpairWordR]; exact (h1.seq (hsc.seq h3)).mono (by omega) (by simp [rtotalLen_set4]; omega)

end RegisterWordGadgets

/-! ## Section 5: Direction 2 (`CoreWordExpr → BinaryMachine`) & Universal `BinaryMachine` Simulator -/

section Direction2Core

private def setFVE (s : RState 12) (f vs es : Word) : RState 12 :=
  fun i => if i = r4 then f else if i = r5 then vs else if i = r6 then es else s i
private def baseLen7 (s : RState 12) : Nat := baseLen4 (setFVE s [] [] [])

private theorem set4_FVE_r4 (s : RState 12) (a b c d f vs es : Word) : set4 (setFVE s f vs es) a b c d r4 = f := rfl
private theorem set4_FVE_r5 (s : RState 12) (a b c d f vs es : Word) : set4 (setFVE s f vs es) a b c d r5 = vs := rfl
private theorem set4_FVE_r6 (s : RState 12) (a b c d f vs es : Word) : set4 (setFVE s f vs es) a b c d r6 = es := rfl
private theorem supd_FVE_4 (s : RState 12) (a b c d f vs es x : Word) :
    supd (set4 (setFVE s f vs es) a b c d) r4 x = set4 (setFVE s x vs es) a b c d := by
  funext i; unfold supd set4 setFVE; by_cases h : i = r4; · subst h; rfl
  · simp [h]
private theorem supd_FVE_5 (s : RState 12) (a b c d f vs es x : Word) :
    supd (set4 (setFVE s f vs es) a b c d) r5 x = set4 (setFVE s f x es) a b c d := by
  funext i; unfold supd set4 setFVE; by_cases h : i = r5; · subst h; rfl
  · simp [h]
private theorem supd_FVE_6 (s : RState 12) (a b c d f vs es x : Word) :
    supd (set4 (setFVE s f vs es) a b c d) r6 x = set4 (setFVE s f vs x) a b c d := by
  funext i; unfold supd set4 setFVE; by_cases h : i = r6; · subst h; rfl
  · simp [h]
private theorem baseLen4_FVE (s : RState 12) (f vs es : Word) :
    baseLen4 (setFVE s f vs es) = baseLen7 s + f.length + vs.length + es.length := by
  have h4 := totalLen_supd (set4 (setFVE s [] [] []) [] [] [] []) r4 f; rw [supd_FVE_4, set4_FVE_r4] at h4
  have h5 := totalLen_supd (set4 (setFVE s f [] []) [] [] [] []) r5 vs; rw [supd_FVE_5, set4_FVE_r5] at h5
  have h6 := totalLen_supd (set4 (setFVE s f vs []) [] [] [] []) r6 es; rw [supd_FVE_6, set4_FVE_r6] at h6
  change totalLen (set4 (setFVE s f vs es) [] [] [] []) = totalLen (set4 (setFVE s [] [] []) [] [] [] []) + f.length + vs.length +
    es.length
  simp only [List.length_nil] at h4 h5 h6; omega

/-- Fetch environment entry `idx` from framed environment stack `r6` into `r0`, restoring `r6`
via `r5`. -/
def fetchVarR : Nat → RProg 12
  | 0 => .popFrame r6 r0 .nop (.pushFrame r0 r6)
  | idx + 1 =>
      .popFrame r6 r1 .nop
        (.seq (.pushFrame r1 r5) <| .seq (.clear r1) <|
         .seq (fetchVarR idx) <|
         .popFrame r5 r1 .nop (.seq (.pushFrame r1 r6) (.clear r1)))

private theorem fetchVarR_run (s : RState 12) :
    ∀ (idx : Nat) (env : List Word) (vs : Word),
      RRun (fetchVarR idx) (set4 (setFVE s [] vs (encStack env)) [] [] [] [])
        (set4 (setFVE s [] vs (encStack env)) (env[idx]?.getD []) [] [] [])
        (6 * idx + 3) (baseLen7 s + vs.length + 3 * (encStack env).length + 4)
  | 0, [], vs =>
      (RRun.popFrameEmpty (show r6 ≠ r0 by decide) (set4_FVE_r6 ..) (RRun.nop _)).mono
        (by omega) (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
  | 0, v :: rest, vs => by
      have hp := RRun.pushFrame (show r0 ≠ r6 by decide) (set4 (setFVE s [] vs (encStack rest)) v [] [] [])
      rw [supd_FVE_6, set4_r0, set4_FVE_r6] at hp
      exact (RRun.popFrameOk (pE := .nop) (show r6 ≠ r0 by decide) (set4_FVE_r6 s [] [] [] [] [] vs (encWord v ++ encStack rest))
        (by rw [supd_FVE_6, supd_set4_0]; exact hp)).mono (by omega)
        (by simp only [rtotalLen_set4, baseLen4_FVE, encStack, List.length_append, encWord_len, List.length_nil]; omega)
  | idx + 1, [], vs =>
      (RRun.popFrameEmpty (show r6 ≠ r1 by decide) (set4_FVE_r6 ..) (RRun.nop _)).mono
        (by omega) (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
  | idx + 1, v :: rest, vs => by
      have h1 := RRun.pushFrame (show r1 ≠ r5 by decide) (set4 (setFVE s [] vs (encStack rest)) [] v [] [])
      rw [supd_FVE_5, set4_r1, set4_FVE_r5] at h1
      have h2 := RRun.clear r1 (set4 (setFVE s [] (encWord v ++ vs) (encStack rest)) [] v [] [])
      rw [supd_set4_1] at h2
      have h3 := fetchVarR_run s idx rest (encWord v ++ vs)
      have h4a := RRun.pushFrame (show r1 ≠ r6 by decide) (set4 (setFVE s [] vs (encStack rest)) (rest[idx]?.getD []) v [] [])
      rw [supd_FVE_6, set4_r1, set4_FVE_r6] at h4a
      have h4b := RRun.clear r1 (set4 (setFVE s [] vs (encWord v ++ encStack rest)) (rest[idx]?.getD []) v [] [])
      rw [supd_set4_1] at h4b
      have h4 := RRun.popFrameOk (pE := .nop) (show r5 ≠ r1 by decide) (set4_FVE_r5 s (rest[idx]?.getD []) [] [] [] [] (encWord v ++
        vs) (encStack rest))
        (by rw [supd_FVE_5, supd_set4_1]; exact h4a.seq h4b)
      have hlen_res : (rest[idx]?.getD []).length ≤ (encStack rest).length := by
        cases hg : rest[idx]? with
        | none => simp
        | some w =>
            have hm : w ∈ rest := List.mem_of_getElem? hg
            have hle : w.length ≤ (rest.map List.length).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
            have := encStack_len rest; simp only [Option.getD_some]; omega
      exact (RRun.popFrameOk (pE := .nop) (show r6 ≠ r1 by decide) (set4_FVE_r6 s [] [] [] [] [] vs (encWord v ++ encStack rest))
        (by rw [supd_FVE_6, supd_set4_1]; exact h1.seq (h2.seq (h3.seq h4)))).mono
        (by omega) (by simp only [rtotalLen_set4, baseLen4_FVE, encStack, List.length_append, encWord_len, List.length_nil]; omega)

/-- Loop-body helper for `compileCoreExpr (.loopBits ...)`: pops next bit from the top frame of
`r5`, pushes `[b]` onto `r6`, executes `stepR`, replaces the accumulator on `r6`, and sets `r4`. -/
def loopStepR (stepR : RProg 12) : RProg 12 :=
  let iter (b : Bool) : RProg 12 :=
    .seq (.pushFrame r0 r5) <| .seq (.clear r0) <|
    .seq (.pushBit r0 b) <| .seq (.pushFrame r0 r6) <| .seq (.clear r0) <|
    .seq stepR <|
    .popFrame r6 r1 .nop (.popFrame r6 r1 .nop
      (.seq (.clear r1) (.seq (.pushFrame r0 r6) (.seq (.clear r0) (.pushBit r4 true)))))
  .whilePop r4 .nop (.popFrame r5 r0 .nop (.popBit r0 .nop (iter false) (iter true)))

/-- Structural compiler from the 15 pure functional constructors of `WordExpr` into `RProg 12`. -/
def compileCoreExpr : WordExpr → RProg 12
  | .var idx => fetchVarR idx
  | .const w => pushConstR r0 w
  | .consBit b e => .seq (compileCoreExpr e) (.pushBit r0 b)
  | .headBit e => .seq (compileCoreExpr e) (.popBit r0 .nop (.seq (.clear r0) (.pushBit r0 false)) (.seq (.clear r0) (.pushBit r0 true)))
  | .tailW e => .seq (compileCoreExpr e) (.popBit r0 .nop .nop .nop)
  | .isNil e => .seq (compileCoreExpr e) (.popBit r0 (.pushBit r0 true) (.seq (.clear r0) (.pushBit r0 false)) (.seq (.clear r0)
      (.pushBit r0 false)))
  | .eqWord e₁ e₂ => .seq (compileCoreExpr e₁) (.seq (.pushFrame r0 r5) (.seq (.clear r0) (.seq (compileCoreExpr e₂)
      (.popFrame r5 r1 .nop eqWordR))))
  | .ite c t f => .seq (compileCoreExpr c) (.popBit r0 (compileCoreExpr f) (.seq (.clear r0) (compileCoreExpr f)) (.seq (.clear r0)
      (compileCoreExpr t)))
  | .letE v body => .seq (compileCoreExpr v) (.seq (.pushFrame r0 r6) (.seq (.clear r0) (.seq (compileCoreExpr body)
      (.popFrame r6 r1 .nop (.clear r1)))))
  | .appendE e₁ e₂ => .seq (compileCoreExpr e₁) (.seq (.pushFrame r0 r5) (.seq (.clear r0) (.seq (compileCoreExpr e₂)
      (.popFrame r5 r1 .nop (.seq (.appendTo r1 r0) (.clear r1))))))
  | .pairE e₁ e₂ => .seq (compileCoreExpr e₁) (.seq (.pushFrame r0 r5) (.seq (.clear r0) (.seq (compileCoreExpr e₂)
      (.popFrame r5 r1 .nop pairWordR))))
  | .fstE e => .seq (compileCoreExpr e) (.seq unpairWordR (.seq (.clear r0) (.seq (.copyTo r1 r0) (.clear r1))))
  | .sndE e => .seq (compileCoreExpr e) (.seq unpairWordR (.clear r1))
  | .binLenE e => .seq (compileCoreExpr e) binLenR
  | .loopBits xs init step =>
      .seq (compileCoreExpr xs) <| .seq (.pushFrame r0 r5) <| .seq (.clear r0) <|
      .seq (compileCoreExpr init) <| .seq (.pushFrame r0 r6) <| .seq (.clear r0) <|
      .seq (.pushBit r4 true) <| .seq (loopStepR (compileCoreExpr step)) (.popFrame r6 r0 .nop .nop)
  | .callBounded _ _ _ | .simBinary _ _ _ | .simZeroRAM _ _ _ => .nop

/-- Static variable-index upper bound for `compileCoreExpr` step accounting. -/
def exprVarBound : WordExpr → Nat
  | .var idx => idx + 1
  | .const _ => 1
  | .consBit _ e | .headBit e | .tailW e | .isNil e | .fstE e | .sndE e | .binLenE e => exprVarBound e
  | .eqWord a b | .letE a b | .appendE a b | .pairE a b => max (exprVarBound a) (exprVarBound b)
  | .ite a b c | .loopBits a b c | .callBounded a b c | .simBinary a b c | .simZeroRAM a b c =>
      max (exprVarBound a) (max (exprVarBound b) (exprVarBound c))

private theorem quad_add_mono {K a b c : Nat} (hK : 40 ≤ K) (h1 : a + b + 1 ≤ c) :
    K * a * (a + 1) + K * b * (b + 1) + 40 * (a + b + 1) ≤ K * c * (c + 1) := by
  have hle : K * (a + b + 1) * (a + b + 2) ≤ K * c * (c + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left K h1) (by omega)
  have hab : a * (a + 1) + b * (b + 1) + 2 * (a + b + 1) ≤ (a + b + 1) * (a + b + 2) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm b a]; omega
  have hmul : K * a * (a + 1) + K * b * (b + 1) + K * 2 * (a + b + 1) ≤ K * (a + b + 1) * (a + b + 2) := by
    have h := Nat.mul_le_mul_left K hab
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at h; exact h
  have h40 : 40 * (a + b + 1) ≤ K * 2 * (a + b + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem quad_loop_mono {K a b d c : Nat} (hK : 40 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : a + b + d + 1 ≤ c) :
    K * a * (a + 1) + K * b * (b + 1) + K * (d + 1) * (d + 2) + 8 ≤ K * c * (c + 1) := by
  have hle : K * (a + b + d + 1) * (a + b + d + 2) ≤ K * c * (c + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left K hc) (by omega)
  have h1 : 1 ≤ a * b := Nat.mul_le_mul ha hb
  have hab : a * (a + 1) + b * (b + 1) + (d + 1) * (d + 2) + 1 ≤ (a + b + d + 1) * (a + b + d + 2) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm b a, Nat.mul_comm d a, Nat.mul_comm d b]; omega
  have hmul : K * a * (a + 1) + K * b * (b + 1) + K * (d + 1) * (d + 2) + K ≤ K * (a + b + d + 1) * (a + b + d + 2) := by
    have h := Nat.mul_le_mul_left K hab
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at h
    exact h
  omega

private theorem quad_iter_mono {K a d c : Nat} (hK : 40 ≤ K) (hc : a + d + 1 ≤ c) :
    K * a * (a + 1) + K * (d + 1) * (d + 2) + 16 ≤ K * (c + 1) * (c + 2) := by
  have hle : K * (a + d + 2) * (a + d + 3) ≤ K * (c + 1) * (c + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left K (by omega)) (by omega)
  have hab : a * (a + 1) + (d + 1) * (d + 2) + 1 ≤ (a + d + 2) * (a + d + 3) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm d a]; omega
  have hmul : K * a * (a + 1) + K * (d + 1) * (d + 2) + K ≤ K * (a + d + 2) * (a + d + 3) := by
    have h := Nat.mul_le_mul_left K hab
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc] at h; exact h
  omega

private theorem evalExpr_rem_lt {fuel : Nat} {env : List Word} {e : WordExpr} {v : Word} {r : Nat}
    (h : evalExpr fuel env e = some (v, r)) : r < fuel := by
  cases fuel with
  | zero => simp [evalExpr] at h
  | succ f' =>
      cases e with
      | var _ | const _ => simp only [evalExpr] at h; split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
      | consBit _ e₁ | headBit e₁ | tailW e₁ | isNil e₁ =>
          simp only [evalExpr] at h; rcases h1 : evalExpr f' env e₁ with _ | ⟨_, _ | r'⟩ <;> simp only [h1] at h
          · cases h
          · cases h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; have := evalExpr_rem_le h1; omega
      | eqWord e₁ e₂ | appendE e₁ e₂ | pairE e₁ e₂ =>
          simp only [evalExpr] at h; rcases h1 : evalExpr f' env e₁ with _ | ⟨_, r₁⟩ <;> simp only [h1] at h; · cases h
          rcases h2 : evalExpr (min r₁ f') env e₂ with _ | ⟨_, r₂⟩ <;> simp only [h2] at h; · cases h
          split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; have := evalExpr_rem_le h2; omega
      | fstE e₁ | sndE e₁ | binLenE e₁ =>
          simp only [evalExpr] at h; rcases h1 : evalExpr f' env e₁ with _ | ⟨_, r₁⟩ <;> simp only [h1] at h; · cases h
          split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; have := evalExpr_rem_le h1; omega
      | ite c t f =>
          simp only [evalExpr] at h; rcases h1 : evalExpr f' env c with _ | ⟨vc, r₁⟩ <;> simp only [h1] at h; · cases h
          split_ifs at h <;> have := evalExpr_rem_le h <;> omega
      | letE v body =>
          simp only [evalExpr] at h; rcases h1 : evalExpr f' env v with _ | ⟨_, r₁⟩ <;> simp only [h1] at h; · cases h
          have := evalExpr_rem_le h; omega
      | loopBits xs init step =>
          simp only [evalExpr] at h; rcases h1 : evalExpr f' env xs with _ | ⟨_, r₁⟩ <;> simp only [h1] at h; · cases h
          rcases h2 : evalExpr (min r₁ f') env init with _ | ⟨_, r₂⟩ <;> simp only [h2] at h; · cases h
          have := (evalLoop_rem_and_len (min r₂ f') env _ _ step v r h).1; omega
      | callBounded a b c | simBinary a b c | simZeroRAM a b c =>
          simp only [evalExpr] at h; rcases h1 : evalExpr f' env a with _ | ⟨_, r₁⟩ <;> simp only [h1] at h; · cases h
          rcases h2 : evalExpr (min r₁ f') env b with _ | ⟨_, r₂⟩ <;> simp only [h2] at h; · cases h
          rcases h3 : evalExpr (min r₂ f') env c with _ | ⟨_, r₃⟩ <;> simp only [h3] at h; · cases h
          split_ifs at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; have := evalExpr_rem_le h3; omega

private theorem compileCoreExpr_run_both (s : RState 12) :
    ∀ fuel : Nat,
      (∀ (e : WordExpr) (env : List Word) (v : Word) (r : Nat) (vs : Word),
        IsCoreWordExpr e = true → evalExpr fuel env e = some (v, r) →
        RRun (compileCoreExpr e) (set4 (setFVE s [] vs (encStack env)) [] [] [] [])
          (set4 (setFVE s [] vs (encStack env)) v [] [] [])
          ((8 * exprVarBound e + 40) * (fuel - r) * (fuel - r + 1))
          (baseLen7 s + vs.length + 3 * (encStack env).length + 24 * (fuel - r) + 12)) ∧
      (∀ (step : WordExpr) (env : List Word) (xs acc v : Word) (r : Nat) (vs : Word),
        IsCoreWordExpr step = true → evalLoop fuel env xs acc step = some (v, r) →
        RRun (loopStepR (compileCoreExpr step))
          (set4 (setFVE s [true] (encWord xs ++ vs) (encWord acc ++ encStack env)) [] [] [] [])
          (set4 (setFVE s [] vs (encWord v ++ encStack env)) [] [] [] [])
          ((8 * exprVarBound step + 40) * (fuel - r + 1) * (fuel - r + 2))
          (baseLen7 s + vs.length + 3 * (encStack env).length + 24 * (xs.length + acc.length + (fuel - r) + 1) + 12)) := by
  intro fuel; induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro e env v r vs hcore hev
        cases fuel with
        | zero => simp [evalExpr] at hev
        | succ f' =>
            let K := 8 * exprVarBound e + 40
            have hK : 40 ≤ K := by dsimp only [K]; omega
            have hrem_le := evalExpr_rem_le hev
            cases e with
            | var idx =>
                simp only [evalExpr] at hev; split_ifs at hev with hle
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                exact (fetchVarR_run s idx env vs).mono
                  (by dsimp only [exprVarBound]; have : 1 ≤ f' + 1 - (f' - (env[idx]?.getD []).length) := by omega
                      have hmul : (8 * (idx + 1) + 40) * 1 * 2 ≤ (8 * (idx + 1) + 40) * (f' +
                        1 - (f' - (env[idx]?.getD []).length)) * (f' + 1 - (f' - (env[idx]?.getD []).length) + 1) :=
                        Nat.mul_le_mul (Nat.mul_le_mul_left _ this) (by omega)
                      omega) (by omega)
            | const w =>
                simp only [evalExpr] at hev; split_ifs at hev with hle
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                have hp := pushConstR_run r0 w (set4 (setFVE s [] vs (encStack env)) [] [] [] [])
                rw [supd_set4_0, set4_r0, List.append_nil] at hp
                exact hp.mono (by have h1 : w.length + 1 ≤ f' + 1 - (f' - w.length) := by omega
                                  have h2 : w.length ≤ (f' + 1 - (f' - w.length)) * (f' + 1 - (f' - w.length) + 1) :=
                                    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
                                  have h3 := Nat.mul_le_mul_right ((f' + 1 - (f' - w.length)) * (f' + 1 - (f' - w.length) + 1)) (show 1 ≤
                                    8 * exprVarBound (.const w) + 40 by omega)
                                  rw [Nat.one_mul, ← Nat.mul_assoc] at h3; omega)
                  (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
            | consBit b e₁ =>
                simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, _ | r'⟩ <;> simp only [he1] at hev; · cases hev
                · cases hev
                · simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                  have hr1 := evalExpr_rem_le he1; have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ (r' + 1) vs hcore he1
                  have h2 := RRun.pushBit r0 b (set4 (setFVE s [] vs (encStack env)) v₁ [] [] [])
                  rw [supd_set4_0, set4_r0] at h2
                  have hlen := evalExpr_length_le he1
                  exact (h1.seq h2).mono
                    (by have hqm := quad_add_mono (a := f' - (r' + 1)) (b := 0) (c := f' + 1 - r') hK (by omega)
                        simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hqm; dsimp only [K, exprVarBound] at hqm ⊢; omega)
                    (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
            | headBit e₁ =>
                simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, _ | r'⟩ <;> simp only [he1] at hev; · cases hev
                · cases hev
                · simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                  have hr1 := evalExpr_rem_le he1; have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ (r' + 1) vs hcore he1
                  have hlen := evalExpr_length_le he1
                  have hqm := quad_add_mono (a := f' - (r' + 1)) (b := 0) (c := f' + 1 - r') hK (by omega)
                  simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hqm
                  cases v₁ with
                  | nil =>
                      have h2 := RRun.popBitNil (pN := .nop) (p0 := .seq (.clear r0) (.pushBit r0 false)) (p1 := .seq (.clear r0)
                        (.pushBit r0 true)) (set4_r0 (setFVE s [] vs (encStack env)) [] [] [] []) (RRun.nop _)
                      exact (h1.seq h2).mono (by dsimp only [K, exprVarBound] at hqm ⊢; omega)
                        (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
                  | cons b bs =>
                      have hcl := RRun.clear r0 (set4 (setFVE s [] vs (encStack env)) bs [] [] []); rw [supd_set4_0] at hcl
                      have h2 : RRun (.popBit r0 .nop (.seq (.clear r0) (.pushBit r0 false)) (.seq (.clear r0) (.pushBit r0 true)))
                          (set4 (setFVE s [] vs (encStack env)) (b :: bs) [] [] [])
                          (set4 (setFVE s [] vs (encStack env)) [b] [] [] []) 3
                          (baseLen7 s + vs.length + (encStack env).length + (b :: bs).length + 1) := by
                        cases b with
                        | false =>
                            have hp := RRun.pushBit r0 false (set4 (setFVE s [] vs (encStack env)) [] [] [] [])
                            rw [supd_set4_0, set4_r0] at hp
                            exact (RRun.popBitCons (set4_r0 (setFVE s [] vs (encStack env)) (false :: bs) [] [] [])
                              (by rw [supd_set4_0]; exact hcl.seq hp)).mono (by omega)
                              (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil, List.length_cons]; omega)
                        | true =>
                            have hp := RRun.pushBit r0 true (set4 (setFVE s [] vs (encStack env)) [] [] [] [])
                            rw [supd_set4_0, set4_r0] at hp
                            exact (RRun.popBitCons (set4_r0 (setFVE s [] vs (encStack env)) (true :: bs) [] [] [])
                              (by rw [supd_set4_0]; exact hcl.seq hp)).mono (by omega)
                              (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil, List.length_cons]; omega)
                      exact (h1.seq h2).mono (by dsimp only [K, exprVarBound] at hqm ⊢; omega) (by omega)
            | tailW e₁ =>
                simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, _ | r'⟩ <;> simp only [he1] at hev; · cases hev
                · cases hev
                · simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                  have hr1 := evalExpr_rem_le he1; have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ (r' + 1) vs hcore he1
                  have hlen := evalExpr_length_le he1
                  have h2 : RRun (.popBit r0 .nop .nop .nop) (set4 (setFVE s [] vs (encStack env)) v₁ [] [] [])
                      (set4 (setFVE s [] vs (encStack env)) v₁.tail [] [] []) 1 (baseLen7 s + vs.length + (encStack env).length +
                        v₁.length) := by
                    cases v₁ with
                    | nil =>
                        exact (RRun.popBitNil (set4_r0 ..) (RRun.nop _)).mono (by omega)
                          (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
                    | cons b bs =>
                        exact (RRun.popBitCons (set4_r0 ..) (by rw [supd_set4_0]; cases b <;> exact RRun.nop _)).mono
                          (by omega) (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil, List.length_cons]; omega)
                  exact (h1.seq h2).mono
                    (by have hqm := quad_add_mono (a := f' - (r' + 1)) (b := 0) (c := f' + 1 - r') hK (by omega)
                        simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hqm; dsimp only [K, exprVarBound] at hqm ⊢; omega)
                    (by omega)
            | isNil e₁ =>
                simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, _ | r'⟩ <;> simp only [he1] at hev; · cases hev
                · cases hev
                · simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                  have hr1 := evalExpr_rem_le he1; have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ (r' + 1) vs hcore he1
                  have hlen := evalExpr_length_le he1
                  have h2 : RRun (.popBit r0 (.pushBit r0 true) (.seq (.clear r0) (.pushBit r0 false)) (.seq (.clear r0)
                    (.pushBit r0 false)))
                      (set4 (setFVE s [] vs (encStack env)) v₁ [] [] [])
                      (set4 (setFVE s [] vs (encStack env)) [v₁.isEmpty] [] [] []) 3 (baseLen7 s + vs.length + (encStack env).length +
                        v₁.length + 1) := by
                    cases v₁ with
                    | nil =>
                        have hp := RRun.pushBit r0 true (set4 (setFVE s [] vs (encStack env)) [] [] [] [])
                        rw [supd_set4_0, set4_r0] at hp
                        exact (RRun.popBitNil (set4_r0 ..) hp).mono (by omega)
                          (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
                    | cons b bs =>
                        have hcl := RRun.clear r0 (set4 (setFVE s [] vs (encStack env)) bs [] [] []); rw [supd_set4_0] at hcl
                        have hp := RRun.pushBit r0 false (set4 (setFVE s [] vs (encStack env)) [] [] [] [])
                        rw [supd_set4_0, set4_r0] at hp
                        exact (RRun.popBitCons (set4_r0 ..) (by rw [supd_set4_0]; cases b <;> exact hcl.seq hp)).mono (by omega)
                          (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil, List.length_cons]; omega)
                  exact (h1.seq h2).mono
                    (by have hqm := quad_add_mono (a := f' - (r' + 1)) (b := 0) (c := f' + 1 - r') hK (by omega)
                        simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hqm; dsimp only [K, exprVarBound] at hqm ⊢; omega)
                    (by omega)
            | eqWord e₁ e₂ =>
                simp only [IsCoreWordExpr, Bool.and_eq_true] at hcore; simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, r₁⟩ <;> simp only [he1] at hev; · cases hev
                rcases he2 : evalExpr (min r₁ f') env e₂ with _ | ⟨v₂, r₂⟩ <;> simp only [he2] at hev; · cases hev
                split_ifs at hev with hlt; simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                have hr1 := evalExpr_rem_le he1; have hr2 := evalExpr_rem_le he2; rw [Nat.min_eq_left hr1] at he2 hr2
                have hl1 := evalExpr_length_le he1; have hl2 := evalExpr_length_le he2
                have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ r₁ vs hcore.1 he1
                have hp := RRun.pushFrame (show r0 ≠ r5 by decide) (set4 (setFVE s [] vs (encStack env)) v₁ [] [] []); rw [supd_FVE_5,
                  set4_r0, set4_FVE_r5] at hp
                have hcl := RRun.clear r0 (set4 (setFVE s [] (encWord v₁ ++ vs) (encStack env)) v₁ [] [] []); rw [supd_set4_0] at hcl
                have h2 := (ih r₁ (by omega)).1 e₂ env v₂ r₂ (encWord v₁ ++ vs) hcore.2 he2
                have heq := eqWordR_run (setFVE s [] vs (encStack env)) v₂ v₁
                rw [show (v₂ == v₁) = (v₁ == v₂) by by_cases h : v₁ = v₂ <;> simp [h, beq_false_of_ne, Ne.symm]] at heq
                have hpop := RRun.popFrameOk (pE := .nop) (show r5 ≠ r1 by decide) (set4_FVE_r5 s v₂ [] [] [] [] (encWord v₁ ++
                  vs) (encStack env)) (by rw [supd_FVE_5, supd_set4_1]; exact heq)
                have hK1 : 8 * exprVarBound e₁ + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hK2 : 8 * exprVarBound e₂ + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hqm := quad_add_mono (a := f' - r₁) (b := r₁ - r₂) (c := f' + 1 - (r₂ - (min v₁.length v₂.length + 1))) hK (by omega)
                have h1m : (8 * exprVarBound e₁ + 40) * (f' - r₁) * (f' - r₁ + 1) ≤ K * (f' - r₁) * (f' - r₁ + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK1)
                have h2m : (8 * exprVarBound e₂ + 40) * (r₁ - r₂) * (r₁ - r₂ + 1) ≤ K * (r₁ - r₂) * (r₁ - r₂ + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK2)
                exact (h1.seq (hp.seq (hcl.seq (h2.seq hpop)))).mono (by dsimp only [K] at hqm h1m h2m ⊢; omega)
                  (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_append, encWord_len, List.length_nil]; omega)
            | ite c t f =>
                simp only [IsCoreWordExpr, Bool.and_eq_true] at hcore; simp only [evalExpr] at hev
                rcases hc : evalExpr f' env c with _ | ⟨vc, r₁⟩ <;> simp only [hc] at hev; · cases hev
                have hr1 := evalExpr_rem_le hc; rw [Nat.min_eq_left hr1] at hev; have hlc := evalExpr_length_le hc
                have h1 := (ih f' (Nat.lt_succ_self _)).1 c env vc r₁ vs hcore.1.1 hc
                have hKc : 8 * exprVarBound c + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hKt : 8 * exprVarBound t + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hKf : 8 * exprVarBound f + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                cases vc with
                | nil =>
                    simp only [List.head?_nil, show (none == some true) = false by rfl, Bool.false_eq_true, ↓reduceIte] at hev
                    have hr2 := evalExpr_rem_le hev; have h2 := (ih r₁ (by omega)).1 f env v r vs hcore.2 hev
                    have hbr := RRun.popBitNil (pN := compileCoreExpr f) (p0 := .seq (.clear r0) (compileCoreExpr f)) (p1 := .seq
                      (.clear r0) (compileCoreExpr t)) (set4_r0 ..) h2
                    have hqm := quad_add_mono (a := f' - r₁) (b := r₁ - r) (c := f' + 1 - r) hK (by omega)
                    have h1m := Nat.mul_le_mul_right (f' - r₁ + 1) (Nat.mul_le_mul_right (f' - r₁) hKc)
                    have h2m := Nat.mul_le_mul_right (r₁ - r + 1) (Nat.mul_le_mul_right (r₁ - r) hKf)
                    exact (h1.seq hbr).mono (by dsimp only [K] at hqm h1m h2m ⊢; omega)
                      (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
                | cons b bs =>
                    have hcl := RRun.clear r0 (set4 (setFVE s [] vs (encStack env)) bs [] [] []); rw [supd_set4_0] at hcl
                    cases b with
                    | false =>
                        simp only [List.head?_cons, show (some false == some true) = false by rfl, Bool.false_eq_true, ↓reduceIte] at hev
                        simp only [List.length_cons] at hlc
                        have hr2 := evalExpr_rem_le hev; have h2 := (ih r₁ (by omega)).1 f env v r vs hcore.2 hev
                        have hbr := RRun.popBitCons (pN := compileCoreExpr f) (p0 := .seq (.clear r0) (compileCoreExpr f)) (p1 := .seq
                          (.clear r0) (compileCoreExpr t)) (set4_r0 (setFVE s [] vs (encStack env)) (false :: bs) [] [] [])
                          (by rw [supd_set4_0]; exact hcl.seq h2)
                        have hqm := quad_add_mono (a := f' - r₁) (b := r₁ - r) (c := f' + 1 - r) hK (by omega)
                        have h1m := Nat.mul_le_mul_right (f' - r₁ + 1) (Nat.mul_le_mul_right (f' - r₁) hKc)
                        have h2m := Nat.mul_le_mul_right (r₁ - r + 1) (Nat.mul_le_mul_right (r₁ - r) hKf)
                        exact (h1.seq hbr).mono (by dsimp only [K] at hqm h1m h2m ⊢; omega)
                          (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil, List.length_cons]; omega)
                    | true =>
                        simp only [List.head?_cons, beq_self_eq_true, ↓reduceIte] at hev
                        simp only [List.length_cons] at hlc
                        have hr2 := evalExpr_rem_le hev; have h2 := (ih r₁ (by omega)).1 t env v r vs hcore.1.2 hev
                        have hbr := RRun.popBitCons (pN := compileCoreExpr f) (p0 := .seq (.clear r0) (compileCoreExpr f)) (p1 := .seq
                          (.clear r0) (compileCoreExpr t)) (set4_r0 (setFVE s [] vs (encStack env)) (true :: bs) [] [] [])
                          (by rw [supd_set4_0]; exact hcl.seq h2)
                        have hqm := quad_add_mono (a := f' - r₁) (b := r₁ - r) (c := f' + 1 - r) hK (by omega)
                        have h1m := Nat.mul_le_mul_right (f' - r₁ + 1) (Nat.mul_le_mul_right (f' - r₁) hKc)
                        have h2m := Nat.mul_le_mul_right (r₁ - r + 1) (Nat.mul_le_mul_right (r₁ - r) hKt)
                        exact (h1.seq hbr).mono (by dsimp only [K] at hqm h1m h2m ⊢; omega)
                          (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil, List.length_cons]; omega)
            | letE e₁ body =>
                simp only [IsCoreWordExpr, Bool.and_eq_true] at hcore; simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨vv, r₁⟩ <;> simp only [he1] at hev; · cases hev
                have hr1 := evalExpr_rem_le he1; rw [Nat.min_eq_left hr1] at hev
                have hr2 := evalExpr_rem_le hev; have hl1 := evalExpr_length_le he1; have hl2 := evalExpr_length_le hev
                have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env vv r₁ vs hcore.1 he1
                have hp := RRun.pushFrame (show r0 ≠ r6 by decide) (set4 (setFVE s [] vs (encStack env)) vv [] [] []); rw [supd_FVE_6,
                  set4_r0, set4_FVE_r6] at hp
                have hcl := RRun.clear r0 (set4 (setFVE s [] vs (encWord vv ++ encStack env)) vv [] [] []); rw [supd_set4_0] at hcl
                have h2 := (ih r₁ (by omega)).1 body (vv :: env) v r vs hcore.2 hev
                have hcl1 := RRun.clear r1 (set4 (setFVE s [] vs (encStack env)) v vv [] []); rw [supd_set4_1] at hcl1
                have hpop := RRun.popFrameOk (pE := .nop) (show r6 ≠ r1 by decide) (set4_FVE_r6 s v [] [] [] [] vs (encWord vv ++
                  encStack env)) (by rw [supd_FVE_6, supd_set4_1]; exact hcl1)
                have hK1 : 8 * exprVarBound e₁ + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hK2 : 8 * exprVarBound body + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hqm := quad_add_mono (a := f' - r₁) (b := r₁ - r) (c := f' + 1 - r) hK (by omega)
                have h1m := Nat.mul_le_mul_right (f' - r₁ + 1) (Nat.mul_le_mul_right (f' - r₁) hK1)
                have h2m := Nat.mul_le_mul_right (r₁ - r + 1) (Nat.mul_le_mul_right (r₁ - r) hK2)
                exact (h1.seq (hp.seq (hcl.seq (h2.seq hpop)))).mono (by dsimp only [K] at hqm h1m h2m ⊢; omega)
                  (by simp only [rtotalLen_set4, baseLen4_FVE, encStack, List.length_append, encWord_len, List.length_nil]; omega)
            | appendE e₁ e₂ =>
                simp only [IsCoreWordExpr, Bool.and_eq_true] at hcore; simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, r₁⟩ <;> simp only [he1] at hev; · cases hev
                rcases he2 : evalExpr (min r₁ f') env e₂ with _ | ⟨v₂, r₂⟩ <;> simp only [he2] at hev; · cases hev
                split_ifs at hev with hlt; simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                have hr1 := evalExpr_rem_le he1; have hr2 := evalExpr_rem_le he2; rw [Nat.min_eq_left hr1] at he2 hr2
                have hl1 := evalExpr_length_le he1; have hl2 := evalExpr_length_le he2
                have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ r₁ vs hcore.1 he1
                have hp := RRun.pushFrame (show r0 ≠ r5 by decide) (set4 (setFVE s [] vs (encStack env)) v₁ [] [] []); rw [supd_FVE_5,
                  set4_r0, set4_FVE_r5] at hp
                have hcl := RRun.clear r0 (set4 (setFVE s [] (encWord v₁ ++ vs) (encStack env)) v₁ [] [] []); rw [supd_set4_0] at hcl
                have h2 := (ih r₁ (by omega)).1 e₂ env v₂ r₂ (encWord v₁ ++ vs) hcore.2 he2
                have happ := RRun.appendTo (show r1 ≠ r0 by decide) (set4 (setFVE s [] vs (encStack env)) v₂ v₁ [] []); rw [supd_set4_0,
                  set4_r0, set4_r1] at happ
                have hcl1 := RRun.clear r1 (set4 (setFVE s [] vs (encStack env)) (v₁ ++ v₂) v₁ [] []); rw [supd_set4_1] at hcl1
                have hpop := RRun.popFrameOk (pE := .nop) (show r5 ≠ r1 by decide) (set4_FVE_r5 s v₂ [] [] [] [] (encWord v₁ ++
                  vs) (encStack env)) (by rw [supd_FVE_5, supd_set4_1]; exact happ.seq hcl1)
                have hK1 : 8 * exprVarBound e₁ + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hK2 : 8 * exprVarBound e₂ + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hqm := quad_add_mono (a := f' - r₁) (b := r₁ - r₂) (c := f' + 1 - (r₂ - (v₁.length + v₂.length + 1))) hK (by omega)
                have h1m := Nat.mul_le_mul_right (f' - r₁ + 1) (Nat.mul_le_mul_right (f' - r₁) hK1)
                have h2m := Nat.mul_le_mul_right (r₁ - r₂ + 1) (Nat.mul_le_mul_right (r₁ - r₂) hK2)
                exact (h1.seq (hp.seq (hcl.seq (h2.seq hpop)))).mono (by dsimp only [K] at hqm h1m h2m ⊢; omega)
                  (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_append, encWord_len, List.length_nil]; omega)
            | pairE e₁ e₂ =>
                simp only [IsCoreWordExpr, Bool.and_eq_true] at hcore; simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, r₁⟩ <;> simp only [he1] at hev; · cases hev
                rcases he2 : evalExpr (min r₁ f') env e₂ with _ | ⟨v₂, r₂⟩ <;> simp only [he2] at hev; · cases hev
                split_ifs at hev with hlt; simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                have hr1 := evalExpr_rem_le he1; have hr2 := evalExpr_rem_le he2; rw [Nat.min_eq_left hr1] at he2 hr2
                have hl1 := evalExpr_length_le he1; have hl2 := evalExpr_length_le he2
                have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ r₁ vs hcore.1 he1
                have hp := RRun.pushFrame (show r0 ≠ r5 by decide) (set4 (setFVE s [] vs (encStack env)) v₁ [] [] []); rw [supd_FVE_5,
                  set4_r0, set4_FVE_r5] at hp
                have hcl := RRun.clear r0 (set4 (setFVE s [] (encWord v₁ ++ vs) (encStack env)) v₁ [] [] []); rw [supd_set4_0] at hcl
                have h2 := (ih r₁ (by omega)).1 e₂ env v₂ r₂ (encWord v₁ ++ vs) hcore.2 he2
                have hpr := pairWordR_run (setFVE s [] vs (encStack env)) v₁ v₂
                have hpop := RRun.popFrameOk (pE := .nop) (show r5 ≠ r1 by decide) (set4_FVE_r5 s v₂ [] [] [] [] (encWord v₁ ++
                  vs) (encStack env)) (by rw [supd_FVE_5, supd_set4_1]; exact hpr)
                have hK1 : 8 * exprVarBound e₁ + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hK2 : 8 * exprVarBound e₂ + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hqm := quad_add_mono (a := f' - r₁) (b := r₁ - r₂) (c := f' + 1 - (r₂ - (2 * v₁.length + v₂.length + 1))) hK
                  (by omega)
                have h1m := Nat.mul_le_mul_right (f' - r₁ + 1) (Nat.mul_le_mul_right (f' - r₁) hK1)
                have h2m := Nat.mul_le_mul_right (r₁ - r₂ + 1) (Nat.mul_le_mul_right (r₁ - r₂) hK2)
                exact (h1.seq (hp.seq (hcl.seq (h2.seq hpop)))).mono (by dsimp only [K] at hqm h1m h2m ⊢; omega)
                  (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_append, encWord_len, List.length_nil]; omega)
            | fstE e₁ =>
                simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, r₁⟩ <;> simp only [he1] at hev; · cases hev
                split_ifs at hev with hlt; simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                have hr1 := evalExpr_rem_le he1; have hl1 := evalExpr_length_le he1
                have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ r₁ vs hcore he1
                have hun := unpairWordR_run (setFVE s [] vs (encStack env)) v₁
                have hcl0 := RRun.clear r0 (set4 (setFVE s [] vs (encStack env)) (sndWord v₁) (fstWord v₁) [] [])
                rw [supd_set4_0] at hcl0
                have hcp := RRun.copyTo (show r1 ≠ r0 by decide) (set4 (setFVE s [] vs (encStack env)) []
                  (fstWord v₁) [] []); rw [supd_set4_0, set4_r1] at hcp
                have hcl1 := RRun.clear r1 (set4 (setFVE s [] vs (encStack env)) (fstWord v₁) (fstWord v₁) [] [])
                rw [supd_set4_1] at hcl1
                have hfl := fstWord_length_le v₁; have hsl := sndWord_length_le v₁
                have hqm := quad_add_mono (a := f' - r₁) (b := 0) (c := f' + 1 - (r₁ - (v₁.length + 1))) hK (by omega)
                exact (h1.seq (hun.seq (hcl0.seq (hcp.seq hcl1)))).mono
                  (by simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hqm; dsimp only [K, exprVarBound] at hqm ⊢; omega)
                  (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
            | sndE e₁ =>
                simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, r₁⟩ <;> simp only [he1] at hev; · cases hev
                split_ifs at hev with hlt; simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                have hr1 := evalExpr_rem_le he1; have hl1 := evalExpr_length_le he1
                have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ r₁ vs hcore he1
                have hun := unpairWordR_run (setFVE s [] vs (encStack env)) v₁
                have hcl1 := RRun.clear r1 (set4 (setFVE s [] vs (encStack env)) (sndWord v₁) (fstWord v₁) [] [])
                rw [supd_set4_1] at hcl1
                have hfl := fstWord_length_le v₁; have hsl := sndWord_length_le v₁
                have hqm := quad_add_mono (a := f' - r₁) (b := 0) (c := f' + 1 - (r₁ - (v₁.length + 1))) hK (by omega)
                exact (h1.seq (hun.seq hcl1)).mono
                  (by simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hqm; dsimp only [K, exprVarBound] at hqm ⊢; omega)
                  (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_nil]; omega)
            | binLenE e₁ =>
                simp only [evalExpr] at hev
                rcases he1 : evalExpr f' env e₁ with _ | ⟨v₁, r₁⟩ <;> simp only [he1] at hev; · cases hev
                split_ifs at hev with hlt; simp only [Option.some.injEq, Prod.mk.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                have hr1 := evalExpr_rem_le he1; have hl1 := evalExpr_length_le he1
                have h1 := (ih f' (Nat.lt_succ_self _)).1 e₁ env v₁ r₁ vs hcore he1
                have hbl := binLenR_run (setFVE s [] vs (encStack env)) v₁
                have hqm := quad_add_mono (a := f' - r₁) (b := v₁.length) (c := f' + 1 - (r₁ - (2 * v₁.length + 1))) hK (by omega)
                have hsq1 : v₁.length * (4 * v₁.length + 7) ≤ 7 * v₁.length * (v₁.length + 1) := by
                  have := Nat.mul_le_mul_left v₁.length (show 4 * v₁.length + 7 ≤ 7 * (v₁.length + 1) by omega)
                  rw [← Nat.mul_assoc, Nat.mul_comm v₁.length 7] at this; exact this
                have hsq2 : 7 * v₁.length * (v₁.length + 1) ≤ K * v₁.length * (v₁.length + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
                exact (h1.seq hbl).mono (by dsimp only [K, exprVarBound] at hqm hsq2 ⊢; omega)
                  (by simp only [baseLen4_FVE, List.length_nil]; omega)
            | loopBits xsE initE stepE =>
                simp only [IsCoreWordExpr, Bool.and_eq_true] at hcore; simp only [evalExpr] at hev
                rcases hxs : evalExpr f' env xsE with _ | ⟨vxs, r₁⟩ <;> simp only [hxs] at hev; · cases hev
                rcases hinit : evalExpr (min r₁ f') env initE with _ | ⟨vacc, r₂⟩ <;> simp only [hinit] at hev; · cases hev
                have hr1 := evalExpr_rem_le hxs; have hr1_lt := evalExpr_rem_lt hxs; rw [Nat.min_eq_left hr1] at hinit
                have hr2 := evalExpr_rem_le hinit; have hr2_lt := evalExpr_rem_lt hinit; rw [Nat.min_eq_left (le_trans hr2 hr1)] at hev
                have hr3 := (evalLoop_rem_and_len r₂ env vxs vacc stepE v r hev).1
                have hlx := evalExpr_length_le hxs; have hli := evalExpr_length_le hinit
                have h1 := (ih f' (Nat.lt_succ_self _)).1 xsE env vxs r₁ vs hcore.1.1 hxs
                have hp1 := RRun.pushFrame (show r0 ≠ r5 by decide) (set4 (setFVE s [] vs (encStack env)) vxs [] [] []); rw [supd_FVE_5,
                  set4_r0, set4_FVE_r5] at hp1
                have hcl1 := RRun.clear r0 (set4 (setFVE s [] (encWord vxs ++ vs) (encStack env)) vxs [] [] []); rw [supd_set4_0] at hcl1
                have h2 := (ih r₁ (by omega)).1 initE env vacc r₂ (encWord vxs ++ vs) hcore.1.2 hinit
                have hp2 := RRun.pushFrame (show r0 ≠ r6 by decide) (set4 (setFVE s [] (encWord vxs ++
                  vs) (encStack env)) vacc [] [] []); rw [supd_FVE_6, set4_r0, set4_FVE_r6] at hp2
                have hcl2 := RRun.clear r0 (set4 (setFVE s [] (encWord vxs ++ vs) (encWord vacc ++ encStack env)) vacc [] [] [])
                rw [supd_set4_0] at hcl2
                have hpf := RRun.pushBit r4 true (set4 (setFVE s [] (encWord vxs ++ vs) (encWord vacc ++ encStack env)) [] [] [] [])
                rw [supd_FVE_4, set4_FVE_r4] at hpf
                have hlp := (ih r₂ (by omega)).2 stepE env vxs vacc v r vs hcore.2 hev
                have hpop := RRun.popFrameOk (pE := .nop) (show r6 ≠ r0 by decide) (set4_FVE_r6 s [] [] [] [] [] vs (encWord v ++
                  encStack env)) (by rw [supd_FVE_6, supd_set4_0]; exact RRun.nop _)
                have hKx : 8 * exprVarBound xsE + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hKi : 8 * exprVarBound initE + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have hKs : 8 * exprVarBound stepE + 40 ≤ K := by dsimp only [K, exprVarBound]; omega
                have h1m := Nat.mul_le_mul_right (f' - r₁ + 1) (Nat.mul_le_mul_right (f' - r₁) hKx)
                have h2m := Nat.mul_le_mul_right (r₁ - r₂ + 1) (Nat.mul_le_mul_right (r₁ - r₂) hKi)
                have h3m := Nat.mul_le_mul_right (r₂ - r + 2) (Nat.mul_le_mul_right (r₂ - r + 1) hKs)
                have hqm := quad_loop_mono (a := f' - r₁) (b := r₁ - r₂) (d := r₂ - r) (c := f' + 1 - r) hK (by omega) (by omega)
                  (by omega)
                have hfin_len : v.length ≤ (f' + 1) - r := by
                  have := evalExpr_length_le (show evalExpr (f' + 1) env (.loopBits xsE initE stepE) = some (v, r) by
                    simp only [evalExpr, hxs, Nat.min_eq_left hr1, hinit, Nat.min_eq_left (le_trans hr2 hr1)]; exact hev)
                  exact this
                exact (h1.seq (hp1.seq (hcl1.seq (h2.seq (hp2.seq (hcl2.seq (hpf.seq (hlp.seq hpop)))))))).mono
                  (by dsimp only [K] at hqm h1m h2m h3m ⊢; omega)
                  (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_append, encWord_len, List.length_nil]; omega)
            | callBounded _ _ _ | simBinary _ _ _ | simZeroRAM _ _ _ => simp [IsCoreWordExpr] at hcore
      · intro step env xs acc v r vs hcore hlp
        let K := 8 * exprVarBound step + 40
        have hK : 40 ≤ K := by dsimp only [K]; omega
        let iter (b : Bool) : RProg 12 :=
          .seq (.pushFrame r0 r5) <| .seq (.clear r0) <|
          .seq (.pushBit r0 b) <| .seq (.pushFrame r0 r6) <| .seq (.clear r0) <|
          .seq (compileCoreExpr step) <|
          .popFrame r6 r1 .nop (.popFrame r6 r1 .nop
            (.seq (.clear r1) (.seq (.pushFrame r0 r6) (.seq (.clear r0) (.pushBit r4 true)))))
        cases xs with
        | nil =>
            simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hlp; obtain ⟨rfl, rfl⟩ := hlp
            have hpop := RRun.popFrameOk (pE := .nop) (show r5 ≠ r0 by decide) (set4_FVE_r5 s [] [] [] [] [] (encWord [] ++
              vs) (encWord acc ++ encStack env))
              (by rw [supd_FVE_5, supd_set4_0]; exact RRun.popBitNil (p0 := iter false) (p1 := iter true) (set4_r0 ..) (RRun.nop _))
            exact (RRun.whileCons (set4_FVE_r4 s [] [] [] [] [true] (encWord [] ++ vs) (encWord acc ++ encStack env))
              (by rw [supd_FVE_4]; exact hpop) (RRun.whileNil (set4_FVE_r4 ..))).mono
              (by simp only [Nat.sub_self, Nat.zero_add, Nat.mul_one]; dsimp only [K] at hK; omega)
              (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_append, encWord_len, List.length_nil, List.length_singleton]
                  omega)
        | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop] at hlp
            | succ f' =>
                simp only [evalLoop] at hlp
                rcases hs1 : evalExpr f' ([b] :: acc :: env) step with _ | ⟨acc', r₁⟩ <;> simp only [hs1] at hlp; · cases hlp
                have hr1 := evalExpr_rem_le hs1; rw [Nat.min_eq_left hr1] at hlp
                have hr2 := (evalLoop_rem_and_len r₁ env bs acc' step v r hlp).1
                have hla' := evalExpr_length_le hs1
                have hp_bs := RRun.pushFrame (show r0 ≠ r5 by decide) (set4 (setFVE s [] vs (encWord acc ++
                  encStack env)) bs [] [] []); rw [supd_FVE_5, set4_r0, set4_FVE_r5] at hp_bs
                have hcl0 := RRun.clear r0 (set4 (setFVE s [] (encWord bs ++ vs) (encWord acc ++ encStack env)) bs [] [] [])
                rw [supd_set4_0] at hcl0
                have hpb := RRun.pushBit r0 b (set4 (setFVE s [] (encWord bs ++ vs) (encWord acc ++ encStack env)) [] [] [] [])
                rw [supd_set4_0, set4_r0] at hpb
                have hpf_b := RRun.pushFrame (show r0 ≠ r6 by decide) (set4 (setFVE s [] (encWord bs ++ vs) (encWord acc ++
                  encStack env)) [b] [] [] []); rw [supd_FVE_6, set4_r0, set4_FVE_r6] at hpf_b
                have hcl0b := RRun.clear r0 (set4 (setFVE s [] (encWord bs ++ vs) (encWord [b] ++ (encWord acc ++
                  encStack env))) [b] [] [] []); rw [supd_set4_0] at hcl0b
                have hst := (ih f' (Nat.lt_succ_self _)).1 step ([b] :: acc :: env) acc' r₁ (encWord bs ++ vs) hcore hs1
                simp only [encStack, List.append_assoc] at hst
                have hcl1 := RRun.clear r1 (set4 (setFVE s [] (encWord bs ++ vs) (encStack env)) acc' acc [] []); rw [supd_set4_1] at hcl1
                have hpf_a := RRun.pushFrame (show r0 ≠ r6 by decide) (set4 (setFVE s [] (encWord bs ++
                  vs) (encStack env)) acc' [] [] []); rw [supd_FVE_6, set4_r0, set4_FVE_r6] at hpf_a
                have hcl0c := RRun.clear r0 (set4 (setFVE s [] (encWord bs ++ vs) (encWord acc' ++ encStack env)) acc' [] [] [])
                rw [supd_set4_0] at hcl0c
                have hpfl := RRun.pushBit r4 true (set4 (setFVE s [] (encWord bs ++ vs) (encWord acc' ++ encStack env)) [] [] [] [])
                rw [supd_FVE_4, set4_FVE_r4] at hpfl
                have hpop2 := RRun.popFrameOk (pE := .nop) (show r6 ≠ r1 by decide) (set4_FVE_r6 s acc' [b] [] [] [] (encWord bs ++
                  vs) (encWord acc ++ encStack env))
                  (by rw [supd_FVE_6, supd_set4_1]; exact hcl1.seq (hpf_a.seq (hcl0c.seq hpfl)))
                have hpop1 := RRun.popFrameOk (pE := .nop) (show r6 ≠ r1 by decide) (set4_FVE_r6 s acc' [] [] [] [] (encWord bs ++
                  vs) (encWord [b] ++ (encWord acc ++ encStack env)))
                  (by rw [supd_FVE_6, supd_set4_1]; exact hpop2)
                have hbody := RRun.popFrameOk (pE := .nop) (show r5 ≠ r0 by decide) (set4_FVE_r5 s [] [] [] [] [] (encWord (b :: bs) ++
                  vs) (encWord acc ++ encStack env))
                  (by rw [supd_FVE_5, supd_set4_0]
                      exact RRun.popBitCons (pN := .nop) (p0 := iter false) (p1 := iter true) (set4_r0 (setFVE s [] vs (encWord acc ++
                        encStack env)) (b :: bs) [] [] [])
                        (by rw [supd_set4_0]; cases b <;> exact hp_bs.seq (hcl0.seq (hpb.seq (hpf_b.seq (hcl0b.seq (hst.seq hpop1)))))))
                have hrest := (ih r₁ (by omega)).2 step env bs acc' v r vs hcore hlp
                have hqm := quad_iter_mono (a := f' - r₁) (d := r₁ - r) (c := f' + 1 - r) hK (by omega)
                exact (RRun.whileCons (set4_FVE_r4 s [] [] [] [] [true] (encWord (b :: bs) ++ vs) (encWord acc ++ encStack env))
                  (by rw [supd_FVE_4]; exact hbody) hrest).mono
                  (by dsimp only [K] at hqm ⊢; omega)
                  (by simp only [rtotalLen_set4, baseLen4_FVE, List.length_append, encWord_len, List.length_cons, List.length_nil,
                       List.length_singleton]; omega)

/-- **Direction 2 (`CoreWordExpr → BinaryMachine`):**
Every function `f : Word → Word` computable in the pure functional fragment of `WordExpr`
(`CorePolyTimeFn f`) compiles to a physical polynomial-time clocked `BinaryMachine` transducer. -/
theorem coreWordExpr_to_bm_polyTimeFn {f : Word → Word} (hf : CorePolyTimeFn f) : BMPolyTimeFn f := by
  rcases hf with ⟨w⟩
  let P : RProg 12 := .seq (.pushFrame r0 r6) (.seq (.clear r0) (.seq (compileCoreExpr w.prog) (.clear r6)))
  let K := 8 * exprVarBound w.prog + 40
  apply bmPolyTimeFn_of_rprog (n := 11) P (K * (w.coeff + 1) ^ 2 + 4) (2 * w.deg) (24 * w.coeff + 20) (max w.deg 1)
  intro x; obtain ⟨r, hr⟩ := w.spec x
  let B := w.coeff * (x.length + 1) ^ w.deg; have hrem := evalExpr_rem_le hr; have hfl := evalExpr_length_le hr
  let s0 : RState 12 := initRState 11 x
  have hs0 : s0 = set4 (setFVE s0 [] [] []) x [] [] [] := by
    funext i; unfold set4 setFVE
    by_cases h0 : i = r0; · subst h0; rfl
    by_cases h1 : i = r1; · subst h1; rfl
    by_cases h2 : i = r2; · subst h2; rfl
    by_cases h3 : i = r3; · subst h3; rfl
    by_cases h4 : i = r4; · subst h4; rfl
    by_cases h5 : i = r5; · subst h5; rfl
    by_cases h6 : i = r6; · subst h6; rfl
    simp [h0, h1, h2, h3, h4, h5, h6]
  have hb7 : baseLen7 s0 = 0 := by
    change totalLen (set4 (setFVE s0 [] [] []) [] [] [] []) = 0
    unfold totalLen stoList; apply List.sum_eq_zero; intro y hy
    rcases List.mem_map.mp hy with ⟨w', hw', rfl⟩; rcases List.mem_map.mp hw' with ⟨i, _, rfl⟩
    unfold set4 setFVE
    by_cases h0 : i = r0; · subst h0; rfl
    by_cases h1 : i = r1; · subst h1; rfl
    by_cases h2 : i = r2; · subst h2; rfl
    by_cases h3 : i = r3; · subst h3; rfl
    by_cases h4 : i = r4; · subst h4; rfl
    by_cases h5 : i = r5; · subst h5; rfl
    by_cases h6 : i = r6; · subst h6; rfl
    simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, s0, initRState, initSState]
    have : i.val ≠ 0 := fun hz => h0 (Fin.ext hz); simp [this]
  have h1 := RRun.pushFrame (show r0 ≠ r6 by decide) (set4 (setFVE s0 [] [] []) x [] [] []); rw [supd_FVE_6, set4_r0, set4_FVE_r6,
    List.append_nil] at h1
  have h2 := RRun.clear r0 (set4 (setFVE s0 [] [] (encWord x)) x [] [] []); rw [supd_set4_0] at h2
  have h3 := (compileCoreExpr_run_both s0 B).1 w.prog [x] (f x) r [] w.core hr
  simp only [encStack, List.append_nil] at h3
  have h4 := RRun.clear r6 (set4 (setFVE s0 [] [] (encWord x)) (f x) [] [] []); rw [supd_FVE_6] at h4
  obtain ⟨t, m, ht, hm, hruns⟩ := h1.seq (h2.seq (h3.seq h4))
  rw [← hs0] at hruns
  have hn : 1 ≤ x.length + 1 := Nat.succ_pos _; have h1d : 1 ≤ (x.length + 1) ^ w.deg := nat_pow_pos hn w.deg
  have h1_2d : 1 ≤ (x.length + 1) ^ (2 * w.deg) := nat_pow_pos hn _
  have h1_md : 1 ≤ (x.length + 1) ^ max w.deg 1 := nat_pow_pos hn _
  have hB_le : B ≤ w.coeff * (x.length + 1) ^ max w.deg 1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
  have hx_le : x.length + 1 ≤ (x.length + 1) ^ max w.deg 1 := Nat.le_self_pow (by omega) _
  have hB1 : B + 1 ≤ (w.coeff + 1) * (x.length + 1) ^ w.deg := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hBsq : B * (B + 1) ≤ (w.coeff + 1) ^ 2 * (x.length + 1) ^ (2 * w.deg) := by
    have hmul := Nat.mul_le_mul (le_trans (Nat.le_succ B) hB1) hB1
    have heq : (w.coeff + 1) * (x.length + 1) ^ w.deg * ((w.coeff + 1) * (x.length + 1) ^ w.deg) =
        (w.coeff + 1) ^ 2 * (x.length + 1) ^ (2 * w.deg) := by
          rw [Nat.pow_two, show 2 * w.deg = w.deg + w.deg by omega, Nat.pow_add]; ac_rfl
    omega
  refine ⟨t, m, set4 (setFVE s0 [] [] []) (f x) [] [] [], ?_, ?_, hruns, rfl⟩
  · have hKsq : K * (B - r) * (B - r + 1) ≤ K * (w.coeff + 1) ^ 2 * (x.length + 1) ^ (2 * w.deg) := by
      have hsub : (B - r) * (B - r + 1) ≤ B * (B + 1) := Nat.mul_le_mul (Nat.sub_le B r) (by omega)
      calc K * (B - r) * (B - r + 1) = K * ((B - r) * (B - r + 1)) := Nat.mul_assoc ..
        _ ≤ K * ((w.coeff + 1) ^ 2 * (x.length + 1) ^ (2 * w.deg)) := Nat.mul_le_mul_left K (le_trans hsub hBsq)
        _ = K * (w.coeff + 1) ^ 2 * (x.length + 1) ^ (2 * w.deg) := (Nat.mul_assoc ..).symm
    dsimp only [K] at hKsq ⊢; rw [Nat.add_mul]; omega
  · simp only [rtotalLen_set4, baseLen4_FVE, hb7, encWord_len, List.length_nil] at hm
    have hBr : B - r ≤ B := Nat.sub_le B r
    rw [Nat.add_mul, Nat.mul_assoc]; omega

/-- **Bidirectional Polynomial-Time Equivalence (`CoreWordExpr ↔ BinaryMachine`):**
A word function `f : Word → Word` is polynomial-time computable in the pure functional fragment
of `WordExpr` (`CorePolyTimeFn f`) if and only if it is computable by a polynomial-time clocked
`BinaryMachine` transducer (`BMPolyTimeFn f`). -/
theorem corePolyTimeFn_iff_bmPolyTimeFn (f : Word → Word) : CorePolyTimeFn f ↔ BMPolyTimeFn f :=
  ⟨coreWordExpr_to_bm_polyTimeFn, bm_to_coreWordExpr_polyTimeFn⟩

/-- Every physical `BinaryMachine` `FP` search problem lies in `WordExpr` `InFP`. -/
theorem inBMFP_implies_inFP {S : SearchProblem} (h : InBMFP S) : InFP S :=
  let ⟨f, hf, hsol⟩ := h; ⟨f, bm_to_wordExpr_polyTimeFn hf, hsol⟩

/-- Every physical `BinaryMachine` reduction induces a `WordExpr` `PolyReduces` reduction. -/
theorem bmPolyReduces_implies_polyReduces {R S : SearchProblem} (h : BMPolyReduces R S) : PolyReduces R S :=
  let ⟨f, g, hf, hg, hred⟩ := h; ⟨f, g, bm_to_wordExpr_polyTimeFn hf, bm_to_wordExpr_polyTimeFn hg, hred⟩

/-- Identity is in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_id : BMPolyTimeFn (fun x => x) := (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_id
/-- Constant functions are in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_const (w : Word) : BMPolyTimeFn (fun _ => w) := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_const w)
/-- Composition closure of `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_comp {f g : Word → Word} (hg : BMPolyTimeFn g) (hf : BMPolyTimeFn f) : BMPolyTimeFn (fun x => g (f x)) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hg)
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf))
/-- Pairing closure of `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_pair {f g : Word →
  Word} (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) : BMPolyTimeFn (fun x => pairWord (f x) (g x)) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_pair ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf)
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hg))
/-- Concatenation closure of `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_append {f g : Word → Word} (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) : BMPolyTimeFn (fun x => f x ++ g x) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_append ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf)
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hg))
/-- Equality test closure of `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_eq {f g : Word → Word} (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) : BMPolyTimeFn (fun x => [f x == g x]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_eq ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf)
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hg))
/-- Conditional closure of `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_ite {c t f : Word → Word} (hc : BMPolyTimeFn c) (ht : BMPolyTimeFn t) (hf : BMPolyTimeFn f) :
    BMPolyTimeFn (fun x => if (c x).head? == some true then t x else f x) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_ite ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hc)
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr ht) ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hf))
/-- Boolean conditional closure of `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_iteBool {p : Word → Bool} {t f : Word →
  Word} (hp : BMPolyTimeFn (fun x => [p x])) (ht : BMPolyTimeFn t) (hf : BMPolyTimeFn f) :
    BMPolyTimeFn (fun x => if p x then t x else f x) :=
  (bmPolyTimeFn_ite hp ht hf).of_eq fun x => by cases p x <;> rfl
/-- Projection `fstWord` is in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_fst : BMPolyTimeFn fstWord := (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_fst
/-- Projection `sndWord` is in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_snd : BMPolyTimeFn sndWord := (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_snd
/-- Tail projection is in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_tailW : BMPolyTimeFn List.tail := (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_tailW
/-- Bit cons is in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_consBit (b : Bool) : BMPolyTimeFn (fun x => b :: x) := (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_consBit b)
/-- Head bit extraction is in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_headBit : BMPolyTimeFn (fun x => match x with | [] => [] | b :: _ => [b]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_headBit
/-- Emptiness predicate is in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_isNil : BMPolyTimeFn (fun x => [x.isEmpty]) := (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_isNil
/-- Pair-well-formedness predicate `isPairWord` is in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_isPairWord : BMPolyTimeFn (fun u => [isPairWord u]) :=
  bmPolyTimeFn_eq (bmPolyTimeFn_pair bmPolyTimeFn_fst bmPolyTimeFn_snd) bmPolyTimeFn_id
/-- Binary composition closure of `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_comp2 {h : Word → Word → Word} {f g : Word →
  Word} (hh : BMPolyTimeFn2 h) (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) :
    BMPolyTimeFn (fun x => h (f x) (g x)) :=
  (bmPolyTimeFn_comp hh (bmPolyTimeFn_pair hf hg)).of_eq fun x => by simp [fstWord_pairWord, sndWord_pairWord]
/-- Unary polynomial budget generator is in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_polyBudget (c d : Nat) : BMPolyTimeFn (fun x => List.replicate (c * (x.length + 1) ^ d) true) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_polyBudget c d)

/-- `CorePolyTimeFn2` closure for bounded-list linear search (`listSearchRaw`). -/
theorem core_listSearch {ok : Word → Word → Bool} {ans : Word → Word → Word}
    (hok : CorePolyTimeFn (fun z => [ok (fstWord z) (sndWord z)]))
    (hans : CorePolyTimeFn (fun z => ans (fstWord z) (sndWord z))) :
    CorePolyTimeFn (fun z => listSearchRaw ok ans (fstWord z) (sndWord z)) := by
  rcases hans with ⟨wans⟩
  have hans' : CorePolyTimeFn (fun z => ans (fstWord z) (sndWord z)) := ⟨wans⟩
  have hstep : CorePolyTimeFn (fun p => listSearchStep ok ans ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd; have hu := core_snd_of core_snd; have hx := core_fst_of hu
    have hrem := core_fst_of hacc; have hres := core_snd_of hacc; have hhd := core_fst_of hrem; have htl := core_snd_of hrem
    have hok2 : CorePolyTimeFn (fun p => [ok (fstWord (sndWord (sndWord p))) (fstWord (fstWord (fstWord (sndWord p))))]) :=
      (core_comp hok (core_pair hx hhd)).of_eq fun _ => by simp
    have hans2 : CorePolyTimeFn (fun p => ans (fstWord (sndWord (sndWord p))) (fstWord (fstWord (fstWord (sndWord p))))) :=
      (core_comp hans' (core_pair hx hhd)).of_eq fun _ => by simp
    exact core_iteBool (core_isNil_of hres)
      (core_iteBool (core_isNil_of hrem) hacc
        (core_iteBool hok2 (core_pair htl (core_consBit_of hans2 true)) (core_pair htl (core_const [])))) hacc
  let cB := 2 + wans.coeff * 3 ^ wans.deg + 2; let kB := max wans.deg 1
  let Inv : Word → Word → Prop := fun u acc => isPairWord acc = true ∧ (fstWord acc).length ≤ (sndWord u).length ∧
    (sndWord acc = [] ∨ ∃ hd : Word, hd.length ≤ (sndWord u).length ∧ sndWord acc = tagRight (ans (fstWord u) hd))
  have hfold : CorePolyTimeFn (fun u => (sndWord u).foldl (fun acc b => listSearchStep ok ans b acc u) (pairWord (sndWord u) [])) := by
    refine core_loopBits_bounded core_snd (core_pair core_snd (core_const [])) hstep Inv cB kB
      (fun u => ⟨isPairWord_pairWord _ _, fstWord_pairWord _ _ ▸ Nat.le_refl _, Or.inl (sndWord_pairWord _ _)⟩) ?_
    intro u b acc ⟨hp, hrem_le, hres⟩; constructor
    · have hp_eq : pairWord (fstWord acc) (sndWord acc) = acc := by simpa only [isPairWord, beq_iff_eq] using hp
      have hlen_acc : acc.length = 2 * (fstWord acc).length + (sndWord acc).length + 1 := by
        conv_lhs => rw [← hp_eq]; exact pairWord_length _ _
      have hlen_res : (sndWord acc).length ≤ wans.coeff * 3 ^ wans.deg * (u.length + 1) ^ wans.deg + 1 := by
        rcases hres with hnil | ⟨hd, hhd_le, htag⟩
        · rw [hnil, List.length_nil]; exact Nat.zero_le _
        · have hx_le := fstWord_length_le u; have hs_le := sndWord_length_le u
          have hwlen := wans.toPolyWitness.len_le (pairWord (fstWord u) hd); simp only [fstWord_pairWord, sndWord_pairWord] at hwlen
          have hp_le : (pairWord (fstWord u) hd).length + 1 ≤ 3 * (u.length + 1) := by rw [pairWord_length]; omega
          have hpow1 : ((pairWord (fstWord u) hd).length + 1) ^ wans.deg ≤ 3 ^ wans.deg * (u.length + 1) ^ wans.deg :=
            (Nat.pow_le_pow_left hp_le _).trans_eq (Nat.mul_pow _ _ _)
          have hl : (ans (fstWord u) hd).length ≤ wans.coeff * 3 ^ wans.deg * (u.length + 1) ^ wans.deg :=
            hwlen.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left wans.coeff hpow1)
          rw [htag, tagRight, List.length_cons]; omega
      have hu1 : 1 ≤ u.length + 1 := Nat.succ_pos _; have hn_kB := Nat.pow_le_pow_right hu1 (le_max_left wans.deg 1)
      have hu_kB : (sndWord u).length ≤ (u.length + 1) ^ kB :=
        ((sndWord_length_le u).trans (Nat.le_succ _)).trans ((Nat.pow_one _).symm.le.trans (Nat.pow_le_pow_right hu1
        (le_max_right wans.deg 1)))
      have h1_kB := nat_pow_pos hu1 kB; have h1 := Nat.mul_le_mul_left 2 (hrem_le.trans hu_kB)
      have h2 : (sndWord acc).length ≤ (wans.coeff * 3 ^ wans.deg) * (u.length + 1) ^ kB + 1 :=
        le_trans hlen_res (Nat.add_le_add_right (Nat.mul_le_mul_left (wans.coeff * 3 ^ wans.deg) hn_kB) 1)
      rw [hlen_acc]; dsimp only [cB]; simp only [Nat.add_mul]; omega
    · dsimp only [listSearchStep]; by_cases hempty : (sndWord acc).isEmpty = true
      · simp only [hempty, ↓reduceIte]; by_cases hrem : (fstWord acc).isEmpty = true
        · simp only [hrem, ↓reduceIte]; exact ⟨hp, hrem_le, hres⟩
        · simp only [hrem, Bool.false_eq_true, ↓reduceIte]
          have htl_le := (sndWord_length_le _).trans hrem_le; have hhd_le := (fstWord_length_le _).trans hrem_le
          by_cases hokb : ok (fstWord u) (fstWord (fstWord acc)) = true
          · simp only [hokb, ↓reduceIte]
            exact ⟨isPairWord_pairWord _ _, fstWord_pairWord _ _ ▸ htl_le, Or.inr ⟨fstWord (fstWord acc), hhd_le, sndWord_pairWord _ _⟩⟩
          · simp only [hokb, Bool.false_eq_true, ↓reduceIte]
            exact ⟨isPairWord_pairWord _ _, fstWord_pairWord _ _ ▸ htl_le, Or.inl (sndWord_pairWord _ _)⟩
      · simp only [hempty, Bool.false_eq_true, ↓reduceIte]; exact ⟨hp, hrem_le, hres⟩
  exact (core_comp (core_snd_of hfold) (core_pair core_snd core_fst)).of_eq fun u => by simp [listSearchRaw]

/-- Physical `BinaryMachine` closure for bounded-list linear search (`listSearchRaw`). -/
theorem bmPolyTimeFn_listSearch {ok : Word → Word → Bool} {ans : Word → Word → Word}
    (hok : BMPolyTimeBoolFn2 ok) (hans : BMPolyTimeFn2 ans) : BMPolyTimeFn2 (listSearchRaw ok ans) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_listSearch ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hok)
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hans))

/-- Binary Boolean composition closure of `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_comp2_bool {p : Word → Word → Bool} {f g : Word → Word}
    (hp : BMPolyTimeBoolFn2 p) (hf : BMPolyTimeFn f) (hg : BMPolyTimeFn g) :
    BMPolyTimeFn (fun x => [p (f x) (g x)]) :=
  (bmPolyTimeFn_comp hp (bmPolyTimeFn_pair hf hg)).of_eq fun _ => by simp

/-! ### Universal Physical `BinaryMachine` Transducer Simulator & Program Specialization -/

/-- Canonical self-delimiting cell encoding for a `BinaryMachine.Instruction` within a program of
`n` states: `[false]` marks an explicit halt (`op = 0`), `true :: pairWord q'W opW` marks a valid
in-bounds transition (`q' < n`, `1 ≤ op ≤ 5`), and `[]` marks a missing or invalid instruction. -/
def encBMCell (n : Nat) : Option BinaryMachine.Instruction → Word
  | none => []
  | some (q', op) =>
      if op = 0 then [false]
      else if q' < n ∧ 1 ≤ op ∧ op ≤ 5 then
        true :: pairWord (List.replicate q' true) (List.replicate op true)
      else []

/-- Canonical encoding of one state row `(blank, false, true)` of a `BinaryMachine.Program`. -/
def encBMRow (n : Nat) (row : List BinaryMachine.Instruction) : Word :=
  pairWord (encBMCell n row[0]?) (pairWord (encBMCell n row[1]?) (encBMCell n row[2]?))

/-- Canonical self-delimiting word encoding of a complete `BinaryMachine.Program`. -/
def encBMProg (p : BinaryMachine.Program) : Word :=
  encodeWordList (p.map (encBMRow p.length))

/-- Look up the `qW.length`-th row in an encoded `BinaryMachine` program word `code`. -/
def lookupBMRowW (qW code : Word) : Word :=
  fstWord (qW.foldl (fun rem _ => sndWord rem) code)

/-- Look up the encoded instruction cell for the state and head symbol stored in `cfgW`. -/
def lookupBMCellW (cfgW code : Word) : Word :=
  let row := lookupBMRowW (fstWord cfgW) code
  let hd := fstWord (sndWord (sndWord cfgW))
  if hd == encSym none then fstWord row
  else if hd == encSym (some false) then fstWord (sndWord row)
  else if hd == encSym (some true) then sndWord (sndWord row)
  else []

/-- Universal single-step absorbing transition on encoded `BinaryMachine` config `cfgW` and
encoded program `code`. -/
def univTickW (cfgW code : Word) : Word :=
  let cell := lookupBMCellW cfgW code
  if cell.head? == some true then
    let body := cell.tail; let q'W := fstWord body; let opW := sndWord body; let tW := sndWord cfgW
    if opW == [true] then pairWord q'W (leftTapeW tW)
    else if opW == [true, true] then pairWord q'W (rightTapeW tW)
    else if opW == [true, true, true] then pairWord q'W (writeTapeW none tW)
    else if opW == [true, true, true, true] then pairWord q'W (writeTapeW (some false) tW)
    else if opW == [true, true, true, true, true] then pairWord q'W (writeTapeW (some true) tW)
    else cfgW
  else cfgW

private def univRunStepW (_ : Bool) (acc code : Word) : Word :=
  let rem := fstWord acc; let cfgW := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (univTickW cfgW code)

/-- Universal bounded degree-`d` `BinaryMachine` transducer evaluator on encoded program `code`,
input `arg`, and coefficient `c` (executing `(c + 1) * (|arg| + 1) ^ d` physical transitions). -/
def evalBMCodeBounded (c d : Nat) (code arg : Word) : Word :=
  let bud := List.replicate ((c + 1) * (arg.length + 1) ^ d) true
  let cfgW := sndWord (bud.foldl (fun acc b => univRunStepW b acc code)
    (pairWord bud (encCfg (BinaryMachine.initial arg))))
  if lookupBMCellW cfgW code == [false] then
    let hr := fstWord (sndWord (sndWord cfgW)) ++ sndWord (sndWord (sndWord cfgW))
    (sndWord (hr.foldl (fun a b => readPrefixStep b a hr) (pairWord hr []))).reverse
  else []

private theorem foldl_sndWord_encodeWordList :
    ∀ (q : Nat) (ws : List Word),
      (List.replicate q true).foldl (fun rem _ => sndWord rem) (encodeWordList ws) =
        encodeWordList (ws.drop q)
  | 0, ws => by simp
  | q + 1, [] => by
      simp only [List.replicate_succ, List.foldl_cons, encodeWordList, show sndWord [] = [] from rfl, List.drop_nil]
      simpa only [encodeWordList, List.drop_nil] using foldl_sndWord_encodeWordList q []
  | q + 1, w :: ws => by simp only [List.replicate_succ, List.foldl_cons, encodeWordList, sndWord_pairWord, List.drop_succ_cons]
                         exact foldl_sndWord_encodeWordList q ws

private theorem lookupBMRowW_enc (p : BinaryMachine.Program) (q : Nat) :
    lookupBMRowW (List.replicate q true) (encBMProg p) =
      match p[q]? with | none => [] | some row => encBMRow p.length row := by
  unfold lookupBMRowW encBMProg; rw [foldl_sndWord_encodeWordList, ← List.map_drop]
  cases h : p.drop q with
  | nil =>
      have hge : p.length ≤ q := List.drop_eq_nil_iff.mp h
      simp [List.getElem?_eq_none hge, encodeWordList]; rfl
  | cons row rest =>
      have hlt : q < p.length := by
        by_contra hn; have := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hn); rw [this] at h; cases h
      have hget : p[q]? = some row := by
        have := List.drop_eq_getElem_cons hlt; rw [this] at h; injection h with heq; rw [List.getElem?_eq_getElem hlt, heq]
      simp [hget, encodeWordList]

private theorem lookupBMCellW_enc (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    lookupBMCellW (encCfg c) (encBMProg p) = encBMCell p.length (BinaryMachine.lookup p c.1 c.2.2.1) := by
  unfold lookupBMCellW BinaryMachine.lookup; simp only [encCfg, fstWord_pairWord, sndWord_pairWord, lookupBMRowW_enc]
  cases hq : p[c.1]? with
  | none =>
      rcases c.2.2.1 with _ | b
      · rfl
      · cases b <;> rfl
  | some row =>
      rcases c.2.2.1 with _ | b
      · simp [encSym, encBMRow]
      · cases b <;> simp [encSym, encBMRow]

private theorem univTickW_enc (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    univTickW (encCfg c) (encBMProg p) = encCfg (BinaryMachine.tick p (c, 0)).1 := by
  unfold univTickW; rw [lookupBMCellW_enc]; unfold BinaryMachine.tick BinaryMachine.step
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [encBMCell]
  | some ins =>
      rcases ins with ⟨q', op⟩; simp only [Option.bind_some, encBMCell]
      by_cases h0 : op = 0
      · subst h0; simp [BinaryMachine.action]
      · simp only [h0, ↓reduceIte]
        by_cases hv : q' < p.length ∧ 1 ≤ op ∧ op ≤ 5
        · simp only [hv, and_self, ↓reduceIte, List.head?_cons, beq_self_eq_true, List.tail_cons,
            fstWord_pairWord, sndWord_pairWord, hv.1, encCfg]
          have h1 : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by omega
          rcases h1 with rfl | rfl | rfl | rfl | rfl <;>
            simp [BinaryMachine.action, encCfg, leftTapeW_enc, rightTapeW_enc, writeTapeW_enc]
        · simp only [hv, ↓reduceIte, List.head?_nil, show (none == some true) = false by rfl, Bool.false_eq_true]
          by_cases hlt : q' < p.length
          · have hbad : op < 1 ∨ 5 < op := by
              by_cases h1 : 1 ≤ op; · right; by_contra h5; exact hv ⟨hlt, h1, by omega⟩
              · left; omega
            have hne : op ≠ 1 ∧ op ≠ 2 ∧ op ≠ 3 ∧ op ≠ 4 ∧ op ≠ 5 := by omega
            have hact : BinaryMachine.action op c.2 = none := by simp [BinaryMachine.action, hne]
            simp [hlt, hact]
          · simp [hlt]

private theorem foldl_univRunStepW (p : BinaryMachine.Program) (arg : Word) :
    ∀ (k m : Nat),
      (List.replicate k true).foldl (fun acc b => univRunStepW b acc (encBMProg p))
        (pairWord (List.replicate k true) (encCfg (BinaryMachine.boundedRun p m (BinaryMachine.initial arg)).1)) =
      pairWord [] (encCfg (BinaryMachine.boundedRun p (m + k) (BinaryMachine.initial arg)).1)
  | 0, m => by simp
  | k + 1, m => by
      rw [List.replicate_succ, List.foldl_cons]
      have hst : univRunStepW true (pairWord (true :: List.replicate k true) (encCfg (BinaryMachine.boundedRun p m
        (BinaryMachine.initial arg)).1)) (encBMProg p) =
          pairWord (List.replicate k true) (encCfg (BinaryMachine.boundedRun p (m + 1) (BinaryMachine.initial arg)).1) := by
        simp only [univRunStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
          univTickW_enc]
        rw [← tick_fst_indep p _ (BinaryMachine.boundedRun p m (BinaryMachine.initial arg)).2, ← BinaryMachine.boundedRun_succ]
      rw [hst]; simpa only [Nat.add_assoc, Nat.add_comm 1 k] using foldl_univRunStepW p arg k (m + 1)

/-- **Exact Soundness of `evalBMCodeBounded`:**
Evaluating `encBMProg p` on input `arg` with budget `(c + 1) * (|arg| + 1) ^ d` agrees verbatim
with physical `evalTransducer p arg ((c + 1) * (|arg| + 1) ^ d)` (defaulting to `[]` if not halted). -/
theorem evalBMCodeBounded_eq (p : BinaryMachine.Program) (arg : Word) (c d : Nat) :
    evalBMCodeBounded c d (encBMProg p) arg =
      (evalTransducer p arg ((c + 1) * (arg.length + 1) ^ d)).getD [] := by
  unfold evalBMCodeBounded evalTransducer haltWordOutput; dsimp only
  have hf := foldl_univRunStepW p arg ((c + 1) * (arg.length + 1) ^ d) 0
  have h0 : (BinaryMachine.boundedRun p 0 (BinaryMachine.initial arg)).1 = BinaryMachine.initial arg := rfl
  rw [h0, Nat.zero_add] at hf; rw [hf, sndWord_pairWord, lookupBMCellW_enc]
  set final := (BinaryMachine.boundedRun p ((c + 1) * (arg.length + 1) ^ d) (BinaryMachine.initial arg)).1
  have hcell : (encBMCell p.length (BinaryMachine.lookup p final.1 final.2.2.1) == [false]) = isHaltConfig p final := by
    unfold isHaltConfig; cases hl : BinaryMachine.lookup p final.1 final.2.2.1 with
    | none => rfl
    | some ins =>
        rcases ins with ⟨q', op⟩; unfold encBMCell
        by_cases h0 : op = 0
        · subst h0; simp
        · simp only [h0, ↓reduceIte, beq_false_of_ne h0]; split_ifs <;> rfl
  rw [hcell]
  cases hh : isHaltConfig p final with
  | false => simp
  | true =>
      simp only [↓reduceIte, Option.getD_some]
      have hst : fstWord (sndWord (sndWord (encCfg final))) ++ sndWord (sndWord (sndWord (encCfg final))) =
          encSymList (final.2.2.1 :: final.2.2.2) := by simp [encCfg, encSymList]
      rw [hst, foldl_readPrefixStep_enc (final.2.2.1 :: final.2.2.2) _ [] _ (by rw [encSymList_length]; omega)]
      simp only [sndWord_pairWord, List.append_nil, List.reverse_reverse]; rfl

private theorem core_lookupBMRowW : CorePolyTimeFn (fun z => lookupBMRowW (fstWord z) (sndWord z)) := by
  let Inv : Word → Word → Prop := fun u acc => acc.length ≤ (sndWord u).length
  have hloop := core_loopBits_bounded core_fst core_snd (core_snd_of (core_fst_of core_snd)) Inv 1 1
    (fun _ => Nat.le_refl _)
    (fun u _ acc hacc => ⟨le_trans hacc (le_trans (sndWord_length_le u) (by rw [Nat.one_mul, Nat.pow_one]; omega)),
      le_trans (sndWord_length_le acc) hacc⟩)
  exact core_fst_of hloop

private theorem core_lookupBMCellW : CorePolyTimeFn (fun z => lookupBMCellW (fstWord z) (sndWord z)) := by
  have hrow := core_comp core_lookupBMRowW (core_pair (core_fst_of core_fst) core_snd)
  have hhd := core_fst_of (core_snd_of (core_snd_of core_fst))
  exact (core_iteBool (core_eq hhd (core_const (encSym none))) (core_fst_of hrow)
    (core_iteBool (core_eq hhd (core_const (encSym (some false)))) (core_fst_of (core_snd_of hrow))
      (core_iteBool (core_eq hhd (core_const (encSym (some true)))) (core_snd_of (core_snd_of hrow)) (core_const [])))).of_eq fun z => by
    simp [lookupBMCellW]

private theorem core_univTickW : CorePolyTimeFn (fun z => univTickW (fstWord z) (sndWord z)) := by
  have hcell := core_lookupBMCellW
  have hbody := core_tailW_of hcell; have hq' := core_fst_of hbody; have hop := core_snd_of hbody; have htW := core_snd_of core_fst
  exact core_ite hcell
    (core_iteBool (core_eq hop (core_const [true])) (core_pair hq' (core_comp core_leftTapeW htW))
      (core_iteBool (core_eq hop (core_const [true, true])) (core_pair hq' (core_comp core_rightTapeW htW))
        (core_iteBool (core_eq hop (core_const [true, true, true])) (core_pair hq' (core_comp (core_writeTapeW none) htW))
          (core_iteBool (core_eq hop (core_const [true, true, true, true])) (core_pair hq' (core_comp (core_writeTapeW (some false)) htW))
            (core_iteBool (core_eq hop (core_const [true, true, true, true,
              true])) (core_pair hq' (core_comp (core_writeTapeW (some true)) htW)) core_fst)))))
    core_fst

private theorem lookupBMCellW_length_le (cfgW code : Word) : (lookupBMCellW cfgW code).length ≤ code.length := by
  have hfold : ∀ (xs acc : Word), (xs.foldl (fun rem _ => sndWord rem) acc).length ≤ acc.length := by
    intro xs; induction xs with | nil => intro acc; exact le_rfl | cons _ xs ih =>
      intro acc; exact le_trans (ih _) (sndWord_length_le acc)
  have hrow : (lookupBMRowW (fstWord cfgW) code).length ≤ code.length := le_trans (fstWord_length_le _) (hfold _ _)
  unfold lookupBMCellW; dsimp only; split_ifs
  · exact le_trans (fstWord_length_le _) hrow
  · exact le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) hrow)
  · exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) hrow)
  · exact Nat.zero_le _

private theorem popSymW_len (w : Word) : (popSymW w).1.length = 2 ∧ (popSymW w).2.length ≤ w.length := by
  unfold popSymW; split_ifs; · exact ⟨rfl, Nat.zero_le _⟩
  · exact ⟨rfl, by cases w with | nil => rfl | cons _ r => cases r with | nil => simp | cons _ _ => simp; omega⟩

private theorem univTickW_shape (qW l h r code : Word) (hq : qW.length ≤ code.length) :
    ∃ q'W l' h' r', univTickW (pairWord qW (pairWord l (pairWord h r))) code = pairWord q'W (pairWord l' (pairWord h' r')) ∧
      q'W.length ≤ code.length ∧ l'.length + h'.length + r'.length ≤ l.length + h.length + r.length + 2 := by
  unfold univTickW; simp only [sndWord_pairWord]
  set cell := lookupBMCellW (pairWord qW (pairWord l (pairWord h r))) code
  have hcl : cell.length ≤ code.length := lookupBMCellW_length_le _ _
  have hq' : (fstWord cell.tail).length ≤ code.length := le_trans (fstWord_length_le _) (le_trans (by cases cell <;> simp) hcl)
  split_ifs
  · refine ⟨fstWord cell.tail, (popSymW l).2, (popSymW l).1, h ++ r, by simp [leftTapeW], hq', ?_⟩
    have := popSymW_len l; simp only [List.length_append]; omega
  · refine ⟨fstWord cell.tail, h ++ l, (popSymW r).1, (popSymW r).2, by simp [rightTapeW], hq', ?_⟩
    have := popSymW_len r; simp only [List.length_append]; omega
  · exact ⟨fstWord cell.tail, l, encSym none, r, by simp [writeTapeW], hq', by simp [encSym]; omega⟩
  · exact ⟨fstWord cell.tail, l, encSym (some false), r, by simp [writeTapeW], hq', by simp [encSym]; omega⟩
  · exact ⟨fstWord cell.tail, l, encSym (some true), r, by simp [writeTapeW], hq', by simp [encSym]; omega⟩
  · exact ⟨qW, l, h, r, rfl, hq, by omega⟩
  · exact ⟨qW, l, h, r, rfl, hq, by omega⟩

/-- Universal bounded `BinaryMachine` transducer simulation is polynomial-time in `CorePolyTimeFn`. -/
theorem core_evalBMCodeBounded {fc fa fcw : Word → Word}
    (hc : CorePolyTimeFn fc) (ha : CorePolyTimeFn fa) (hcw : CorePolyTimeFn fcw) (d : Nat) :
    CorePolyTimeFn (fun x => evalBMCodeBounded (fcw x).length d (fc x) (fa x)) := by
  rcases hc with ⟨wc⟩; rcases ha with ⟨wa⟩; rcases hcw with ⟨wcw⟩
  have hc' : CorePolyTimeFn fc := ⟨wc⟩; have ha' : CorePolyTimeFn fa := ⟨wa⟩; have hcw' : CorePolyTimeFn fcw := ⟨wcw⟩
  have hbud := core_polyBudget_of hcw' ha' d
  let T (x : Word) := ((fcw x).length + 1) * ((fa x).length + 1) ^ d
  have hstep : CorePolyTimeFn (fun p => univRunStepW ((fstWord p).headD false) (fstWord (sndWord p)) (fc (sndWord (sndWord p)))) := by
    have hacc := core_fst_of core_snd; have hx := core_snd_of core_snd
    exact (core_iteBool (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc)) (core_comp core_univTickW (core_pair (core_snd_of hacc)
        (core_comp hc' hx))))).of_eq fun p => by
      simp [univRunStepW]
  let kT := wcw.deg + d * wa.deg; let cT := (wcw.coeff + 1) * (wa.coeff + 1) ^ d
  let kB := max (max wc.deg wa.deg) kT
  let cB := 10 * cT + 2 * wc.coeff + 8 * wa.coeff + 20
  let Inv : Word → Word → Prop := fun x acc =>
    ∃ m qW l h r, m ≤ T x ∧ acc = pairWord (List.replicate (T x - m) true) (pairWord qW (pairWord l (pairWord h r))) ∧
      qW.length ≤ (fc x).length ∧ l.length + h.length + r.length ≤ 2 * (fa x).length + 2 + 2 * m
  have hinit := core_pair hbud (core_comp core_initCfgW ha')
  have hloop : CorePolyTimeFn (fun x =>
      (List.replicate (T x) true).foldl (fun acc b => univRunStepW b acc (fc x))
        (pairWord (List.replicate (T x) true) (encCfg (BinaryMachine.initial (fa x))))) := by
    refine core_loopBits_bounded hbud hinit hstep Inv cB kB ?_ ?_
    · intro x
      refine ⟨0, [], [], encSym ((fa x).map some |>.head?.getD none), encSymList ((fa x).map some |>.tail), Nat.zero_le _, rfl,
        Nat.zero_le _, ?_⟩
      cases fa x with
      | nil => simp [encSym, encSymList_length]
      | cons b _ => cases b <;> (simp [encSym, encSymList_length]; omega)
    · intro x _ acc ⟨m, qW, l, h, r, hm, hacc, hq, hlhr⟩; subst hacc; constructor
      · have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
        have hfc : (fc x).length ≤ wc.coeff * (x.length + 1) ^ kB :=
          le_trans (wc.toPolyWitness.len_le x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _)
            (le_max_left _ _))))
        have hfa : (fa x).length ≤ wa.coeff * (x.length + 1) ^ kB :=
          le_trans (wa.toPolyWitness.len_le x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _)
            (le_max_left _ _))))
        have hTle : T x ≤ cT * (x.length + 1) ^ kB := by
          have h1 : (fcw x).length + 1 ≤ (wcw.coeff + 1) * (x.length + 1) ^ wcw.deg := by
            have := wcw.toPolyWitness.len_le x; have := nat_pow_pos hn wcw.deg; rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : ((fa x).length + 1) ^ d ≤ (wa.coeff + 1) ^ d * (x.length + 1) ^ (d * wa.deg) := by
            have ha1 : (fa x).length + 1 ≤ (wa.coeff + 1) * (x.length + 1) ^ wa.deg := by
              have := wa.toPolyWitness.len_le x; have := nat_pow_pos hn wa.deg; rw [Nat.add_mul, Nat.one_mul]; omega
            calc ((fa x).length + 1) ^ d ≤ ((wa.coeff + 1) * (x.length + 1) ^ wa.deg) ^ d := Nat.pow_le_pow_left ha1 d
              _ = (wa.coeff + 1) ^ d * ((x.length + 1) ^ wa.deg) ^ d := Nat.mul_pow ..
              _ = (wa.coeff + 1) ^ d * (x.length + 1) ^ (d * wa.deg) := by rw [← Nat.pow_mul, Nat.mul_comm wa.deg d]
          have hprod := Nat.mul_le_mul h1 h2
          have hpow : (x.length + 1) ^ kT ≤ (x.length + 1) ^ kB := Nat.pow_le_pow_right hn (le_max_right _ _)
          have heq : ((wcw.coeff + 1) * (x.length + 1) ^ wcw.deg) * ((wa.coeff + 1) ^ d * (x.length + 1) ^ (d * wa.deg)) =
              cT * (x.length + 1) ^ kT := by
            dsimp only [cT, kT]
            rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm ((x.length + 1) ^ wcw.deg), ← Nat.mul_assoc, Nat.mul_assoc]
          exact le_trans hprod (le_trans (le_of_eq heq) (Nat.mul_le_mul_left cT hpow))
        have h1kB := nat_pow_pos hn kB
        simp only [pairWord_length, List.length_replicate]
        dsimp only [cB]; simp only [Nat.add_mul, Nat.mul_assoc]; omega
      · cases hsub : T x - m with
        | zero => exact ⟨m, qW, l, h, r, hm, by simp [univRunStepW, hsub], hq, hlhr⟩
        | succ d' =>
            obtain ⟨q'W, l', h', r', hut, hq', hl'⟩ := univTickW_shape qW l h r (fc x) hq
            refine ⟨m + 1, q'W, l', h', r', by omega, ?_, hq', by omega⟩
            simp only [univRunStepW, fstWord_pairWord, sndWord_pairWord, List.replicate_succ,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, hut, show T x - (m + 1) = d' by omega]
  have hcfg := core_snd_of hloop
  have hcond := core_eq (core_comp core_lookupBMCellW (core_pair hcfg hc')) (core_const [false])
  have hhr := core_append (core_fst_of (core_snd_of (core_snd_of hcfg))) (core_snd_of (core_snd_of (core_snd_of hcfg)))
  exact (core_iteBool hcond (core_comp core_extractTapeWord hhr) (core_const [])).of_eq fun x => by
    unfold evalBMCodeBounded; simp only [fstWord_pairWord, sndWord_pairWord]; rfl

/-- **Physical Universal `BinaryMachine` Transducer Simulation (`bmPolyTimeFn_evalBMCodeBounded`):**
Simulating an arbitrary encoded `BinaryMachine.Program` for `(c + 1) * (|arg| + 1) ^ d` transitions
is itself computable by a single polynomial-time clocked `BinaryMachine` transducer. -/
theorem bmPolyTimeFn_evalBMCodeBounded {fc fa fcw : Word → Word}
    (hc : BMPolyTimeFn fc) (ha : BMPolyTimeFn fa) (hcw : BMPolyTimeFn fcw) (d : Nat) :
    BMPolyTimeFn (fun x => evalBMCodeBounded (fcw x).length d (fc x) (fa x)) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_evalBMCodeBounded
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hc) ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr ha)
    ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hcw) d)

/-- Shift target state indices of a `BinaryMachine.Instruction` by `d`. -/
def shiftBMInstr (d : Nat) (ins : BinaryMachine.Instruction) : BinaryMachine.Instruction := (ins.1 + d, ins.2)
/-- Shift target state indices of a `BinaryMachine` row by `d`. -/
def shiftBMRow (d : Nat) (row : List BinaryMachine.Instruction) : List BinaryMachine.Instruction := row.map (shiftBMInstr d)

/-- Generate `2 * prefRev.length` prefix-writing states starting at state index `base` that move
left and write each bit of `prefRev` in sequence. -/
def prependRows : Word → Nat → BinaryMachine.Program
  | [], _ => []
  | b :: bs, base =>
      [List.replicate 3 (base + 1, 1), List.replicate 3 (base + 2, if b then 5 else 4)] ++ prependRows bs (base + 2)

/-- Specialize a `BinaryMachine.Program` `p` by prepending a fixed input prefix `pref` onto the
left of the runtime input word `y` before executing `p` on `pref ++ y`. -/
def prependPrefixBM (pref : Word) (p : BinaryMachine.Program) : BinaryMachine.Program :=
  prependRows pref.reverse 0 ++ p.map (shiftBMRow (2 * pref.length))

private theorem prependRows_length (prefRev : Word) (base : Nat) :
    (prependRows prefRev base).length = 2 * prefRev.length := by
  induction prefRev generalizing base with
  | nil => rfl
  | cons _ bs ih => simp [prependRows, ih]; omega

private theorem prependRows_exec (prefRev : Word) :
    ∀ (base : Nat) (pre post : BinaryMachine.Program) (_hpre : pre.length = base) (_hpost : post ≠ [])
      (a : BinaryMachine.Symbol) (r : List BinaryMachine.Symbol),
      let P := pre ++ prependRows prefRev base ++ post
      Executes (BinaryMachine.step P) (base, ([], a, r)) (2 * prefRev.length)
        (base + 2 * prefRev.length,
          ([], (prefRev.reverse.map some ++ a :: r).head?.getD none, (prefRev.reverse.map some ++ a :: r).tail)) := by
  induction prefRev with
  | nil => intro base pre post _ _ a r; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.reverse_nil, List.map_nil,
      List.nil_append, List.head?_cons, Option.getD_some, List.tail_cons]; exact Executes.refl _
  | cons b bs ih =>
      intro base pre post hpre hpost a r
      let P := pre ++ prependRows (b :: bs) base ++ post
      have hP : P = (pre ++ [List.replicate 3 (base + 1, 1), List.replicate 3 (base + 2,
        if b then 5 else 4)]) ++ prependRows bs (base + 2) ++ post := by
        simp [P, prependRows, List.append_assoc]
      have hPlen : base + 2 < P.length := by
        have hpos : 0 < post.length := List.length_pos_iff.mpr hpost
        simp only [P, List.length_append, hpre, prependRows_length, List.length_cons]; omega
      have hget0 : P[base]? = some (List.replicate 3 (base + 1, 1)) := by
        have : P = pre ++ (List.replicate 3 (base + 1, 1) :: List.replicate 3 (base + 2,
          if b then 5 else 4) :: (prependRows bs (base + 2) ++ post)) := by
          simp [P, prependRows, List.append_assoc]
        rw [this, List.getElem?_append_right (by omega), hpre, Nat.sub_self]; rfl
      have hget1 : P[base + 1]? = some (List.replicate 3 (base + 2, if b then 5 else 4)) := by
        have : P = pre ++ (List.replicate 3 (base + 1, 1) :: List.replicate 3 (base + 2,
          if b then 5 else 4) :: (prependRows bs (base + 2) ++ post)) := by
          simp [P, prependRows, List.append_assoc]
        rw [this, List.getElem?_append_right (by omega), hpre, show base + 1 - base = 1 by omega]; rfl
      have hs1 : BinaryMachine.step P (base, ([], a, r)) = some (base + 1, ([], none, a :: r)) := by
        unfold BinaryMachine.step BinaryMachine.lookup; rw [hget0]; rcases a with _ | _ | _ <;>
          simp [show base + 1 < P.length by omega, BinaryMachine.action, BinaryMachine.left]
      have hs2 : BinaryMachine.step P (base + 1, ([], none, a :: r)) = some (base + 2, ([], some b, a :: r)) := by
        unfold BinaryMachine.step BinaryMachine.lookup; rw [hget1]; cases b <;>
          simp [hPlen, BinaryMachine.action, BinaryMachine.write]
      have hrec := ih (base + 2) (pre ++ [List.replicate 3 (base + 1, 1), List.replicate 3 (base + 2, if b then 5 else 4)])
        post (by simp [hpre]) hpost (some b) (a :: r)
      rw [← hP] at hrec
      have heq : (b :: bs).reverse.map some ++ a :: r = bs.reverse.map some ++ some b :: a :: r := by simp [List.append_assoc]
      rw [heq, show 2 * (b :: bs).length = 2 * bs.length + 1 + 1 by simp; omega,
        show base + (2 * bs.length + 1 + 1) = base + 2 + 2 * bs.length by omega]
      exact Executes.next hs1 (Executes.next hs2 hrec)

private theorem shift_lookup (pre p : BinaryMachine.Program) (q : Nat) (a : BinaryMachine.Symbol) :
    BinaryMachine.lookup (pre ++ p.map (shiftBMRow pre.length)) (q + pre.length) a =
      (BinaryMachine.lookup p q a).map (shiftBMInstr pre.length) := by
  unfold BinaryMachine.lookup
  rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel, List.getElem?_map]
  cases hq : p[q]? with
  | none => rfl
  | some row => simp [shiftBMRow, List.getElem?_map]

private theorem shift_executes (pre p : BinaryMachine.Program) {c c' : BinaryMachine.Config} {t : Nat}
    (he : Executes (BinaryMachine.step p) c t c') :
    Executes (BinaryMachine.step (pre ++ p.map (shiftBMRow pre.length))) (c.1 + pre.length, c.2) t (c'.1 + pre.length, c'.2) := by
  induction he with
  | refl c => exact Executes.refl _
  | @next c₁ c₂ cf t hs _ ih =>
      refine Executes.next ?_ ih
      unfold BinaryMachine.step at hs ⊢; rw [shift_lookup]
      cases hl : BinaryMachine.lookup p c₁.1 c₁.2.2.1 with
      | none => simp [hl] at hs
      | some ins =>
          simp only [hl, Option.bind_some, Option.map_some, shiftBMInstr] at hs ⊢
          split_ifs at hs with hlt
          have hlt' : ins.1 + pre.length < (pre ++ p.map (shiftBMRow pre.length)).length := by simp; omega
          simp only [hlt', ↓reduceIte]
          obtain ⟨t', ha, hce⟩ := Option.map_eq_some_iff.mp hs; rw [ha, Option.map_some, ← hce]

private theorem shift_haltWordOutput (pre p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    haltWordOutput (pre ++ p.map (shiftBMRow pre.length)) (c.1 + pre.length, c.2) = haltWordOutput p c := by
  unfold haltWordOutput isHaltConfig; rw [shift_lookup]
  cases BinaryMachine.lookup p c.1 c.2.2.1 <;> simp [shiftBMInstr]

/-- **Exact Operational Correctness of `prependPrefixBM`:**
If `p` halts on `pref ++ y` with output `w` within `T` transitions (for non-empty `pref` and `p`),
then `prependPrefixBM pref p` halts on `y` with the exact same output `w` within `2 * |pref| + T`
physical transitions. -/
theorem evalTransducer_prependPrefixBM (pref y : Word) (p : BinaryMachine.Program) (T : Nat) (w : Word)
    (hpref : pref ≠ []) (hp : p ≠ []) (h : evalTransducer p (pref ++ y) T = some w) :
    evalTransducer (prependPrefixBM pref p) y (2 * pref.length + T) = some w := by
  obtain ⟨t, ht, final, hex, hhalt⟩ := (evalTransducer_spec p (pref ++ y) T w).mp h
  let pre := prependRows pref.reverse 0
  have hpre_len : pre.length = 2 * pref.length := by simp [pre, prependRows_length]
  have hp_ne : p.map (shiftBMRow (2 * pref.length)) ≠ [] := by intro he; exact hp (List.map_eq_nil_iff.mp he)
  have h1 := prependRows_exec pref.reverse 0 [] (p.map (shiftBMRow (2 * pref.length))) rfl hp_ne
    ((y.map some).head?.getD none) (y.map some).tail
  simp only [List.nil_append, List.length_reverse, List.reverse_reverse, Nat.zero_add] at h1
  have h2 := shift_executes pre p hex
  rw [hpre_len, show (BinaryMachine.initial (pref ++ y)).1 + 2 * pref.length = 2 * pref.length from Nat.zero_add _] at h2
  have hcfg_eq : BinaryMachine.toConfig (2 * pref.length,
      ([], (pref.map some ++ ((y.map some).head?.getD none :: (y.map some).tail)).head?.getD none,
        (pref.map some ++ ((y.map some).head?.getD none :: (y.map some).tail)).tail)) =
      BinaryMachine.toConfig (2 * pref.length, (BinaryMachine.initial (pref ++ y)).2) := by
    cases pref with
    | nil => exact absurd rfl hpref
    | cons b bs =>
        cases y with
        | nil =>
            simpa [BinaryMachine.initial, List.append_assoc] using
              BinaryTapeCongruence.padding (2 * (b :: bs).length) [] (bs.map some) (some b) 0 1
        | cons c cs => simp [BinaryMachine.initial, List.append_assoc]
  obtain ⟨final', hex2', hcfg'⟩ := BinaryTapeCongruence.executes (prependPrefixBM pref p) h2 hcfg_eq.symm
  have hhalt' : haltWordOutput (prependPrefixBM pref p) final' = some w := by
    rw [← haltWordOutput_of_toConfig_eq _ hcfg',
      show prependPrefixBM pref p = pre ++
      p.map (shiftBMRow pre.length) by simp [prependPrefixBM, pre, hpre_len], ← hpre_len, shift_haltWordOutput]
    exact hhalt
  exact (evalTransducer_spec ..).mpr ⟨2 * pref.length + t, by omega, final', execComp h1 hex2', hhalt'⟩

/-- Every `BMTransducerWitness` has a non-empty transition table. -/
theorem BMTransducerWitness.prog_ne_nil {f : Word → Word} (w : BMTransducerWitness f) : w.prog ≠ [] := by
  intro he; have hs := w.spec []; unfold evalTransducer haltWordOutput isHaltConfig BinaryMachine.lookup at hs
  rw [he] at hs; simp at hs

private def prependCodeStep (b : Bool) (acc _ : Word) : Word :=
  let q2 := fstWord acc; let tl := sndWord acc
  if q2.isEmpty then acc else
    let q1 := q2.tail; let q0 := q1.tail
    let c2 := true :: pairWord q2 (if b then [true, true, true, true, true] else [true, true, true, true])
    let c1 := true :: pairWord q1 [true]
    pairWord q0 (pairWord (pairWord c1 (pairWord c1 c1)) (pairWord (pairWord c2 (pairWord c2 c2)) tl))

private theorem prependRows_append :
    ∀ (u v : Word) (k : Nat), prependRows (u ++ v) k = prependRows u k ++ prependRows v (k + 2 * u.length)
  | [], v, k => by simp [prependRows]
  | b :: bs, v, k => by
      simp only [List.cons_append, prependRows, prependRows_append bs v (k + 2), List.append_assoc, List.length_cons]
      rw [show k + 2 + 2 * bs.length = k + 2 * (bs.length + 1) by omega]

private theorem foldl_prependCodeStep (n : Nat) :
    ∀ (xs : Word) (base : Nat) (tailRows : List Word) (u : Word) (_hlim : base + 2 * xs.length < n),
      xs.foldl (fun acc b => prependCodeStep b acc u)
        (pairWord (List.replicate (base + 2 * xs.length) true) (encodeWordList tailRows)) =
        pairWord (List.replicate base true)
          (encodeWordList ((prependRows xs.reverse base).map (encBMRow n) ++ tailRows))
  | [], base, tailRows, _, _ => by simp [prependRows]
  | b :: bs, base, tailRows, u, hlim => by
      have hlen_tail : (List.replicate (base + 2 * (b :: bs).length) true).tail = List.replicate (base + 2 * bs.length + 1) true := by
        rw [show base + 2 * (b :: bs).length = (base + 2 * bs.length + 1) + 1 by simp; omega, List.replicate_succ, List.tail_cons]
      have hlen_tail2 : (List.replicate (base + 2 * (b :: bs).length) true).tail.tail = List.replicate (base + 2 * bs.length) true := by
        rw [hlen_tail, List.replicate_succ, List.tail_cons]
      have hlt1 : base + 2 * bs.length + 1 < n := by simp at hlim; omega
      have hlt2 : base + 2 * bs.length + 2 < n := by simp at hlim; omega
      have hstep : prependCodeStep b (pairWord (List.replicate (base + 2 * (b :: bs).length) true) (encodeWordList tailRows)) u =
          pairWord (List.replicate (base + 2 * bs.length) true)
            (encodeWordList ((prependRows [b] (base + 2 * bs.length)).map (encBMRow n) ++ tailRows)) := by
        have hne : (List.replicate (base + 2 * (b :: bs).length) true).isEmpty = false := by
          rw [show base + 2 * (b :: bs).length = (base + 2 * bs.length + 1) + 1 by simp; omega]; rfl
        unfold prependCodeStep
        simp only [fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte, hlen_tail, hlen_tail2, prependRows,
          List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, encodeWordList, encBMRow, encBMCell]
        cases b <;> simp [hlt1, hlt2, show base + 2 * (bs.length + 1) = base + 2 * bs.length + 2 by omega]
      rw [List.foldl_cons, hstep, foldl_prependCodeStep n bs base _ u (by simp at hlim; omega)]
      simp only [List.reverse_cons, prependRows_append, List.map_append, List.append_assoc, List.length_reverse]

private theorem core_encBMCell_shifted (plen : Nat) (opt : Option BinaryMachine.Instruction) :
    CorePolyTimeFn (fun shW : Word =>
      encBMCell (shW.length + plen) (opt.map (shiftBMInstr shW.length))) := by
  cases opt with
  | none => exact (core_const []).of_eq fun _ => rfl
  | some ins =>
      rcases ins with ⟨q', op⟩
      by_cases h0 : op = 0
      · subst h0; exact (core_const [false]).of_eq fun _ => by simp [encBMCell, shiftBMInstr]
      · by_cases hv : q' < plen ∧ 1 ≤ op ∧ op ≤ 5
        · refine (core_consBit_of (core_pair (core_append (core_const (List.replicate q' true))
            (core_unaryLenMul core_id (core_const [true]))) (core_const (List.replicate op true))) true).of_eq fun shW => ?_
          have hlt : q' + shW.length < shW.length + plen := by omega
          simp only [Option.map_some, shiftBMInstr, encBMCell, h0, ↓reduceIte, hlt, hv.2.1, hv.2.2, and_self,
            List.length_singleton, Nat.mul_one, ← List.replicate_add]
        · refine (core_const []).of_eq fun shW => ?_
          have hnv : ¬(q' + shW.length < shW.length + plen ∧ 1 ≤ op ∧ op ≤ 5) := fun h => hv ⟨by omega, h.2⟩
          simp only [Option.map_some, shiftBMInstr, encBMCell, h0, ↓reduceIte, hnv]

private theorem core_encBMProg_shifted (plen : Nat) :
    ∀ rows : BinaryMachine.Program,
      CorePolyTimeFn (fun shW : Word =>
        encodeWordList ((rows.map (shiftBMRow shW.length)).map (encBMRow (shW.length + plen))))
  | [] => (core_const []).of_eq fun _ => rfl
  | r :: rs => by
      have h0 := core_encBMCell_shifted plen r[0]?
      have h1 := core_encBMCell_shifted plen r[1]?
      have h2 := core_encBMCell_shifted plen r[2]?
      have hrow : CorePolyTimeFn (fun shW => encBMRow (shW.length + plen) (shiftBMRow shW.length r)) :=
        (core_pair h0 (core_pair h1 h2)).of_eq fun shW => by simp [encBMRow, shiftBMRow, List.getElem?_map]
      exact (core_pair hrow (core_encBMProg_shifted plen rs)).of_eq fun shW => by simp [encodeWordList]

/-- Computing the encoded specialized `BinaryMachine` program `encBMProg (prependPrefixBM (unary |x| ++ x) p)`
for any fixed non-empty `BinaryMachine.Program` `p` lies in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_encBMProg_prepend (p : BinaryMachine.Program) (hp : p ≠ []) :
    BMPolyTimeFn (fun x => encBMProg (prependPrefixBM (SATCertificate.unary x.length ++ x) p)) := by
  apply (corePolyTimeFn_iff_bmPolyTimeFn _).mp
  have hunary : CorePolyTimeFn (fun x : Word => SATCertificate.unary x.length) :=
    (core_append (core_unaryLenMul core_id (core_const [true])) (core_const [false])).of_eq fun x => by
      simp [satUnary_eq_replicate]
  have hpref : CorePolyTimeFn (fun x : Word => SATCertificate.unary x.length ++ x) := core_append hunary core_id
  have hsh : CorePolyTimeFn (fun x : Word => List.replicate (2 * (SATCertificate.unary x.length ++ x).length) true) :=
    (core_unaryLenMul (core_const [true, true]) hpref).of_eq fun x => by simp
  have htail := core_comp (core_encBMProg_shifted p.length p) hsh
  have hstep : CorePolyTimeFn (fun z => prependCodeStep ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    have hb := core_fst; have hacc := core_fst_of core_snd
    have hq2 := core_fst_of hacc; have htl := core_snd_of hacc
    have hq1 := core_tailW_of hq2; have hq0 := core_tailW_of hq1
    have hc2 := core_consBit_of (core_pair hq2 (core_ite hb (core_const [true, true, true, true, true]) (core_const [true, true, true,
      true]))) true
    have hc1 := core_consBit_of (core_pair hq1 (core_const [true])) true
    have hr1 := core_pair hc1 (core_pair hc1 hc1); have hr2 := core_pair hc2 (core_pair hc2 hc2)
    exact (core_iteBool (core_isNil_of hq2) hacc (core_pair hq0 (core_pair hr1 (core_pair hr2 htl)))).of_eq fun z => by
      unfold prependCodeStep; cases h : fstWord z with | nil => simp [h] | cons b _ => cases b <;> simp [h]
  rcases htail with ⟨wt⟩; have htail' : CorePolyTimeFn _ := ⟨wt⟩
  let cB := wt.coeff + 520; let kB := max wt.deg 2
  let Inv : Word → Word → Prop := fun x acc =>
    ∃ k qW tl, 2 * k + qW.length ≤ 2 * (SATCertificate.unary x.length ++ x).length ∧ acc = pairWord qW tl ∧
      tl.length ≤ (encodeWordList ((p.map (shiftBMRow (2 * (SATCertificate.unary x.length ++ x).length))).map
        (encBMRow (2 * (SATCertificate.unary x.length ++ x).length + p.length)))).length + k * (80 * (SATCertificate.unary x.length ++
          x).length + 160)
  have hloop := core_loopBits_bounded hpref (core_pair hsh htail') hstep Inv cB kB
    (fun x => ⟨0, _, _, by simp, rfl, by simp⟩)
    (fun x b acc ⟨k, qW, tl, hkq, hacc, htl⟩ => by
      subst hacc
      have hplen : (SATCertificate.unary x.length ++ x).length = 2 * x.length + 1 := by simp [SATCertificate.unary_length]; omega
      have hnx : 1 ≤ x.length + 1 := Nat.succ_pos _
      have htl0 : (encodeWordList ((p.map (shiftBMRow (2 * (SATCertificate.unary x.length ++ x).length))).map
          (encBMRow (2 * (SATCertificate.unary x.length ++ x).length + p.length)))).length ≤ wt.coeff * (x.length + 1) ^ kB := by
        have hw := wt.toPolyWitness.len_le x; simp only [List.length_replicate] at hw
        exact le_trans hw (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hnx (le_max_left _ _)))
      constructor
      · have hsq : (x.length + 1) * (x.length + 1) ≤ (x.length + 1) ^ kB := by
          rw [← Nat.pow_two]; exact Nat.pow_le_pow_right hnx (le_max_right _ _)
        have hlin : x.length + 1 ≤ (x.length + 1) ^ kB := le_trans (Nat.le_mul_of_pos_right _ hnx) hsq
        have hprod : k * (80 * (2 * x.length + 1) + 160) ≤ 480 * (x.length + 1) ^ kB := by
          have h1 : k ≤ 2 * (x.length + 1) := by rw [hplen] at hkq; omega
          have h2 : 80 * (2 * x.length + 1) + 160 ≤ 240 * (x.length + 1) := by omega
          have h3 := Nat.mul_le_mul h1 h2
          have heq : 2 * (x.length + 1) * (240 * (x.length + 1)) = 480 * ((x.length + 1) * (x.length + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (x.length + 1) 240, ← Nat.mul_assoc]
          have h4 := Nat.mul_le_mul_left 480 hsq; omega
        have htl_b : tl.length ≤ wt.coeff * (x.length + 1) ^ kB + 480 * (x.length + 1) ^ kB := by
          rw [hplen] at htl htl0; omega
        have hq_b : qW.length ≤ 4 * x.length + 2 := by rw [hplen] at hkq; omega
        rw [pairWord_length]; dsimp only [cB]; rw [Nat.add_mul]; omega
      · cases qW with
        | nil => exact ⟨k, [], tl, hkq, by simp [prependCodeStep], htl⟩
        | cons a q1 =>
            cases q1 with
            | nil =>
                refine ⟨k + 1, [], _, by simp only [List.length_singleton] at hkq; simp only [List.length_nil]; omega,
                  by simp only [prependCodeStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                      List.tail_cons, List.tail_nil]; rfl, ?_⟩
                have hstep_len : (pairWord (pairWord (true :: pairWord [] [true]) (pairWord (true :: pairWord [] [true])
                  (true :: pairWord [] [true])))
                  (pairWord (pairWord (true :: pairWord [a] (if b then [true, true, true, true, true] else [true, true, true, true]))
                    (pairWord (true :: pairWord [a] (if b then [true, true, true, true, true] else [true, true, true, true]))
                      (true :: pairWord [a] (if b then [true, true, true, true, true] else [true, true, true, true])))) tl)).length ≤
                  tl.length + (80 * (SATCertificate.unary x.length ++ x).length + 160) := by
                  cases b <;> simp only [pairWord_length, List.length_cons, List.length_nil, Bool.false_eq_true, ↓reduceIte] <;> omega
                rw [Nat.add_mul, Nat.one_mul]; omega
            | cons a2 q0 =>
                refine ⟨k + 1, q0, _, by simp only [List.length_cons] at hkq; omega,
                  by simp only [prependCodeStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                      List.tail_cons]; rfl, ?_⟩
                have hq_le : (a :: a2 :: q0).length ≤ 2 * (SATCertificate.unary x.length ++ x).length := by omega
                have hstep_len : (pairWord (pairWord (true :: pairWord (a2 :: q0) [true]) (pairWord (true :: pairWord (a2 :: q0) [true])
                  (true :: pairWord (a2 :: q0) [true])))
                  (pairWord (pairWord (true :: pairWord (a :: a2 :: q0) (if b then [true, true, true, true, true] else [true, true, true,
                    true]))
                    (pairWord (true :: pairWord (a :: a2 :: q0) (if b then [true, true, true, true, true] else [true, true, true, true]))
                      (true :: pairWord (a :: a2 :: q0) (if b then [true, true, true, true, true] else [true, true, true,
                        true])))) tl)).length ≤
                  tl.length + (80 * (SATCertificate.unary x.length ++ x).length + 160) := by
                  cases b <;> simp only [pairWord_length, List.length_cons, List.length_nil, Bool.false_eq_true,
                    ↓reduceIte] at hq_le ⊢ <;> omega
                rw [Nat.add_mul, Nat.one_mul]; omega)
  exact (core_snd_of hloop).of_eq fun x => by
    let pref := SATCertificate.unary x.length ++ x
    have hpos : 0 < p.length := List.length_pos_iff.mpr hp
    have hfl := foldl_prependCodeStep (2 * pref.length + p.length) pref 0
      ((p.map (shiftBMRow (2 * pref.length))).map (encBMRow (2 * pref.length + p.length))) x (by omega)
    simp only [Nat.zero_add] at hfl
    change sndWord (pref.foldl (fun a b => prependCodeStep b a x) (pairWord (List.replicate (2 * pref.length) true)
      (encodeWordList ((p.map (shiftBMRow (List.replicate (2 * pref.length) true).length)).map
        (encBMRow ((List.replicate (2 * pref.length) true).length + p.length)))))) = encBMProg (prependPrefixBM pref p)
    simp only [List.length_replicate]
    rw [hfl, sndWord_pairWord]
    simp only [encBMProg, prependPrefixBM, List.length_append, prependRows_length, List.length_map, List.length_reverse, List.map_append]

end Direction2Core

/-! ## Section 6: Physical `BinaryMachine` Heyting Refutation Lattice (Zero `OracleRAM`) -/

section PhysicalHeytingLattice

/-- Polynomial-time `BinaryMachine`-verifiable search problem (`FNP` over physical clocked Turing
machines). -/
structure BMVerifiableSearchProblem extends SearchProblem where
  -- Deterministic polynomial-time `BinaryMachine` verifier predicate.
  verify : Word → Word → Bool
  -- Physical clocked `BinaryMachine` computability of `verify`.
  verify_bm : BMPolyTimeBoolFn2 verify
  -- Soundness and completeness of `verify` with respect to `rel`.
  verify_spec : ∀ x y : Word, rel x y ↔ verify x y = true
  -- Polynomial witness-length bound.
  polyBound : toSearchProblem.IsPolyBounded

/-- View any `BMVerifiableSearchProblem` as a `HeytingRefutationLattice.VerifiableSearchProblem`. -/
def BMVerifiableSearchProblem.toVerifiableSearchProblem (S : BMVerifiableSearchProblem) :
    VerifiableSearchProblem where
  rel := S.rel
  verify := S.verify
  verify_poly := bm_to_wordExpr_polyTimeFn S.verify_bm
  verify_spec := S.verify_spec
  polyBound := S.polyBound

/-- Reflexivity of `BMPolyReduces`. -/
theorem bm_search_preorder_refl (R : SearchProblem) : BMPolyReduces R R :=
  ⟨fun x => x, fun _ w => w, bmPolyTimeFn_id, bmPolyTimeFn_snd, fun _ _ h => h⟩

/-- Transitivity of `BMPolyReduces`. -/
theorem bm_search_preorder_trans {R S T : SearchProblem}
    (h1 : BMPolyReduces R S) (h2 : BMPolyReduces S T) : BMPolyReduces R T := by
  rcases h1 with ⟨f₁, g₁, hf₁, hg₁, hr₁⟩; rcases h2 with ⟨f₂, g₂, hf₂, hg₂, hr₂⟩
  exact ⟨fun x => f₂ (f₁ x), fun x w => g₁ x (g₂ (f₁ x) w), bmPolyTimeFn_comp hf₂ hf₁,
    bmPolyTimeFn_comp2 hg₁ bmPolyTimeFn_fst (bmPolyTimeFn_comp2 hg₂ (bmPolyTimeFn_comp hf₁ bmPolyTimeFn_fst) bmPolyTimeFn_snd),
    fun x w hw => hr₁ x _ (hr₂ (f₁ x) w hw)⟩

/-- Bottom search problem `botSearch` lies in physical `InBMFP`. -/
theorem bm_botSearch_inBMFP : InBMFP botSearch := ⟨fun _ => [], bmPolyTimeFn_const [], fun _ => rfl⟩

/-- `InBMFP R` holds iff `R` reduces to `botSearch` via physical `BinaryMachine` transducers. -/
theorem bm_inBMFP_iff_reduces_bot (R : SearchProblem) : InBMFP R ↔ BMPolyReduces R botSearch := by
  constructor
  · rintro ⟨f, hf, hsol⟩
    exact ⟨fun _ => [], fun x _ => f x, bmPolyTimeFn_const [], bmPolyTimeFn_comp hf bmPolyTimeFn_fst, fun x _ _ => hsol x⟩
  · rintro ⟨_, g, _, hg, hred⟩
    exact ⟨fun x => g x [], bmPolyTimeFn_comp2 hg bmPolyTimeFn_id (bmPolyTimeFn_const []), fun x => hred x [] rfl⟩

/-- `botSearch` reduces to every search problem in `BMPolyReduces`. -/
theorem bm_botSearch_le (R : SearchProblem) : BMPolyReduces botSearch R :=
  ⟨fun _ => [], fun _ _ => [], bmPolyTimeFn_const [], bmPolyTimeFn_const [], fun _ _ _ => rfl⟩

/-- Every search problem reduces to `topSearch` in `BMPolyReduces`. -/
theorem bm_le_topSearch (R : SearchProblem) : BMPolyReduces R topSearch :=
  ⟨fun _ => [], fun _ _ => [], bmPolyTimeFn_const [], bmPolyTimeFn_const [], fun _ _ h => False.elim h⟩

/-- Downward closure of `InBMFP` under `BMPolyReduces`. -/
theorem bm_inBMFP_of_le {R S : SearchProblem} (hRS : BMPolyReduces R S) (hS : InBMFP S) : InBMFP R :=
  (bm_inBMFP_iff_reduces_bot R).mpr (bm_search_preorder_trans hRS ((bm_inBMFP_iff_reduces_bot S).mp hS))

/-- Left projection `S ⊓ T ≤_BM S`. -/
theorem bm_searchMeet_le_left (S T : SearchProblem) : BMPolyReduces (searchMeet S T) S := by
  refine ⟨fstWord, fun u s => if isPairWord u then tagLeft s else [], bmPolyTimeFn_fst,
    (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isPairWord bmPolyTimeFn_fst)
      (bmPolyTimeFn_comp (bmPolyTimeFn_consBit false) bmPolyTimeFn_snd) (bmPolyTimeFn_const [])).of_eq
        (fun z => by cases h : isPairWord (fstWord z) <;> simp [h, tagLeft]), ?_⟩
  intro u s hs; cases hu : unpairWord u with
  | none =>
      have hnp : isPairWord u = false := Bool.eq_false_iff.mpr fun hb =>
        by obtain ⟨x, y, hxy⟩ := isPairWord_iff.mp hb; rw [hu] at hxy; cases hxy
      simp [searchMeet, hu, hnp]
  | some p =>
      rcases p with ⟨x, y⟩; have hp : isPairWord u = true := isPairWord_iff.mpr ⟨x, y, hu⟩
      have hf : fstWord u = x := by simp [fstWord, hu]
      rw [hf] at hs; simp [searchMeet, hu, hp]; exact Or.inl ⟨s, rfl, hs⟩

/-- Right projection `S ⊓ T ≤_BM T`. -/
theorem bm_searchMeet_le_right (S T : SearchProblem) : BMPolyReduces (searchMeet S T) T := by
  refine ⟨sndWord, fun u t => if isPairWord u then tagRight t else [], bmPolyTimeFn_snd,
    (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isPairWord bmPolyTimeFn_fst)
      (bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) bmPolyTimeFn_snd) (bmPolyTimeFn_const [])).of_eq
        (fun z => by cases h : isPairWord (fstWord z) <;> simp [h, tagRight]), ?_⟩
  intro u t ht; cases hu : unpairWord u with
  | none =>
      have hnp : isPairWord u = false := Bool.eq_false_iff.mpr fun hb =>
        by obtain ⟨x, y, hxy⟩ := isPairWord_iff.mp hb; rw [hu] at hxy; cases hxy
      simp [searchMeet, hu, hnp]
  | some p =>
      rcases p with ⟨x, y⟩; have hp : isPairWord u = true := isPairWord_iff.mpr ⟨x, y, hu⟩
      have hs : sndWord u = y := by simp [sndWord, hu]
      rw [hs] at ht; simp [searchMeet, hu, hp]; exact Or.inr ⟨t, rfl, ht⟩

/-- Greatest-lower-bound property of `searchMeet` in `BMPolyReduces`. -/
theorem bm_le_searchMeet {R S T : SearchProblem} (hS : BMPolyReduces R S) (hT : BMPolyReduces R T) :
    BMPolyReduces R (searchMeet S T) := by
  rcases hS with ⟨f₁, g₁, hf₁, hg₁, hr₁⟩; rcases hT with ⟨f₂, g₂, hf₂, hg₂, hr₂⟩
  refine ⟨fun x => pairWord (f₁ x) (f₂ x), fun x w => if (w.head? == some true) then g₂ x w.tail else g₁ x w.tail,
    bmPolyTimeFn_pair hf₁ hf₂,
    bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_headBit bmPolyTimeFn_snd)
      (bmPolyTimeFn_comp2 hg₂ bmPolyTimeFn_fst (bmPolyTimeFn_comp bmPolyTimeFn_tailW bmPolyTimeFn_snd))
      (bmPolyTimeFn_comp2 hg₁ bmPolyTimeFn_fst (bmPolyTimeFn_comp bmPolyTimeFn_tailW bmPolyTimeFn_snd)) |>.of_eq
        (fun z => by cases sndWord z with | nil => rfl | cons b _ => cases b <;> rfl),
    fun x w hw => ?_⟩
  simp only [searchMeet, unpairWord_pairWord] at hw
  rcases hw with ⟨s, rfl, hs⟩ | ⟨t, rfl, ht⟩
  · simpa [tagLeft] using hr₁ x s hs
  · simpa [tagRight] using hr₂ x t ht

/-- Left injection `S ≤_BM S ⊔ T`. -/
theorem bm_searchJoin_left_le (S T : SearchProblem) : BMPolyReduces S (searchJoin S T) :=
  ⟨tagLeft, fun _ w => w, bmPolyTimeFn_consBit false, bmPolyTimeFn_snd, fun _ _ h => h⟩

/-- Right injection `T ≤_BM S ⊔ T`. -/
theorem bm_searchJoin_right_le (S T : SearchProblem) : BMPolyReduces T (searchJoin S T) :=
  ⟨tagRight, fun _ w => w, bmPolyTimeFn_consBit true, bmPolyTimeFn_snd, fun _ _ h => h⟩

/-- Least-upper-bound property of `searchJoin` in `BMPolyReduces`. -/
theorem bm_searchJoin_le {R S T : SearchProblem} (hR : BMPolyReduces R T) (hS : BMPolyReduces S T) :
    BMPolyReduces (searchJoin R S) T := by
  rcases hR with ⟨f₁, g₁, hf₁, hg₁, hr₁⟩; rcases hS with ⟨f₂, g₂, hf₂, hg₂, hr₂⟩
  refine ⟨fun u => match u with | [] => [] | false :: x => f₁ x | true :: y => f₂ y,
    fun u w => match u with | [] => [] | false :: x => g₁ x w | true :: y => g₂ y w,
    (bmPolyTimeFn_ite bmPolyTimeFn_isNil (bmPolyTimeFn_const [])
      (bmPolyTimeFn_ite bmPolyTimeFn_headBit (bmPolyTimeFn_comp hf₂ bmPolyTimeFn_tailW)
        (bmPolyTimeFn_comp hf₁ bmPolyTimeFn_tailW))).of_eq (fun u => by cases u with | nil => simp | cons b _ => cases b <;> simp),
    (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isNil bmPolyTimeFn_fst) (bmPolyTimeFn_const [])
      (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_headBit bmPolyTimeFn_fst)
        (bmPolyTimeFn_comp2 hg₂ (bmPolyTimeFn_comp bmPolyTimeFn_tailW bmPolyTimeFn_fst) bmPolyTimeFn_snd)
        (bmPolyTimeFn_comp2 hg₁ (bmPolyTimeFn_comp bmPolyTimeFn_tailW bmPolyTimeFn_fst) bmPolyTimeFn_snd))).of_eq
          (fun z => by cases h : fstWord z with | nil => simp [h] | cons b _ => cases b <;> simp [h]),
    fun u w hw => by cases u with | nil => rfl | cons b rest => cases b; exact hr₁ rest w hw; exact hr₂ rest w hw⟩

/-- Left monotonicity of `searchMeet` in `BMPolyReduces`. -/
theorem bm_searchMeet_mono_left {R₁ R₂ A : SearchProblem} (h : BMPolyReduces R₁ R₂) :
    BMPolyReduces (searchMeet R₁ A) (searchMeet R₂ A) :=
  bm_le_searchMeet (bm_search_preorder_trans (bm_searchMeet_le_left R₁ A) h) (bm_searchMeet_le_right R₁ A)

/-- Right monotonicity of `searchMeet` in `BMPolyReduces`. -/
theorem bm_searchMeet_mono_right {R A₁ A₂ : SearchProblem} (h : BMPolyReduces A₁ A₂) :
    BMPolyReduces (searchMeet R A₁) (searchMeet R A₂) :=
  bm_le_searchMeet (bm_searchMeet_le_left R A₁) (bm_search_preorder_trans (bm_searchMeet_le_right R A₁) h)

/-- Distributivity `(R₁ ⊔ R₂) ⊓ A ≤_BM (R₁ ⊓ A) ⊔ (R₂ ⊓ A)` in `BMPolyReduces`. -/
theorem bm_searchMeet_distrib_left (R₁ R₂ A : SearchProblem) :
    BMPolyReduces (searchMeet (searchJoin R₁ R₂) A) (searchJoin (searchMeet R₁ A) (searchMeet R₂ A)) := by
  let f : Word → Word := fun u =>
    if isPairWord u then
      match fstWord u with
      | [] => []
      | false :: x => tagLeft (pairWord x (sndWord u))
      | true :: y => tagRight (pairWord y (sndWord u))
    else []
  let g : Word → Word → Word := fun u w =>
    if isPairWord u then if (fstWord u).isEmpty then tagLeft [] else w else []
  refine ⟨f, g, ?_, ?_, ?_⟩
  · have hpx := bmPolyTimeFn_pair (bmPolyTimeFn_comp bmPolyTimeFn_tailW bmPolyTimeFn_fst) bmPolyTimeFn_snd
    exact (bmPolyTimeFn_ite bmPolyTimeFn_isPairWord
      (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isNil bmPolyTimeFn_fst) (bmPolyTimeFn_const [])
        (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_headBit bmPolyTimeFn_fst)
          (bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) hpx)
          (bmPolyTimeFn_comp (bmPolyTimeFn_consBit false) hpx))) (bmPolyTimeFn_const [])).of_eq fun u => by
      dsimp only [f]
      cases hp : isPairWord u with
      | false => simp [hp]
      | true =>
          cases h : fstWord u with
          | nil => simp [hp, h]
          | cons b _ => cases b <;> simp [hp, h, tagLeft, tagRight]
  · exact (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isPairWord bmPolyTimeFn_fst)
      (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isNil (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_fst))
        (bmPolyTimeFn_const (tagLeft [])) bmPolyTimeFn_snd) (bmPolyTimeFn_const [])).of_eq fun z => by
      dsimp only [g]; cases hp : isPairWord (fstWord z) with | false => simp [hp] | true => cases h : fstWord (fstWord z) <;> simp [hp, h]
  · intro u w hw; cases hu : unpairWord u with
    | none =>
        have hnp : isPairWord u = false := Bool.eq_false_iff.mpr fun hb =>
          by obtain ⟨x, y, hxy⟩ := isPairWord_iff.mp hb; rw [hu] at hxy; cases hxy
        simp [searchMeet, hu, g, hnp]
    | some p =>
        rcases p with ⟨x, y⟩; have hp : isPairWord u = true := isPairWord_iff.mpr ⟨x, y, hu⟩
        have hfu : fstWord u = x := by simp [fstWord, hu]
        have hsu : sndWord u = y := by simp [sndWord, hu]
        cases x with
        | nil => simp [searchMeet, searchJoin, hu, g, hp, hfu]
        | cons b rest =>
            cases b <;> simp only [f, g, hp, hfu, hsu, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, searchJoin, tagLeft, tagRight,
              searchMeet, unpairWord_pairWord, hu] at hw ⊢ <;> exact hw

/-- Canonical physical `BinaryMachine` candidate reduction word `(pf, pg, c)`. -/
def bmEncodeImplCand (pf pg : BinaryMachine.Program) (c : Nat) : Word :=
  pairWord (pairWord (encBMProg pf) (encBMProg pg)) (List.replicate c true)

/-- Every `bmEncodeImplCand` satisfies `isWellFormedImplCand`. -/
theorem isWellFormedImplCand_bmEncode (pf pg : BinaryMachine.Program) (c : Nat) :
    isWellFormedImplCand (bmEncodeImplCand pf pg c) = true := by
  simp [isWellFormedImplCand, bmEncodeImplCand]

/-- `bmPolyTimeFn_isWellFormedImplCand`: well-formedness of candidate encodings is decidable in
`BMPolyTimeFn`. -/
theorem bmPolyTimeFn_isWellFormedImplCand : BMPolyTimeFn (fun M => [isWellFormedImplCand M]) :=
  (bmPolyTimeFn_iteBool bmPolyTimeFn_isPairWord
    (bmPolyTimeFn_eq (bmPolyTimeFn_pair (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_fst)
      (bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_fst)) bmPolyTimeFn_fst)
    (bmPolyTimeFn_const [false])).of_eq fun M => by
    by_cases hm : pairWord (fstWord M) (sndWord M) = M <;> simp [isWellFormedImplCand, isPairWord, hm]

/-- Degree-`d` physical `BinaryMachine` Heyting implication / refutation search problem
`BMRefute_d(S → T)`: given a candidate pair `(pf, pg, c)` of encoded `BinaryMachine`s, produce a
counterexample `(y, w)` where `T(pf(y), w)` holds yet `S(y, pg(y, w))` fails. -/
def bmSearchImplDeg (d : Nat) (S T : SearchProblem) : SearchProblem where
  rel M z :=
    if isWellFormedImplCand M then
      let cf := fstWord (fstWord M); let cg := sndWord (fstWord M); let c := (sndWord M).length
      match unpairWord z with
      | none => False
      | some (y, w) => T.rel (evalBMCodeBounded c d cf y) w ∧ ¬ S.rel y (evalBMCodeBounded c d cg z)
    else True

/-- Degree-`d` physical `BinaryMachine` self-refutation problem `BMRefute_d(S) := BMRefute_d(S → ⊥)`. -/
def bmSearchNegDeg (d : Nat) (S : SearchProblem) : SearchProblem :=
  bmSearchImplDeg d S botSearch

private theorem bmSearchImplDeg_rel_wf (d : Nat) (S T : SearchProblem) (M z : Word)
    (hwf : isWellFormedImplCand M = true) :
    (bmSearchImplDeg d S T).rel M z ↔
      match unpairWord z with
      | none => False
      | some (y, w) =>
          T.rel (evalBMCodeBounded (sndWord M).length d (fstWord (fstWord M)) y) w ∧
          ¬ S.rel y (evalBMCodeBounded (sndWord M).length d (sndWord (fstWord M)) z) := by
  simp only [bmSearchImplDeg, hwf, ↓reduceIte]

private theorem bmSearchImplDeg_rel_not_wf (d : Nat) (S T : SearchProblem) (M z : Word)
    (hwf : isWellFormedImplCand M = false) :
    (bmSearchImplDeg d S T).rel M z ↔ True := by
  simp only [bmSearchImplDeg, hwf, Bool.false_eq_true, ↓reduceIte]

private theorem bmSearchImplDeg_bmEncode (d : Nat) (S T : SearchProblem)
    (p₁ p₂ : BinaryMachine.Program) (c : Nat) (z : Word) :
    (bmSearchImplDeg d S T).rel (bmEncodeImplCand p₁ p₂ c) z ↔
      ∃ y w, unpairWord z = some (y, w) ∧
        T.rel (evalBMCodeBounded c d (encBMProg p₁) y) w ∧
        ¬ S.rel y (evalBMCodeBounded c d (encBMProg p₂) z) := by
  dsimp only [bmSearchImplDeg]
  rw [isWellFormedImplCand_bmEncode]
  simp only [↓reduceIte, bmEncodeImplCand, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
  cases hu : unpairWord z with
  | none => simp
  | some p => rcases p with ⟨y, w⟩; simp

attribute [irreducible] bmSearchImplDeg

/-- **Physical `BinaryMachine` Degree-Indexed Heyting Adjunction:**
For any search problems `R, T` and `BinaryMachine`-verifiable search problem `S`,
`R ⊓ S ≤_BM T` iff there exists a fixed degree `d` such that `R ≤_BM BMRefute_d(S → T)`. -/
theorem bm_verifiable_searchMeet_le_iff_exists_searchImplDeg
    (R : SearchProblem) (S : BMVerifiableSearchProblem) (T : SearchProblem) :
    BMPolyReduces (searchMeet R S.toSearchProblem) T ↔
      ∃ d : Nat, BMPolyReduces R (bmSearchImplDeg d S.toSearchProblem T) := by
  constructor
  · rintro ⟨f, g, hf, hg, hred⟩
    rcases hf with ⟨wf⟩
    have hgAux : BMPolyTimeFn (fun v => (g (pairWord (fstWord v) (fstWord (sndWord v))) (sndWord (sndWord v))).tail) :=
      bmPolyTimeFn_comp bmPolyTimeFn_tailW (bmPolyTimeFn_comp2 hg
        (bmPolyTimeFn_pair bmPolyTimeFn_fst (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_snd))
        (bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_snd))
    rcases hgAux with ⟨wg⟩
    obtain ⟨d, hd_eq⟩ : ∃ d : Nat, d = max 1 (max wf.deg wg.deg) := ⟨_, rfl⟩
    obtain ⟨C₀, hC₀_eq⟩ : ∃ C₀ : Nat, C₀ = wf.coeff * 3 ^ wf.deg + wg.coeff * 3 ^ wg.deg + 6 := ⟨_, rfl⟩
    have h1d : 1 ≤ d := hd_eq ▸ le_max_left _ _
    have hdwf : wf.deg ≤ d := hd_eq ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have hdwg : wg.deg ≤ d := hd_eq ▸ le_trans (le_max_right _ _) (le_max_right _ _)
    have hCwf : wf.coeff * 3 ^ wf.deg + 6 ≤ C₀ := by rw [hC₀_eq]; omega
    have hCwg : wg.coeff * 3 ^ wg.deg + 6 ≤ C₀ := by rw [hC₀_eq]; omega
    refine ⟨d,
      fun x => bmEncodeImplCand (prependPrefixBM (SATCertificate.unary x.length ++ x) wf.prog)
        (prependPrefixBM (SATCertificate.unary x.length ++ x) wg.prog) (C₀ * (x.length + 1) ^ d),
      fun x z => (g (pairWord x (fstWord z)) (sndWord z)).tail, ?_, ?_, ?_⟩
    · exact bmPolyTimeFn_pair (bmPolyTimeFn_pair (bmPolyTimeFn_encBMProg_prepend wf.prog wf.prog_ne_nil)
        (bmPolyTimeFn_encBMProg_prepend wg.prog wg.prog_ne_nil)) (bmPolyTimeFn_polyBudget C₀ d)
    · exact bmPolyTimeFn_comp bmPolyTimeFn_tailW (bmPolyTimeFn_comp2 hg
        (bmPolyTimeFn_pair bmPolyTimeFn_fst (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_snd))
        (bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_snd))
    · intro x z hz
      obtain ⟨y, w, hzu, hT, hnS⟩ := (bmSearchImplDeg_bmEncode d S.toSearchProblem T
        (prependPrefixBM (SATCertificate.unary x.length ++ x) wf.prog)
        (prependPrefixBM (SATCertificate.unary x.length ++ x) wg.prog)
        (C₀ * (x.length + 1) ^ d) z).mp hz
      clear hz
      let pref := SATCertificate.unary x.length ++ x
      have hpref_ne : pref ≠ [] := by simp [pref, SATCertificate.unary]
      have hpref_len : pref.length = 2 * x.length + 1 := by simp [pref, SATCertificate.unary_length]; omega
      have hbud_bound : ∀ (a : Word) (cc dd : Nat), dd ≤ d → cc * 3 ^ dd + 6 ≤ C₀ →
          2 * pref.length + cc * ((pref ++ a).length + 1) ^ dd ≤ (C₀ * (x.length + 1) ^ d + 1) * (a.length + 1) ^ d := by
        intro a cc dd hdd hcc
        have hnx : 1 ≤ x.length + 1 := Nat.succ_pos _; have hna : 1 ≤ a.length + 1 := Nat.succ_pos _
        have hlen : (pref ++ a).length + 1 ≤ 3 * ((x.length + 1) * (a.length + 1)) := by
          have hm : (x.length + 1) * (a.length + 1) = x.length * a.length + x.length + a.length + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          simp only [List.length_append, hpref_len, hm]; omega
        have hpow : ((pref ++ a).length + 1) ^ dd ≤ 3 ^ dd * ((x.length + 1) ^ d * (a.length + 1) ^ d) := by
          calc ((pref ++ a).length + 1) ^ dd ≤ (3 * ((x.length + 1) * (a.length + 1))) ^ dd := Nat.pow_le_pow_left hlen dd
            _ = 3 ^ dd * ((x.length + 1) * (a.length + 1)) ^ dd := Nat.mul_pow ..
            _ = 3 ^ dd * ((x.length + 1) ^ dd * (a.length + 1) ^ dd) := by rw [Nat.mul_pow]
            _ ≤ 3 ^ dd * ((x.length + 1) ^ d * (a.length + 1) ^ d) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right hnx hdd) (Nat.pow_le_pow_right hna hdd))
        have hterm1 : cc * ((pref ++ a).length + 1) ^ dd ≤ (cc * 3 ^ dd) * ((x.length + 1) ^ d * (a.length + 1) ^ d) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cc hpow
        have hterm2 : 2 * pref.length ≤ 6 * ((x.length + 1) ^ d * (a.length + 1) ^ d) := by
          have hx1 : x.length + 1 ≤ (x.length + 1) ^ d := Nat.le_self_pow (by omega) _
          have ha1 : 1 ≤ (a.length + 1) ^ d := nat_pow_pos hna d
          have hle : x.length + 1 ≤ (x.length + 1) ^ d * (a.length + 1) ^ d := le_trans hx1 (Nat.le_mul_of_pos_right _ ha1)
          omega
        have hsum : 2 * pref.length + cc * ((pref ++ a).length + 1) ^ dd ≤ C₀ * ((x.length + 1) ^ d * (a.length + 1) ^ d) := by
          have := Nat.mul_le_mul_right ((x.length + 1) ^ d * (a.length + 1) ^ d) hcc
          rw [Nat.add_mul] at this; omega
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
      have hf_eq : evalBMCodeBounded (C₀ * (x.length + 1) ^ d) d (encBMProg (prependPrefixBM pref wf.prog)) y = f (pairWord x y) := by
        rw [evalBMCodeBounded_eq]
        have hp := evalTransducer_prependPrefixBM pref y wf.prog
          (wf.coeff * ((pref ++ y).length + 1) ^ wf.deg) (f (pairWord x y)) hpref_ne wf.prog_ne_nil (wf.spec (pairWord x y))
        obtain ⟨t, ht, fin, hex, hh⟩ := (evalTransducer_spec ..).mp hp
        have hmon := (evalTransducer_spec ..).mpr ⟨t, le_trans ht (hbud_bound y wf.coeff wf.deg hdwf hCwf), fin, hex, hh⟩
        rw [hmon]; rfl
      have hg_eq : evalBMCodeBounded (C₀ * (x.length + 1) ^ d) d (encBMProg (prependPrefixBM pref wg.prog)) z =
        (g (pairWord x (fstWord z)) (sndWord z)).tail := by
        rw [evalBMCodeBounded_eq]
        have hp := evalTransducer_prependPrefixBM pref z wg.prog
          (wg.coeff * ((pref ++ z).length + 1) ^ wg.deg) _ hpref_ne wg.prog_ne_nil (wg.spec (pairWord x z))
        obtain ⟨t, ht, fin, hex, hh⟩ := (evalTransducer_spec ..).mp hp
        have hmon := (evalTransducer_spec ..).mpr ⟨t, le_trans ht (hbud_bound z wg.coeff wg.deg hdwg hCwg), fin, hex, hh⟩
        rw [hmon]; simp [fstWord_pairWord, sndWord_pairWord]
      have hfz : fstWord z = y := by simp [fstWord, hzu]
      have hsz : sndWord z = w := by simp [sndWord, hzu]
      rw [hf_eq] at hT; rw [hg_eq, hfz, hsz] at hnS
      have hmeet := hred (pairWord x y) w hT; simp only [searchMeet, unpairWord_pairWord] at hmeet
      rcases hmeet with ⟨r, hgr, hr⟩ | ⟨s, hgs, hs⟩
      · simp only [hfz, hsz, hgr, tagLeft, List.tail_cons]; exact hr
      · exact absurd (by simpa [hgs, tagRight] using hs) hnS
  · rintro ⟨d, f, g, hf, hg, hred⟩
    let fMeet : Word → Word := fun u =>
      let M := f (fstWord u)
      if isPairWord u && isWellFormedImplCand M then evalBMCodeBounded (sndWord M).length d (fstWord (fstWord M)) (sndWord u) else []
    let gMeet : Word → Word → Word := fun u w =>
      let x := fstWord u; let y := sndWord u; let M := f x
      if isPairWord u then
        if isWellFormedImplCand M then
          let s := evalBMCodeBounded (sndWord M).length d (sndWord (fstWord M)) (pairWord y w)
          if S.verify y s then tagRight s else tagLeft (g x (pairWord y w))
        else tagLeft (g x [])
      else []
    refine ⟨fMeet, gMeet, ?_, ?_, ?_⟩
    · have hM := bmPolyTimeFn_comp hf bmPolyTimeFn_fst
      have hev := bmPolyTimeFn_evalBMCodeBounded (bmPolyTimeFn_comp bmPolyTimeFn_fst
        (bmPolyTimeFn_comp bmPolyTimeFn_fst hM)) bmPolyTimeFn_snd (bmPolyTimeFn_comp bmPolyTimeFn_snd hM) d
      have hcond : BMPolyTimeFn (fun u => [isPairWord u && isWellFormedImplCand (f (fstWord u))]) :=
        (bmPolyTimeFn_ite bmPolyTimeFn_isPairWord (bmPolyTimeFn_comp bmPolyTimeFn_isWellFormedImplCand hM)
          (bmPolyTimeFn_const [false])).of_eq fun u => by cases h : isPairWord u <;> simp [h]
      exact (bmPolyTimeFn_ite hcond hev (bmPolyTimeFn_const [])).of_eq fun u => by
        dsimp only [fMeet]; cases h1 : isPairWord u <;> cases h2 : isWellFormedImplCand (f (fstWord u)) <;> simp [h1, h2]
    · have hx := bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_fst
      have hy := bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_fst
      have hM := bmPolyTimeFn_comp hf hx
      have hpyw := bmPolyTimeFn_pair hy bmPolyTimeFn_snd
      have hs := bmPolyTimeFn_evalBMCodeBounded (bmPolyTimeFn_comp bmPolyTimeFn_snd (bmPolyTimeFn_comp bmPolyTimeFn_fst hM)) hpyw
        (bmPolyTimeFn_comp bmPolyTimeFn_snd hM) d
      have hver := bmPolyTimeFn_comp2_bool S.verify_bm hy hs
      have hbr := bmPolyTimeFn_ite hver (bmPolyTimeFn_comp (bmPolyTimeFn_consBit true) hs)
        (bmPolyTimeFn_comp (bmPolyTimeFn_consBit false) (bmPolyTimeFn_comp2 hg hx hpyw))
      have hwf := bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isWellFormedImplCand hM) hbr
        (bmPolyTimeFn_comp (bmPolyTimeFn_consBit false) (bmPolyTimeFn_comp2 hg hx (bmPolyTimeFn_const [])))
      exact (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isPairWord bmPolyTimeFn_fst) hwf (bmPolyTimeFn_const [])).of_eq fun z => by
        dsimp only [gMeet]
        set b1 := isPairWord (fstWord z)
        set b2 := isWellFormedImplCand (f (fstWord (fstWord z)))
        set s0 := evalBMCodeBounded (sndWord (f (fstWord (fstWord z)))).length d
          (sndWord (fstWord (f (fstWord (fstWord z))))) (pairWord (sndWord (fstWord z)) (sndWord z))
        set b3 := S.verify (sndWord (fstWord z)) s0
        cases b1 <;> cases b2 <;> cases b3 <;> rfl
    · intro u w hT; cases hu : unpairWord u with
      | none =>
          have hnp : isPairWord u = false := Bool.eq_false_iff.mpr fun hb =>
            by obtain ⟨x, y, hxy⟩ := isPairWord_iff.mp hb; rw [hu] at hxy; cases hxy
          simp [searchMeet, hu, gMeet, hnp]
      | some p =>
          rcases p with ⟨x, y⟩; have hp : isPairWord u = true := isPairWord_iff.mpr ⟨x, y, hu⟩
          have hfu : fstWord u = x := by simp [fstWord, hu]
          have hsu : sndWord u = y := by simp [sndWord, hu]
          by_cases hwfM : isWellFormedImplCand (f x) = true
          · let s := evalBMCodeBounded (sndWord (f x)).length d (sndWord (fstWord (f x))) (pairWord y w)
            have hg_b : gMeet u w = if S.verify y s then tagRight s else tagLeft (g x (pairWord y w)) := by
              simp only [gMeet, hp, hfu, hsu, hwfM, ↓reduceIte]; rfl
            by_cases hvs : S.verify y s = true
            · simp only [searchMeet, hu, hg_b, hvs, ↓reduceIte]; exact Or.inr ⟨s, rfl, (S.verify_spec y s).mpr hvs⟩
            · simp only [searchMeet, hu, hg_b, hvs, Bool.false_eq_true, ↓reduceIte]
              have hnS : ¬ S.rel y s := fun hr => hvs ((S.verify_spec y s).mp hr)
              have hfT : T.rel (evalBMCodeBounded (sndWord (f x)).length d (fstWord (fstWord (f x))) y) w := by
                simpa [fMeet, hp, hwfM, hfu, hsu] using hT
              exact Or.inl ⟨g x (pairWord y w), rfl, hred x (pairWord y w)
                ((bmSearchImplDeg_rel_wf d S.toSearchProblem T (f x) (pairWord y w) hwfM).mpr
                  (by simp only [unpairWord_pairWord]; exact ⟨hfT, hnS⟩))⟩
          · have hwfF : isWellFormedImplCand (f x) = false := Bool.eq_false_iff.mpr hwfM
            simp only [searchMeet, hu, gMeet, hp, hfu, hwfF, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl ⟨g x [], rfl, hred x []
              ((bmSearchImplDeg_rel_not_wf d S.toSearchProblem T (f x) [] hwfF).mpr trivial)⟩

/-- **Physical `BinaryMachine` Intuitionistic Non-Contradiction:**
`S ⊓ BMRefute_d(S)` is solved by a physical clocked `BinaryMachine` transducer. -/
theorem bm_searchMeet_negDeg_inBMFP (S : BMVerifiableSearchProblem) (d : Nat) :
    InBMFP (searchMeet S.toSearchProblem (bmSearchNegDeg d S.toSearchProblem)) :=
  (bm_inBMFP_iff_reduces_bot _).mpr <| bm_search_preorder_trans
    (bm_le_searchMeet (bm_searchMeet_le_right _ _) (bm_searchMeet_le_left _ _))
    ((bm_verifiable_searchMeet_le_iff_exists_searchImplDeg _ S botSearch).mpr ⟨d, bm_search_preorder_refl _⟩)

/-- **Headline Physical `BinaryMachine` Intuitionistic Complexity Theorem:**
If `R` reduces in physical `BinaryMachine` polynomial time both to a `BinaryMachine`-verifiable
search problem `S` and to its physical refutation `BMRefute_d(S)`, then `R ∈ InBMFP`. -/
theorem bm_reduces_to_both_and_refute_implies_bm_fp {R : SearchProblem} {S : BMVerifiableSearchProblem} {d : Nat}
    (hS : BMPolyReduces R S.toSearchProblem) (hNeg : BMPolyReduces R (bmSearchNegDeg d S.toSearchProblem)) :
    InBMFP R :=
  (bm_inBMFP_iff_reduces_bot R).mpr <| bm_search_preorder_trans
    (bm_le_searchMeet (bm_search_preorder_refl R) hS)
    ((bm_verifiable_searchMeet_le_iff_exists_searchImplDeg R S botSearch).mpr ⟨d, hNeg⟩)

/-- Downward-closed, join-closed non-empty ideal of `SearchProblem`s under physical `BMPolyReduces`. -/
structure BMSearchIdeal where
  -- Ideal membership predicate.
  mem : SearchProblem → Prop
  -- Bottom problem belongs to every ideal.
  has_bot : mem botSearch
  -- Closure downward under physical `BMPolyReduces`.
  downward : ∀ {R S : SearchProblem}, BMPolyReduces R S → mem S → mem R
  -- Closure under binary disjoint-sum join `searchJoin`.
  join_closed : ∀ {R S : SearchProblem}, mem R → mem S → mem (searchJoin R S)

namespace BMSearchIdeal

/-- Extensionality for `BMSearchIdeal`. -/
@[ext] theorem ext {I J : BMSearchIdeal} (h : ∀ R, I.mem R ↔ J.mem R) : I = J := by
  rcases I with ⟨m₁, _, _, _⟩; rcases J with ⟨m₂, _, _, _⟩
  have hm : m₁ = m₂ := funext fun R => propext (h R); subst hm; rfl

/-- Principal ideal `↓S` generated by a search problem `S` under `BMPolyReduces`. -/
def principal (S : SearchProblem) : BMSearchIdeal where
  mem R := BMPolyReduces R S
  has_bot := bm_botSearch_le S
  downward := bm_search_preorder_trans
  join_closed h₁ h₂ := bm_searchJoin_le h₁ h₂

/-- Ideal meet `I ⊓ J` (`I ∩ J`). -/
def infIdeal (I J : BMSearchIdeal) : BMSearchIdeal where
  mem R := I.mem R ∧ J.mem R
  has_bot := ⟨I.has_bot, J.has_bot⟩
  downward hRS hS := ⟨I.downward hRS hS.1, J.downward hRS hS.2⟩
  join_closed h₁ h₂ := ⟨I.join_closed h₁.1 h₂.1, J.join_closed h₁.2 h₂.2⟩

/-- Ideal join `I ⊔ J`: downward closure of `searchJoin` over `I × J`. -/
def supIdeal (I J : BMSearchIdeal) : BMSearchIdeal where
  mem R := ∃ A B : SearchProblem, I.mem A ∧ J.mem B ∧ BMPolyReduces R (searchJoin A B)
  has_bot := ⟨botSearch, botSearch, I.has_bot, J.has_bot, bm_botSearch_le _⟩
  downward hRT hT := let ⟨A, B, hA, hB, hTB⟩ := hT; ⟨A, B, hA, hB, bm_search_preorder_trans hRT hTB⟩
  join_closed := by
    rintro R₁ R₂ ⟨A₁, B₁, hA₁, hB₁, hR₁⟩ ⟨A₂, B₂, hA₂, hB₂, hR₂⟩
    refine ⟨searchJoin A₁ A₂, searchJoin B₁ B₂, I.join_closed hA₁ hA₂, J.join_closed hB₁ hB₂, bm_searchJoin_le ?_ ?_⟩
    · exact bm_search_preorder_trans hR₁ (bm_searchJoin_le (bm_search_preorder_trans (bm_searchJoin_left_le ..)
        (bm_searchJoin_left_le ..)) (bm_search_preorder_trans (bm_searchJoin_left_le ..) (bm_searchJoin_right_le ..)))
    · exact bm_search_preorder_trans hR₂ (bm_searchJoin_le (bm_search_preorder_trans (bm_searchJoin_right_le ..)
        (bm_searchJoin_left_le ..)) (bm_search_preorder_trans (bm_searchJoin_right_le ..) (bm_searchJoin_right_le ..)))

instance : PartialOrder BMSearchIdeal where
  le I J := ∀ R, I.mem R → J.mem R
  le_refl _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ R hR := h₂₃ R (h₁₂ R hR)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun R => ⟨h₁₂ R, h₂₁ R⟩

instance : OrderBot BMSearchIdeal where
  bot := ⟨InBMFP, bm_botSearch_inBMFP, fun hRS hS => bm_inBMFP_of_le hRS hS,
    fun hR hS => (bm_inBMFP_iff_reduces_bot _).mpr (bm_searchJoin_le ((bm_inBMFP_iff_reduces_bot _).mp hR)
      ((bm_inBMFP_iff_reduces_bot _).mp hS))⟩
  bot_le I R hR := I.downward ((bm_inBMFP_iff_reduces_bot R).mp hR) I.has_bot

instance : OrderTop BMSearchIdeal where
  top := ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  le_top _ _ _ := trivial

instance : Lattice BMSearchIdeal where
  inf := infIdeal; sup := supIdeal
  inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ R hR := ⟨h₁ R hR, h₂ R hR⟩
  le_sup_left _ J R hR := ⟨R, botSearch, hR, J.has_bot, bm_searchJoin_left_le R botSearch⟩
  le_sup_right I _ R hR := ⟨botSearch, R, I.has_bot, hR, bm_searchJoin_right_le botSearch R⟩
  sup_le _ _ K hIK hJK _ := fun ⟨A, B, hA, hB, hRAB⟩ => K.downward hRAB (K.join_closed (hIK A hA) (hJK B hB))

instance : HImp BMSearchIdeal where
  himp I J :=
    { mem := fun R => ∀ A : SearchProblem, I.mem A → J.mem (searchMeet R A)
      has_bot := fun A _ => J.downward (bm_searchMeet_le_left botSearch A) J.has_bot
      downward := fun hRS hS A hA => J.downward (bm_searchMeet_mono_left hRS) (hS A hA)
      join_closed := fun hR₁ hR₂ A hA => J.downward (bm_searchMeet_distrib_left _ _ A) (J.join_closed (hR₁ A hA) (hR₂ A hA)) }

instance : Compl BMSearchIdeal where compl I := I ⇨ ⊥

/-- Exact Heyting adjunction `I ⊓ J ≤ K ↔ I ≤ J ⇨ K` on `BMSearchIdeal`. -/
theorem searchMeet_le_iff_le_searchImpl (I J K : BMSearchIdeal) : I ⊓ J ≤ K ↔ I ≤ J ⇨ K := by
  constructor
  · intro h R hR A hA; exact h (searchMeet R A) ⟨I.downward (bm_searchMeet_le_left R A) hR, J.downward (bm_searchMeet_le_right R A) hA⟩
  · intro h R hIJ; exact K.downward (bm_le_searchMeet (bm_search_preorder_refl R) (bm_search_preorder_refl R)) (h R hIJ.1 R hIJ.2)

instance : HeytingAlgebra BMSearchIdeal where
  le_himp_iff I J K := (searchMeet_le_iff_le_searchImpl I J K).symm
  himp_bot _ := rfl

instance : Nontrivial BMSearchIdeal :=
  ⟨⟨⊥, ⊤, fun h => by
    have htop : InBMFP topSearch := (congrArg (fun I : BMSearchIdeal => I.mem topSearch) h).mpr trivial
    obtain ⟨f, _, hsol⟩ := htop; exact hsol []⟩⟩

end BMSearchIdeal

/-- Heyting model assigning each propositional atom to a `BMSearchIdeal`. -/
def bmSearchHeytingModel (v : Nat → BMSearchIdeal) : FFL.Propositional.Heyting.Model Nat where
  Algebra := BMSearchIdeal
  valAtom := v

/-- Evaluate an intuitionistic propositional formula in `BMSearchIdeal` under assignment `v`. -/
def bmEvalIPCOnIdeal (φ : FFL.Propositional.Formula Nat) (v : Nat → BMSearchIdeal) : BMSearchIdeal :=
  FFL.Propositional.Formula.hVal v φ

@[simp] private theorem bmEvalIPCOnIdeal_atom (i : Nat) (v : Nat → BMSearchIdeal) :
    bmEvalIPCOnIdeal (.atom i) v = v i := rfl
@[simp] private theorem bmEvalIPCOnIdeal_falsum (v : Nat → BMSearchIdeal) :
    bmEvalIPCOnIdeal ⊥ v = ⊥ := rfl
@[simp] private theorem bmEvalIPCOnIdeal_or (φ ψ : FFL.Propositional.Formula Nat) (v : Nat → BMSearchIdeal) :
    bmEvalIPCOnIdeal (φ ⋎ ψ) v = bmEvalIPCOnIdeal φ v ⊔ bmEvalIPCOnIdeal ψ v := rfl
@[simp] private theorem bmEvalIPCOnIdeal_imp (φ ψ : FFL.Propositional.Formula Nat) (v : Nat → BMSearchIdeal) :
    bmEvalIPCOnIdeal (φ 🡒 ψ) v = bmEvalIPCOnIdeal φ v ⇨ bmEvalIPCOnIdeal ψ v := rfl
@[simp] private theorem bmEvalIPCOnIdeal_neg (φ : FFL.Propositional.Formula Nat) (v : Nat → BMSearchIdeal) :
    bmEvalIPCOnIdeal (∼φ) v = (bmEvalIPCOnIdeal φ v)ᶜ := FFL.Propositional.Formula.hVal_neg v φ

/-- Evaluate an intuitionistic propositional formula on search problems via principal `BMSearchIdeal`s. -/
def bmEvalIPCOnSearch (φ : FFL.Propositional.Formula Nat) (ρ : Nat → SearchProblem) : BMSearchIdeal :=
  bmEvalIPCOnIdeal φ (fun i => BMSearchIdeal.principal (ρ i))

/-- **Soundness of Intuitionistic Propositional Logic (`IPC`) on Physical `BinaryMachine` Search Ideals:**
Every theorem of `FFL.Propositional.Hilbert.Int` evaluates identically to `⊤` in `BMSearchIdeal`. -/
theorem bm_ipc_sound_on_search_lattice {φ : FFL.Propositional.Formula Nat}
    (h : (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ)
    (ρ : Nat → SearchProblem) : bmEvalIPCOnSearch φ ρ = ⊤ := by
  let M : FFL.Propositional.Heyting.Model Nat :=
    bmSearchHeytingModel (fun i => BMSearchIdeal.principal (ρ i))
  have hM : M ⊧* (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) := by
    constructor
    intro ψ hψ
    rcases hψ with ⟨χ, rfl⟩
    change (FFL.Propositional.Formula.hVal M.valAtom (⊥ 🡒 χ) : BMSearchIdeal) = ⊤
    simp [FFL.Propositional.Formula.hVal]
  exact FFL.Propositional.Heyting.Model.mod_models_iff.mp
    (FFL.Propositional.Heyting.Model.sound h) M hM

/-- Physical `BinaryMachine` `(FP/poly)_{io}` predicate. -/
def InBMFPPolyIO (S : SearchProblem) : Prop :=
  ∃ (M : Word → Word → Word) (c k : Nat), BMPolyTimeFn2 M ∧
    ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ ∃ a : Word, a.length ≤ c * (n + 1) ^ k ∧
      ∀ x : Word, x.length = n → S.rel x (M a x)

/-- Physical `BinaryMachine` `(FP/poly)_{ae}` predicate. -/
def InBMFPPolyAE (S : SearchProblem) : Prop :=
  ∃ (M : Word → Word → Word) (c k n₀ : Nat), BMPolyTimeFn2 M ∧
    ∀ n : Nat, n₀ ≤ n → ∃ a : Word, a.length ≤ c * (n + 1) ^ k ∧
      ∀ x : Word, x.length = n → S.rel x (M a x)

/-- Candidate physical `BinaryMachine` evaluation on `(x, M)` matching `bmSearchNegDeg d`. -/
def bmCandSolveEval (d : Nat) (x M : Word) : Word :=
  if isWellFormedImplCand M then evalBMCodeBounded (sndWord M).length d (sndWord (fstWord M)) (pairWord x []) else []

/-- Physical `BinaryMachine` universal solver combiner for `S` and degree `d`. -/
def bmUnivCombiner (S : BMVerifiableSearchProblem) (d : Nat) (a x : Word) : Word :=
  (listSearchRaw (fun x M => S.verify x (bmCandSolveEval d x M)) (bmCandSolveEval d) a x).tail

/-- Physical `BinaryMachine` universal refuter for `S` and degree `d`. -/
def bmUnivRefuter (S : BMVerifiableSearchProblem) (d : Nat) (a M : Word) : Word :=
  if isWellFormedImplCand M then
    (listSearchRaw (fun M z => !(S.verify z (bmCandSolveEval d z M))) (fun _ z => pairWord z []) a M).tail
  else []

/-- `bmCandSolveEval d` is computable in `BMPolyTimeFn2`. -/
theorem bmPolyTimeFn_bmCandSolveEval (d : Nat) : BMPolyTimeFn2 (bmCandSolveEval d) :=
  (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isWellFormedImplCand bmPolyTimeFn_snd)
    (bmPolyTimeFn_evalBMCodeBounded (bmPolyTimeFn_comp bmPolyTimeFn_snd (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_snd))
      (bmPolyTimeFn_pair bmPolyTimeFn_fst (bmPolyTimeFn_const [])) (bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_snd) d)
    (bmPolyTimeFn_const [])).of_eq fun u => by unfold bmCandSolveEval; cases h : isWellFormedImplCand (sndWord u) <;> simp [h]

/-- `bmUnivCombiner S d` is computable in `BMPolyTimeFn2`. -/
theorem bmPolyTimeFn_bmUnivCombiner (S : BMVerifiableSearchProblem) (d : Nat) :
    BMPolyTimeFn2 (bmUnivCombiner S d) := by
  have hc := bmPolyTimeFn_bmCandSolveEval d
  exact bmPolyTimeFn_comp bmPolyTimeFn_tailW (bmPolyTimeFn_listSearch (bmPolyTimeFn_comp2_bool S.verify_bm bmPolyTimeFn_fst hc) hc)

/-- `bmUnivRefuter S d` is computable in `BMPolyTimeFn2`. -/
theorem bmPolyTimeFn_bmUnivRefuter (S : BMVerifiableSearchProblem) (d : Nat) :
    BMPolyTimeFn2 (bmUnivRefuter S d) := by
  have hc_rev := bmPolyTimeFn_comp2 (bmPolyTimeFn_bmCandSolveEval d) bmPolyTimeFn_snd bmPolyTimeFn_fst
  have hver := bmPolyTimeFn_comp2_bool S.verify_bm bmPolyTimeFn_snd hc_rev
  have hok : BMPolyTimeBoolFn2 (fun M z => !(S.verify z (bmCandSolveEval d z M))) :=
    (bmPolyTimeFn_ite hver (bmPolyTimeFn_const [false]) (bmPolyTimeFn_const [true])).of_eq fun u => by
      cases h : S.verify (sndWord u) (bmCandSolveEval d (sndWord u) (fstWord u)) <;> simp [h]
  exact (bmPolyTimeFn_ite (bmPolyTimeFn_comp bmPolyTimeFn_isWellFormedImplCand bmPolyTimeFn_snd)
    (bmPolyTimeFn_comp bmPolyTimeFn_tailW
      (bmPolyTimeFn_listSearch (ans := fun _ z => pairWord z []) hok
        ((bmPolyTimeFn_pair bmPolyTimeFn_snd (bmPolyTimeFn_const [])).of_eq fun _ => rfl)))
    (bmPolyTimeFn_const [])).of_eq fun u => by unfold bmUnivRefuter; cases h : isWellFormedImplCand (sndWord u) <;> simp [h]

private theorem nat_log2_two_pow_bm : ∀ n : Nat, Nat.log2 (2 ^ n) = n
  | 0 => rfl
  | n + 1 => by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.log2_two_mul (Nat.ne_of_gt (nat_pow_pos (by omega : 1 ≤ 2) n)), nat_log2_two_pow_bm n]

private theorem find?_exists_bm {α : Type} (p : α → Bool) :
    ∀ l : List α, (∃ a ∈ l, p a = true) → ∃ a, l.find? p = some a ∧ a ∈ l ∧ p a = true
  | [], ⟨_, h, _⟩ => by cases h
  | x :: l, h => by
      cases hx : p x with
      | true => exact ⟨x, by simp [List.find?_cons, hx], List.mem_cons_self .., hx⟩
      | false =>
          obtain ⟨a, hf, hm, hp⟩ := find?_exists_bm p l
            (by rcases h with ⟨a, ha, hpa⟩; rcases List.mem_cons.mp ha with rfl | hl; simp [hx] at hpa; exact ⟨a, hl, hpa⟩)
          exact ⟨a, by simp [List.find?_cons, hx, hf], List.mem_cons_of_mem _ hm, hp⟩

/-- **Constructive Physical `BinaryMachine` Finite-Window Search/Refute Dichotomy:**
For every `S : BMVerifiableSearchProblem`, degree `d`, and slice length `n`, either `O(n²)` advice
solves `S` on all length-`n` inputs via `bmUnivCombiner S d`, or `O(n²)` advice solves
`BMRefute_d(S)` on all length-`n` candidates via `bmUnivRefuter S d`. -/
theorem bm_constructive_search_or_refute_window_dichotomy
    (S : BMVerifiableSearchProblem) (d n : Nat) :
    (∃ a : Word, a.length ≤ 3 * (n + 1) ^ 2 ∧
        ∀ x : Word, x.length = n → S.rel x (bmUnivCombiner S d a x)) ∨
      (∃ a' : Word, a'.length ≤ 3 * (n + 1) ^ 2 ∧
        ∀ M : Word, M.length = n → (bmSearchNegDeg d S.toSearchProblem).rel M (bmUnivRefuter S d a' M)) := by
  let xs := ConstructiveKarpLipton.wordsOfLen n
  have hxs_ne : xs ≠ [] := fun h => by
    have hl := ConstructiveKarpLipton.wordsOfLen_length n; change xs.length = 2 ^ n at hl; rw [h] at hl
    exact Nat.ne_of_gt (nat_pow_pos (by omega : 1 ≤ 2) n) hl.symm
  have h3sq : ∀ m : Nat, m ≤ n + 1 → m * (2 * n + 1) ≤ 3 * (n + 1) ^ 2 := fun m hm => by
    have h1 := Nat.mul_le_mul_right (2 * n + 1) hm
    have h2 : (n + 1) * (2 * n + 1) ≤ (n + 1) * (3 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.pow_two]; have heq : (n + 1) * (3 * (n + 1)) = 3 * ((n + 1) * (n + 1)) := by ac_rfl
    omega
  rcases matrix_halving_cover (fun x M => S.verify x (bmCandSolveEval d x M)) xs xs with
    ⟨cs', hcs'_sub, hcs'_len, hcs'_cov⟩ | ⟨zs, hzs_sub, hzs_len, hzs_ref⟩
  · left
    have hlog : cs'.length ≤ n + 1 := by
      simpa only [hxs_ne, ↓reduceIte, xs, ConstructiveKarpLipton.wordsOfLen_length, nat_log2_two_pow_bm] using hcs'_len
    refine ⟨encodeWordList cs',
      le_trans (encodeWordList_length_le n cs' fun M hM => by have := (ConstructiveKarpLipton.mem_wordsOfLen_iff n M).mp (hcs'_sub M hM)
                                                              omega) (h3sq _ hlog), fun x hx => ?_⟩
    obtain ⟨M, hMm, hMok⟩ := hcs'_cov x ((ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx)
    obtain ⟨M', hfind, _, hM'ok⟩ := find?_exists_bm (fun M => S.verify x (bmCandSolveEval d x M)) cs' ⟨M, hMm, hMok⟩
    rw [show bmUnivCombiner S d (encodeWordList cs') x = bmCandSolveEval d x M' by simp [bmUnivCombiner, listSearchRaw_spec, hfind]]
    exact (S.verify_spec x _).mpr hM'ok
  · right
    have hlog : zs.length ≤ n + 1 := by
      simpa only [hxs_ne, ↓reduceIte, xs, ConstructiveKarpLipton.wordsOfLen_length, nat_log2_two_pow_bm] using hzs_len
    refine ⟨encodeWordList zs, le_trans
      (encodeWordList_length_le n zs fun z hz => by have := (ConstructiveKarpLipton.mem_wordsOfLen_iff n z).mp (hzs_sub z hz)
                                                    omega) (h3sq _ hlog), fun M hM => ?_⟩
    by_cases hwf : isWellFormedImplCand M = true
    · obtain ⟨z, hzm, hzbad⟩ := hzs_ref M ((ConstructiveKarpLipton.mem_wordsOfLen_iff n M).mpr hM)
      obtain ⟨z', hfind, _, hz'ok⟩ := find?_exists_bm (fun z => !(S.verify z (bmCandSolveEval d z M))) zs ⟨z, hzm, by simp [hzbad]⟩
      rw [show bmUnivRefuter S d (encodeWordList zs) M = pairWord z' [] by simp [bmUnivRefuter, hwf, listSearchRaw_spec, hfind]]
      rw [bmSearchNegDeg, bmSearchImplDeg_rel_wf d S.toSearchProblem botSearch M (pairWord z' []) hwf]
      simp only [unpairWord_pairWord, botSearch]
      refine ⟨trivial, fun hrel => ?_⟩
      have hver : S.verify z' (bmCandSolveEval d z' M) = true := (S.verify_spec _ _).mp (by simpa [bmCandSolveEval, hwf] using hrel)
      rw [hver] at hz'ok; cases hz'ok
    · have hwfF : isWellFormedImplCand M = false := Bool.eq_false_iff.mpr hwf
      rw [bmSearchNegDeg, bmSearchImplDeg_rel_not_wf d S.toSearchProblem botSearch M _ hwfF]
      trivial

/-- **Physical `BinaryMachine` `(FP/poly)_{io}` Dichotomy:**
For every `BMVerifiableSearchProblem` `S` and degree `d`, either `S ∈ (BM-FP/poly)_{io}` or
`BMRefute_d(S) ∈ (BM-FP/poly)_{ae}`. -/
theorem bm_search_or_refute_in_fp_poly_io (S : BMVerifiableSearchProblem) (d : Nat) :
    InBMFPPolyIO S.toSearchProblem ∨ InBMFPPolyAE (bmSearchNegDeg d S.toSearchProblem) := by
  let Win (n : Nat) : Prop := ∃ a : Word, a.length ≤ 3 * (n + 1) ^ 2 ∧ ∀ x : Word, x.length = n → S.rel x (bmUnivCombiner S d a x)
  by_cases hio : ∀ n₀ : Nat, ∃ n : Nat, n₀ ≤ n ∧ Win n
  · exact Or.inl ⟨bmUnivCombiner S d, 3, 2, bmPolyTimeFn_bmUnivCombiner S d, hio⟩
  · right
    have ⟨n₀, hn₀⟩ : ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ¬ Win n := by simpa only [not_forall, not_exists, not_and] using hio
    refine ⟨bmUnivRefuter S d, 3, 2, n₀, bmPolyTimeFn_bmUnivRefuter S d, fun n hn => ?_⟩
    rcases bm_constructive_search_or_refute_window_dichotomy S d n with hwin | href
    · exact absurd hwin (hn₀ n hn)
    · exact href

/-- Physical `BinaryMachine` non-membership of `diagSearch` in `InBMFP`. -/
theorem bm_diagSearch_not_inBMFP : ¬ InBMFP diagSearch.toSearchProblem :=
  fun h => diagSearch_not_inFP (inBMFP_implies_inFP h)

/-- Constant-time prefix-matching `BinaryMachine` hardcoding `diagAns` on all diagonal inputs
`List.replicate (superExp j) false` with `j < K` (operating directly on `pairWord y w`). -/
def bmDiagLookupBM (K : Nat) : BinaryMachine.Program :=
  let M := if K = 0 then 1 else superExp (K - 1) + 1
  let outF := 2 * M + 2; let outT := 2 * M + 7
  let countRow (i : Nat) : List BinaryMachine.Instruction :=
    if i < M then
      let onFalse : BinaryMachine.Instruction :=
        match diagIdx? i with
        | some j => if j < K && diagAns (List.replicate i false) then (M + 1 + i, 2) else (outF, 2)
        | none => (outF, 2)
      [(outF, 2), onFalse, (i + 1, 2)]
    else List.replicate 3 (outF, 2)
  let checkRow (k : Nat) : List BinaryMachine.Instruction :=
    match k with
    | 0 => List.replicate 3 (outT, 2)
    | k' + 1 => [(outF, 2), (M + 1 + k', 2), (outF, 2)]
  let emitBit (base : Nat) (wop : Nat) : BinaryMachine.Program :=
    [List.replicate 3 (base + 1, 3), List.replicate 3 (base + 2, 1), List.replicate 3 (base + 3, wop), List.replicate 3 (base + 3, 0),
      List.replicate 3 (base + 3, 0)]
  (List.range (M + 1)).map countRow ++ (List.range (M + 1)).map checkRow ++ emitBit outF 4 ++ emitBit outT 5

private theorem bmDiagLookupBM_len (K : Nat) :
    (bmDiagLookupBM K).length = 2 * (if K = 0 then 1 else superExp (K - 1) + 1) + 12 := by
  by_cases hK : K = 0
  · simp [bmDiagLookupBM, hK]
  · simp [bmDiagLookupBM, hK]; omega

private theorem bmDiagLookupBM_emit (K : Nat) (b : Bool) (l : List BinaryMachine.Symbol) (a : BinaryMachine.Symbol)
  (r : List BinaryMachine.Symbol) :
    let M := if K = 0 then 1 else superExp (K - 1) + 1
    let base := if b then 2 * M + 7 else 2 * M + 2
    ∃ fin, Executes (BinaryMachine.step (bmDiagLookupBM K)) (base, (l, a, r)) 3 fin ∧
      haltWordOutput (bmDiagLookupBM K) fin = some [b] := by
  intro M base; let P := bmDiagLookupBM K
  have hM : (if K = 0 then 1 else superExp (K - 1) + 1) = M := rfl
  have hlen : P.length = 2 * M + 12 := bmDiagLookupBM_len K
  have hbase : base + 3 < P.length := by rw [hlen]; cases b <;> simp [base]
  let rows : BinaryMachine.Program :=
    [List.replicate 3 (base + 1, 3), List.replicate 3 (base + 2, 1),
      List.replicate 3 (base + 3, if b then 5 else 4),
      List.replicate 3 (base + 3, 0), List.replicate 3 (base + 3, 0)]
  have hget : ∀ j < 4, P[base + j]? = rows[j]? := by
    intro j hj; dsimp only [P, rows]; unfold bmDiagLookupBM; dsimp only
    cases b <;> dsimp only [base] <;> simp only [Bool.false_eq_true, ↓reduceIte, hM]
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_range]
      rw [show 2 * M + 2 + j - (M + 1 + (M + 1)) = j by omega]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
      rw [show 2 * M + 7 + j - (M + 1 + (M + 1) + (0 + 1 + 1 + 1 + 1 + 1)) = j by omega]
  have h0 : P[base]? = rows[0]? := hget 0 (by decide)
  have h1 : BinaryMachine.step P (base, (l, a, r)) = some (base + 1, (l, none, r)) := by
    unfold BinaryMachine.step BinaryMachine.lookup; rw [h0]
    rcases a with _ | (_ | _) <;>
      simp [rows, BinaryMachine.action, BinaryMachine.write, show base + 1 < P.length by omega]
  have h2 : BinaryMachine.step P (base + 1, (l, none, r)) = some (base + 2, (l.tail, l.head?.getD none, none :: r)) := by
    unfold BinaryMachine.step BinaryMachine.lookup; rw [hget 1 (by decide)]
    simp [rows, BinaryMachine.action, BinaryMachine.left, show base + 2 < P.length by omega]
  have h3 : BinaryMachine.step P (base + 2, (l.tail, l.head?.getD none, none :: r)) = some (base + 3, (l.tail, some b,
    none :: r)) := by
    unfold BinaryMachine.step BinaryMachine.lookup; rw [hget 2 (by decide)]
    rcases l.head?.getD none with _ | (_ | _) <;> cases b <;>
      simp [rows, BinaryMachine.action, BinaryMachine.write, show base + 3 < P.length by omega]
  refine ⟨(base + 3, (l.tail, some b, none :: r)), Executes.next h1 (Executes.next h2 (Executes.next h3 (Executes.refl _))), ?_⟩
  unfold haltWordOutput isHaltConfig BinaryMachine.lookup; rw [hget 3 (by decide)]
  cases b <;> simp [rows, tapeWord, readTapePrefix]

private theorem bmDiagLookupBM_check (K : Nat) :
    let M := if K = 0 then 1 else superExp (K - 1) + 1
    ∀ (k : Nat) (_ : k ≤ M) (l : List BinaryMachine.Symbol) (a : BinaryMachine.Symbol) (r : List BinaryMachine.Symbol),
      ∃ t ≤ k + 4, ∃ fin, Executes (BinaryMachine.step (bmDiagLookupBM K)) (M + 1 + k, (l, a, r)) t fin ∧
        haltWordOutput (bmDiagLookupBM K) fin =
          some [decide (∀ j < k, GetElem?.getElem? (a :: r) j = some (some false))] := by
  intro M k; let P := bmDiagLookupBM K
  have hM : (if K = 0 then 1 else superExp (K - 1) + 1) = M := rfl
  induction k with
  | zero =>
      intro _ l a r; have hlen : P.length = 2 * M + 12 := bmDiagLookupBM_len K
      have hget : P[M + 1]? = some (List.replicate 3 (2 * M + 7, 2)) := by
        dsimp only [P]; unfold bmDiagLookupBM
        rw [List.getElem?_append_left (by simp [hM]), List.getElem?_append_left (by simp [hM]),
          List.getElem?_append_right (by simp [hM]), List.getElem?_map, List.getElem?_range (by simp [hM])]
        simp [hM]
      have hs : BinaryMachine.step P (M + 1, (l, a, r)) = some (2 * M + 7, BinaryMachine.right (l, a, r)) := by
        unfold BinaryMachine.step BinaryMachine.lookup; rw [hget]
        rcases a with _ | (_ | _) <;> simp [hlen, BinaryMachine.action, show 2 * M + 7 < 2 * M + 12 by omega]
      obtain ⟨fin, hex, hh⟩ := bmDiagLookupBM_emit K true (BinaryMachine.right (l, a, r)).1 (BinaryMachine.right (l, a,
        r)).2.1 (BinaryMachine.right (l, a, r)).2.2
      exact ⟨4, le_rfl, fin, Executes.next hs hex, by simpa using hh⟩
  | succ k ih =>
      intro hk l a r; have hlen : P.length = 2 * M + 12 := bmDiagLookupBM_len K
      have hget : P[M + 1 + (k + 1)]? = some [(2 * M + 2, 2), (M + 1 + k, 2), (2 * M + 2, 2)] := by
        dsimp only [P]; unfold bmDiagLookupBM
        rw [List.getElem?_append_left (by simp [hM]; omega), List.getElem?_append_left (by simp [hM]; omega),
          List.getElem?_append_right (by simp [hM]), List.getElem?_map, List.getElem?_range (by simp [hM]; omega)]
        simp [hM, show M + 1 + (k + 1) - (M + 1) = k + 1 by omega]
      cases a with
      | some b =>
          cases b with
          | false =>
              have hs : BinaryMachine.step P (M + 1 + (k + 1), (l, some false, r)) =
                  some (M + 1 + k, (some false :: l, r.head?.getD none, r.tail)) := by
                unfold BinaryMachine.step BinaryMachine.lookup; rw [hget]; simp [hlen, BinaryMachine.action, BinaryMachine.right]; omega
              obtain ⟨t, ht, fin, hex, hh⟩ := ih (by omega) (some false :: l) (r.head?.getD none) r.tail
              refine ⟨t + 1, by omega, fin, Executes.next hs hex, ?_⟩
              rw [hh]; congr 1; congr 1; rw [decide_eq_decide]
              constructor
              · intro hall j hj
                cases j with
                | zero => rfl
                | succ j' =>
                    cases r with
                    | nil => have := hall 0 (by omega); simp at this
                    | cons c cs => simpa using hall j' (by omega)
              · intro hall j hj
                cases r with
                | nil => have := hall (j + 1) (by omega); simp at this
                | cons c cs => simpa using hall (j + 1) (by omega)
          | true =>
              have hs : BinaryMachine.step P (M + 1 + (k + 1), (l, some true, r)) = some (2 * M + 2, BinaryMachine.right (l, some true,
                r)) := by
                unfold BinaryMachine.step BinaryMachine.lookup; rw [hget]; simp [hlen, BinaryMachine.action]
              obtain ⟨fin, hex, hh⟩ := bmDiagLookupBM_emit K false _ _ _
              exact ⟨4, by omega, fin, Executes.next hs hex, by
                rw [hh]; congr 1; congr 1; symm; simp only [decide_eq_false_iff_not]
                intro h; have := h 0 (Nat.zero_lt_succ k); simp at this⟩
      | none =>
          have hs : BinaryMachine.step P (M + 1 + (k + 1), (l, none, r)) = some (2 * M + 2, BinaryMachine.right (l, none, r)) := by
            unfold BinaryMachine.step BinaryMachine.lookup; rw [hget]; simp [hlen, BinaryMachine.action]
          obtain ⟨fin, hex, hh⟩ := bmDiagLookupBM_emit K false _ _ _
          exact ⟨4, by omega, fin, Executes.next hs hex, by
            rw [hh]; congr 1; congr 1; symm; simp only [decide_eq_false_iff_not]
            intro h; have := h 0 (Nat.zero_lt_succ k); simp at this⟩

private theorem bmDiagLookupBM_eval (K₀ : Nat) (y w : Word) (hy : y.length < superExp (K₀ + 1)) :
    evalTransducer (bmDiagLookupBM (K₀ + 1)) (pairWord y w) (2 * superExp K₀ + 8) = some [diagAns y] := by
  let K := K₀ + 1; let M := superExp K₀ + 1; let P := bmDiagLookupBM K
  have hM : (if K = 0 then 1 else superExp (K - 1) + 1) = M := rfl
  have hlen : P.length = 2 * M + 12 := by simpa only [P, hM] using bmDiagLookupBM_len K
  have hgetCount : ∀ i < M, P[i]? = some [(2 * M + 2, 2),
      (match diagIdx? i with
        | some j => if j < K && diagAns (List.replicate i false) then (M + 1 + i, 2) else (2 * M + 2, 2)
        | none => (2 * M + 2, 2)),
      (i + 1, 2)] := by
    intro i hi; dsimp only [P]; unfold bmDiagLookupBM; dsimp only
    rw [hM]
    rw [List.getElem?_append_left
          (by simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range]; omega),
      List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega),
      List.getElem?_map, List.getElem?_range (by omega)]
    simp [hi]
  have hcount : ∀ (rem i : Nat) (l rr : List BinaryMachine.Symbol), i + rem ≤ M →
      Executes (BinaryMachine.step P)
        (i, (l, (List.replicate rem (some true) ++ rr).head?.getD none, (List.replicate rem (some true) ++ rr).tail))
        rem (i + rem, (List.replicate rem (some true) ++ l, rr.head?.getD none, rr.tail)) := by
    intro rem; induction rem with
    | zero => intro i l rr _; simp; exact Executes.refl _
    | succ rem ih =>
        intro i l rr hle
        have hs : BinaryMachine.step P (i, (l, some true, List.replicate rem (some true) ++ rr)) =
            some (i + 1, (some true :: l, (List.replicate rem (some true) ++ rr).head?.getD none,
              (List.replicate rem (some true) ++ rr).tail)) := by
          unfold BinaryMachine.step BinaryMachine.lookup; rw [hgetCount i (by omega)]
          simp [hlen, BinaryMachine.action, BinaryMachine.right, show i + 1 < 2 * M + 12 by omega]
        have heq : List.replicate (rem + 1) (some true) ++ l = List.replicate rem (some true) ++ some true :: l := by
          rw [List.replicate_succ', List.append_assoc]; rfl
        rw [heq, List.replicate_succ, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons,
          show i + (rem + 1) = (i + 1) + rem by omega]
        exact Executes.next hs (ih (i + 1) (some true :: l) rr (by omega))
  have hinit : BinaryMachine.initial (pairWord y w) =
      (0, ([], (List.replicate y.length (some true) ++ some false :: (y ++ w).map some).head?.getD none,
        (List.replicate y.length (some true) ++ some false :: (y ++ w).map some).tail)) := by
    simp [BinaryMachine.initial, pairWord, satUnary_eq_replicate, List.map_replicate, List.append_assoc]
  by_cases hltM : y.length < M
  · have h1 : Executes (BinaryMachine.step P) (BinaryMachine.initial (pairWord y w)) y.length
        (y.length, (List.replicate y.length (some true), some false, (y ++ w).map some)) := by
      simpa [hinit] using hcount y.length 0 [] (some false :: (y ++ w).map some) (by omega)
    have hget := hgetCount y.length hltM
    cases hidx : diagIdx? y.length with
    | none =>
        have hda : diagAns y = false := by simp [diagAns, hidx]
        have hs : BinaryMachine.step P (y.length, (List.replicate y.length (some true), some false, (y ++ w).map some)) =
            some (2 * M + 2, BinaryMachine.right (List.replicate y.length (some true), some false, (y ++ w).map some)) := by
          unfold BinaryMachine.step BinaryMachine.lookup; rw [hget, hidx]
          simp [hlen, BinaryMachine.action, show 2 * M + 2 < 2 * M + 12 by omega]
        obtain ⟨fin, hex, hh⟩ := bmDiagLookupBM_emit K false _ _ _
        exact (evalTransducer_spec ..).mpr ⟨y.length + 4, by omega, fin, execComp h1 (Executes.next hs hex), by simpa [hda] using hh⟩
    | some j =>
        have hjlt : j < K := by
          have hsj := diagIdx?_eq_some_iff hidx
          rcases Nat.lt_or_ge j K with hjlt | hge
          · exact hjlt
          · exfalso; have := superExp_strictMono.monotone (show K₀ + 1 ≤ j by omega); omega
        by_cases hda : diagAns (List.replicate y.length false) = true
        · have hs : BinaryMachine.step P (y.length, (List.replicate y.length (some true), some false, (y ++ w).map some)) =
              some (M + 1 + y.length, BinaryMachine.right (List.replicate y.length (some true), some false, (y ++ w).map some)) := by
            unfold BinaryMachine.step BinaryMachine.lookup; rw [hget, hidx]
            simp [hlen, hjlt, hda, BinaryMachine.action, show M + 1 + y.length < 2 * M + 12 by omega]
          obtain ⟨t, ht, fin, hex, hh⟩ := bmDiagLookupBM_check K y.length (by omega)
            (some false :: List.replicate y.length (some true))
            (((y ++ w).map some).head?.getD none) (((y ++ w).map some).tail)
          have hdec : decide (∀ i < y.length,
            GetElem?.getElem? (((y ++ w).map some).head?.getD none :: ((y ++ w).map some).tail) i =
              some (some false)) = diagAns y := by
            by_cases hyr : y = List.replicate y.length false
            · have htr : ∀ i < y.length,
                GetElem?.getElem? (((y ++ w).map some).head?.getD none :: ((y ++ w).map some).tail) i =
                  some (some false) := by
                intro i hi; cases y with
                | nil => simp at hi
                | cons c cs =>
                    have hcar : (((c :: cs ++ w).map some).head?.getD none :: ((c :: cs ++ w).map some).tail) =
                        ((c :: cs) ++ w).map some := rfl
                    rw [hcar, List.getElem?_map, List.getElem?_append_left hi]
                    have heq : GetElem?.getElem? (c :: cs) i = some false := by
                      conv_lhs => rw [hyr]
                      rw [List.getElem?_replicate]; simp only [hi, ↓reduceIte]
                    rw [heq]; rfl
              rw [decide_eq_true htr]
              conv_rhs => rw [hyr]
              exact hda.symm
            · have hfl : ¬ (∀ i < y.length,
                GetElem?.getElem? (((y ++ w).map some).head?.getD none :: ((y ++ w).map some).tail) i =
                  some (some false)) := by
                intro hall; apply hyr; apply List.ext_getElem (by simp)
                intro i hi _; have := hall i hi; cases y with
                | nil => simp at hi
                | cons c cs =>
                    have hcar : (((c :: cs ++ w).map some).head?.getD none :: ((c :: cs ++ w).map some).tail) =
                        ((c :: cs) ++ w).map some := rfl
                    rw [hcar, List.getElem?_map, List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at this
                    simpa using this
              rw [decide_eq_false hfl]
              simp only [diagAns, hidx, diagIdx?_eq_some_iff hidx, beq_false_of_ne hyr, Bool.false_eq_true, ↓reduceIte]
          rw [hdec] at hh
          exact (evalTransducer_spec ..).mpr ⟨y.length + (t + 1), by omega, fin, execComp h1 (Executes.next hs hex), hh⟩
        · have hdaf : diagAns (List.replicate y.length false) = false := Bool.eq_false_iff.mpr hda
          have hday : diagAns y = false := by
            by_cases hyr : y = List.replicate y.length false
            · rw [hyr]; exact hdaf
            · simp only [diagAns, hidx, diagIdx?_eq_some_iff hidx, beq_false_of_ne hyr, Bool.false_eq_true, ↓reduceIte]
          have hs : BinaryMachine.step P (y.length, (List.replicate y.length (some true), some false, (y ++ w).map some)) =
              some (2 * M + 2, BinaryMachine.right (List.replicate y.length (some true), some false, (y ++ w).map some)) := by
            unfold BinaryMachine.step BinaryMachine.lookup; rw [hget, hidx]
            simp [hlen, hdaf, BinaryMachine.action, show 2 * M + 2 < 2 * M + 12 by omega]
          obtain ⟨fin, hex, hh⟩ := bmDiagLookupBM_emit K false _ _ _
          exact (evalTransducer_spec ..).mpr ⟨y.length + 4, by omega, fin, execComp h1 (Executes.next hs hex), by simpa [hday] using hh⟩
  · have hday : diagAns y = false := by
      unfold diagAns; cases hidx : diagIdx? y.length with
      | none => rfl
      | some j =>
          exfalso; have hsj := diagIdx?_eq_some_iff hidx
          by_cases hj : j ≤ K₀
          · have := superExp_strictMono.monotone hj; omega
          · have := superExp_strictMono.monotone (show K₀ + 1 ≤ j by omega); omega
    have hsplit : List.replicate y.length (some true) = List.replicate M (some true) ++ List.replicate (y.length - M) (some true) := by
      rw [← List.replicate_add, Nat.add_sub_cancel' (by omega)]
    let rr := List.replicate (y.length - M) (some true) ++ some false :: (y ++ w).map some
    have h1' : Executes (BinaryMachine.step P) (BinaryMachine.initial (pairWord y w)) M
        (M, (List.replicate M (some true), rr.head?.getD none, rr.tail)) := by
      rw [hinit, hsplit, List.append_assoc]; simpa only [Nat.zero_add, List.append_nil] using hcount M 0 [] rr (by omega)
    have hgetM : P[M]? = some (List.replicate 3 (2 * M + 2, 2)) := by
      dsimp only [P]; unfold bmDiagLookupBM; dsimp only
      rw [hM]
      rw [List.getElem?_append_left
            (by simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]; omega),
        List.getElem?_append_left (by simp only [List.length_append, List.length_map, List.length_range]; omega),
        List.getElem?_append_left (by simp only [List.length_map, List.length_range]; omega),
        List.getElem?_map, List.getElem?_range (by omega)]
      simp
    have hs : BinaryMachine.step P (M, (List.replicate M (some true), rr.head?.getD none, rr.tail)) =
        some (2 * M + 2, BinaryMachine.right (List.replicate M (some true), rr.head?.getD none, rr.tail)) := by
      unfold BinaryMachine.step BinaryMachine.lookup; rw [hgetM]
      rcases rr.head?.getD none with _ | (_ | _) <;>
        simp [hlen, BinaryMachine.action, show 2 * M + 2 < 2 * M + 12 by omega]
    obtain ⟨fin, hex, hh⟩ := bmDiagLookupBM_emit K false _ _ _
    exact (evalTransducer_spec ..).mpr ⟨M + 4, by omega, fin, execComp h1' (Executes.next hs hex), by simpa [hday] using hh⟩

/-- **Unconditional Physical `BinaryMachine` Refutation Failure (`bm_diagSearch_negDeg_not_inBMFP`):**
For EVERY degree `d : Nat`, the physical refutation `BMRefute_d(diagSearch)` lies outside `InBMFP`. -/
theorem bm_diagSearch_negDeg_not_inBMFP (d : Nat) :
    ¬ InBMFP (bmSearchNegDeg d diagSearch.toSearchProblem) := by
  rintro ⟨g, hg, hsol⟩
  rcases (corePolyTimeFn_iff_bmPolyTimeFn g).mpr hg with ⟨wg⟩
  let C := wg.coeff; let D := wg.deg; let K₀ := C + 10 * D + 2
  let prog := bmDiagLookupBM (K₀ + 1); let c := 2 * superExp K₀ + 8
  let M := bmEncodeImplCand [[(0, 0), (0, 0), (0, 0)]] prog c
  have hrel := hsol M
  obtain ⟨y, w, hu, _, hnS⟩ :=
    (bmSearchImplDeg_bmEncode d diagSearch.toSearchProblem botSearch
      [[(0, 0), (0, 0), (0, 0)]] prog c (g M)).mp hrel
  clear hrel
  have hgm : g M = pairWord y w := by
    have hpu := hu; unfold unpairWord at hpu
    rcases h1 : SATCertificate.parseUnary (g M) with _ | ⟨n, rest⟩
    · simp [h1] at hpu
    · simp only [h1] at hpu; split_ifs at hpu with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at hpu; rcases hpu with ⟨rfl, rfl⟩
      rw [pairWord, List.length_take_of_le hle, List.append_assoc, List.take_append_drop, ← SATCertificate.parseUnary_sound h1]
  have hy_le : y.length ≤ C * (M.length + 1) ^ D := by
    have h1 := fstWord_length_le (pairWord y w); rw [fstWord_pairWord, ← hgm] at h1
    exact le_trans h1 (wg.toPolyWitness.len_le M)
  have hS_ge4 : 4 ≤ superExp K₀ := superExp_ge_four K₀
  have hprog_len : (encBMProg prog).length ≤ 6000 * (superExp K₀) ^ 2 := by
    have hN : prog.length ≤ 6 * superExp K₀ := by rw [bmDiagLookupBM_len]; simp; omega
    have hcell : ∀ opt : Option BinaryMachine.Instruction, (encBMCell prog.length opt).length ≤ 2 * prog.length + 12 := by
      intro opt; cases opt with
      | none => simp [encBMCell]
      | some ins =>
          rcases ins with ⟨q', op⟩
          simp only [encBMCell]
          split_ifs <;> (simp [pairWord_length]; try omega)
    have hrow : ∀ r ∈ prog.map (encBMRow prog.length), r.length ≤ 16 * prog.length + 100 := by
      intro r hr; rcases List.mem_map.mp hr with ⟨row, _, rfl⟩
      simp only [encBMRow, pairWord_length]; have := hcell row[0]?; have := hcell row[1]?; have := hcell row[2]?; omega
    have hew := encodeWordList_length_le (16 * prog.length + 100) (prog.map (encBMRow prog.length)) hrow
    simp only [List.length_map] at hew
    have hmul := Nat.mul_le_mul hN (show 2 * (16 * prog.length + 100) + 1 ≤ 1000 * superExp K₀ by omega)
    have heq : 6 * superExp K₀ * (1000 * superExp K₀) = 6000 * (superExp K₀) ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm (superExp K₀) 1000, ← Nat.mul_assoc]
    exact le_trans hew (le_trans hmul (le_of_eq heq))
  have hM_le : M.length + 1 ≤ (superExp K₀) ^ 10 := by
    have h0 : (encBMProg [[(0, 0), (0, 0), (0, 0)]]).length ≤ 30 := by decide
    have h1 : M.length + 1 ≤ 20000 * (superExp K₀) ^ 2 := by
      simp only [M, bmEncodeImplCand, pairWord_length, List.length_replicate, c]
      have hsq : superExp K₀ ≤ (superExp K₀) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h2 : 20000 ≤ (superExp K₀) ^ 8 := by
      have : 4 ^ 8 ≤ (superExp K₀) ^ 8 := Nat.pow_le_pow_left hS_ge4 8
      omega
    calc M.length + 1 ≤ 20000 * (superExp K₀) ^ 2 := h1
      _ ≤ (superExp K₀) ^ 8 * (superExp K₀) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = (superExp K₀) ^ 10 := (Nat.pow_add ..).symm
  have hy_lt : y.length < superExp (K₀ + 1) := by
    have h4p : ∀ k : Nat, k + 1 ≤ 4 ^ k := fun k => by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    have hC : C ≤ (superExp K₀) ^ (C + 1) := by
      have h1 := h4p C
      have h2 := Nat.pow_le_pow_left hS_ge4 C
      have h3 : (superExp K₀) ^ C ≤ (superExp K₀) ^ (C + 1) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ superExp K₀) (by omega)
      omega
    have hD : (M.length + 1) ^ D ≤ (superExp K₀) ^ (10 * D) := by
      calc (M.length + 1) ^ D ≤ ((superExp K₀) ^ 10) ^ D := Nat.pow_le_pow_left hM_le D
        _ = (superExp K₀) ^ (10 * D) := (Nat.pow_mul ..).symm
    have hp : C * (M.length + 1) ^ D ≤ (superExp K₀) ^ (K₀ + 4) := by
      calc C * (M.length + 1) ^ D ≤ (superExp K₀) ^ (C + 1) * (superExp K₀) ^ (10 * D) := Nat.mul_le_mul hC hD
        _ = (superExp K₀) ^ (C + 1 + 10 * D) := (Nat.pow_add ..).symm
        _ ≤ (superExp K₀) ^ (K₀ + 4) := Nat.pow_le_pow_right (by omega) (by dsimp only [K₀]; omega)
    simp only [superExp]; omega
  have hev : evalBMCodeBounded c d (encBMProg prog) (pairWord y w) = [diagAns y] := by
    rw [evalBMCodeBounded_eq]
    obtain ⟨t, ht, fin, hex, hh⟩ := (evalTransducer_spec ..).mp (bmDiagLookupBM_eval K₀ y w hy_lt)
    have h1 : 1 ≤ ((pairWord y w).length + 1) ^ d := nat_pow_pos (Nat.succ_pos _) d
    have hmon : evalTransducer prog (pairWord y w) ((c + 1) * ((pairWord y w).length + 1) ^ d) = some [diagAns y] :=
      (evalTransducer_spec ..).mpr ⟨t, le_trans ht (by have := Nat.le_mul_of_pos_right (c + 1) h1; omega), fin, hex, hh⟩
    rw [hmon]; rfl
  rw [hgm, hev] at hnS
  exact hnS rfl

/-- Neither `diagSearch` nor any physical refutation `BMRefute_d(diagSearch)` lies in `InBMFP`. -/
theorem bm_diagSearch_inFP_and_refute_fail :
    ¬ InBMFP diagSearch.toSearchProblem ∧ ∀ d : Nat, ¬ InBMFP (bmSearchNegDeg d diagSearch.toSearchProblem) :=
  ⟨bm_diagSearch_not_inBMFP, bm_diagSearch_negDeg_not_inBMFP⟩

private theorem bm_diagSearch_compl_mem_total (B : SearchProblem)
    (hB : (BMSearchIdeal.principal diagSearch.toSearchProblem)ᶜ.mem B) (y₀ : Word) : ∃ w, B.rel y₀ w := by
  by_contra hnone; have hno : ∀ w, ¬ B.rel y₀ w := fun w hw => hnone ⟨w, hw⟩
  obtain ⟨h, hh, hsol⟩ := hB diagSearch.toSearchProblem (bm_search_preorder_refl _)
  apply bm_diagSearch_not_inBMFP
  refine ⟨fun z => (h (pairWord y₀ z)).tail,
    bmPolyTimeFn_comp bmPolyTimeFn_tailW (bmPolyTimeFn_comp hh (bmPolyTimeFn_pair (bmPolyTimeFn_const y₀) bmPolyTimeFn_id)), fun z => ?_⟩
  have hz := hsol (pairWord y₀ z); simp only [searchMeet, unpairWord_pairWord] at hz
  rcases hz with ⟨s, _, hBs⟩ | ⟨t, ht, hdt⟩
  · exact absurd hBs (hno s)
  · simpa [ht, tagRight] using hdt

private theorem bm_sup_ne_top_of_total {I J : BMSearchIdeal}
    (hI : ∀ A, I.mem A → ∀ y, ∃ w, A.rel y w) (hJ : ∀ B, J.mem B → ∀ y, ∃ w, B.rel y w) : I ⊔ J ≠ ⊤ := by
  intro heq
  obtain ⟨A, B, hA, hB, ⟨f, g, _, _, hred⟩⟩ :=
    (congrArg (fun K : BMSearchIdeal => K.mem topSearch) heq).mpr trivial
  cases hf : f [] with
  | nil => exact hred [] [] (by simp [searchJoin, hf])
  | cons b u =>
      cases b
      · obtain ⟨w, hw⟩ := hI A hA u; exact hred [] w (by simp [searchJoin, hf, hw])
      · obtain ⟨w, hw⟩ := hJ B hB u; exact hred [] w (by simp [searchJoin, hf, hw])

/-- **Unconditional Failure of Classical Excluded Middle on Physical `BinaryMachine` Search Ideals:**
`p ⋎ ∼p ≠ ⊤` in `BMSearchIdeal`, witnessed by `diagSearch`. -/
theorem bm_lem_fails_on_search_lattice :
    bmEvalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0)) (fun _ => diagSearch.toSearchProblem) ≠ ⊤ := by
  have hpr : ∀ A, (BMSearchIdeal.principal diagSearch.toSearchProblem).mem A → ∀ y, ∃ w, A.rel y w := fun A ⟨f, g, _, _, hr⟩ y =>
    let ⟨w, hw⟩ := diagSearch.total (f y); ⟨g y w, hr y w hw⟩
  simpa only [bmEvalIPCOnSearch, bmEvalIPCOnIdeal_or, bmEvalIPCOnIdeal_neg, bmEvalIPCOnIdeal_atom] using
    bm_sup_ne_top_of_total hpr bm_diagSearch_compl_mem_total

/-- **Unconditional Failure of Classical Peirce's Law on Physical `BinaryMachine` Search Ideals:**
`(((LEM 🡒 ⊥) 🡒 LEM) 🡒 LEM) ≠ ⊤` in `BMSearchIdeal`, witnessed by `diagSearch`. -/
theorem bm_peirce_fails_on_search_lattice :
    bmEvalIPCOnSearch
      (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒 (.atom 0 ⋎ ∼(.atom 0))))
      (fun _ => diagSearch.toSearchProblem) ≠ ⊤ := by
  let p : BMSearchIdeal := bmEvalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0)) (fun _ => diagSearch.toSearchProblem)
  have hpc : p ⇨ (⊥ : BMSearchIdeal) = ⊥ := by
    rw [himp_bot]
    have hp : p = BMSearchIdeal.principal diagSearch.toSearchProblem ⊔ (BMSearchIdeal.principal diagSearch.toSearchProblem)ᶜ := by
      simp only [p, bmEvalIPCOnSearch, bmEvalIPCOnIdeal_or, bmEvalIPCOnIdeal_neg, bmEvalIPCOnIdeal_atom]
    rw [hp, compl_sup]; exact inf_compl_eq_bot
  have hval : bmEvalIPCOnSearch
      (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒 (.atom 0 ⋎ ∼(.atom 0))))
      (fun _ => diagSearch.toSearchProblem) = p := by
    have heq : bmEvalIPCOnSearch
        (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒 (.atom 0 ⋎ ∼(.atom 0))))
        (fun _ => diagSearch.toSearchProblem) = ((p ⇨ ⊥) ⇨ p) ⇨ p := by
      simp only [p, bmEvalIPCOnSearch, bmEvalIPCOnIdeal_imp, bmEvalIPCOnIdeal_falsum]
    rw [heq, hpc, bot_himp, top_himp]
  rw [hval]; exact bm_lem_fails_on_search_lattice

/-- **Complete Physical `BinaryMachine` Heyting Refutation Lattice Synthesis (Zero `OracleRAM`):**
Unites:
1. Bidirectional polynomial-time equivalence `CorePolyTimeFn f ↔ BMPolyTimeFn f`;
2. Exact physical `BinaryMachine` Heyting adjunction on `BMSearchIdeal` and `BMVerifiableSearchProblem`;
3. `bm_reduces_to_both_and_refute_implies_bm_fp` (`R ≤_BM S ∧ R ≤_BM BMRefute_d(S) → R ∈ InBMFP`);
4. Constructive finite-window dichotomy `bm_constructive_search_or_refute_window_dichotomy` and
   `(BM-FP/poly)_{io}` dichotomy `bm_search_or_refute_in_fp_poly_io`;
5. Full `IPC` soundness on `BMSearchIdeal`, alongside unconditional failure of classical `LEM`,
   Peirce's Law, and simultaneous `InBMFP` solvability of `diagSearch` and `BMRefute_d(diagSearch)`. -/
theorem bm_heyting_search_lattice_synthesis :
    (∀ f : Word → Word, CorePolyTimeFn f ↔ BMPolyTimeFn f) ∧
    (∀ I J K : BMSearchIdeal, I ⊓ J ≤ K ↔ I ≤ J ⇨ K) ∧
    (∀ (R : SearchProblem) (S : BMVerifiableSearchProblem) (T : SearchProblem),
      BMPolyReduces (searchMeet R S.toSearchProblem) T ↔ ∃ d : Nat, BMPolyReduces R (bmSearchImplDeg d S.toSearchProblem T)) ∧
    (∀ (R : SearchProblem) (S : BMVerifiableSearchProblem) (d : Nat),
      BMPolyReduces R S.toSearchProblem → BMPolyReduces R (bmSearchNegDeg d S.toSearchProblem) → InBMFP R) ∧
    (∀ (S : BMVerifiableSearchProblem) (d m : Nat),
      (∃ a : Word, a.length ≤ 3 * (m + 1) ^ 2 ∧ ∀ x : Word, x.length = m → S.rel x (bmUnivCombiner S d a x)) ∨
      ∃ a' : Word, a'.length ≤ 3 * (m + 1) ^ 2 ∧ ∀ M : Word, M.length = m →
        (bmSearchNegDeg d S.toSearchProblem).rel M (bmUnivRefuter S d a' M)) ∧
    (∀ (S : BMVerifiableSearchProblem) (d : Nat),
      InBMFPPolyIO S.toSearchProblem ∨ InBMFPPolyAE (bmSearchNegDeg d S.toSearchProblem)) ∧
    (∀ φ : FFL.Propositional.Formula Nat,
      (FFL.Propositional.Hilbert.Int : FFL.Propositional.Hilbert Nat) ⊢ φ →
      ∀ ρ : Nat → SearchProblem, bmEvalIPCOnSearch φ ρ = ⊤) ∧
    (bmEvalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0)) (fun _ => diagSearch.toSearchProblem) ≠ ⊤) ∧
    (bmEvalIPCOnSearch (((((.atom 0 ⋎ ∼(.atom 0)) 🡒 ⊥) 🡒 (.atom 0 ⋎ ∼(.atom 0))) 🡒 (.atom 0 ⋎ ∼(.atom 0))))
      (fun _ => diagSearch.toSearchProblem) ≠ ⊤) ∧
    (¬ InBMFP diagSearch.toSearchProblem ∧ ∀ d : Nat, ¬ InBMFP (bmSearchNegDeg d diagSearch.toSearchProblem)) :=
  ⟨corePolyTimeFn_iff_bmPolyTimeFn,
   BMSearchIdeal.searchMeet_le_iff_le_searchImpl,
   bm_verifiable_searchMeet_le_iff_exists_searchImplDeg,
   fun _ _ _ h1 h2 => bm_reduces_to_both_and_refute_implies_bm_fp h1 h2,
   bm_constructive_search_or_refute_window_dichotomy,
   bm_search_or_refute_in_fp_poly_io,
   fun _ hφ ρ => bm_ipc_sound_on_search_lattice hφ ρ,
   bm_lem_fails_on_search_lattice,
   bm_peirce_fails_on_search_lattice,
   bm_diagSearch_inFP_and_refute_fail⟩

end PhysicalHeytingLattice

end PNP.HeytingFPBinaryBridge
