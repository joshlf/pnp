import PNP.CuttingPlanesWordArith
import PNP.BoundedDepthFregeAndInterpolation
import PNP.PudlakRealMonotoneCore
import PNP.DAGResolutionWordCore
import PNP.DAGResolutionVerifier
import PNP.BinarySATToCanonicalCNF

/-!
# Cutting Planes Polynomial-Time Verifier, `DAGRes` Simulation, and `TriangleDAG` / `SimplexDAG` Extraction

This module formalizes the clocked `BinaryMachine` proof verifier `cpVerifier` for
propositional Cutting Planes (`CP`), establishes polynomial-time word verification and
`DAGRes`-to-`CP` proof-word simulation (`cpVerifier_of_dagResProof`), and proves structural
extraction into bipartite `TriangleDAG`s (`cp_extracts_triangleDAG`) and `SimplexDAG`s
(`cp_extracts_simplexDAG`):

1. **Trace-Verified Cutting Planes Proof Checker & `cpVerifier` (Section 1):**
   Encodes each step together with its derived linear inequality `(step_t, ineq_t)` so that
   division `div d i` is verified purely via multiplication and strict comparison
   (`d * (r' - 1) < r ≤ d * r'`) with no division circuit needed. Produces the clocked
   `CookReckhowVerifier` `cpVerifier := systemToVerifier cpSystem` over `SATCertificate.satWord`.
2. **Coefficient-Bounded `DAGRes` → `CP` Simulation (Section 2):**
   Simulates any `DAGResProof cnf` by a `CPProof cnf` with polynomial coefficient magnitudes
   and produces an explicit `pf : BWord` accepted by `cpVerifier` (`cpVerifier_of_dagResProof`).
3. **`TriangleDAG` and `SimplexDAG` Extraction (Section 3):**
   Extracts from any `CPProof cnf` both a bipartite `TriangleDAG` (`cp_extracts_triangleDAG`)
   and a `SimplexDAG` (`cp_extracts_simplexDAG`) of size at most `ρ.size + 1`.
-/

namespace PNP.CuttingPlanesVerifierCore

open PNP.SATCertificate
open PNP.FiniteSearch (Assignment Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.BinarySATToCanonicalCNF
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ThresholdAndNaturalProofsFrontier
  (intSum intSum_nil intSum_cons intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left
    intSum_const intSum_comm)
open PNP.PudlakRealMonotoneCore
open PNP.CuttingPlanesWordArith
open PNP.HeytingRefutationLattice
  (Word fstWord sndWord pairWord unpairWord pairWord_length
    fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyWitness CorePolyTimeFn core_id core_const core_consBit
    core_headBit core_tailW core_isNil core_fst core_snd core_comp core_pair core_ite
    core_eq core_loopBits_bounded)

/-! ## Section 1: Trace-Verified Cutting Planes Proof Checker & `cpVerifier` -/

section TraceVerifier

private theorem unary_tail_length (n : Nat) : (unary n).tail.length = n := by
  cases n <;> simp [unary, List.replicate_succ]

private theorem encodePairList_length_uniform {xs : List BWord} {B : Nat}
    (hB : ∀ x ∈ xs, x.length ≤ B) :
    (encodePairList xs).length ≤ xs.length * (3 * B + 1) := by
  have hsum : (xs.map List.length).sum ≤ xs.length * B := by
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hx := hB x (List.mem_cons_self)
        have hrest := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
        calc x.length + (rest.map List.length).sum
            ≤ B + rest.length * B := Nat.add_le_add hx hrest
          _ = (rest.length + 1) * B := by rw [Nat.succ_mul, Nat.add_comm]
  have h1 := encodePairList_length_le xs
  have hmul2 : xs.length * (3 * B + 1) = 3 * (xs.length * B) + xs.length := by ring
  omega

private def coordLoopStep
    (pred : BWord → BWord → BWord → BWord → BWord → Bool)
    (extra acc : BWord) : BWord :=
  let st := fstWord acc
  let ok := fstWord st
  let curs := sndWord st
  let remN := fstWord curs
  let curU := sndWord curs
  if remN.isEmpty then acc
  else
    let rems := sndWord acc
    let r1 := fstWord rems
    let r23 := sndWord rems
    let r2 := fstWord r23
    let r3 := sndWord r23
    if (ok == [true]) && (unpairWord r3).isSome then
      let c1 := fstWord r1
      let c2 := fstWord r2
      let c3 := fstWord r3
      let ok' := pred extra curU c1 c2 c3
      pairWord (pairWord [ok'] (pairWord remN.tail (true :: curU)))
        (pairWord (sndWord r1) (pairWord (sndWord r2) (sndWord r3)))
    else
      pairWord (pairWord [false] (pairWord remN.tail curU)) (pairWord [] (pairWord [] []))

/-- Uniform coordinate-wise vector loop checking predicate `pred extra curU c1 c2 c3` across
coordinates `0 .. n - 1` (driven by `nW = unary n`) and verifying exact length `n` on `w3`. -/
def checkCoordLoopW
    (pred : BWord → BWord → BWord → BWord → BWord → Bool)
    (extra nW w1 w2 w3 : BWord) : Bool :=
  let init := pairWord (pairWord [true] (pairWord nW.tail [false])) (pairWord w1 (pairWord w2 w3))
  let res := nW.tail.foldl (fun acc _ => coordLoopStep pred extra acc) init
  let st := fstWord res
  let r3end := sndWord (sndWord (sndWord res))
  isUnaryWordBool nW && (fstWord st == [true]) && r3end.isEmpty

private theorem coordLoopStep_false (pred : BWord → BWord → BWord → BWord → BWord → Bool)
    (extra : BWord) {remN : BWord} (hne : remN.isEmpty = false) (curU r1 r2 r3 : BWord) :
    coordLoopStep pred extra
      (pairWord (pairWord [false] (pairWord remN curU)) (pairWord r1 (pairWord r2 r3))) =
      pairWord (pairWord [false] (pairWord remN.tail curU)) (pairWord [] (pairWord [] [])) := by
  dsimp only [coordLoopStep]
  simp [fstWord_pairWord, sndWord_pairWord, hne]

private theorem coordLoopStep_false_foldl (pred : BWord → BWord → BWord → BWord → BWord → Bool)
    (extra : BWord) : ∀ (k : Nat) (remN curU r1 r2 r3 : BWord),
    fstWord (fstWord ((List.replicate k false).foldl (fun acc _ => coordLoopStep pred extra acc)
      (pairWord (pairWord [false] (pairWord remN curU)) (pairWord r1 (pairWord r2 r3))))) = [false] := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; simp [fstWord_pairWord]
  | succ k ih =>
      intro remN curU r1 r2 r3
      simp only [List.replicate_succ, List.foldl_cons]
      cases hne : remN.isEmpty with
      | true =>
          have hstep : coordLoopStep pred extra
              (pairWord (pairWord [false] (pairWord remN curU)) (pairWord r1 (pairWord r2 r3))) =
              pairWord (pairWord [false] (pairWord remN curU)) (pairWord r1 (pairWord r2 r3)) := by
            dsimp only [coordLoopStep]; simp [fstWord_pairWord, sndWord_pairWord, hne]
          rw [hstep]
          exact ih remN curU r1 r2 r3
      | false =>
          rw [coordLoopStep_false pred extra hne]
          exact ih remN.tail curU [] [] []

private theorem coordLoopStep_sound_aux
    (pred : BWord → BWord → BWord → BWord → BWord → Bool) (extra : BWord) :
    ∀ (k idx0 : Nat) (remN r1 r2 r3 : BWord), remN.length = k →
      fstWord (fstWord ((List.replicate k false).foldl (fun acc _ => coordLoopStep pred extra acc)
        (pairWord (pairWord [true] (pairWord remN (unary idx0)))
          (pairWord r1 (pairWord r2 r3))))) = [true] →
      (sndWord (sndWord (sndWord ((List.replicate k false).foldl
        (fun acc _ => coordLoopStep pred extra acc)
        (pairWord (pairWord [true] (pairWord remN (unary idx0)))
          (pairWord r1 (pairWord r2 r3))))))).isEmpty = true →
      ∃ cs3 : List BWord, cs3.length = k ∧ r3 = encodePairList cs3 ∧
        ∀ (cs1 cs2 : List BWord),
          k ≤ cs1.length → k ≤ cs2.length →
          r1 = encodePairList cs1 → r2 = encodePairList cs2 →
          ∀ j < k, pred extra (unary (idx0 + j)) (cs1.getD j []) (cs2.getD j []) (cs3.getD j []) = true := by
  intro k
  induction k with
  | zero =>
      intro idx0 remN r1 r2 r3 _ hok hem
      rw [List.replicate_zero, List.foldl_nil] at hok hem
      simp only [sndWord_pairWord] at hem
      have hr3 : r3 = [] := by cases r3 <;> simp_all
      refine ⟨[], rfl, hr3, fun _ _ _ _ _ _ j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ k ih =>
      intro idx0 remN r1 r2 r3 hremLen hok hem
      have hremNe : remN.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
        intro h; rw [h] at hremLen; simp at hremLen)
      have htailLen : remN.tail.length = k := by
        cases remN with
        | nil => simp at hremLen
        | cons _ _ => simp at hremLen ⊢; exact hremLen
      simp only [List.replicate_succ, List.foldl_cons] at hok hem
      have hstep : coordLoopStep pred extra
          (pairWord (pairWord [true] (pairWord remN (unary idx0))) (pairWord r1 (pairWord r2 r3))) =
          if (unpairWord r3).isSome then
            pairWord (pairWord [pred extra (unary idx0) (fstWord r1) (fstWord r2) (fstWord r3)]
              (pairWord remN.tail (true :: unary idx0)))
              (pairWord (sndWord r1) (pairWord (sndWord r2) (sndWord r3)))
          else
            pairWord (pairWord [false] (pairWord remN.tail (unary idx0))) (pairWord [] (pairWord [] [])) := by
        dsimp only [coordLoopStep]
        simp [fstWord_pairWord, sndWord_pairWord, hremNe]
      rw [hstep] at hok hem
      cases hu : (unpairWord r3).isSome with
      | false =>
          rw [hu] at hok
          simp only [Bool.false_eq_true, ↓reduceIte] at hok
          rw [coordLoopStep_false_foldl] at hok
          cases hok
      | true =>
          rw [hu] at hok hem
          simp only [↓reduceIte] at hok hem
          cases hp0 : pred extra (unary idx0) (fstWord r1) (fstWord r2) (fstWord r3) with
          | false =>
              rw [hp0] at hok
              rw [coordLoopStep_false_foldl] at hok
              cases hok
          | true =>
              rw [hp0] at hok hem
              have hu_eq : true :: unary idx0 = unary (idx0 + 1) := by
                simp [unary, List.replicate_succ]
              rw [hu_eq] at hok hem
              obtain ⟨cs3, hlen3, hr3_eq, hpred⟩ :=
                ih (idx0 + 1) remN.tail (sndWord r1) (sndWord r2) (sndWord r3) htailLen hok hem
              have hr3_pw : r3 = pairWord (fstWord r3) (sndWord r3) := pairWord_of_unpair_isSome hu
              refine ⟨fstWord r3 :: cs3, by simp [hlen3], ?_, ?_⟩
              · conv_lhs => rw [hr3_pw, hr3_eq]
                rfl
              · intro cs1 cs2 hlen1 hlen2 hc1 hc2 j hj
                cases j with
                | zero =>
                    have h1 : fstWord r1 = cs1.getD 0 [] := by
                      cases cs1 with
                      | nil => simp at hlen1
                      | cons a as =>
                          rw [hc1]
                          simp [encodePairList, fstWord_pairWord]
                    have h2 : fstWord r2 = cs2.getD 0 [] := by
                      cases cs2 with
                      | nil => simp at hlen2
                      | cons a as =>
                          rw [hc2]
                          simp [encodePairList, fstWord_pairWord]
                    simpa [h1, h2] using hp0
                | succ j' =>
                    have hj' : j' < k := by omega
                    have hlen1' : k ≤ cs1.tail.length := by
                      cases cs1 with
                      | nil => simp at hlen1
                      | cons _ _ => simp only [List.length_cons, List.tail_cons] at hlen1 ⊢; omega
                    have hlen2' : k ≤ cs2.tail.length := by
                      cases cs2 with
                      | nil => simp at hlen2
                      | cons _ _ => simp only [List.length_cons, List.tail_cons] at hlen2 ⊢; omega
                    have hc1' : sndWord r1 = encodePairList cs1.tail := by
                      cases cs1 with
                      | nil => simp at hlen1
                      | cons a as =>
                          rw [hc1]; simp [encodePairList, sndWord_pairWord]
                    have hc2' : sndWord r2 = encodePairList cs2.tail := by
                      cases cs2 with
                      | nil => simp at hlen2
                      | cons a as =>
                          rw [hc2]; simp [encodePairList, sndWord_pairWord]
                    have hsub := hpred cs1.tail cs2.tail hlen1' hlen2' hc1' hc2' j' hj'
                    have hg1 : cs1.tail.getD j' [] = cs1.getD (j' + 1) [] := by cases cs1 <;> rfl
                    have hg2 : cs2.tail.getD j' [] = cs2.getD (j' + 1) [] := by cases cs2 <;> rfl
                    have hidx_eq : idx0 + 1 + j' = idx0 + (j' + 1) := by omega
                    rw [hg1, hg2, hidx_eq] at hsub
                    exact hsub

private theorem coordLoopStep_complete_aux
    (pred : BWord → BWord → BWord → BWord → BWord → Bool) (extra : BWord) :
    ∀ (cs3 : List BWord) (idx0 : Nat) (remN : BWord) (cs1 cs2 : List BWord),
      remN.length = cs3.length → cs3.length ≤ cs1.length → cs3.length ≤ cs2.length →
      (∀ j < cs3.length,
        pred extra (unary (idx0 + j)) (cs1.getD j []) (cs2.getD j []) (cs3.getD j []) = true) →
      fstWord (fstWord ((List.replicate cs3.length false).foldl
        (fun acc _ => coordLoopStep pred extra acc)
        (pairWord (pairWord [true] (pairWord remN (unary idx0)))
          (pairWord (encodePairList cs1)
            (pairWord (encodePairList cs2) (encodePairList cs3)))))) = [true] ∧
        (sndWord (sndWord (sndWord ((List.replicate cs3.length false).foldl
          (fun acc _ => coordLoopStep pred extra acc)
          (pairWord (pairWord [true] (pairWord remN (unary idx0)))
            (pairWord (encodePairList cs1)
              (pairWord (encodePairList cs2) (encodePairList cs3)))))))).isEmpty = true := by
  intro cs3
  induction cs3 with
  | nil =>
      intro idx0 remN cs1 cs2 _ _ _ _
      simp [List.replicate_zero, List.foldl_nil, fstWord_pairWord, encodePairList]
  | cons c3 rest3 ih =>
      intro idx0 remN cs1 cs2 hrem h1 h2 hpred
      have hne : remN.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
        intro h; rw [h] at hrem; simp at hrem)
      have htail : remN.tail.length = rest3.length := by
        cases remN with
        | nil => simp at hrem
        | cons _ _ => simp at hrem ⊢; omega
      cases cs1 with
      | nil => simp at h1
      | cons c1 rest1 =>
          cases cs2 with
          | nil => simp at h2
          | cons c2 rest2 =>
              simp only [List.length_cons, List.replicate_succ, List.foldl_cons]
              have hp0 : pred extra (unary idx0) c1 c2 c3 = true := hpred 0 (by simp)
              have hu_eq : true :: unary idx0 = unary (idx0 + 1) := by
                simp [unary, List.replicate_succ]
              have hstep : coordLoopStep pred extra
                  (pairWord (pairWord [true] (pairWord remN (unary idx0)))
                    (pairWord (encodePairList (c1 :: rest1))
                      (pairWord (encodePairList (c2 :: rest2)) (encodePairList (c3 :: rest3))))) =
                  pairWord (pairWord [true] (pairWord remN.tail (unary (idx0 + 1))))
                    (pairWord (encodePairList rest1)
                      (pairWord (encodePairList rest2) (encodePairList rest3))) := by
                dsimp only [coordLoopStep, encodePairList]
                simp [fstWord_pairWord, sndWord_pairWord, unpairWord_pairWord, hne, hp0]
                rw [← hu_eq]
              rw [hstep]
              refine ih (idx0 + 1) remN.tail rest1 rest2 htail (by simp at h1; omega)
                (by simp at h2; omega) ?_
              intro j hj
              have hpj := hpred (j + 1) (by simp at hj ⊢; omega)
              have hidx_eq : idx0 + 1 + j = idx0 + (j + 1) := by omega
              simpa [hidx_eq] using hpj

private theorem checkCoordLoopW_sound
    (pred : BWord → BWord → BWord → BWord → BWord → Bool) {extra nW w1 w2 w3 : BWord}
    (h : checkCoordLoopW pred extra nW w1 w2 w3 = true) :
    ∃ (n : Nat) (cs3 : List BWord),
      nW = unary n ∧ cs3.length = n ∧ w3 = encodePairList cs3 ∧
        (∀ cs1 cs2 : List BWord, n ≤ cs1.length → n ≤ cs2.length →
          w1 = encodePairList cs1 → w2 = encodePairList cs2 →
          ∀ j < n, pred extra (unary j) (cs1.getD j []) (cs2.getD j []) (cs3.getD j []) = true) := by
  dsimp only [checkCoordLoopW] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hn, hok⟩, hem⟩
  obtain ⟨n, rfl⟩ := (isUnaryWordBool_iff nW).mp hn
  rw [foldl_const_step (coordLoopStep pred extra), unary_tail_length] at hok hem
  have hu0 : ([false] : BWord) = unary 0 := rfl
  rw [hu0] at hok hem
  obtain ⟨cs3, hlen3, hw3, hpred⟩ :=
    coordLoopStep_sound_aux pred extra n 0 (unary n).tail w1 w2 w3 (unary_tail_length n) hok hem
  refine ⟨n, cs3, rfl, hlen3, hw3, fun cs1 cs2 hl1 hl2 hw1 hw2 j hj => ?_⟩
  simpa using hpred cs1 cs2 hl1 hl2 hw1 hw2 j hj

private theorem checkCoordLoopW_complete
    (pred : BWord → BWord → BWord → BWord → BWord → Bool)
    (extra : BWord) {n : Nat} {cs1 cs2 cs3 : List BWord}
    (h1 : n ≤ cs1.length) (h2 : n ≤ cs2.length) (h3 : cs3.length = n)
    (hpred : ∀ j < n,
      pred extra (unary j) (cs1.getD j []) (cs2.getD j []) (cs3.getD j []) = true) :
    checkCoordLoopW pred extra (unary n) (encodePairList cs1) (encodePairList cs2)
      (encodePairList cs3) = true := by
  dsimp only [checkCoordLoopW]
  rw [foldl_const_step (coordLoopStep pred extra), unary_tail_length]
  have hu : isUnaryWordBool (unary n) = true := (isUnaryWordBool_iff _).mpr ⟨n, rfl⟩
  have h1' : cs3.length ≤ cs1.length := by omega
  have h2' : cs3.length ≤ cs2.length := by omega
  have htail : (unary n).tail.length = cs3.length := by rw [unary_tail_length, h3]
  have hcc := coordLoopStep_complete_aux pred extra cs3 0 (unary n).tail cs1 cs2 htail h1' h2' (by
    intro j hj; simpa [h3] using hpred j (by omega))
  rw [h3] at hcc
  have hu0 : ([false] : BWord) = unary 0 := rfl
  rw [← hu0] at hcc
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hu, beq_iff_eq.mpr hcc.1⟩, hcc.2⟩

private theorem core_checkCoordLoopW_of
    {pred : BWord → BWord → BWord → BWord → BWord → Bool}
    (hpred : CorePolyTimeFn (fun q =>
      [pred (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]))
    {fe fn fw1 fw2 fw3 : BWord → BWord}
    (hfe : CorePolyTimeFn fe) (hfn : CorePolyTimeFn fn)
    (hfw1 : CorePolyTimeFn fw1) (hfw2 : CorePolyTimeFn fw2) (hfw3 : CorePolyTimeFn fw3) :
    CorePolyTimeFn (fun x => [checkCoordLoopW pred (fe x) (fn x) (fw1 x) (fw2 x) (fw3 x)]) := by
  let rawFn : BWord → BWord := fun u =>
    let extra := fstWord u
    let rest := sndWord u
    let nW := fstWord rest
    let ws := sndWord rest
    let w1 := fstWord ws
    let w23 := sndWord ws
    let w2 := fstWord w23
    let w3 := sndWord w23
    [checkCoordLoopW pred extra nW w1 w2 w3]
  suffices hraw : CorePolyTimeFn rawFn by
    exact (core_comp hraw (core_pair hfe (core_pair hfn (core_pair hfw1 (core_pair hfw2 hfw3))))).of_eq
      fun x => by dsimp only [rawFn]; simp [fstWord_pairWord, sndWord_pairWord]
  let p_extra : BWord → BWord := fun p => fstWord (sndWord (sndWord p))
  have hp_extra : CorePolyTimeFn p_extra := core_fst_of (core_snd_of core_snd)
  let p_acc : BWord → BWord := fun p => fstWord (sndWord p)
  have hp_acc : CorePolyTimeFn p_acc := core_fst_of core_snd
  let p_st := core_fst_of hp_acc
  let p_ok := core_fst_of p_st
  let p_curs := core_snd_of p_st
  let p_remN := core_fst_of p_curs
  let p_curU := core_snd_of p_curs
  let p_rems := core_snd_of hp_acc
  let p_r1 := core_fst_of p_rems
  let p_r23 := core_snd_of p_rems
  let p_r2 := core_fst_of p_r23
  let p_r3 := core_snd_of p_r23
  have hpred_p : CorePolyTimeFn (fun p =>
      [pred (fstWord (sndWord (sndWord p)))
        (sndWord (sndWord (fstWord (fstWord (sndWord p)))))
        (fstWord (fstWord (sndWord (fstWord (sndWord p)))))
        (fstWord (fstWord (sndWord (sndWord (fstWord (sndWord p))))))
        (fstWord (sndWord (sndWord (sndWord (fstWord (sndWord p))))))]) :=
    (core_comp hpred (core_pair hp_extra (core_pair p_curU
      (core_pair (core_fst_of p_r1) (core_pair (core_fst_of p_r2) (core_fst_of p_r3)))))).of_eq
      fun p => by dsimp only [p_extra]; rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord,
        sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  let step : Bool → BWord → BWord → BWord := fun _ acc u => coordLoopStep pred (fstWord u) acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_cond := core_andW (core_eq p_ok (core_const [true])) (core_unpair_isSome_of p_r3)
    let p_body := core_ite p_cond
      (core_pair (core_pair hpred_p (core_pair (core_tailW_of p_remN) (core_consBit_of p_curU true)))
        (core_pair (core_snd_of p_r1) (core_pair (core_snd_of p_r2) (core_snd_of p_r3))))
      (core_pair (core_pair (core_const [false]) (core_pair (core_tailW_of p_remN) p_curU))
        (core_pair (core_const []) (core_pair (core_const []) (core_const []))))
    exact (core_ite (core_isNil_of p_remN) hp_acc p_body).of_eq fun p => by
      dsimp only [step, coordLoopStep, p_body, p_cond, p_extra, p_acc, p_st, p_ok, p_curs, p_remN,
        p_curU, p_rems, p_r1, p_r23, p_r2, p_r3]
      simp only [List.head?_cons]
      by_cases h1 : (fstWord (sndWord (fstWord (fstWord (sndWord p))))).isEmpty = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (fstWord (fstWord (fstWord (sndWord p))) == [true]) = true <;>
          by_cases h3 : (unpairWord (sndWord (sndWord (sndWord (fstWord (sndWord p)))))).isSome = true <;>
          simp [h2, h3]
  let u_n : BWord → BWord := fun u => (fstWord (sndWord u)).tail
  let u_init : BWord → BWord := fun u =>
    pairWord (pairWord [true] (pairWord (fstWord (sndWord u)).tail [false]))
      (pairWord (fstWord (sndWord (sndWord u)))
        (pairWord (fstWord (sndWord (sndWord (sndWord u))))
          (sndWord (sndWord (sndWord (sndWord u))))))
  have hclk : CorePolyTimeFn u_n := core_tailW_of (core_fst_of core_snd)
  have hinit : CorePolyTimeFn u_init :=
    core_pair (core_pair (core_const [true]) (core_pair (core_tailW_of (core_fst_of core_snd)) (core_const [false])))
      (core_pair (core_fst_of (core_snd_of core_snd))
        (core_pair (core_fst_of (core_snd_of (core_snd_of core_snd)))
          (core_snd_of (core_snd_of (core_snd_of core_snd)))))
  have hloop := core_loopBits_bounded hclk hinit hstep
    (fun u acc => ∃ ok remN curU r1 r2 r3,
      acc = pairWord (pairWord [ok] (pairWord remN curU)) (pairWord r1 (pairWord r2 r3)) ∧
      remN.length + curU.length ≤ u.length + 1 ∧ r1.length ≤ u.length ∧ r2.length ≤ u.length ∧
      r3.length ≤ u.length)
    32 1
    (fun u => by
      have h_n : (fstWord (sndWord u)).tail.length ≤ u.length := by
        have ht : (fstWord (sndWord u)).tail.length ≤ (fstWord (sndWord u)).length := by
          cases fstWord (sndWord u) <;> simp
        exact le_trans ht (le_trans (fstWord_length_le _) (sndWord_length_le _))
      have h_w1 : (fstWord (sndWord (sndWord u))).length ≤ u.length :=
        le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
      have h_w2 : (fstWord (sndWord (sndWord (sndWord u)))).length ≤ u.length :=
        le_trans (fstWord_length_le _)
          (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _)))
      have h_w3 : (sndWord (sndWord (sndWord (sndWord u)))).length ≤ u.length :=
        le_trans (sndWord_length_le _)
          (le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _)))
      exact ⟨true, _, [false], _, _, _, rfl, by
        rw [List.length_singleton]; exact Nat.add_le_add_right h_n 1, h_w1, h_w2, h_w3⟩)
    (fun u _ acc ⟨ok, remN, curU, r1, r2, r3, ha, hc, h1, h2, h3⟩ => by
      subst ha
      have hbd : (pairWord (pairWord [ok] (pairWord remN curU))
          (pairWord r1 (pairWord r2 r3))).length ≤ 32 * (u.length + 1) ^ 1 := by
        simp only [pairWord_length, List.length_singleton, pow_one]
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [step, coordLoopStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases hrem : remN.isEmpty with
      | true => exact ⟨ok, remN, curU, r1, r2, r3, rfl, hc, h1, h2, h3⟩
      | false =>
          have hrem_pos : remN.tail.length + 1 = remN.length := by
            cases remN with
            | nil => simp at hrem
            | cons _ _ => simp
          have h1' : (sndWord r1).length ≤ u.length := le_trans (sndWord_length_le _) h1
          have h2' : (sndWord r2).length ≤ u.length := le_trans (sndWord_length_le _) h2
          have h3' : (sndWord r3).length ≤ u.length := le_trans (sndWord_length_le _) h3
          by_cases hcond : (([ok] == [true]) && (unpairWord r3).isSome) = true
          · simp only [hcond, ↓reduceIte]
            exact ⟨_, remN.tail, true :: curU, sndWord r1, sndWord r2, sndWord r3, rfl,
              by simp only [List.length_cons]; omega, h1', h2', h3'⟩
          · have hcf := Bool.eq_false_iff.mpr hcond
            simp only [hcf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨false, remN.tail, curU, [], [], [], rfl, by omega, Nat.zero_le _, Nat.zero_le _,
              Nat.zero_le _⟩)
  have hu := core_comp core_isUnaryWordBool (core_fst_of core_snd)
  have hok := core_eq (core_fst_of (core_fst_of hloop)) (core_const [true])
  have hem := core_isNil_of (core_snd_of (core_snd_of (core_snd_of hloop)))
  exact (core_andW (core_andW hu hok) hem).of_eq fun u => by
    dsimp only [rawFn, checkCoordLoopW, u_n, u_init]

private def memPairListStep (target acc : BWord) : BWord :=
  let rem := fstWord acc
  let found := sndWord acc
  if rem.isEmpty then acc
  else pairWord (sndWord rem) [found == [true] || fstWord rem == target]

/-- Pair-list membership checker `memPairListW target listW` in `CorePolyTimeFn`. -/
def memPairListW (target listW : BWord) : Bool :=
  let init := pairWord listW [false]
  let res := listW.foldl (fun acc _ => memPairListStep target acc) init
  sndWord res == [true]

private theorem pairWord_isEmpty_false (a b : BWord) : (pairWord a b).isEmpty = false := by
  cases h : pairWord a b with
  | nil =>
      have hl : 0 < (pairWord a b).length := by rw [pairWord_length]; omega
      rw [h] at hl; simp at hl
  | cons _ _ => rfl

private theorem memPairListStep_foldl (target : BWord) :
    ∀ (k : Nat) (xs : List BWord) (found : Bool), xs.length ≤ k →
      (sndWord ((List.replicate k false).foldl (fun acc _ => memPairListStep target acc)
        (pairWord (encodePairList xs) [found])) == [true]) = (found || decide (target ∈ xs)) := by
  intro k
  induction k with
  | zero =>
      intro xs found hle
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxs
      simp [encodePairList, sndWord_pairWord]
  | succ k ih =>
      intro xs found hle
      simp only [List.replicate_succ, List.foldl_cons]
      cases xs with
      | nil =>
          have hs : memPairListStep target (pairWord (encodePairList []) [found]) =
              pairWord (encodePairList []) [found] := by
            dsimp only [memPairListStep, encodePairList]; simp [fstWord_pairWord]
          rw [hs]
          simpa using ih [] found (Nat.zero_le _)
      | cons x rest =>
          have hne : (pairWord x (encodePairList rest)).isEmpty = false := by
            cases hpl : pairWord x (encodePairList rest) with
            | nil =>
                have hlen : 0 < (pairWord x (encodePairList rest)).length := by rw [pairWord_length]; omega
                rw [hpl] at hlen; simp at hlen
            | cons _ _ => rfl
          have hs : memPairListStep target (pairWord (encodePairList (x :: rest)) [found]) =
              pairWord (encodePairList rest) [found || x == target] := by
            dsimp only [memPairListStep, encodePairList]
            simp [fstWord_pairWord, sndWord_pairWord, hne]
          rw [hs]
          have hih := ih rest (found || x == target) (by simp at hle; omega)
          rw [hih]
          cases found
          · by_cases hxt : x = target
            · subst hxt; simp
            · have hbf : (x == target) = false := beq_false_of_ne hxt
              simp [hbf, List.mem_cons, Ne.symm hxt]
          · simp

/-- Exact characterization `memPairListW target (encodePairList xs) = true ↔ target ∈ xs`. -/
theorem memPairListW_iff (target : BWord) (xs : List BWord) :
    memPairListW target (encodePairList xs) = true ↔ target ∈ xs := by
  dsimp only [memPairListW]
  rw [foldl_const_step (memPairListStep target),
    memPairListStep_foldl target (encodePairList xs).length xs false (length_le_encodePairList xs)]
  simp

private theorem core_memPairListW :
    CorePolyTimeFn (fun q => [memPairListW (fstWord q) (sndWord q)]) := by
  let p_tgt := core_fst_of (core_snd_of core_snd)
  let p_acc := core_fst_of core_snd
  let p_rem := core_fst_of p_acc
  let p_found := core_snd_of p_acc
  let step : Bool → BWord → BWord → BWord := fun _ acc u => memPairListStep (fstWord u) acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem)
        (core_orW (core_eq p_found (core_const [true]))
          (core_eq (core_fst_of p_rem) p_tgt)))).of_eq fun p => by
      dsimp only [step, memPairListStep, p_acc, p_rem, p_found, p_tgt]
      simp only [List.head?_cons]
      cases (fstWord (fstWord (sndWord p))).isEmpty <;>
        cases (sndWord (fstWord (sndWord p)) == [true]) <;>
        cases (fstWord (fstWord (fstWord (sndWord p))) == fstWord (sndWord (sndWord p))) <;> rfl
  have hloop := core_loopBits_bounded (core_snd_of core_id)
    (core_pair (core_snd_of core_id) (core_const [false])) hstep
    (fun u acc => ∃ rem found, acc = pairWord rem [found] ∧ rem.length ≤ u.length)
    8 1
    (fun u => ⟨sndWord u, false, rfl, sndWord_length_le u⟩)
    (fun u _ acc ⟨rem, found, ha, hl⟩ => by
      subst ha
      refine ⟨by simp only [pairWord_length, List.length_singleton, pow_one]; omega, ?_⟩
      dsimp only [step, memPairListStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], found, rfl, Nat.zero_le _⟩
      | cons _ _ =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, _, rfl, le_trans (sndWord_length_le _) hl⟩)
  exact (core_eq (core_snd_of hloop) (core_const [true])).of_eq fun _ => rfl

private def clauseCoeffStep (vU acc : BWord) : BWord :=
  let rem := fstWord acc
  let sum := sndWord acc
  if rem.isEmpty then acc
  else
    let lt := fstWord rem
    let delta := if sndWord lt == vU then
        (if fstWord lt == [true] then encodeIntB 1 else encodeIntB (-1))
      else encodeIntB 0
    pairWord (sndWord rem) (addIntB sum delta)

/-- Binary `Int` encoding of `(clauseToCPLineq c).coeffs v` directly from `cW = encodeClauseW c`
and `vU = unary v.val`. -/
def clauseCoeffW (cW vU : BWord) : BWord :=
  sndWord (cW.foldl (fun acc _ => clauseCoeffStep vU acc) (pairWord cW (encodeIntB 0)))

private def clauseRhsStep (acc : BWord) : BWord :=
  let rem := fstWord acc
  let sum := sndWord acc
  if rem.isEmpty then acc
  else
    let lt := fstWord rem
    let sum' := if fstWord lt == [false] then addIntB sum (encodeIntB (-1)) else sum
    pairWord (sndWord rem) sum'

/-- Binary `Int` encoding of `(clauseToCPLineq c).rhs` directly from `cW = encodeClauseW c`. -/
def clauseRhsW (cW : BWord) : BWord :=
  sndWord (cW.foldl (fun acc _ => clauseRhsStep acc) (pairWord cW (encodeIntB 1)))

private theorem clauseCoeffStep_foldl {n : Nat} (vU : BWord) :
    ∀ (k : Nat) (c : Clause n) (z : Int), c.length ≤ k →
      (List.replicate k false).foldl (fun acc _ => clauseCoeffStep vU acc)
        (pairWord (encodeClauseW c) (encodeIntB z)) =
        pairWord [] (encodeIntB (z + intSum c (fun l =>
          if unary l.var.val == vU then (if l.sign then 1 else -1) else 0))) := by
  intro k
  induction k with
  | zero =>
      intro c z hc
      have hnil : c = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [encodeClauseW, encodePairList, intSum_nil]
  | succ k ih =>
      intro c z hc
      simp only [List.replicate_succ, List.foldl_cons]
      cases c with
      | nil =>
          have hs : clauseCoeffStep vU (pairWord (encodeClauseW ([] : Clause n)) (encodeIntB z)) =
              pairWord (encodeClauseW ([] : Clause n)) (encodeIntB z) := by
            dsimp only [clauseCoeffStep, encodeClauseW]
            simp [fstWord_pairWord, List.map_nil, encodePairList]
          rw [hs]
          simpa using ih [] z (Nat.zero_le _)
      | cons l ls =>
          have hs : clauseCoeffStep vU (pairWord (encodeClauseW (l :: ls)) (encodeIntB z)) =
              pairWord (encodeClauseW ls) (encodeIntB (z +
                if unary l.var.val == vU then (if l.sign then 1 else -1) else 0)) := by
            dsimp only [clauseCoeffStep, encodeClauseW]
            simp only [fstWord_pairWord, sndWord_pairWord, List.map_cons, encodePairList,
              encodeLitW, pairWord_isEmpty_false, Bool.false_eq_true, ↓reduceIte]
            apply congrArg (pairWord (encodePairList (List.map encodeLitW ls)))
            rw [addIntB_eq, (encodeIntB_spec z).2]
            by_cases hvu : (unary l.var.val == vU) = true
            · simp only [hvu, ↓reduceIte]
              cases l.sign <;> simp [(encodeIntB_spec _).2]
            · have hvuf := Bool.eq_false_iff.mpr hvu
              simp only [hvuf, Bool.false_eq_true, ↓reduceIte, (encodeIntB_spec 0).2, Int.add_zero]
          rw [hs]
          have hih := ih ls (z + if unary l.var.val == vU then (if l.sign then 1 else -1) else 0)
            (by simp at hc; omega)
          rw [hih, intSum_cons]
          exact congrArg (pairWord []) (congrArg encodeIntB (by omega))

private theorem clauseRhsStep_foldl {n : Nat} :
    ∀ (k : Nat) (c : Clause n) (z : Int), c.length ≤ k →
      (List.replicate k false).foldl (fun acc _ => clauseRhsStep acc)
        (pairWord (encodeClauseW c) (encodeIntB z)) =
        pairWord [] (encodeIntB (z - intSum c (fun l => if l.sign then 0 else 1))) := by
  intro k
  induction k with
  | zero =>
      intro c z hc
      have hnil : c = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [encodeClauseW, encodePairList, intSum_nil]
  | succ k ih =>
      intro c z hc
      simp only [List.replicate_succ, List.foldl_cons]
      cases c with
      | nil =>
          have hs : clauseRhsStep (pairWord (encodeClauseW ([] : Clause n)) (encodeIntB z)) =
              pairWord (encodeClauseW ([] : Clause n)) (encodeIntB z) := by
            dsimp only [clauseRhsStep, encodeClauseW]
            simp [fstWord_pairWord, List.map_nil, encodePairList]
          rw [hs]
          simpa using ih [] z (Nat.zero_le _)
      | cons l ls =>
          have hs : clauseRhsStep (pairWord (encodeClauseW (l :: ls)) (encodeIntB z)) =
              pairWord (encodeClauseW ls) (encodeIntB (z - if l.sign then 0 else 1)) := by
            dsimp only [clauseRhsStep, encodeClauseW]
            simp only [fstWord_pairWord, sndWord_pairWord, List.map_cons, encodePairList,
              encodeLitW, pairWord_isEmpty_false, Bool.false_eq_true, ↓reduceIte]
            apply congrArg (pairWord (encodePairList (List.map encodeLitW ls)))
            cases l.sign
            · have hff : ([false] == [false]) = true := rfl
              simp only [hff, Bool.false_eq_true, ↓reduceIte]
              rw [addIntB_eq, (encodeIntB_spec z).2, (encodeIntB_spec (-1)).2]
              exact congrArg encodeIntB (by omega)
            · have htf : ([true] == [false]) = false := rfl
              simp only [htf, Bool.false_eq_true, ↓reduceIte, Int.sub_zero]
          rw [hs]
          have hih := ih ls (z - if l.sign then 0 else 1) (by simp only [List.length_cons] at hc; omega)
          rw [hih, intSum_cons]
          exact congrArg (pairWord []) (congrArg encodeIntB (by omega))

/-- Exact agreement `clauseCoeffW (encodeClauseW c) (unary v.val) = encodeIntB ((clauseToCPLineq c).coeffs v)`. -/
theorem clauseCoeffW_eq {n : Nat} (c : Clause n) (v : Fin n) :
    clauseCoeffW (encodeClauseW c) (unary v.val) = encodeIntB ((clauseToCPLineq c).coeffs v) := by
  dsimp only [clauseCoeffW]
  have hlen : c.length ≤ (encodeClauseW c).length := by
    simpa [encodeClauseW, List.length_map] using length_le_encodePairList (c.map encodeLitW)
  rw [foldl_const_step (clauseCoeffStep (unary v.val)),
    clauseCoeffStep_foldl (unary v.val) (encodeClauseW c).length c 0 hlen, sndWord_pairWord, Int.zero_add]
  congr 1
  dsimp only [clauseToCPLineq]
  refine intSum_congr fun l _ => ?_
  by_cases hv : l.var = v
  · subst hv; simp
  · have hbf : (l.var == v) = false := decide_eq_false hv
    have hubf : (unary l.var.val == unary v.val) = false := by
      cases hu : (unary l.var.val == unary v.val) with
      | false => rfl
      | true =>
          exfalso
          have := unary_inj (beq_iff_eq.mp hu)
          exact hv (Fin.ext this)
    simp [hbf, hubf]

/-- Exact agreement `clauseRhsW (encodeClauseW c) = encodeIntB (clauseToCPLineq c).rhs`. -/
theorem clauseRhsW_eq {n : Nat} (c : Clause n) :
    clauseRhsW (encodeClauseW c) = encodeIntB (clauseToCPLineq c).rhs := by
  dsimp only [clauseRhsW]
  have hlen : c.length ≤ (encodeClauseW c).length := by
    simpa [encodeClauseW, List.length_map] using length_le_encodePairList (c.map encodeLitW)
  rw [foldl_const_step clauseRhsStep,
    clauseRhsStep_foldl (encodeClauseW c).length c 1 hlen, sndWord_pairWord]
  rfl

private theorem core_clauseCoeffW :
    CorePolyTimeFn (fun q => clauseCoeffW (fstWord q) (sndWord q)) := by
  let p_vU := core_snd_of (core_snd_of core_snd)
  let p_acc := core_fst_of core_snd
  let p_rem := core_fst_of p_acc
  let p_sum := core_snd_of p_acc
  let p_lt := core_fst_of p_rem
  let p_delta := core_ite (core_eq (core_snd_of p_lt) p_vU)
    (core_ite (core_eq (core_fst_of p_lt) (core_const [true]))
      (core_const (encodeIntB 1)) (core_const (encodeIntB (-1))))
    (core_const (encodeIntB 0))
  let step : Bool → BWord → BWord → BWord := fun _ acc u => clauseCoeffStep (sndWord u) acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of p_rem) p_acc
      (core_pair (core_snd_of p_rem) (core_addIntB_of p_sum p_delta))).of_eq fun p => by
      dsimp only [step, clauseCoeffStep, p_acc, p_rem, p_sum, p_lt, p_delta, p_vU]
      simp only [List.head?_cons]
      cases (fstWord (fstWord (sndWord p))).isEmpty <;>
        cases (sndWord (fstWord (fstWord (fstWord (sndWord p)))) == sndWord (sndWord (sndWord p))) <;>
        cases (fstWord (fstWord (fstWord (fstWord (sndWord p)))) == [true]) <;> rfl
  have hloop := core_loopBits_bounded (core_fst_of core_id)
    (core_pair (core_fst_of core_id) (core_const (encodeIntB 0))) hstep
    (fun u acc => ∃ (rem : BWord) (z : Int), acc = pairWord rem (encodeIntB z) ∧
      z.natAbs + rem.length ≤ u.length)
    16 1
    (fun u => ⟨fstWord u, 0, rfl, by simpa using fstWord_length_le u⟩)
    (fun u _ acc ⟨rem, z, ha, hzr⟩ => by
      subst ha
      have hlenE := encodeIntB_length_le z
      refine ⟨by simp only [pairWord_length, pow_one]; omega, ?_⟩
      dsimp only [step, clauseCoeffStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], z, rfl, by simpa using hzr⟩
      | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hdec := pairWord_decons_len_lt (b := b) (bs := bs)
          have hs_lt : (sndWord (b :: bs)).length + 1 ≤ bs.length + 1 := by
            simp only [List.length_cons] at hdec; omega
          simp only [List.length_cons] at hzr
          rw [addIntB_eq, (encodeIntB_spec z).2]
          by_cases h1 : (sndWord (fstWord (b :: bs)) == sndWord u) = true
          · simp only [h1, ↓reduceIte]
            cases (fstWord (fstWord (b :: bs)) == [true]) <;>
              simp only [Bool.false_eq_true, ↓reduceIte, (encodeIntB_spec _).2]
            · exact ⟨sndWord (b :: bs), z + (-1), rfl, by omega⟩
            · exact ⟨sndWord (b :: bs), z + 1, rfl, by omega⟩
          · have h1f := Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.false_eq_true, ↓reduceIte, (encodeIntB_spec 0).2, Int.add_zero]
            exact ⟨sndWord (b :: bs), z, rfl, by omega⟩)
  exact (core_snd_of hloop).of_eq fun _ => rfl

private theorem core_clauseRhsW :
    CorePolyTimeFn clauseRhsW := by
  let p_acc := core_fst_of core_snd
  let p_rem := core_fst_of p_acc
  let p_sum := core_snd_of p_acc
  let p_lt := core_fst_of p_rem
  let p_sum' := core_ite (core_eq (core_fst_of p_lt) (core_const [false]))
    (core_addIntB_of p_sum (core_const (encodeIntB (-1)))) p_sum
  let step : Bool → BWord → BWord → BWord := fun _ acc _ => clauseRhsStep acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of p_rem) p_acc (core_pair (core_snd_of p_rem) p_sum')).of_eq fun p => by
      dsimp only [step, clauseRhsStep, p_acc, p_rem, p_sum, p_lt, p_sum']
      simp only [List.head?_cons]
      cases (fstWord (fstWord (sndWord p))).isEmpty <;>
        cases (fstWord (fstWord (fstWord (fstWord (sndWord p)))) == [false]) <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const (encodeIntB 1))) hstep
    (fun u acc => ∃ (rem : BWord) (z : Int), acc = pairWord rem (encodeIntB z) ∧
      z.natAbs + rem.length ≤ u.length + 1)
    16 1
    (fun u => ⟨u, 1, rfl, by simp; omega⟩)
    (fun u _ acc ⟨rem, z, ha, hzr⟩ => by
      subst ha
      have hlenE := encodeIntB_length_le z
      refine ⟨by simp only [pairWord_length, pow_one]; omega, ?_⟩
      dsimp only [step, clauseRhsStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases rem with
      | nil => exact ⟨[], z, rfl, by simpa using hzr⟩
      | cons b bs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hdec := pairWord_decons_len_lt (b := b) (bs := bs)
          have hs_lt : (sndWord (b :: bs)).length + 1 ≤ bs.length + 1 := by
            simp only [List.length_cons] at hdec; omega
          simp only [List.length_cons] at hzr
          by_cases h1 : (fstWord (fstWord (b :: bs)) == [false]) = true
          · simp only [h1, ↓reduceIte]
            rw [addIntB_eq, (encodeIntB_spec z).2, (encodeIntB_spec (-1)).2]
            exact ⟨sndWord (b :: bs), z + (-1), rfl, by omega⟩
          · have h1f := Bool.eq_false_iff.mpr h1
            simp only [h1f, Bool.false_eq_true, ↓reduceIte]
            exact ⟨sndWord (b :: bs), z, rfl, by omega⟩)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Canonical word encoding of `CPLineq n`: pair of coordinate-list `[c_0, ..., c_{n-1}]` and `rhs`. -/
def encodeCPLineqW {n : Nat} (l : CPLineq n) : BWord :=
  pairWord (encodePairList ((List.finRange n).map fun v => encodeIntB (l.coeffs v)))
    (encodeIntB l.rhs)

/-- Recognizer checking `lW = encodeCPLineqW l` for `nW = unary n`. -/
def checkRawCPLineqW (nW lW : BWord) : Bool :=
  (unpairWord lW).isSome &&
    checkCoordLoopW (fun _ _ _ _ c3 => isCanonIntB c3) [] nW (fstWord lW) (fstWord lW) (fstWord lW) &&
    isCanonIntB (sndWord lW)

private theorem finRange_map_getD_eq {n : Nat} {zs : List Int} (hz : zs.length = n) :
    (List.finRange n).map (fun v : Fin n => encodeIntB (zs.getD v.val 0)) =
      zs.map encodeIntB := by
  refine List.ext_getElem (by simp [hz]) fun i hi1 hi2 => ?_
  have hiz : i < zs.length := by simpa using hi2
  simp [List.getD_eq_getElem?_getD, hiz]

private theorem checkRawCPLineqW_iff {n : Nat} {lW : BWord} :
    checkRawCPLineqW (unary n) lW = true ↔ ∃ l : CPLineq n, lW = encodeCPLineqW l := by
  constructor
  · intro h
    dsimp only [checkRawCPLineqW] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hu, hc⟩, hrhs⟩
    obtain ⟨m, cs3, hum, hlen, hcs3, hpred⟩ := checkCoordLoopW_sound _ hc
    have hmn : m = n := unary_inj hum.symm
    subst hmn
    have hcs_canon : ∀ j < m, isCanonIntB (cs3.getD j []) = true :=
      fun j hj => hpred cs3 cs3 (le_of_eq hlen.symm) (le_of_eq hlen.symm) hcs3 hcs3 j hj
    let zs : List Int := cs3.map decodeIntB
    have hzs_len : zs.length = m := by simp [zs, hlen]
    have hcs_enc : cs3 = zs.map encodeIntB := by
      refine List.ext_getElem (by simp [zs]) fun i hi1 hi2 => ?_
      simp only [zs, List.getElem_map]
      have hcan_i : isCanonIntB (cs3[i]) = true := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] using
          hcs_canon i (by omega)
      exact (encodeIntB_decodeIntB hcan_i).symm
    let l : CPLineq m := ⟨fun v => zs.getD v.val 0, decodeIntB (sndWord lW)⟩
    refine ⟨l, ?_⟩
    have hl_pw := pairWord_of_unpair_isSome hu
    conv_lhs => rw [hl_pw, hcs3, hcs_enc]
    dsimp only [encodeCPLineqW, l]
    rw [finRange_map_getD_eq hzs_len, encodeIntB_decodeIntB hrhs]
  · rintro ⟨l, rfl⟩
    dsimp only [checkRawCPLineqW, encodeCPLineqW]
    simp only [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
      (encodeIntB_spec l.rhs).1, Bool.true_and, Bool.and_true]
    refine checkCoordLoopW_complete _ [] (by simp) (by simp) (by simp) fun j hj => ?_
    have hj1 : j < ((List.finRange n).map fun v : Fin n => encodeIntB (l.coeffs v)).length := by
      simp [hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1]
    simp [(encodeIntB_spec _).1]

private theorem core_checkRawCPLineqW :
    CorePolyTimeFn (fun q => [checkRawCPLineqW (fstWord q) (sndWord q)]) := by
  have hp : CorePolyTimeFn (fun q =>
      [(fun _ _ _ _ c3 => isCanonIntB c3) (fstWord q) (fstWord (sndWord q))
        (fstWord (sndWord (sndWord q))) (fstWord (sndWord (sndWord (sndWord q))))
        (sndWord (sndWord (sndWord (sndWord q))))]) :=
    core_isCanonIntB_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_id))))
  have hloop := core_checkCoordLoopW_of
    (pred := fun _ _ _ _ c3 => isCanonIntB c3) hp (core_const []) core_fst
    (core_fst_of core_snd) (core_fst_of core_snd) (core_fst_of core_snd)
  exact (core_andW (core_andW (core_unpair_isSome_of core_snd) hloop)
    (core_isCanonIntB_of (core_snd_of core_snd))).of_eq fun _ => rfl

/-- Canonical word encoding of `CPStep n`. -/
def encodeCPStepW {n : Nat} : CPStep n → BWord
  | .axiomNonneg v => pairWord [false] (unary v.val)
  | .axiomUpper v => pairWord [false, false] (unary v.val)
  | .axiomClause c => pairWord [false, true] (encodeClauseW c)
  | .add i j => pairWord [true] (pairWord (unary i) (unary j))
  | .scale k i => pairWord [true, false] (pairWord (encodeNatB k) (unary i))
  | .div d i => pairWord [true, true] (pairWord (encodeNatB d) (unary i))

private def unaryLTW (a b : BWord) : Bool :=
  isUnaryWordBool a && isUnaryWordBool b && decide (a.length < b.length)

private theorem unaryLTW_iff {m : Nat} {a : BWord} :
    unaryLTW a (unary m) = true ↔ ∃ idx < m, a = unary idx := by
  dsimp only [unaryLTW]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ha, _⟩, hlen⟩
    obtain ⟨idx, rfl⟩ := (isUnaryWordBool_iff a).mp ha
    simp only [unary_length] at hlen
    exact ⟨idx, by omega, rfl⟩
  · rintro ⟨idx, hidx, rfl⟩
    refine ⟨⟨(isUnaryWordBool_iff _).mpr ⟨idx, rfl⟩, (isUnaryWordBool_iff _).mpr ⟨m, rfl⟩⟩, ?_⟩
    simp only [unary_length]; omega

private theorem core_unaryLTW_of {fa fb : BWord → BWord}
    (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [unaryLTW (fa x) (fb x)]) :=
  (core_unaryLT_of hfa hfb).of_eq fun _ => rfl

private theorem cpl_map_getD_eq_encode {n : Nat} (l : CPLineq n) {j : Nat} (hj : j < n) :
    (((List.finRange n).map fun v : Fin n => encodeIntB (l.coeffs v)).getD j []) =
      encodeIntB (l.coeffs ⟨j, hj⟩) := by
  have hj1 : j < ((List.finRange n).map fun v : Fin n => encodeIntB (l.coeffs v)).length := by
    simp [hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  rfl

private def checkAxVarStepW (isNeg : Bool) (nW arg ineqW : BWord) : Bool :=
  unaryLTW arg nW &&
    checkCoordLoopW
      (fun vU curU _ _ c3 =>
        c3 == if curU == vU then encodeIntB (if isNeg then -1 else 1) else encodeIntB 0)
      arg nW (fstWord ineqW) (fstWord ineqW) (fstWord ineqW) &&
    (sndWord ineqW == encodeIntB (if isNeg then -1 else 0))

private theorem core_checkAxVarStepW (isNeg : Bool) :
    CorePolyTimeFn (fun q =>
      [checkAxVarStepW isNeg (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))]) := by
  let pred : BWord → BWord → BWord → BWord → BWord → Bool := fun vU curU _ _ c3 =>
    c3 == if curU == vU then encodeIntB (if isNeg then -1 else 1) else encodeIntB 0
  have hpred : CorePolyTimeFn (fun q =>
      [pred (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]) :=
    (core_eq (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_id))))
      (core_ite (core_eq (core_fst_of core_snd) core_fst)
        (core_const (encodeIntB (if isNeg then -1 else 1)))
        (core_const (encodeIntB 0)))).of_eq fun q => by
      dsimp only [pred]
      cases (fstWord (sndWord q) == fstWord q) <;> rfl
  let p_n := core_fst
  let p_arg := core_fst_of core_snd
  let p_ineq := core_snd_of core_snd
  have hlt := core_unaryLTW_of p_arg p_n
  have hloop := core_checkCoordLoopW_of (pred := pred) hpred p_arg p_n
    (core_fst_of p_ineq) (core_fst_of p_ineq) (core_fst_of p_ineq)
  have hrhs := core_eq (core_snd_of p_ineq) (core_const (encodeIntB (if isNeg then -1 else 0)))
  exact (core_andW (core_andW hlt hloop) hrhs).of_eq fun _ => rfl

private def checkAxClauseStepW (nW cnfW arg ineqW : BWord) : Bool :=
  memPairListW arg cnfW &&
    checkCoordLoopW (fun cW curU _ _ c3 => c3 == clauseCoeffW cW curU)
      arg nW (fstWord ineqW) (fstWord ineqW) (fstWord ineqW) &&
    (sndWord ineqW == clauseRhsW arg)

private theorem core_checkAxClauseStepW :
    CorePolyTimeFn (fun q =>
      [checkAxClauseStepW (fstWord q) (fstWord (sndWord q))
        (fstWord (sndWord (sndWord q))) (sndWord (sndWord (sndWord q)))]) := by
  let pred : BWord → BWord → BWord → BWord → BWord → Bool :=
    fun cW curU _ _ c3 => c3 == clauseCoeffW cW curU
  have hpred : CorePolyTimeFn (fun q =>
      [pred (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]) :=
    (core_eq (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_id))))
      (core_comp core_clauseCoeffW (core_pair core_fst (core_fst_of core_snd)))).of_eq fun q => by
      dsimp only [pred]; simp [fstWord_pairWord, sndWord_pairWord]
  let p_n := core_fst
  let p_cnf := core_fst_of core_snd
  let p_arg := core_fst_of (core_snd_of core_snd)
  let p_ineq := core_snd_of (core_snd_of core_snd)
  have hmem : CorePolyTimeFn (fun q =>
      [memPairListW (fstWord (sndWord (sndWord q))) (fstWord (sndWord q))]) :=
    (core_comp core_memPairListW (core_pair p_arg p_cnf)).of_eq fun q => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hloop := core_checkCoordLoopW_of (pred := pred) hpred p_arg p_n
    (core_fst_of p_ineq) (core_fst_of p_ineq) (core_fst_of p_ineq)
  have hrhs := (core_eq (core_snd_of p_ineq) (core_comp core_clauseRhsW p_arg)).of_eq fun q => by
    rfl
  exact (core_andW (core_andW hmem hloop) hrhs).of_eq fun _ => rfl

private def checkAddStepW (nW prevLen prevRev arg ineqW : BWord) : Bool :=
  (unpairWord arg).isSome &&
    unaryLTW (fstWord arg) prevLen && unaryLTW (sndWord arg) prevLen &&
    let l1 := getRevWord prevLen prevRev (fstWord arg)
    let l2 := getRevWord prevLen prevRev (sndWord arg)
    checkCoordLoopW (fun _ _ c1 c2 c3 => c3 == addIntB c1 c2)
      [] nW (fstWord l1) (fstWord l2) (fstWord ineqW) &&
      (sndWord ineqW == addIntB (sndWord l1) (sndWord l2))

private theorem core_checkAddStepW :
    CorePolyTimeFn (fun q =>
      [checkAddStepW (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]) := by
  let pred : BWord → BWord → BWord → BWord → BWord → Bool := fun _ _ c1 c2 c3 => c3 == addIntB c1 c2
  have hpred : CorePolyTimeFn (fun q =>
      [pred (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]) :=
    core_eq (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_id))))
      (core_addIntB_of (core_fst_of (core_snd_of core_snd))
        (core_fst_of (core_snd_of (core_snd_of core_snd))))
  let p_n := core_fst
  let p_plen := core_fst_of core_snd
  let p_prev := core_fst_of (core_snd_of core_snd)
  let p_arg := core_fst_of (core_snd_of (core_snd_of core_snd))
  let p_ineq := core_snd_of (core_snd_of (core_snd_of core_snd))
  let p_l1 := core_getRevWord_of p_plen p_prev (core_fst_of p_arg)
  let p_l2 := core_getRevWord_of p_plen p_prev (core_snd_of p_arg)
  have hu := core_unpair_isSome_of p_arg
  have hi := core_unaryLTW_of (core_fst_of p_arg) p_plen
  have hj := core_unaryLTW_of (core_snd_of p_arg) p_plen
  have hloop := core_checkCoordLoopW_of (pred := pred) hpred (core_const []) p_n
    (core_fst_of p_l1) (core_fst_of p_l2) (core_fst_of p_ineq)
  have hrhs := core_eq (core_snd_of p_ineq) (core_addIntB_of (core_snd_of p_l1) (core_snd_of p_l2))
  exact (core_andW (core_andW (core_andW hu hi) hj) (core_andW hloop hrhs)).of_eq fun _ => rfl

private def checkScaleStepW (nW prevLen prevRev arg ineqW : BWord) : Bool :=
  (unpairWord arg).isSome && isCanonNatB (fstWord arg) && unaryLTW (sndWord arg) prevLen &&
    let l1 := getRevWord prevLen prevRev (sndWord arg)
    checkCoordLoopW (fun kB _ c1 _ c3 => c3 == mulIntB (mkIntB false kB) c1)
      (fstWord arg) nW (fstWord l1) (fstWord l1) (fstWord ineqW) &&
      (sndWord ineqW == mulIntB (mkIntB false (fstWord arg)) (sndWord l1))

private theorem core_checkScaleStepW :
    CorePolyTimeFn (fun q =>
      [checkScaleStepW (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]) := by
  let pred : BWord → BWord → BWord → BWord → BWord → Bool :=
    fun kB _ c1 _ c3 => c3 == mulIntB (mkIntB false kB) c1
  have hpred : CorePolyTimeFn (fun q =>
      [pred (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]) :=
    core_eq (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_id))))
      (core_mulIntB_of (core_mkIntB_of (core_const [false]) core_fst) (core_fst_of (core_snd_of core_snd)))
  let p_n := core_fst
  let p_plen := core_fst_of core_snd
  let p_prev := core_fst_of (core_snd_of core_snd)
  let p_arg := core_fst_of (core_snd_of (core_snd_of core_snd))
  let p_ineq := core_snd_of (core_snd_of (core_snd_of core_snd))
  let p_k := core_fst_of p_arg
  let p_i := core_snd_of p_arg
  let p_l1 := core_getRevWord_of p_plen p_prev p_i
  have hloop := core_checkCoordLoopW_of (pred := pred) hpred p_k p_n
    (core_fst_of p_l1) (core_fst_of p_l1) (core_fst_of p_ineq)
  have hrhs := core_eq (core_snd_of p_ineq)
    (core_mulIntB_of (core_mkIntB_of (core_const [false]) p_k) (core_snd_of p_l1))
  exact (core_andW (core_andW (core_andW (core_unpair_isSome_of p_arg)
    (core_isCanonNatB_of p_k)) (core_unaryLTW_of p_i p_plen)) (core_andW hloop hrhs)).of_eq fun _ => rfl

private def checkDivStepW (nW prevLen prevRev arg ineqW : BWord) : Bool :=
  (unpairWord arg).isSome && isCanonNatB (fstWord arg) && !(fstWord arg).isEmpty &&
    unaryLTW (sndWord arg) prevLen &&
    let l1 := getRevWord prevLen prevRev (sndWord arg)
    let dPos := mkIntB false (fstWord arg)
    let rOut := sndWord ineqW
    let r1 := sndWord l1
    checkCoordLoopW (fun dB _ c1 _ c3 => mulIntB (mkIntB false dB) c3 == c1)
      (fstWord arg) nW (fstWord l1) (fstWord l1) (fstWord ineqW) &&
      ltIntB (mulIntB dPos (subIntB rOut (encodeIntB 1))) r1 &&
      leIntB r1 (mulIntB dPos rOut)

private theorem core_checkDivStepW :
    CorePolyTimeFn (fun q =>
      [checkDivStepW (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]) := by
  let pred : BWord → BWord → BWord → BWord → BWord → Bool :=
    fun dB _ c1 _ c3 => mulIntB (mkIntB false dB) c3 == c1
  have hpred : CorePolyTimeFn (fun q =>
      [pred (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]) :=
    core_eq (core_mulIntB_of (core_mkIntB_of (core_const [false]) core_fst)
      (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_id)))))
      (core_fst_of (core_snd_of core_snd))
  let p_n := core_fst
  let p_plen := core_fst_of core_snd
  let p_prev := core_fst_of (core_snd_of core_snd)
  let p_arg := core_fst_of (core_snd_of (core_snd_of core_snd))
  let p_ineq := core_snd_of (core_snd_of (core_snd_of core_snd))
  let p_d := core_fst_of p_arg
  let p_i := core_snd_of p_arg
  let p_l1 := core_getRevWord_of p_plen p_prev p_i
  let p_dPos := core_mkIntB_of (core_const [false]) p_d
  let p_rOut := core_snd_of p_ineq
  let p_r1 := core_snd_of p_l1
  have hloop := core_checkCoordLoopW_of (pred := pred) hpred p_d p_n
    (core_fst_of p_l1) (core_fst_of p_l1) (core_fst_of p_ineq)
  have hlt := core_ltIntB_of (core_mulIntB_of p_dPos
    (core_subIntB_of p_rOut (core_const (encodeIntB 1)))) p_r1
  have hle := core_leIntB_of p_r1 (core_mulIntB_of p_dPos p_rOut)
  have hne := core_notW (core_isNil_of p_d)
  exact (core_andW (core_andW (core_andW (core_unpair_isSome_of p_arg) (core_isCanonNatB_of p_d))
    hne) (core_unaryLTW_of p_i p_plen) |> fun hpre =>
    core_andW hpre (core_andW (core_andW hloop hlt) hle)).of_eq fun _ => rfl

/-- Computable single-step trace checker for `CPStep n` against target `ineqW`. -/
def checkOneCPStepW (nW cnfW prevLen prevRev stepW ineqW : BWord) : Bool :=
  (unpairWord stepW).isSome &&
    let tag := fstWord stepW
    let arg := sndWord stepW
    if tag == [false] then checkAxVarStepW false nW arg ineqW
    else if tag == [false, false] then checkAxVarStepW true nW arg ineqW
    else if tag == [false, true] then checkAxClauseStepW nW cnfW arg ineqW
    else if tag == [true] then checkAddStepW nW prevLen prevRev arg ineqW
    else if tag == [true, false] then checkScaleStepW nW prevLen prevRev arg ineqW
    else if tag == [true, true] then checkDivStepW nW prevLen prevRev arg ineqW
    else false

private theorem core_checkOneCPStepW :
    CorePolyTimeFn (fun u =>
      [checkOneCPStepW (fstWord u) (fstWord (sndWord u))
        (fstWord (sndWord (sndWord u))) (fstWord (sndWord (sndWord (sndWord u))))
        (fstWord (sndWord (sndWord (sndWord (sndWord u)))))
        (sndWord (sndWord (sndWord (sndWord (sndWord u)))))]) := by
  let p_n := core_fst
  let p_cnf := core_fst_of core_snd
  let p_plen := core_fst_of (core_snd_of core_snd)
  let p_prev := core_fst_of (core_snd_of (core_snd_of core_snd))
  let p_step := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
  let p_ineq := core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
  let p_tag := core_fst_of p_step
  let p_arg := core_snd_of p_step
  let h1 := core_comp (core_checkAxVarStepW false) (core_pair p_n (core_pair p_arg p_ineq))
  let h2 := core_comp (core_checkAxVarStepW true) (core_pair p_n (core_pair p_arg p_ineq))
  let h3 := core_comp core_checkAxClauseStepW (core_pair p_n (core_pair p_cnf (core_pair p_arg p_ineq)))
  let h4 := core_comp core_checkAddStepW
    (core_pair p_n (core_pair p_plen (core_pair p_prev (core_pair p_arg p_ineq))))
  let h5 := core_comp core_checkScaleStepW
    (core_pair p_n (core_pair p_plen (core_pair p_prev (core_pair p_arg p_ineq))))
  let h6 := core_comp core_checkDivStepW
    (core_pair p_n (core_pair p_plen (core_pair p_prev (core_pair p_arg p_ineq))))
  let p_disp :=
    core_ite (core_eq p_tag (core_const [false])) h1
      (core_ite (core_eq p_tag (core_const [false, false])) h2
        (core_ite (core_eq p_tag (core_const [false, true])) h3
          (core_ite (core_eq p_tag (core_const [true])) h4
            (core_ite (core_eq p_tag (core_const [true, false])) h5
              (core_ite (core_eq p_tag (core_const [true, true])) h6 (core_const [false]))))))
  have hdisp : CorePolyTimeFn (fun u =>
      [let tag := fstWord (fstWord (sndWord (sndWord (sndWord (sndWord u)))))
       let nW := fstWord u
       let cnfW := fstWord (sndWord u)
       let plen := fstWord (sndWord (sndWord u))
       let prev := fstWord (sndWord (sndWord (sndWord u)))
       let arg := sndWord (fstWord (sndWord (sndWord (sndWord (sndWord u)))))
       let ineqW := sndWord (sndWord (sndWord (sndWord (sndWord u))))
       if tag == [false] then checkAxVarStepW false nW arg ineqW
       else if tag == [false, false] then checkAxVarStepW true nW arg ineqW
       else if tag == [false, true] then checkAxClauseStepW nW cnfW arg ineqW
       else if tag == [true] then checkAddStepW nW plen prev arg ineqW
       else if tag == [true, false] then checkScaleStepW nW plen prev arg ineqW
       else if tag == [true, true] then checkDivStepW nW plen prev arg ineqW
       else false]) :=
    p_disp.of_eq fun u => by
      dsimp only [p_disp, h1, h2, h3, h4, h5, h6, p_n, p_cnf, p_plen, p_prev, p_step, p_ineq, p_tag, p_arg]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases (fstWord (fstWord (sndWord (sndWord (sndWord (sndWord u))))) == [false]) <;>
      cases (fstWord (fstWord (sndWord (sndWord (sndWord (sndWord u))))) == [false, false]) <;>
      cases (fstWord (fstWord (sndWord (sndWord (sndWord (sndWord u))))) == [false, true]) <;>
      cases (fstWord (fstWord (sndWord (sndWord (sndWord (sndWord u))))) == [true]) <;>
      cases (fstWord (fstWord (sndWord (sndWord (sndWord (sndWord u))))) == [true, false]) <;>
      cases (fstWord (fstWord (sndWord (sndWord (sndWord (sndWord u))))) == [true, true]) <;> simp
  exact (core_andW (core_unpair_isSome_of p_step) hdisp).of_eq fun _ => rfl

private theorem encodePairList_inj {xs ys : List BWord}
    (h : encodePairList xs = encodePairList ys) : xs = ys := by
  have h1 := congrArg decodePairList h
  simpa [decodePairList_encode] using h1

private theorem ceilDiv_eq_iff {b q : Int} {d : Nat} (hd : 0 < d) :
    ceilDiv b d = q ↔ (d : Int) * (q - 1) < b ∧ b ≤ (d : Int) * q := by
  have hd_pos : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hdiv := Int.mul_ediv_add_emod (-b) (d : Int)
  have hmod0 : 0 ≤ (-b) % (d : Int) := Int.emod_nonneg (-b) (by omega)
  have hmod1 : (-b) % (d : Int) < (d : Int) := Int.emod_lt_of_pos (-b) hd_pos
  have hle_cd : b ≤ (d : Int) * ceilDiv b d := by
    dsimp only [ceilDiv]
    have h1 : (d : Int) * -((-b) / (d : Int)) = -((d : Int) * ((-b) / (d : Int))) := by
      rw [Int.mul_neg]
    rw [h1]; omega
  have hlt_cd : (d : Int) * (ceilDiv b d - 1) < b := by
    dsimp only [ceilDiv]
    have h1 : (d : Int) * (-((-b) / (d : Int)) - 1) =
        -((d : Int) * ((-b) / (d : Int))) - (d : Int) := by
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
    rw [h1]; omega
  constructor
  · rintro rfl; exact ⟨hlt_cd, hle_cd⟩
  · rintro ⟨hlt, hle⟩
    have hle1 : ceilDiv b d ≤ q := ceilDiv_le_of_le_mul hd hle
    have hlt1 : (d : Int) * (q - 1) < (d : Int) * ceilDiv b d := lt_of_lt_of_le hlt hle_cd
    have hq_lt : q - 1 < ceilDiv b d := by nlinarith
    omega

private theorem getRevWord_eq_getD {n : Nat} (prev : List (CPLineq n)) {idx : Nat}
    (hidx : idx < prev.length) :
    getRevWord (unary prev.length) (encodePairList ((prev.map encodeCPLineqW).reverse)) (unary idx) =
      encodeCPLineqW (prev.getD idx (.zero n)) := by
  have hmap_len : (prev.map encodeCPLineqW).length = prev.length := List.length_map _
  have hidx_map : idx < (prev.map encodeCPLineqW).length := by omega
  have h1 := getRevWord_eq (xs := prev.map encodeCPLineqW) (idx := idx) hidx_map
  rw [hmap_len] at h1
  rw [h1, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]

private theorem cplineq_ext {n : Nat} {l₁ l₂ : CPLineq n}
    (hc : ∀ v : Fin n, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂; congr 1; exact funext hc

private theorem finMap_getD_eq_encode {n : Nat} (f : Fin n → Int) {j : Nat} (hj : j < n) :
    (((List.finRange n).map fun v : Fin n => encodeIntB (f v)).getD j []) =
      encodeIntB (f ⟨j, hj⟩) := by
  have hj1 : j < ((List.finRange n).map fun v : Fin n => encodeIntB (f v)).length := by
    simp [hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some,
    List.getElem_map, List.getElem_finRange]
  rfl

private theorem checkAxVarStepW_sound {n : Nat} (isNeg : Bool) (cnf : CNF n) (prev : List (CPLineq n))
    (arg : BWord) (lOut : CPLineq n)
    (hbody : checkAxVarStepW isNeg (unary n) arg (encodeCPLineqW lOut) = true) :
    ∃ s : CPStep n, s.isValid cnf prev = true ∧ lOut = s.ineq prev := by
  dsimp only [checkAxVarStepW] at hbody
  simp only [Bool.and_eq_true, beq_iff_eq] at hbody
  rcases hbody with ⟨⟨hvu, hloop⟩, hrhs⟩
  obtain ⟨vIdx, hvlt, hv_eq⟩ := unaryLTW_iff.mp hvu
  obtain ⟨m, cs3, hum, hlen, hcs3, hpred⟩ := checkCoordLoopW_sound _ hloop
  have hmn : m = n := unary_inj hum.symm
  subst hmn
  have hcs_eq : cs3 = (List.finRange m).map fun v : Fin m => encodeIntB (lOut.coeffs v) := by
    rw [encodeCPLineqW, fstWord_pairWord] at hcs3
    exact (encodePairList_inj hcs3).symm
  have hcoord : ∀ v : Fin m,
      lOut.coeffs v = (if v == ⟨vIdx, hvlt⟩ then (if isNeg then (-1 : Int) else 1) else 0) := by
    intro v
    have hp := hpred cs3 cs3 (le_of_eq hlen.symm) (le_of_eq hlen.symm) hcs3 hcs3 v.val v.isLt
    rw [hcs_eq, finMap_getD_eq_encode _ v.isLt, Fin.eta, hv_eq, beq_iff_eq] at hp
    by_cases hve : v.val = vIdx
    · have hvf : v = ⟨vIdx, hvlt⟩ := Fin.ext hve
      have hvv : (v == ⟨vIdx, hvlt⟩) = true := beq_iff_eq.mpr hvf
      have hu : unary v.val = unary vIdx := congrArg unary hve
      rw [hvv]; simp only [↓reduceIte]
      simp only [hu, ↓reduceIte] at hp
      exact encodeIntB_inj hp
    · have hvf : (v == ⟨vIdx, hvlt⟩) = false := by simp [Fin.ext_iff, hve]
      have hu : unary v.val ≠ unary vIdx := fun h => hve (unary_inj h)
      rw [hvf]; simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hu, ↓reduceIte] at hp
      exact encodeIntB_inj hp
  have hrhs_eq : lOut.rhs = (if isNeg then (-1 : Int) else 0) := by
    rw [encodeCPLineqW, sndWord_pairWord] at hrhs
    exact encodeIntB_inj hrhs
  cases isNeg
  · exact ⟨.axiomNonneg ⟨vIdx, hvlt⟩, rfl, cplineq_ext hcoord hrhs_eq⟩
  · exact ⟨.axiomUpper ⟨vIdx, hvlt⟩, rfl, cplineq_ext hcoord hrhs_eq⟩

private theorem checkAxClauseStepW_sound {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (arg : BWord) (lOut : CPLineq n)
    (hbody : checkAxClauseStepW (unary n) (encodeCNFW cnf) arg (encodeCPLineqW lOut) = true) :
    ∃ s : CPStep n, s.isValid cnf prev = true ∧ lOut = s.ineq prev := by
  dsimp only [checkAxClauseStepW] at hbody
  simp only [Bool.and_eq_true, beq_iff_eq] at hbody
  rcases hbody with ⟨⟨hmem, hloop⟩, hrhs⟩
  rw [encodeCNFW, memPairListW_iff] at hmem
  simp only [List.mem_map] at hmem
  obtain ⟨c, hc_mem, hc_eq⟩ := hmem
  obtain ⟨m, cs3, hum, hlen, hcs3, hpred⟩ := checkCoordLoopW_sound _ hloop
  have hmn : m = n := unary_inj hum.symm
  subst hmn
  have hcs_eq : cs3 = (List.finRange m).map fun v : Fin m => encodeIntB (lOut.coeffs v) := by
    rw [encodeCPLineqW, fstWord_pairWord] at hcs3
    exact (encodePairList_inj hcs3).symm
  have hcoord : ∀ v : Fin m, lOut.coeffs v = (clauseToCPLineq c).coeffs v := by
    intro v
    have hp := hpred cs3 cs3 (le_of_eq hlen.symm) (le_of_eq hlen.symm) hcs3 hcs3 v.val v.isLt
    rw [hcs_eq, finMap_getD_eq_encode _ v.isLt, Fin.eta, beq_iff_eq, ← hc_eq, clauseCoeffW_eq] at hp
    exact encodeIntB_inj hp
  have hrhs_eq : lOut.rhs = (clauseToCPLineq c).rhs := by
    rw [encodeCPLineqW, sndWord_pairWord] at hrhs
    rw [← hc_eq, clauseRhsW_eq] at hrhs
    exact encodeIntB_inj hrhs
  exact ⟨.axiomClause c, decide_eq_true hc_mem, cplineq_ext hcoord hrhs_eq⟩

private theorem checkAddStepW_sound {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (arg : BWord) (lOut : CPLineq n)
    (hbody : checkAddStepW (unary n) (unary prev.length)
      (encodePairList ((prev.map encodeCPLineqW).reverse)) arg (encodeCPLineqW lOut) = true) :
    ∃ s : CPStep n, s.isValid cnf prev = true ∧ lOut = s.ineq prev := by
  dsimp only [checkAddStepW] at hbody
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hbody
  rcases hbody with ⟨_, hi_u, hj_u, hloop, hrhs⟩
  obtain ⟨i, hi, hi_eq⟩ := unaryLTW_iff.mp hi_u
  obtain ⟨j, hj, hj_eq⟩ := unaryLTW_iff.mp hj_u
  let l1 := prev.getD i (.zero n)
  let l2 := prev.getD j (.zero n)
  have hl1 : getRevWord (unary prev.length)
      (encodePairList ((prev.map encodeCPLineqW).reverse)) (fstWord arg) = encodeCPLineqW l1 := by
    rw [hi_eq]; exact getRevWord_eq_getD prev hi
  have hl2 : getRevWord (unary prev.length)
      (encodePairList ((prev.map encodeCPLineqW).reverse)) (sndWord arg) = encodeCPLineqW l2 := by
    rw [hj_eq]; exact getRevWord_eq_getD prev hj
  rw [hl1, hl2] at hloop hrhs
  obtain ⟨m, cs3, hum, hlen, hcs3, hpred⟩ := checkCoordLoopW_sound _ hloop
  have hmn : m = n := unary_inj hum.symm
  subst hmn
  have hcs_eq : cs3 = (List.finRange m).map fun v : Fin m => encodeIntB (lOut.coeffs v) := by
    rw [encodeCPLineqW, fstWord_pairWord] at hcs3
    exact (encodePairList_inj hcs3).symm
  let cs1 := (List.finRange m).map fun v : Fin m => encodeIntB (l1.coeffs v)
  let cs2 := (List.finRange m).map fun v : Fin m => encodeIntB (l2.coeffs v)
  have hcoord : ∀ v : Fin m, lOut.coeffs v = l1.coeffs v + l2.coeffs v := by
    intro v
    have hp := hpred cs1 cs2 (by simp [cs1]) (by simp [cs2])
      (by rw [encodeCPLineqW, fstWord_pairWord]) (by rw [encodeCPLineqW, fstWord_pairWord])
      v.val v.isLt
    rw [hcs_eq, finMap_getD_eq_encode _ v.isLt, finMap_getD_eq_encode _ v.isLt,
      finMap_getD_eq_encode _ v.isLt, Fin.eta, addIntB_eq, (encodeIntB_spec _).2,
      (encodeIntB_spec _).2, beq_iff_eq] at hp
    exact encodeIntB_inj hp
  have hrhs_eq : lOut.rhs = l1.rhs + l2.rhs := by
    rw [encodeCPLineqW, sndWord_pairWord, encodeCPLineqW, sndWord_pairWord,
      encodeCPLineqW, sndWord_pairWord] at hrhs
    rw [addIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2] at hrhs
    exact encodeIntB_inj hrhs
  exact ⟨.add i j, (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hi, decide_eq_true hj⟩,
    cplineq_ext hcoord hrhs_eq⟩

private theorem checkScaleStepW_sound {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (arg : BWord) (lOut : CPLineq n)
    (hbody : checkScaleStepW (unary n) (unary prev.length)
      (encodePairList ((prev.map encodeCPLineqW).reverse)) arg (encodeCPLineqW lOut) = true) :
    ∃ s : CPStep n, s.isValid cnf prev = true ∧ lOut = s.ineq prev := by
  dsimp only [checkScaleStepW] at hbody
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at hbody
  rcases hbody with ⟨_, _, hi_u, hloop, hrhs⟩
  obtain ⟨i, hi, hi_eq⟩ := unaryLTW_iff.mp hi_u
  let k := decodeNatB (fstWord arg)
  let l1 := prev.getD i (.zero n)
  have hl1 : getRevWord (unary prev.length)
      (encodePairList ((prev.map encodeCPLineqW).reverse)) (sndWord arg) = encodeCPLineqW l1 := by
    rw [hi_eq]; exact getRevWord_eq_getD prev hi
  rw [hl1] at hloop hrhs
  obtain ⟨m, cs3, hum, hlen, hcs3, hpred⟩ := checkCoordLoopW_sound _ hloop
  have hmn : m = n := unary_inj hum.symm
  subst hmn
  have hcs_eq : cs3 = (List.finRange m).map fun v : Fin m => encodeIntB (lOut.coeffs v) := by
    rw [encodeCPLineqW, fstWord_pairWord] at hcs3
    exact (encodePairList_inj hcs3).symm
  let cs1 := (List.finRange m).map fun v : Fin m => encodeIntB (l1.coeffs v)
  have hk_pos : mkIntB false (fstWord arg) = encodeIntB (k : Int) := by
    rw [mkIntB_spec]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  have hcoord : ∀ v : Fin m, lOut.coeffs v = (k : Int) * l1.coeffs v := by
    intro v
    have hp := hpred cs1 cs1 (by simp [cs1]) (by simp [cs1])
      (by rw [encodeCPLineqW, fstWord_pairWord]) (by rw [encodeCPLineqW, fstWord_pairWord])
      v.val v.isLt
    rw [hcs_eq, finMap_getD_eq_encode _ v.isLt, finMap_getD_eq_encode _ v.isLt, Fin.eta,
      hk_pos, mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2, beq_iff_eq] at hp
    exact encodeIntB_inj hp
  have hrhs_eq : lOut.rhs = (k : Int) * l1.rhs := by
    rw [encodeCPLineqW, sndWord_pairWord, encodeCPLineqW, sndWord_pairWord] at hrhs
    rw [hk_pos, mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2] at hrhs
    exact encodeIntB_inj hrhs
  exact ⟨.scale k i, decide_eq_true hi, cplineq_ext hcoord hrhs_eq⟩

private theorem checkDivStepW_sound {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (arg : BWord) (lOut : CPLineq n)
    (hbody : checkDivStepW (unary n) (unary prev.length)
      (encodePairList ((prev.map encodeCPLineqW).reverse)) arg (encodeCPLineqW lOut) = true) :
    ∃ s : CPStep n, s.isValid cnf prev = true ∧ lOut = s.ineq prev := by
  dsimp only [checkDivStepW] at hbody
  simp only [Bool.and_eq_true, and_assoc] at hbody
  rcases hbody with ⟨_, hd_can, hd_ne, hi_u, hloop, hlt, hle⟩
  obtain ⟨i, hi, hi_eq⟩ := unaryLTW_iff.mp hi_u
  let d := decodeNatB (fstWord arg)
  have hd_enc : encodeNatB d = fstWord arg := encodeNatB_decodeNatB hd_can
  have hd_pos : 0 < d := by
    cases hd0 : d with
    | zero =>
        have h0 : fstWord arg = [] := by rw [← hd_enc, hd0]; simp [encodeNatB]
        rw [h0] at hd_ne
        cases hd_ne
    | succ d' => omega
  let l1 := prev.getD i (.zero n)
  have hl1 : getRevWord (unary prev.length)
      (encodePairList ((prev.map encodeCPLineqW).reverse)) (sndWord arg) = encodeCPLineqW l1 := by
    rw [hi_eq]; exact getRevWord_eq_getD prev hi
  rw [hl1] at hloop hlt hle
  obtain ⟨m, cs3, hum, hlen, hcs3, hpred⟩ := checkCoordLoopW_sound _ hloop
  have hmn : m = n := unary_inj hum.symm
  subst hmn
  have hcs_eq : cs3 = (List.finRange m).map fun v : Fin m => encodeIntB (lOut.coeffs v) := by
    rw [encodeCPLineqW, fstWord_pairWord] at hcs3
    exact (encodePairList_inj hcs3).symm
  let cs1 := (List.finRange m).map fun v : Fin m => encodeIntB (l1.coeffs v)
  have hd_int : mkIntB false (fstWord arg) = encodeIntB (d : Int) := by
    rw [mkIntB_spec]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  have hmul_coord : ∀ v : Fin m, (d : Int) * lOut.coeffs v = l1.coeffs v := by
    intro v
    have hp := hpred cs1 cs1 (by simp [cs1]) (by simp [cs1])
      (by rw [encodeCPLineqW, fstWord_pairWord]) (by rw [encodeCPLineqW, fstWord_pairWord])
      v.val v.isLt
    rw [hcs_eq, finMap_getD_eq_encode _ v.isLt, finMap_getD_eq_encode _ v.isLt, Fin.eta,
      hd_int, mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2, beq_iff_eq] at hp
    exact encodeIntB_inj hp
  have hd_ne0 : (d : Int) ≠ 0 := by omega
  have hcoord : ∀ v : Fin m, lOut.coeffs v = l1.coeffs v / (d : Int) := fun v => by
    rw [← hmul_coord v, Int.mul_ediv_cancel_left _ hd_ne0]
  have hdiv_all : (List.finRange m).all (fun v => l1.coeffs v % (d : Int) == 0) = true := by
    rw [List.all_eq_true]
    intro v _
    rw [beq_iff_eq, ← hmul_coord v]
    exact Int.mul_emod_right _ _
  rw [encodeCPLineqW, sndWord_pairWord, encodeCPLineqW, sndWord_pairWord] at hlt hle
  rw [hd_int, subIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2,
    mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2] at hlt
  rw [hd_int, mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2] at hle
  rw [ltIntB_iff _ _ (encodeIntB_spec _).1 (encodeIntB_spec _).1,
    (encodeIntB_spec _).2, (encodeIntB_spec _).2] at hlt
  rw [leIntB_iff _ _ (encodeIntB_spec _).1 (encodeIntB_spec _).1,
    (encodeIntB_spec _).2, (encodeIntB_spec _).2] at hle
  have hrhs_eq : lOut.rhs = ceilDiv l1.rhs d := ((ceilDiv_eq_iff hd_pos).mpr ⟨hlt, hle⟩).symm
  exact ⟨.div d i, (Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr ⟨decide_eq_true hi, decide_eq_true hd_pos⟩, hdiv_all⟩,
    cplineq_ext hcoord hrhs_eq⟩

private theorem checkOneCPStepW_sound {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (stepW : BWord) (lOut : CPLineq n)
    (h : checkOneCPStepW (unary n) (encodeCNFW cnf) (unary prev.length)
      (encodePairList ((prev.map encodeCPLineqW).reverse)) stepW (encodeCPLineqW lOut) = true) :
    ∃ s : CPStep n, s.isValid cnf prev = true ∧ lOut = s.ineq prev := by
  dsimp only [checkOneCPStepW] at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨_, hbody⟩
  split_ifs at hbody
  · exact checkAxVarStepW_sound false cnf prev _ lOut hbody
  · exact checkAxVarStepW_sound true cnf prev _ lOut hbody
  · exact checkAxClauseStepW_sound cnf prev _ lOut hbody
  · exact checkAddStepW_sound cnf prev _ lOut hbody
  · exact checkScaleStepW_sound cnf prev _ lOut hbody
  · exact checkDivStepW_sound cnf prev _ lOut hbody

private theorem checkOneCPStepW_complete {n : Nat} (cnf : CNF n) (prev : List (CPLineq n))
    (s : CPStep n) (hs : s.isValid cnf prev = true) :
    checkOneCPStepW (unary n) (encodeCNFW cnf) (unary prev.length)
      (encodePairList ((prev.map encodeCPLineqW).reverse))
      (encodeCPStepW s) (encodeCPLineqW (s.ineq prev)) = true := by
  dsimp only [checkOneCPStepW]
  cases s with
  | axiomNonneg v =>
      simp only [encodeCPStepW, unpairWord_pairWord, Option.isSome_some, fstWord_pairWord,
        sndWord_pairWord, beq_self_eq_true, ↓reduceIte, Bool.true_and]
      dsimp only [checkAxVarStepW, CPStep.ineq, encodeCPLineqW]
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨unaryLTW_iff.mpr ⟨v.val, v.isLt, rfl⟩, ?_⟩, rfl⟩
      refine checkCoordLoopW_complete _ (unary v.val) (by simp) (by simp) (by simp) fun j hj => ?_
      rw [finMap_getD_eq_encode _ hj, beq_iff_eq]
      by_cases hjv : j = v.val
      · have hvf : (⟨j, hj⟩ : Fin n) = v := Fin.ext hjv
        have hu : unary j = unary v.val := congrArg unary hjv
        simp only [hvf, hu, Bool.false_eq_true, ↓reduceIte]
      · have hvf : (⟨j, hj⟩ : Fin n) ≠ v := by simp [Fin.ext_iff, hjv]
        have hu : unary j ≠ unary v.val := fun heq => hjv (unary_inj heq)
        simp only [hvf, hu, ↓reduceIte]
  | axiomUpper v =>
      simp only [encodeCPStepW, unpairWord_pairWord, Option.isSome_some, fstWord_pairWord,
        sndWord_pairWord, beq_iff_eq]
      have hne1 : ([false, false] : BWord) ≠ [false] := by decide
      simp only [hne1, ↓reduceIte, Bool.true_and]
      dsimp only [checkAxVarStepW, CPStep.ineq, encodeCPLineqW]
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨unaryLTW_iff.mpr ⟨v.val, v.isLt, rfl⟩, ?_⟩, rfl⟩
      refine checkCoordLoopW_complete _ (unary v.val) (by simp) (by simp) (by simp) fun j hj => ?_
      rw [finMap_getD_eq_encode _ hj, beq_iff_eq]
      by_cases hjv : j = v.val
      · have hvf : (⟨j, hj⟩ : Fin n) = v := Fin.ext hjv
        have hu : unary j = unary v.val := congrArg unary hjv
        simp only [hvf, hu, ↓reduceIte]
      · have hvf : (⟨j, hj⟩ : Fin n) ≠ v := by simp [Fin.ext_iff, hjv]
        have hu : unary j ≠ unary v.val := fun heq => hjv (unary_inj heq)
        simp only [hvf, hu, ↓reduceIte]
  | axiomClause c =>
      have hc : c ∈ cnf := decide_eq_true_iff.mp hs
      simp only [encodeCPStepW, unpairWord_pairWord, Option.isSome_some, fstWord_pairWord,
        sndWord_pairWord]
      have hne1 : ([false, true] == [false]) = false := by decide
      have hne2 : ([false, true] == [false, false]) = false := by decide
      have heq3 : ([false, true] == [false, true]) = true := by decide
      rw [hne1, hne2, heq3]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      dsimp only [checkAxClauseStepW, CPStep.ineq, encodeCPLineqW]
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨?_, ?_⟩, (clauseRhsW_eq c).symm⟩
      · rw [encodeCNFW, memPairListW_iff]
        exact List.mem_map.mpr ⟨c, hc, rfl⟩
      · refine checkCoordLoopW_complete _ (encodeClauseW c) (by simp) (by simp) (by simp) fun j hj => ?_
        have hcc := clauseCoeffW_eq c ⟨j, hj⟩
        dsimp only at hcc
        rw [finMap_getD_eq_encode _ hj, hcc, beq_self_eq_true]
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨hi, hj⟩
      simp only [encodeCPStepW, unpairWord_pairWord, Option.isSome_some, fstWord_pairWord,
        sndWord_pairWord]
      have hne1 : ([true] == [false]) = false := by decide
      have hne2 : ([true] == [false, false]) = false := by decide
      have hne3 : ([true] == [false, true]) = false := by decide
      have heq4 : ([true] == [true]) = true := by decide
      rw [hne1, hne2, hne3, heq4]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      dsimp only [checkAddStepW, CPStep.ineq]
      rw [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
        getRevWord_eq_getD _ hi, getRevWord_eq_getD _ hj, encodeCPLineqW, encodeCPLineqW,
        encodeCPLineqW, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        fstWord_pairWord, sndWord_pairWord]
      simp only [Bool.true_and, Bool.and_eq_true, and_assoc, beq_iff_eq]
      refine ⟨unaryLTW_iff.mpr ⟨i, hi, rfl⟩, unaryLTW_iff.mpr ⟨j, hj, rfl⟩, ?_, ?_⟩
      · refine checkCoordLoopW_complete _ [] (by simp) (by simp) (by simp) fun q hq => ?_
        simp only [finMap_getD_eq_encode _ hq, addIntB_eq, (encodeIntB_spec _).2,
          CPLineq.add, beq_self_eq_true]
      · rw [addIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2]
        rfl
  | scale k i =>
      have hi : i < prev.length := decide_eq_true_iff.mp hs
      simp only [encodeCPStepW, unpairWord_pairWord, Option.isSome_some, fstWord_pairWord,
        sndWord_pairWord]
      have hne1 : ([true, false] == [false]) = false := by decide
      have hne2 : ([true, false] == [false, false]) = false := by decide
      have hne3 : ([true, false] == [false, true]) = false := by decide
      have hne4 : ([true, false] == [true]) = false := by decide
      have heq5 : ([true, false] == [true, false]) = true := by decide
      rw [hne1, hne2, hne3, hne4, heq5]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      dsimp only [checkScaleStepW, CPStep.ineq]
      rw [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
        isCanonNatB_encodeNatB, getRevWord_eq_getD _ hi, encodeCPLineqW, encodeCPLineqW,
        fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq]
      have hk_pos : mkIntB false (encodeNatB k) = encodeIntB (k : Int) := by
        rw [mkIntB_spec, decodeNatB_encodeNatB]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨unaryLTW_iff.mpr ⟨i, hi, rfl⟩, ?_, ?_⟩
      · refine checkCoordLoopW_complete _ (encodeNatB k) (by simp) (by simp)
          (by simp) fun q hq => ?_
        simp only [finMap_getD_eq_encode _ hq, hk_pos, mulIntB_eq, (encodeIntB_spec _).2,
          CPLineq.scale, beq_self_eq_true]
      · rw [hk_pos, mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2]
        rfl
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      rcases hs with ⟨⟨hi, hd⟩, hdiv⟩
      simp only [encodeCPStepW, unpairWord_pairWord, Option.isSome_some, fstWord_pairWord,
        sndWord_pairWord]
      have hne1 : ([true, true] == [false]) = false := by decide
      have hne2 : ([true, true] == [false, false]) = false := by decide
      have hne3 : ([true, true] == [false, true]) = false := by decide
      have hne4 : ([true, true] == [true]) = false := by decide
      have hne5 : ([true, true] == [true, false]) = false := by decide
      have heq6 : ([true, true] == [true, true]) = true := by decide
      rw [hne1, hne2, hne3, hne4, hne5, heq6]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      dsimp only [checkDivStepW, CPStep.ineq]
      have hd_ne : (!(encodeNatB d).isEmpty) = true := by
        cases d with
        | zero => omega
        | succ d' =>
            have hnz : decodeNatB (encodeNatB (d' + 1)) = d' + 1 := decodeNatB_encodeNatB _
            cases he : encodeNatB (d' + 1) with
            | nil => rw [he, decodeNatB_nil] at hnz; omega
            | cons _ _ => rfl
      rw [unpairWord_pairWord, Option.isSome_some, fstWord_pairWord, sndWord_pairWord,
        isCanonNatB_encodeNatB, hd_ne, getRevWord_eq_getD _ hi, encodeCPLineqW, encodeCPLineqW,
        fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
      simp only [Bool.true_and, Bool.and_eq_true, and_assoc]
      have hd_pos : mkIntB false (encodeNatB d) = encodeIntB (d : Int) := by
        rw [mkIntB_spec, decodeNatB_encodeNatB]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hceil : (d : Int) * (ceilDiv (prev.getD i (.zero n)).rhs d - 1) <
          (prev.getD i (.zero n)).rhs ∧
          (prev.getD i (.zero n)).rhs ≤ (d : Int) * ceilDiv (prev.getD i (.zero n)).rhs d :=
        (ceilDiv_eq_iff hd).mp rfl
      refine ⟨unaryLTW_iff.mpr ⟨i, hi, rfl⟩, ?_, ?_, ?_⟩
      · refine checkCoordLoopW_complete _ (encodeNatB d) (by simp) (by simp)
          (by simp) fun q hq => ?_
        simp only [finMap_getD_eq_encode _ hq, hd_pos, mulIntB_eq, (encodeIntB_spec _).2,
          CPLineq.div, beq_iff_eq]
        have hrem := hdiv ⟨q, hq⟩ (List.mem_finRange _)
        have hdm := Int.mul_ediv_add_emod ((prev.getD i (.zero n)).coeffs ⟨q, hq⟩) (d : Int)
        have hmul : (d : Int) * ((prev.getD i (.zero n)).coeffs ⟨q, hq⟩ / (d : Int)) =
            (prev.getD i (.zero n)).coeffs ⟨q, hq⟩ := by omega
        rw [hmul]
      · rw [hd_pos, subIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2,
          mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2]
        rw [ltIntB_iff _ _ (encodeIntB_spec _).1 (encodeIntB_spec _).1,
          (encodeIntB_spec _).2, (encodeIntB_spec _).2]
        exact hceil.1
      · rw [hd_pos, mulIntB_eq, (encodeIntB_spec _).2, (encodeIntB_spec _).2]
        rw [leIntB_iff _ _ (encodeIntB_spec _).1 (encodeIntB_spec _).1,
          (encodeIntB_spec _).2, (encodeIntB_spec _).2]
        exact hceil.2

/-- Computable contradiction checker testing whether encoded `lW = encodeCPLineqW l` satisfies
`0 ≥ rhs` with `rhs ≥ 1`. -/
def checkContradictionW (nW lW : BWord) : Bool :=
  checkCoordLoopW (fun _ _ _ _ c3 => c3 == encodeIntB 0) [] nW (fstWord lW) (fstWord lW) (fstWord lW) &&
    leIntB (encodeIntB 1) (sndWord lW)

private theorem checkContradictionW_iff {n : Nat} (l : CPLineq n) :
    checkContradictionW (unary n) (encodeCPLineqW l) = true ↔ l.isContradiction = true := by
  dsimp only [checkContradictionW, encodeCPLineqW, CPLineq.isContradiction]
  simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  rw [leIntB_iff _ _ (encodeIntB_spec _).1 (encodeIntB_spec _).1,
    (encodeIntB_spec _).2, (encodeIntB_spec _).2]
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨m, cs3, hum, hlen, hcs3, hpred⟩ := checkCoordLoopW_sound _ hc
    have hmn : m = n := unary_inj hum.symm
    subst hmn
    have hcs_eq : cs3 = (List.finRange m).map fun v : Fin m => encodeIntB (l.coeffs v) :=
      (encodePairList_inj hcs3).symm
    refine ⟨fun v _ => ?_, hr⟩
    have hp := hpred cs3 cs3 (le_of_eq hlen.symm) (le_of_eq hlen.symm) hcs3 hcs3 v.val v.isLt
    rw [hcs_eq, finMap_getD_eq_encode _ v.isLt, Fin.eta, beq_iff_eq] at hp
    exact encodeIntB_inj hp
  · rintro ⟨hc, hr⟩
    refine ⟨checkCoordLoopW_complete _ [] (by simp) (by simp) (by simp) fun j hj => ?_, hr⟩
    rw [finMap_getD_eq_encode _ hj, hc ⟨j, hj⟩ (List.mem_finRange _), beq_self_eq_true]

private theorem core_checkContradictionW :
    CorePolyTimeFn (fun q => [checkContradictionW (fstWord q) (sndWord q)]) := by
  let pred : BWord → BWord → BWord → BWord → BWord → Bool := fun _ _ _ _ c3 => c3 == encodeIntB 0
  have hpred : CorePolyTimeFn (fun q =>
      [pred (fstWord q) (fstWord (sndWord q)) (fstWord (sndWord (sndWord q)))
        (fstWord (sndWord (sndWord (sndWord q)))) (sndWord (sndWord (sndWord (sndWord q))))]) :=
    core_eq (core_snd_of (core_snd_of (core_snd_of (core_snd_of core_id))))
      (core_const (encodeIntB 0))
  have hloop := core_checkCoordLoopW_of (pred := pred) hpred (core_const []) core_fst
    (core_fst_of core_snd) (core_fst_of core_snd) (core_fst_of core_snd)
  have hrhs := core_leIntB_of (core_const (encodeIntB 1)) (core_snd_of core_snd)
  exact (core_andW hloop hrhs).of_eq fun _ => rfl

private def cpStepsLoopStep (nW cnfW acc : BWord) : BWord :=
  let st := fstWord acc
  let ok := fstWord st
  let last := sndWord st
  let rems := sndWord acc
  let rem := fstWord rems
  let prev := sndWord rems
  let plen := fstWord prev
  let prevRev := sndWord prev
  if rem.isEmpty then acc
  else if (ok == [true]) && (unpairWord rem).isSome then
    let item := fstWord rem
    let rest := sndWord rem
    let ok' :=
      (unpairWord item).isSome &&
      checkRawCPLineqW nW (sndWord item) &&
      checkOneCPStepW nW cnfW plen prevRev (fstWord item) (sndWord item)
    pairWord (pairWord [ok'] (sndWord item))
      (pairWord rest (pairWord (true :: plen) (pairWord (sndWord item) prevRev)))
  else
    pairWord (pairWord [false] last) (pairWord [] (pairWord plen prevRev))

/-- Computable trace checker verifying a sequence of encoded `(step_t, ineq_t)` pairs starting
from `cnf` and ending in a contradiction `0 ≥ rhs` (`rhs ≥ 1`). -/
def checkCPStepsRawClean (nW cnfW traceW : BWord) : Bool :=
  let init := pairWord (pairWord [true] []) (pairWord traceW (pairWord [false] []))
  let res := traceW.foldl (fun acc _ => cpStepsLoopStep nW cnfW acc) init
  let st := fstWord res
  let remEnd := fstWord (sndWord res)
  !traceW.isEmpty && (fstWord st == [true]) && remEnd.isEmpty && checkContradictionW nW (sndWord st)

private theorem cpStepsLoopStep_false_foldl (bits : BWord) (nW cnfW last plen prevRev : BWord) :
    bits.foldl (fun acc _ => cpStepsLoopStep nW cnfW acc)
      (pairWord (pairWord [false] last) (pairWord [] (pairWord plen prevRev))) =
      pairWord (pairWord [false] last) (pairWord [] (pairWord plen prevRev)) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons]
      have hstep : cpStepsLoopStep nW cnfW
          (pairWord (pairWord [false] last) (pairWord [] (pairWord plen prevRev))) =
          pairWord (pairWord [false] last) (pairWord [] (pairWord plen prevRev)) := by
        dsimp only [cpStepsLoopStep]
        simp [fstWord_pairWord, sndWord_pairWord]
      rw [hstep]
      exact ih

private theorem cpStepsLoopStep_ok_false_foldl (bits nW cnfW last rem plen prevRev : BWord) :
    fstWord (fstWord (bits.foldl (fun acc _ => cpStepsLoopStep nW cnfW acc)
      (pairWord (pairWord [false] last) (pairWord rem (pairWord plen prevRev))))) = [false] := by
  induction bits generalizing last rem plen prevRev with
  | nil => simp [fstWord_pairWord]
  | cons b bs ih =>
      simp only [List.foldl_cons]
      by_cases hrem : rem.isEmpty = true
      · have hstep : cpStepsLoopStep nW cnfW
            (pairWord (pairWord [false] last) (pairWord rem (pairWord plen prevRev))) =
            pairWord (pairWord [false] last) (pairWord rem (pairWord plen prevRev)) := by
          dsimp only [cpStepsLoopStep]; simp [fstWord_pairWord, sndWord_pairWord, hrem]
        rw [hstep]
        exact ih _ _ _ _
      · have hrem_f : rem.isEmpty = false := Bool.eq_false_iff.mpr hrem
        have hstep : cpStepsLoopStep nW cnfW
            (pairWord (pairWord [false] last) (pairWord rem (pairWord plen prevRev))) =
            pairWord (pairWord [false] last) (pairWord [] (pairWord plen prevRev)) := by
          dsimp only [cpStepsLoopStep]
          simp [fstWord_pairWord, sndWord_pairWord, hrem_f]
        rw [hstep, cpStepsLoopStep_false_foldl, fstWord_pairWord, fstWord_pairWord]

private theorem cpStepsLoopStep_nil_foldl (bits : BWord) (nW cnfW ok last plen prevRev : BWord) :
    bits.foldl (fun acc _ => cpStepsLoopStep nW cnfW acc)
      (pairWord (pairWord ok last) (pairWord [] (pairWord plen prevRev))) =
      pairWord (pairWord ok last) (pairWord [] (pairWord plen prevRev)) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons]
      have hstep : cpStepsLoopStep nW cnfW
          (pairWord (pairWord ok last) (pairWord [] (pairWord plen prevRev))) =
          pairWord (pairWord ok last) (pairWord [] (pairWord plen prevRev)) := by
        dsimp only [cpStepsLoopStep]
        simp [fstWord_pairWord, sndWord_pairWord]
      rw [hstep]
      exact ih

private theorem core_checkCPStepsRawClean :
    CorePolyTimeFn (fun q =>
      [checkCPStepsRawClean (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))]) := by
  let p_n0 := core_fst
  let p_cnf0 := core_fst_of core_snd
  let p_trace0 := core_snd_of core_snd
  let step : Bool → BWord → BWord → BWord :=
    fun _ acc q => cpStepsLoopStep (fstWord q) (fstWord (sndWord q)) acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let p_acc := core_fst_of core_snd
    let p_nc := core_snd_of core_snd
    let p_n := core_fst_of p_nc
    let p_cnf := core_fst_of (core_snd_of p_nc)
    let p_st := core_fst_of p_acc
    let p_ok := core_fst_of p_st
    let p_last := core_snd_of p_st
    let p_rems := core_snd_of p_acc
    let p_rem := core_fst_of p_rems
    let p_prev := core_snd_of p_rems
    let p_plen := core_fst_of p_prev
    let p_prevRev := core_snd_of p_prev
    let p_item := core_fst_of p_rem
    let p_rest := core_snd_of p_rem
    have hraw := core_comp core_checkRawCPLineqW (core_pair p_n (core_snd_of p_item))
    have hone := core_comp core_checkOneCPStepW
      (core_pair p_n (core_pair p_cnf (core_pair p_plen
        (core_pair p_prevRev (core_pair (core_fst_of p_item) (core_snd_of p_item))))))
    let p_ok' := core_andW (core_andW (core_unpair_isSome_of p_item) hraw) hone
    let branchT := core_pair (core_pair p_ok' (core_snd_of p_item))
      (core_pair p_rest (core_pair (core_consBit_of p_plen true)
        (core_pair (core_snd_of p_item) p_prevRev)))
    let branchF := core_pair (core_pair (core_const [false]) p_last)
      (core_pair (core_const []) (core_pair p_plen p_prevRev))
    let p_cond := core_andW (core_eq p_ok (core_const [true])) (core_unpair_isSome_of p_rem)
    exact (core_ite (core_isNil_of p_rem) p_acc (core_ite p_cond branchT branchF)).of_eq fun p => by
      dsimp only [step, cpStepsLoopStep, p_acc, p_nc, p_n, p_cnf, p_st, p_ok, p_last,
        p_rems, p_rem, p_prev, p_plen, p_prevRev, p_item, p_rest, p_ok', p_cond, branchT, branchF]
      simp only [List.head?_cons, fstWord_pairWord, sndWord_pairWord]
      by_cases h1 : (fstWord (sndWord (fstWord (sndWord p)))).isEmpty = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (fstWord (fstWord (fstWord (sndWord p))) == [true]) = true <;>
          by_cases h3 : (unpairWord (fstWord (sndWord (fstWord (sndWord p))))).isSome = true <;>
          simp [h2, h3]
  let u_init : BWord → BWord := fun q =>
    pairWord (pairWord [true] []) (pairWord (sndWord (sndWord q)) (pairWord [false] []))
  have hinit : CorePolyTimeFn u_init :=
    core_pair (core_pair (core_const [true]) (core_const []))
      (core_pair p_trace0 (core_pair (core_const [false]) (core_const [])))
  have hloop := core_loopBits_bounded p_trace0 hinit hstep
    (fun q acc => ∃ ok last rem plen prevRev,
      acc = pairWord (pairWord [ok] last) (pairWord rem (pairWord plen prevRev)) ∧
      rem.length + plen.length ≤ (sndWord (sndWord q)).length + 1 ∧
      rem.length + prevRev.length ≤ (sndWord (sndWord q)).length ∧
      last.length ≤ (sndWord (sndWord q)).length)
    32 1
    (fun q => ⟨true, [], sndWord (sndWord q), [false], [], rfl, by simp, by simp, Nat.zero_le _⟩)
    (fun q _ acc ⟨ok, last, rem, plen, prevRev, ha, hsum1, hsum2, hlast⟩ => by
      subst ha
      have hbd : (pairWord (pairWord [ok] last)
          (pairWord rem (pairWord plen prevRev))).length ≤ 32 * (q.length + 1) ^ 1 := by
        have htr : (sndWord (sndWord q)).length ≤ q.length :=
          le_trans (sndWord_length_le _) (sndWord_length_le _)
        simp only [pairWord_length, List.length_singleton, pow_one]
        omega
      refine ⟨hbd, ?_⟩
      dsimp only [step, cpStepsLoopStep]
      simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with h1 h2
      · exact ⟨ok, last, rem, plen, prevRev, rfl, hsum1, hsum2, hlast⟩
      · have hu_rem : (unpairWord rem).isSome = true := (Bool.and_eq_true _ _ |>.mp h2).2
        have hrem_pw : rem = pairWord (fstWord rem) (sndWord rem) := pairWord_of_unpair_isSome hu_rem
        have hlen_rem : rem.length = 2 * (fstWord rem).length + (sndWord rem).length + 1 := by
          conv_lhs => rw [hrem_pw, pairWord_length]
        have hsnd_le : (sndWord (fstWord rem)).length ≤ (fstWord rem).length := sndWord_length_le _
        have hlast' : (sndWord (fstWord rem)).length ≤ (sndWord (sndWord q)).length := by omega
        have hsum1' : (sndWord rem).length + (true :: plen).length ≤
            (sndWord (sndWord q)).length + 1 := by
          simp only [List.length_cons]
          omega
        have hsum2' : (sndWord rem).length + (pairWord (sndWord (fstWord rem)) prevRev).length ≤
            (sndWord (sndWord q)).length := by
          simp only [pairWord_length]
          omega
        exact ⟨_, sndWord (fstWord rem), sndWord rem, true :: plen,
          pairWord (sndWord (fstWord rem)) prevRev, rfl, hsum1', hsum2', hlast'⟩
      · exact ⟨false, last, [], plen, prevRev, rfl, by simp; omega, by simp; omega, hlast⟩)
  let hres := hloop
  have h1 := core_notW (core_isNil_of p_trace0)
  have h2 := core_eq (core_fst_of (core_fst_of hres)) (core_const [true])
  have h3 := core_isNil_of (core_fst_of (core_snd_of hres))
  have h4 := core_comp core_checkContradictionW (core_pair p_n0 (core_snd_of (core_fst_of hres)))
  exact (core_andW (core_andW (core_andW h1 h2) h3) h4).of_eq fun q => by
    dsimp only [checkCPStepsRawClean, hres, p_n0, p_cnf0, p_trace0, step, u_init]
    simp [fstWord_pairWord, sndWord_pairWord]

private theorem checkCPStepsRawClean_sound_aux {n : Nat} (cnf : CNF n) :
    ∀ (bits : BWord) (prev : List (CPLineq n)) (lastW rem : BWord),
      rem.length ≤ bits.length →
      (fstWord (fstWord (bits.foldl (fun acc _ => cpStepsLoopStep (unary n) (encodeCNFW cnf) acc)
        (pairWord (pairWord [true] lastW)
          (pairWord rem (pairWord (unary prev.length)
            (encodePairList ((prev.map encodeCPLineqW).reverse))))))) == [true]) = true →
      (fstWord (sndWord (bits.foldl (fun acc _ => cpStepsLoopStep (unary n) (encodeCNFW cnf) acc)
        (pairWord (pairWord [true] lastW)
          (pairWord rem (pairWord (unary prev.length)
            (encodePairList ((prev.map encodeCPLineqW).reverse)))))))).isEmpty = true →
      ∃ (ss : List (CPStep n)) (lastOut : BWord),
        cpStepsValid cnf prev ss = true ∧
        ss.length ≤ bits.length ∧
        fstWord (sndWord (bits.foldl (fun acc _ => cpStepsLoopStep (unary n) (encodeCNFW cnf) acc)
          (pairWord (pairWord [true] lastW)
            (pairWord rem (pairWord (unary prev.length)
              (encodePairList ((prev.map encodeCPLineqW).reverse))))))) = [] ∧
        sndWord (fstWord (bits.foldl (fun acc _ => cpStepsLoopStep (unary n) (encodeCNFW cnf) acc)
          (pairWord (pairWord [true] lastW)
            (pairWord rem (pairWord (unary prev.length)
              (encodePairList ((prev.map encodeCPLineqW).reverse))))))) = lastOut ∧
        (ss = [] → rem = [] ∧ lastOut = lastW) ∧
        (ss ≠ [] → lastOut = encodeCPLineqW ((cpRun prev ss).getD (prev.length + ss.length - 1) (.zero n))) := by
  intro bits
  induction bits with
  | nil =>
      intro prev lastW rem hlen _ _
      simp only [List.length_nil] at hlen
      have hrem : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hrem
      exact ⟨[], lastW, rfl, le_refl _,
        by simp [fstWord_pairWord, sndWord_pairWord],
        by simp [fstWord_pairWord, sndWord_pairWord],
        (fun _ => ⟨rfl, rfl⟩), (fun h => False.elim (h rfl))⟩
  | cons b bs ih =>
      intro prev lastW rem hlen hok hremEnd
      by_cases hnil : rem.isEmpty = true
      · have hrem : rem = [] := List.isEmpty_iff.mp hnil
        subst hrem
        have hstep0 : cpStepsLoopStep (unary n) (encodeCNFW cnf)
            (pairWord (pairWord [true] lastW) (pairWord [] (pairWord (unary prev.length)
              (encodePairList (List.map encodeCPLineqW prev).reverse)))) =
            pairWord (pairWord [true] lastW) (pairWord [] (pairWord (unary prev.length)
              (encodePairList (List.map encodeCPLineqW prev).reverse))) := by
          dsimp only [cpStepsLoopStep]; simp [fstWord_pairWord, sndWord_pairWord]
        rw [List.foldl_cons, hstep0, cpStepsLoopStep_nil_foldl] at hok hremEnd ⊢
        exact ⟨[], lastW, rfl, Nat.zero_le _,
          by simp [fstWord_pairWord, sndWord_pairWord],
          by simp [fstWord_pairWord, sndWord_pairWord],
          (fun _ => ⟨rfl, rfl⟩), (fun h => False.elim (h rfl))⟩
      · have hnil_f : rem.isEmpty = false := Bool.eq_false_iff.mpr hnil
        cases hu_rem : (unpairWord rem).isSome with
        | false =>
            have hstepF : cpStepsLoopStep (unary n) (encodeCNFW cnf)
                (pairWord (pairWord [true] lastW) (pairWord rem (pairWord (unary prev.length)
                  (encodePairList (List.map encodeCPLineqW prev).reverse)))) =
                pairWord (pairWord [false] lastW) (pairWord [] (pairWord (unary prev.length)
                  (encodePairList (List.map encodeCPLineqW prev).reverse))) := by
              dsimp only [cpStepsLoopStep]
              simp [fstWord_pairWord, sndWord_pairWord, hnil_f, hu_rem]
            rw [List.foldl_cons, hstepF, cpStepsLoopStep_false_foldl] at hok
            simp [fstWord_pairWord] at hok
        | true =>
            cases hcond : ((unpairWord (fstWord rem)).isSome &&
                checkRawCPLineqW (unary n) (sndWord (fstWord rem)) &&
                checkOneCPStepW (unary n) (encodeCNFW cnf) (unary prev.length)
                  (encodePairList ((prev.map encodeCPLineqW).reverse))
                  (fstWord (fstWord rem)) (sndWord (fstWord rem))) with
            | false =>
                have hstepF : cpStepsLoopStep (unary n) (encodeCNFW cnf)
                    (pairWord (pairWord [true] lastW) (pairWord rem (pairWord (unary prev.length)
                      (encodePairList (List.map encodeCPLineqW prev).reverse)))) =
                    pairWord (pairWord [false] (sndWord (fstWord rem)))
                      (pairWord (sndWord rem) (pairWord (true :: unary prev.length)
                        (pairWord (sndWord (fstWord rem))
                          (encodePairList (List.map encodeCPLineqW prev).reverse)))) := by
                  dsimp only [cpStepsLoopStep]
                  simp [fstWord_pairWord, sndWord_pairWord, hnil_f, hu_rem, hcond]
                rw [List.foldl_cons, hstepF, cpStepsLoopStep_ok_false_foldl] at hok
                cases hok
            | true =>
                have hstepT : cpStepsLoopStep (unary n) (encodeCNFW cnf)
                    (pairWord (pairWord [true] lastW) (pairWord rem (pairWord (unary prev.length)
                      (encodePairList (List.map encodeCPLineqW prev).reverse)))) =
                    pairWord (pairWord [true] (sndWord (fstWord rem)))
                      (pairWord (sndWord rem) (pairWord (true :: unary prev.length)
                        (pairWord (sndWord (fstWord rem))
                          (encodePairList (List.map encodeCPLineqW prev).reverse)))) := by
                  dsimp only [cpStepsLoopStep]
                  simp [fstWord_pairWord, sndWord_pairWord, hnil_f, hu_rem, hcond]
                simp only [Bool.and_eq_true, and_assoc] at hcond
                rcases hcond with ⟨_, hraw, hstep⟩
                obtain ⟨lOut, hlOut_eq⟩ := checkRawCPLineqW_iff.mp hraw
                rw [hlOut_eq] at hstep
                obtain ⟨s, hs_valid, hs_ineq⟩ := checkOneCPStepW_sound cnf prev _ lOut hstep
                have hrem_pw : rem = pairWord (fstWord rem) (sndWord rem) :=
                  pairWord_of_unpair_isSome hu_rem
                have hsnd_len : (sndWord rem).length ≤ bs.length := by
                  have h1 : rem.length = 2 * (fstWord rem).length + (sndWord rem).length + 1 := by
                    conv_lhs => rw [hrem_pw, pairWord_length]
                  simp only [List.length_cons] at hlen
                  omega
                have hlen_next : true :: unary prev.length = unary (prev ++ [s.ineq prev]).length := by
                  simp [unary, List.replicate_succ, List.length_append]
                have hrev_next : pairWord (sndWord (fstWord rem))
                    (encodePairList ((prev.map encodeCPLineqW).reverse)) =
                    encodePairList (((prev ++ [s.ineq prev]).map encodeCPLineqW).reverse) := by
                  rw [hlOut_eq, hs_ineq, List.map_append, List.map_singleton, List.reverse_append,
                    List.reverse_singleton, List.singleton_append]
                  rfl
                rw [hlen_next, hrev_next] at hstepT
                rw [List.foldl_cons, hstepT] at hok hremEnd ⊢
                obtain ⟨ss_rest, lastOut, hvalid_rest, hlen_rest, hrem_end, hlast_end, hnil_rest, hcons_rest⟩ :=
                  ih (prev ++ [s.ineq prev]) (sndWord (fstWord rem)) (sndWord rem) hsnd_len hok hremEnd
                refine ⟨s :: ss_rest, lastOut,
                  (Bool.and_eq_true _ _).mpr ⟨hs_valid, hvalid_rest⟩,
                  (by simp only [List.length_cons]; omega),
                  hrem_end, hlast_end, (fun h => by cases h), fun _ => ?_⟩
                cases ss_rest with
                | nil =>
                    have h_last := (hnil_rest rfl).2
                    rw [h_last, hlOut_eq, hs_ineq]
                    have hidx_eq : prev.length + [s].length - 1 = prev.length := by simp
                    rw [hidx_eq]
                    simp [cpRun]
                | cons s' ss' =>
                    have h_ne : s' :: ss' ≠ [] := by simp
                    have h_last := hcons_rest h_ne
                    have hidx_eq : (prev ++ [s.ineq prev]).length + (s' :: ss').length - 1 =
                        prev.length + (s :: s' :: ss').length - 1 := by
                      simp [List.length_append]; omega
                    rw [h_last, hidx_eq]
                    simp only [cpRun]

private theorem checkCPStepsRawClean_sound {n : Nat} (cnf : CNF n) (traceW : BWord)
    (h : checkCPStepsRawClean (unary n) (encodeCNFW cnf) traceW = true) :
    ∃ π : CPProof cnf, π.size ≤ traceW.length := by
  dsimp only [checkCPStepsRawClean] at h
  simp only [Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨hne, hok, hremEnd, hcon⟩
  have hinit_eq :
      pairWord (pairWord [true] []) (pairWord traceW (pairWord [false] [])) =
      pairWord (pairWord [true] [])
        (pairWord traceW (pairWord (unary ([] : List (CPLineq n)).length)
          (encodePairList ((([] : List (CPLineq n)).map encodeCPLineqW).reverse)))) := rfl
  rw [hinit_eq] at hok hremEnd hcon
  obtain ⟨ss, lastOut, hvalid, hsz, _, hlast, hnil_ss, hcons_ss⟩ :=
    checkCPStepsRawClean_sound_aux cnf traceW [] [] traceW (le_refl _) hok hremEnd
  have hss_ne : ss ≠ [] := by
    intro h0
    have htr0 := (hnil_ss h0).1
    rw [htr0] at hne
    cases hne
  have hlast_eq : lastOut = encodeCPLineqW ((cpRun [] ss).getD (ss.length - 1) (.zero n)) := by
    simpa using hcons_ss hss_ne
  rw [hlast, hlast_eq] at hcon
  exact ⟨⟨ss, hvalid, hss_ne, (checkContradictionW_iff _).mp hcon⟩, hsz⟩

/-- Encode a `CPStep` list alongside its running `CPLineq` trace for `checkCPStepsRawClean`. -/
def encodeCPTraceW {n : Nat} : List (CPLineq n) → List (CPStep n) → List BWord
  | _, [] => []
  | prev, s :: ss =>
      pairWord (encodeCPStepW s) (encodeCPLineqW (s.ineq prev)) ::
        encodeCPTraceW (prev ++ [s.ineq prev]) ss

private theorem checkCPStepsRawClean_complete_aux {n : Nat} (cnf : CNF n) :
    ∀ (bits : BWord) (prev : List (CPLineq n)) (ss : List (CPStep n)) (lastW : BWord),
      cpStepsValid cnf prev ss = true →
      (encodePairList (encodeCPTraceW prev ss)).length ≤ bits.length →
      bits.foldl (fun acc _ => cpStepsLoopStep (unary n) (encodeCNFW cnf) acc)
        (pairWord (pairWord [true] lastW)
          (pairWord (encodePairList (encodeCPTraceW prev ss)) (pairWord (unary prev.length)
            (encodePairList ((prev.map encodeCPLineqW).reverse))))) =
      pairWord
        (pairWord [true]
          (if ss = [] then lastW
           else encodeCPLineqW ((cpRun prev ss).getD (prev.length + ss.length - 1) (.zero n))))
        (pairWord [] (pairWord (unary (prev.length + ss.length))
          (encodePairList (((cpRun prev ss).map encodeCPLineqW).reverse)))) := by
  intro bits
  induction bits with
  | nil =>
      intro prev ss lastW _ hlen
      cases ss with
      | nil =>
          simp only [List.foldl_nil, encodeCPTraceW, encodePairList, ↓reduceIte, cpRun,
            List.length_nil, Nat.add_zero]
      | cons s ss' =>
          simp only [encodeCPTraceW, encodePairList, pairWord_length, List.length_nil] at hlen
          omega
  | cons b bs ih =>
      intro prev ss lastW hv hlen
      cases ss with
      | nil =>
          rw [encodeCPTraceW, encodePairList, cpStepsLoopStep_nil_foldl]
          simp [cpRun]
      | cons s ss' =>
          simp only [cpStepsValid, Bool.and_eq_true] at hv
          rcases hv with ⟨hs, hvs⟩
          let item := pairWord (encodeCPStepW s) (encodeCPLineqW (s.ineq prev))
          let rest := encodePairList (encodeCPTraceW (prev ++ [s.ineq prev]) ss')
          have hrem_eq : encodePairList (encodeCPTraceW prev (s :: ss')) = pairWord item rest := rfl
          have hrem_ne : (pairWord item rest).isEmpty = false := by
            cases hp : pairWord item rest with
            | nil =>
                have := congrArg List.length hp
                simp [pairWord_length] at this
            | cons _ _ => rfl
          have hraw : checkRawCPLineqW (unary n) (encodeCPLineqW (s.ineq prev)) = true :=
            checkRawCPLineqW_iff.mpr ⟨s.ineq prev, rfl⟩
          have hone : checkOneCPStepW (unary n) (encodeCNFW cnf) (unary prev.length)
              (encodePairList ((prev.map encodeCPLineqW).reverse))
              (encodeCPStepW s) (encodeCPLineqW (s.ineq prev)) = true :=
            checkOneCPStepW_complete cnf prev s hs
          have hstep : cpStepsLoopStep (unary n) (encodeCNFW cnf)
              (pairWord (pairWord [true] lastW)
                (pairWord (encodePairList (encodeCPTraceW prev (s :: ss')))
                  (pairWord (unary prev.length)
                    (encodePairList ((prev.map encodeCPLineqW).reverse))))) =
              pairWord (pairWord [true] (encodeCPLineqW (s.ineq prev)))
                (pairWord rest (pairWord (unary (prev ++ [s.ineq prev]).length)
                  (encodePairList (((prev ++ [s.ineq prev]).map encodeCPLineqW).reverse)))) := by
            dsimp only [cpStepsLoopStep]
            rw [hrem_eq]
            simp only [fstWord_pairWord, sndWord_pairWord, hrem_ne, Bool.false_eq_true, ↓reduceIte,
              unpairWord_pairWord, Option.isSome_some, beq_self_eq_true, Bool.true_and,
              item, hraw, hone]
            have hlen_next : true :: unary prev.length = unary (prev ++ [s.ineq prev]).length := by
              simp [unary, List.replicate_succ, List.length_append]
            have hrev_next : pairWord (encodeCPLineqW (s.ineq prev))
                (encodePairList ((prev.map encodeCPLineqW).reverse)) =
                encodePairList (((prev ++ [s.ineq prev]).map encodeCPLineqW).reverse) := by
              rw [List.map_append, List.map_singleton, List.reverse_append,
                List.reverse_singleton, List.singleton_append]
              rfl
            rw [hlen_next, hrev_next]
          have hrest_len : rest.length ≤ bs.length := by
            rw [hrem_eq, pairWord_length, List.length_cons] at hlen
            omega
          simp only [List.foldl_cons]
          rw [hstep]
          have hih := ih (prev ++ [s.ineq prev]) ss' (encodeCPLineqW (s.ineq prev)) hvs hrest_len
          rw [hih]
          cases ss' with
          | nil =>
              simp only [↓reduceIte, cpRun, List.length_append,
                List.length_cons, List.length_nil, Nat.add_zero]
              rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (le_refl _), Nat.sub_self]
              rfl
          | cons s' ss'' =>
              have hne1 : (s :: s' :: ss'') ≠ [] := by simp
              have hne2 : (s' :: ss'') ≠ [] := by simp
              have hl2 : (prev ++ [s.ineq prev]).length + (s' :: ss'').length =
                  prev.length + (s :: s' :: ss'').length := by
                simp [List.length_append]; omega
              simp only [hne1, hne2, ↓reduceIte, cpRun, List.append_assoc, hl2]

private theorem checkCPStepsRawClean_complete {n : Nat} (cnf : CNF n) (π : CPProof cnf) :
    checkCPStepsRawClean (unary n) (encodeCNFW cnf)
      (encodePairList (encodeCPTraceW [] π.steps)) = true := by
  dsimp only [checkCPStepsRawClean]
  have hu0 : unary 0 = [false] := rfl
  have hrev0 : encodePairList ((([] : List (CPLineq n)).map encodeCPLineqW).reverse) = [] := rfl
  have hfold := checkCPStepsRawClean_complete_aux cnf
    (encodePairList (encodeCPTraceW [] π.steps)) [] π.steps [] π.valid (le_refl _)
  rw [List.length_nil, hu0, hrev0, Nat.zero_add] at hfold
  simp only [π.nonempty, ↓reduceIte] at hfold
  have htr_ne : (!(encodePairList (encodeCPTraceW [] π.steps)).isEmpty) = true := by
    cases hps : π.steps with
    | nil => exact False.elim (π.nonempty hps)
    | cons s ss =>
        have hlen : 0 < (encodePairList (encodeCPTraceW [] (s :: ss))).length := by
          rw [encodeCPTraceW, encodePairList, pairWord_length]
          omega
        cases htr : encodePairList (encodeCPTraceW [] (s :: ss)) with
        | nil => rw [htr] at hlen; simp at hlen
        | cons _ _ => rfl
  refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨htr_ne, ?_⟩, ?_⟩, ?_⟩
  · rw [hfold, fstWord_pairWord, fstWord_pairWord, beq_self_eq_true]
  · rw [hfold, sndWord_pairWord, fstWord_pairWord, List.isEmpty_nil]
  · rw [hfold, fstWord_pairWord, sndWord_pairWord]
    exact (checkContradictionW_iff _).mpr π.last_contra

private theorem lit_toFormula_inj {n : Nat} {a b : Lit n}
    (h : PigeonholeTreeResolution.Lit.toFormula a = PigeonholeTreeResolution.Lit.toFormula b) :
    a = b := by
  cases a with | mk va sa => cases b with | mk vb sb =>
    cases sa <;> cases sb <;>
      simp [PigeonholeTreeResolution.Lit.toFormula] at h <;> subst h <;> rfl

private theorem clause_toFormula_inj {n : Nat} :
    ∀ {c₁ c₂ : Clause n},
      PigeonholeTreeResolution.Clause.toFormula c₁ = PigeonholeTreeResolution.Clause.toFormula c₂ →
      c₁ = c₂
  | [], [] => fun _ => rfl
  | [], l :: _ => fun h => by
      simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
  | l :: _, [] => fun h => by
      simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
  | l₁ :: r₁, l₂ :: r₂ => fun h => by
      simp only [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula] at h
      injection h with hneg
      injection hneg with hl hrest
      injection hl with hl'
      have hli := lit_toFormula_inj hl'
      injection hrest with hrest'
      have hri := clause_toFormula_inj hrest'
      subst hli; rw [hri]

private theorem cnf_toFormula_inj {n : Nat} :
    ∀ {c₁ c₂ : CNF n},
      PigeonholeTreeResolution.CNF.toFormula c₁ = PigeonholeTreeResolution.CNF.toFormula c₂ →
      c₁ = c₂
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => by simp [PigeonholeTreeResolution.CNF.toFormula] at h
  | _ :: _, [] => fun h => by simp [PigeonholeTreeResolution.CNF.toFormula] at h
  | c₁ :: r₁, c₂ :: r₂ => fun h => by
      simp only [PigeonholeTreeResolution.CNF.toFormula] at h
      injection h with hc hr
      rw [clause_toFormula_inj hc, cnf_toFormula_inj hr]

private theorem encodeCanonical_inj {n : Nat} (cnf : CNF n) {nW cnfW : BWord}
    (hchk : checkRawCNFW nW cnfW = true)
    (heq : encodeCanonicalFormulaW nW cnfW = encodeFormula (CNF.toFormula cnf)) :
    nW = unary n ∧ cnfW = encodeCNFW cnf := by
  obtain ⟨n', cnf', rfl, rfl⟩ := checkRawCNFW_iff.mp hchk
  rw [encodeCanonicalFormulaW_eq] at heq
  have hinj := SATCertificate.encodeFormula_injective heq
  injection hinj with hn_eq hf_heq
  subst hn_eq
  rw [cnf_toFormula_inj (eq_of_heq hf_heq)]
  exact ⟨rfl, rfl⟩

/-- Computable `CorePolyTimeFn` word verifier for Cutting Planes proofs. When the proof tag is
`[false]`, checks a direct Cutting Planes proof trace against the decoded canonical CNF formula
(`checkCPStepsRawClean`); otherwise delegates to `checkDAGProofWord`, which rejects non-`[false]`
tags on every canonical CNF word (`isCanonicalCNFWord x = true`) and verifies Tseitin + DAG
Resolution proofs on non-canonical formulas. -/
def checkCPProofWord (x pf : BWord) : Bool :=
  let tag := fstWord pf
  let rest := sndWord pf
  if tag == [false] then
    let nW := fstWord rest
    let r1 := sndWord rest
    let cnfW := fstWord r1
    let traceW := sndWord r1
    checkRawCNFW nW cnfW &&
      (x == encodeCanonicalFormulaW nW cnfW) && checkCPStepsRawClean nW cnfW traceW
  else
    checkDAGProofWord x pf

/-- `checkCPProofWord` is computable in deterministic polynomial time (`CorePolyTimeFn`). -/
theorem core_checkCPProofWord :
    CorePolyTimeFn (fun u => [checkCPProofWord (fstWord u) (sndWord u)]) := by
  let p_x := core_fst
  let p_pf := core_snd
  let p_tag := core_fst_of p_pf
  let p_rest := core_snd_of p_pf
  let p_n := core_fst_of p_rest
  let p_r1 := core_snd_of p_rest
  let p_cnf := core_fst_of p_r1
  let p_tr := core_snd_of p_r1
  let hraw := core_comp core_checkRawCNFW (core_pair p_n p_cnf)
  let henc := core_eq p_x (core_comp core_encodeCanonicalFormulaW (core_pair p_n p_cnf))
  let hcp := core_comp core_checkCPStepsRawClean (core_pair p_n (core_pair p_cnf p_tr))
  let hbranchC := core_andW (core_andW hraw henc) hcp
  exact (core_ite (core_eq p_tag (core_const [false])) hbranchC core_checkDAGProofWord).of_eq
    fun u => by
      dsimp only [checkCPProofWord, hbranchC, hraw, henc, hcp, p_x, p_pf, p_tag, p_rest,
        p_n, p_r1, p_cnf, p_tr]
      simp only [fstWord_pairWord, sndWord_pairWord]
      cases (fstWord (sndWord u) == [false]) <;>
        simp [Bool.and_assoc]

private theorem checkCPProofWord_sound {x pf : BWord} (h : checkCPProofWord x pf = true) :
    unSatWord x = true := by
  dsimp only [checkCPProofWord] at h
  split_ifs at h with htag
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hraw, hx⟩, hcp⟩
    obtain ⟨n, cnf, hnW, hcnfW⟩ := checkRawCNFW_iff.mp hraw
    rw [hnW, hcnfW] at hx hcp
    rw [encodeCanonicalFormulaW_eq] at hx
    rw [hx]
    obtain ⟨π, _⟩ := checkCPStepsRawClean_sound cnf (sndWord (sndWord (sndWord pf))) hcp
    have hunsat := cuttingPlanes_sound π
    rw [OptimalProofSystems.unSatWord_encodeFormula, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun hsat => by
      obtain ⟨α, hα⟩ := (FiniteSearch.sat_iff_satisfiable _).mp hsat
      have hsat_c : CNF.eval cnf α = true := (CNF.eval_toFormula cnf α).symm.trans hα
      have hc := hunsat α
      rw [hsat_c] at hc
      contradiction
  · dsimp only [checkDAGProofWord] at h
    by_cases hcan : isCanonicalCNFWord x = true
    · simp only [hcan, ↓reduceIte, Bool.and_eq_true] at h
      exact False.elim (htag h.1.1.1)
    · simp only [hcan, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      exact checkTseitinRecsW_sound x _ _ _ h.2

private theorem checkCPProofWord_complete {x : BWord} (hx : unSatWord x = true) :
    ∃ pf : BWord, checkCPProofWord x pf = true := by
  rcases hdec : decodeFormula x with _ | ⟨n, φ⟩
  · rw [OptimalProofSystems.unSatWord_eq_false_of_malformed hdec] at hx; contradiction
  · have hxeq : x = encodeFormula φ := SATCertificate.decodeFormula_sound hdec
    subst hxeq
    by_cases hcan : isCanonicalCNFWord (encodeFormula φ) = true
    · obtain ⟨cnf, rfl⟩ := isCanonicalCNFWord_sound hcan
      have hsat_f : FiniteSearch.sat cnf.toFormula = false := by
        have hx' := hx
        rw [OptimalProofSystems.unSatWord_encodeFormula] at hx'
        cases h : FiniteSearch.sat cnf.toFormula <;> simp_all
      have hunsat : CNF.Unsatisfiable cnf := fun α =>
        Bool.eq_false_iff.mpr fun hα => by
          have hs : FiniteSearch.sat cnf.toFormula = true :=
            (FiniteSearch.sat_iff_satisfiable _).mpr
              ⟨α, (CNF.eval_toFormula cnf α).trans hα⟩
          rw [hs] at hsat_f
          contradiction
      obtain ⟨π, _⟩ := cp_p_simulates_dagRes (truthTableDAGRes cnf hunsat)
      refine ⟨pairWord [false] (pairWord (unary n)
        (pairWord (encodeCNFW cnf) (encodePairList (encodeCPTraceW [] π.steps)))), ?_⟩
      dsimp only [checkCPProofWord]
      simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
        Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩,
        (encodeCanonicalFormulaW_eq cnf).symm⟩, checkCPStepsRawClean_complete cnf π⟩
    · obtain ⟨recW, stepsW, hchk⟩ := checkTseitinRecsW_complete φ hx
      refine ⟨pairWord [true] (pairWord (unary n) (pairWord recW stepsW)), ?_⟩
      dsimp only [checkCPProofWord, checkDAGProofWord]
      have htf : ([true] == [false]) = false := by decide
      simp only [fstWord_pairWord, sndWord_pairWord, htf, Bool.false_eq_true, ↓reduceIte,
        hcan, beq_self_eq_true, Bool.true_and]
      exact hchk

private theorem core_packCheckCPProofWord :
    CorePolyTimeFn (fun z =>
      [match unpackPairProof z with
       | none => false
       | some p => checkCPProofWord p.1 p.2]) :=
  (core_ite (core_unpackPair_ok core_id)
    (core_comp core_checkCPProofWord
      (core_pair (core_unpackPair_fst core_id) (core_unpackPair_snd core_id)))
    (core_const [false])).of_eq fun z => by
    cases unpackPairProof z with
    | none => simp
    | some p => simp [fstWord_pairWord, sndWord_pairWord]

/-- Concrete clocked Cook–Reckhow system for Cutting Planes (`CookReckhowSystem`), derived
directly from `core_checkCPProofWord` and `unpackPairProof`. -/
noncomputable def cpSystem : CookReckhowSystem :=
  let hP := corePolyTimeFn_bool_to_inP core_packCheckCPProofWord
  { prog := hP.choose
    c := hP.choose_spec.choose
    k := hP.choose_spec.choose_spec.choose
    total := fun z => ⟨_, hP.choose_spec.choose_spec.choose_spec z⟩
    sound := fun x pf hacc => by
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      rw [hev] at hacc
      exact checkCPProofWord_sound (Option.some.inj hacc)
    complete := fun x hx => by
      obtain ⟨pf, hpf⟩ := checkCPProofWord_complete hx
      refine ⟨pf, ?_⟩
      have hev := hP.choose_spec.choose_spec.choose_spec (pairProof x pf)
      dsimp only at hev
      rw [unpackPairProof_pairProof] at hev
      dsimp only at hev
      rw [hpf] at hev
      exact hev }

private theorem cpSystem_accepts_iff (x pf : BWord) :
    cpSystem.accepts x pf = true ↔ checkCPProofWord x pf = true := by
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [cpSystem]
  have hev := (corePolyTimeFn_bool_to_inP core_packCheckCPProofWord).choose_spec.choose_spec.choose_spec
    (pairProof x pf)
  dsimp only at hev
  rw [unpackPairProof_pairProof] at hev
  rw [hev]
  rw [Option.some.injEq]

/-- Concrete clocked `CookReckhowVerifier` (`ClockedVerifierFor coSatWord`) for Cutting Planes
obtained via `systemToVerifier cpSystem`. -/
noncomputable def cpVerifier : CookReckhowVerifier :=
  systemToVerifier cpSystem

/-- Exact equivalence of `cpVerifier.accepts` with `checkCPProofWord` on any canonical
`Formula n` encoding `encodeFormula φ`. -/
theorem cpVerifier_accepts_formula_iff {n : Nat} (φ : Formula n) (pf : BWord) :
    cpVerifier.accepts (encodeFormula φ) pf = true ↔
      checkCPProofWord (encodeFormula φ) pf = true := by
  rw [cpVerifier, OptimalProofSystems.systemToVerifier_accepts,
    SATCertificate.decodeFormula_encodeFormula]
  simp only [Option.isSome_some, Bool.not_true, Bool.false_or]
  exact cpSystem_accepts_iff (encodeFormula φ) pf

/-- Soundness of `cpVerifier` on canonical CNF encodings `encodeFormula cnf.toFormula`: every
accepting proof word `pf` yields a genuine `CPProof cnf` of size at most `pf.length`
(no Tseitin bypass possible because `isCanonicalCNFWord` enforces tag `[false]`). -/
theorem cpVerifier_accepts_cnf_sound {n : Nat} {cnf : CNF n} {pf : BWord}
    (h : cpVerifier.accepts (encodeFormula cnf.toFormula) pf = true) :
    ∃ π : CPProof cnf, π.size ≤ pf.length := by
  rw [cpVerifier_accepts_formula_iff] at h
  dsimp only [checkCPProofWord] at h
  split_ifs at h with htag
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨hraw, hx⟩, hcp⟩
    obtain ⟨hnW, hcnfW⟩ := encodeCanonical_inj cnf hraw hx.symm
    rw [hnW, hcnfW] at hcp
    obtain ⟨π, hsz⟩ := checkCPStepsRawClean_sound cnf _ hcp
    refine ⟨π, le_trans hsz ?_⟩
    exact le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
  · dsimp only [checkDAGProofWord] at h
    simp only [isCanonicalCNFWord_encodeCanonical, ↓reduceIte, Bool.and_eq_true] at h
    exact False.elim (htag h.1.1.1)

/-- Completeness of `cpVerifier` on canonical CNF encodings: any `CPProof cnf` yields an
accepting proof word `pf` of linear bit-length in `encodePairList (encodeCPTraceW [] π.steps)`,
`encodeCNFW cnf`, and `n`. -/
theorem cpVerifier_complete_cnf {n : Nat} (cnf : CNF n) (π : CPProof cnf) :
    ∃ pf : BWord,
      pf.length ≤ 8 * (encodePairList (encodeCPTraceW [] π.steps)).length +
        8 * (encodeCNFW cnf).length + 4 * n + 32 ∧
      cpVerifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  let traceW := encodePairList (encodeCPTraceW [] π.steps)
  let pf := pairWord [false] (pairWord (unary n) (pairWord (encodeCNFW cnf) traceW))
  refine ⟨pf, ?_, ?_⟩
  · dsimp only [pf, traceW]
    simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
    omega
  · rw [cpVerifier_accepts_formula_iff]
    dsimp only [checkCPProofWord, pf]
    simp only [fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨checkRawCNFW_iff.mpr ⟨n, cnf, rfl, rfl⟩,
      (encodeCanonicalFormulaW_eq cnf).symm⟩, checkCPStepsRawClean_complete cnf π⟩

end TraceVerifier

section DAGResSimulation

private theorem cpRun_mem_prefix {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n))
    {x : CPLineq n} (hx : x ∈ prev) : x ∈ cpRun prev ss := by
  induction ss generalizing prev with
  | nil => exact hx
  | cons s ss ih =>
      dsimp only [cpRun]
      exact ih (prev ++ [s.ineq prev]) (List.mem_append_left _ hx)

private theorem encodeCPTraceW_mem {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (w : BWord),
      w ∈ encodeCPTraceW prev ss →
      ∃ s ∈ ss, ∃ l ∈ cpRun prev ss, w = pairWord (encodeCPStepW s) (encodeCPLineqW l) := by
  intro prev ss w hw
  induction ss generalizing prev with
  | nil => cases hw
  | cons s ss ih =>
      dsimp only [encodeCPTraceW] at hw
      rcases List.mem_cons.mp hw with rfl | htl
      · refine ⟨s, List.mem_cons_self, s.ineq prev, ?_, rfl⟩
        dsimp only [cpRun]
        exact cpRun_mem_prefix _ ss (List.mem_append_right _ List.mem_cons_self)
      · obtain ⟨s', hs', l', hl', heq⟩ := ih (prev ++ [s.ineq prev]) htl
        exact ⟨s', List.mem_cons_of_mem _ hs', l', hl', heq⟩

private theorem encodeCPTraceW_length {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      (encodeCPTraceW prev ss).length = ss.length
  | _, [] => rfl
  | prev, s :: ss => by
      dsimp only [encodeCPTraceW, List.length_cons]
      rw [encodeCPTraceW_length (prev ++ [s.ineq prev]) ss]

private theorem encodeClauseW_length_bound {n : Nat} (c : Clause n) :
    (encodeClauseW c).length ≤ c.length * (3 * (n + 4) + 1) := by
  dsimp only [encodeClauseW]
  have hmem : ∀ w ∈ c.map encodeLitW, w.length ≤ n + 4 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨l, _, rfl⟩
    dsimp only [encodeLitW]
    rw [pairWord_length, List.length_singleton, unary_length]
    omega
  have h1 := encodePairList_length_uniform hmem
  rwa [List.length_map] at h1

private theorem encodeCPStepW_length_le {n maxC maxK maxD idxB : Nat} {s : CPStep n}
    (hs : StepFits maxC maxK maxD idxB s) :
    (encodeCPStepW s).length ≤
      maxC * (3 * (n + 4) + 1) + 2 * maxK + 2 * maxD + 3 * idxB + n + 20 := by
  cases s with
  | axiomNonneg v =>
      dsimp only [encodeCPStepW]
      rw [pairWord_length, List.length_singleton, unary_length]
      omega
  | axiomUpper v =>
      dsimp only [encodeCPStepW]
      rw [pairWord_length, List.length_cons, List.length_cons, List.length_nil, unary_length]
      omega
  | axiomClause c =>
      dsimp only [encodeCPStepW]
      rw [pairWord_length, List.length_cons, List.length_cons, List.length_nil]
      have h1 : c.length ≤ maxC := hs
      have h2 := encodeClauseW_length_bound c
      have hmul : c.length * (3 * (n + 4) + 1) ≤ maxC * (3 * (n + 4) + 1) :=
        Nat.mul_le_mul_right _ h1
      omega
  | add i j =>
      dsimp only [encodeCPStepW, StepFits] at hs ⊢
      simp only [pairWord_length, List.length_singleton, unary_length]
      omega
  | scale k i =>
      dsimp only [encodeCPStepW, StepFits] at hs ⊢
      simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
      have hk := encodeNatB_length_le k
      omega
  | div d i =>
      dsimp only [encodeCPStepW, StepFits] at hs ⊢
      simp only [pairWord_length, List.length_cons, List.length_nil, unary_length]
      have hd := encodeNatB_length_le d
      omega

private theorem encodeCPLineqW_length_le {n maxCoeff maxRhs : Nat} {l : CPLineq n}
    (hl : LineFits maxCoeff maxRhs l) :
    (encodeCPLineqW l).length ≤ 2 * (n * (3 * (maxCoeff + 3) + 1)) + maxRhs + 4 := by
  dsimp only [encodeCPLineqW]
  rw [pairWord_length]
  have hmem : ∀ w ∈ (List.finRange n).map (fun v => encodeIntB (l.coeffs v)),
      w.length ≤ maxCoeff + 3 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨v, _, rfl⟩
    have h1 := encodeIntB_length_le (l.coeffs v)
    have h2 := hl.1 v
    omega
  have hlist := encodePairList_length_uniform hmem
  rw [List.length_map, List.length_finRange] at hlist
  have hrhs := encodeIntB_length_le l.rhs
  have hrhs2 := hl.2
  omega

/-- Polynomial-size Cutting Planes simulation of general DAG-Resolution on `cpVerifier`: any
`DAGResProof cnf` compiles to an accepting `cpVerifier` witness `pf` whose bit-length is bounded
by an explicit polynomial in `n`, `(encodeCNFW cnf).length`, and `π.size`. -/
theorem cpVerifier_of_dagResProof {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    ∃ pf : BWord,
      pf.length ≤
        1000 * ((6 * n + 2) * π.size + 4) *
          (((encodeCNFW cnf).length + 2) * (n + 5) + ((6 * n + 2) * π.size + 4) +
            n * ((encodeCNFW cnf).length + 5) + 10) ∧
      cpVerifier.accepts (encodeFormula cnf.toFormula) pf = true := by
  obtain ⟨ρ, hρ_sz, hρ_steps, hρ_lines⟩ := boundedCPProof_of_dagResProof π
  obtain ⟨pf, hpf_len, hpf_acc⟩ := cpVerifier_complete_cnf cnf ρ
  let maxC := (encodeCNFW cnf).length
  let maxK := maxC + 2
  let maxD := maxC + 2
  let maxCoeff := 3 * (maxC + 2) + 3
  let maxRhs := (n + 2) * (maxC + 4) + 2
  let S := (6 * n + 2) * π.size + 3
  have hρ_sz' : ρ.steps.length ≤ S := hρ_sz
  let BS := maxC * (3 * (n + 4) + 1) + 2 * maxK + 2 * maxD + 3 * S + n + 20
  let BL := 2 * (n * (3 * (maxCoeff + 3) + 1)) + maxRhs + 4
  have hmem : ∀ w ∈ encodeCPTraceW [] ρ.steps, w.length ≤ 2 * BS + BL + 1 := by
    intro w hw
    obtain ⟨s, hs, l, hl, rfl⟩ := encodeCPTraceW_mem [] ρ.steps w hw
    rw [pairWord_length]
    have hs_bd : StepFits maxC maxK maxD S s := by
      have h0 := hρ_steps s hs
      cases s with
      | axiomNonneg _ | axiomUpper _ | axiomClause _ => exact h0
      | add i j => exact ⟨Nat.lt_of_lt_of_le h0.1 hρ_sz', Nat.lt_of_lt_of_le h0.2 hρ_sz'⟩
      | scale k i => exact ⟨h0.1, Nat.lt_of_lt_of_le h0.2 hρ_sz'⟩
      | div d i => exact ⟨h0.1, h0.2.1, Nat.lt_of_lt_of_le h0.2.2 hρ_sz'⟩
    have hsb := encodeCPStepW_length_le hs_bd
    have hlb := encodeCPLineqW_length_le (hρ_lines l hl)
    dsimp only [BS, BL, maxK, maxD, maxCoeff, maxRhs, maxC] at hsb hlb ⊢
    omega
  have htr := encodePairList_length_uniform hmem
  rw [encodeCPTraceW_length] at htr
  let W := (maxC + 2) * (n + 5) + (S + 1) + n * (maxC + 5) + 10
  have hBS_le : BS ≤ 4 * W := by
    dsimp only [BS, W, maxK, maxD]
    have h1 : maxC * (3 * (n + 4) + 1) ≤ (maxC + 2) * (3 * (n + 5)) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hBL_le : BL ≤ 20 * W := by
    dsimp only [BL, W, maxCoeff, maxRhs]
    have h1 : 2 * (n * (3 * (3 * (maxC + 2) + 3 + 3) + 1)) ≤ 18 * (n * (maxC + 5)) := by
      have heq : 3 * (3 * (maxC + 2) + 3 + 3) + 1 = 9 * maxC + 37 := by omega
      rw [heq]
      nlinarith
    have h2 : (n + 2) * (maxC + 4) ≤ 2 * ((maxC + 2) * (n + 5)) + n * (maxC + 5) := by
      nlinarith
    omega
  have htr2 : (encodePairList (encodeCPTraceW [] ρ.steps)).length ≤ S * (3 * (28 * W + 1) + 1) := by
    have h1 : 2 * BS + BL + 1 ≤ 28 * W + 1 := by omega
    have h2 : 3 * (2 * BS + BL + 1) + 1 ≤ 3 * (28 * W + 1) + 1 := by omega
    exact Nat.le_trans htr (Nat.mul_le_mul hρ_sz' h2)
  refine ⟨pf, ?_, hpf_acc⟩
  have hM_le : maxC ≤ W := by dsimp only [W]; nlinarith
  have hn_le : n ≤ W := by dsimp only [W]; nlinarith
  have hW1 : 10 ≤ W := by dsimp only [W]; omega
  have htr2a : 3 * (28 * W + 1) + 1 ≤ 100 * W := by omega
  have htr3 : (encodePairList (encodeCPTraceW [] ρ.steps)).length ≤ 100 * (S + 1) * W := by
    calc (encodePairList (encodeCPTraceW [] ρ.steps)).length
        ≤ S * (3 * (28 * W + 1) + 1) := htr2
      _ ≤ (S + 1) * (100 * W) := Nat.mul_le_mul (Nat.le_succ S) htr2a
      _ = 100 * (S + 1) * W := by rw [← Nat.mul_assoc, Nat.mul_comm (S + 1) 100]
  have htail : 8 * maxC + 4 * n + 32 ≤ 200 * (S + 1) * W := by
    have h1 : 8 * maxC + 4 * n + 32 ≤ 20 * W := by omega
    have h2 : 20 * W ≤ 200 * (1 * W) := by omega
    have h3 : 200 * (1 * W) ≤ 200 * ((S + 1) * W) :=
      Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right W (Nat.succ_pos S))
    have h4 : 200 * ((S + 1) * W) = 200 * (S + 1) * W := (Nat.mul_assoc 200 (S + 1) W).symm
    omega
  have hfinal : 8 * (encodePairList (encodeCPTraceW [] ρ.steps)).length + 8 * maxC + 4 * n + 32 ≤
      1000 * (S + 1) * W := by
    have h1000 : 1000 * (S + 1) * W = 8 * (100 * (S + 1) * W) + 200 * (S + 1) * W := by
      nlinarith
    omega
  exact Nat.le_trans hpf_len (by simpa only [S, W, maxC] using hfinal)

end DAGResSimulation

section TriangleAndSimplexExtraction

/-- A combinatorial triangle over `α × β` defined by integer inequality `f x < g y`. -/
structure Triangle (α β : Type) where
  -- Left-side integer weight on `α`.
  f : α → Int
  -- Right-side integer threshold on `β`.
  g : β → Int

/-- Membership in a `Triangle`: `(x, y) ∈ T` iff `T.f x < T.g y`. -/
def Triangle.mem {α β : Type} (T : Triangle α β) (x : α) (y : β) : Bool :=
  decide (T.f x < T.g y)

/-- Boolean membership characterization for `Triangle.mem`. -/
@[simp] theorem Triangle.mem_iff {α β : Type} (T : Triangle α β) (x : α) (y : β) :
    T.mem x y = true ↔ T.f x < T.g y := by
  simp [Triangle.mem]

/-- A combinatorial simplex over `α × β` given by an intersection of triangles. -/
structure Simplex (α β : Type) where
  -- List of triangle constraints whose intersection defines the simplex.
  constraints : List (Triangle α β)

/-- Membership in a `Simplex`: `(x, y)` lies in every constituent `Triangle`. -/
def Simplex.mem {α β : Type} (S : Simplex α β) (x : α) (y : β) : Bool :=
  S.constraints.all fun T => T.mem x y

/-- Boolean membership characterization for `Simplex.mem`. -/
@[simp] theorem Simplex.mem_iff {α β : Type} (S : Simplex α β) (x : α) (y : β) :
    S.mem x y = true ↔ ∀ T ∈ S.constraints, T.mem x y = true := by
  simp [Simplex.mem, List.all_eq_true]

/-- A node of a `TriangleDAG` solving a relation over `α × β` with witness labels `γ`. -/
inductive TriangleDAGNode (α β γ : Type) where
  -- Leaf node labeled by a target witness `c : γ`.
  | leaf (tri : Triangle α β) (label : γ)
  -- Internal union-covering node referencing two earlier node indices.
  | internal (tri : Triangle α β) (left right : Nat)

/-- Underlying triangle stored at a `TriangleDAGNode`. -/
def TriangleDAGNode.tri {α β γ : Type} : TriangleDAGNode α β γ → Triangle α β
  | .leaf T _ => T
  | .internal T _ _ => T

/-- A combinatorial triangle DAG over `α × β` solving relation `R : α → β → γ → Prop`. -/
structure TriangleDAG (α β γ : Type) (R : α → β → γ → Prop) where
  -- Topologically ordered array of triangle DAG nodes, with root at the final index.
  nodes : List (TriangleDAGNode α β γ)
  -- The DAG contains at least one root node.
  nonempty : nodes ≠ []
  -- Local soundness of each leaf and covering condition at each internal node.
  sound : ∀ idx, (hidx : idx < nodes.length) →
    match nodes[idx] with
    | .leaf T c => ∀ x y, T.mem x y = true → R x y c
    | .internal T l r =>
        ∃ (hl : l < idx) (hr : r < idx),
          ∀ x y, T.mem x y = true →
            (nodes[l]'(Nat.lt_trans hl hidx)).tri.mem x y = true ∨
            (nodes[r]'(Nat.lt_trans hr hidx)).tri.mem x y = true
  -- The root triangle covers the entire rectangle `α × β`.
  root_full : ∀ x y,
    (nodes[nodes.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil nonempty)
      Nat.zero_lt_one)).tri.mem x y = true

/-- Number of nodes in a `TriangleDAG`. -/
def TriangleDAG.size {α β γ : Type} {R : α → β → γ → Prop} (D : TriangleDAG α β γ R) : Nat :=
  D.nodes.length

/-- A node of a `SimplexDAG` solving a relation over `α × β` with witness labels `γ`. -/
inductive SimplexDAGNode (α β γ : Type) where
  -- Leaf node labeled by a target witness `c : γ`.
  | leaf (simplex : Simplex α β) (label : γ)
  -- Internal union-covering node referencing two earlier node indices.
  | internal (simplex : Simplex α β) (left right : Nat)

/-- Underlying simplex stored at a `SimplexDAGNode`. -/
def SimplexDAGNode.simplex {α β γ : Type} : SimplexDAGNode α β γ → Simplex α β
  | .leaf S _ => S
  | .internal S _ _ => S

/-- A combinatorial simplex DAG over `α × β` solving relation `R : α → β → γ → Prop`. -/
structure SimplexDAG (α β γ : Type) (R : α → β → γ → Prop) where
  -- Topologically ordered array of simplex DAG nodes, with root at the final index.
  nodes : List (SimplexDAGNode α β γ)
  -- The DAG contains at least one root node.
  nonempty : nodes ≠ []
  -- Local soundness of each leaf and covering condition at each internal node.
  sound : ∀ idx, (hidx : idx < nodes.length) →
    match nodes[idx] with
    | .leaf S c => ∀ x y, S.mem x y = true → R x y c
    | .internal S l r =>
        ∃ (hl : l < idx) (hr : r < idx),
          ∀ x y, S.mem x y = true →
            (nodes[l]'(Nat.lt_trans hl hidx)).simplex.mem x y = true ∨
            (nodes[r]'(Nat.lt_trans hr hidx)).simplex.mem x y = true
  -- The root simplex covers the entire rectangle `α × β`.
  root_full : ∀ x y,
    (nodes[nodes.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil nonempty)
      Nat.zero_lt_one)).simplex.mem x y = true

/-- Number of nodes in a `SimplexDAG`. -/
def SimplexDAG.size {α β γ : Type} {R : α → β → γ → Prop} (D : SimplexDAG α β γ R) : Nat :=
  D.nodes.length

/-- Bipartite linear splitting of a Cutting Planes inequality `l` along variable ownership
`side : Fin n → Bool` (`false` = Alice `valA x`, `true` = Bob `valB y`): `(x, y) ∈ T` iff `l`
is falsified on `fun v => if side v then valB y v else valA x v`. -/
def lineqTriangle {α β : Type} {n : Nat} (side : Fin n → Bool)
    (valA : α → Fin n → Bool) (valB : β → Fin n → Bool) (l : CPLineq n) : Triangle α β where
  f x := intSum (List.finRange n) fun v =>
    if side v then 0 else l.coeffs v * (if valA x v then 1 else 0)
  g y := l.rhs - intSum (List.finRange n) fun v =>
    if side v then l.coeffs v * (if valB y v then 1 else 0) else 0

/-- Exact equivalence between membership in `lineqTriangle side valA valB l` and falsification of
`l` on the combined bipartite assignment `fun v => if side v then valB y v else valA x v`. -/
theorem lineqTriangle_mem_iff {α β : Type} {n : Nat} (side : Fin n → Bool)
    (valA : α → Fin n → Bool) (valB : β → Fin n → Bool) (l : CPLineq n) (x : α) (y : β) :
    (lineqTriangle side valA valB l).mem x y = true ↔
      l.eval (fun v => if side v then valB y v else valA x v) = false := by
  have hsum :
      (lineqTriangle side valA valB l).f x +
        intSum (List.finRange n)
          (fun v => if side v then l.coeffs v * (if valB y v then 1 else 0) else 0) =
      l.lhs (fun v => if side v then valB y v else valA x v) := by
    dsimp only [lineqTriangle, CPLineq.lhs]
    rw [← intSum_add]
    refine intSum_congr fun v _ => ?_
    by_cases hs : side v = true
    · simp only [hs, ↓reduceIte, Int.zero_add]; cases valB y v <;> simp
    · have hsf : side v = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, Int.add_zero]; cases valA x v <;> simp
  dsimp only [Triangle.mem, lineqTriangle, CPLineq.eval]
  rw [decide_eq_true_eq, decide_eq_false_iff_not]
  dsimp only [lineqTriangle] at hsum
  omega

private theorem cpRun_eq_append_tail {n : Nat} :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      ∃ tail : List (CPLineq n), cpRun prev ss = prev ++ tail := by
  intro prev ss
  induction ss generalizing prev with
  | nil => exact ⟨[], by simp [cpRun]⟩
  | cons s ss ih =>
      obtain ⟨tail, htail⟩ := ih (prev ++ [s.ineq prev])
      refine ⟨s.ineq prev :: tail, ?_⟩
      dsimp only [cpRun]
      rw [htail, List.append_assoc, List.singleton_append]

private theorem cpRun_take_eq {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n))
    (k : Nat) : (cpRun prev ss).take (prev.length + k) = cpRun prev (ss.take k) := by
  have heq := cpRun_append prev (ss.take k) (ss.drop k)
  rw [List.take_append_drop] at heq
  by_cases hk : k ≤ ss.length
  · obtain ⟨tail, htail⟩ := cpRun_eq_append_tail (cpRun prev (ss.take k)) (ss.drop k)
    rw [heq, htail]
    have hlen : (cpRun prev (ss.take k)).length = prev.length + k := by
      rw [cpRun_length, List.length_take, Nat.min_eq_left hk]
    rw [← hlen, List.take_left]
  · have hge : ss.length ≤ k := Nat.le_of_not_ge hk
    rw [List.take_of_length_le hge]
    have hlen : (cpRun prev ss).length ≤ prev.length + k := by
      rw [cpRun_length]; omega
    exact List.take_of_length_le hlen

private theorem cpStepsValid_getD {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)) (k : Nat) (hk : k < ss.length),
      cpStepsValid cnf prev ss = true →
      ss[k].isValid cnf (cpRun prev (ss.take k)) = true ∧
      (cpRun prev ss).getD (prev.length + k) (.zero n) =
        ss[k].ineq (cpRun prev (ss.take k)) := by
  intro prev ss
  induction ss generalizing prev with
  | nil => intro k hk; cases hk
  | cons s ss ih =>
      intro k hk hval
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero, List.take_zero, cpRun]
          refine ⟨hval.1, ?_⟩
          obtain ⟨tail, htail⟩ := cpRun_eq_append_tail (prev ++ [s.ineq prev]) ss
          rw [htail]
          simp only [List.getD_eq_getElem?_getD, Nat.add_zero,
            List.getElem?_append_left (show prev.length < (prev ++ [s.ineq prev]).length by simp),
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
      | succ k =>
          simp only [List.length_cons] at hk
          have h1 := ih (prev ++ [s.ineq prev]) k (by omega) hval.2
          have hlen_eq : (prev ++ [s.ineq prev]).length + k = prev.length + (k + 1) := by
            simp [List.length_append]; omega
          simp only [List.getElem_cons_succ, List.take_succ_cons, cpRun]
          refine ⟨h1.1, ?_⟩
          simpa only [hlen_eq] using h1.2

private theorem cpStepsValid_getD_lt {n : Nat} (ss : List (CPStep n)) (k i : Nat)
    (hi : i < k) (hk : k ≤ ss.length) :
    (cpRun [] (ss.take k)).getD i (.zero n) = (cpRun [] ss).getD i (.zero n) := by
  have htake := cpRun_take_eq ([] : List (CPLineq n)) ss k
  simp only [List.length_nil, Nat.zero_add] at htake
  have h2 : i < (cpRun [] ss).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; omega
  have h3 : i < ((cpRun [] ss).take k).length := by
    rw [List.length_take]; omega
  simp only [List.getD_eq_getElem?_getD]
  rw [← htake, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem h2, List.getElem_take]

private theorem cpProof_cnf_nonempty {n : Nat} {cnf : CNF n} (ρ : CPProof cnf) :
    ∃ c₀ : Clause n, c₀ ∈ cnf := by
  cases hcnf : cnf with
  | nil =>
      exfalso
      have hunsat := cuttingPlanes_sound ρ
      have hf := hunsat (fun _ => false)
      have ht : cnf.eval (fun _ => false) = true := by
        rw [hcnf, CNF.eval_eq_true_iff]
        intro c hc; cases hc
      rw [ht] at hf; cases hf
  | cons c₀ _ => exact ⟨c₀, List.mem_cons_self⟩

private theorem intSum_nonneg_unit {n : Nat} (b : Fin n → Bool) (v : Fin n) :
    ∀ l : List (Fin n),
      0 ≤ intSum l (fun w => if b w then (if w == v then (1 : Int) else 0) else 0)
  | [] => by simp [intSum_nil]
  | a :: ls => by
      rw [intSum_cons]
      have ih := intSum_nonneg_unit b v ls
      have hhd : 0 ≤ if b a then (if a == v then (1 : Int) else 0) else 0 := by
        cases b a <;> cases a == v <;> simp
      omega

private theorem intSum_zero_unit {n : Nat} (b : Fin n → Bool) (a : Fin n) :
    ∀ ls : List (Fin n), (∀ w ∈ ls, w ≠ a) →
      intSum ls (fun w => if b w then (if w == a then (-1 : Int) else 0) else 0) = 0
  | [], _ => by simp [intSum_nil]
  | c :: cs, hne => by
      rw [intSum_cons, intSum_zero_unit b a cs (fun w hw => hne w (List.mem_cons_of_mem _ hw))]
      have hca : (c == a) = false := decide_eq_false (hne c List.mem_cons_self)
      cases b c <;> simp [hca]

private theorem intSum_ge_neg_one_unit {n : Nat} (b : Fin n → Bool) (v : Fin n) :
    ∀ l : List (Fin n), l.Nodup →
      -1 ≤ intSum l (fun w => if b w then (if w == v then (-1 : Int) else 0) else 0)
  | [], _ => by simp [intSum_nil]
  | a :: ls, hnd => by
      have ⟨ha_nin, hls_nd⟩ := List.nodup_cons.mp hnd
      rw [intSum_cons]
      by_cases ha : a = v
      · subst ha
        have hzero := intSum_zero_unit b a ls (fun w hw heq => ha_nin (heq ▸ hw))
        have hhd : -1 ≤ if b a then (if a == a then (-1 : Int) else 0) else 0 := by
          cases b a <;> simp
        omega
      · have hbf : (a == v) = false := decide_eq_false ha
        have ih := intSum_ge_neg_one_unit b v ls hls_nd
        have hhd : (if b a then (if a == v then (-1 : Int) else 0) else 0) = 0 := by
          cases b a <;> simp [hbf]
        rw [hhd, Int.zero_add]
        exact ih

/-- Extraction of a combinatorial `TriangleDAG` from any Cutting Planes refutation `ρ : CPProof cnf`
under any variable partition `side : Fin n → Bool` (`false` = Alice `valA`, `true` = Bob `valB`),
preserving size up to `≤ ρ.size + 1` (in fact exact `ρ.size`). -/
theorem cp_extracts_triangleDAG {α β : Type} {n : Nat} {cnf : CNF n} (ρ : CPProof cnf)
    (side : Fin n → Bool) (valA : α → Fin n → Bool) (valB : β → Fin n → Bool) :
    ∃ T : TriangleDAG α β (Clause n)
      (fun x y c => c ∈ cnf ∧ c.eval (fun v => if side v then valB y v else valA x v) = false),
      T.size ≤ ρ.size + 1 := by
  obtain ⟨c₀, hc₀⟩ := cpProof_cnf_nonempty ρ
  let combXY : α → β → Fin n → Bool := fun x y v => if side v then valB y v else valA x v
  let run := cpRun [] ρ.steps
  have hrun_len : run.length = ρ.steps.length := by
    dsimp only [run]; rw [cpRun_length, List.length_nil, Nat.zero_add]
  let mkNode : Nat → TriangleDAGNode α β (Clause n) := fun idx =>
    let l := run.getD idx (.zero n)
    let tri := lineqTriangle side valA valB l
    match ρ.steps.getD idx (.axiomClause c₀) with
    | .axiomNonneg _ => .leaf tri c₀
    | .axiomUpper _ => .leaf tri c₀
    | .axiomClause c => .leaf tri c
    | .add i j => .internal tri i j
    | .scale _ i => .internal tri i i
    | .div _ i => .internal tri i i
  let nodes := (List.range ρ.steps.length).map mkNode
  have hnodes_len : nodes.length = ρ.steps.length := by
    simp [nodes, List.length_map, List.length_range]
  have hsteps_getD : ∀ j (hj : j < ρ.steps.length),
      ρ.steps.getD j (.axiomClause c₀) = ρ.steps[j] := by
    intro j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have htri_at : ∀ (j : Nat) (hj : j < nodes.length),
      (nodes[j]'hj).tri = lineqTriangle side valA valB (run.getD j (.zero n)) := by
    intro j hj
    have hj' : j < ρ.steps.length := by omega
    simp only [nodes, List.getElem_map, List.getElem_range]
    dsimp only [mkNode]
    cases ρ.steps.getD j (.axiomClause c₀) <;> rfl
  refine ⟨{
    nodes := nodes
    nonempty := by
      rw [← List.length_pos_iff_ne_nil, hnodes_len]
      exact List.length_pos_of_ne_nil ρ.nonempty
    sound := by
      intro idx hidx
      have hidx' : idx < ρ.steps.length := by omega
      have hstep := cpStepsValid_getD cnf [] ρ.steps idx hidx' ρ.valid
      have hpre_len : (cpRun [] (ρ.steps.take idx)).length = idx := by
        rw [cpRun_length, List.length_nil, Nat.zero_add, List.length_take]
        omega
      have hl_eq : run.getD idx (.zero n) = ρ.steps[idx].ineq (cpRun [] (ρ.steps.take idx)) := by
        simpa only [List.length_nil, Nat.zero_add] using hstep.2
      have hval := hstep.1
      have hnode_at : nodes[idx]'hidx = mkNode idx := by
        simp only [nodes, List.getElem_map, List.getElem_range]
      rw [hnode_at]
      dsimp only [mkNode]
      rw [hsteps_getD idx hidx']
      cases hs : ρ.steps[idx] with
      | axiomNonneg v =>
          dsimp only
          intro x y hmem
          rw [lineqTriangle_mem_iff] at hmem
          have hineq : run.getD idx (.zero n) =
              (CPStep.axiomNonneg v).ineq (cpRun [] (ρ.steps.take idx)) := by
            rw [hl_eq, hs]
          have heval : (run.getD idx (.zero n)).eval (combXY x y) = true := by
            rw [hineq, CPLineq.eval_eq_true_iff]; dsimp only [CPStep.ineq, CPLineq.lhs]
            exact intSum_nonneg_unit (combXY x y) v (List.finRange n)
          dsimp only [combXY] at heval
          rw [heval] at hmem; cases hmem
      | axiomUpper v =>
          dsimp only
          intro x y hmem
          rw [lineqTriangle_mem_iff] at hmem
          have hineq : run.getD idx (.zero n) =
              (CPStep.axiomUpper v).ineq (cpRun [] (ρ.steps.take idx)) := by
            rw [hl_eq, hs]
          have heval : (run.getD idx (.zero n)).eval (combXY x y) = true := by
            rw [hineq, CPLineq.eval_eq_true_iff]; dsimp only [CPStep.ineq, CPLineq.lhs]
            exact intSum_ge_neg_one_unit (combXY x y) v (List.finRange n) (List.nodup_finRange n)
          dsimp only [combXY] at heval
          rw [heval] at hmem; cases hmem
      | axiomClause c =>
          dsimp only
          rw [hs] at hval
          have hcmem : c ∈ cnf := of_decide_eq_true hval
          intro x y hmem
          rw [lineqTriangle_mem_iff] at hmem
          refine ⟨hcmem, ?_⟩
          by_contra hc_true
          have hct : c.eval (combXY x y) = true := Bool.eq_true_of_not_eq_false hc_true
          have hcs := clauseToCPLineq_sound c (combXY x y) hct
          have hineq : run.getD idx (.zero n) = clauseToCPLineq c := by
            rw [hl_eq, hs]; rfl
          dsimp only [combXY] at hcs
          rw [hineq, hcs] at hmem; cases hmem
      | add i j =>
          dsimp only
          rw [hs] at hval
          simp only [CPStep.isValid, hpre_len, Bool.and_eq_true, decide_eq_true_eq] at hval
          refine ⟨hval.1, hval.2, fun x y hmem => ?_⟩
          rw [lineqTriangle_mem_iff] at hmem
          rw [htri_at i _, htri_at j _, lineqTriangle_mem_iff, lineqTriangle_mem_iff]
          by_contra hboth
          rw [not_or] at hboth
          have h1 : (run.getD i (.zero n)).eval (combXY x y) = true :=
            Bool.eq_true_of_not_eq_false hboth.1
          have h2 : (run.getD j (.zero n)).eval (combXY x y) = true :=
            Bool.eq_true_of_not_eq_false hboth.2
          have hi_eq := cpStepsValid_getD_lt ρ.steps idx i hval.1 (Nat.le_of_lt hidx')
          have hj_eq := cpStepsValid_getD_lt ρ.steps idx j hval.2 (Nat.le_of_lt hidx')
          have hineq : run.getD idx (.zero n) =
              (run.getD i (.zero n)).add (run.getD j (.zero n)) := by
            rw [hl_eq, hs]; dsimp only [CPStep.ineq]; rw [hi_eq, hj_eq]
          have hadd := CPLineq.add_sound h1 h2
          dsimp only [combXY] at hadd
          rw [hineq, hadd] at hmem; cases hmem
      | scale k i =>
          dsimp only
          rw [hs] at hval
          simp only [CPStep.isValid, hpre_len, decide_eq_true_eq] at hval
          refine ⟨hval, hval, fun x y hmem => ?_⟩
          rw [lineqTriangle_mem_iff] at hmem
          rw [htri_at i _, lineqTriangle_mem_iff]
          by_contra hnot
          have h1 : (run.getD i (.zero n)).eval (combXY x y) = true :=
            Bool.eq_true_of_not_eq_false (fun hc => hnot (Or.inl hc))
          have hi_eq := cpStepsValid_getD_lt ρ.steps idx i hval (Nat.le_of_lt hidx')
          have hineq : run.getD idx (.zero n) = (run.getD i (.zero n)).scale k := by
            rw [hl_eq, hs]; dsimp only [CPStep.ineq]; rw [hi_eq]
          have hsc := CPLineq.scale_sound k h1
          dsimp only [combXY] at hsc
          rw [hineq, hsc] at hmem; cases hmem
      | div d i =>
          dsimp only
          rw [hs] at hval
          simp only [CPStep.isValid, hpre_len, Bool.and_eq_true, and_assoc,
            decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hval
          refine ⟨hval.1, hval.1, fun x y hmem => ?_⟩
          rw [lineqTriangle_mem_iff] at hmem
          rw [htri_at i _, lineqTriangle_mem_iff]
          by_contra hnot
          have h1 : (run.getD i (.zero n)).eval (combXY x y) = true :=
            Bool.eq_true_of_not_eq_false (fun hc => hnot (Or.inl hc))
          have hi_eq := cpStepsValid_getD_lt ρ.steps idx i hval.1 (Nat.le_of_lt hidx')
          have hineq : run.getD idx (.zero n) = (run.getD i (.zero n)).div d := by
            rw [hl_eq, hs]; dsimp only [CPStep.ineq]; rw [hi_eq]
          have hdiv_all : ∀ v ∈ List.finRange n, (run.getD i (.zero n)).coeffs v % (d : Int) = 0 :=
            fun v hv => by simpa only [hi_eq] using hval.2.2 v hv
          have hdiv_s := CPLineq.div_sound hval.2.1 hdiv_all h1
          dsimp only [combXY] at hdiv_s
          rw [hineq, hdiv_s] at hmem; cases hmem
    root_full := by
      intro x y
      have hpos : 0 < ρ.steps.length := List.length_pos_of_ne_nil ρ.nonempty
      rw [htri_at (nodes.length - 1) _, lineqTriangle_mem_iff]
      have heq_idx : nodes.length - 1 = ρ.steps.length - 1 := by rw [hnodes_len]
      rw [heq_idx]
      exact CPLineq.isContradiction_unsat ρ.last_contra (fun v => if side v then valB y v else valA x v) },
    by dsimp only [TriangleDAG.size]; rw [hnodes_len]; exact Nat.le_succ _⟩

/-- Extraction of a 1-constraint-per-node `SimplexDAG` from any `CPProof cnf`, lifting
`cp_extracts_triangleDAG` with `constraints.length ≤ 1` at every node. -/
theorem cp_extracts_simplexDAG {α β : Type} {n : Nat} {cnf : CNF n} (ρ : CPProof cnf)
    (side : Fin n → Bool) (valA : α → Fin n → Bool) (valB : β → Fin n → Bool) :
    ∃ S : SimplexDAG α β (Clause n)
      (fun x y c => c ∈ cnf ∧ c.eval (fun v => if side v then valB y v else valA x v) = false),
      S.size ≤ ρ.size + 1 ∧ ∀ nd ∈ S.nodes, nd.simplex.constraints.length ≤ 1 := by
  obtain ⟨T, hT_sz⟩ := cp_extracts_triangleDAG ρ side valA valB
  let mapNode : TriangleDAGNode α β (Clause n) → SimplexDAGNode α β (Clause n)
    | .leaf tri c => .leaf ⟨[tri]⟩ c
    | .internal tri l r => .internal ⟨[tri]⟩ l r
  let nodes := T.nodes.map mapNode
  have hlen : nodes.length = T.nodes.length := List.length_map _
  have hmem_iff : ∀ (tri : Triangle α β) (x : α) (y : β),
      (⟨[tri]⟩ : Simplex α β).mem x y = tri.mem x y := by
    intro tri x y; simp [Simplex.mem]
  have hsimplex_eq : ∀ (nd : TriangleDAGNode α β (Clause n)),
      (mapNode nd).simplex = ⟨[nd.tri]⟩ := by
    intro nd; cases nd <;> rfl
  have hsimplex_at : ∀ (k : Nat) (hk : k < nodes.length),
      (nodes[k]'hk).simplex = ⟨[(T.nodes[k]'(by omega)).tri]⟩ := by
    intro k hk; simp only [nodes, List.getElem_map, hsimplex_eq]
  refine ⟨{
    nodes := nodes
    nonempty := by rw [← List.length_pos_iff_ne_nil, hlen]; exact List.length_pos_of_ne_nil T.nonempty
    sound := by
      intro idx hidx
      have hidx' : idx < T.nodes.length := by omega
      have hTs := T.sound idx hidx'
      have hnode_at : nodes[idx]'hidx = mapNode (T.nodes[idx]'hidx') := by
        simp only [nodes, List.getElem_map]
      rw [hnode_at]
      cases hnd : T.nodes[idx] with
      | leaf tri c =>
          dsimp only [mapNode]
          rw [hnd] at hTs
          intro x y hmem
          rw [hmem_iff] at hmem
          exact hTs x y hmem
      | internal tri l r =>
          dsimp only [mapNode]
          rw [hnd] at hTs
          obtain ⟨hl, hr, hcov⟩ := hTs
          refine ⟨hl, hr, fun x y hmem => ?_⟩
          rw [hmem_iff] at hmem
          rw [hsimplex_at l _, hsimplex_at r _, hmem_iff, hmem_iff]
          exact hcov x y hmem
    root_full := by
      intro x y
      rw [hsimplex_at (nodes.length - 1) _, hmem_iff]
      have heq_idx : nodes.length - 1 = T.nodes.length - 1 := by rw [hlen]
      simp only [heq_idx]
      exact T.root_full x y },
    by dsimp only [SimplexDAG.size]; rw [hlen]; exact hT_sz,
    by
      intro nd hnd
      rcases List.mem_map.mp hnd with ⟨tnd, _, rfl⟩
      cases tnd <;> simp [mapNode, SimplexDAGNode.simplex]⟩

end TriangleAndSimplexExtraction

end PNP.CuttingPlanesVerifierCore
