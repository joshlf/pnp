/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Ring
import PNP.ColoredPLSAndT22Core
import PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
import PNP.BKT14T12InjectiveWPHPAndWRAMSeparation
import PNP.BKT14PV1SurjectivePV2Lemma13Core

/-!
# Buss–Kołodziejczyk–Thapen (§4 Separation): `PV₁(α) + sPHP^{2a}_a(PV₂(α)) ⊬ HOP`

This module completes Section 4 of Samuel R. Buss, Leszek Aleksander Kołodziejczyk, and Neil
Thapen, *Fragments of Approximate Counting*, *The Journal of Symbolic Logic*, Vol. 79, Issue 2,
pp. 496–525 (2014), `doi:10.1017/jsl.2013.37`, building on `BKT14PV1SurjectivePV2Lemma13Core`:

1. **`2t`-Branching Tree, Claim 1, Claim 2, & `sPHP^{t+1}_t` Negative Control:**
   - Exact `2t`-branching game tree (`PlayTree`) with integer weights `(2t)^{d - depth}`,
     `bkt14_thm14_claim1_unique_child`, `bkt14_thm14_claim2_wt_ws_weights` (`(WT) ≤ 1 - 1/2^d`,
     `(WS) ≥ 1/2^d`), stage potential `C_ℓ ≥ k + 1` in `(k + 1) 2^{k + 1}` stages
     (`bkt14_thm14_stage_potential_bound`), and the `sPHP^{t+1}_t` weight-collapse negative control
     (`bkt14_thm14_sphp_tplus1_weight_collapse_negctrl`).
2. **Theorem 14 & Corollary 15 (`PV₁(α) + sPHP^{2a}_a(PV₂(α)) ⊬ HOP`):**
   - Full alternating Student–Teacher tree refutation (`bkt14_thm14_general_tree_refutation`),
     syntactic `PV1AlphaSeqProof` unprovability (`bkt14_thm14_pv1_sphp_pv2_unprovable_hop`) wired
     directly through live `bkt14_cor7_pv1_student_teacher`, `bkt14_lem13_repaired`, and
     `bkt14_thm14_claim1_unique_child`, and `bkt14_cor15_pv1_sphp_pv2_vs_t22_apc2` separating
     `PV₁(α) + sPHP^{2a}_a(PV₂(α))` from `T²₂(α)` and `APC₂(α)`.
-/

namespace PNP.BKT14PV1SurjectivePV2StudentTeacherSep

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic
open PNP.BoundedArithmeticCollapseCore
open PNP.ColoredPLSAndT22Core
open PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
open PNP.BKT14T12InjectiveWPHPAndWRAMSeparation
open PNP.BKT14PV1SurjectivePV2Lemma13Core
open PNP.ProbabilisticBoundedArithmeticAPX1

/-! ## Section 5: `2t`-Branching Tree, `Theorem 14`, `Corollary 15`, & `sPHP^{t+1}_t` Negative Control -/

/-- `2t`-branching game tree for BKT '14 Theorem 14 (pp. 23–25):
- `leafWS depth adv hist`: `(WS)` leaf awaiting Student's `(j, u, w)` move;
- `leafWT depth adv hist ptr u v w`: `(WT)` leaf awaiting Teacher's "No"-refutation of `w` for
  `M(c, e_ptr, u) = v`;
- `internal depth children`: internal `(WT)` node with `2t` children at `depth + 1`. -/
inductive PlayTree where
  | leafWS (depth adv : Nat) (hist : List Nat)
  | leafWT (depth adv : Nat) (hist : List Nat) (ptr u v : Nat) (w : List (Nat × Nat))
  | internal (depth : Nat) (children : List PlayTree)

/-- Root depth of a `PlayTree`. -/
def PlayTree.rootDepth : PlayTree → Nat
  | .leafWS d _ _ => d
  | .leafWT d _ _ _ _ _ _ => d
  | .internal d _ => d

mutual
/-- Generic additive leaf functional over a `PlayTree`. -/
def PlayTree.leafSum (fWS : Nat → Nat → List Nat → Nat)
    (fWT : Nat → Nat → List Nat → Nat → Nat → Nat → List (Nat × Nat) → Nat) : PlayTree → Nat
  | .leafWS d adv h => fWS d adv h
  | .leafWT d adv h ptr u v w => fWT d adv h ptr u v w
  | .internal _ cs => listLeafSum fWS fWT cs

/-- Sum of `PlayTree.leafSum` across a list of child trees. -/
def listLeafSum (fWS : Nat → Nat → List Nat → Nat)
    (fWT : Nat → Nat → List Nat → Nat → Nat → Nat → List (Nat × Nat) → Nat) : List PlayTree → Nat
  | [] => 0
  | ch :: cs => ch.leafSum fWS fWT + listLeafSum fWS fWT cs
end

/-- Exact scaled total weight `(2t)^{dMax - depth}` summed over all leaves of `T`. -/
def PlayTree.scaleWeight (twoT dMax : Nat) (T : PlayTree) : Nat :=
  T.leafSum (fun d _ _ => twoT ^ (dMax - d)) (fun d _ _ _ _ _ _ => twoT ^ (dMax - d))

/-- Exact scaled weight of `(WS)` leaves in `T`. -/
def PlayTree.wsWeight (twoT dMax : Nat) (T : PlayTree) : Nat :=
  T.leafSum (fun d _ _ => twoT ^ (dMax - d)) (fun _ _ _ _ _ _ _ => 0)

/-- Exact scaled weight of `(WT)` leaves in `T`. -/
def PlayTree.wtWeight (twoT dMax : Nat) (T : PlayTree) : Nat :=
  T.leafSum (fun _ _ _ => 0) (fun d _ _ _ _ _ _ => twoT ^ (dMax - d))

/-- Exact scaled stage potential `C_ℓ * (2t)^{dMax}` (weighted sum of `(WS) → (WT)` advancements). -/
def PlayTree.advSum (twoT dMax : Nat) (T : PlayTree) : Nat :=
  T.leafSum (fun d adv _ => adv * twoT ^ (dMax - d)) (fun d adv _ _ _ _ _ => adv * twoT ^ (dMax - d))

mutual
/-- Maximum `(WS) → (WT)` advancement count attained at any leaf of `T`. -/
def PlayTree.maxAdv : PlayTree → Nat
  | .leafWS _ adv _ => adv
  | .leafWT _ adv _ _ _ _ _ => adv
  | .internal _ cs => listMaxAdv cs

/-- Maximum `PlayTree.maxAdv` across a list of child trees. -/
def listMaxAdv : List PlayTree → Nat
  | [] => 0
  | ch :: cs => max ch.maxAdv (listMaxAdv cs)
end

mutual
/-- `leafSum` is additive in its leaf functions. -/
private theorem playTree_leafSum_add (f1 f2 : Nat → Nat → List Nat → Nat)
    (g1 g2 : Nat → Nat → List Nat → Nat → Nat → Nat → List (Nat × Nat) → Nat) :
    ∀ T : PlayTree, T.leafSum (fun d a h => f1 d a h + f2 d a h)
      (fun d a h p u v w => g1 d a h p u v w + g2 d a h p u v w) =
      T.leafSum f1 g1 + T.leafSum f2 g2
  | .leafWS _ _ _ => rfl
  | .leafWT _ _ _ _ _ _ _ => rfl
  | .internal _ cs => listLeafSum_add f1 f2 g1 g2 cs

private theorem listLeafSum_add (f1 f2 : Nat → Nat → List Nat → Nat)
    (g1 g2 : Nat → Nat → List Nat → Nat → Nat → Nat → List (Nat × Nat) → Nat) :
    ∀ cs : List PlayTree, listLeafSum (fun d a h => f1 d a h + f2 d a h)
      (fun d a h p u v w => g1 d a h p u v w + g2 d a h p u v w) cs =
      listLeafSum f1 g1 cs + listLeafSum f2 g2 cs
  | [] => rfl
  | ch :: rest => by
      simp only [listLeafSum]
      have h1 := playTree_leafSum_add f1 f2 g1 g2 ch
      have h2 := listLeafSum_add f1 f2 g1 g2 rest
      omega
end

/-- Total scaled weight splits cleanly into `(WS)` weight plus `(WT)` weight. -/
theorem playTree_scaleWeight_eq (twoT dMax : Nat) (T : PlayTree) :
    T.scaleWeight twoT dMax = T.wsWeight twoT dMax + T.wtWeight twoT dMax := by
  have h := playTree_leafSum_add (fun d _ _ => twoT ^ (dMax - d)) (fun _ _ _ => 0)
    (fun _ _ _ _ _ _ _ => 0) (fun d _ _ _ _ _ _ => twoT ^ (dMax - d)) T
  simpa only [PlayTree.scaleWeight, PlayTree.wsWeight, PlayTree.wtWeight, Nat.add_zero, Nat.zero_add] using h

mutual
private theorem playTree_advSum_le_mul (twoT dMax M : Nat) :
    ∀ U : PlayTree, U.maxAdv ≤ M → U.advSum twoT dMax ≤ M * U.scaleWeight twoT dMax
  | .leafWS _ _ _, hM => by
      simp only [PlayTree.advSum, PlayTree.scaleWeight, PlayTree.leafSum]
      exact Nat.mul_le_mul_right _ hM
  | .leafWT _ _ _ _ _ _ _, hM => by
      simp only [PlayTree.advSum, PlayTree.scaleWeight, PlayTree.leafSum]
      exact Nat.mul_le_mul_right _ hM
  | .internal _ cs, hM => list_advSum_le_mul twoT dMax M cs hM

private theorem list_advSum_le_mul (twoT dMax M : Nat) :
    ∀ L : List PlayTree, listMaxAdv L ≤ M →
      listLeafSum (fun d adv _ => adv * twoT ^ (dMax - d))
        (fun d adv _ _ _ _ _ => adv * twoT ^ (dMax - d)) L ≤
      M * listLeafSum (fun d _ _ => twoT ^ (dMax - d))
        (fun d _ _ _ _ _ _ => twoT ^ (dMax - d)) L
  | [], _ => by simp [listLeafSum]
  | ch :: rest, hL => by
      simp only [listMaxAdv, Nat.max_le] at hL
      simp only [listLeafSum, Nat.mul_add]
      have h1 := playTree_advSum_le_mul twoT dMax M ch hL.1
      simp only [PlayTree.advSum, PlayTree.scaleWeight] at h1
      have h2 := list_advSum_le_mul twoT dMax M rest hL.2
      omega
end

/-- Stage potential `advSum` is bounded by `maxAdv * scaleWeight`: hence `advSum ≥ (k + 1) * scaleWeight`
with `scaleWeight > 0` forces a leaf with `adv ≥ k + 1`! -/
theorem playTree_advSum_le_maxAdv (twoT dMax : Nat) (T : PlayTree) :
    T.advSum twoT dMax ≤ T.maxAdv * T.scaleWeight twoT dMax :=
  playTree_advSum_le_mul twoT dMax T.maxAdv T (Nat.le_refl _)

mutual
/-- Does `T` equal or contain a `(WT)` leaf pointing to round `targetD` with preimage `u`? -/
def PlayTree.hasWTWithPtr (targetD u : Nat) : PlayTree → Bool
  | .leafWS _ _ _ => false
  | .leafWT _ _ _ ptr u' _ _ => decide (ptr = targetD ∧ u' = u)
  | .internal _ cs => listHasWTWithPtr targetD u cs

/-- Disjunction of `PlayTree.hasWTWithPtr` over a list of child trees. -/
def listHasWTWithPtr (targetD u : Nat) : List PlayTree → Bool
  | [] => false
  | ch :: cs => ch.hasWTWithPtr targetD u || listHasWTWithPtr targetD u cs
end

/-- Internally `(WT)` at depth `targetD` with respect to some `u < t` (BKT '14 Claim 2). -/
def PlayTree.isInternallyWT (targetD t : Nat) (T : PlayTree) : Bool :=
  (List.range t).any fun u => T.hasWTWithPtr targetD u

mutual
/-- Uncovered scaled weight of `T` after dropping internally-`(WT)` subtrees at depths `< j`. -/
def PlayTree.uncoveredWeight (twoT dMax t j : Nat) : PlayTree → Nat
  | .leafWS d _ _ => twoT ^ (dMax - d)
  | .leafWT d _ _ _ _ _ _ => twoT ^ (dMax - d)
  | .internal d cs => listUncoveredWeight twoT dMax t j (decide (d < j)) (d + 1) cs

/-- Sum of `PlayTree.uncoveredWeight` across a list of child trees, optionally skipping
internally-`(WT)` children at depth `childD`. -/
def listUncoveredWeight (twoT dMax t j : Nat) (doFilter : Bool) (childD : Nat) : List PlayTree → Nat
  | [] => 0
  | ch :: cs =>
      (if doFilter && ch.isInternallyWT childD t then 0 else ch.uncoveredWeight twoT dMax t j) +
      listUncoveredWeight twoT dMax t j doFilter childD cs
end

/-- Structural invariants for a uniform `twoT`-branching `PlayTree` of height `≤ dMax` satisfying
BKT '14 Claim 1 at every internal node. -/
def PlayTree.WellFormedClaim1 (twoT dMax t : Nat) : PlayTree → Prop
  | .leafWS d _ _ => d ≤ dMax
  | .leafWT d _ _ ptr u _ _ => d ≤ dMax ∧ 1 ≤ ptr ∧ ptr ≤ d ∧ u < t
  | .internal d cs =>
      d < dMax ∧ cs.length = twoT ∧
      (∀ ch ∈ cs, ch.rootDepth = d + 1 ∧ ch.scaleWeight twoT dMax = twoT ^ (dMax - (d + 1)) ∧
        ch.WellFormedClaim1 twoT dMax t) ∧
      (∀ u < t, (cs.filter fun ch => ch.hasWTWithPtr (d + 1) u).length ≤ 1)

/-- **Theorem 14, Claim 1 (`bkt14_thm14_claim1_unique_child`, BKT '14 p. 24):**
At any internal node `m` of depth `i` whose children carry distinct Teacher challenges `v ≠ v'`
for the same Student parameter `e`, if two children `n, n'` both contain `(WT)` leaves asserting
unrefuted `PV2TraceYesValid` computations `w, w'` of `M(c, e, u) = v` and `M(c, e, u) = v'`
(defined in `H`), then `v = v'` (so at most one child is internally `(WT)` with respect to `u`)! -/
theorem bkt14_thm14_claim1_unique_child {c : Nat} (M : RelPV2Machine) (H : HOPPartialStruct c)
    {e u v v' : Nat} {w w' : List (Nat × Nat)}
    (hw : PV2TraceYesValid M H.toOracle c e u v w)
    (hw' : PV2TraceYesValid M H.toOracle c e u v' w')
    (hdef : PV2TraceQueriesDefined M H e u w)
    (hdef' : PV2TraceQueriesDefined M H e u w')
    (hno : ∀ i y, ¬ IsDefinedTeacherNoRefutation M H e u w i y)
    (hno' : ∀ i y, ¬ IsDefinedTeacherNoRefutation M H e u w' i y) :
    v = v' := by
  by_contra hne
  rcases bkt14_pv2_two_yes_traces_refute M H hw hw' hdef hdef' hne with ⟨i, y, h⟩ | ⟨i, y, h⟩
  · exact hno i y h
  · exact hno' i y h

mutual
private theorem playTree_uncovered_eq_scale_of_le (twoT dMax t j : Nat) :
    ∀ T : PlayTree, j ≤ T.rootDepth → T.WellFormedClaim1 twoT dMax t →
      T.uncoveredWeight twoT dMax t j = T.scaleWeight twoT dMax
  | .leafWS _ _ _, _, _ => rfl
  | .leafWT _ _ _ _ _ _ _, _, _ => rfl
  | .internal d cs, hj, hwf => by
      simp only [PlayTree.WellFormedClaim1] at hwf
      have hnot : decide (d < j) = false := decide_eq_false (by simp only [PlayTree.rootDepth] at hj; omega)
      simp only [PlayTree.uncoveredWeight, PlayTree.scaleWeight, PlayTree.leafSum, hnot]
      exact list_uncovered_eq_scale_of_le twoT dMax t j (d + 1) cs
        (fun ch hch => ⟨by have := (hwf.2.2.1 ch hch).1; simp only [PlayTree.rootDepth] at hj; omega,
          (hwf.2.2.1 ch hch).2.2⟩)

private theorem list_uncovered_eq_scale_of_le (twoT dMax t j childD : Nat) :
    ∀ L : List PlayTree, (∀ ch ∈ L, j ≤ ch.rootDepth ∧ ch.WellFormedClaim1 twoT dMax t) →
      listUncoveredWeight twoT dMax t j false childD L =
      listLeafSum (fun d _ _ => twoT ^ (dMax - d)) (fun d _ _ _ _ _ _ => twoT ^ (dMax - d)) L
  | [], _ => rfl
  | ch :: rest, hL => by
      simp only [listUncoveredWeight, Bool.false_and, Bool.false_eq_true, ↓reduceIte, listLeafSum]
      have h1 := hL ch List.mem_cons_self
      rw [playTree_uncovered_eq_scale_of_le twoT dMax t j ch h1.1 h1.2,
        list_uncovered_eq_scale_of_le twoT dMax t j childD rest
          (fun c hc => hL c (List.mem_cons_of_mem _ hc))]
      rfl
end

private theorem list_uncovered_eq_len_mul_of_le (twoT dMax t j childD W : Nat) (doFilter : Bool) :
    ∀ L : List PlayTree,
      (∀ ch ∈ L, j ≤ ch.rootDepth ∧ ch.scaleWeight twoT dMax = W ∧ ch.WellFormedClaim1 twoT dMax t) →
      listUncoveredWeight twoT dMax t j doFilter childD L =
      (if doFilter then (L.filter fun ch => !ch.isInternallyWT childD t).length else L.length) * W
  | [], _ => by cases doFilter <;> simp [listUncoveredWeight]
  | ch :: rest, hL => by
      have h1 := hL ch List.mem_cons_self
      have h2 := list_uncovered_eq_len_mul_of_le twoT dMax t j childD W doFilter rest
        (fun c hc => hL c (List.mem_cons_of_mem _ hc))
      have hch := playTree_uncovered_eq_scale_of_le twoT dMax t j ch h1.1 h1.2.2
      simp only [listUncoveredWeight, hch, h1.2.1, h2]
      cases doFilter with
      | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]; ring
      | true =>
          simp only [Bool.true_and, ↓reduceIte, List.filter_cons]
          cases hwt : ch.isInternallyWT childD t with
          | true => simp
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]; ring

mutual
private theorem playTree_uncovered_step (dMax t j : Nat) :
    ∀ T : PlayTree, T.WellFormedClaim1 (2 * t) dMax t →
      T.uncoveredWeight (2 * t) dMax t j ≤ 2 * T.uncoveredWeight (2 * t) dMax t (j + 1)
  | .leafWS _ _ _, _ => by simp only [PlayTree.uncoveredWeight]; omega
  | .leafWT _ _ _ _ _ _ _, _ => by simp only [PlayTree.uncoveredWeight]; omega
  | .internal d cs, hwf => by
      simp only [PlayTree.WellFormedClaim1] at hwf
      by_cases hlt : d < j
      · have h1 : decide (d < j) = true := decide_eq_true hlt
        have h2 : decide (d < j + 1) = true := decide_eq_true (by omega)
        simp only [PlayTree.uncoveredWeight, h1, h2]
        exact list_uncovered_step dMax t j true (d + 1) cs (fun ch hch => (hwf.2.2.1 ch hch).2.2)
      · by_cases heq : d = j
        · subst heq
          have h1 : decide (d < d) = false := decide_eq_false (Nat.lt_irrefl d)
          have h2 : decide (d < d + 1) = true := decide_eq_true (Nat.lt_succ_self d)
          simp only [PlayTree.uncoveredWeight, h1, h2]
          set W := (2 * t) ^ (dMax - (d + 1))
          have hsum_all := list_uncovered_eq_len_mul_of_le (2 * t) dMax t d (d + 1) W false cs
            (fun ch hch => ⟨by have := (hwf.2.2.1 ch hch).1; omega, (hwf.2.2.1 ch hch).2.1,
              (hwf.2.2.1 ch hch).2.2⟩)
          have hsum_kept := list_uncovered_eq_len_mul_of_le (2 * t) dMax t (d + 1) (d + 1) W true cs
            (fun ch hch => ⟨by have := (hwf.2.2.1 ch hch).1; omega, (hwf.2.2.1 ch hch).2.1,
              (hwf.2.2.1 ch hch).2.2⟩)
          simp only [Bool.false_eq_true, ↓reduceIte] at hsum_all
          simp only [↓reduceIte] at hsum_kept
          rw [hsum_all, hsum_kept]
          have hint_le : (cs.filter fun ch => ch.isInternallyWT (d + 1) t).length ≤ t := by
            have ha : (cs.filter fun ch => ch.isInternallyWT (d + 1) t).length ≤
                (cs.filter fun ch => !((List.range t).all fun u => !ch.hasWTWithPtr (d + 1) u)).length := by
              apply list_filter_le_of_imp; intro ch _ hwt
              simp only [PlayTree.isInternallyWT, List.any_eq_true, List.mem_range] at hwt
              rcases hwt with ⟨u, hu, hhas⟩
              simp only [Bool.not_eq_true', List.all_eq_false]
              exact ⟨u, List.mem_range.mpr hu, by simp [hhas]⟩
            have hb := list_weight_union_le (fun _ => 1) cs (List.range t)
              (fun ch u => ch.hasWTWithPtr (d + 1) u)
            simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] at hb
            have hc : ((List.range t).map fun u => (cs.filter fun ch => ch.hasWTWithPtr (d + 1) u).length).sum ≤ t := by
              have hgen : ∀ L : List Nat, (∀ u ∈ L, u < t) →
                  (L.map fun u => (cs.filter fun ch => ch.hasWTWithPtr (d + 1) u).length).sum ≤ L.length := by
                intro L; induction L with
                | nil => intro _; simp
                | cons u us ih =>
                    intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
                    have := hwf.2.2.2 u (h u List.mem_cons_self)
                    have := ih (fun v hv => h v (List.mem_cons_of_mem _ hv)); omega
              simpa [List.length_range] using hgen (List.range t) (fun _ hu => List.mem_range.mp hu)
            omega
          have hpart : (cs.filter fun ch => ch.isInternallyWT (d + 1) t).length +
              (cs.filter fun ch => !ch.isInternallyWT (d + 1) t).length = cs.length := by
            have := list_weight_filter_compl (fun _ => 1) cs (fun ch => ch.isInternallyWT (d + 1) t)
            simpa only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] using this
          have hlen_le : cs.length ≤ 2 * (cs.filter fun ch => !ch.isInternallyWT (d + 1) t).length := by
            have := hwf.2.1; omega
          have hmul := Nat.mul_le_mul_right W hlen_le
          have hcomm : 2 * (cs.filter fun ch => !ch.isInternallyWT (d + 1) t).length * W =
              2 * ((cs.filter fun ch => !ch.isInternallyWT (d + 1) t).length * W) := by ring
          omega
        · have h1 : decide (d < j) = false := decide_eq_false hlt
          have h2 : decide (d < j + 1) = false := decide_eq_false (by omega)
          simp only [PlayTree.uncoveredWeight, h1, h2]
          exact list_uncovered_step dMax t j false (d + 1) cs (fun ch hch => (hwf.2.2.1 ch hch).2.2)

private theorem list_uncovered_step (dMax t j : Nat) (doFilter : Bool) (childD : Nat) :
    ∀ L : List PlayTree, (∀ ch ∈ L, ch.WellFormedClaim1 (2 * t) dMax t) →
      listUncoveredWeight (2 * t) dMax t j doFilter childD L ≤
      2 * listUncoveredWeight (2 * t) dMax t (j + 1) doFilter childD L
  | [], _ => by simp [listUncoveredWeight]
  | ch :: rest, hL => by
      simp only [listUncoveredWeight, Nat.mul_add]
      have h1 := playTree_uncovered_step dMax t j ch (hL ch List.mem_cons_self)
      have h2 := list_uncovered_step dMax t j doFilter childD rest (fun c hc => hL c (List.mem_cons_of_mem _ hc))
      split_ifs <;> omega
end

private theorem listHasWTWithPtr_false_of_mem (ptr u : Nat) (ch : PlayTree) :
    ∀ L : List PlayTree, ch ∈ L → listHasWTWithPtr ptr u L = false →
      ch.hasWTWithPtr ptr u = false
  | [], h, _ => nomatch h
  | a :: as, hm, hfl => by
      simp only [listHasWTWithPtr, Bool.or_eq_false_iff] at hfl
      rcases List.mem_cons.mp hm with rfl | h'
      · exact hfl.1
      · exact listHasWTWithPtr_false_of_mem ptr u ch as h' hfl.2

mutual
private theorem playTree_uncovered_le_ws (twoT dMax t : Nat) :
    ∀ T : PlayTree, T.WellFormedClaim1 twoT dMax t →
      (∀ ptr u, 1 ≤ ptr → ptr ≤ T.rootDepth → u < t → T.hasWTWithPtr ptr u = false) →
      T.uncoveredWeight twoT dMax t dMax ≤ T.wsWeight twoT dMax
  | .leafWS _ _ _, _, _ => Nat.le_refl _
  | .leafWT _ _ _ ptr u _ _, hwf, hno => by
      simp only [PlayTree.WellFormedClaim1] at hwf
      have hcontra := hno ptr u hwf.2.1 hwf.2.2.1 hwf.2.2.2
      simp [PlayTree.hasWTWithPtr] at hcontra
  | .internal d cs, hwf, hno => by
      simp only [PlayTree.WellFormedClaim1] at hwf
      have hlt : decide (d < dMax) = true := decide_eq_true hwf.1
      simp only [PlayTree.uncoveredWeight, PlayTree.wsWeight, PlayTree.leafSum, hlt]
      exact list_uncovered_le_ws twoT dMax t d cs fun ch hch =>
        ⟨(hwf.2.2.1 ch hch).1, (hwf.2.2.1 ch hch).2.2, fun ptr u hp1 hpd hu =>
          listHasWTWithPtr_false_of_mem ptr u ch cs hch (hno ptr u hp1 hpd hu)⟩

private theorem list_uncovered_le_ws (twoT dMax t d : Nat) :
    ∀ L : List PlayTree,
      (∀ ch ∈ L, ch.rootDepth = d + 1 ∧ ch.WellFormedClaim1 twoT dMax t ∧
        ∀ ptr u, 1 ≤ ptr → ptr ≤ d → u < t → ch.hasWTWithPtr ptr u = false) →
      listUncoveredWeight twoT dMax t dMax true (d + 1) L ≤
      listLeafSum (fun d _ _ => twoT ^ (dMax - d)) (fun _ _ _ _ _ _ _ => 0) L
  | [], _ => by simp [listUncoveredWeight, listLeafSum]
  | ch :: rest, hL => by
      simp only [listUncoveredWeight, Bool.true_and, listLeafSum]
      have h1 := hL ch List.mem_cons_self
      have h2 := list_uncovered_le_ws twoT dMax t d rest (fun c hc => hL c (List.mem_cons_of_mem _ hc))
      cases hwt : ch.isInternallyWT (d + 1) t with
      | true => simp only [↓reduceIte]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hch := playTree_uncovered_le_ws twoT dMax t ch h1.2.1 fun ptr u hp1 hple hu => by
            rw [h1.1] at hple
            by_cases hpd : ptr ≤ d
            · exact h1.2.2 ptr u hp1 hpd hu
            · have hpeq : ptr = d + 1 := by omega
              subst hpeq
              simp only [PlayTree.isInternallyWT, List.any_eq_false, List.mem_range] at hwt
              cases hh : ch.hasWTWithPtr (d + 1) u with
              | false => rfl
              | true => exact False.elim (hwt u hu hh)
          have hch' : ch.uncoveredWeight twoT dMax t dMax ≤
              ch.leafSum (fun d _ _ => twoT ^ (dMax - d)) (fun _ _ _ _ _ _ _ => 0) := hch
          omega
end

/-- **Theorem 14, Claim 2 (`bkt14_thm14_claim2_wt_ws_weights`, BKT '14 pp. 24–25):**
In EVERY `2t`-branching `PlayTree` `T` rooted at depth `0` of height `≤ dMax` satisfying Claim 1:
- `(WS)` leaves have scaled weight at least `scaleWeight / 2^{dMax}` (`scaleWeight ≤ 2^{dMax} * wsWeight`);
- `(WT)` leaves have scaled weight at most `(1 - 1 / 2^{dMax}) * scaleWeight`! -/
theorem bkt14_thm14_claim2_wt_ws_weights (dMax t : Nat) (T : PlayTree)
    (hroot : T.rootDepth = 0) (hwf : T.WellFormedClaim1 (2 * t) dMax t) :
    T.scaleWeight (2 * t) dMax ≤ 2 ^ dMax * T.wsWeight (2 * t) dMax ∧
    2 ^ dMax * T.wtWeight (2 * t) dMax ≤ (2 ^ dMax - 1) * T.scaleWeight (2 * t) dMax := by
  have hind : ∀ j ≤ dMax, T.scaleWeight (2 * t) dMax ≤ 2 ^ j * T.uncoveredWeight (2 * t) dMax t j := by
    intro j hj; induction j with
    | zero =>
        rw [Nat.pow_zero, Nat.one_mul,
          playTree_uncovered_eq_scale_of_le (2 * t) dMax t 0 T (by omega) hwf]
    | succ j' ih =>
        have h1 := ih (Nat.le_of_succ_le hj)
        have h2 := playTree_uncovered_step dMax t j' T hwf
        have h3 : 2 ^ (j' + 1) * T.uncoveredWeight (2 * t) dMax t (j' + 1) =
            2 ^ j' * (2 * T.uncoveredWeight (2 * t) dMax t (j' + 1)) := by rw [Nat.pow_succ]; ring
        rw [h3]; exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hws : T.scaleWeight (2 * t) dMax ≤ 2 ^ dMax * T.wsWeight (2 * t) dMax := by
    have h1 := hind dMax (Nat.le_refl dMax)
    have h2 := playTree_uncovered_le_ws (2 * t) dMax t T hwf (fun ptr _ hp1 hple _ => by omega)
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hsplit := playTree_scaleWeight_eq (2 * t) dMax T
  have hpos : 1 ≤ 2 ^ dMax := Nat.one_le_two_pow
  have hwt : 2 ^ dMax * T.wtWeight (2 * t) dMax ≤ (2 ^ dMax - 1) * T.scaleWeight (2 * t) dMax := by
    have h1 : 2 ^ dMax * T.wsWeight (2 * t) dMax + 2 ^ dMax * T.wtWeight (2 * t) dMax =
        2 ^ dMax * T.scaleWeight (2 * t) dMax := by rw [← Nat.mul_add, ← hsplit]
    have h2 : (2 ^ dMax - 1) * T.scaleWeight (2 * t) dMax + T.scaleWeight (2 * t) dMax =
        2 ^ dMax * T.scaleWeight (2 * t) dMax := by
      have : (2 ^ dMax - 1) + 1 = 2 ^ dMax := by omega
      conv_rhs => rw [← this, Nat.add_mul, Nat.one_mul]
    omega
  exact ⟨hws, hwt⟩

/-- **Stage-Potential Termination Bound (`bkt14_thm14_stage_potential_bound`, BKT '14 pp. 24–25):**
If every stage `ℓ < (k + 1) * 2^{k + 1}` advances at least half of the `(WS)` weight (which by
Claim 2 is at least `scaleWeight / 2^k`), then `2^{k+1} * C_ℓ` increases by at least `scaleWeight`
per stage, forcing `maxAdv ≥ k + 1` after `(k + 1) * 2^{k + 1}` stages! -/
theorem bkt14_thm14_stage_potential_bound {k W : Nat}
    (C : Nat → Nat) (hstep : ∀ ℓ < (k + 1) * 2 ^ (k + 1),
      2 ^ (k + 1) * C (ℓ + 1) ≥ 2 ^ (k + 1) * C ℓ + W) :
    (k + 1) * W ≤ C ((k + 1) * 2 ^ (k + 1)) := by
  have hind : ∀ n ≤ (k + 1) * 2 ^ (k + 1), n * W ≤ 2 ^ (k + 1) * C n := by
    intro n hn; induction n with
    | zero => simp
    | succ n' ih =>
        have h1 := ih (Nat.le_of_succ_le hn)
        have h2 := hstep n' (Nat.lt_of_succ_le hn)
        have h3 : (n' + 1) * W = n' * W + W := by ring
        omega
  have hfin := hind ((k + 1) * 2 ^ (k + 1)) (Nat.le_refl _)
  have hcomm : (k + 1) * 2 ^ (k + 1) * W = 2 ^ (k + 1) * ((k + 1) * W) := by ring
  rw [hcomm] at hfin
  exact Nat.le_of_mul_le_mul_left hfin (Nat.pos_of_ne_zero (by positivity))

/-- **`sPHP^{t+1}_t` Weight-Collapse Negative Control (`bkt14_thm14_sphp_tplus1_weight_collapse_negctrl`):**
Explains BKT '14 p. 25's remark on why Theorem 14 requires `2t`-branching (`sPHP^{2a}_a`) and
collapses for `sPHP^{a+1}_a` (`(t + 1)`-branching): with `t` internally-`(WT)` children per node,
only `1 / (t + 1)` survives per level instead of `1 / 2`, so at depth `d`, `(t + 1)^d > 2^d` and
reaching potential `k + 1` demands `(k + 1) * (t + 1)^d` stages (`500` vs. `32` at `t = 4, d = k = 3`). -/
theorem bkt14_thm14_sphp_tplus1_weight_collapse_negctrl {t d k : Nat} (ht : 2 ≤ t) (hd : 1 ≤ d) :
    2 ^ d < (t + 1) ^ d ∧
    (k + 1) * 2 ^ d < (k + 1) * (t + 1) ^ d ∧
    ((3 + 1) * (4 + 1) ^ 3 = 500 ∧ (3 + 1) * 2 ^ 3 = 32) := by
  have hpow : 2 ^ d < (t + 1) ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
  exact ⟨hpow, Nat.mul_lt_mul_of_pos_left hpow (Nat.succ_pos k), by decide, by decide⟩

/-- Helper: `HOPPartialStruct` with total chain `[c]` (`c ≥ 1`) satisfies `IsHOPViolation` everywhere
except at `H.chain[0]`; in particular, if `predQueryKey (fstNat z)` is defined in `H`, then `z` is
NOT a `HOP` witness! -/
theorem hopPartialStruct_total_no_hopWitness {c : Nat} (H : HOPPartialStruct c)
    (htot : ∀ x < c, x ∈ H.chain) (z : Nat)
    (hdef : HOPQueryDefined H (predQueryKey (fstNat z))) :
    ¬ IsHOPWitness c H.toTwoOracle.leq H.toTwoOracle.pred z := by
  obtain ⟨hrefl, hanti, htrans, hlin, hpred_lt, hpred_mid⟩ := hopPartialStruct_no_witness H
  have hleq_eq : ∀ x < c, ∀ y < c, ∀ b, H.leq? x y = some b → H.toTwoOracle.leq x y = b := by
    intro x _ y _ b h; simp [HOPPartialStruct.toTwoOracle, h]
  have hleq_some : ∀ x < c, ∀ y < c, H.toTwoOracle.leq x y = true → H.leq? x y = some true := by
    intro x hx y hy h
    simp only [HOPPartialStruct.toTwoOracle] at h
    cases hl : H.leq? x y with
    | none =>
        obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff H.chain x).mpr (htot x hx)
        obtain ⟨ry, hry⟩ := (listPos?_isSome_iff H.chain y).mpr (htot y hy)
        simp [HOPPartialStruct.leq?, HOPPartialStruct.rank?, hrx, hry] at hl
    | some b =>
        rw [hl] at h
        cases b with
        | false => simp at h
        | true => rfl
  have hmod1 : predQueryKey (fstNat z) % 4 = 1 := by simp [predQueryKey]
  have hdiv1 : predQueryKey (fstNat z) / 4 = fstNat z := by simp [predQueryKey]; omega
  simp only [HOPQueryDefined, hmod1, hdiv1] at hdef
  rintro (h1 | h2 | h3 | h4 | h5 | h6)
  · have := hleq_eq _ h1.1 _ h1.1 true (hrefl _ (htot _ h1.1)); rw [h1.2] at this; cases this
  · exact h2.2.2.2.2 (hanti _ (htot _ h2.1) _ (htot _ h2.2.1)
      (hleq_some _ h2.1 _ h2.2.1 h2.2.2.1) (hleq_some _ h2.2.1 _ h2.1 h2.2.2.2.1))
  · have := hleq_eq _ h3.1 _ h3.2.2.1 true (htrans _ (htot _ h3.1) _ (htot _ h3.2.1) _ (htot _ h3.2.2.1)
      (hleq_some _ h3.1 _ h3.2.1 h3.2.2.2.1) (hleq_some _ h3.2.1 _ h3.2.2.1 h3.2.2.2.2.1))
    rw [h3.2.2.2.2.2] at this; cases this
  · rcases hlin _ (htot _ h4.1) _ (htot _ h4.2.1) with h | h
    · have := hleq_eq _ h4.1 _ h4.2.1 true h; rw [this] at h4; cases h4.2.2.1
    · have := hleq_eq _ h4.2.1 _ h4.1 true h; rw [this] at h4; cases h4.2.2.2
  · obtain ⟨y, hpy⟩ := hdef h5.1
    obtain ⟨hylt, hyleq, hyne⟩ := hpred_lt _ y hpy
    have hp_val : H.toTwoOracle.pred (fstNat z) = y := by simp [HOPPartialStruct.toTwoOracle, hpy]
    rw [hp_val] at h5
    rcases h5.2 with hge | hf | heq
    · omega
    · have := hleq_eq y hylt _ h5.1 true hyleq; rw [this] at hf; cases hf
    · exact hyne heq
  · obtain ⟨y, hpy⟩ := hdef h6.1
    obtain ⟨hylt, _, _⟩ := hpred_lt _ y hpy
    have hp_val : H.toTwoOracle.pred (fstNat z) = y := by simp [HOPPartialStruct.toTwoOracle, hpy]
    rw [hp_val] at h6
    exact hpred_mid _ y _ hpy (htot _ h6.2.1)
      ⟨hleq_some y hylt _ h6.2.1 h6.2.2.1, h6.2.2.2.1,
       hleq_some _ h6.2.1 _ h6.1 h6.2.2.2.2.1, h6.2.2.2.2.2⟩

/-- **General Tree Refutation (`bkt14_thm14_general_tree_refutation`, BKT '14 Theorem 14 pp. 23–25):**
Given ANY `k ≥ 1`, `t ≥ 1`, query bound `p ≥ 1`, and `c ≥ (8 * p) ^ ((k + 1) * 2 ^ (k + 1)) * (4 * p² + 6 * p)`,
for ANY stage-transition operator `advanceStage` that takes `(S_old, R₀, T)` (`T.WellFormedClaim1 (2 * t) k t`),
applies `bkt14_lem13_repaired` to `T`'s `(WS)` leaves to produce `(S_new, R_new, T_new)` with
`R_new.length = R₀.length / (8 * p)`, `T_new.scaleWeight = T.scaleWeight`, and
`2 * (T_new.advSum - T.advSum) ≥ T.wsWeight`, there exist a final partial structure `Sfin`, its
total extension `Hfin := Sfin.extendTotal`, and a tree `Tfin` attaining `Tfin.maxAdv ≥ k + 1` (a
branch where the Teacher survives all `k` alternating rounds while NO `Sfin`-defined query witnesses
`HOP` in `Hfin`)! -/
theorem bkt14_thm14_general_tree_refutation {c k t p : Nat} (_hk : 1 ≤ k) (_ht : 1 ≤ t) (hp : 1 ≤ p)
    (hc : (8 * p) ^ ((k + 1) * 2 ^ (k + 1)) * (4 * p * p + 6 * p) ≤ c)
    (T₀ : PlayTree) (hT₀_root : T₀.rootDepth = 0)
    (hT₀_wf : T₀.WellFormedClaim1 (2 * t) k t) (hT₀_pos : 0 < T₀.scaleWeight (2 * t) k)
    (advanceStage : ∀ (S : HOPPartialStruct c) (R₀ : List Nat) (T : PlayTree),
      R₀.Nodup → (∀ x ∈ R₀, x < c) → (∀ x ∈ R₀, x ∉ S.chain) →
      (∀ x < c, x ∈ R₀ ∨ x ∈ S.chain) → 4 * p * p + 6 * p - 2 ≤ R₀.length →
      T.rootDepth = 0 → T.WellFormedClaim1 (2 * t) k t → T.scaleWeight (2 * t) k = T₀.scaleWeight (2 * t) k →
      ∃ (S' : HOPPartialStruct c) (R' : List Nat) (T' : PlayTree),
        hopIsSuffix S S' ∧ R'.Nodup ∧ (∀ x ∈ R', x < c) ∧ (∀ x ∈ R', x ∉ S'.chain) ∧
        (∀ x < c, x ∈ R' ∨ x ∈ S'.chain) ∧ R'.length = R₀.length / (8 * p) ∧
        T'.rootDepth = 0 ∧ T'.WellFormedClaim1 (2 * t) k t ∧
        T'.scaleWeight (2 * t) k = T₀.scaleWeight (2 * t) k ∧
        T.advSum (2 * t) k * 2 + T.wsWeight (2 * t) k ≤ T'.advSum (2 * t) k * 2) :
    ∃ (Sfin Hfin : HOPPartialStruct c) (Tfin : PlayTree),
      hopIsSuffix Sfin Hfin ∧ (∀ x < c, x ∈ Hfin.chain) ∧
      (∀ z, HOPQueryDefined Sfin (predQueryKey (fstNat z)) →
        ¬ IsHOPWitness c Hfin.toTwoOracle.leq Hfin.toTwoOracle.pred z) ∧
      k + 1 ≤ Tfin.maxAdv := by
  set S_tot := (k + 1) * 2 ^ (k + 1)
  set W := T₀.scaleWeight (2 * t) k
  have hrun : ∀ ℓ ≤ S_tot,
      ∃ (S : HOPPartialStruct c) (R : List Nat) (T : PlayTree),
        R.Nodup ∧ (∀ x ∈ R, x < c) ∧ (∀ x ∈ R, x ∉ S.chain) ∧
        (∀ x < c, x ∈ R ∨ x ∈ S.chain) ∧
        (8 * p) ^ (S_tot - ℓ) * (4 * p * p + 6 * p) ≤ R.length ∧
        T.rootDepth = 0 ∧ T.WellFormedClaim1 (2 * t) k t ∧
        T.scaleWeight (2 * t) k = W ∧ ℓ * W ≤ 2 ^ (k + 1) * T.advSum (2 * t) k := by
    intro ℓ hℓ; induction ℓ with
    | zero =>
        refine ⟨⟨[], List.nodup_nil, fun _ h => nomatch h⟩, List.range c, T₀,
          List.nodup_range, (fun _ hx => List.mem_range.mp hx), (fun _ _ h => nomatch h),
          (fun x hx => Or.inl (List.mem_range.mpr hx)),
          by rw [List.length_range, Nat.sub_zero]; exact hc,
          hT₀_root, hT₀_wf, rfl, by simp⟩
    | succ ℓ' ih =>
        obtain ⟨S, R, T, hRnd, hRrng, hRdisj, hRcov, hRsz, hTr, hTwf, hTW, hC⟩ :=
          ih (Nat.le_of_succ_le hℓ)
        have hRm : 4 * p * p + 6 * p - 2 ≤ R.length := by
          have h1 : 1 ≤ (8 * p) ^ (S_tot - ℓ') := Nat.one_le_pow _ _ (by omega)
          have h2 : 1 * (4 * p * p + 6 * p) ≤ (8 * p) ^ (S_tot - ℓ') * (4 * p * p + 6 * p) :=
            Nat.mul_le_mul_right _ h1
          omega
        obtain ⟨S', R', T', _, hR'nd, hR'rng, hR'disj, hR'cov, hR'len, hT'r, hT'wf, hT'W, hT'adv⟩ :=
          advanceStage S R T hRnd hRrng hRdisj hRcov hRm hTr hTwf hTW
        have hR'sz : (8 * p) ^ (S_tot - (ℓ' + 1)) * (4 * p * p + 6 * p) ≤ R'.length := by
          rw [hR'len]
          apply (Nat.le_div_iff_mul_le (by omega : 0 < 8 * p)).mpr
          have hsub : S_tot - ℓ' = (S_tot - (ℓ' + 1)) + 1 := by omega
          have hpow : (8 * p) ^ (S_tot - (ℓ' + 1)) * (4 * p * p + 6 * p) * (8 * p) =
              (8 * p) ^ (S_tot - ℓ') * (4 * p * p + 6 * p) := by rw [hsub, Nat.pow_succ]; ring
          omega
        have hws_lb : W ≤ 2 ^ k * T.wsWeight (2 * t) k := by
          rw [← hTW]; exact (bkt14_thm14_claim2_wt_ws_weights k t T hTr hTwf).1
        have hC' : (ℓ' + 1) * W ≤ 2 ^ (k + 1) * T'.advSum (2 * t) k := by
          have h1 : 2 ^ k * (T.advSum (2 * t) k * 2 + T.wsWeight (2 * t) k) ≤
              2 ^ k * (T'.advSum (2 * t) k * 2) := Nat.mul_le_mul_left _ hT'adv
          have h2 : 2 ^ k * (T.advSum (2 * t) k * 2) = 2 ^ (k + 1) * T.advSum (2 * t) k := by
            rw [Nat.pow_succ]; ring
          have h3 : 2 ^ k * (T'.advSum (2 * t) k * 2) = 2 ^ (k + 1) * T'.advSum (2 * t) k := by
            rw [Nat.pow_succ]; ring
          have h4 : (ℓ' + 1) * W = ℓ' * W + W := by ring
          rw [Nat.mul_add, h2, h3] at h1; omega
        exact ⟨S', R', T', hR'nd, hR'rng, hR'disj, hR'cov, hR'sz, hT'r, hT'wf, hT'W, hC'⟩
  obtain ⟨Sfin, Rfin, Tfin, _, _, _, _, _, _, _, hTfinW, hCfin⟩ := hrun S_tot (Nat.le_refl S_tot)
  have hC_ge : (k + 1) * W ≤ Tfin.advSum (2 * t) k := by
    have hcomm : S_tot * W = 2 ^ (k + 1) * ((k + 1) * W) := by simp only [S_tot]; ring
    rw [hcomm] at hCfin
    exact Nat.le_of_mul_le_mul_left hCfin (Nat.pos_of_ne_zero (by positivity))
  have hmax : k + 1 ≤ Tfin.maxAdv := by
    have h1 := playTree_advSum_le_maxAdv (2 * t) k Tfin
    rw [hTfinW] at h1
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hC_ge h1) hT₀_pos
  have hc_pos : 1 ≤ c := by
    have h1 : 1 ≤ (8 * p) ^ S_tot := Nat.one_le_pow _ _ (by omega)
    have h2 : 10 ≤ 4 * p * p + 6 * p := by nlinarith
    have h3 : 1 * 10 ≤ (8 * p) ^ S_tot * (4 * p * p + 6 * p) := Nat.mul_le_mul h1 h2
    omega
  set Hfin := Sfin.extendTotal
  have hsuf : hopIsSuffix Sfin Hfin := hopPartialStruct_isSuffixOf_extendTotal Sfin
  have hext : Hfin.Extends Sfin := hopPartialStruct_extends_of_isSuffixOf hsuf
  have htot : ∀ x < c, x ∈ Hfin.chain := (hopPartialStruct_extendTotal_spec Sfin).2.1
  refine ⟨Sfin, Hfin, Tfin, hsuf, htot, fun z hdef => ?_, hmax⟩
  exact hopPartialStruct_total_no_hopWitness Hfin htot z (hopQuery_answer_extends hext hdef).2

/-- Quantifier-free (`IsRelOpen = true`) body of the `∀Σ₂ᵇ(α)` `sPHP^{2t}_t(M) ∨ HOP(c)` formula
over context `(z, x, c, v)` (`z = pairNat i y`, `x = pairNat tag (pairNat u wCode)`). -/
def sphpPV2FixedBody (M : RelPV2Machine) (eTerm tTerm : RelPV1Term 1) : RelBussForm 4 :=
  let zT : RelPV1Term 4 := .var 0
  let xT : RelPV1Term 4 := .var 1
  let cT : RelPV1Term 4 := .var 2
  let vT : RelPV1Term 4 := .var 3
  let iT : RelPV1Term 4 := relFstTerm zT
  let yT : RelPV1Term 4 := relSndTerm zT
  let tagT : RelPV1Term 4 := relFstTerm xT
  let uT : RelPV1Term 4 := relFstTerm (relSndTerm xT)
  let wCodeT : RelPV1Term 4 := relSndTerm (relSndTerm xT)
  let eT : RelPV1Term 4 := eTerm.subst (fun _ => cT)
  let tT : RelPV1Term 4 := tTerm.subst (fun _ => cT)
  let mT : RelPV1Term 4 := .app (relBitLenFn M.queryBound) (relVec3 cT eT uT)
  let st0T : RelPV1Term 4 := relFstTerm (relSeqGetTerm wCodeT relZeroTerm)
  let stMT : RelPV1Term 4 := relFstTerm (relSeqGetTerm wCodeT mT)
  let entI : RelPV1Term 4 := relSeqGetTerm wCodeT iT
  let stI : RelPV1Term 4 := relFstTerm entI
  let ansI : RelPV1Term 4 := relFstTerm (relSndTerm entI)
  let witI : RelPV1Term 4 := relSndTerm (relSndTerm entI)
  let stNextI : RelPV1Term 4 := relFstTerm (relSeqGetTerm wCodeT (relSuccTerm iT))
  let wbI : RelPV1Term 4 := .app M.npWitBound (relVec4 cT eT uT stI)
  let stepOk : RelBussForm 4 :=
    .impl (relLtForm iT mT)
      (.conj (.le ansI relOneTerm)
        (.conj (.eq stNextI (.app M.transition (relVec5 cT eT uT stI ansI)))
          (.conj (.impl (.eq ansI relOneTerm)
              (.conj (.le witI wbI) (.neg (.eq (.app M.npCheck (relVec5 cT eT uT stI witI)) relZeroTerm))))
            (.impl (.eq ansI relZeroTerm)
              (.impl (.le yT wbI) (.eq (.app M.npCheck (relVec5 cT eT uT stI yT)) relZeroTerm))))))
  let pv2Ok : RelBussForm 4 :=
    .conj (.neg (.eq tagT relZeroTerm))
      (.conj (relLtForm uT tT)
        (.conj (.eq st0T (.app M.initState (relVec3 cT eT uT)))
          (.conj (.eq (.app M.output (relVec4 cT eT uT stMT)) vT) stepOk)))
  .disj (.disj (.eq cT relZeroTerm) (.le (relS0Term tT) vT))
    (.disj (.conj (.eq tagT relZeroTerm) (hopBody.subst (relVec2 uT cT))) pv2Ok)

/-- `sphpPV2FixedBody M eTerm tTerm` is quantifier-free (`IsRelSigma0b = true`). -/
theorem sphpPV2FixedBody_isRelSigma0b (M : RelPV2Machine) (eTerm tTerm : RelPV1Term 1) :
    IsRelSigma0b (sphpPV2FixedBody M eTerm tTerm) = true := rfl

/-- Syntactic `Σ₂ᵇ(α)` disjunction `sPHP^{2t}_t(M) ∨ HOP(c)` over `(c, v)`. -/
def sphpPV2FixedDisjHOPForm (M : RelPV2Machine) (eTerm tTerm : RelPV1Term 1)
    (boundT : RelPV1Term 2) (boundS : RelPV1Term 3) : RelBussForm 2 :=
  .exB boundT (.allB boundS (sphpPV2FixedBody M eTerm tTerm))

/-- Decode a `wCode` sequence of length `m` into a trace `List (Nat × Nat)` of `(ans_i, wit_i)`. -/
def decodePV2Trace (m wCode : Nat) : List (Nat × Nat) :=
  (List.range m).map fun i =>
    let ent := seqGetNat wCode i
    (fstNat (sndNat ent), sndNat (sndNat ent))

/-- Helper: single clocked `RelPV1Func 3` wrapping `boundT`, Student move `w`, `predQueryKey (fstNat u)`,
`M.queryBound`, `M.initState`, `M.output`, and all `m = bitLen (M.queryBound)` trace step queries. -/
private def traceCheckFunc (M : RelPV2Machine) (eTerm : RelPV1Term 1) (boundT : RelPV1Term 2)
    (w : RelPV1Func 3) : RelPV1Func 3 :=
  let cF : RelPV1Func 3 := .proj 1
  let eF : RelPV1Func 3 := .comp eTerm.toFunc (fun _ => cF)
  let uF : RelPV1Func 3 := relFstFn (relSndFn w)
  let wCodeF : RelPV1Func 3 := relSndFn (relSndFn w)
  let qF : RelPV1Func 3 := .comp M.queryBound (relVec3 cF eF uF)
  let mF : RelPV1Func 3 := relBitLenFn qF
  let baseF : RelPV1Func 5 :=
    let m5 : RelPV1Func 5 := .proj 0
    let c5 : RelPV1Func 5 := .proj 1
    let e5 : RelPV1Func 5 := .proj 2
    let u5 : RelPV1Func 5 := .proj 3
    let wc5 : RelPV1Func 5 := .proj 4
    let stM5 : RelPV1Func 5 := relFstFn (relSeqGetFn wc5 m5)
    relPairFn (.comp M.initState (relVec3 c5 e5 u5))
      (relPairFn (.comp M.output (relVec4 c5 e5 u5 stM5)) (relPredQueryFn c5 (relFstFn u5)))
  let stepF : RelPV1Func 7 :=
    let cur7 : RelPV1Func 7 := .proj 0
    let m7 : RelPV1Func 7 := .proj 2
    let c7 : RelPV1Func 7 := .proj 3
    let e7 : RelPV1Func 7 := .proj 4
    let u7 : RelPV1Func 7 := .proj 5
    let wc7 : RelPV1Func 7 := .proj 6
    let i7 : RelPV1Func 7 := relSubFn m7 (relBitLenFn cur7)
    let ent7 : RelPV1Func 7 := relSeqGetFn wc7 i7
    let st7 : RelPV1Func 7 := relFstFn ent7
    let ans7 : RelPV1Func 7 := relFstFn (relSndFn ent7)
    let wit7 : RelPV1Func 7 := relSndFn (relSndFn ent7)
    relPairFn (.comp M.transition (relVec5 c7 e7 u7 st7 ans7))
      (relPairFn (.comp M.npWitBound (relVec4 c7 e7 u7 st7))
        (.comp M.npCheck (relVec5 c7 e7 u7 st7 wit7)))
  let loopF : RelPV1Func 6 := .lrn baseF stepF stepF (.zero 6)
  relPairFn (.comp boundT.toFunc (relVec2 (.proj 1) (.proj 2)))
    (.comp loopF fun j => match j.val with
      | 0 => qF | 1 => mF | 2 => cF | 3 => eF | 4 => uF | _ => wCodeF)

/-- Helper: every query of `hs j` and of `g` lies in the query trace of `.comp g hs`. -/
private theorem mem_queries_comp_arg {k m : Nat} (g : RelPV1Func m) (hs : Fin m → RelPV1Func k)
    (α : Oracle) (xs : Fin k → Nat) (j : Fin m) {q : Nat}
    (hq : q ∈ (evalRelPV1WithQueries (hs j) α xs).2) :
    q ∈ (evalRelPV1WithQueries (.comp g hs) α xs).2 := by
  simp only [evalRelPV1WithQueries, List.mem_append]
  left
  have hseq : ∀ {n : Nat} (f : Fin n → Nat × List Nat) (i : Fin n) {q : Nat},
      q ∈ (f i).2 → q ∈ (seqRelResults f).2 := by
    intro n; induction n with
    | zero => intro _ i; exact Fin.elim0 i
    | succ n' ih =>
        intro f i q hq
        simp only [seqRelResults, List.mem_append]
        cases i using Fin.cases with
        | zero => exact Or.inl hq
        | succ i' => exact Or.inr (ih (fun r => f r.succ) i' hq)
  exact hseq (fun r => evalRelPV1WithQueries (hs r) α xs) j hq

private theorem mem_queries_comp_head {k m : Nat} (g : RelPV1Func m) (hs : Fin m → RelPV1Func k)
    (α : Oracle) (xs : Fin k → Nat) {q : Nat}
    (hq : q ∈ (evalRelPV1WithQueries g α (fun j => evalRelPV1 α (hs j) xs)).2) :
    q ∈ (evalRelPV1WithQueries (.comp g hs) α xs).2 := by
  simp only [evalRelPV1WithQueries, List.mem_append]
  right
  have hfst : ∀ {n : Nat} (f : Fin n → Nat × List Nat), (seqRelResults f).1 = fun j => (f j).1 := by
    intro n; induction n with
    | zero => intro _; funext i; exact Fin.elim0 i
    | succ n' ih =>
        intro f; funext i; simp only [seqRelResults, ih]
        cases i using Fin.cases <;> rfl
  rw [hfst]; exact hq

private theorem mem_queries_lrn_base {k : Nat} (base : RelPV1Func k)
    (step0 step1 : RelPV1Func (k + 2)) (bd : RelPV1Func (k + 1)) (α : Oracle)
    (xs : Fin (k + 1) → Nat) {q : Nat}
    (hq : q ∈ (evalRelPV1WithQueries base α (tailEnv xs)).2) :
    q ∈ (evalRelPV1WithQueries (.lrn base step0 step1 bd) α xs).2 := by
  simp only [evalRelPV1WithQueries]
  have hgen : ∀ n : Nat,
      q ∈ (evalRelLRNWithQueries (evalRelPV1WithQueries base α (tailEnv xs))
        (fun cur prev => evalRelPV1WithQueries step0 α (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur prev => evalRelPV1WithQueries step1 α (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur => evalRelPV1WithQueries bd α (consEnv cur (tailEnv xs))) n).2 := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
        cases n with
        | zero => rw [evalRelLRNWithQueries]; exact hq
        | succ m =>
            rw [evalRelLRNWithQueries]; dsimp only
            exact List.mem_append_left _ (List.mem_append_left _ (ih ((m + 1) / 2) (by omega)))
  exact hgen (xs 0)

private theorem mem_queries_lrn_step {k : Nat} (base : RelPV1Func k)
    (step : RelPV1Func (k + 2)) (bd : RelPV1Func (k + 1)) (α : Oracle)
    (xs : Fin (k + 1) → Nat)
    (hstep_indep : ∀ cur prev₁ prev₂,
      (evalRelPV1WithQueries step α (consEnv cur (consEnv prev₁ (tailEnv xs)))).2 =
      (evalRelPV1WithQueries step α (consEnv cur (consEnv prev₂ (tailEnv xs)))).2) :
    ∀ t < bitLen (xs 0), ∀ q ∈ (evalRelPV1WithQueries step α
      (consEnv (xs 0 / 2 ^ t) (consEnv 0 (tailEnv xs)))).2,
      q ∈ (evalRelPV1WithQueries (.lrn base step step bd) α xs).2 := by
  simp only [evalRelPV1WithQueries]
  have hgen : ∀ (n t : Nat), t < bitLen n →
      ∀ q ∈ (evalRelPV1WithQueries step α (consEnv (n / 2 ^ t) (consEnv 0 (tailEnv xs)))).2,
      q ∈ (evalRelLRNWithQueries (evalRelPV1WithQueries base α (tailEnv xs))
        (fun cur prev => evalRelPV1WithQueries step α (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur prev => evalRelPV1WithQueries step α (consEnv cur (consEnv prev (tailEnv xs))))
        (fun cur => evalRelPV1WithQueries bd α (consEnv cur (tailEnv xs))) n).2 := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
        intro t ht q hq
        cases n with
        | zero => simp only [bitLen_zero] at ht; omega
        | succ m =>
            rw [evalRelLRNWithQueries]; dsimp only
            cases t with
            | zero =>
                rw [Nat.pow_zero, Nat.div_one] at hq
                apply List.mem_append_left; apply List.mem_append_right
                split_ifs <;> rwa [hstep_indep (m + 1) _ 0]
            | succ t' =>
                have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := by
                  rw [bitLen]; simp
                have ht' : t' < bitLen ((m + 1) / 2) := by omega
                have hdiv : (m + 1) / 2 ^ (t' + 1) = ((m + 1) / 2) / 2 ^ t' := by
                  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
                rw [hdiv] at hq
                exact List.mem_append_left _ (List.mem_append_left _ (ih ((m + 1) / 2) (by omega) t' ht' q hq))
  exact hgen (xs 0)

private theorem bitLen_div_two_pow : ∀ (t q : Nat), t < bitLen q →
    bitLen (q / 2 ^ t) = bitLen q - t
  | 0, q, _ => by simp
  | t' + 1, q, ht => by
      cases q with
      | zero => simp only [bitLen_zero] at ht; omega
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := by rw [bitLen]; simp
          have ht' : t' < bitLen ((m + 1) / 2) := by omega
          have hdiv : (m + 1) / 2 ^ (t' + 1) = ((m + 1) / 2) / 2 ^ t' := by
            rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
          rw [hdiv, bitLen_div_two_pow t' ((m + 1) / 2) ht']; omega

private theorem bitLen_pairNat_le (a b : Nat) :
    bitLen (pairNat a b) ≤ 2 * max (bitLen a) (bitLen b) + 2 := by
  set L := bitLen (max a b)
  have hL_le : L ≤ max (bitLen a) (bitLen b) := by
    by_cases hab : a ≤ b
    · rw [show L = bitLen b by simp [L, max_eq_right hab]]; exact le_max_right _ _
    · rw [show L = bitLen a by simp [L, max_eq_left (by omega : b ≤ a)]]; exact le_max_left _ _
  have ha : a < 2 ^ L := Nat.lt_of_le_of_lt (le_max_left a b) (lt_two_pow_bitLen _)
  have hb : b < 2 ^ L := Nat.lt_of_le_of_lt (le_max_right a b) (lt_two_pow_bitLen _)
  have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hp_lt : pairNat a b < 2 ^ (2 * L + 2) := by
    simp only [pairNat]
    have h1 : (2 ^ L + a) * 2 ^ L + b < 2 * 2 ^ L * 2 ^ L + 2 ^ L := by nlinarith
    have h2 : 2 ^ (2 * L + 2) = 4 * (2 ^ L * 2 ^ L) := by
      rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]; ring
    nlinarith
  have hbl_lt : bitLen (pairNat a b) ≤ 2 * L + 2 := by
    have hgen : ∀ k n, n < 2 ^ k → bitLen n ≤ k := by
      intro k; induction k with
      | zero =>
          intro n hn; rw [Nat.pow_zero] at hn
          have h0 : n = 0 := by omega
          rw [h0, bitLen_zero]
      | succ k' ih =>
          intro n hn; cases n with
          | zero => rw [bitLen_zero]; exact Nat.zero_le _
          | succ m =>
              have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := by rw [bitLen]; simp
              have hhalf : (m + 1) / 2 < 2 ^ k' := by rw [Nat.pow_succ] at hn; omega
              have := ih ((m + 1) / 2) hhalf; omega
    exact hgen (2 * L + 2) (pairNat a b) hp_lt
  omega

/-- Helper: query-superset extraction from `traceCheckFunc M eTerm boundT w`. -/
private theorem traceCheckFunc_queries_defined {c : Nat} (M : RelPV2Machine) (eTerm : RelPV1Term 1)
    (boundT : RelPV1Term 2) (w : RelPV1Func 3) (S : HOPPartialStruct c) (h v : Nat)
    (he_pure : ∀ α β c', evalRelTerm α (fun _ => c') eTerm = evalRelTerm β (fun _ => c') eTerm)
    (hdef : ∀ q ∈ (evalRelPV1WithQueries (traceCheckFunc M eTerm boundT w) S.toOracle
      (consEnv h (relVec2 c v))).2, HOPQueryDefined S q) :
    let xs := consEnv h (relVec2 c v)
    let x := evalRelPV1 S.toOracle w xs
    let E := evalRelTerm (fun _ => 0) (fun _ => c) eTerm
    let u := fstNat (sndNat x)
    let wc := sndNat (sndNat x)
    let m := M.numSteps S.toOracle c E u
    (∀ q ∈ (evalRelPV1WithQueries boundT.toFunc S.toOracle (relVec2 c v)).2, HOPQueryDefined S q) ∧
    (∀ q ∈ (evalRelPV1WithQueries w S.toOracle xs).2, HOPQueryDefined S q) ∧
    HOPQueryDefined S (predQueryKey (fstNat u)) ∧
    (∀ q ∈ (evalRelPV1WithQueries M.queryBound S.toOracle (relVec3 c E u)).2, HOPQueryDefined S q) ∧
    (∀ q ∈ (evalRelPV1WithQueries M.initState S.toOracle (relVec3 c E u)).2, HOPQueryDefined S q) ∧
    (∀ q ∈ (evalRelPV1WithQueries M.output S.toOracle (relVec4 c E u (fstNat (seqGetNat wc m)))).2,
      HOPQueryDefined S q) ∧
    (∀ i < m,
      let ent := seqGetNat wc i
      let st := fstNat ent
      let ans := fstNat (sndNat ent)
      let wit := sndNat (sndNat ent)
      (∀ q ∈ (evalRelPV1WithQueries M.transition S.toOracle (relVec5 c E u st ans)).2, HOPQueryDefined S q) ∧
      (∀ q ∈ (evalRelPV1WithQueries M.npWitBound S.toOracle (relVec4 c E u st)).2, HOPQueryDefined S q) ∧
      (∀ q ∈ (evalRelPV1WithQueries M.npCheck S.toOracle (relVec5 c E u st wit)).2, HOPQueryDefined S q)) := by
  dsimp only
  set xs := consEnv h (relVec2 c v)
  set x := evalRelPV1 S.toOracle w xs
  set E := evalRelTerm (fun _ => 0) (fun _ => c) eTerm
  set u := fstNat (sndNat x)
  set wc := sndNat (sndNat x)
  set qv := evalRelPV1 S.toOracle M.queryBound (relVec3 c E u)
  set m := bitLen qv
  have he_eq : evalRelPV1 S.toOracle (.comp eTerm.toFunc (fun _ => .proj 1)) xs = E := by
    rw [evalRelPV1_comp]; have : (fun _ : Fin 1 => evalRelPV1 S.toOracle (.proj 1) xs) = fun _ => c := by
      funext j; rfl
    rw [this, evalRelPV1_termToFunc, he_pure S.toOracle (fun _ => 0) c]
  have hu_eq : evalRelPV1 S.toOracle (relFstFn (relSndFn w)) xs = u := by simp [u, x]
  have hwc_eq : evalRelPV1 S.toOracle (relSndFn (relSndFn w)) xs = wc := by simp [wc, x]
  have hv3_eq : (fun j : Fin 3 => evalRelPV1 S.toOracle
      (relVec3 (.proj 1) (.comp eTerm.toFunc (fun _ => .proj 1)) (relFstFn (relSndFn w)) j) xs) =
      relVec3 c E u := by funext j; fin_cases j <;> simp [he_eq, hu_eq, xs, consEnv]
  have hqv_eq : evalRelPV1 S.toOracle (.comp M.queryBound
      (relVec3 (.proj 1) (.comp eTerm.toFunc (fun _ => .proj 1)) (relFstFn (relSndFn w)))) xs = qv := by
    rw [evalRelPV1_comp, hv3_eq]
  have hbdT_q : ∀ q ∈ (evalRelPV1WithQueries boundT.toFunc S.toOracle (relVec2 c v)).2, HOPQueryDefined S q := by
    intro q hq; apply hdef q; unfold traceCheckFunc relPairFn
    apply mem_queries_comp_arg _ _ _ _ 0
    have hv2 : (fun j : Fin 2 => evalRelPV1 S.toOracle (relVec2 (.proj 1) (.proj 2) j) xs) = relVec2 c v := by
      funext j; fin_cases j <;> rfl
    apply mem_queries_comp_head; rw [hv2]; exact hq
  have hw_q : ∀ q ∈ (evalRelPV1WithQueries w S.toOracle xs).2, HOPQueryDefined S q := by
    intro q hq; apply hdef q; unfold traceCheckFunc relPairFn
    apply mem_queries_comp_arg _ _ _ _ 1
    apply mem_queries_comp_arg _ _ _ _ 4
    exact mem_queries_comp_arg _ _ _ _ 0 (mem_queries_comp_arg _ _ _ _ 0 hq)
  have hqb_q : ∀ q ∈ (evalRelPV1WithQueries M.queryBound S.toOracle (relVec3 c E u)).2, HOPQueryDefined S q := by
    intro q hq; apply hdef q; unfold traceCheckFunc relPairFn
    apply mem_queries_comp_arg _ _ _ _ 1
    apply mem_queries_comp_arg _ _ _ _ 0
    apply mem_queries_comp_head; rw [hv3_eq]; exact hq
  -- Extract queries from `loopF` head:
  let loopArgs : Fin 6 → Nat := fun j => match j.val with
    | 0 => qv | 1 => m | 2 => c | 3 => E | 4 => u | _ => wc
  have hloop_args : (fun j : Fin 6 => evalRelPV1 S.toOracle
      (match j.val with
        | 0 => .comp M.queryBound (relVec3 (.proj 1) (.comp eTerm.toFunc (fun _ => .proj 1)) (relFstFn (relSndFn w)))
        | 1 => relBitLenFn (.comp M.queryBound
            (relVec3 (.proj 1) (.comp eTerm.toFunc (fun _ => .proj 1)) (relFstFn (relSndFn w))))
        | 2 => .proj 1 | 3 => .comp eTerm.toFunc (fun _ => .proj 1)
        | 4 => relFstFn (relSndFn w) | _ => relSndFn (relSndFn w)) xs) = loopArgs := by
    funext j; fin_cases j <;> simp [loopArgs, hqv_eq, he_eq, hu_eq, hwc_eq, m, xs, consEnv]
  have hbase_all : ∀ q ∈ (evalRelPV1WithQueries
      (relPairFn (.comp M.initState (relVec3 (.proj 1) (.proj 2) (.proj 3)))
        (relPairFn (.comp M.output (relVec4 (.proj 1) (.proj 2) (.proj 3) (relFstFn (relSeqGetFn (.proj 4) (.proj 0)))))
          (relPredQueryFn (.proj 1) (relFstFn (.proj 3)))))
      S.toOracle (tailEnv loopArgs)).2, HOPQueryDefined S q := by
    intro q hq; apply hdef q; unfold traceCheckFunc relPairFn
    apply mem_queries_comp_arg _ _ _ _ 1
    apply mem_queries_comp_head; rw [hloop_args]
    exact mem_queries_lrn_base _ _ _ _ _ _ hq
  have hinit_q : ∀ q ∈ (evalRelPV1WithQueries M.initState S.toOracle (relVec3 c E u)).2, HOPQueryDefined S q := by
    intro q hq; apply hbase_all q; unfold relPairFn
    apply mem_queries_comp_arg _ _ _ _ 0; apply mem_queries_comp_head
    have : (fun j : Fin 3 => evalRelPV1 S.toOracle (relVec3 (.proj 1) (.proj 2) (.proj 3) j) (tailEnv loopArgs)) =
        relVec3 c E u := by funext j; fin_cases j <;> rfl
    rw [this]; exact hq
  have hout_q : ∀ q ∈ (evalRelPV1WithQueries M.output S.toOracle (relVec4 c E u (fstNat (seqGetNat wc m)))).2,
      HOPQueryDefined S q := by
    intro q hq; apply hbase_all q; unfold relPairFn
    apply mem_queries_comp_arg _ _ _ _ 1; apply mem_queries_comp_arg _ _ _ _ 0; apply mem_queries_comp_head
    have : (fun j : Fin 4 => evalRelPV1 S.toOracle
        (relVec4 (.proj 1) (.proj 2) (.proj 3) (relFstFn (relSeqGetFn (.proj 4) (.proj 0))) j) (tailEnv loopArgs)) =
        relVec4 c E u (fstNat (seqGetNat wc m)) := by
      funext j; fin_cases j <;> simp [tailEnv, loopArgs]
    rw [this]; exact hq
  have hpred_q : HOPQueryDefined S (predQueryKey (fstNat u)) := by
    apply hbase_all; unfold relPairFn
    apply mem_queries_comp_arg _ _ _ _ 1; apply mem_queries_comp_arg _ _ _ _ 1
    unfold relPredQueryFn; apply mem_queries_comp_head
    have : evalRelPV1 S.toOracle (relMul4Add1Fn (relFstFn (.proj 3))) (tailEnv loopArgs) = predQueryKey (fstNat u) := by
      simp [predQueryKey, tailEnv, loopArgs, evalRelPV1_relMul4Add1Fn]
    simp [evalRelPV1WithQueries, this]
  refine ⟨hbdT_q, hw_q, hpred_q, hqb_q, hinit_q, hout_q, fun i hi => ?_⟩
  set cur := qv / 2 ^ i
  have hi_eq : m - bitLen cur = i := by
    have hdiv := bitLen_div_two_pow i qv (show i < bitLen qv from hi)
    have hle : i < m := hi
    dsimp only [cur, m] at hdiv hle ⊢; omega
  let stepBody : RelPV1Func 7 :=
    let i7 : RelPV1Func 7 := relSubFn (.proj 2) (relBitLenFn (.proj 0))
    let ent7 : RelPV1Func 7 := relSeqGetFn (.proj 6) i7
    let st7 : RelPV1Func 7 := relFstFn ent7
    let ans7 : RelPV1Func 7 := relFstFn (relSndFn ent7)
    let wit7 : RelPV1Func 7 := relSndFn (relSndFn ent7)
    relPairFn (.comp M.transition (relVec5 (.proj 3) (.proj 4) (.proj 5) st7 ans7))
      (relPairFn (.comp M.npWitBound (relVec4 (.proj 3) (.proj 4) (.proj 5) st7))
        (.comp M.npCheck (relVec5 (.proj 3) (.proj 4) (.proj 5) st7 wit7)))
  have hstep_indep : ∀ cur' p1 p2,
      (evalRelPV1WithQueries stepBody S.toOracle (consEnv cur' (consEnv p1 (tailEnv loopArgs)))).2 =
      (evalRelPV1WithQueries stepBody S.toOracle (consEnv cur' (consEnv p2 (tailEnv loopArgs)))).2 := by
    intro cur' p1 p2
    have hcomp_eq : ∀ {ar : Nat} (F : RelPV1Func ar) (gs : Fin ar → RelPV1Func 7),
        (∀ j, evalRelPV1WithQueries (gs j) S.toOracle (consEnv cur' (consEnv p1 (tailEnv loopArgs))) =
          evalRelPV1WithQueries (gs j) S.toOracle (consEnv cur' (consEnv p2 (tailEnv loopArgs)))) →
        evalRelPV1WithQueries (.comp F gs) S.toOracle (consEnv cur' (consEnv p1 (tailEnv loopArgs))) =
        evalRelPV1WithQueries (.comp F gs) S.toOracle (consEnv cur' (consEnv p2 (tailEnv loopArgs))) := by
      intro ar F gs hgs; simp only [evalRelPV1WithQueries]
      have hseq :
          seqRelResults (fun j =>
            evalRelPV1WithQueries (gs j) S.toOracle (consEnv cur' (consEnv p1 (tailEnv loopArgs)))) =
          seqRelResults (fun j =>
            evalRelPV1WithQueries (gs j) S.toOracle (consEnv cur' (consEnv p2 (tailEnv loopArgs)))) := by
        congr 1; funext j; exact hgs j
      rw [hseq]
    have hi_e : evalRelPV1WithQueries (relSubFn (.proj 2) (relBitLenFn (.proj 0))) S.toOracle
        (consEnv cur' (consEnv p1 (tailEnv loopArgs))) =
        evalRelPV1WithQueries (relSubFn (.proj 2) (relBitLenFn (.proj 0))) S.toOracle
          (consEnv cur' (consEnv p2 (tailEnv loopArgs))) := by
      apply hcomp_eq; intro j; fin_cases j
      · rfl
      · apply hcomp_eq; intro j'; fin_cases j'; rfl
    have hent : evalRelPV1WithQueries (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))) S.toOracle
        (consEnv cur' (consEnv p1 (tailEnv loopArgs))) =
        evalRelPV1WithQueries (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))) S.toOracle
          (consEnv cur' (consEnv p2 (tailEnv loopArgs))) := by
      apply hcomp_eq; intro j; fin_cases j
      · rfl
      · exact hi_e
    have hst_e :
        evalRelPV1WithQueries (relFstFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))
          S.toOracle (consEnv cur' (consEnv p1 (tailEnv loopArgs))) =
        evalRelPV1WithQueries (relFstFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))
          S.toOracle (consEnv cur' (consEnv p2 (tailEnv loopArgs))) := by
      apply hcomp_eq; intro j; fin_cases j; exact hent
    have hsnd_e :
        evalRelPV1WithQueries (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))
          S.toOracle (consEnv cur' (consEnv p1 (tailEnv loopArgs))) =
        evalRelPV1WithQueries (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))
          S.toOracle (consEnv cur' (consEnv p2 (tailEnv loopArgs))) := by
      apply hcomp_eq; intro j; fin_cases j; exact hent
    have hans_e :
        evalRelPV1WithQueries
          (relFstFn (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0))))))
          S.toOracle (consEnv cur' (consEnv p1 (tailEnv loopArgs))) =
        evalRelPV1WithQueries
          (relFstFn (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0))))))
          S.toOracle (consEnv cur' (consEnv p2 (tailEnv loopArgs))) := by
      apply hcomp_eq; intro j; fin_cases j; exact hsnd_e
    have hwit_e :
        evalRelPV1WithQueries
          (relSndFn (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0))))))
          S.toOracle (consEnv cur' (consEnv p1 (tailEnv loopArgs))) =
        evalRelPV1WithQueries
          (relSndFn (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0))))))
          S.toOracle (consEnv cur' (consEnv p2 (tailEnv loopArgs))) := by
      apply hcomp_eq; intro j; fin_cases j; exact hsnd_e
    have hfull : evalRelPV1WithQueries stepBody S.toOracle (consEnv cur' (consEnv p1 (tailEnv loopArgs))) =
        evalRelPV1WithQueries stepBody S.toOracle (consEnv cur' (consEnv p2 (tailEnv loopArgs))) := by
      apply hcomp_eq; intro j; fin_cases j
      · apply hcomp_eq; intro j'; fin_cases j'
        · rfl
        · rfl
        · rfl
        · exact hst_e
        · exact hans_e
      · apply hcomp_eq; intro j'; fin_cases j'
        · apply hcomp_eq; intro j''; fin_cases j''
          · rfl
          · rfl
          · rfl
          · exact hst_e
        · apply hcomp_eq; intro j''; fin_cases j''
          · rfl
          · rfl
          · rfl
          · exact hst_e
          · exact hwit_e
    exact congrArg Prod.snd hfull
  have hstep_all : ∀ q ∈ (evalRelPV1WithQueries stepBody S.toOracle (consEnv cur (consEnv 0 (tailEnv loopArgs)))).2,
      HOPQueryDefined S q := by
    intro q hq; apply hdef q; unfold traceCheckFunc relPairFn
    apply mem_queries_comp_arg _ _ _ _ 1; apply mem_queries_comp_head; rw [hloop_args]
    exact mem_queries_lrn_step _ _ _ _ loopArgs hstep_indep i hi q hq
  set env7 := consEnv cur (consEnv 0 (tailEnv loopArgs))
  have hst7_v :
      evalRelPV1 S.toOracle
        (relFstFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0))))) env7 =
      fstNat (seqGetNat wc i) := by
    simp only [evalRelPV1_relFstFn, evalRelPV1_relSeqGetFn, evalRelPV1_relSubFn, evalRelPV1_relBitLenFn,
      evalRelPV1_proj, env7, loopArgs]
    exact congrArg (fun k => fstNat (seqGetNat wc k)) hi_eq
  have hans7_v :
      evalRelPV1 S.toOracle
        (relFstFn (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))) env7 =
      fstNat (sndNat (seqGetNat wc i)) := by
    simp only [evalRelPV1_relFstFn, evalRelPV1_relSndFn, evalRelPV1_relSeqGetFn, evalRelPV1_relSubFn,
      evalRelPV1_relBitLenFn, evalRelPV1_proj, env7, loopArgs]
    exact congrArg (fun k => fstNat (sndNat (seqGetNat wc k))) hi_eq
  have hwit7_v :
      evalRelPV1 S.toOracle
        (relSndFn (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))) env7 =
      sndNat (sndNat (seqGetNat wc i)) := by
    simp only [evalRelPV1_relSndFn, evalRelPV1_relSeqGetFn, evalRelPV1_relSubFn,
      evalRelPV1_relBitLenFn, evalRelPV1_proj, env7, loopArgs]
    exact congrArg (fun k => sndNat (sndNat (seqGetNat wc k))) hi_eq
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · apply hstep_all q; unfold stepBody relPairFn
    apply mem_queries_comp_arg _ _ _ _ 0; apply mem_queries_comp_head
    have : (fun j : Fin 5 => evalRelPV1 S.toOracle
        (relVec5 (.proj 3) (.proj 4) (.proj 5)
          (relFstFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))
          (relFstFn (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))) j) env7) =
        relVec5 c E u (fstNat (seqGetNat wc i)) (fstNat (sndNat (seqGetNat wc i))) := by
      funext j; fin_cases j
      · rfl
      · rfl
      · rfl
      · exact hst7_v
      · exact hans7_v
    rw [this]; exact hq
  · apply hstep_all q; unfold stepBody relPairFn
    apply mem_queries_comp_arg _ _ _ _ 1; apply mem_queries_comp_arg _ _ _ _ 0; apply mem_queries_comp_head
    have : (fun j : Fin 4 => evalRelPV1 S.toOracle
        (relVec4 (.proj 3) (.proj 4) (.proj 5)
          (relFstFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0))))) j) env7) =
        relVec4 c E u (fstNat (seqGetNat wc i)) := by
      funext j; fin_cases j
      · rfl
      · rfl
      · rfl
      · exact hst7_v
    rw [this]; exact hq
  · apply hstep_all q; unfold stepBody relPairFn
    apply mem_queries_comp_arg _ _ _ _ 1; apply mem_queries_comp_arg _ _ _ _ 1; apply mem_queries_comp_head
    have : (fun j : Fin 5 => evalRelPV1 S.toOracle
        (relVec5 (.proj 3) (.proj 4) (.proj 5)
          (relFstFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))
          (relSndFn (relSndFn (relSeqGetFn (.proj 6) (relSubFn (.proj 2) (relBitLenFn (.proj 0)))))) j) env7) =
        relVec5 c E u (fstNat (seqGetNat wc i)) (sndNat (sndNat (seqGetNat wc i))) := by
      funext j; fin_cases j
      · rfl
      · rfl
      · rfl
      · exact hst7_v
      · exact hwit7_v
    rw [this]; exact hq

private theorem hopPartialStruct_extends_trans {c : Nat} {H₁ H₂ H₃ : HOPPartialStruct c}
    (h12 : H₁.Extends H₂) (h23 : H₂.Extends H₃) : H₁.Extends H₃ :=
  ⟨fun x hx => h12.1 x (h23.1 x hx),
   fun x y b h => h12.2.1 x y b (h23.2.1 x y b h),
   fun x y h => h12.2.2 x y (h23.2.2 x y h)⟩

private def polyPow (P : PolyBound) : Nat → PolyBound
  | 0 => PolyBound.const 1
  | n + 1 => P.mul (polyPow P n)

private def histPolyAux (tLen lenStep : PolyBound) : Nat → PolyBound
  | 0 => (tLen.add (PolyBound.const 4)).max PolyBound.id
  | r + 1 =>
      let prev := histPolyAux tLen lenStep r
      let xBd := (lenStep.comp prev).max prev
      let zBd := (lenStep.comp xBd).max prev
      ((zBd.add zBd).add (PolyBound.const 4)).max prev

/-- **Theorem 14 (Syntactic `PV₁(α) + sPHP^{2t}_t(PV₂(α)) ⊬ HOP`, BKT '14 Theorem 14):**
For EVERY clocked `RelPV2Machine` `M`, oracle-free terms `eTerm, tTerm : RelPV1Term 1` with
`t(c) ≥ 1`, and adequate bounds `boundT, boundS`, there is NO `PV1AlphaSeqProof 2 []
[sphpPV2FixedDisjHOPForm M eTerm tTerm boundT boundS]`! Wired directly through live
`bkt14_cor7_pv1_student_teacher`, `bkt14_lem13_repaired`, and `bkt14_thm14_claim1_unique_child`. -/
theorem bkt14_thm14_pv1_sphp_pv2_unprovable_hop (M : RelPV2Machine) (eTerm tTerm : RelPV1Term 1)
    (boundT : RelPV1Term 2) (boundS : RelPV1Term 3)
    (he_pure : ∀ α β c, evalRelTerm α (fun _ => c) eTerm = evalRelTerm β (fun _ => c) eTerm)
    (ht_pure : ∀ α β c, evalRelTerm α (fun _ => c) tTerm = evalRelTerm β (fun _ => c) tTerm)
    (ht_pos : ∀ c, 1 ≤ c → 1 ≤ evalRelTerm (fun _ => 0) (fun _ => c) tTerm)
    (hbdS_ok : ∀ α c v x i y, 1 ≤ c → v < 2 * evalRelTerm α (fun _ => c) tTerm →
      let e := evalRelTerm α (fun _ => c) eTerm
      let u := fstNat (sndNat x)
      let wc := sndNat (sndNat x)
      i < M.numSteps α c e u →
      y ≤ evalRelPV1 α M.npWitBound (relVec4 c e u (fstNat (seqGetNat wc i))) →
      pairNat i y ≤ evalRelTerm α (consEnv x (relVec2 c v)) boundS) :
    IsEmpty (PV1AlphaSeqProof 2 [] [sphpPV2FixedDisjHOPForm M eTerm tTerm boundT boundS]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨ws, _, hwins, _⟩ := bkt14_cor7_pv1_student_teacher boundT boundS
    (sphpPV2FixedBody M eTerm tTerm) (sphpPV2FixedBody_isRelSigma0b M eTerm tTerm) π
  set k := ws.length
  let qBase : PolyBound :=
    (ws.map fun w => relQueryPoly (traceCheckFunc M eTerm boundT w)).foldl PolyBound.max (PolyBound.const 1)
  let lenStep : PolyBound :=
    ((ws.map fun w => relLenPoly w).foldl PolyBound.max PolyBound.id).max
      ((relLenPoly boundT.toFunc).max (relLenPoly boundS.toFunc))
  let histPoly : Nat → PolyBound := histPolyAux (relLenPoly tTerm.toFunc) lenStep
  let pPoly : PolyBound := (qBase.comp (histPoly k)).comp PolyBound.id
  let bigPoly : PolyBound :=
    (polyPow ((PolyBound.const 8).mul pPoly) (4 * k + 2)).mul
      (((PolyBound.const 4).mul (pPoly.mul pPoly)).add ((PolyBound.const 6).mul pPoly))
  obtain ⟨m, _, hm_lt⟩ := exists_poly_lt_two_pow bigPoly 4
  set c := 2 ^ m
  have hc1 : 1 ≤ c := Nat.one_le_two_pow
  set E := evalRelTerm (fun _ => 0) (fun _ => c) eTerm
  set T := evalRelTerm (fun _ => 0) (fun _ => c) tTerm
  have hT1 : 1 ≤ T := ht_pos c hc1
  set p := (qBase.comp (histPoly k)).eval (bitLen c)
  have hp1 : 1 ≤ p := PolyBound.eval_pos _ _
  have hp_le_poly : p ≤ pPoly.eval m := by
    have h1 := PolyBound.le_eval_comp (qBase.comp (histPoly k)) PolyBound.id m
    simpa only [pPoly, p, c, bitLen_two_pow, PolyBound.eval_id] using h1
  have hpolyPow_ge : ∀ (P : PolyBound) (n : Nat), (P.eval m) ^ n ≤ (polyPow P n).eval m := by
    intro P n; induction n with
    | zero => simp [polyPow, PolyBound.eval_const]
    | succ n' ih =>
        simp only [polyPow, PolyBound.eval_mul, Nat.pow_succ']
        exact Nat.mul_le_mul_left _ ih
  have hc_ge : (8 * p) ^ (4 * k + 2) * (4 * p * p + 6 * p) ≤ c := by
    have h8p : 8 * p ≤ ((PolyBound.const 8).mul pPoly).eval m := by
      rw [PolyBound.eval_mul, PolyBound.eval_const]
      have := Nat.mul_le_mul (by omega : 8 ≤ 8 + 1) hp_le_poly; linarith only [this]
    have hpow : (8 * p) ^ (4 * k + 2) ≤ (polyPow ((PolyBound.const 8).mul pPoly) (4 * k + 2)).eval m :=
      Nat.le_trans (Nat.pow_le_pow_left h8p _) (hpolyPow_ge _ _)
    have hq : 4 * p * p + 6 * p ≤
        (((PolyBound.const 4).mul (pPoly.mul pPoly)).add ((PolyBound.const 6).mul pPoly)).eval m := by
      have hadd := PolyBound.le_eval_add ((PolyBound.const 4).mul (pPoly.mul pPoly)) ((PolyBound.const 6).mul pPoly) m
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_mul,
        PolyBound.eval_const, PolyBound.eval_const] at hadd
      have h1 := Nat.mul_le_mul (by omega : 4 ≤ 4 + 1) (Nat.mul_le_mul hp_le_poly hp_le_poly)
      have h2 := Nat.mul_le_mul (by omega : 6 ≤ 6 + 1) hp_le_poly
      linarith only [hadd, h1, h2]
    have hmul := Nat.mul_le_mul hpow hq
    have hbig : bigPoly.eval m =
        (polyPow ((PolyBound.const 8).mul pPoly) (4 * k + 2)).eval m *
        (((PolyBound.const 4).mul (pPoly.mul pPoly)).add ((PolyBound.const 6).mul pPoly)).eval m :=
      PolyBound.eval_mul _ _ m
    omega
  cases hk0 : ws with
  | nil =>
      have h0 := hwins (fun _ => 0) (relVec2 c 0)
      rw [hk0] at h0; exact h0
  | cons w0 ws0 =>
      have hk_pos : 1 ≤ k := by simp [k, hk0]
      have hfold_max : ∀ (L : List PolyBound) (acc P : PolyBound), P ∈ L → ∀ n,
          P.eval n ≤ (L.foldl PolyBound.max acc).eval n := by
        intro L; induction L with
        | nil => intro _ _ h; cases h
        | cons u us ihu =>
            intro acc P hm n; simp only [List.foldl_cons]
            rcases List.mem_cons.mp hm with rfl | h'
            · exact Nat.le_trans (PolyBound.le_eval_max_right acc P n) (by
                have hmono : ∀ (M : List PolyBound) (a : PolyBound), a.eval n ≤ (M.foldl PolyBound.max a).eval n := by
                  intro M; induction M with
                  | nil => intro _; exact Nat.le_refl _
                  | cons b bs ihb =>
                      intro a; simp only [List.foldl_cons]
                      exact Nat.le_trans (PolyBound.le_eval_max_left a b n) (ihb _)
                exact hmono us _)
            · exact ihu _ P h' n
      have hhist_mono : ∀ r₁ r₂, r₁ ≤ r₂ → (histPoly r₁).eval (bitLen c) ≤ (histPoly r₂).eval (bitLen c) := by
        intro r₁ r₂ hle; induction hle with
        | refl => exact Nat.le_refl _
        | step _ ihh =>
            exact Nat.le_trans ihh (PolyBound.le_eval_max_right _ _ _)
      have hbl_v : ∀ v : Fin (2 * T), bitLen v.val ≤ (histPoly 0).eval (bitLen c) := fun v => by
        have hblT : bitLen T ≤ (relLenPoly tTerm.toFunc).eval (bitLen c) := by
          have h := relPV1_poly_bitLen (fun _ => 0) tTerm.toFunc (fun _ => c)
          have hmb : maxBitLen (fun _ : Fin 1 => c) = bitLen c :=
            Nat.le_antisymm (maxBitLen_le fun i => by fin_cases i; exact Nat.le_refl _)
              (bitLen_le_maxBitLen (fun _ : Fin 1 => c) 0)
          rw [hmb, evalRelPV1_termToFunc] at h; exact h
        have hbl2T : bitLen (2 * T) ≤ bitLen T + 1 := by
          cases hT0 : T with
          | zero => omega
          | succ t' => rw [bitLen]; simp [Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
        have h1 : bitLen v.val ≤ bitLen (2 * T) := bitLen_mono (Nat.le_of_lt v.isLt)
        have h2 := PolyBound.le_eval_max_left
          ((relLenPoly tTerm.toFunc).add (PolyBound.const 4)) PolyBound.id (bitLen c)
        have h3 := PolyBound.le_eval_add (relLenPoly tTerm.toFunc) (PolyBound.const 4) (bitLen c)
        rw [PolyBound.eval_const] at h3
        change bitLen v.val ≤ (histPolyAux (relLenPoly tTerm.toFunc) lenStep 0).eval (bitLen c)
        simp only [histPolyAux]; omega
      have hbl_c_h0 : bitLen c ≤ (histPoly 0).eval (bitLen c) := by
        have h1 := PolyBound.le_eval_max_right
          ((relLenPoly tTerm.toFunc).add (PolyBound.const 4)) PolyBound.id (bitLen c)
        rw [PolyBound.eval_id] at h1
        change bitLen c ≤ (histPolyAux (relLenPoly tTerm.toFunc) lenStep 0).eval (bitLen c)
        simp only [histPolyAux]; omega
      -- Advancing history by `z ≤ boundS(x, c, v)` preserves `bitLen (packKPTHist (z :: zs)) ≤ histPoly (r + 1)`.
      have hpack_step : ∀ (α : Oracle) (v : Fin (2 * T)) (zs : List Nat) (z : Nat),
          zs.length < k → bitLen (packKPTHist zs) ≤ (histPoly zs.length).eval (bitLen c) →
          let x := evalRelPV1 α (ws.getD zs.length w0) (consEnv (packKPTHist zs) (relVec2 c v.val))
          z ≤ evalRelTerm α (consEnv x (relVec2 c v.val)) boundS →
          bitLen (packKPTHist (z :: zs)) ≤ (histPoly (zs.length + 1)).eval (bitLen c) := by
        intro α v zs z hlt hbl_zs x hz_le
        have hr_lt : zs.length < ws.length := hlt
        have hw_mem : ws.getD zs.length w0 ∈ ws := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
          exact List.getElem_mem hr_lt
        have hmb_xs :
            maxBitLen (consEnv (packKPTHist zs) (relVec2 c v.val)) ≤ (histPoly zs.length).eval (bitLen c) := by
          apply maxBitLen_le; intro j; fin_cases j
          · exact hbl_zs
          · exact Nat.le_trans hbl_c_h0 (hhist_mono 0 _ (Nat.zero_le _))
          · exact Nat.le_trans (hbl_v v) (hhist_mono 0 _ (Nat.zero_le _))
        have hbl_x : bitLen x ≤ (lenStep.comp (histPoly zs.length)).eval (bitLen c) := by
          have h1 := relPV1_poly_bitLen α (ws.getD zs.length w0) (consEnv (packKPTHist zs) (relVec2 c v.val))
          have h2 : (relLenPoly (ws.getD zs.length w0)).eval (maxBitLen (consEnv (packKPTHist zs) (relVec2 c v.val))) ≤
              lenStep.eval (maxBitLen (consEnv (packKPTHist zs) (relVec2 c v.val))) :=
            Nat.le_trans (hfold_max _ _ _ (List.mem_map.mpr ⟨_, hw_mem, rfl⟩) _) (PolyBound.le_eval_max_left _ _ _)
          have h3 := PolyBound.eval_mono lenStep hmb_xs
          have h4 := PolyBound.le_eval_comp lenStep (histPoly zs.length) (bitLen c)
          exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))
        set xBd := (lenStep.comp (histPoly zs.length)).max (histPoly zs.length)
        have hmb_x : maxBitLen (consEnv x (relVec2 c v.val)) ≤ xBd.eval (bitLen c) := by
          apply maxBitLen_le; intro j; fin_cases j
          · exact Nat.le_trans hbl_x (PolyBound.le_eval_max_left _ _ _)
          · exact Nat.le_trans (Nat.le_trans hbl_c_h0 (hhist_mono 0 _ (Nat.zero_le _)))
              (PolyBound.le_eval_max_right _ _ _)
          · exact Nat.le_trans (Nat.le_trans (hbl_v v) (hhist_mono 0 _ (Nat.zero_le _)))
              (PolyBound.le_eval_max_right _ _ _)
        set zBd := (lenStep.comp xBd).max (histPoly zs.length)
        have hbl_z : bitLen z ≤ zBd.eval (bitLen c) := by
          have h1 : bitLen z ≤ bitLen (evalRelTerm α (consEnv x (relVec2 c v.val)) boundS) := bitLen_mono hz_le
          have h2 := relPV1_poly_bitLen α boundS.toFunc (consEnv x (relVec2 c v.val))
          rw [evalRelPV1_termToFunc] at h2
          have h3 : (relLenPoly boundS.toFunc).eval (maxBitLen (consEnv x (relVec2 c v.val))) ≤
              lenStep.eval (maxBitLen (consEnv x (relVec2 c v.val))) :=
            Nat.le_trans
              (PolyBound.le_eval_max_right (relLenPoly boundT.toFunc) (relLenPoly boundS.toFunc)
                (maxBitLen (consEnv x (relVec2 c v.val))))
              (PolyBound.le_eval_max_right ((ws.map fun w => relLenPoly w).foldl PolyBound.max PolyBound.id)
                ((relLenPoly boundT.toFunc).max (relLenPoly boundS.toFunc))
                (maxBitLen (consEnv x (relVec2 c v.val))))
          have h4 := PolyBound.eval_mono lenStep hmb_x
          have h5 := PolyBound.le_eval_comp lenStep xBd (bitLen c)
          exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5
            (PolyBound.le_eval_max_left _ _ _)))))
        have hbl_prev : bitLen (packKPTHist zs) ≤ zBd.eval (bitLen c) :=
          Nat.le_trans hbl_zs (PolyBound.le_eval_max_right _ _ _)
        have hpk := bitLen_pairNat_le z (packKPTHist zs)
        have hmx : max (bitLen z) (bitLen (packKPTHist zs)) ≤ zBd.eval (bitLen c) := max_le hbl_z hbl_prev
        have hfin := PolyBound.le_eval_max_left ((zBd.add zBd).add (PolyBound.const 4)) (histPoly zs.length) (bitLen c)
        have ha1 := PolyBound.le_eval_add (zBd.add zBd) (PolyBound.const 4) (bitLen c)
        have ha2 := PolyBound.le_eval_add zBd zBd (bitLen c)
        rw [PolyBound.eval_const] at ha1
        change bitLen (pairNat z (packKPTHist zs)) ≤
          (histPolyAux (relLenPoly tTerm.toFunc) lenStep (zs.length + 1)).eval (bitLen c)
        simp only [histPolyAux]
        change bitLen (pairNat z (packKPTHist zs)) ≤
          (((zBd.add zBd).add (PolyBound.const 4)).max (histPoly zs.length)).eval (bitLen c)
        omega
      -- Helper: advancing `KPTListWins` one step when Teacher plays `z`!
      have hkpt_step : ∀ (α : Oracle) (v : Fin (2 * T)) (zs : List Nat) (z : Nat),
          zs.length < k →
          KPTListWins α (relVec2 c v.val) boundT boundS (sphpPV2FixedBody M eTerm tTerm) (ws.drop zs.length) zs →
          let x := evalRelPV1 α (ws.getD zs.length w0) (consEnv (packKPTHist zs) (relVec2 c v.val))
          ((¬ (x ≤ evalRelTerm α (relVec2 c v.val) boundT) ∧ z = 0) ∨
            (x ≤ evalRelTerm α (relVec2 c v.val) boundT ∧
              z ≤ evalRelTerm α (consEnv x (relVec2 c v.val)) boundS ∧
              ¬ RelSat α (consEnv z (consEnv x (relVec2 c v.val))) (sphpPV2FixedBody M eTerm tTerm))) →
          KPTListWins α (relVec2 c v.val) boundT boundS (sphpPV2FixedBody M eTerm tTerm)
            (ws.drop (zs.length + 1)) (z :: zs) := by
        intro α v zs z hr_lt hw_kpt x hch
        have hdrop : ws.drop zs.length = ws.getD zs.length w0 :: ws.drop (zs.length + 1) := by
          rw [List.drop_eq_getElem_cons hr_lt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hr_lt, Option.getD_some]
        rw [hdrop] at hw_kpt
        simp only [KPTListWins] at hw_kpt
        rcases hw_kpt with ⟨hle, hall⟩ | hcont
        · exfalso
          rcases hch with ⟨hnot, _⟩ | ⟨_, hzle, hnsat⟩
          · exact hnot hle
          · exact hnsat (hall z hzle)
        · exact hcont z hch
      let ValidHist (S : HOPPartialStruct c) (v : Nat) (zs : List Nat) : Prop :=
        zs.length ≤ k ∧
        bitLen (packKPTHist zs) ≤ (histPoly zs.length).eval (bitLen c) ∧
        ∀ (Hfin : HOPPartialStruct c), Hfin.Extends S → (∀ x < c, x ∈ Hfin.chain) →
          KPTListWins Hfin.toOracle (relVec2 c v) boundT boundS
            (sphpPV2FixedBody M eTerm tTerm) (ws.drop zs.length) zs
      let GameWT (S : HOPPartialStruct c) (v : Nat) (zs : List Nat)
          (st : Option (Nat × List (Nat × Nat) × Nat)) : Prop :=
        match st with
        | none => True
        | some (u, tr, x) =>
            u < T ∧ zs.length < k ∧
            PV2TraceYesValid M S.toOracle c E u v tr ∧
            PV2TraceQueriesDefined M S E u tr ∧
            (∀ i y, ¬ IsDefinedTeacherNoRefutation M S E u tr i y) ∧
            (∀ (Hfin : HOPPartialStruct c), Hfin.Extends S →
              evalRelPV1 Hfin.toOracle (ws.getD zs.length w0) (consEnv (packKPTHist zs) (relVec2 c v)) = x ∧
              x ≤ evalRelTerm Hfin.toOracle (relVec2 c v) boundT ∧
              ∀ i y, IsDefinedTeacherNoRefutation M Hfin E u tr i y →
                pairNat i y ≤ evalRelTerm Hfin.toOracle (consEnv x (relVec2 c v)) boundS ∧
                ¬ RelSat Hfin.toOracle (consEnv (pairNat i y) (consEnv x (relVec2 c v)))
                    (sphpPV2FixedBody M eTerm tTerm))
      -- Helper: evaluating `sphpPV2FixedBody` on `Hfin` (where `1 ≤ c`, `v < 2 * T`) fails whenever
      -- `tag = 0` with `predQueryKey (fstNat u)` defined in `S`, OR `tag ≠ 0` with bad trace/No-refutation!
      have hbody_eval : ∀ (Hfin : HOPPartialStruct c) (v : Fin (2 * T)) (x z : Nat),
          RelSat Hfin.toOracle (consEnv z (consEnv x (relVec2 c v.val))) (sphpPV2FixedBody M eTerm tTerm) →
          let i := fstNat z; let y := sndNat z
          let tag := fstNat x; let u := fstNat (sndNat x); let wc := sndNat (sndNat x)
          let mN := M.numSteps Hfin.toOracle c E u
          (tag = 0 ∧ RelSat Hfin.toOracle (consEnv u (fun _ => c)) hopBody) ∨
          (tag ≠ 0 ∧ u < T ∧
            fstNat (seqGetNat wc 0) = evalRelPV1 Hfin.toOracle M.initState (relVec3 c E u) ∧
            evalRelPV1 Hfin.toOracle M.output (relVec4 c E u (fstNat (seqGetNat wc mN))) = v.val ∧
            (i < mN →
              let ent := seqGetNat wc i
              let st := fstNat ent; let ans := fstNat (sndNat ent); let wit := sndNat (sndNat ent)
              ans ≤ 1 ∧
              fstNat (seqGetNat wc (i + 1)) = evalRelPV1 Hfin.toOracle M.transition (relVec5 c E u st ans) ∧
              (ans = 1 → wit ≤ evalRelPV1 Hfin.toOracle M.npWitBound (relVec4 c E u st) ∧
                evalRelPV1 Hfin.toOracle M.npCheck (relVec5 c E u st wit) ≠ 0) ∧
              (ans = 0 → y ≤ evalRelPV1 Hfin.toOracle M.npWitBound (relVec4 c E u st) →
                evalRelPV1 Hfin.toOracle M.npCheck (relVec5 c E u st y) = 0))) := by
        intro Hfin v x z hsat
        set env := consEnv z (consEnv x (relVec2 c v.val))
        have he0 : env 0 = z := rfl; have he1 : env 1 = x := rfl
        have he2 : env 2 = c := rfl; have he3 : env 3 = v.val := rfl
        have heE : evalRelTerm Hfin.toOracle env (eTerm.subst fun _ => .var 2) = E := by
          rw [evalRelTerm_subst]
          have : (fun _ : Fin 1 => evalRelTerm Hfin.toOracle env (.var 2)) = fun _ => c := by funext j; rfl
          rw [this, he_pure Hfin.toOracle (fun _ => 0) c]
        have heT : evalRelTerm Hfin.toOracle env (tTerm.subst fun _ => .var 2) = T := by
          rw [evalRelTerm_subst]
          have : (fun _ : Fin 1 => evalRelTerm Hfin.toOracle env (.var 2)) = fun _ => c := by funext j; rfl
          rw [this, ht_pure Hfin.toOracle (fun _ => 0) c]
        simp only [sphpPV2FixedBody, RelSat, relLtForm, evalRelTerm_succ, evalRelTerm_zero,
          evalRelTerm_one, evalRelTerm_s0, evalRelTerm_fst, evalRelTerm_snd, evalRelTerm_seqGet,
          evalRelTerm, he0, he1, he2, he3, heT] at hsat
        rcases hsat with (hc0 | hvge) | hhop | hpv2
        · omega
        · have := v.isLt; omega
        · left; refine ⟨hhop.1, ?_⟩
          have hsub := (relSat_subst Hfin.toOracle
            (relVec2 (relFstTerm (relSndTerm (.var 1 : RelPV1Term 4))) (.var 2 : RelPV1Term 4))
            env hopBody).mp hhop.2
          have hvec : (fun j : Fin 2 => evalRelTerm Hfin.toOracle env
              (relVec2 (relFstTerm (relSndTerm (.var 1 : RelPV1Term 4))) (.var 2 : RelPV1Term 4) j)) =
              consEnv (fstNat (sndNat x)) (fun _ => c) := by
            funext j; fin_cases j <;> simp [evalRelTerm_fst, evalRelTerm_snd, evalRelTerm, he1, he2, consEnv]
          rwa [hvec] at hsub
        · right
          have hv3_eq : (fun j : Fin 3 => evalRelTerm Hfin.toOracle env
              (relVec3 (.var 2) (eTerm.subst fun _ => .var 2) (relFstTerm (relSndTerm (.var 1))) j)) =
              relVec3 c E (fstNat (sndNat x)) := by
            funext j; fin_cases j <;> simp [evalRelTerm, evalRelTerm_fst, evalRelTerm_snd, he1, he2, heE]
          have hm_eq : evalRelPV1 Hfin.toOracle (relBitLenFn M.queryBound)
              (fun j : Fin 3 => evalRelTerm Hfin.toOracle env
                (relVec3 (.var 2) (eTerm.subst fun _ => .var 2) (relFstTerm (relSndTerm (.var 1))) j)) =
              M.numSteps Hfin.toOracle c E (fstNat (sndNat x)) := by
            rw [hv3_eq]; simp [RelPV2Machine.numSteps, evalRelPV1_relBitLenFn]
          have hv4m : (fun j : Fin 4 => evalRelTerm Hfin.toOracle env
              (relVec4 (.var 2) (eTerm.subst fun _ => .var 2) (relFstTerm (relSndTerm (.var 1)))
                (relFstTerm (relSeqGetTerm (relSndTerm (relSndTerm (.var 1)))
                  (.app (relBitLenFn M.queryBound)
                    (relVec3 (.var 2) (eTerm.subst fun _ => .var 2) (relFstTerm (relSndTerm (.var 1))))))) j)) =
              relVec4 c E (fstNat (sndNat x))
                (fstNat (seqGetNat (sndNat (sndNat x)) (M.numSteps Hfin.toOracle c E (fstNat (sndNat x))))) := by
            funext j; fin_cases j <;>
              simp [evalRelTerm, evalRelTerm_fst, evalRelTerm_snd, evalRelTerm_seqGet, he1, he2, heE, hm_eq]
          have hv4i : (fun j : Fin 4 => evalRelTerm Hfin.toOracle env
              (relVec4 (.var 2) (eTerm.subst fun _ => .var 2) (relFstTerm (relSndTerm (.var 1)))
                (relFstTerm (relSeqGetTerm (relSndTerm (relSndTerm (.var 1))) (relFstTerm (.var 0)))) j)) =
              relVec4 c E (fstNat (sndNat x)) (fstNat (seqGetNat (sndNat (sndNat x)) (fstNat z))) := by
            funext j; fin_cases j <;>
              simp [evalRelTerm, evalRelTerm_fst, evalRelTerm_snd, evalRelTerm_seqGet, he0, he1, he2, heE]
          have hv5a : (fun j : Fin 5 => evalRelTerm Hfin.toOracle env
              (relVec5 (.var 2) (eTerm.subst fun _ => .var 2) (relFstTerm (relSndTerm (.var 1)))
                (relFstTerm (relSeqGetTerm (relSndTerm (relSndTerm (.var 1))) (relFstTerm (.var 0))))
                (relFstTerm (relSndTerm (relSeqGetTerm (relSndTerm (relSndTerm (.var 1))) (relFstTerm (.var 0))))) j)) =
              relVec5 c E (fstNat (sndNat x)) (fstNat (seqGetNat (sndNat (sndNat x)) (fstNat z)))
                (fstNat (sndNat (seqGetNat (sndNat (sndNat x)) (fstNat z)))) := by
            funext j; fin_cases j <;>
              simp [evalRelTerm, evalRelTerm_fst, evalRelTerm_snd, evalRelTerm_seqGet, he0, he1, he2, heE]
          have hv5w : (fun j : Fin 5 => evalRelTerm Hfin.toOracle env
              (relVec5 (.var 2) (eTerm.subst fun _ => .var 2) (relFstTerm (relSndTerm (.var 1)))
                (relFstTerm (relSeqGetTerm (relSndTerm (relSndTerm (.var 1))) (relFstTerm (.var 0))))
                (relSndTerm (relSndTerm (relSeqGetTerm (relSndTerm (relSndTerm (.var 1))) (relFstTerm (.var 0))))) j)) =
              relVec5 c E (fstNat (sndNat x)) (fstNat (seqGetNat (sndNat (sndNat x)) (fstNat z)))
                (sndNat (sndNat (seqGetNat (sndNat (sndNat x)) (fstNat z)))) := by
            funext j; fin_cases j <;>
              simp [evalRelTerm, evalRelTerm_fst, evalRelTerm_snd, evalRelTerm_seqGet, he0, he1, he2, heE]
          have hv5y : (fun j : Fin 5 => evalRelTerm Hfin.toOracle env
              (relVec5 (.var 2) (eTerm.subst fun _ => .var 2) (relFstTerm (relSndTerm (.var 1)))
                (relFstTerm (relSeqGetTerm (relSndTerm (relSndTerm (.var 1))) (relFstTerm (.var 0))))
                (relSndTerm (.var 0)) j)) =
              relVec5 c E (fstNat (sndNat x)) (fstNat (seqGetNat (sndNat (sndNat x)) (fstNat z))) (sndNat z) := by
            funext j; fin_cases j <;>
              simp [evalRelTerm, evalRelTerm_fst, evalRelTerm_snd, evalRelTerm_seqGet, he0, he1, he2, heE]
          rw [hm_eq, hv3_eq, hv4m, hv4i, hv5a, hv5w, hv5y] at hpv2
          exact ⟨hpv2.1, by omega, hpv2.2.2.1, hpv2.2.2.2.1, fun hi => hpv2.2.2.2.2 (by omega)⟩
      -- Main `4 * k + 1`-stage induction on `ℓ`:
      have hstage : ∀ ℓ ≤ 4 * k + 1,
          ∃ (S : HOPPartialStruct c) (R : List Nat)
            (zsOf : Fin (2 * T) → List Nat)
            (wtOf : Fin (2 * T) → Option (Nat × List (Nat × Nat) × Nat)),
            R.Nodup ∧ (∀ x ∈ R, x < c) ∧ (∀ x ∈ R, x ∉ S.chain) ∧
            (∀ x < c, x ∈ R ∨ x ∈ S.chain) ∧
            (8 * p) ^ (4 * k + 1 - ℓ) * (4 * p * p + 6 * p) ≤ R.length ∧
            (∀ v : Fin (2 * T), ValidHist S v.val (zsOf v) ∧ GameWT S v.val (zsOf v) (wtOf v)) ∧
            ℓ * T ≤ 2 * ((List.finRange (2 * T)).map fun v =>
              (zsOf v).length + if (wtOf v).isSome then 1 else 0).sum := by
        intro ℓ hℓ; induction ℓ with
        | zero =>
            refine ⟨⟨[], List.nodup_nil, fun _ h => nomatch h⟩, List.range c,
              fun _ => [], fun _ => none, List.nodup_range,
              (fun _ hx => List.mem_range.mp hx), (fun _ _ h => nomatch h),
              (fun x hx => Or.inl (List.mem_range.mpr hx)), ?_, fun v => ⟨⟨Nat.zero_le k, ?_, ?_⟩, trivial⟩,
              by simp⟩
            · have hle : (8 * p) ^ (4 * k + 1) * (4 * p * p + 6 * p) ≤
                  (8 * p) ^ (4 * k + 2) * (4 * p * p + 6 * p) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
              simpa using Nat.le_trans hle hc_ge
            · simp only [packKPTHist, List.length_nil, bitLen_zero]; exact Nat.zero_le _
            · intro Hfin _ _; simpa using hwins Hfin.toOracle (relVec2 c v.val)
        | succ ℓ' ih =>
            obtain ⟨S, R, zsOf, wtOf, hRnd, hRrng, hRdisj, hRcov, hRsz, hGames, hPot⟩ :=
              ih (Nat.le_of_succ_le hℓ)
            have hlt_k : ∀ v : Fin (2 * T), (zsOf v).length < k := fun v => by
              by_contra hge
              have heq : (zsOf v).length = k := Nat.le_antisymm (hGames v).1.1 (by omega)
              have hfin := (hGames v).1.2.2 S.extendTotal
                (hopPartialStruct_extends_of_isSuffixOf (hopPartialStruct_isSuffixOf_extendTotal S))
                (hopPartialStruct_extendTotal_spec S).2.1
              rw [heq, List.drop_eq_nil_of_le (Nat.le_refl k)] at hfin; cases hfin
            let wsGames : List (Fin (2 * T)) := (List.finRange (2 * T)).filter fun v => (wtOf v).isNone
            have hws_ge_T : T ≤ wsGames.length := by
              let wtGames := (List.finRange (2 * T)).filter fun v => (wtOf v).isSome
              have hpart : wtGames.length + wsGames.length = 2 * T := by
                have h1 := list_weight_filter_compl (fun _ => 1) (List.finRange (2 * T)) (fun v => (wtOf v).isSome)
                simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one, List.length_finRange] at h1
                have heq : ((List.finRange (2 * T)).filter fun v => !(wtOf v).isSome) = wsGames := by
                  apply List.filter_congr; intro v _; cases wtOf v <;> rfl
                rw [heq] at h1; exact h1
              have hinj : ∀ v₁ ∈ wtGames, ∀ v₂ ∈ wtGames,
                  (wtOf v₁).map Prod.fst = (wtOf v₂).map Prod.fst → v₁ = v₂ := by
                intro v₁ hv₁ v₂ hv₂ hequ
                cases hw1 : wtOf v₁ with
                | none => have := (List.mem_filter.mp hv₁).2; rw [hw1] at this; cases this
                | some t1 =>
                    cases hw2 : wtOf v₂ with
                    | none => have := (List.mem_filter.mp hv₂).2; rw [hw2] at this; cases this
                    | some t2 =>
                        rw [hw1, hw2] at hequ; simp only [Option.map_some, Option.some.injEq] at hequ
                        have hg1 := (hGames v₁).2; rw [hw1] at hg1
                        have hg2 := (hGames v₂).2; rw [hw2] at hg2
                        rcases t1 with ⟨u1, tr1, x1⟩; rcases t2 with ⟨u2, tr2, x2⟩
                        dsimp only at hequ hg1 hg2; subst hequ
                        exact Fin.ext (bkt14_thm14_claim1_unique_child M S hg1.2.2.1 hg2.2.2.1
                          hg1.2.2.2.1 hg2.2.2.2.1 hg1.2.2.2.2.1 hg2.2.2.2.2.1)
              have hsub : (wtGames.map fun v => (wtOf v).map Prod.fst).Subperm ((List.range T).map some) := by
                apply List.Nodup.subperm
                · exact ((List.nodup_finRange (2 * T)).filter _).map_on fun v₁ hv₁ v₂ hv₂ h => hinj v₁ hv₁ v₂ hv₂ h
                · intro o ho; rcases List.mem_map.mp ho with ⟨v, hv, rfl⟩
                  cases hwv : wtOf v with
                  | none => have := (List.mem_filter.mp hv).2; rw [hwv] at this; cases this
                  | some t =>
                      have hgv := (hGames v).2; rw [hwv] at hgv
                      exact List.mem_map.mpr ⟨t.1, List.mem_range.mpr hgv.1, rfl⟩
              have hwt_le : wtGames.length ≤ T := by
                have h1 := hsub.length_le; simp [List.length_map, List.length_range] at h1; exact h1
              omega
            let mkMach (v : Fin (2 * T)) : WeightedHOPMachine c :=
              ⟨1, 3, traceCheckFunc M eTerm boundT (ws.getD (zsOf v).length w0),
                consEnv (packKPTHist (zsOf v)) (relVec2 c v.val)⟩
            let X : List (WeightedHOPMachine c) := wsGames.map mkMach
            have hRm : 4 * p * p + 6 * p - 2 ≤ R.length := by
              have h1 : 1 ≤ (8 * p) ^ (4 * k + 1 - ℓ') := Nat.one_le_pow _ _ (by omega)
              have h2 : 1 * (4 * p * p + 6 * p) ≤ (8 * p) ^ (4 * k + 1 - ℓ') * (4 * p * p + 6 * p) :=
                Nat.mul_le_mul_right _ h1
              omega
            have hXq : ∀ A ∈ X, ∀ (πp : List Nat) (hπp : πp ∈ allPerms R),
                (evalRelPV1WithQueries A.func
                  (prependPerm S R hRnd hRrng hRdisj πp hπp).toOracle A.args).2.length ≤ p := by
              intro A hA πp hπp
              rcases List.mem_map.mp hA with ⟨v, _, rfl⟩
              have hr_lt : (zsOf v).length < ws.length := hlt_k v
              have hw_mem : ws.getD (zsOf v).length w0 ∈ ws := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
                exact List.getElem_mem hr_lt
              have hq1 := relPV1_query_count_bound (prependPerm S R hRnd hRrng hRdisj πp hπp).toOracle
                (traceCheckFunc M eTerm boundT (ws.getD (zsOf v).length w0))
                (consEnv (packKPTHist (zsOf v)) (relVec2 c v.val))
              have hq2 : (relQueryPoly (traceCheckFunc M eTerm boundT (ws.getD (zsOf v).length w0))).eval
                  (maxBitLen (consEnv (packKPTHist (zsOf v)) (relVec2 c v.val))) ≤
                  qBase.eval (maxBitLen (consEnv (packKPTHist (zsOf v)) (relVec2 c v.val))) :=
                hfold_max (ws.map fun w => relQueryPoly (traceCheckFunc M eTerm boundT w))
                  (PolyBound.const 1)
                  (relQueryPoly (traceCheckFunc M eTerm boundT (ws.getD (zsOf v).length w0)))
                  (List.mem_map.mpr ⟨ws.getD (zsOf v).length w0, hw_mem, rfl⟩)
                  (maxBitLen (consEnv (packKPTHist (zsOf v)) (relVec2 c v.val)))
              have hmb_le :
                  maxBitLen (consEnv (packKPTHist (zsOf v)) (relVec2 c v.val)) ≤ (histPoly k).eval (bitLen c) := by
                apply maxBitLen_le; intro j; fin_cases j
                · exact Nat.le_trans (hGames v).1.2.1 (hhist_mono _ k (hGames v).1.1)
                · exact Nat.le_trans hbl_c_h0 (hhist_mono 0 k (Nat.zero_le k))
                · exact Nat.le_trans (hbl_v v) (hhist_mono 0 k (Nat.zero_le k))
              exact Nat.le_trans hq1 (Nat.le_trans hq2 (Nat.le_trans (PolyBound.eval_mono qBase hmb_le)
                (PolyBound.le_eval_comp qBase (histPoly k) (bitLen c))))
            obtain ⟨S_minus, S_new, Y, hSm_nd, hSm_sub, hSm_len, hsuf_new, hSm_nin, hSm_cov, hSnew_sub,
              hY_sublist, hY_wt, hY_def⟩ :=
              bkt14_lem13_repaired S R hRnd hRrng hRdisj hRcov hp1 hRm X hXq
            have hext_new : S_new.Extends S := hopPartialStruct_extends_of_isSuffixOf hsuf_new
            classical
            let isReady (v : Fin (2 * T)) : Bool :=
              decide (∀ q ∈ (evalRelPV1WithQueries (mkMach v).func S_new.toOracle (mkMach v).args).2,
                HOPQueryDefined S_new q)
            let YGames := wsGames.filter isReady
            have hYGames_ge : T ≤ 2 * YGames.length := by
              have hwtX : totalMachineWeight X = wsGames.length := by
                simp only [totalMachineWeight, X, List.map_map]
                have : (WeightedHOPMachine.weight ∘ mkMach) = fun _ => 1 := rfl
                rw [this]; simp
              have hmk_inj : ∀ v₁ v₂ : Fin (2 * T), mkMach v₁ = mkMach v₂ → v₁ = v₂ := by
                intro v₁ v₂ h
                have hproj : ∀ (A B : WeightedHOPMachine c), A = B →
                    (h1 : A.arity = 3) → (h2 : B.arity = 3) →
                    A.args (h1 ▸ (2 : Fin 3)) = B.args (h2 ▸ (2 : Fin 3)) := by
                  rintro ⟨w1, a1, f1, x1⟩ ⟨w2, a2, f2, x2⟩ hEq h1 _
                  cases hEq; cases h1; rfl
                exact Fin.ext (hproj (mkMach v₁) (mkMach v₂) h rfl rfl)
              have hX_nd : X.Nodup := ((List.nodup_finRange (2 * T)).filter _).map hmk_inj
              have hY_nd : Y.Nodup := hY_sublist.nodup hX_nd
              have hsubY : Y.Subperm (YGames.map mkMach) := by
                apply List.Nodup.subperm hY_nd; intro A hAY
                rcases List.mem_map.mp (hY_sublist.subset hAY) with ⟨v, hv, rfl⟩
                exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true (hY_def _ hAY)⟩, rfl⟩
              have hY_eq : totalMachineWeight Y = Y.length := by
                have hgen : ∀ L : List (WeightedHOPMachine c), (∀ A ∈ L, A.weight = 1) →
                    (L.map WeightedHOPMachine.weight).sum = L.length := by
                  intro L; induction L with
                  | nil => intro _; simp
                  | cons a as iha =>
                      intro h; simp only [List.map_cons, List.sum_cons, List.length_cons,
                        h a List.mem_cons_self, iha fun b hb => h b (List.mem_cons_of_mem _ hb)]
                      omega
                exact hgen Y fun A hA => by rcases List.mem_map.mp (hY_sublist.subset hA) with ⟨_, _, rfl⟩; rfl
              have hle := hsubY.length_le; rw [List.length_map] at hle; omega
            -- Construct the updated `(zsOf' v, wtOf' v)` per `v : Fin (2 * T)`!
            have hstep_v : ∀ v : Fin (2 * T),
                ∃ (zs' : List Nat) (wt' : Option (Nat × List (Nat × Nat) × Nat)),
                  ValidHist S_new v.val zs' ∧ GameWT S_new v.val zs' wt' ∧
                  (zsOf v).length + (if (wtOf v).isSome then 1 else 0) + (if v ∈ YGames then 1 else 0) ≤
                    zs'.length + (if wt'.isSome then 1 else 0) := by
              intro v
              by_cases hvY : v ∈ YGames
              · have hvWS : (wtOf v).isNone = true := (List.mem_filter.mp (List.mem_filter.mp hvY).1).2
                have hwt_none : wtOf v = none := Option.isNone_iff_eq_none.mp hvWS
                have hdef_v : ∀ q ∈ (evalRelPV1WithQueries (mkMach v).func S_new.toOracle (mkMach v).args).2,
                    HOPQueryDefined S_new q := of_decide_eq_true (List.mem_filter.mp hvY).2
                obtain ⟨hbdT_d, hw_d, hpred_d, hqb_d, hinit_d, hout_d, hsteps_d⟩ :=
                  traceCheckFunc_queries_defined M eTerm boundT (ws.getD (zsOf v).length w0) S_new
                    (packKPTHist (zsOf v)) v.val he_pure hdef_v
                set x := evalRelPV1 S_new.toOracle (ws.getD (zsOf v).length w0)
                  (consEnv (packKPTHist (zsOf v)) (relVec2 c v.val))
                set bdT := evalRelTerm S_new.toOracle (relVec2 c v.val) boundT
                have hx_ext : ∀ (Hfin : HOPPartialStruct c), Hfin.Extends S_new →
                    evalRelPV1 Hfin.toOracle (ws.getD (zsOf v).length w0)
                      (consEnv (packKPTHist (zsOf v)) (relVec2 c v.val)) = x := fun Hfin hext =>
                  congrArg Prod.fst (relPV1_oracle_locality _ S_new.toOracle Hfin.toOracle _
                    fun q hq => (hopQuery_answer_extends hext (hw_d q hq)).1.symm).symm
                have hbdT_ext : ∀ (Hfin : HOPPartialStruct c), Hfin.Extends S_new →
                    evalRelTerm Hfin.toOracle (relVec2 c v.val) boundT = bdT := fun Hfin hext => by
                  dsimp only [bdT]
                  rw [← evalRelPV1_termToFunc, ← evalRelPV1_termToFunc]
                  exact congrArg Prod.fst (relPV1_oracle_locality _ S_new.toOracle Hfin.toOracle _
                    fun q hq => (hopQuery_answer_extends hext (hbdT_d q hq)).1.symm).symm
                by_cases hx_le : x ≤ bdT
                · set tag := fstNat x; set u := fstNat (sndNat x); set wc := sndNat (sndNat x)
                  by_cases htag0 : tag = 0
                  · -- `tag = 0`: `HOP` witness `u` is FALSE on every total `Hfin.Extends S_new`; Teacher plays `z = 0`!
                    refine ⟨0 :: zsOf v, none, ⟨hlt_k v, hpack_step S_new.toOracle v (zsOf v) 0 (hlt_k v)
                      (hGames v).1.2.1 (Nat.zero_le _), fun Hfin hext htot => ?_⟩, trivial,
                      by simp [hwt_none, hvY]⟩
                    apply hkpt_step Hfin.toOracle v (zsOf v) 0 (hlt_k v)
                      ((hGames v).1.2.2 Hfin (hopPartialStruct_extends_trans hext hext_new) htot)
                    right; rw [hx_ext Hfin hext, hbdT_ext Hfin hext]
                    refine ⟨hx_le, Nat.zero_le _, fun hsat => ?_⟩
                    rcases hbody_eval Hfin v x 0 hsat with ⟨_, hhop⟩ | ⟨hne, _⟩
                    · have hno_w := hopPartialStruct_total_no_hopWitness Hfin htot u
                        (hopQuery_answer_extends hext hpred_d).2
                      -- Direct unpack of `RelSat Hfin.toOracle (consEnv u (fun _ => c)) hopBody`!
                      have hsat_u : ¬ IsHOPWitness c Hfin.toTwoOracle.leq Hfin.toTwoOracle.pred u := hno_w
                      have hleq_u : ∀ a b, Nat.min (encodeTwoOracle Hfin.toTwoOracle (leqQueryKey a b)) 1 = 1 ↔
                          Hfin.toTwoOracle.leq a b = true := fun a b => by
                        rw [encodeTwoOracle_leq]; cases Hfin.toTwoOracle.leq a b <;> simp
                      have hnot_b : ∀ b : Bool, (¬ b = true) ↔ b = false := fun b => by cases b <;> simp
                      change RelSat Hfin.toOracle (consEnv u (fun _ => c)) hopBody at hhop
                      have hc1_v : consEnv u (fun _ : Fin 1 => c) 1 = c := rfl
                      simp only [hopBody, relLtForm, relLeqOrderForm, relStrictOrderForm, RelSat,
                        evalRelTerm_relLeqTerm, evalRelTerm_relPredTermQ, HOPPartialStruct.toOracle,
                        encodeTwoOracle_pred, evalRelTerm_succ, evalRelTerm_zero, evalRelTerm_one,
                        evalRelTerm_fst, evalRelTerm_snd, evalRelTerm, consEnv_zero, hc1_v, hleq_u] at hhop
                      simp only [hnot_b] at hhop
                      rcases hhop with hc0 | h1 | h2 | h3 | h4 | h5 | h6
                      · omega
                      · exact hsat_u (Or.inl ⟨by omega, h1.2⟩)
                      · exact hsat_u (Or.inr (Or.inl ⟨by omega, by omega, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩))
                      · exact hsat_u (Or.inr (Or.inr (Or.inl
                          ⟨by omega, by omega, by omega, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩)))
                      · exact hsat_u (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h4.2.2⟩))))
                      · apply hsat_u; right; right; right; right; left; refine ⟨by omega, ?_⟩
                        by_cases hlt : Hfin.toTwoOracle.pred (fstNat u) < c
                        · have hm :
                              Nat.min (Hfin.toTwoOracle.pred (fstNat u)) c = Hfin.toTwoOracle.pred (fstNat u) := by
                            simp only [Nat.min_def]; split_ifs <;> omega
                          rw [hm] at h5; exact h5.2
                        · exact Or.inl (by omega)
                      · by_cases hlt : Hfin.toTwoOracle.pred (fstNat u) < c
                        · have hm :
                              Nat.min (Hfin.toTwoOracle.pred (fstNat u)) c = Hfin.toTwoOracle.pred (fstNat u) := by
                            simp only [Nat.min_def]; split_ifs <;> omega
                          rw [hm] at h6
                          exact hsat_u (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                            ⟨by omega, by omega, h6.2.2.1.1, h6.2.2.1.2, h6.2.2.2.1, h6.2.2.2.2⟩)))))
                        · exact hsat_u (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))
                    · exact hne htag0
                  · -- `tag ≠ 0`: check syntactic `PV₂` trace `tr := decodePV2Trace mN wc`!
                    set mN := M.numSteps S_new.toOracle c E u
                    set tr := decodePV2Trace mN wc
                    have hmN_ext : ∀ (Hfin : HOPPartialStruct c), Hfin.Extends S_new →
                        M.numSteps Hfin.toOracle c E u = mN := fun Hfin hext => by
                      simp only [RelPV2Machine.numSteps, mN]
                      exact congrArg (bitLen ∘ Prod.fst) (relPV1_oracle_locality _ S_new.toOracle Hfin.toOracle _
                        fun q hq => (hopQuery_answer_extends hext (hqb_d q hq)).1.symm).symm
                    have hinit_ext : ∀ (Hfin : HOPPartialStruct c), Hfin.Extends S_new →
                        evalRelPV1 Hfin.toOracle M.initState (relVec3 c E u) =
                        evalRelPV1 S_new.toOracle M.initState (relVec3 c E u) := fun Hfin hext =>
                      congrArg Prod.fst (relPV1_oracle_locality _ S_new.toOracle Hfin.toOracle _
                        fun q hq => (hopQuery_answer_extends hext (hinit_d q hq)).1.symm).symm
                    have hout_ext : ∀ (Hfin : HOPPartialStruct c), Hfin.Extends S_new →
                        evalRelPV1 Hfin.toOracle M.output (relVec4 c E u (fstNat (seqGetNat wc mN))) =
                        evalRelPV1 S_new.toOracle M.output (relVec4 c E u (fstNat (seqGetNat wc mN))) := by
                      intro Hfin hext
                      exact congrArg Prod.fst (relPV1_oracle_locality _ S_new.toOracle Hfin.toOracle _
                        fun q hq => (hopQuery_answer_extends hext (hout_d q hq)).1.symm).symm
                    have hstep_ext : ∀ (Hfin : HOPPartialStruct c) (i : Nat), Hfin.Extends S_new → i < mN →
                        let ent := seqGetNat wc i
                        let st := fstNat ent; let ans := fstNat (sndNat ent); let wit := sndNat (sndNat ent)
                        evalRelPV1 Hfin.toOracle M.transition (relVec5 c E u st ans) =
                          evalRelPV1 S_new.toOracle M.transition (relVec5 c E u st ans) ∧
                        evalRelPV1 Hfin.toOracle M.npWitBound (relVec4 c E u st) =
                          evalRelPV1 S_new.toOracle M.npWitBound (relVec4 c E u st) ∧
                        evalRelPV1 Hfin.toOracle M.npCheck (relVec5 c E u st wit) =
                          evalRelPV1 S_new.toOracle M.npCheck (relVec5 c E u st wit) := fun Hfin i hext hi =>
                      ⟨congrArg Prod.fst (relPV1_oracle_locality _ S_new.toOracle Hfin.toOracle _
                          fun q hq => (hopQuery_answer_extends hext ((hsteps_d i hi).1 q hq)).1.symm).symm,
                       congrArg Prod.fst (relPV1_oracle_locality _ S_new.toOracle Hfin.toOracle _
                          fun q hq => (hopQuery_answer_extends hext ((hsteps_d i hi).2.1 q hq)).1.symm).symm,
                       congrArg Prod.fst (relPV1_oracle_locality _ S_new.toOracle Hfin.toOracle _
                          fun q hq => (hopQuery_answer_extends hext ((hsteps_d i hi).2.2 q hq)).1.symm).symm⟩
                    by_cases hsyn : u < T ∧
                        fstNat (seqGetNat wc 0) = evalRelPV1 S_new.toOracle M.initState (relVec3 c E u) ∧
                        evalRelPV1 S_new.toOracle M.output (relVec4 c E u (fstNat (seqGetNat wc mN))) = v.val ∧
                        ∀ i < mN,
                          let ent := seqGetNat wc i
                          let st := fstNat ent; let ans := fstNat (sndNat ent); let wit := sndNat (sndNat ent)
                          ans ≤ 1 ∧
                          fstNat (seqGetNat wc (i + 1)) =
                                evalRelPV1 S_new.toOracle M.transition (relVec5 c E u st ans) ∧
                          (ans = 1 → wit ≤ evalRelPV1 S_new.toOracle M.npWitBound (relVec4 c E u st) ∧
                            evalRelPV1 S_new.toOracle M.npCheck (relVec5 c E u st wit) ≠ 0)
                    · -- Syntactically valid! Verify `st_j = pv2StepState ... (tr.take j)` for all `j ≤ mN`!
                      have htr_len : tr.length = mN := by simp [tr, decodePV2Trace]
                      have htr_get : ∀ i (hi : i < tr.length),
                          tr[i] = (fstNat (sndNat (seqGetNat wc i)), sndNat (sndNat (seqGetNat wc i))) := fun i hi => by
                        simp only [tr, decodePV2Trace, List.getElem_map, List.getElem_range]
                      have hst_match : ∀ j ≤ mN,
                          pv2StepState M S_new.toOracle c E u (tr.take j) = fstNat (seqGetNat wc j) := by
                        intro j hj; induction j with
                        | zero => simp [pv2StepState, hsyn.2.1]
                        | succ j' ihj =>
                            have hj' : j' < tr.length := by omega
                            rw [List.take_succ_eq_append_getElem hj', pv2StepState_append]
                            simp only [List.foldl_cons, List.foldl_nil, ihj (Nat.le_of_lt (Nat.lt_of_succ_le hj)),
                              htr_get j' hj']
                            exact (hsyn.2.2.2 j' (Nat.lt_of_succ_le hj)).2.1.symm
                      have hyes : PV2TraceYesValid M S_new.toOracle c E u v.val tr := by
                        refine ⟨htr_len, fun i hi => ?_, ?_⟩
                        · have hi' : i < mN := by omega
                          dsimp only; rw [hst_match i (Nat.le_of_lt hi'), htr_get i hi]
                          exact ⟨(hsyn.2.2.2 i hi').1, (hsyn.2.2.2 i hi').2.2⟩
                        · have hfin := hst_match mN (Nat.le_refl mN)
                          rw [← htr_len, List.take_length] at hfin; rw [hfin, htr_len]; exact hsyn.2.2.1
                      have hqdef_tr : PV2TraceQueriesDefined M S_new E u tr := by
                        refine ⟨hqb_d, hinit_d, fun i hi => ?_, ?_⟩
                        · have hi' : i < mN := by omega
                          dsimp only; rw [hst_match i (Nat.le_of_lt hi'), htr_get i hi]
                          exact ⟨(hsteps_d i hi').1, fun _ => ⟨(hsteps_d i hi').2.1, (hsteps_d i hi').2.2⟩⟩
                        · have hfin := hst_match mN (Nat.le_refl mN)
                          rw [← htr_len, List.take_length] at hfin; rw [hfin, htr_len]; exact hout_d
                      have href_fals : ∀ (Hfin : HOPPartialStruct c), Hfin.Extends S_new →
                          ∀ i y, IsDefinedTeacherNoRefutation M Hfin E u tr i y →
                            pairNat i y ≤ evalRelTerm Hfin.toOracle (consEnv x (relVec2 c v.val)) boundS ∧
                            ¬ RelSat Hfin.toOracle (consEnv (pairNat i y) (consEnv x (relVec2 c v.val)))
                                (sphpPV2FixedBody M eTerm tTerm) := by
                        intro Hfin hext i y ⟨⟨hi, h0, hyle, hck⟩, _, _⟩
                        have hi' : i < mN := by omega
                        have hst_H : pv2StepState M Hfin.toOracle c E u (tr.take i) = fstNat (seqGetNat wc i) := by
                          rw [pv2StepState_extends M hext E u tr hqdef_tr i (Nat.le_of_lt hi),
                            hst_match i (Nat.le_of_lt hi')]
                        rw [hst_H] at hyle hck
                        have hbd_le : pairNat i y ≤ evalRelTerm Hfin.toOracle (consEnv x (relVec2 c v.val)) boundS := by
                          have h1 := hbdS_ok Hfin.toOracle c v.val x i y hc1
                            (by rw [ht_pure Hfin.toOracle (fun _ => 0) c]; exact v.isLt)
                          simp only [he_pure Hfin.toOracle (fun _ => 0) c] at h1
                          exact h1 (by rw [hmN_ext Hfin hext]; exact hi') hyle
                        refine ⟨hbd_le, fun hsat => ?_⟩
                        rcases hbody_eval Hfin v x (pairNat i y) hsat with ⟨h0t, _⟩ | ⟨_, _, _, _, hst_ok⟩
                        · exact htag0 h0t
                        · simp only [fstNat_pairNat, sndNat_pairNat] at hst_ok
                          have h1 := hst_ok (by rw [hmN_ext Hfin hext]; exact hi')
                          rw [htr_get i hi] at h0
                          exact hck (h1.2.2.2 h0 hyle)
                      by_cases hex_ref : ∃ i y, IsDefinedTeacherNoRefutation M S_new E u tr i y
                      · -- Step 2 immediately refutes `tr`! Teacher plays `z = pairNat i y`!
                        let i₀ := hex_ref.choose
                        let y₀ := hex_ref.choose_spec.choose
                        have href₀ := hex_ref.choose_spec.choose_spec
                        have hbd_Snew :=
                          (href_fals S_new (hopPartialStruct_extends_of_isSuffixOf ⟨[], rfl⟩) i₀ y₀ href₀).1
                        refine ⟨pairNat i₀ y₀ :: zsOf v, none,
                          ⟨hlt_k v, hpack_step S_new.toOracle v (zsOf v) (pairNat i₀ y₀) (hlt_k v)
                            (hGames v).1.2.1 hbd_Snew, fun Hfin hext htot => ?_⟩, trivial,
                          by simp [hwt_none, hvY]⟩
                        have href_H := (pv2Trace_extends M hext (v := v.val) hqdef_tr).2.2 i₀ y₀ href₀
                        obtain ⟨hbd_H, hnsat_H⟩ := href_fals Hfin hext i₀ y₀ href_H
                        apply hkpt_step Hfin.toOracle v (zsOf v) (pairNat i₀ y₀) (hlt_k v)
                          ((hGames v).1.2.2 Hfin (hopPartialStruct_extends_trans hext hext_new) htot)
                        right; rw [hx_ext Hfin hext, hbdT_ext Hfin hext]
                        exact ⟨hx_le, hbd_H, hnsat_H⟩
                      · -- Unrefuted `(WT)` leaf!
                        push Not at hex_ref
                        refine ⟨zsOf v, some (u, tr, x),
                          ⟨(hGames v).1.1, (hGames v).1.2.1, fun Hfin hext htot =>
                            (hGames v).1.2.2 Hfin (hopPartialStruct_extends_trans hext hext_new) htot⟩,
                          ⟨hsyn.1, hlt_k v, hyes, hqdef_tr, hex_ref, fun Hfin hext =>
                            ⟨hx_ext Hfin hext, by rw [hbdT_ext Hfin hext]; exact hx_le, href_fals Hfin hext⟩⟩,
                          by simp [hwt_none, hvY]⟩
                    · -- Syntactic trace check FAILED! Pick `z = pairNat i₀ 0` (`i₀ = 0` or failing `i < mN`)!
                      have hex_z : ∃ z, z ≤ evalRelTerm S_new.toOracle (consEnv x (relVec2 c v.val)) boundS ∧
                          ∀ (Hfin : HOPPartialStruct c), Hfin.Extends S_new →
                            z ≤ evalRelTerm Hfin.toOracle (consEnv x (relVec2 c v.val)) boundS ∧
                            ¬ RelSat Hfin.toOracle (consEnv z (consEnv x (relVec2 c v.val)))
                                (sphpPV2FixedBody M eTerm tTerm) := by
                        by_cases htop : u < T ∧
                            fstNat (seqGetNat wc 0) = evalRelPV1 S_new.toOracle M.initState (relVec3 c E u) ∧
                            evalRelPV1 S_new.toOracle M.output (relVec4 c E u (fstNat (seqGetNat wc mN))) = v.val
                        · have hex_bad : ∃ i < mN, ¬ (
                              let ent := seqGetNat wc i
                              let st := fstNat ent; let ans := fstNat (sndNat ent); let wit := sndNat (sndNat ent)
                              ans ≤ 1 ∧
                              fstNat (seqGetNat wc (i + 1)) =
                                evalRelPV1 S_new.toOracle M.transition (relVec5 c E u st ans) ∧
                              (ans = 1 → wit ≤ evalRelPV1 S_new.toOracle M.npWitBound (relVec4 c E u st) ∧
                                evalRelPV1 S_new.toOracle M.npCheck (relVec5 c E u st wit) ≠ 0)) := by
                            by_contra hall; push Not at hall; exact hsyn ⟨htop.1, htop.2.1, htop.2.2, hall⟩
                          obtain ⟨i₀, hi₀, hbad⟩ := hex_bad
                          have hbd_gen : ∀ (Hfin : HOPPartialStruct c), Hfin.Extends S_new →
                              pairNat i₀ 0 ≤ evalRelTerm Hfin.toOracle (consEnv x (relVec2 c v.val)) boundS := by
                            intro Hfin hext
                            have h1 := hbdS_ok Hfin.toOracle c v.val x i₀ 0 hc1
                              (by rw [ht_pure Hfin.toOracle (fun _ => 0) c]; exact v.isLt)
                            simp only [he_pure Hfin.toOracle (fun _ => 0) c] at h1
                            exact h1 (by rw [hmN_ext Hfin hext]; exact hi₀) (Nat.zero_le _)
                          refine ⟨pairNat i₀ 0, hbd_gen S_new (hopPartialStruct_extends_of_isSuffixOf ⟨[], rfl⟩),
                            fun Hfin hext => ⟨hbd_gen Hfin hext, fun hsat => ?_⟩⟩
                          rcases hbody_eval Hfin v x (pairNat i₀ 0) hsat with ⟨h0t, _⟩ | ⟨_, _, _, _, hok⟩
                          · exact htag0 h0t
                          · simp only [fstNat_pairNat] at hok
                            have h1 := hok (by rw [hmN_ext Hfin hext]; exact hi₀)
                            obtain ⟨he1, he2, he3⟩ := hstep_ext Hfin i₀ hext hi₀
                            rw [he1, he2, he3] at h1
                            exact hbad ⟨h1.1, h1.2.1, h1.2.2.1⟩
                        · refine ⟨0, Nat.zero_le _, fun Hfin hext => ⟨Nat.zero_le _, fun hsat => ?_⟩⟩
                          rcases hbody_eval Hfin v x 0 hsat with ⟨h0t, _⟩ | ⟨_, huT, hst0, hout, _⟩
                          · exact htag0 h0t
                          · rw [hinit_ext Hfin hext] at hst0
                            rw [hmN_ext Hfin hext, hout_ext Hfin hext] at hout
                            exact htop ⟨huT, hst0, hout⟩
                      obtain ⟨z₀, hz₀_S, hz₀_all⟩ := hex_z
                      refine ⟨z₀ :: zsOf v, none,
                        ⟨hlt_k v, hpack_step S_new.toOracle v (zsOf v) z₀ (hlt_k v) (hGames v).1.2.1 hz₀_S,
                          fun Hfin hext htot => ?_⟩, trivial, by simp [hwt_none, hvY]⟩
                      apply hkpt_step Hfin.toOracle v (zsOf v) z₀ (hlt_k v)
                        ((hGames v).1.2.2 Hfin (hopPartialStruct_extends_trans hext hext_new) htot)
                      right; rw [hx_ext Hfin hext, hbdT_ext Hfin hext]
                      exact ⟨hx_le, (hz₀_all Hfin hext).1, (hz₀_all Hfin hext).2⟩
                · -- `¬ (x ≤ bdT)`: Teacher plays `z = 0`!
                  refine ⟨0 :: zsOf v, none, ⟨hlt_k v, hpack_step S_new.toOracle v (zsOf v) 0 (hlt_k v)
                    (hGames v).1.2.1 (Nat.zero_le _), fun Hfin hext htot => ?_⟩, trivial,
                    by simp [hwt_none, hvY]⟩
                  apply hkpt_step Hfin.toOracle v (zsOf v) 0 (hlt_k v)
                    ((hGames v).1.2.2 Hfin (hopPartialStruct_extends_trans hext hext_new) htot)
                  left; rw [hx_ext Hfin hext, hbdT_ext Hfin hext]; exact ⟨hx_le, rfl⟩
              · -- `v ∉ YGames`: either `(WS)` stays unchanged, or `(WT)` is checked in Step 2!
                cases hwtv : wtOf v with
                | none =>
                    refine ⟨zsOf v, none, ⟨(hGames v).1.1, (hGames v).1.2.1,
                      fun Hfin hext htot => (hGames v).1.2.2 Hfin (hopPartialStruct_extends_trans hext hext_new) htot⟩,
                      trivial, by simp [hvY]⟩
                | some t3 =>
                    rcases t3 with ⟨u, tr, x⟩
                    have hg := (hGames v).2; rw [hwtv] at hg
                    obtain ⟨huT, hrlt, hyes_S, hdef_S, _, href_S⟩ := hg
                    obtain ⟨hdef_Sn, hyes_Sn, _⟩ := pv2Trace_extends M hext_new hdef_S
                    by_cases hex_ref : ∃ i y, IsDefinedTeacherNoRefutation M S_new E u tr i y
                    · let i₀ := hex_ref.choose
                      let y₀ := hex_ref.choose_spec.choose
                      have href₀ := hex_ref.choose_spec.choose_spec
                      obtain ⟨hx_Sn, hbdT_Sn, href_Sn⟩ := href_S S_new hext_new
                      have hbd_Sn := (href_Sn i₀ y₀ href₀).1
                      refine ⟨pairNat i₀ y₀ :: zsOf v, none,
                        ⟨hrlt, ?_, fun Hfin hext htot => ?_⟩, trivial, by simp [hvY]⟩
                      · have hpk := hpack_step S_new.toOracle v (zsOf v) (pairNat i₀ y₀) hrlt (hGames v).1.2.1
                          (by rw [hx_Sn]; exact hbd_Sn)
                        exact hpk
                      · obtain ⟨hx_H, hbdT_H, href_H⟩ := href_S Hfin (hopPartialStruct_extends_trans hext hext_new)
                        have href_tr_H := (pv2Trace_extends M hext (v := v.val) hdef_Sn).2.2 i₀ y₀ href₀
                        apply hkpt_step Hfin.toOracle v (zsOf v) (pairNat i₀ y₀) hrlt
                          ((hGames v).1.2.2 Hfin (hopPartialStruct_extends_trans hext hext_new) htot)
                        right; rw [hx_H]
                        exact ⟨hbdT_H, (href_H i₀ y₀ href_tr_H).1, (href_H i₀ y₀ href_tr_H).2⟩
                    · push Not at hex_ref
                      refine ⟨zsOf v, some (u, tr, x),
                        ⟨(hGames v).1.1, (hGames v).1.2.1,
                          fun Hfin hext htot =>
                            (hGames v).1.2.2 Hfin (hopPartialStruct_extends_trans hext hext_new) htot⟩,
                        ⟨huT, hrlt, hyes_Sn hyes_S, hdef_Sn, hex_ref,
                          fun Hfin hext => href_S Hfin (hopPartialStruct_extends_trans hext hext_new)⟩,
                        by simp [hvY]⟩
            choose zsOf' wtOf' hValid' hWT' hAdv' using hstep_v
            have hR'_sz : (8 * p) ^ (4 * k + 1 - (ℓ' + 1)) * (4 * p * p + 6 * p) ≤ S_minus.length := by
              rw [hSm_len]
              apply (Nat.le_div_iff_mul_le (by omega : 0 < 8 * p)).mpr
              have hsub : 4 * k + 1 - ℓ' = (4 * k + 1 - (ℓ' + 1)) + 1 := by omega
              have hpow : (8 * p) ^ (4 * k + 1 - (ℓ' + 1)) * (4 * p * p + 6 * p) * (8 * p) =
                  (8 * p) ^ (4 * k + 1 - ℓ') * (4 * p * p + 6 * p) := by rw [hsub, Nat.pow_succ]; ring
              omega
            have hPot' : (ℓ' + 1) * T ≤ 2 * ((List.finRange (2 * T)).map fun v =>
                (zsOf' v).length + if (wtOf' v).isSome then 1 else 0).sum := by
              have hsum_inc : ∀ L : List (Fin (2 * T)),
                  (L.map fun v => (zsOf v).length + if (wtOf v).isSome then 1 else 0).sum +
                    (L.filter fun v => decide (v ∈ YGames)).length ≤
                  (L.map fun v => (zsOf' v).length + if (wtOf' v).isSome then 1 else 0).sum := by
                intro L; induction L with
                | nil => simp
                | cons u us ihu =>
                    simp only [List.map_cons, List.sum_cons, List.filter_cons]
                    have hu := hAdv' u
                    by_cases hmem : u ∈ YGames
                    · simp only [hmem, ↓reduceIte, decide_true, List.length_cons] at hu ⊢; omega
                    · simp only [hmem, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.add_zero] at hu ⊢; omega
              have hfilt_eq : ((List.finRange (2 * T)).filter fun v => decide (v ∈ YGames)).length = YGames.length := by
                have hnd1 : ((List.finRange (2 * T)).filter fun v => decide (v ∈ YGames)).Nodup :=
                  (List.nodup_finRange (2 * T)).filter _
                have hnd2 : YGames.Nodup := ((List.nodup_finRange (2 * T)).filter _).filter _
                have hs1 : ((List.finRange (2 * T)).filter fun v => decide (v ∈ YGames)).Subperm YGames :=
                  List.Nodup.subperm hnd1 fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
                have hs2 : YGames.Subperm ((List.finRange (2 * T)).filter fun v => decide (v ∈ YGames)) :=
                  List.Nodup.subperm hnd2 fun x hx => List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
                exact Nat.le_antisymm hs1.length_le hs2.length_le
              have hinc := hsum_inc (List.finRange (2 * T))
              rw [hfilt_eq] at hinc
              have hmul : (ℓ' + 1) * T = ℓ' * T + T := by ring
              omega
            exact ⟨S_new, S_minus, zsOf', wtOf', hSm_nd, fun x hx => hRrng x (hSm_sub x hx),
              hSm_nin, fun x hx => by
                rcases hRcov x hx with hR | hS
                · by_cases hsm : x ∈ S_minus
                  · exact Or.inl hsm
                  · exact Or.inr (hSm_cov x hR hsm)
                · exact Or.inr (by obtain ⟨pre, hch⟩ := hsuf_new; rw [hch]; exact List.mem_append_right _ hS),
              hR'_sz, fun v => ⟨hValid' v, hWT' v⟩, hPot'⟩
      -- Apply `hstage (4 * k + 1)`: every `v < 2 * T` has `(zsOf v).length < k`, so `adv(v) ≤ k`,
      -- forcing `(4 * k + 1) * T ≤ 2 * (2 * T * k) = 4 * k * T`, contradicting `1 ≤ T`!
      obtain ⟨Sfin, _, zsOf, wtOf, _, _, _, _, _, hGames, hPot⟩ := hstage (4 * k + 1) (Nat.le_refl _)
      have hadv_le : ∀ v : Fin (2 * T), (zsOf v).length + (if (wtOf v).isSome then 1 else 0) ≤ k := fun v => by
        have hlt : (zsOf v).length < k := by
          by_contra hge
          have heq : (zsOf v).length = k := Nat.le_antisymm (hGames v).1.1 (by omega)
          have hfin := (hGames v).1.2.2 Sfin.extendTotal
            (hopPartialStruct_extends_of_isSuffixOf (hopPartialStruct_isSuffixOf_extendTotal Sfin))
            (hopPartialStruct_extendTotal_spec Sfin).2.1
          rw [heq, List.drop_eq_nil_of_le (Nat.le_refl k)] at hfin; cases hfin
        cases (wtOf v).isSome <;> simp <;> omega
      have hsum_le : ∀ L : List (Fin (2 * T)),
          (L.map fun v => (zsOf v).length + if (wtOf v).isSome then 1 else 0).sum ≤ L.length * k := by
        intro L; induction L with
        | nil => simp
        | cons u us ihu =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have := hadv_le u
            have hmul : (us.length + 1) * k = us.length * k + k := by ring
            omega
      have hub := hsum_le (List.finRange (2 * T))
      rw [List.length_finRange] at hub
      have hcomm1 : (4 * k + 1) * T = 4 * k * T + T := by ring
      have hcomm2 : 2 * (2 * T * k) = 4 * k * T := by ring
      omega

/-- **Corollary 15 (`bkt14_cor15_pv1_sphp_pv2_vs_t22_apc2`, BKT '14 §4):**
Separates `PV₁(α) + sPHP^{2a}_a(PV₂(α))` from `T²₂(α)` and `APC₂(α)` by pairing
`bkt14_thm14_pv1_sphp_pv2_unprovable_hop`, `bkt14_thm14_general_tree_refutation`,
`bkt14_thm14_claim2_wt_ws_weights`, and `bkt14_thm14_sphp_tplus1_weight_collapse_negctrl` with
`bkt14_prop4_relT22_proves_hop` (`T²₂(α) ⊢ HOP`) and `bkt14_prop4_apc2_hop_via_dwphp`
(`APC₂(α) ⊢ HOP` via `DWPHPCoveringPrinciple`). -/
theorem bkt14_cor15_pv1_sphp_pv2_vs_t22_apc2 :
    (∀ (M : RelPV2Machine) (eTerm tTerm : RelPV1Term 1) (boundT : RelPV1Term 2)
      (boundS : RelPV1Term 3),
      (∀ α β c, evalRelTerm α (fun _ => c) eTerm = evalRelTerm β (fun _ => c) eTerm) →
      (∀ α β c, evalRelTerm α (fun _ => c) tTerm = evalRelTerm β (fun _ => c) tTerm) →
      (∀ c, 1 ≤ c → 1 ≤ evalRelTerm (fun _ => 0) (fun _ => c) tTerm) →
      (∀ α c v x i y, 1 ≤ c → v < 2 * evalRelTerm α (fun _ => c) tTerm →
        i < M.numSteps α c (evalRelTerm α (fun _ => c) eTerm) (fstNat (sndNat x)) →
        y ≤ evalRelPV1 α M.npWitBound (relVec4 c (evalRelTerm α (fun _ => c) eTerm)
          (fstNat (sndNat x)) (fstNat (seqGetNat (sndNat (sndNat x)) i))) →
        pairNat i y ≤ evalRelTerm α (consEnv x (relVec2 c v)) boundS) →
      IsEmpty (PV1AlphaSeqProof 2 [] [sphpPV2FixedDisjHOPForm M eTerm tTerm boundT boundS])) ∧
    Nonempty (RelT22Proof 1 [relTransOnForm, relAntisymOnForm, relPredStrictOnForm] []) ∧
    (DWPHPCoveringPrinciple → ∀ (c : Nat), 0 < c → ∀ leq h, ¬ IsHOPViolation c leq h) :=
  ⟨bkt14_thm14_pv1_sphp_pv2_unprovable_hop, ⟨bkt14_prop4_relT22_proves_hop⟩,
    fun D _ hc leq h => bkt14_prop4_apc2_hop_via_dwphp D hc leq h⟩

end PNP.BKT14PV1SurjectivePV2StudentTeacherSep
