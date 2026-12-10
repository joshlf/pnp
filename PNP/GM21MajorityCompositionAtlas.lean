/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GM21MultileafAndSimulationCore
import PNP.BGKW20NoisyCompositionAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# GM '21 Majority Composition Theorem (`R(Maj ◦ g^n) = Θ(n · R̄_{1/n}(g))`) & Four-Barrier Atlas

This zero-Mathlib atlas completes our formalization of Mika Göös and Gilbert Maystre
(*"A Majority Lemma for Randomised Query Complexity"*, *CCC 2021*, LIPIcs Vol. 200, Art. 18,
pp. 18:1–18:15, `https://doi.org/10.4230/LIPIcs.CCC.2021.18`), directly atop the live `BB19`
(`https://doi.org/10.4230/LIPIcs.CCC.2019.29`) and `BGKW20`
(`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.28`) query-complexity foundations:

1. **Odd-`N` Complementation & 1-Coordinate Reductions (`Section 1`, `[GM21-E5]`):**
   - Reduces `Maj_N ◦ g^N` to odd `Maj_{2h+1} ◦ g^{2h+1}` (fixing a `0`-input when `N = 2h+2` is
     even), complements `(g, T) ↦ (negPromise g, !T)` at the `BPP` level when `b = true` is the
     hard side (preserving `Maj_{2h+1}` self-duality without duplicating `¬GapOr`), and fixes one
     `1`-coordinate to land directly on `Maj_{2h} ◦ g'^{2h}` matching `BGKW20`'s even-`n`
     tiebreaker (`|y| ≥ h`).
2. **Tight Majority Composition Theorem (`Section 2`, Theorem 2, `[P2-GM21-E6]`):**
   - **Lower Bound (`theorem2_maj_composition_lb`):** For every `N ≥ 2 ^ 65000` and every partial
     Boolean function `g : PromiseBool m`, any `1/3`-error randomized decision tree computing
     `Maj_N ◦ g^N` has worst-case depth
     `d ≥ ((1 / 72)^42 / (8 * 64 * 41)) · N · R̄_{1/N}(g)`, proved directly by plugging the
     simulated `WAPP_{1/36}` junta into live `BGKW20WAPPOrGapOrSep.theorem4_wapp_maj_gapOr_gt_logb`.
   - **Matching Markov-Truncated Upper Bounds (`markov_truncated_compose_ub`,
     `theorem2_maj_composition_ub_exact`, `theorem2_maj_composition_ub_matching`):** For every
     `n ≥ 1` and every `f : PromiseBool n`, `g : PromiseBool m`,
     `R_{1/3}(f ◦ g^n) ≤ ⌊6 · n · R̄_{1/(6n)}(g)⌋`, and for `n ≥ 16` (via Claim 7 at `k = 2`),
     `R_{1/3}(Maj_n ◦ g^n) ≤ ⌊42 · n · R̄_{1/n}(g)⌋`.
   - **Tight Equivalence (`theorem2_maj_composition_tight`):** Bundles the matching lower and upper
     bounds `Θ(N · R̄_{1/N}(g))`.
3. **Concrete `decide` Witnesses, `BGKW20` Bridge, & Peano-Free Four-Barrier Atlas (`Section 3`):**
   - Kernel-checked witnesses for `r = 41` vs `r = 39`, factor-of-2 constant algebra
     `41 * 2 * 4 * 64 = 8 * 64 * 41`, and finite majority complementation / coordinate fixing.
   - `GM21MajorityCompositionPackage` and `gm21_peano_free_atlas` unify all four GM '21 modules
     with `BGKW20NoisyCompositionAtlas.bgkw20_peano_free_atlas` and all four Peano-free barriers.
4. **Strictly Isolated Peano Capstone (`Section 4`):**
   - `gm21_majority_composition_and_barrier_atlas` is the **sole** declaration across all four
     GM '21 modules carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References

- Mika Göös and Gilbert Maystre (2021), *A Majority Lemma for Randomised Query Complexity*,
  *36th Computational Complexity Conference (CCC 2021)*, LIPIcs Vol. 200, Art. 18, pp. 18:1–18:15,
  `https://doi.org/10.4230/LIPIcs.CCC.2021.18`.
- Shalev Ben-David, Mika Göös, Robin Kothari, and Thomas Watson (2020), *When Is Amplification
  Necessary for Composition in Randomized Query Complexity?*, *APPROX/RANDOM 2020*, LIPIcs
  Vol. 176, pp. 28:1–28:16, `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.28`.
- Eric Blais and Joshua Brody (2019), *Optimal Separation and Strong Direct Sum for Randomized
  Query Complexity*, *CCC 2019*, LIPIcs Vol. 137, Art. 29, pp. 29:1–29:17,
  `https://doi.org/10.4230/LIPIcs.CCC.2019.29`.
-/

set_option autoImplicit false

namespace PNP.GM21MajorityCompositionAtlas

open scoped BigOperators
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryDT)
open PNP.DeterministicQueryLiftingCore (dtDepth)
open PNP.ConicalJuntaAndNonnegRankCore (Cube)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT)
open PNP.BB19ResilientPtrSeparationCore (dtQueries genQueries)
open PNP.BGKW20NoisyQueryCore (PromiseBool hammingWt blockIdx unblockFst unblockSnd
  unblockFst_blockIdx unblockSnd_blockIdx blockIdx_unblock blockSlice joinBlocks
  blockSlice_joinBlocks majFn majFn_even_iff gapOr HasPromiseRandDTDepth
  hasPromiseRandDTDepth_iff HasPromiseExpRandDT HasWAPPDepth randExpCost)
open PNP.BGKW20WAPPOrGapOrSep (negPromise theorem4_wapp_maj_gapOr_gt_logb)
open PNP.GM21PromiseAbortMinimaxCore
open PNP.GM21HardSideAndLeafLemmaCore
open PNP.GM21MultileafAndSimulationCore

/-! ## Section 1: Odd-`N` Complementation & 1-Coordinate Reductions (`[GM21-E5]`) -/

private def appendBit {k : Nat} (y : Assignment k) (b : Bool) : Assignment (k + 1) :=
  fun i => if h : i.val < k then y ⟨i.val, h⟩ else b

private def appendBlock {k m : Nat} (hm : 0 < m) (x : Assignment (k * m)) (xLast : Assignment m) :
    Assignment ((k + 1) * m) :=
  fun idx =>
    if h : idx.val < k * m then x ⟨idx.val, h⟩
    else xLast (unblockSnd hm idx)

private theorem blockSlice_appendBlock_castSucc {k m : Nat} (hm : 0 < m)
    (x : Assignment (k * m)) (xLast : Assignment m) (i : Fin k) :
    blockSlice (appendBlock hm x xLast) i.castSucc = blockSlice x i := by
  funext j
  dsimp only [blockSlice, appendBlock]
  have hlt : (blockIdx i.castSucc j).val < k * m := (blockIdx i j).isLt
  simp only [hlt, ↓reduceDIte]
  rfl

private theorem blockSlice_appendBlock_last {k m : Nat} (hm : 0 < m)
    (x : Assignment (k * m)) (xLast : Assignment m) :
    blockSlice (appendBlock hm x xLast) (Fin.last k) = xLast := by
  funext j
  dsimp only [blockSlice, appendBlock]
  have hge : ¬ (blockIdx (Fin.last k) j).val < k * m := by
    dsimp only [blockIdx, Fin.last]; omega
  simp only [hge, ↓reduceDIte, unblockSnd_blockIdx hm (Fin.last k) j]

/-- Fix the final `m`-bit block of a decision tree on `((k + 1) * m)` coordinates to `xLast`. -/
def restrictLastBlockDT {k m : Nat} {α : Type} (hm : 0 < m) (xLast : Assignment m) :
    QueryDT (Fin ((k + 1) * m)) Bool α → QueryDT (Fin (k * m)) Bool α
  | .leaf a => .leaf a
  | .branch idx cont =>
      if h : idx.val < k * m then
        .branch ⟨idx.val, h⟩ fun b => restrictLastBlockDT hm xLast (cont b)
      else
        restrictLastBlockDT hm xLast (cont (xLast (unblockSnd hm idx)))

/-- `restrictLastBlockDT` never increases worst-case tree depth. -/
theorem restrictLastBlockDT_depth_le {k m : Nat} {α : Type} (hm : 0 < m) (xLast : Assignment m) :
    ∀ t : QueryDT (Fin ((k + 1) * m)) Bool α,
      dtDepth (restrictLastBlockDT hm xLast t) ≤ dtDepth t
  | .leaf _ => Nat.le_refl 0
  | .branch idx cont => by
      dsimp only [restrictLastBlockDT, dtDepth]
      split_ifs with h
      · dsimp only [dtDepth]
        have h0 := restrictLastBlockDT_depth_le hm xLast (cont false)
        have h1 := restrictLastBlockDT_depth_le hm xLast (cont true)
        omega
      · have hsub := restrictLastBlockDT_depth_le hm xLast (cont (xLast (unblockSnd hm idx)))
        cases hx : xLast (unblockSnd hm idx) with
        | false => rw [hx] at hsub; omega
        | true => rw [hx] at hsub; omega

/-- Evaluating `restrictLastBlockDT hm xLast t` on `x` equals evaluating `t` on
`appendBlock hm x xLast`. -/
theorem restrictLastBlockDT_eval {k m : Nat} {α : Type} (hm : 0 < m) (xLast : Assignment m)
    (x : Assignment (k * m)) :
    ∀ t : QueryDT (Fin ((k + 1) * m)) Bool α,
      (restrictLastBlockDT hm xLast t).eval x = t.eval (appendBlock hm x xLast)
  | .leaf _ => rfl
  | .branch idx cont => by
      dsimp only [restrictLastBlockDT, QueryDT.eval, appendBlock]
      split_ifs with h
      · dsimp only [QueryDT.eval]
        exact restrictLastBlockDT_eval hm xLast x (cont (x ⟨idx.val, h⟩))
      · exact restrictLastBlockDT_eval hm xLast x (cont (xLast (unblockSnd hm idx)))

private theorem hammingWt_appendBit {k : Nat} (y : Assignment k) (b : Bool) :
    hammingWt (appendBit y b) = hammingWt y + if b = true then 1 else 0 := by
  dsimp only [hammingWt]
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have hcast : (∑ i : Fin k, if appendBit y b i.castSucc = true then 1 else 0) =
      ∑ i : Fin k, if y i = true then 1 else 0 :=
    Finset.sum_congr rfl fun i _ => by
      dsimp only [appendBit]
      have hlt : i.castSucc.val < k := i.isLt
      simp only [hlt, ↓reduceDIte]
      rfl
  have hlast : appendBit y b (Fin.last k) = b := by
    dsimp only [appendBit]
    have hnot : ¬ (Fin.last k).val < k := Nat.lt_irrefl k
    simp only [hnot, ↓reduceDIte]
  rw [hcast, hlast]

/-- Fixing the final coordinate of `Maj_{2h+2}` to `false` recovers `Maj_{2h+1}` identically. -/
theorem majFn_even_fix_false (h : Nat) (y : Assignment (2 * h + 1)) :
    majFn (2 * h + 2) (appendBit y false) = majFn (2 * h + 1) y := by
  dsimp only [majFn]
  rw [hammingWt_appendBit]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Fixing the final coordinate of `Maj_{2h+1}` to `true` recovers `Maj_{2h}` (with `BGKW20`'s
`h ≤ |y|` tiebreaker) identically. -/
theorem majFn_odd_fix_true (h : Nat) (y : Assignment (2 * h)) :
    majFn (2 * h + 1) (appendBit y true) = majFn (2 * h) y := by
  dsimp only [majFn]
  rw [hammingWt_appendBit]
  simp only [↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Odd majority is self-dual: `Maj_{2h+1}(¬y) = !Maj_{2h+1}(y)`. -/
theorem majFn_odd_complement (h : Nat) (y : Assignment (2 * h + 1)) :
    majFn (2 * h + 1) (fun i => !y i) = !(majFn (2 * h + 1) y) := by
  have hcomp : hammingWt (fun i => !y i) + hammingWt y = 2 * h + 1 := by
    dsimp only [hammingWt]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (2 * h + 1) => (!y i) = true)
        (Finset.univ.filter fun i : Fin (2 * h + 1) => y i = true) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h2] at h1; cases h1
    have hun : (Finset.univ.filter fun i : Fin (2 * h + 1) => (!y i) = true) ∪
        (Finset.univ.filter fun i : Fin (2 * h + 1) => y i = true) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases y i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_fin]
  dsimp only [majFn]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem hasPromiseRandDTDepth_fix_last_block {k m d : Nat} {ε : ℝ} (hε : 0 ≤ ε)
    (hm : 0 < m) (fBig : Assignment (k + 1) → Bool) (fSmall : Assignment k → Bool)
    {g : PromiseBool m} {xLast : Assignment m} (hxLast : g.dom xLast)
    (hagree : ∀ y : Assignment k, fBig (appendBit y (g.val xLast)) = fSmall y)
    (hdt : HasPromiseRandDTDepth ((PromiseBool.ofTotal fBig).compose g) ε d) :
    HasPromiseRandDTDepth ((PromiseBool.ofTotal fSmall).compose g) ε d := by
  obtain ⟨T, hTdep, hTerr⟩ := (hasPromiseRandDTDepth_iff _ ε d hε).mp hdt
  let T' : RandDT (k * m) Bool := T.map (restrictLastBlockDT hm xLast)
  refine (hasPromiseRandDTDepth_iff _ ε d hε).mpr ⟨T', ?_, fun x hx => ?_⟩
  · refine RandDT.depth_le_of_all T' d fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact Nat.le_trans (restrictLastBlockDT_depth_le hm xLast e₀.2)
      (Nat.le_trans (T.dtDepth_le_depth e₀ he₀) hTdep)
  · let xBig : Assignment ((k + 1) * m) := appendBlock hm x xLast
    have hxBig_dom : ((PromiseBool.ofTotal fBig).compose g).dom xBig := by
      refine ⟨fun i => ?_, trivial⟩
      refine Fin.lastCases ?_ ?_ i
      · rw [blockSlice_appendBlock_last hm x xLast]; exact hxLast
      · intro j; rw [blockSlice_appendBlock_castSucc hm x xLast j]; exact hx.1 j
    have hxBig_val : ((PromiseBool.ofTotal fBig).compose g).val xBig =
        ((PromiseBool.ofTotal fSmall).compose g).val x := by
      dsimp only [PromiseBool.compose, PromiseBool.ofTotal]
      have hvec : (fun i : Fin (k + 1) => g.val (blockSlice xBig i)) =
          appendBit (fun j : Fin k => g.val (blockSlice x j)) (g.val xLast) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [blockSlice_appendBlock_last hm x xLast]
          dsimp only [appendBit]
          have hnot : ¬ (Fin.last k).val < k := Nat.lt_irrefl k
          simp only [hnot, ↓reduceDIte]
        · intro j
          rw [blockSlice_appendBlock_castSucc hm x xLast j]
          dsimp only [appendBit]
          have hlt : j.castSucc.val < k := j.isLt
          simp only [hlt, ↓reduceDIte]
          rfl
      rw [hvec, hagree]
    have hev : T'.eventProb (fun b => b != ((PromiseBool.ofTotal fSmall).compose g).val x) x =
        T.eventProb (fun b => b != ((PromiseBool.ofTotal fBig).compose g).val xBig) xBig := by
      dsimp only [RandDT.eventProb, FinDist.prob, T']
      rw [FinDist.expect_map, hxBig_val]
      exact T.expect_congr fun e _ => by simp only [restrictLastBlockDT_eval hm xLast x e.2]; rfl
    rw [hev]
    exact hTerr xBig hxBig_dom

/-- Reduce `Maj_{2h+2} ◦ g^{2h+2}` to `Maj_{2h+1} ◦ g^{2h+1}` by fixing one `0`-input of `g`. -/
theorem hasPromiseRandDTDepth_maj_even_to_odd {h m d : Nat} {ε : ℝ} (hε : 0 ≤ ε)
    {g : PromiseBool m} (hnc : NonConstant g)
    (hdt : HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn (2 * h + 2))).compose g) ε d) :
    HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose g) ε d := by
  have ⟨⟨x0, hx0_dom, hx0_val⟩, _⟩ := hnc
  exact hasPromiseRandDTDepth_fix_last_block hε hnc.pos_dim (majFn (2 * h + 2)) (majFn (2 * h + 1))
    hx0_dom (fun y => by rw [hx0_val]; exact majFn_even_fix_false h y) hdt

/-- Reduce `Maj_{2h+1} ◦ g^{2h+1}` to `Maj_{2h} ◦ g^{2h}` by fixing one `1`-input of `g`. -/
theorem hasPromiseRandDTDepth_maj_odd_to_even {h m d : Nat} {ε : ℝ} (hε : 0 ≤ ε)
    {g : PromiseBool m} (hnc : NonConstant g)
    (hdt : HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose g) ε d) :
    HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn (2 * h))).compose g) ε d := by
  have ⟨_, ⟨x1, hx1_dom, hx1_val⟩⟩ := hnc
  exact hasPromiseRandDTDepth_fix_last_block hε hnc.pos_dim (majFn (2 * h + 1)) (majFn (2 * h))
    hx1_dom (fun y => by rw [hx1_val]; exact majFn_odd_fix_true h y) hdt

private def dtBoolNot {M : Nat} : QueryDT (Fin M) Bool Bool → QueryDT (Fin M) Bool Bool
  | .leaf b => .leaf (!b)
  | .branch v k => .branch v fun b => dtBoolNot (k b)

private theorem dtBoolNot_depth {M : Nat} :
    ∀ t : QueryDT (Fin M) Bool Bool, dtDepth (dtBoolNot t) = dtDepth t
  | .leaf _ => rfl
  | .branch _ k => by
      dsimp only [dtBoolNot, dtDepth]
      rw [dtBoolNot_depth (k false), dtBoolNot_depth (k true)]

private theorem dtBoolNot_eval {M : Nat} (x : Assignment M) :
    ∀ t : QueryDT (Fin M) Bool Bool, (dtBoolNot t).eval x = !(t.eval x)
  | .leaf _ => rfl
  | .branch v k => dtBoolNot_eval x (k (x v))

/-- Odd-`N` complementation at the `BPP` level (`[GM21-E5]`): complementing the output of every
tree in `T` turns a solver for `Maj_{2h+1} ◦ g^{2h+1}` into a solver for
`Maj_{2h+1} ◦ (negPromise g)^{2h+1}` with identical depth and error. -/
theorem hasPromiseRandDTDepth_maj_odd_neg {h m d : Nat} {ε : ℝ} (hε : 0 ≤ ε)
    {g : PromiseBool m}
    (hdt : HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose g) ε d) :
    HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose (negPromise g))
      ε d := by
  obtain ⟨T, hTdep, hTerr⟩ := (hasPromiseRandDTDepth_iff _ ε d hε).mp hdt
  let Tneg : RandDT ((2 * h + 1) * m) Bool := T.map dtBoolNot
  refine (hasPromiseRandDTDepth_iff _ ε d hε).mpr ⟨Tneg, ?_, fun x hx => ?_⟩
  · refine RandDT.depth_le_of_all Tneg d fun e he => ?_
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [dtBoolNot_depth]
    exact Nat.le_trans (T.dtDepth_le_depth e₀ he₀) hTdep
  · have hx_dom : ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose g).dom x :=
      ⟨fun i => hx.1 i, trivial⟩
    have hval : ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose (negPromise g)).val x =
        !(((PromiseBool.ofTotal (majFn (2 * h + 1))).compose g).val x) := by
      dsimp only [PromiseBool.compose, PromiseBool.ofTotal, negPromise]
      exact majFn_odd_complement h (fun i => g.val (blockSlice x i))
    have hev : Tneg.eventProb
          (fun b => b != ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose (negPromise g)).val x) x =
        T.eventProb
          (fun b => b != ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose g).val x) x := by
      dsimp only [RandDT.eventProb, FinDist.prob, Tneg]
      rw [FinDist.expect_map, hval]
      exact T.expect_congr fun e _ => by
        simp only [dtBoolNot_eval]
        by_cases hv : e.2.eval x = true <;>
          by_cases hm : ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose g).val x = true <;>
          simp [hv, hm]
    rw [hev]
    exact hTerr x hx_dom

/-! ## Section 2: Theorem 2 — Tight `R_{1/3}(Maj_N ◦ g^N) = Θ(N · R̄_{1/N}(g))` (`[P2-GM21-E6]`) -/

/-- **Theorem 2 Lower Bound (`GM21` §1 & §3.3, `[GM21-E1]`, `[GM21-E5]`, `[P2-GM21-E6]`):**
For every `N ≥ 2 ^ 65000`, every partial Boolean function `g : PromiseBool m`, and every `d : Nat`,
any `1/3`-error randomized decision tree computing `Maj_N ◦ g^N` has depth
`d ≥ ((1 / 72)^42 / (8 * 64 * 41)) · N · R̄_{1/N}(g)`.
Proved by reducing `Maj_N ◦ g^N` via odd-`N` complementation and 1-coordinate fixing directly into
live `BGKW20WAPPOrGapOrSep.theorem4_wapp_maj_gapOr_gt_logb`. -/
theorem theorem2_maj_composition_lb {N m d : Nat} (hN : 2 ^ 65000 ≤ N)
    (g : PromiseBool m)
    (hdt : HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn N)).compose g) (1 / 3) d) :
    ((1 / 72 : ℝ) ^ 42 / (8 * 64 * 41)) * (N : ℝ) * promiseExpQueryCost g (1 / (N : ℝ)) ≤
      (d : ℝ) := by
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
  by_cases hnc : NonConstant g
  · by_contra hlt
    have hd_lt : (d : ℝ) < ((1 / 72 : ℝ) ^ 42 / (8 * 64 * 41)) * (N : ℝ) *
        promiseExpQueryCost g (1 / (N : ℝ)) := lt_of_not_ge hlt
    -- Step 1: Drop `0` or `1` coordinate to obtain odd `2 * h + 1` with `n := 2 * h`.
    let h : Nat := (N - 1) / 2
    let n : Nat := 2 * h
    have hpow2 : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b :=
      fun _ _ hab => Nat.pow_le_pow_right (by decide) hab
    have hN_ge4 : 4 ≤ N := le_trans (hpow2 2 65000 (by decide)) hN
    have hN_cases : N = 2 * h + 1 ∨ N = 2 * h + 2 := by dsimp only [h]; omega
    have hdt_odd : HasPromiseRandDTDepth
        ((PromiseBool.ofTotal (majFn (2 * h + 1))).compose g) (1 / 3) d := by
      rcases hN_cases with hodd | heven
      · rwa [hodd] at hdt
      · rw [heven] at hdt
        exact hasPromiseRandDTDepth_maj_even_to_odd (by norm_num) hnc hdt
    have hn_even : Even n := ⟨h, by dsimp only [n]; omega⟩
    have hn_ge_pow : 2 ^ 64999 ≤ n := by
      have hstep_sub : ∀ a b : Nat, 1 ≤ a → a + 1 = b → 2 ^ b ≤ N → 2 ^ a ≤ n :=
        fun a b ha hab hle => by
          subst hab
          have h2 : 2 ≤ 2 ^ a := hpow2 1 a ha
          have hmul : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
          dsimp only [n, h]; omega
      exact hstep_sub 64999 65000 (by decide) rfl hN
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_ge_pow
    have hn_ge1024 : 1024 ≤ n := le_trans (hpow2 10 64999 (by decide)) hn_ge_pow
    have hN_le_2n : N ≤ 2 * n := by dsimp only [n, h]; omega
    -- Step 2: Set `L := Nat.log 2 n ≥ 64999`, `k0 := L / 32 ≥ 2031`, `ε := (1/2)^k0`.
    let L : Nat := Nat.log 2 n
    have hL_ge : 64999 ≤ L := by
      have haux : ∀ e : Nat, 2 ^ e ≤ n → e ≤ Nat.log 2 n := fun e he => by
        have hlog := Nat.log_mono_right (b := 2) he
        rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
      exact haux 64999 hn_ge_pow
    let k0 : Nat := L / 32
    have hk0_ge : 2031 ≤ k0 := by dsimp only [k0]; omega
    let ε : ℝ := (1 / 2 : ℝ) ^ k0
    have hε0 : 0 < ε := by dsimp only [ε]; positivity
    have hε16 : ε ≤ 1 / 16 := by
      dsimp only [ε]
      calc (1 / 2 : ℝ) ^ k0 ≤ (1 / 2 : ℝ) ^ 4 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 16 := by norm_num
    have hε_δ288 : ε ≤ (1 / 72 : ℝ) ^ 288 := by
      dsimp only [ε]
      have h72 : (72 : ℝ) ^ 288 ≤ (2 : ℝ) ^ k0 := by
        calc (72 : ℝ) ^ 288 ≤ ((2 : ℝ) ^ 7) ^ 288 :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) 288
          _ = (2 : ℝ) ^ 2016 := by rw [← pow_mul]
          _ ≤ (2 : ℝ) ^ k0 := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [one_div_pow, one_div_pow, one_div, one_div]
      exact inv_anti₀ (by positivity) h72
    have hε64_le_invN : ε ^ 64 ≤ 1 / (N : ℝ) := by
      dsimp only [ε]
      rw [← pow_mul, one_div_pow]
      have hexp : L + 2 ≤ k0 * 64 := by dsimp only [k0]; omega
      have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have hN_lt : N < 2 ^ (L + 2) := by
        rw [show L + 2 = (L + 1) + 1 by omega, Nat.pow_succ]; omega
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ (k0 * 64) := by
        have h1 : N ≤ 2 ^ (k0 * 64) := le_trans (Nat.le_of_lt hN_lt)
          (Nat.pow_le_pow_right (by decide) hexp)
        exact_mod_cast h1
      rw [one_div, one_div]
      exact inv_anti₀ (Nat.cast_pos.mpr hN_pos) hN_le
    have hR_le : promiseExpQueryCost g (1 / (N : ℝ)) ≤ (4 * 64 : ℝ) * promiseExpQueryCost g ε := by
      have h1 := promiseExpQueryCost_antitone g (pow_nonneg (le_of_lt hε0) 64) hε64_le_invN
      have h2 := (claim7_promiseExpQueryCost g (k := 64) (by decide) (le_of_lt hε0) hε16).2
      push_cast at h2
      exact le_trans h1 h2
    -- Step 3: Invoke Multileaf Lemma on `g` at `n = 2 * h` and apply `[P2-GM21-E6]` factor-of-2 budget.
    obtain ⟨μ, b, hML⟩ := multileaf_lemma hn_pos hnc (by norm_num : (0 : ℝ) < 1 / 72)
      (by norm_num : (1 / 72 : ℝ) ≤ 1 / 2) hε0 hε_δ288
    have h41_depth_le : ((41 * d : Nat) : ℝ) ≤
        (1 / 72 : ℝ) ^ 42 * (n : ℝ) * promiseExpQueryCost g ε := by
      have hcast : ((41 * d : Nat) : ℝ) = 41 * (d : ℝ) := by push_cast; ring
      rw [hcast]
      have hN_le_2n_r : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hN_le_2n
      have hR_nn : 0 ≤ promiseExpQueryCost g (1 / (N : ℝ)) := promiseExpQueryCost_nonneg _ _
      have h1 : 41 * (d : ℝ) ≤ ((1 / 72 : ℝ) ^ 42 / (8 * 64)) * (N : ℝ) *
          promiseExpQueryCost g (1 / (N : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left (le_of_lt hd_lt) (by norm_num : (0 : ℝ) ≤ 41)
        linarith
      have h2 : ((1 / 72 : ℝ) ^ 42 / (8 * 64)) * (N : ℝ) * promiseExpQueryCost g (1 / (N : ℝ)) ≤
          ((1 / 72 : ℝ) ^ 42 / (4 * 64)) * (n : ℝ) * promiseExpQueryCost g (1 / (N : ℝ)) := by
        have hc : ((1 / 72 : ℝ) ^ 42 / (8 * 64)) * (N : ℝ) ≤
            ((1 / 72 : ℝ) ^ 42 / (4 * 64)) * (n : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hN_le_2n_r
            (by positivity : (0 : ℝ) ≤ (1 / 72 : ℝ) ^ 42 / (8 * 64))
          linarith
        exact mul_le_mul_of_nonneg_right hc hR_nn
      have h3 : ((1 / 72 : ℝ) ^ 42 / (4 * 64)) * (n : ℝ) * promiseExpQueryCost g (1 / (N : ℝ)) ≤
          (1 / 72 : ℝ) ^ 42 * (n : ℝ) * promiseExpQueryCost g ε := by
        have hm := mul_le_mul_of_nonneg_left hR_le
          (by positivity : (0 : ℝ) ≤ ((1 / 72 : ℝ) ^ 42 / (4 * 64)) * (n : ℝ))
        linarith
      exact le_trans h1 (le_trans h2 h3)
    -- Step 4: Both hard sides `b = false` and `b = true` compile directly to
    -- `HasWAPPDepth (Maj_{2h} ◦ GapOr_{m_gap}^{2h}) (1/36) D`!
    obtain ⟨hmg_pos, hmg_even, hmg_clog, hmg_le⟩ := evenGapOrDim_spec (by omega : 2 ≤ n)
    let D : Nat := Nat.floor ((1 / 72 : ℝ) * (n : ℝ)) * evenGapOrDim n + n * k0
    have hwapp : HasWAPPDepth
        ((PromiseBool.ofTotal (majFn n)).compose (gapOr (evenGapOrDim n))) (1 / 36) D := by
      cases b with
      | false =>
          have hdt_even : HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn n)).compose g)
              (1 / 3) d := hasPromiseRandDTDepth_maj_odd_to_even (by norm_num) hnc hdt_odd
          have h41 := promise_majority_amplify_41_seventy_second hdt_even
          obtain ⟨T41, hT41_dep, hT41_err⟩ := (hasPromiseRandDTDepth_iff _ (1 / 72) (41 * d)
            (by norm_num)).mp h41
          have hraw := randDT_simulate_to_hasWAPPDepth hnc.pos_dim hmg_pos hmg_even
            (by omega : 1 ≤ k0) μ false (by norm_num : (0 : ℝ) ≤ 1 / 72)
            (by norm_num : (0 : ℝ) ≤ 1 / 72) le_rfl T41 hT41_err fun e he y =>
              hML e.2 (le_trans (Nat.cast_le.mpr (Nat.le_trans (T41.dtDepth_le_depth e he)
                hT41_dep)) h41_depth_le) y
          have herr : (1 / 72 : ℝ) + 1 / 72 = 1 / 36 := by norm_num
          rw [herr] at hraw
          exact hraw
      | true =>
          have hnc_neg : NonConstant (negPromise g) := by
            obtain ⟨⟨x0, hd0, hv0⟩, ⟨x1, hd1, hv1⟩⟩ := hnc
            exact ⟨⟨x1, hd1, by simp [negPromise, hv1]⟩, ⟨x0, hd0, by simp [negPromise, hv0]⟩⟩
          have hdt_odd_neg := hasPromiseRandDTDepth_maj_odd_neg (by norm_num) hdt_odd
          have hdt_even_neg : HasPromiseRandDTDepth
              ((PromiseBool.ofTotal (majFn n)).compose (negPromise g)) (1 / 3) d :=
            hasPromiseRandDTDepth_maj_odd_to_even (by norm_num) hnc_neg hdt_odd_neg
          have h41 := promise_majority_amplify_41_seventy_second hdt_even_neg
          obtain ⟨T41, hT41_dep, hT41_err⟩ := (hasPromiseRandDTDepth_iff _ (1 / 72) (41 * d)
            (by norm_num)).mp h41
          have hML_neg : ∀ e ∈ T41.entries, ∀ y : Assignment n,
              1 - 1 / 72 ≤ (prodBalancedDist hnc.pos_dim (negBalancedDist μ) y).expect (fun x =>
                multiNoisyInd hnc.pos_dim (1 / 72) ε (negBalancedDist μ) false
                  (Cube.ofSubcube (reachedLeaf e.2 x))) := fun e he y => by
            have hdep_e : (dtDepth e.2 : ℝ) ≤
                (1 / 72 : ℝ) ^ 42 * (n : ℝ) * promiseExpQueryCost g ε :=
              le_trans (Nat.cast_le.mpr (Nat.le_trans (T41.dtDepth_le_depth e he) hT41_dep))
                h41_depth_le
            have horig := hML e.2 hdep_e (fun i => !y i)
            have heq : (prodBalancedDist hnc.pos_dim (negBalancedDist μ) y).expect (fun x =>
                  multiNoisyInd hnc.pos_dim (1 / 72) ε (negBalancedDist μ) false
                    (Cube.ofSubcube (reachedLeaf e.2 x))) =
                (prodBalancedDist hnc.pos_dim μ (fun i => !y i)).expect (fun x =>
                  multiNoisyInd hnc.pos_dim (1 / 72) ε μ true
                    (Cube.ofSubcube (reachedLeaf e.2 x))) := by
              dsimp only [PNP.RandomizedQueryAndCommCore.InputDist.expect]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [prodBalancedDist_negBalancedDist hnc.pos_dim μ y x]
              have hm_eq := multiNoisyInd_negBalancedDist hnc.pos_dim (1 / 72) ε μ true
                (Cube.ofSubcube (reachedLeaf e.2 x))
              simpa using congrArg ((prodBalancedDist hnc.pos_dim μ (fun i => !y i)).prob x * ·) hm_eq
            rw [heq]; exact horig
          have hraw := randDT_simulate_to_hasWAPPDepth hnc.pos_dim hmg_pos hmg_even
            (by omega : 1 ≤ k0) (negBalancedDist μ) false (by norm_num : (0 : ℝ) ≤ 1 / 72)
            (by norm_num : (0 : ℝ) ≤ 1 / 72) le_rfl T41 hT41_err hML_neg
          have herr : (1 / 72 : ℝ) + 1 / 72 = 1 / 36 := by norm_num
          rw [herr] at hraw
          exact hraw
    -- Step 5: Direct hookup into live `BGKW20WAPPOrGapOrSep.theorem4_wapp_maj_gapOr_gt_logb`!
    have hbgkw := theorem4_wapp_maj_gapOr_gt_logb hn_even hmg_even hn_ge1024 hmg_clog hwapp
    have hD_le : (D : ℝ) ≤ (n : ℝ) * ((1 / 72 : ℝ) * ((L : ℝ) + 2) + (L : ℝ) / 32) := by
      dsimp only [D]; push_cast
      have hfl : (Nat.floor ((1 / 72 : ℝ) * (n : ℝ)) : ℝ) ≤ (1 / 72 : ℝ) * (n : ℝ) :=
        Nat.floor_le (by positivity)
      have hmg_r : (evenGapOrDim n : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast hmg_le
      have hk0_r : (k0 : ℝ) ≤ (L : ℝ) / 32 := by
        have h1 : 32 * k0 ≤ L := Nat.mul_div_le L 32
        have h2 : 32 * (k0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
        linarith
      have h1 : (Nat.floor ((1 / 72 : ℝ) * (n : ℝ)) : ℝ) * (evenGapOrDim n : ℝ) ≤
          ((1 / 72 : ℝ) * (n : ℝ)) * ((L : ℝ) + 2) :=
        mul_le_mul hfl hmg_r (Nat.cast_nonneg _) (by positivity)
      have h2 : (n : ℝ) * (k0 : ℝ) ≤ (n : ℝ) * ((L : ℝ) / 32) :=
        mul_le_mul_of_nonneg_left hk0_r (Nat.cast_nonneg _)
      linarith
    have hL_le_logb : (L : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have h2pow : (2 : ℝ) ^ L ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have h16_lt : 16 * ((1 / 72 : ℝ) * ((L : ℝ) + 2) + (L : ℝ) / 32) < (L : ℝ) := by
      have hLr : (64999 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
      linarith
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have h1 : 16 * (D : ℝ) < (n : ℝ) * (L : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left h16_lt hn_pos_r
      linarith
    have h2 : (n : ℝ) * (L : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) :=
      mul_le_mul_of_nonneg_left hL_le_logb (le_of_lt hn_pos_r)
    linarith
  · have hR0 : promiseExpQueryCost g (1 / (N : ℝ)) = 0 :=
      promiseExpQueryCost_eq_zero_of_not_nonConstant (by positivity) hnc
    rw [hR0, mul_zero]
    exact Nat.cast_nonneg d

/-! ### Exact Markov-Truncated Upper Bound (`[P2-GM21-E6]`) -/

private def liftBlockDT {n m : Nat} {α : Type} (i : Fin n) :
    QueryDT (Fin m) Bool α → QueryDT (Fin (n * m)) Bool α
  | .leaf a => .leaf a
  | .branch j cont => .branch (blockIdx i j) fun b => liftBlockDT i (cont b)

private theorem liftBlockDT_eval {n m : Nat} {α : Type} (i : Fin n) (x : Assignment (n * m)) :
    ∀ t : QueryDT (Fin m) Bool α, (liftBlockDT i t).eval x = t.eval (blockSlice x i)
  | .leaf _ => rfl
  | .branch j cont => liftBlockDT_eval i x (cont (x (blockIdx i j)))

private theorem liftBlockDT_queries {n m : Nat} {α : Type} (i : Fin n) (x : Assignment (n * m)) :
    ∀ t : QueryDT (Fin m) Bool α, dtQueries (liftBlockDT i t) x = dtQueries t (blockSlice x i)
  | .leaf _ => rfl
  | .branch j cont => by
      dsimp only [liftBlockDT, dtQueries, genQueries, blockSlice]
      have h := liftBlockDT_queries i x (cont (x (blockIdx i j)))
      dsimp only [dtQueries, blockSlice] at h
      omega

private def dtBind {M : Nat} {α β : Type} :
    QueryDT (Fin M) Bool α → (α → QueryDT (Fin M) Bool β) → QueryDT (Fin M) Bool β
  | .leaf a, k => k a
  | .branch v cont, k => .branch v fun b => dtBind (cont b) k

private theorem dtBind_eval {M : Nat} {α β : Type} (x : Assignment M) :
    ∀ (t : QueryDT (Fin M) Bool α) (k : α → QueryDT (Fin M) Bool β),
      (dtBind t k).eval x = (k (t.eval x)).eval x
  | .leaf _, _ => rfl
  | .branch v cont, k => dtBind_eval x (cont (x v)) k

private theorem dtBind_queries {M : Nat} {α β : Type} (x : Assignment M) :
    ∀ (t : QueryDT (Fin M) Bool α) (k : α → QueryDT (Fin M) Bool β),
      dtQueries (dtBind t k) x = dtQueries t x + dtQueries (k (t.eval x)) x
  | .leaf _, _ => by dsimp only [dtBind, dtQueries, genQueries, QueryDT.eval]; omega
  | .branch v cont, k => by
      dsimp only [dtBind, dtQueries, genQueries, QueryDT.eval]
      have h := dtBind_queries x (cont (x v)) k
      dsimp only [dtQueries] at h
      omega

private def runZipDT {n m : Nat} (f : PromiseBool n) :
    List (Fin n × QueryDT (Fin m) Bool Bool) → Assignment n → QueryDT (Fin (n * m)) Bool Bool
  | [], y => .leaf (f.val y)
  | (i, t) :: rest, y =>
      dtBind (liftBlockDT i t) fun b => runZipDT f rest (Function.update y i b)

private theorem runZipDT_queries {n m : Nat} (f : PromiseBool n) (x : Assignment (n * m)) :
    ∀ (pairs : List (Fin n × QueryDT (Fin m) Bool Bool)) (y : Assignment n),
      dtQueries (runZipDT f pairs y) x =
        (pairs.map fun p => dtQueries p.2 (blockSlice x p.1)).sum
  | [], _ => rfl
  | (i, t) :: rest, y => by
      dsimp only [runZipDT]
      rw [List.map_cons, List.sum_cons, dtBind_queries, liftBlockDT_queries, runZipDT_queries]

private theorem runZipDT_eval_of_all_ok {n m : Nat} (f : PromiseBool n) (g : PromiseBool m)
    (x : Assignment (n * m)) :
    ∀ (pairs : List (Fin n × QueryDT (Fin m) Bool Bool)) (y : Assignment n),
      (∀ i : Fin n, i ∉ pairs.map Prod.fst → y i = g.val (blockSlice x i)) →
      (∀ p ∈ pairs, p.2.eval (blockSlice x p.1) = g.val (blockSlice x p.1)) →
      (runZipDT f pairs y).eval x = f.val (fun i => g.val (blockSlice x i))
  | [], y, hag, _ => by
      dsimp only [runZipDT, QueryDT.eval]
      congr 1; funext i; exact hag i (List.not_mem_nil)
  | (i, t) :: rest, y, hag, hok => by
      dsimp only [runZipDT]
      rw [dtBind_eval, liftBlockDT_eval, hok (i, t) List.mem_cons_self]
      refine runZipDT_eval_of_all_ok f g x rest (Function.update y i (g.val (blockSlice x i)))
        (fun j hj => ?_) (fun p hp => hok p (List.mem_cons_of_mem _ hp))
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]
        exact hag j fun hm => by
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact hji rfl
          · exact hj hrest

private def truncBoolDT {M : Nat} : Nat → QueryDT (Fin M) Bool Bool → QueryDT (Fin M) Bool Bool
  | 0, .leaf b => .leaf b
  | 0, .branch _ _ => .leaf false
  | _ + 1, .leaf b => .leaf b
  | B + 1, .branch v cont => .branch v fun b => truncBoolDT B (cont b)

private theorem truncBoolDT_depth_le {M : Nat} :
    ∀ (B : Nat) (t : QueryDT (Fin M) Bool Bool), dtDepth (truncBoolDT B t) ≤ B
  | 0, .leaf _ => Nat.le_refl 0
  | 0, .branch _ _ => Nat.le_refl 0
  | B + 1, .leaf _ => Nat.zero_le _
  | B + 1, .branch _ cont => by
      dsimp only [truncBoolDT, dtDepth]
      have h0 := truncBoolDT_depth_le B (cont false)
      have h1 := truncBoolDT_depth_le B (cont true)
      omega

private theorem truncBoolDT_eval_of_le {M : Nat} (x : Assignment M) :
    ∀ (B : Nat) (t : QueryDT (Fin M) Bool Bool),
      dtQueries t x ≤ B → (truncBoolDT B t).eval x = t.eval x
  | 0, .leaf _, _ => rfl
  | _ + 1, .leaf _, _ => rfl
  | 0, .branch v cont, hq => by dsimp only [dtQueries, genQueries] at hq; omega
  | B + 1, .branch v cont, hq => by
      dsimp only [dtQueries, genQueries] at hq
      dsimp only [truncBoolDT, QueryDT.eval]
      exact truncBoolDT_eval_of_le x B (cont (x v)) (by dsimp only [dtQueries]; omega)

private theorem iidList_zip_expect_sum {α β : Type} (D : FinDist α) (F : β → α → ℝ) :
    ∀ (idx : List β),
      (FinDist.iidList idx.length D).expect
          (fun ls => ((idx.zip ls).map fun p => F p.1 p.2).sum) =
        (idx.map fun i => D.expect (F i)).sum
  | [] => by simp [FinDist.iidList, FinDist.expect, FinDist.pure]
  | i :: rest => by
      dsimp only [List.length_cons, FinDist.iidList, List.map_cons, List.sum_cons]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hinner : ∀ a : α,
          (FinDist.iidList rest.length D).expect
              (fun ls => (((i :: rest).zip (a :: ls)).map fun p => F p.1 p.2).sum) =
            F i a + (rest.map fun j => D.expect (F j)).sum := fun a => by
        have hcon : (FinDist.iidList rest.length D).expect
              (fun ls => (((i :: rest).zip (a :: ls)).map fun p => F p.1 p.2).sum) =
            (FinDist.iidList rest.length D).expect
              (fun ls => F i a + ((rest.zip ls).map fun p => F p.1 p.2).sum) :=
          (FinDist.iidList rest.length D).expect_congr fun _ _ => rfl
        rw [hcon, PNP.BB19ResilientPtrSeparationCore.finDist_expect_add, FinDist.expect_const,
          iidList_zip_expect_sum D F rest]
      have hrew : D.expect (fun a => (FinDist.iidList rest.length D).expect fun ls =>
            (((i :: rest).zip (a :: ls)).map fun p => F p.1 p.2).sum) =
          D.expect (fun a => F i a + (rest.map fun j => D.expect (F j)).sum) :=
        D.expect_congr fun e _ => hinner e.2
      rw [hrew, PNP.BB19ResilientPtrSeparationCore.finDist_expect_add, FinDist.expect_const,
        List.map_cons, List.sum_cons]

/-- **Exact Markov-Truncated Composition Upper Bound (`[P2-GM21-E6]`):**
For every `n ≥ 1`, every outer partial function `f : PromiseBool n`, and every inner partial
function `g : PromiseBool m`, running an expected-cost `1/(6n)`-error tree for `g` independently
across all `n` blocks and truncating at budget `B := ⌊6 · n · R̄_{1/(6n)}(g)⌋` yields
`HasPromiseRandDTDepth (f.compose g) (1 / 3) ⌊6 · n · R̄_{1/(6n)}(g)⌋` (exact floor, zero `+1`
slack via right-continuity of `Nat.floor`). -/
theorem markov_truncated_compose_ub {n m : Nat} (hn : 0 < n)
    (f : PromiseBool n) (g : PromiseBool m) :
    HasPromiseRandDTDepth (f.compose g) (1 / 3)
      (Nat.floor (6 * (n : ℝ) * promiseExpQueryCost g (1 / (6 * (n : ℝ))))) := by
  classical
  let R : ℝ := promiseExpQueryCost g (1 / (6 * (n : ℝ)))
  let B : Nat := Nat.floor (6 * (n : ℝ) * R)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR_nn : 0 ≤ R := promiseExpQueryCost_nonneg g _
  have hB_gt : 6 * (n : ℝ) * R < (B : ℝ) + 1 := Nat.lt_floor_add_one (6 * (n : ℝ) * R)
  let η : ℝ := ((B : ℝ) + 1 - 6 * (n : ℝ) * R) / (12 * (n : ℝ))
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨c, _, hc_lt, T, hTexp, hTerr⟩ :=
    exists_hasPromiseExpRandDT_lt (g := g) (by positivity : (0 : ℝ) ≤ 1 / (6 * (n : ℝ))) hη_pos
  have h6nc_lt : 6 * (n : ℝ) * c < (B : ℝ) + 1 := by
    have hmul : 6 * (n : ℝ) * η = ((B : ℝ) + 1 - 6 * (n : ℝ) * R) / 2 := by
      dsimp only [η]; have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos; field_simp [hne]; ring
    have h1 := mul_lt_mul_of_pos_left hc_lt (by positivity : (0 : ℝ) < 6 * (n : ℝ))
    linarith
  let compile : List (QueryDT (Fin m) Bool Bool) → QueryDT (Fin (n * m)) Bool Bool := fun ts =>
    truncBoolDT B (runZipDT f ((List.finRange n).zip ts) (fun _ => false))
  let Tcomp : RandDT (n * m) Bool := (FinDist.iidList n T).map compile
  refine (hasPromiseRandDTDepth_iff (f.compose g) (1 / 3) B (by norm_num)).mpr ⟨Tcomp, ?_, ?_⟩
  · refine RandDT.depth_le_of_all Tcomp B fun e he => ?_
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    exact truncBoolDT_depth_le B _
  · intro x hx
    dsimp only [RandDT.eventProb, FinDist.prob, Tcomp]
    rw [FinDist.expect_map]
    -- Pointwise union bound: error ⇒ either `B + 1 ≤ queries` or some block `i` errs.
    let Qfun : List (QueryDT (Fin m) Bool Bool) → ℝ := fun ts =>
      (((List.finRange n).zip ts).map fun p => (dtQueries p.2 (blockSlice x p.1) : ℝ)).sum
    let Efun : List (QueryDT (Fin m) Bool Bool) → ℝ := fun ts =>
      (((List.finRange n).zip ts).map fun p =>
        if p.2.eval (blockSlice x p.1) != g.val (blockSlice x p.1) then (1 : ℝ) else 0).sum
    have hpt : ∀ e ∈ (FinDist.iidList n T).entries,
        (if (compile e.2).eval x != (f.compose g).val x then (1 : ℝ) else 0) ≤
          Qfun e.2 / ((B : ℝ) + 1) + Efun e.2 := fun e he => by
      have hlen : e.2.length = n := by
        have hrec : ∀ (k : Nat) (ev : ℝ × List (QueryDT (Fin m) Bool Bool)),
            ev ∈ (FinDist.iidList k T).entries → ev.2.length = k := fun k => by
          induction k with
          | zero => intro ev hev; simp only [FinDist.iidList, FinDist.pure, List.mem_singleton] at hev
                    rw [hev]; rfl
          | succ k ih =>
              intro ev hev
              obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hev
              dsimp only [FinDist.prod] at he₁
              obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp he₁
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
              simp [ih b hb]
        exact hrec n e he
      have hQ_nn : 0 ≤ Qfun e.2 := by
        dsimp only [Qfun]
        exact List.sum_nonneg fun v hv => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv; exact Nat.cast_nonneg _
      have hE_nn : 0 ≤ Efun e.2 := by
        dsimp only [Efun]
        exact List.sum_nonneg fun v hv => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv; split_ifs <;> norm_num
      have hQ_eq : (dtQueries (runZipDT f ((List.finRange n).zip e.2) (fun _ => false)) x : ℝ) =
          Qfun e.2 := by
        rw [runZipDT_queries]
        dsimp only [Qfun]
        have hcast : ∀ L : List (Fin n × QueryDT (Fin m) Bool Bool),
            ((L.map fun p => dtQueries p.2 (blockSlice x p.1)).sum : ℝ) =
            (L.map fun p => (dtQueries p.2 (blockSlice x p.1) : ℝ)).sum := fun L => by
          induction L with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
        exact hcast _
      by_cases herr_out : (compile e.2).eval x != (f.compose g).val x
      · simp only [herr_out, ↓reduceIte]
        by_cases hq : dtQueries (runZipDT f ((List.finRange n).zip e.2) (fun _ => false)) x ≤ B
        · -- Within budget `B`, so some block must have erred!
          have heval_eq : (compile e.2).eval x =
              (runZipDT f ((List.finRange n).zip e.2) (fun _ => false)).eval x :=
            truncBoolDT_eval_of_le x B _ hq
          have hex_bad : ∃ p ∈ (List.finRange n).zip e.2,
              p.2.eval (blockSlice x p.1) ≠ g.val (blockSlice x p.1) := by
            by_contra hall
            push Not at hall
            have hfsts : ((List.finRange n).zip e.2).map Prod.fst = List.finRange n := by
              rw [List.map_fst_zip]; simp [hlen]
            have hok := runZipDT_eval_of_all_ok f g x ((List.finRange n).zip e.2) (fun _ => false)
              (fun i hi => by rw [hfsts] at hi; exact absurd (List.mem_finRange i) hi) hall
            rw [heval_eq, hok] at herr_out
            dsimp only [PromiseBool.compose] at herr_out
            simp at herr_out
          obtain ⟨p0, hp0_mem, hp0_bad⟩ := hex_bad
          have hE_ge1 : 1 ≤ Efun e.2 := by
            dsimp only [Efun]
            have h1 : (if p0.2.eval (blockSlice x p0.1) != g.val (blockSlice x p0.1)
                then (1 : ℝ) else 0) = 1 := by simp [hp0_bad]
            calc (1 : ℝ)
                = if p0.2.eval (blockSlice x p0.1) != g.val (blockSlice x p0.1) then (1 : ℝ) else 0 :=
                  h1.symm
              _ ≤ (((List.finRange n).zip e.2).map fun p =>
                    if p.2.eval (blockSlice x p.1) != g.val (blockSlice x p.1) then (1 : ℝ) else 0).sum :=
                  List.single_le_sum (fun v hv => by
                    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv; split_ifs <;> norm_num) _
                    (List.mem_map.mpr ⟨p0, hp0_mem, rfl⟩)
          have hdiv_nn : 0 ≤ Qfun e.2 / ((B : ℝ) + 1) := div_nonneg hQ_nn (by positivity)
          linarith
        · -- Exceeded budget `B`: `B + 1 ≤ Qfun e.2`, so `1 ≤ Qfun e.2 / (B + 1)`.
          have hge : (B : ℝ) + 1 ≤ Qfun e.2 := by
            rw [← hQ_eq]
            have : B + 1 ≤ dtQueries (runZipDT f ((List.finRange n).zip e.2) (fun _ => false)) x :=
              by omega
            exact_mod_cast this
          have hdiv_ge1 : 1 ≤ Qfun e.2 / ((B : ℝ) + 1) :=
            (one_le_div (by positivity : (0 : ℝ) < (B : ℝ) + 1)).mpr hge
          linarith
      · simp only [herr_out]
        exact add_nonneg (div_nonneg hQ_nn (by positivity)) hE_nn
    have hexp_le : (FinDist.iidList n T).expect
          (fun ts => if (compile ts).eval x != (f.compose g).val x then (1 : ℝ) else 0) ≤
        (FinDist.iidList n T).expect (fun ts => Qfun ts / ((B : ℝ) + 1)) +
        (FinDist.iidList n T).expect Efun := by
      rw [← PNP.BB19ResilientPtrSeparationCore.finDist_expect_add]
      exact (FinDist.iidList n T).expect_le_expect hpt
    have hQ_exp : (FinDist.iidList n T).expect (fun ts => Qfun ts / ((B : ℝ) + 1)) ≤ 1 / 6 := by
      have hdiv_out : (FinDist.iidList n T).expect (fun ts => Qfun ts / ((B : ℝ) + 1)) =
          ((FinDist.iidList n T).expect Qfun) / ((B : ℝ) + 1) := by
        rw [div_eq_mul_inv, mul_comm, ← FinDist.expect_const_mul]
        exact (FinDist.iidList n T).expect_congr fun _ _ => by ring
      rw [hdiv_out]
      have hEQ : (FinDist.iidList n T).expect Qfun ≤ (n : ℝ) * c := by
        have hlen_fr : (List.finRange n).length = n := List.length_finRange
        have hsum := iidList_zip_expect_sum T (fun (i : Fin n) t => (dtQueries t (blockSlice x i) : ℝ))
          (List.finRange n)
        rw [hlen_fr] at hsum
        dsimp only [Qfun]
        rw [hsum]
        have hbound : ((List.finRange n).map fun i =>
              T.expect (fun t => (dtQueries t (blockSlice x i) : ℝ))).sum ≤
            ((List.finRange n).map fun _ => c).sum := by
          have haux : ∀ L : List (Fin n),
              (L.map fun i => T.expect (fun t => (dtQueries t (blockSlice x i) : ℝ))).sum ≤
              (L.map fun _ => c).sum := fun L => by
            induction L with
            | nil => exact le_rfl
            | cons i rest ih =>
                simp only [List.map_cons, List.sum_cons]
                have hi : T.expect (fun t => (dtQueries t (blockSlice x i) : ℝ)) ≤ c := by
                  have h1 := hTexp (blockSlice x i) (hx.1 i)
                  rw [randExpCost_eq_avgQueries] at h1
                  exact h1
                linarith
          exact haux (List.finRange n)
        have hconst_sum : ((List.finRange n).map fun _ => c).sum = (n : ℝ) * c := by
          rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
        linarith
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) + 1) (by norm_num : (0 : ℝ) < 6)]
      linarith
    have hE_exp : (FinDist.iidList n T).expect Efun ≤ 1 / 6 := by
      have hlen_fr : (List.finRange n).length = n := List.length_finRange
      have hsum := iidList_zip_expect_sum T
        (fun (i : Fin n) t => if t.eval (blockSlice x i) != g.val (blockSlice x i) then (1 : ℝ) else 0)
        (List.finRange n)
      rw [hlen_fr] at hsum
      dsimp only [Efun]
      rw [hsum]
      have hbound : ((List.finRange n).map fun i => T.expect fun t =>
            if t.eval (blockSlice x i) != g.val (blockSlice x i) then (1 : ℝ) else 0).sum ≤
          ((List.finRange n).map fun _ => (1 / (6 * (n : ℝ)))).sum := by
        have haux : ∀ L : List (Fin n),
            (L.map fun i => T.expect fun t =>
              if t.eval (blockSlice x i) != g.val (blockSlice x i) then (1 : ℝ) else 0).sum ≤
            (L.map fun _ => (1 / (6 * (n : ℝ)))).sum := fun L => by
          induction L with
          | nil => exact le_rfl
          | cons i rest ih =>
              simp only [List.map_cons, List.sum_cons]
              have hi : T.expect (fun t =>
                    if t.eval (blockSlice x i) != g.val (blockSlice x i) then (1 : ℝ) else 0) ≤
                  1 / (6 * (n : ℝ)) := by
                have hrel := hTerr (blockSlice x i) (hx.1 i)
                have heq : T.expect (fun t =>
                      if t.eval (blockSlice x i) != g.val (blockSlice x i) then (1 : ℝ) else 0) =
                    T.relErrProb g.promiseRel (blockSlice x i) := by
                  dsimp only [RandDT.relErrProb]
                  exact T.expect_congr fun e _ => by
                    have hdi := hx.1 i
                    by_cases he : e.2.eval (blockSlice x i) = g.val (blockSlice x i)
                    · have hpr : g.promiseRel (blockSlice x i) (e.2.eval (blockSlice x i)) :=
                        fun _ => he
                      have hne : (e.2.eval (blockSlice x i) != g.val (blockSlice x i)) = false := by
                        simp [he]
                      simp only [hpr, hne, Bool.false_eq_true, ↓reduceIte]
                    · have hpr : ¬ g.promiseRel (blockSlice x i) (e.2.eval (blockSlice x i)) :=
                        fun h => he (h hdi)
                      have hne : (e.2.eval (blockSlice x i) != g.val (blockSlice x i)) = true := by
                        simp [he]
                      simp only [hpr, hne, ↓reduceIte]
                rw [heq]; exact hrel
              linarith
        exact haux (List.finRange n)
      have hconst_sum : ((List.finRange n).map fun _ => (1 / (6 * (n : ℝ)))).sum = 1 / 6 := by
        rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul]
        have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hne]
      linarith
    linarith

/-- **Theorem 2 Upper Bound (Exact `6 n · R̄_{1/(6n)}(g)` Form, `[P2-GM21-E6]`):**
For every `n ≥ 1` and every `g : PromiseBool m`,
`R_{1/3}(Maj_n ◦ g^n) ≤ ⌊6 · n · R̄_{1/(6n)}(g)⌋`. -/
theorem theorem2_maj_composition_ub_exact {n m : Nat} (hn : 0 < n) (g : PromiseBool m) :
    HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn n)).compose g) (1 / 3)
      (Nat.floor (6 * (n : ℝ) * promiseExpQueryCost g (1 / (6 * (n : ℝ))))) :=
  markov_truncated_compose_ub hn (PromiseBool.ofTotal (majFn n)) g

/-- **Theorem 2 Upper Bound (Matching `42 n · R̄_{1/n}(g)` Form, `[P2-GM21-E6]` & `[GM21-E2]`):**
For every `n ≥ 16` and every `g : PromiseBool m`, combining `theorem2_maj_composition_ub_exact`
with Claim 7 (`k = 2`, `4k - 1 = 7`, `(1/n)^2 ≤ 1/(6n)`) yields
`R_{1/3}(Maj_n ◦ g^n) ≤ ⌊42 · n · R̄_{1/n}(g)⌋`. -/
theorem theorem2_maj_composition_ub_matching {n m : Nat} (hn : 16 ≤ n) (g : PromiseBool m) :
    HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn n)).compose g) (1 / 3)
      (Nat.floor (42 * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ)))) := by
  have hn_pos : 0 < n := by omega
  have h16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv_le16 : 1 / (n : ℝ) ≤ 1 / 16 := by
    rw [one_div, one_div]; exact inv_anti₀ (by norm_num) h16_r
  have hsq_le : (1 / (n : ℝ)) ^ 2 ≤ 1 / (6 * (n : ℝ)) := by
    rw [one_div_pow, one_div, one_div]
    refine inv_anti₀ (by positivity) ?_
    nlinarith
  have hR_le : promiseExpQueryCost g (1 / (6 * (n : ℝ))) ≤
      7 * promiseExpQueryCost g (1 / (n : ℝ)) := by
    have h1 := promiseExpQueryCost_antitone g (by positivity) hsq_le
    have h2 := (claim7_promiseExpQueryCost g (k := 2) (by decide) (by positivity) hinv_le16).1
    have h7 : ((4 * 2 - 1 : Nat) : ℝ) = 7 := by norm_num
    rw [h7] at h2
    exact le_trans h1 h2
  have hfl_le : Nat.floor (6 * (n : ℝ) * promiseExpQueryCost g (1 / (6 * (n : ℝ)))) ≤
      Nat.floor (42 * (n : ℝ) * promiseExpQueryCost g (1 / (n : ℝ))) := by
    refine Nat.floor_mono ?_
    have hm := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ 6 * (n : ℝ))
    linarith
  obtain ⟨T, hTdep, hTerr⟩ := theorem2_maj_composition_ub_exact hn_pos g
  exact ⟨T, Nat.le_trans hTdep hfl_le, hTerr⟩

/-- **Theorem 2 Tight Equivalence (`R_{1/3}(Maj_N ◦ g^N) = Θ(N · R̄_{1/N}(g))`):**
For every `N ≥ 2 ^ 65000` and every partial Boolean function `g : PromiseBool m`:
1. **Lower Bound:** every `1/3`-error randomized decision tree computing `Maj_N ◦ g^N` has depth
   `d ≥ ((1 / 72)^42 / (8 * 64 * 41)) · N · R̄_{1/N}(g)`.
2. **Upper Bounds:** `Maj_N ◦ g^N` admits `1/3`-error randomized decision trees of depth at most
   `⌊6 · N · R̄_{1/(6N)}(g)⌋` and at most `⌊42 · N · R̄_{1/N}(g)⌋`. -/
theorem theorem2_maj_composition_tight {N m : Nat} (hN : 2 ^ 65000 ≤ N) (g : PromiseBool m) :
    (∀ d : Nat, HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn N)).compose g) (1 / 3) d →
      ((1 / 72 : ℝ) ^ 42 / (8 * 64 * 41)) * (N : ℝ) * promiseExpQueryCost g (1 / (N : ℝ)) ≤
        (d : ℝ)) ∧
    HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn N)).compose g) (1 / 3)
      (Nat.floor (6 * (N : ℝ) * promiseExpQueryCost g (1 / (6 * (N : ℝ))))) ∧
    HasPromiseRandDTDepth ((PromiseBool.ofTotal (majFn N)).compose g) (1 / 3)
      (Nat.floor (42 * (N : ℝ) * promiseExpQueryCost g (1 / (N : ℝ)))) := by
  have hN_ge16 : 16 ≤ N := by
    have hpow2 : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b :=
      fun _ _ hab => Nat.pow_le_pow_right (by decide) hab
    exact le_trans (hpow2 4 65000 (by decide)) hN
  exact ⟨fun _ hdt => theorem2_maj_composition_lb hN g hdt,
    theorem2_maj_composition_ub_exact (by omega) g,
    theorem2_maj_composition_ub_matching hN_ge16 g⟩

/-! ## Section 3: Concrete `decide` Witnesses, `BGKW20` Bridge, & Peano-Free Atlas -/

/-- Kernel-checked finite witnesses for `[GM21-E1]`, `[GM21-E5]`, and `[P2-GM21-E6]`:
1. Exact `r = 41` clears `1/72` (`72 · binomTailThirdNum 41 21 ≤ 3^41`) while `r = 39` strictly
   fails (`3^39 < 72 · binomTailThirdNum 39 20`);
2. Factor-of-2 constant identity `41 * 2 * (4 * 64) = 8 * 64 * 41`;
3. Exact odd-`N` complementation and 1-coordinate fixing on `h = 2` (`Maj_6 → Maj_5 → Maj_4`). -/
theorem gm21_concrete_decide_witnesses :
    (72 * binomTailThirdNum 41 21 ≤ 3 ^ 41) ∧
    (3 ^ 39 < 72 * binomTailThirdNum 39 20) ∧
    (41 * 2 * (4 * 64) = 8 * 64 * 41) ∧
    (∀ y : Assignment 5, majFn 6 (appendBit y false) = majFn 5 y) ∧
    (∀ y : Assignment 4, majFn 5 (appendBit y true) = majFn 4 y) ∧
    (∀ y : Assignment 5, majFn 5 (fun i => !y i) = !(majFn 5 y)) :=
  ⟨by decide, by decide, by decide,
   fun y => majFn_even_fix_false 2 y,
   fun y => majFn_odd_fix_true 2 y,
   fun y => majFn_odd_complement 2 y⟩

/-- Unified GM '21 Majority Composition package collecting all key theorems across Modules 1–4
together with the live `BGKW20` separation package. -/
def GM21MajorityCompositionPackage : Prop :=
  -- Module 1: Promise Aborting Minimax (Lemmas 8–9), Claim 7 (`[GM21-E2]`), & `r = 41` (`[GM21-E1]`)
  (type_of% @hasPromiseAbortRandDepth_ofTotal_iff) ∧
  (type_of% @hasPromiseExpRandDT_ofTotal_iff) ∧
  (type_of% @lemma8_promise_abort_vs_exp) ∧
  (type_of% @promise_yao_minimax_farkas) ∧
  (type_of% @lemma9_promise_abort_minimax) ∧
  (type_of% @claim7_worstCase) ∧
  (type_of% @claim7_expected) ∧
  (type_of% @claim7_promiseExpQueryCost) ∧
  (type_of% @exact_r41_and_r39_witnesses) ∧
  (type_of% @promise_majority_amplify_41_seventy_second) ∧
  -- Module 2: Smart Trees, Claims 10–12, Hard Side Lemma (`[GM21-E3]`), & Leaf Lemma (`[GM21-E4]`)
  (type_of% @claim10_smart_err_eq_exp_relErr) ∧
  (type_of% @claim11_relErr_implies_noisy) ∧
  (type_of% @claim12_one_sided_relErr_spillover) ∧
  (type_of% @hard_side_lemma) ∧
  (type_of% @leaf_lemma) ∧
  -- Module 3: Claim 13, Multileaf Lemma, Simulation Lemma (`[GM21-E5]`), & Theorem 3 (`[GM21-E1]`)
  (type_of% @claim13_shallow_block_fraction) ∧
  (type_of% @multileaf_lemma) ∧
  (type_of% @gapOrQ_spec) ∧
  (type_of% @simulation_lemma) ∧
  (type_of% @conicalJunta_to_hasWAPPDepth) ∧
  (type_of% @randDT_simulate_to_hasWAPPDepth) ∧
  (type_of% @gm21_e1_exponent_repair) ∧
  (type_of% @theorem3_explicit_gapOr_reduction) ∧
  (type_of% @theorem3_asymptotic_gapOr_reduction) ∧
  -- Module 4: Odd-`N` Complementation, Theorem 2 Tight Bounds (`[P2-GM21-E6]`), & Witnesses
  (type_of% @hasPromiseRandDTDepth_maj_even_to_odd) ∧
  (type_of% @hasPromiseRandDTDepth_maj_odd_to_even) ∧
  (type_of% @hasPromiseRandDTDepth_maj_odd_neg) ∧
  (type_of% @theorem2_maj_composition_lb) ∧
  (type_of% @markov_truncated_compose_ub) ∧
  (type_of% @theorem2_maj_composition_ub_exact) ∧
  (type_of% @theorem2_maj_composition_ub_matching) ∧
  (type_of% @theorem2_maj_composition_tight) ∧
  (type_of% @gm21_concrete_decide_witnesses) ∧
  -- Live BGKW '20 separation package bridge
  PNP.BGKW20NoisyCompositionAtlas.BGKW20SeparationPackage

/-- Verified inhabitant of `GM21MajorityCompositionPackage` (Peano-free). -/
theorem gm21_majority_composition_package : GM21MajorityCompositionPackage :=
  ⟨@hasPromiseAbortRandDepth_ofTotal_iff,
   @hasPromiseExpRandDT_ofTotal_iff,
   @lemma8_promise_abort_vs_exp,
   @promise_yao_minimax_farkas,
   @lemma9_promise_abort_minimax,
   @claim7_worstCase,
   @claim7_expected,
   @claim7_promiseExpQueryCost,
   exact_r41_and_r39_witnesses,
   @promise_majority_amplify_41_seventy_second,
   @claim10_smart_err_eq_exp_relErr,
   @claim11_relErr_implies_noisy,
   @claim12_one_sided_relErr_spillover,
   @hard_side_lemma,
   @leaf_lemma,
   @claim13_shallow_block_fraction,
   @multileaf_lemma,
   @gapOrQ_spec,
   @simulation_lemma,
   @conicalJunta_to_hasWAPPDepth,
   @randDT_simulate_to_hasWAPPDepth,
   @gm21_e1_exponent_repair,
   @theorem3_explicit_gapOr_reduction,
   @theorem3_asymptotic_gapOr_reduction,
   @hasPromiseRandDTDepth_maj_even_to_odd,
   @hasPromiseRandDTDepth_maj_odd_to_even,
   @hasPromiseRandDTDepth_maj_odd_neg,
   @theorem2_maj_composition_lb,
   @markov_truncated_compose_ub,
   @theorem2_maj_composition_ub_exact,
   @theorem2_maj_composition_ub_matching,
   @theorem2_maj_composition_tight,
   gm21_concrete_decide_witnesses,
   PNP.BGKW20NoisyCompositionAtlas.bgkw20_separation_package⟩

/-- **Four Peano-Free Complexity Barrier Anchors (`gm21_four_peano_free_barriers`):**
Fences GM '21 against all four live complexity-theoretic barrier modules without assuming Peano
consistency (`AlgebrizationBarrier`, `NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, and
`GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence`). -/
theorem gm21_four_peano_free_barriers :
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of%
      @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence) :=
  PNP.BGKW20NoisyCompositionAtlas.bgkw20_four_peano_free_barriers

/-- **Peano-Free GM '21 Majority-Composition & Four-Barrier Atlas (`gm21_peano_free_atlas`):**
Bundles `gm21_majority_composition_package` (including `BGKW20SeparationPackage`) and
`gm21_four_peano_free_barriers` strictly without any Peano consistency hypothesis. -/
theorem gm21_peano_free_atlas :
    GM21MajorityCompositionPackage ∧ (type_of% @gm21_four_peano_free_barriers) :=
  ⟨gm21_majority_composition_package, gm21_four_peano_free_barriers⟩

/-! ## Section 4: Strictly Isolated Peano Capstone -/

/-- **Strictly Isolated Peano Capstone (`gm21_majority_composition_and_barrier_atlas`):**
The **sole** declaration across all four GM '21 modules carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs `gm21_peano_free_atlas` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization oracle wordwise
unprovability, Razborov–Rudich anti-largeness, indirect-diagonalization quartic tableau ceiling,
Williams `n + G` Tseitin frontier, and `NP`/`coNP` `Kt` polarity). -/
theorem gm21_majority_composition_and_barrier_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GM21MajorityCompositionPackage ∧
    (type_of% @gm21_four_peano_free_barriers) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨gm21_majority_composition_package,
   gm21_four_peano_free_barriers,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GM21MajorityCompositionAtlas
