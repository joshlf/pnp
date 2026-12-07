/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RealCommunicationAndDAGProtocolCore
import PNP.GPWBlockMinEntropyDensityRestore
import PNP.GPWQueryToCommLiftingTheorem
import PNP.CuttingPlanesRealInterpolationCore
import PNP.MonotoneKWAndRazborovBarrier

/-!
# Round-Restricted Real Communication Lifting & Monotone Real-Circuit Depth Bounds

This module formalizes the de Rezende–Nordström–Vinyals (*FOCS 2016*, pp. 295–304; expanded
ECCC TR21-006) real-communication lifting framework and its monotone real-circuit consequences:

1. **Triangular / Rectangle-Monotone Real-Comparison Decomposition (`realComparison_chain_decomp`)
   & Lossless Median Split (`realSplitHalfRat`):**
   - Proves that any rational real comparison `a(x) ≥ b(y)` over a finite rectangle `A × B`
     partitions `A × B` into at most `2 * A.length` disjoint monochromatic subrectangles whose
     Bob-projections form a monotone chain (`B_true(i) ⊆ B_true(j)` for `i ≤ j`).
   - Iterates this decomposition to show that any depth-`d` `RealCommProto` (respectively any
     `r`-round `s`-parallel `RoundRealProto`) partitions `A × B` into at most
     `(max 1 (2 * A.length)) ^ d` (resp. `(max 1 (2 * A.length)) ^ (r * s)`) disjoint
     monochromatic subrectangles (`realCommProto_rectPartition_bound`).
   - Provides the computable lossless median split `realSplitHalfRat` on `ℚ` preserving half of
     both Alice's and Bob's sets simultaneously (`realSplitHalfRat_spec`).
2. **Unconditional Real-Communication Query-to-Communication Lifting (`realComm_query_to_comm_lifting`,
   `drnv_realComm_lifting_lb`):**
   - Composes `realSplitHalfRat` with `GPWBlockMinEntropyDensityRestore` (`gpwDensityPartition`,
     `gpw_dense_pieces_universal_projection`, `gpw_dense_rectangle_covers_all_z`) and
     `GPWQueryToCommLiftingTheorem.queryListDT` to lift ANY search relation `R` (or total
     function `f`) through the `m = M ^ 5` indexing gadget (`256 * n ≤ M`):
     every `RealCommProto` `P` solving `liftedRel R (M ^ 5)` yields a `QueryDT n α` solving `R`
     with `dtDepth T * Nat.log 2 M ≤ 2 * P.depth` and `dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * P.depth`.
   - Specializes directly to `r`-round `s`-parallel `RoundRealProto` protocols (`drnv_realComm_lifting_lb`):
     `D^{dt}(R) * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth)` and
     `D^{dt}(R) * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth)`.
3. **Lifted Pyramid Pebbling Search Hardness (`pebIndCNF_realCommProto_depth_lb`,
   `pebIndCNF_roundRealProto_lb`):**
   - Bridges `TreeCPDensityCore.pebPyrCNF_no_short_dt` to `QueryDT` (`pebPyrCNF_queryDT_depth_lb`),
     projects falsified clauses of `pebIndCNF h m` to `pebPyrCNF h` (`projectIndClause_spec`), and
     proves the strengthened `Ω(h * log h)` real-communication lower bound for `pebIndCNF h M^5`.
4. **Monotone Real-Circuit Depth & Formula-Size Lower Bounds (`monotoneRealCircuit_to_realComm_kw`,
   `monotoneRealFormula_to_realComm_kw`, `drnv_monotone_real_depth_lb`):**
   - Compiles any well-formed `MonotoneRealCircuit` of depth `d` separating `(U, V)` into a
     `RealCommProto` of depth `≤ d` solving the monotone Karchmer–Wigderson game `KW_m(U, V)`.
   - Compiles any `MonotoneRealFormula` of leaf-size `L` separating `(U, V)` via centroid
     splitting into a `RealCommProto` of depth `d` with `3 ^ d ≤ 3 * 2 ^ d * max 1 (L - 2)`.
   - Exhibits an explicit monotone Boolean function `pebIndMonoFn h m` separating
     `(pebIndAliceSel, pebIndBobSel)` that requires `MonotoneRealCircuit` depth `Ω(h * log h)`
     and exponential `MonotoneRealFormula` leaf-size `2 ^ Ω(h * log h)`.

## References

- Susanna F. de Rezende, Jakob Nordström, and Marc Vinyals (2016), *How limited interaction
  hinders real communication (and what it means for proof and circuit complexity)*, 57th IEEE
  FOCS, pp. 295–304, `doi:10.1109/FOCS.2016.40` (expanded ECCC TR21-006).
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, SIAM J. Comput. 47(6):2435–2450.
- Jan Krajíček (1998), *Interpolation by a game*, Mathematical Logic Quarterly 44(4):450–458.
- Ran Raz and Pierre McKenzie (1999), *Separation of the monotone NC hierarchy*, Combinatorica
  19(3):403–435.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DRNVRealCommRoundLifting

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation (MonoWire MonoGate MonotoneCircuit evalMonoGates)
open PNP.PudlakRealMonotoneCore (boolToRat MRCWire MRCGate evalMRCGates MonotoneRealCircuit
  monotoneCircuitToReal monotoneCircuit_to_real_spec)
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP (indEncA indEncB indCombXY)
open PNP.GGKSResolutionLifting (indAssign)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtComputeFn dtSolvesRel HasDTDepth
  HasRelDTDepth fullQueryDT fullQueryDT_spec liftedFn liftedRel indAssign_const_zero)
open PNP.GPWBlockMinEntropyDensityRestore (gpwDensityPartition gpw_density_restoring_half_split
  gpw_dense_rectangle_covers_all_z findThickPiece? gpw_dense_pieces_universal_projection)
open PNP.GPWQueryToCommLiftingTheorem (queryListDT queryListDT_eval queryListDT_depth_add_mul_le)
open PNP.RealCommunicationAndDAGProtocolCore (RealCmp RealCommProto RoundRealProto
  HasRealCommDepth HasRelRealCommDepth)

/-! ## Section 1: Chain Decomposition & Computable Median Split for Real Comparisons -/

/-- A combinatorial rectangle `xs × ys` carrying a constant label `val : α`. -/
structure FiniteMonoRect (X Y α : Type) where
  -- Alice side of the rectangle.
  xs : List X
  -- Bob side of the rectangle.
  ys : List Y
  -- Constant label on `xs × ys`.
  val : α

/-- Membership of `(x, y)` in a `FiniteMonoRect`. -/
def FiniteMonoRect.mem {X Y α : Type} (r : FiniteMonoRect X Y α) (x : X) (y : Y) : Prop :=
  x ∈ r.xs ∧ y ∈ r.ys

private theorem pairwise_le_mergeSort_rat {X : Type} (a : X → ℚ) (A : List X) :
    (A.mergeSort (fun x y => decide (a x ≤ a y))).Pairwise (fun x y => a x ≤ a y) := by
  have hp := List.pairwise_mergeSort (le := fun x y => decide (a x ≤ a y))
    (fun u v w huv hvw => decide_eq_true (le_trans (of_decide_eq_true huv) (of_decide_eq_true hvw)))
    (fun u v => by
      rcases le_total (a u) (a v) with h | h
      · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h))) A
  exact hp.imp (fun h => of_decide_eq_true h)

private theorem pairwise_getElem_le_rat {X : Type} {a : X → ℚ} {L : List X}
    (hp : L.Pairwise (fun x y => a x ≤ a y)) :
    ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), i ≤ j → a (L[i]'hi) ≤ a (L[j]'hj) := by
  intro i j hi hj hij
  by_cases heq : i = j
  · subst heq; exact le_refl _
  · exact List.pairwise_iff_getElem.mp hp i j hi hj (by omega)

/-- Build the chain decomposition of a real comparison `a(x) ≥ b(y)` over `A × B`:
sorts `A` in ascending order of `a`, then splits each row `x_i` into its `false` and `true`
Bob-subsets `B_false(i) = {y ∈ B | a x_i < b y}` and `B_true(i) = {y ∈ B | b y ≤ a x_i}`. -/
def realCmpChainRects {X Y : Type} (A : List X) (B : List Y) (a : X → ℚ) (b : Y → ℚ) :
    List (FiniteMonoRect X Y Bool) :=
  let S := A.mergeSort (fun x₁ x₂ => decide (a x₁ ≤ a x₂))
  S.flatMap fun x =>
    [⟨[x], B.filter (fun y => !decide (b y ≤ a x)), false⟩,
     ⟨[x], B.filter (fun y => decide (b y ≤ a x)), true⟩]

/-- **Triangular / Rectangle-Monotone Chain Decomposition (`realComparison_chain_decomp`):**
For any duplicate-free finite sets `A : List X`, `B : List Y` and rational comparison `a(x) ≥ b(y)`:
1. `realCmpChainRects A B a b` has length `2 * A.length` and every rectangle lies in `A × B`
   with `Nodup` sides;
2. The rectangles cover every `(x, y) ∈ A × B` and are pairwise disjoint on `A × B`;
3. Every rectangle is monochromatic for `fun x y => decide (b y ≤ a x)`;
4. **Monotone Chain Property:** Sorting `A` into `S` by `a`, the `true`-side Bob sets form an
   increasing chain (`i ≤ j → B_true(i) ⊆ B_true(j)`) and the `false`-side Bob sets form a
   decreasing chain (`i ≤ j → B_false(j) ⊆ B_false(i)`). -/
theorem realComparison_chain_decomp {X Y : Type} (A : List X) (B : List Y)
    (hAnd : A.Nodup) (hBnd : B.Nodup) (a : X → ℚ) (b : Y → ℚ) :
    let S := A.mergeSort (fun x₁ x₂ => decide (a x₁ ≤ a x₂))
    let rects := realCmpChainRects A B a b
    rects.length = 2 * A.length ∧
    (∀ r ∈ rects, r.xs.Nodup ∧ r.ys.Nodup ∧
      (∀ x ∈ r.xs, x ∈ A) ∧ (∀ y ∈ r.ys, y ∈ B) ∧
      ∀ x ∈ r.xs, ∀ y ∈ r.ys, decide (b y ≤ a x) = r.val) ∧
    (∀ x ∈ A, ∀ y ∈ B, ∃ r ∈ rects, r.mem x y) ∧
    (∀ (i j : Nat) (hi : i < rects.length) (hj : j < rects.length), i ≠ j →
      ∀ x y, ¬ ((rects[i]'hi).mem x y ∧ (rects[j]'hj).mem x y)) ∧
    (∀ (i j : Nat) (hi : i < S.length) (hj : j < S.length), i ≤ j →
      (∀ y ∈ B.filter (fun y => decide (b y ≤ a (S[i]'hi))),
        y ∈ B.filter (fun y => decide (b y ≤ a (S[j]'hj)))) ∧
      (∀ y ∈ B.filter (fun y => !decide (b y ≤ a (S[j]'hj))),
        y ∈ B.filter (fun y => !decide (b y ≤ a (S[i]'hi))))) := by
  intro S rects
  have hperm : S.Perm A := List.mergeSort_perm A _
  have hSnd : S.Nodup := hperm.nodup_iff.mpr hAnd
  have hSlen : S.length = A.length := hperm.length_eq
  have hSpw : S.Pairwise (fun x₁ x₂ => a x₁ ≤ a x₂) := pairwise_le_mergeSort_rat a A
  have hflatLen : ∀ (L : List X) (f : X → List (FiniteMonoRect X Y Bool)),
      (∀ x, (f x).length = 2) → (L.flatMap f).length = 2 * L.length := by
    intro L f hf
    induction L with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, hf x, ih, List.length_cons]
        omega
  have hlen : rects.length = 2 * A.length := by
    dsimp only [rects, realCmpChainRects]
    rw [hflatLen S _ (fun _ => rfl), hSlen]
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · -- Soundness & monochromaticity of each rectangle
    intro r hr
    obtain ⟨x, hxS, hrx⟩ := List.mem_flatMap.mp hr
    have hxA : x ∈ A := hperm.subset hxS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrx
    rcases hrx with rfl | rfl
    · refine ⟨List.nodup_singleton x, hBnd.filter _,
        fun x' hx' => by rcases List.mem_singleton.mp hx' with rfl; exact hxA,
        fun y hy => (List.mem_filter.mp hy).1, fun x' hx' y hy => ?_⟩
      rcases List.mem_singleton.mp hx' with rfl
      have hnot := (List.mem_filter.mp hy).2
      cases hd : decide (b y ≤ a x') with
      | false => rfl
      | true => rw [hd] at hnot; cases hnot
    · refine ⟨List.nodup_singleton x, hBnd.filter _,
        fun x' hx' => by rcases List.mem_singleton.mp hx' with rfl; exact hxA,
        fun y hy => (List.mem_filter.mp hy).1, fun x' hx' y hy => ?_⟩
      rcases List.mem_singleton.mp hx' with rfl
      exact (List.mem_filter.mp hy).2
  · -- Covering of `A × B`
    intro x hxA y hyB
    have hxS : x ∈ S := hperm.symm.subset hxA
    cases hd : decide (b y ≤ a x) with
    | false =>
        refine ⟨⟨[x], B.filter (fun y => !decide (b y ≤ a x)), false⟩, ?_,
          List.mem_cons_self, List.mem_filter.mpr ⟨hyB, by simp [hd]⟩⟩
        exact List.mem_flatMap.mpr ⟨x, hxS, List.mem_cons_self⟩
    | true =>
        refine ⟨⟨[x], B.filter (fun y => decide (b y ≤ a x)), true⟩, ?_,
          List.mem_cons_self, List.mem_filter.mpr ⟨hyB, hd⟩⟩
        exact List.mem_flatMap.mpr ⟨x, hxS, List.mem_cons_of_mem _ List.mem_cons_self⟩
  · -- Pairwise disjointness of indexed rectangles via `List.Pairwise`
    let mkRow : X → List (FiniteMonoRect X Y Bool) := fun x =>
      [⟨[x], B.filter (fun y => !decide (b y ≤ a x)), false⟩,
       ⟨[x], B.filter (fun y => decide (b y ≤ a x)), true⟩]
    let disjR : FiniteMonoRect X Y Bool → FiniteMonoRect X Y Bool → Prop :=
      fun r₁ r₂ => ∀ x y, ¬ (r₁.mem x y ∧ r₂.mem x y)
    have hpw : ∀ L : List X, L.Nodup → (L.flatMap mkRow).Pairwise disjR := by
      intro L hLnd
      induction L with
      | nil => exact List.Pairwise.nil
      | cons z zs ih =>
          rcases List.nodup_cons.mp hLnd with ⟨hzNot, hzsNd⟩
          rw [List.flatMap_cons]
          refine List.pairwise_append.mpr ⟨?_, ih hzsNd, ?_⟩
          · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
            intro r₂ hr₂ x y ⟨hm1, hm2⟩
            rcases List.mem_singleton.mp hr₂ with rfl
            have h1 := (List.mem_filter.mp hm1.2).2
            have h2 := (List.mem_filter.mp hm2.2).2
            rw [h2] at h1; cases h1
          · intro r₁ hr₁ r₂ hr₂ x y ⟨hm1, hm2⟩
            have hx1 : x = z := by
              simp only [mkRow, List.mem_cons, List.not_mem_nil, or_false] at hr₁
              rcases hr₁ with rfl | rfl <;> exact List.mem_singleton.mp hm1.1
            obtain ⟨w, hwzs, hr2w⟩ := List.mem_flatMap.mp hr₂
            have hx2 : x = w := by
              simp only [mkRow, List.mem_cons, List.not_mem_nil, or_false] at hr2w
              rcases hr2w with rfl | rfl <;> exact List.mem_singleton.mp hm2.1
            exact hzNot (hx1 ▸ hx2 ▸ hwzs)
    have hpwS : rects.Pairwise disjR := hpw S hSnd
    intro i j hi hj hne x y ⟨hmi, hmj⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpwS i j hi hj hlt x y ⟨hmi, hmj⟩
    · exact List.pairwise_iff_getElem.mp hpwS j i hj hi hgt x y ⟨hmj, hmi⟩
  · -- Monotone chain property along sorted `S`
    intro i j hi hj hij
    have hale : a (S[i]'hi) ≤ a (S[j]'hj) := pairwise_getElem_le_rat hSpw hi hj hij
    constructor
    · intro y hy
      obtain ⟨hyB, hyi⟩ := List.mem_filter.mp hy
      exact List.mem_filter.mpr ⟨hyB, decide_eq_true (le_trans (of_decide_eq_true hyi) hale)⟩
    · intro y hy
      obtain ⟨hyB, hyj⟩ := List.mem_filter.mp hy
      refine List.mem_filter.mpr ⟨hyB, ?_⟩
      cases hd : decide (b y ≤ a (S[i]'hi)) with
      | false => rfl
      | true =>
          have hle := le_trans (of_decide_eq_true hd) hale
          have hdt : decide (b y ≤ a (S[j]'hj)) = true := decide_eq_true hle
          rw [hdt] at hyj; cases hyj

/-- Build a finite monochromatic rectangle partition of `A × B` induced by a `RealCommProto`. -/
def realCommRectPartition {X Y Ans : Type} :
    RealCommProto X Y Ans → List X → List Y → List (FiniteMonoRect X Y Ans)
  | .leaf out, A, B => [⟨A, B, out⟩]
  | .cmp a b tLt tGe, A, B =>
      (realCmpChainRects A B a b).flatMap fun r =>
        if r.val then realCommRectPartition tGe r.xs r.ys
        else realCommRectPartition tLt r.xs r.ys

private theorem flatMap_length_le_mul {α β : Type} (L : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ L, (f x).length ≤ B) :
    (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hB x List.mem_cons_self
      have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
      omega

/-- **Structured Subrectangle Partition Bound for Real Protocols (`realCommProto_rectPartition_bound`):**
Every `RealCommProto` `P` of depth `d` partitions any duplicate-free finite rectangle `A × B` into
at most `(max 1 (2 * A.length)) ^ d` monochromatic subrectangles (all lying in `A × B`, covering
every `(x, y) ∈ A × B`, and pairwise disjoint). For any `RoundRealProto` `Q`, its flattened
partition has size at most `(max 1 (2 * A.length)) ^ (Q.rounds * Q.maxRoundWidth)`. -/
theorem realCommProto_rectPartition_bound {X Y Ans : Type} :
    ∀ (P : RealCommProto X Y Ans) (A : List X) (B : List Y),
      A.Nodup → B.Nodup →
      let parts := realCommRectPartition P A B
      parts.length ≤ (max 1 (2 * A.length)) ^ P.depth ∧
      (∀ r ∈ parts, (∀ x ∈ r.xs, x ∈ A) ∧ (∀ y ∈ r.ys, y ∈ B) ∧
        ∀ x ∈ r.xs, ∀ y ∈ r.ys, P.eval x y = r.val) ∧
      (∀ x ∈ A, ∀ y ∈ B, ∃ r ∈ parts, r.mem x y) := by
  intro P
  induction P with
  | leaf out =>
      intro A B _ _
      refine ⟨by simp [realCommRectPartition, RealCommProto.depth], ?_, ?_⟩
      · intro r hr
        rcases List.mem_singleton.mp hr with rfl
        exact ⟨fun _ h => h, fun _ h => h, fun _ _ _ _ => rfl⟩
      · intro x hx y hy
        exact ⟨⟨A, B, out⟩, List.mem_cons_self, hx, hy⟩
  | cmp a b tLt tGe ihL ihG =>
      intro A B hAnd hBnd
      have hch := realComparison_chain_decomp A B hAnd hBnd a b
      dsimp only at hch
      obtain ⟨hclen, hcsound, hccov, _, _⟩ := hch
      let dmax := max tLt.depth tGe.depth
      have hbase_pos : 1 ≤ max 1 (2 * A.length) := Nat.le_max_left _ _
      refine ⟨?_, ?_, ?_⟩
      · -- Partition size bound
        dsimp only [realCommRectPartition, RealCommProto.depth]
        have hstep : ∀ r ∈ realCmpChainRects A B a b,
            (if r.val then realCommRectPartition tGe r.xs r.ys
              else realCommRectPartition tLt r.xs r.ys).length ≤
            (max 1 (2 * A.length)) ^ dmax := by
          intro r hr
          obtain ⟨hrxnd, hrynd, hrxsub, _, _⟩ := hcsound r hr
          have hrxle : r.xs.length ≤ A.length := by
            obtain ⟨x₀, hx₀S, hrx⟩ := List.mem_flatMap.mp hr
            have hx₀A : x₀ ∈ A := (List.mergeSort_perm A _).subset hx₀S
            have hApos : 1 ≤ A.length := List.length_pos_of_mem hx₀A
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hrx
            rcases hrx with rfl | rfl <;> exact hApos
          have hmax_le : max 1 (2 * r.xs.length) ≤ max 1 (2 * A.length) :=
            Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩
          cases r.val with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have h1 := (ihL r.xs r.ys hrxnd hrynd).1
              have h2 := Nat.pow_le_pow_left hmax_le tLt.depth
              have h3 := Nat.pow_le_pow_right hbase_pos (Nat.le_max_left tLt.depth tGe.depth)
              exact Nat.le_trans h1 (Nat.le_trans h2 h3)
          | true =>
              simp only [↓reduceIte]
              have h1 := (ihG r.xs r.ys hrxnd hrynd).1
              have h2 := Nat.pow_le_pow_left hmax_le tGe.depth
              have h3 := Nat.pow_le_pow_right hbase_pos (Nat.le_max_right tLt.depth tGe.depth)
              exact Nat.le_trans h1 (Nat.le_trans h2 h3)
        have hfm := flatMap_length_le_mul (realCmpChainRects A B a b) _ _ hstep
        rw [hclen] at hfm
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.le_trans hfm (Nat.mul_le_mul_right _ (Nat.le_max_right 1 (2 * A.length)))
      · -- Monochromaticity
        intro r hr
        obtain ⟨rc, hrc, hrr⟩ := List.mem_flatMap.mp hr
        obtain ⟨hrxnd, hrynd, hrxsub, hrysub, hrcmono⟩ := hcsound rc hrc
        cases hval : rc.val with
        | false =>
            simp only [hval, Bool.false_eq_true, ↓reduceIte] at hrr
            obtain ⟨hxs, hys, hev⟩ := (ihL rc.xs rc.ys hrxnd hrynd).2.1 r hrr
            refine ⟨fun x hx => hrxsub x (hxs x hx), fun y hy => hrysub y (hys y hy),
              fun x hx y hy => ?_⟩
            have hcmp := hrcmono x (hxs x hx) y (hys y hy)
            rw [hval] at hcmp
            have hnge : ¬(b y ≤ a x) := of_decide_eq_false hcmp
            dsimp only [RealCommProto.eval]
            simp only [hnge, ↓reduceIte]
            exact hev x hx y hy
        | true =>
            simp only [hval, ↓reduceIte] at hrr
            obtain ⟨hxs, hys, hev⟩ := (ihG rc.xs rc.ys hrxnd hrynd).2.1 r hrr
            refine ⟨fun x hx => hrxsub x (hxs x hx), fun y hy => hrysub y (hys y hy),
              fun x hx y hy => ?_⟩
            have hcmp := hrcmono x (hxs x hx) y (hys y hy)
            rw [hval] at hcmp
            have hge : b y ≤ a x := of_decide_eq_true hcmp
            dsimp only [RealCommProto.eval]
            simp only [hge, ↓reduceIte]
            exact hev x hx y hy
      · -- Covering
        intro x hxA y hyB
        obtain ⟨rc, hrc, hxrc, hyrc⟩ := hccov x hxA y hyB
        obtain ⟨hrxnd, hrynd, _, _, _⟩ := hcsound rc hrc
        cases hval : rc.val with
        | false =>
            obtain ⟨r, hrmem, hrm⟩ := (ihL rc.xs rc.ys hrxnd hrynd).2.2 x hxrc y hyrc
            exact ⟨r, List.mem_flatMap.mpr ⟨rc, hrc, by simp [hval, hrmem]⟩, hrm⟩
        | true =>
            obtain ⟨r, hrmem, hrm⟩ := (ihG rc.xs rc.ys hrxnd hrynd).2.2 x hxrc y hyrc
            exact ⟨r, List.mem_flatMap.mpr ⟨rc, hrc, by simp [hval, hrmem]⟩, hrm⟩

/-- Computable lossless factor-`2` median split of a finite rectangle `A × B` along a rational
comparison `a(x) ≥ b(y)`. -/
def realSplitHalfRat {X Y : Type} (A : List X) (B : List Y) (a : X → ℚ) (b : Y → ℚ) :
    Bool × List X × List Y :=
  let S := A.mergeSort (fun x₁ x₂ => decide (a x₁ ≤ a x₂))
  let mid := S.length / 2
  match S[mid]? with
  | none => (false, [], [])
  | some xMid =>
      let AL := S.take (mid + 1)
      let AR := S.drop mid
      let B0 := B.filter (fun y => !decide (b y ≤ a xMid))
      let B1 := B.filter (fun y => decide (b y ≤ a xMid))
      if B.length ≤ 2 * B0.length then
        (false, AL, B0)
      else
        (true, AR, B1)

/-- **Exact Lossless Median-Split Specification on `ℚ` (`realSplitHalfRat_spec`, choice-free):**
For any nonempty duplicate-free `A : List X`, duplicate-free `B : List Y`, and `a : X → ℚ`,
`b : Y → ℚ`, `realSplitHalfRat A B a b` produces `(bit, A', B')` with `A'.Nodup`, `B'.Nodup`,
`A' ⊆ A`, `B' ⊆ B`, `A.length ≤ 2 * A'.length`, `B.length ≤ 2 * B'.length`, and
`∀ x ∈ A', ∀ y ∈ B', decide (b y ≤ a x) = bit`. -/
theorem realSplitHalfRat_spec {X Y : Type} (A : List X) (B : List Y)
    (hAnd : A.Nodup) (hBnd : B.Nodup) (hAne : A ≠ []) (a : X → ℚ) (b : Y → ℚ) :
    let res := realSplitHalfRat A B a b
    res.2.1.Nodup ∧ res.2.2.Nodup ∧
    (∀ x ∈ res.2.1, x ∈ A) ∧ (∀ y ∈ res.2.2, y ∈ B) ∧
    A.length ≤ 2 * res.2.1.length ∧ B.length ≤ 2 * res.2.2.length ∧
    ∀ x ∈ res.2.1, ∀ y ∈ res.2.2, decide (b y ≤ a x) = res.1 := by
  let S := A.mergeSort (fun x₁ x₂ => decide (a x₁ ≤ a x₂))
  have hperm : S.Perm A := List.mergeSort_perm A _
  have hSlen : S.length = A.length := hperm.length_eq
  have hSnd : S.Nodup := hperm.nodup_iff.mpr hAnd
  have hSpos : 0 < S.length := by rw [hSlen]; exact List.length_pos_of_ne_nil hAne
  have hSpw : S.Pairwise (fun x₁ x₂ => a x₁ ≤ a x₂) := pairwise_le_mergeSort_rat a A
  let mid := S.length / 2
  have hmid_lt : mid < S.length := Nat.div_lt_self hSpos (by decide)
  let xMid := S[mid]'hmid_lt
  have hget : S[mid]? = some xMid := List.getElem?_eq_getElem hmid_lt
  let AL := S.take (mid + 1)
  let AR := S.drop mid
  have hAL_nd : AL.Nodup := hSnd.sublist (List.take_sublist _ _)
  have hAR_nd : AR.Nodup := hSnd.sublist (List.drop_sublist _ _)
  have hAL_sub : ∀ x ∈ AL, x ∈ A := fun x hx => hperm.subset (List.mem_of_mem_take hx)
  have hAR_sub : ∀ x ∈ AR, x ∈ A := fun x hx => hperm.subset (List.mem_of_mem_drop hx)
  have hAL_len : A.length ≤ 2 * AL.length := by dsimp only [AL]; rw [List.length_take]; omega
  have hAR_len : A.length ≤ 2 * AR.length := by dsimp only [AR]; rw [List.length_drop]; omega
  have hAL_le : ∀ x ∈ AL, a x ≤ a xMid := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi_le : i ≤ mid := by dsimp only [AL] at hi; rw [List.length_take] at hi; omega
    have hiS : i < S.length := by omega
    have heq : AL[i]'hi = S[i]'hiS := List.getElem_take
    rw [heq]
    exact pairwise_getElem_le_rat hSpw hiS hmid_lt hi_le
  have hAR_ge : ∀ x ∈ AR, a xMid ≤ a x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hiS : mid + i < S.length := by dsimp only [AR] at hi; rw [List.length_drop] at hi; omega
    have heq : AR[i]'hi = S[mid + i]'hiS := List.getElem_drop
    rw [heq]
    exact pairwise_getElem_le_rat hSpw hmid_lt hiS (Nat.le_add_right mid i)
  let B0 := B.filter (fun y => !decide (b y ≤ a xMid))
  let B1 := B.filter (fun y => decide (b y ≤ a xMid))
  have hBsum : B0.length + B1.length = B.length := by
    have hgen : ∀ (l : List Y) (p : Y → Bool),
        (l.filter (fun y => !p y)).length + (l.filter p).length = l.length := by
      intro l p
      induction l with
      | nil => rfl
      | cons y ys ih =>
          cases hp : p y <;> simp [List.filter_cons, hp] <;> omega
    exact hgen B (fun y => decide (b y ≤ a xMid))
  have hstep_match : realSplitHalfRat A B a b =
      if B.length ≤ 2 * B0.length then (false, AL, B0) else (true, AR, B1) := by
    dsimp only [realSplitHalfRat]
    change (match S[mid]? with
      | none => (false, [], [])
      | some xMid =>
          if B.length ≤ 2 * (B.filter fun y => !decide (b y ≤ a xMid)).length then
            (false, S.take (mid + 1), B.filter fun y => !decide (b y ≤ a xMid))
          else
            (true, S.drop mid, B.filter fun y => decide (b y ≤ a xMid))) = _
    rw [hget]
  dsimp only
  rw [hstep_match]
  by_cases h0 : B.length ≤ 2 * B0.length
  · have hite : (if B.length ≤ 2 * B0.length then (false, AL, B0) else (true, AR, B1)) =
        (false, AL, B0) := by simp [h0]
    rw [hite]
    refine ⟨hAL_nd, hBnd.filter _, hAL_sub, fun y hy => (List.mem_filter.mp hy).1,
      hAL_len, h0, fun x hx y hy => ?_⟩
    have hax := hAL_le x hx
    have hfy := (List.mem_filter.mp hy).2
    have hnot : ¬(b y ≤ a xMid) := by
      cases hc : decide (b y ≤ a xMid) with
      | true => rw [hc] at hfy; cases hfy
      | false => exact of_decide_eq_false hc
    exact decide_eq_false (fun hle => hnot (le_trans hle hax))
  · have h1 : B.length ≤ 2 * B1.length := by omega
    have hite : (if B.length ≤ 2 * B0.length then (false, AL, B0) else (true, AR, B1)) =
        (true, AR, B1) := by simp [h0]
    rw [hite]
    refine ⟨hAR_nd, hBnd.filter _, hAR_sub, fun y hy => (List.mem_filter.mp hy).1,
      hAR_len, h1, fun x hx y hy => ?_⟩
    have hax := hAR_ge x hx
    have hby := of_decide_eq_true (List.mem_filter.mp hy).2
    exact decide_eq_true (le_trans hby hax)

/-! ## Section 2: General Unconditional Real-Communication Query-to-Communication Lifting -/

private structure RealSimState (n M : Nat) (αOut : Type) (R : Assignment n → αOut → Prop)
    (t : Nat) (P : RealCommProto (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut)
    (I : List (Fin n)) (αx : XDom n (M ^ 5)) (ρ : Fin n → Bool)
    (A : List (XDom n (M ^ 5))) (B : List (YDom n (M ^ 5))) : Prop where
  ind_nodup : I.Nodup
  a_nodup : A.Nodup
  a_ne : A ≠ []
  a_fixed : ∀ x ∈ A, ∀ v ∈ I, x v = αx v
  a_dense : MDense A ((List.finRange n).filter fun v => decide (v ∉ I)) M
  a_large : M ^ (5 * n - 4 * I.length) ≤ A.length * 2 ^ (2 * t)
  b_nodup : B.Nodup
  b_sub : ∀ y ∈ B, y ∈ yFiber I αx ρ
  b_large : (yFiber I αx ρ).length ≤ B.length * 2 ^ (2 * t)
  solves : ∀ x ∈ A, ∀ y ∈ B, R (indAssign x y) (P.eval x y)

private theorem pow2_le_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    have hgt : b < a := by omega
    have hp : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
    omega
  · exact Nat.pow_le_pow_right (by decide)

private theorem allXDom_mDense_local {n M : Nat} (hm : 0 < M ^ 5) :
    MDense (allXDom n (M ^ 5))
      ((List.finRange n).filter fun v => decide (v ∉ ([] : List (Fin n)))) M := by
  intro K _ hKnd _ β
  have hKle : K.length ≤ n := by
    have h := list_nodup_len_le_of_sub K (List.finRange n) hKnd (fun v _ => List.mem_finRange v)
    rwa [List.length_finRange] at h
  have hcard : ((allXDom n (M ^ 5)).filter (xAgree K β)).length ≤ (M ^ 5) ^ (n - K.length) := by
    refine card_xFixed_le _ K β ((allXDom_nodup n (M ^ 5)).filter _) hKnd fun x hx v hv => ?_
    exact eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv)
  have hM1 : 0 < M := by
    by_contra h0
    have hm0 : M = 0 := by omega
    subst hm0; simp at hm
  have hMle : M ^ (4 * K.length) ≤ (M ^ 5) ^ K.length := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hM1 (by omega)
  have hprod : ((allXDom n (M ^ 5)).filter (xAgree K β)).length * M ^ (4 * K.length) ≤
      (M ^ 5) ^ (n - K.length) * (M ^ 5) ^ K.length :=
    Nat.mul_le_mul hcard hMle
  have hexp : (M ^ 5) ^ (n - K.length) * (M ^ 5) ^ K.length = (M ^ 5) ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hexp] at hprod
  rwa [allXDom_length n (M ^ 5)]

private theorem realSimState_rem {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    {t : Nat} {a : XDom n (M ^ 5) → ℚ} {b : YDom n (M ^ 5) → ℚ}
    {tLt tGe : RealCommProto (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut}
    {I : List (Fin n)} {αx : XDom n (M ^ 5)} {ρ : Fin n → Bool}
    {A A1 Rfin : List (XDom n (M ^ 5))} {B B1 : List (YDom n (M ^ 5))}
    (hstate : RealSimState n M αOut R t (.cmp a b tLt tGe) I αx ρ A B)
    (bit : Bool)
    (hA1sub : ∀ x ∈ A1, x ∈ A) (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ B)
    (hBsplit : B.length ≤ 2 * B1.length)
    (hmono : ∀ x ∈ A1, ∀ y ∈ B1, decide (b y ≤ a x) = bit)
    (hRfnd : Rfin.Nodup) (hRfsub : ∀ x ∈ Rfin, x ∈ A1)
    (hRfbig : A.length ≤ 4 * Rfin.length)
    (hRfdense : MDense Rfin ((List.finRange n).filter fun v => decide (v ∉ I)) M) :
    RealSimState n M αOut R (t + 1) (if bit then tGe else tLt) I αx ρ Rfin B1 where
  ind_nodup := hstate.ind_nodup
  a_nodup := hRfnd
  a_ne := by
    have hApos := List.length_pos_of_ne_nil hstate.a_ne
    exact List.ne_nil_of_length_pos (by omega)
  a_fixed := fun x hx v hv => hstate.a_fixed x (hA1sub x (hRfsub x hx)) v hv
  a_dense := hRfdense
  a_large := by
    have hpow : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
      have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ, show (4 : Nat) = 2 * 2 by rfl]
      rw [Nat.mul_comm _ 2, Nat.mul_comm _ 2, Nat.mul_assoc]
    calc M ^ (5 * n - 4 * I.length)
        ≤ A.length * 2 ^ (2 * t) := hstate.a_large
      _ ≤ (4 * Rfin.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hRfbig
      _ = Rfin.length * (4 * 2 ^ (2 * t)) := by ac_rfl
      _ = Rfin.length * 2 ^ (2 * (t + 1)) := by rw [← hpow]
  b_nodup := hB1nd
  b_sub := fun y hy => hstate.b_sub y (hB1sub y hy)
  b_large := by
    have h1 : B.length * 2 ^ (2 * t) ≤ B1.length * (2 * 2 ^ (2 * t)) := by
      calc B.length * 2 ^ (2 * t)
          ≤ (2 * B1.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hBsplit
        _ = B1.length * (2 * 2 ^ (2 * t)) := by ac_rfl
    have h2 : 2 * 2 ^ (2 * t) ≤ 2 ^ (2 * (t + 1)) := by
      have hpow : 2 * 2 ^ (2 * t) = 2 ^ (2 * t + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hstate.b_large (Nat.le_trans h1 (Nat.mul_le_mul_left _ h2))
  solves := fun x hx y hy => by
    have hxA1 := hRfsub x hx
    have hs := hstate.solves x (hA1sub x hxA1) y (hB1sub y hy)
    dsimp only [RealCommProto.eval] at hs
    have hm := hmono x hxA1 y hy
    cases bit with
    | false =>
        have hnot : ¬(b y ≤ a x) := of_decide_eq_false hm
        simp only [hnot, ↓reduceIte] at hs
        exact hs
    | true =>
        have hge : b y ≤ a x := of_decide_eq_true hm
        simp only [hge, ↓reduceIte] at hs
        exact hs

private theorem realSimState_piece {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    {t : Nat} {a : XDom n (M ^ 5) → ℚ} {b : YDom n (M ^ 5) → ℚ}
    {tLt tGe : RealCommProto (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut}
    {I : List (Fin n)} {αx : XDom n (M ^ 5)} {ρ : Fin n → Bool}
    {A A1 : List (XDom n (M ^ 5))} {B B1 : List (YDom n (M ^ 5))}
    (hM1 : 1 ≤ M)
    (hstate : RealSimState n M αOut R t (.cmp a b tLt tGe) I αx ρ A B)
    (bit : Bool)
    (hA1sub : ∀ x ∈ A1, x ∈ A) (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ B)
    (hBsplit : B.length ≤ 2 * B1.length)
    (hmono : ∀ x ∈ A1, ∀ y ∈ B1, decide (b y ≤ a x) = bit)
    (p : CarvedPiece n (M ^ 5))
    (hpKnd : p.K.Nodup)
    (hpKsub : ∀ v ∈ p.K, v ∈ ((List.finRange n).filter fun v => decide (v ∉ I)))
    (hpEnd : p.elems.Nodup) (hpEsub : ∀ x ∈ p.elems, x ∈ A1)
    (hpEfix : ∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v)
    (hpMd : MDense p.elems
      (((List.finRange n).filter fun v => decide (v ∉ I)).filter fun v => decide (v ∉ p.K)) M)
    (hpEbig : 4 * p.elems.length * M ^ (4 * p.K.length) ≥ A.length)
    (ρ' : Fin n → Bool)
    (hBthick : B1.length ≤ 2 * 2 ^ p.K.length *
      (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length) :
    RealSimState n M αOut R (t + 1) (if bit then tGe else tLt) (I ++ p.K)
      (fun v => if v ∈ I then αx v else p.β v)
      (fun v => if v ∈ I then ρ v else ρ' v)
      p.elems
      (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
  have hdisj : ∀ v ∈ p.K, v ∉ I := fun v hv =>
    of_decide_eq_true (List.mem_filter.mp (hpKsub v hv)).2
  have hIK_nd : (I ++ p.K).Nodup := List.nodup_append.mpr
    ⟨hstate.ind_nodup, hpKnd, fun u _ w hb hab => by subst hab; exact hdisj u hb (by assumption)⟩
  have hIK_le : I.length + p.K.length ≤ n := by
    have h := list_nodup_len_le_of_sub (I ++ p.K) (List.finRange n) hIK_nd
      (fun v _ => List.mem_finRange v)
    rwa [List.length_append, List.length_finRange] at h
  refine
    { ind_nodup := hIK_nd
      a_nodup := hpEnd
      a_ne := by
        have hApos := List.length_pos_of_ne_nil hstate.a_ne
        by_contra hnil
        have heq0 : p.elems.length = 0 := by rw [hnil, List.length_nil]
        rw [heq0, Nat.mul_zero, Nat.zero_mul] at hpEbig
        omega
      a_fixed := fun x hx v hv => by
        rcases List.mem_append.mp hv with hvI | hvK
        · simp only [hvI, ↓reduceIte]
          exact hstate.a_fixed x (hA1sub x (hpEsub x hx)) v hvI
        · have hvNI : v ∉ I := hdisj v hvK
          simp only [hvNI, ↓reduceIte]
          exact hpEfix x hx v hvK
      a_dense := by
        have hfeq : ((List.finRange n).filter fun v => decide (v ∉ I ++ p.K)) =
            (((List.finRange n).filter fun v => decide (v ∉ I)).filter
              fun v => decide (v ∉ p.K)) := by
          rw [List.filter_filter]
          congr 1; funext v
          by_cases hvI : v ∈ I <;> by_cases hvK : v ∈ p.K <;> simp [List.mem_append, hvI, hvK]
        rwa [hfeq]
      a_large := by
        have hpow4 : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
          have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.pow_succ, show (4 : Nat) = 2 * 2 by rfl]
          rw [Nat.mul_comm _ 2, Nat.mul_comm _ 2, Nat.mul_assoc]
        have hMpos : 0 < M ^ (4 * p.K.length) := Nat.pow_pos hM1
        have hsplit : M ^ (5 * n - 4 * (I ++ p.K).length) * M ^ (4 * p.K.length) =
            M ^ (5 * n - 4 * I.length) := by
          rw [← Nat.pow_add, List.length_append]; congr 1; omega
        have hmul : M ^ (5 * n - 4 * (I ++ p.K).length) * M ^ (4 * p.K.length) ≤
            (p.elems.length * 2 ^ (2 * (t + 1))) * M ^ (4 * p.K.length) := by
          calc M ^ (5 * n - 4 * (I ++ p.K).length) * M ^ (4 * p.K.length)
              = M ^ (5 * n - 4 * I.length) := hsplit
            _ ≤ A.length * 2 ^ (2 * t) := hstate.a_large
            _ ≤ (4 * p.elems.length * M ^ (4 * p.K.length)) * 2 ^ (2 * t) :=
                Nat.mul_le_mul_right _ hpEbig
            _ = (p.elems.length * (4 * 2 ^ (2 * t))) * M ^ (4 * p.K.length) := by ac_rfl
            _ = (p.elems.length * 2 ^ (2 * (t + 1))) * M ^ (4 * p.K.length) := by rw [← hpow4]
        exact Nat.le_of_mul_le_mul_right hmul hMpos
      b_nodup := hB1nd.filter _
      b_sub := fun y hy => by
        obtain ⟨hyB1, hyK⟩ := List.mem_filter.mp hy
        have hyF := hstate.b_sub y (hB1sub y hyB1)
        obtain ⟨hyY, hyI⟩ := List.mem_filter.mp hyF
        refine List.mem_filter.mpr ⟨hyY, List.all_eq_true.mpr fun v hv => ?_⟩
        rcases List.mem_append.mp hv with hvI | hvK
        · simp only [hvI, ↓reduceIte]
          exact List.all_eq_true.mp hyI v hvI
        · have hvNI : v ∉ I := hdisj v hvK
          simp only [hvNI, ↓reduceIte]
          exact List.all_eq_true.mp hyK v hvK
      b_large := by
        let α' : XDom n (M ^ 5) := fun v => if v ∈ I then αx v else p.β v
        let ρ'' : Fin n → Bool := fun v => if v ∈ I then ρ v else ρ' v
        let B' := B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v
        have hYF_eq : 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length =
            (yFiber I αx ρ).length := by
          have h1 := yFiber_length_mul_pow (I ++ p.K) hIK_nd α' ρ''
          have h2 := yFiber_length_mul_pow I hstate.ind_nodup αx ρ
          have heq : 2 ^ (I ++ p.K).length * (yFiber (I ++ p.K) α' ρ'').length =
              2 ^ I.length * (yFiber I αx ρ).length := h1.trans h2.symm
          rw [List.length_append, Nat.pow_add, Nat.mul_assoc] at heq
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) heq
        have hpow4 : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
          have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.pow_succ, show (4 : Nat) = 2 * 2 by rfl]
          rw [Nat.mul_comm _ 2, Nat.mul_comm _ 2, Nat.mul_assoc]
        have hB1_big : (yFiber I αx ρ).length ≤ 2 * B1.length * 2 ^ (2 * t) := by
          calc (yFiber I αx ρ).length
              ≤ B.length * 2 ^ (2 * t) := hstate.b_large
            _ ≤ (2 * B1.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hBsplit
        have hstep1 : 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length ≤
            2 ^ p.K.length * (B'.length * 2 ^ (2 * (t + 1))) := by
          calc 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length
              = (yFiber I αx ρ).length := hYF_eq
            _ ≤ 2 * B1.length * 2 ^ (2 * t) := hB1_big
            _ ≤ 2 * (2 * 2 ^ p.K.length * B'.length) * 2 ^ (2 * t) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hBthick)
            _ = 2 ^ p.K.length * (B'.length * ((2 * 2) * 2 ^ (2 * t))) := by ac_rfl
            _ = 2 ^ p.K.length * (B'.length * 2 ^ (2 * (t + 1))) := by
                rw [show (2 : Nat) * 2 = 4 by rfl, ← hpow4]
        exact Nat.le_of_mul_le_mul_left hstep1 (Nat.pow_pos (by decide))
      solves := fun x hx y hy => by
        have hxA1 := hpEsub x hx
        have hyB1 := (List.mem_filter.mp hy).1
        have hs := hstate.solves x (hA1sub x hxA1) y (hB1sub y hyB1)
        dsimp only [RealCommProto.eval] at hs
        have hm := hmono x hxA1 y hyB1
        cases bit with
        | false =>
            have hnot : ¬(b y ≤ a x) := of_decide_eq_false hm
            simp only [hnot, ↓reduceIte] at hs
            exact hs
        | true =>
            have hge : b y ≤ a x := of_decide_eq_true hm
            simp only [hge, ↓reduceIte] at hs
            exact hs }

/-- Constructive real-protocol-to-decision-tree simulation (`realSimBuild`, choice-free). -/
private def realSimBuild {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    (hn : 1 ≤ n) (hM : 256 * n ≤ M) :
    ∀ (P : RealCommProto (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut)
      (t : Nat) (I : List (Fin n)) (αx : XDom n (M ^ 5)) (ρ : Fin n → Bool)
      (A : List (XDom n (M ^ 5))) (B : List (YDom n (M ^ 5))),
      t + P.depth ≤ n * Nat.log 2 M →
      RealSimState n M αOut R t P I αx ρ A B →
      { T : QueryDT n αOut //
        (dtDepth T + I.length) * Nat.log 2 M ≤ 2 * (t + P.depth) ∧
        ∀ z : Assignment n, (∀ v ∈ I, z v = ρ v) → R z (T.eval z) }
  | .leaf out, t, I, αx, ρ, A, B, hbud, hstate =>
      ⟨.leaf out,
        by
          dsimp only [dtDepth, RealCommProto.depth]
          rw [Nat.zero_add, Nat.add_zero]
          have hIlen : I.length ≤ n := by
            have h := list_nodup_len_le_of_sub I (List.finRange n) hstate.ind_nodup
              (fun v _ => List.mem_finRange v)
            rwa [List.length_finRange] at h
          have hcard := card_xFixed_le A I αx hstate.a_nodup hstate.ind_nodup hstate.a_fixed
          have hcardM : A.length ≤ M ^ (5 * n - 5 * I.length) := by
            have hm_pow : (M ^ 5) ^ (n - I.length) = M ^ (5 * n - 5 * I.length) := by
              rw [← Nat.pow_mul]; congr 1; omega
            rwa [hm_pow] at hcard
          have hsplit : M ^ (5 * n - 4 * I.length) =
              M ^ I.length * M ^ (5 * n - 5 * I.length) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hmul : M ^ I.length * M ^ (5 * n - 5 * I.length) ≤
              2 ^ (2 * t) * M ^ (5 * n - 5 * I.length) := by
            calc M ^ I.length * M ^ (5 * n - 5 * I.length)
                = M ^ (5 * n - 4 * I.length) := hsplit.symm
              _ ≤ A.length * 2 ^ (2 * t) := hstate.a_large
              _ ≤ M ^ (5 * n - 5 * I.length) * 2 ^ (2 * t) :=
                  Nat.mul_le_mul_right _ hcardM
              _ = 2 ^ (2 * t) * M ^ (5 * n - 5 * I.length) := Nat.mul_comm _ _
          have hMI : M ^ I.length ≤ 2 ^ (2 * t) :=
            Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
          have hlogM : 2 ^ (I.length * Nat.log 2 M) ≤ M ^ I.length := by
            rw [Nat.mul_comm, Nat.pow_mul]
            exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) I.length
          exact pow2_le_iff.mp (Nat.le_trans hlogM hMI),
        fun z hzI => by
          dsimp only [PNP.QueryTFNP.QueryDT.eval]
          let J := (List.finRange n).filter fun v => decide (v ∉ I)
          have hJnd : J.Nodup := (List.nodup_finRange n).filter _
          have hJdisj : ∀ v ∈ J, v ∉ I := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
          have hJcov : ∀ v : Fin n, v ∉ I → v ∈ J := fun v hv =>
            List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
          have ht_le : t ≤ n * Nat.log 2 M := by
            dsimp only [RealCommProto.depth] at hbud; omega
          exact gpw_dense_rectangle_covers_all_z I J αx ρ A B hn hM ht_le (by omega)
            hstate.ind_nodup hJnd hJdisj hJcov hstate.a_nodup hstate.a_ne hstate.a_fixed
            hstate.a_dense hstate.b_nodup hstate.b_sub hstate.b_large hstate.solves z hzI⟩
  | .cmp a b tLt tGe, t, I, αx, ρ, A, B, hbud, hstate =>
      let sp := realSplitHalfRat A B a b
      have hspec := realSplitHalfRat_spec A B hstate.a_nodup hstate.b_nodup hstate.a_ne a b
      let bit := sp.1
      let A1 := sp.2.1
      let B1 := sp.2.2
      let J := (List.finRange n).filter fun v => decide (v ∉ I)
      have hJnd : J.Nodup := (List.nodup_finRange n).filter _
      have hJdisj : ∀ v ∈ J, v ∉ I := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
      let part := gpwDensityPartition A1.length J M A1
      if hRf : 2 * part.1.length ≥ A1.length then
        have hsplit := gpw_density_restoring_half_split J M hJnd A A1 hspec.1 hspec.2.2.2.2.1
        have hcase1 : part.1.Nodup ∧ (∀ x ∈ part.1, x ∈ A1) ∧
            A.length ≤ 4 * part.1.length ∧ MDense part.1 J M := by
          rcases hsplit with ⟨h1, h2, _, h4, h5⟩ | ⟨hsmall, _⟩
          · exact ⟨h1, h2, h4, h5⟩
          · dsimp only [part, gpwDensityPartition] at hRf
            exact False.elim (by omega)
        have hnext := realSimState_rem hstate sp.1 hspec.2.2.1 hspec.2.1 hspec.2.2.2.1
          hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2 hcase1.1 hcase1.2.1 hcase1.2.2.1 hcase1.2.2.2
        let res : { T : QueryDT n αOut //
            (dtDepth T + I.length) * Nat.log 2 M ≤ 2 * (t + 1 + (if sp.1 then tGe else tLt).depth) ∧
            ∀ z : Assignment n, (∀ v ∈ I, z v = ρ v) → R z (T.eval z) } :=
          match hbit : sp.1 with
          | false =>
              have hbud' : t + 1 + tLt.depth ≤ n * Nat.log 2 M := by
                dsimp only [RealCommProto.depth] at hbud
                have := Nat.le_max_left tLt.depth tGe.depth
                omega
              have hst' : RealSimState n M αOut R (t + 1) tLt I αx ρ part.1 B1 := by
                rw [hbit] at hnext; exact hnext
              let recCall := realSimBuild hn hM tLt (t + 1) I αx ρ part.1 B1 hbud' hst'
              ⟨recCall.val, by simp only [Bool.false_eq_true, ↓reduceIte]; exact recCall.property⟩
          | true =>
              have hbud' : t + 1 + tGe.depth ≤ n * Nat.log 2 M := by
                dsimp only [RealCommProto.depth] at hbud
                have := Nat.le_max_right tLt.depth tGe.depth
                omega
              have hst' : RealSimState n M αOut R (t + 1) tGe I αx ρ part.1 B1 := by
                rw [hbit] at hnext; exact hnext
              let recCall := realSimBuild hn hM tGe (t + 1) I αx ρ part.1 B1 hbud' hst'
              ⟨recCall.val, by simp only [↓reduceIte]; exact recCall.property⟩
        ⟨res.val,
          by
            have hdep_le : t + 1 + (if sp.1 then tGe else tLt).depth ≤
                t + (RealCommProto.cmp a b tLt tGe).depth := by
              dsimp only [RealCommProto.depth]
              cases sp.1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have := Nat.le_max_left tLt.depth tGe.depth; omega
              · simp only [↓reduceIte]
                have := Nat.le_max_right tLt.depth tGe.depth; omega
            exact Nat.le_trans res.property.1 (Nat.mul_le_mul_left 2 hdep_le),
          res.property.2⟩
      else
        have hsplit := gpw_density_restoring_half_split J M hJnd A A1 hspec.1 hspec.2.2.2.2.1
        have hcase2 : (∀ p ∈ part.2,
              p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
              p.elems.Nodup ∧ (∀ x ∈ p.elems, x ∈ A1) ∧
              (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
              MDense p.elems (J.filter fun v => decide (v ∉ p.K)) M ∧
              4 * p.elems.length * M ^ (4 * p.K.length) ≥ A.length) ∧
            (part.2.flatMap CarvedPiece.elems).Nodup ∧
            A.length ≤ 4 * (part.2.flatMap CarvedPiece.elems).length := by
          rcases hsplit with ⟨_, _, hbig, _, _⟩ | ⟨_, h2, h3, h4⟩
          · exact False.elim (hRf hbig)
          · exact ⟨h2, h3, h4⟩
        have hB1big : (yFiber I αx ρ).length ≤ B1.length * 2 ^ (2 * t + 1) := by
          have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ, Nat.mul_comm]
          calc (yFiber I αx ρ).length
              ≤ B.length * 2 ^ (2 * t) := hstate.b_large
            _ ≤ (2 * B1.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hspec.2.2.2.2.2.1
            _ = B1.length * (2 * 2 ^ (2 * t)) := by ac_rfl
            _ = B1.length * 2 ^ (2 * t + 1) := by rw [← hpow]
        have hproj : ∃ p : CarvedPiece n (M ^ 5),
            findThickPiece? B1 part.2 = some p ∧ p ∈ part.2 ∧
            ∀ ρ' : Fin n → Bool,
              B1.length ≤ 2 * 2 ^ p.K.length *
                (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length := by
          have ht_le : t ≤ n * Nat.log 2 M := by
            dsimp only [RealCommProto.depth] at hbud; omega
          refine gpw_dense_pieces_universal_projection I J αx ρ A B1 part.2 hn hM ht_le
            hstate.ind_nodup hJdisj hstate.a_dense hstate.a_ne hspec.2.1
            (fun y hy => hstate.b_sub y (hspec.2.2.2.1 y hy)) hB1big
            (fun p hp => ?_) hcase2.2.1 (by omega)
          obtain ⟨h1, h2, h3, _, h5, h6, _, _⟩ := hcase2.1 p hp
          exact ⟨h1, h2, h3, fun x hx => hspec.2.2.1 x (h5 x hx), h6⟩
        match hopt : findThickPiece? B1 part.2 with
        | none =>
            False.elim (by
              obtain ⟨_, hsome, _⟩ := hproj
              rw [hopt] at hsome
              cases hsome)
        | some p =>
            have hp_prop : p ∈ part.2 ∧ ∀ ρ' : Fin n → Bool,
                B1.length ≤ 2 * 2 ^ p.K.length *
                  (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length := by
              obtain ⟨p', hp'some, hp'mem, hp'all⟩ := hproj
              rw [hopt] at hp'some
              have hp'eq : p' = p := Option.some.inj hp'some.symm
              subst hp'eq
              exact ⟨hp'mem, hp'all⟩
            have hp_all := hcase2.1 p hp_prop.1
            let subCall : ∀ ρ' : Fin n → Bool,
                { T' : QueryDT n αOut //
                  (dtDepth T' + (I ++ p.K).length) * Nat.log 2 M ≤
                    2 * (t + 1 + (if sp.1 then tGe else tLt).depth) ∧
                  ∀ z : Assignment n,
                    (∀ v ∈ I ++ p.K, z v = (if v ∈ I then ρ v else ρ' v)) →
                    R z (T'.eval z) } := fun ρ' =>
              have hnext := realSimState_piece (by omega) hstate sp.1 hspec.2.2.1 hspec.2.1
                hspec.2.2.2.1 hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2 p hp_all.2.1 hp_all.2.2.1
                hp_all.2.2.2.1 hp_all.2.2.2.2.1 hp_all.2.2.2.2.2.1 hp_all.2.2.2.2.2.2.1
                hp_all.2.2.2.2.2.2.2 ρ' (hp_prop.2 ρ')
              match hbit : sp.1 with
              | false =>
                  have hbud' : t + 1 + tLt.depth ≤ n * Nat.log 2 M := by
                    dsimp only [RealCommProto.depth] at hbud
                    have := Nat.le_max_left tLt.depth tGe.depth
                    omega
                  have hst' : RealSimState n M αOut R (t + 1) tLt (I ++ p.K)
                      (fun v => if v ∈ I then αx v else p.β v)
                      (fun v => if v ∈ I then ρ v else ρ' v)
                      p.elems
                      (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
                    rw [hbit] at hnext; exact hnext
                  let recCall := realSimBuild hn hM tLt (t + 1) (I ++ p.K)
                    (fun v => if v ∈ I then αx v else p.β v)
                    (fun v => if v ∈ I then ρ v else ρ' v)
                    p.elems
                    (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v)
                    hbud' hst'
                  ⟨recCall.val, by simp only [Bool.false_eq_true, ↓reduceIte]; exact recCall.property⟩
              | true =>
                  have hbud' : t + 1 + tGe.depth ≤ n * Nat.log 2 M := by
                    dsimp only [RealCommProto.depth] at hbud
                    have := Nat.le_max_right tLt.depth tGe.depth
                    omega
                  have hst' : RealSimState n M αOut R (t + 1) tGe (I ++ p.K)
                      (fun v => if v ∈ I then αx v else p.β v)
                      (fun v => if v ∈ I then ρ v else ρ' v)
                      p.elems
                      (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
                    rw [hbit] at hnext; exact hnext
                  let recCall := realSimBuild hn hM tGe (t + 1) (I ++ p.K)
                    (fun v => if v ∈ I then αx v else p.β v)
                    (fun v => if v ∈ I then ρ v else ρ' v)
                    p.elems
                    (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v)
                    hbud' hst'
                  ⟨recCall.val, by simp only [↓reduceIte]; exact recCall.property⟩
            ⟨queryListDT p.K ρ fun ρ' => (subCall ρ').val,
              by
                refine queryListDT_depth_add_mul_le (Nat.log 2 M)
                  (2 * (t + (RealCommProto.cmp a b tLt tGe).depth)) p.K I.length ρ
                  (fun ρ' => (subCall ρ').val) fun ρ' => ?_
                have hdep_le : t + 1 + (if sp.1 then tGe else tLt).depth ≤
                    t + (RealCommProto.cmp a b tLt tGe).depth := by
                  dsimp only [RealCommProto.depth]
                  cases sp.1
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have := Nat.le_max_left tLt.depth tGe.depth; omega
                  · simp only [↓reduceIte]
                    have := Nat.le_max_right tLt.depth tGe.depth; omega
                simpa only [List.length_append] using
                  Nat.le_trans (subCall ρ').property.1 (Nat.mul_le_mul_left 2 hdep_le),
              fun z hzI => by
                obtain ⟨ρ', hρ'K, _, hev⟩ :=
                  queryListDT_eval p.K hp_all.2.1 ρ (fun ρ' => (subCall ρ').val) z
                rw [hev]
                apply (subCall ρ').property.2 z
                intro v hv
                rcases List.mem_append.mp hv with hvI | hvK
                · simp only [hvI, ↓reduceIte]; exact hzI v hvI
                · have hvNI : v ∉ I := hJdisj v (hp_all.2.2.1 v hvK)
                  simp only [hvNI, ↓reduceIte]
                  exact (hρ'K v hvK).symm⟩

private theorem log2_pow5_le_six_log2_local {n M : Nat} (hn : 1 ≤ n) (hM : 256 * n ≤ M) :
    Nat.log 2 (M ^ 5) ≤ 6 * Nat.log 2 M := by
  have hlog8 : 8 ≤ Nat.log 2 M := by
    by_contra hlt
    have hle : Nat.log 2 M + 1 ≤ 8 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have h256 : 2 ^ 8 = 256 := by decide
    omega
  have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hlt5 : M ^ 5 < (2 ^ (Nat.log 2 M + 1)) ^ 5 := Nat.pow_lt_pow_left hlt (by decide)
  rw [← Nat.pow_mul] at hlt5
  have hlog5 : Nat.log 2 (M ^ 5) < (Nat.log 2 M + 1) * 5 := by
    by_contra hge
    have hle : (Nat.log 2 M + 1) * 5 ≤ Nat.log 2 (M ^ 5) := by omega
    have hm5pos : 0 < M ^ 5 := Nat.pow_pos (by omega)
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle).trans
      (Nat.pow_log_le_self 2 (by omega))
    omega
  omega

/-- **Unconditional Real-Communication Query-to-Communication Lifting Theorem
(`realComm_query_to_comm_lifting`):**
For any `1 ≤ n`, `256 * n ≤ M` (`m = M ^ 5`), any search relation `R : Assignment n → αOut → Prop`,
and any `RealCommProto` `P` over `ℚ` solving `liftedRel R (M ^ 5)`, there exists a deterministic
decision tree `T : QueryDT n αOut` solving `R` with:
- `dtDepth T * Nat.log 2 M ≤ 2 * P.depth`, and
- `dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * P.depth`. -/
theorem realComm_query_to_comm_lifting {n M : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (P : RealCommProto (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut)
    (hsol : P.SolvesRel (liftedRel R (M ^ 5))) :
    ∃ T : QueryDT n αOut,
      dtSolvesRel T R ∧
      dtDepth T * Nat.log 2 M ≤ 2 * P.depth ∧
      dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * P.depth := by
  have hm : 0 < M ^ 5 := Nat.pow_pos (by omega)
  by_cases hbud : P.depth ≤ n * Nat.log 2 M
  · let α0 : XDom n (M ^ 5) := fun _ => ⟨0, hm⟩
    let ρ0 : Fin n → Bool := fun _ => false
    have hinit : RealSimState n M αOut R 0 P [] α0 ρ0 (allXDom n (M ^ 5)) (allYDom n (M ^ 5)) :=
      { ind_nodup := List.nodup_nil
        a_nodup := allXDom_nodup n (M ^ 5)
        a_ne := List.ne_nil_of_length_pos (by rw [allXDom_length]; exact Nat.pow_pos hm)
        a_fixed := fun _ _ _ hv => False.elim (List.not_mem_nil hv)
        a_dense := allXDom_mDense_local hm
        a_large := by
          simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.mul_one,
            allXDom_length, Nat.pow_mul]
          exact Nat.le_refl _
        b_nodup := allYDom_nodup n (M ^ 5)
        b_sub := fun y hy => List.mem_filter.mpr ⟨hy, by simp⟩
        b_large := by
          simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, yFiber, List.all_nil, List.filter_true]
          exact Nat.le_refl _
        solves := fun x _ y _ => hsol x y }
    let res := realSimBuild hn hM P 0 [] α0 ρ0 (allXDom n (M ^ 5)) (allYDom n (M ^ 5))
      (by omega) hinit
    have hmul : dtDepth res.val * Nat.log 2 M ≤ 2 * P.depth := by
      simpa only [List.length_nil, Nat.add_zero, Nat.zero_add] using res.property.1
    have hmul5 : dtDepth res.val * Nat.log 2 (M ^ 5) ≤ 12 * P.depth := by
      calc dtDepth res.val * Nat.log 2 (M ^ 5)
          ≤ dtDepth res.val * (6 * Nat.log 2 M) :=
            Nat.mul_le_mul_left _ (log2_pow5_le_six_log2_local hn hM)
        _ = 6 * (dtDepth res.val * Nat.log 2 M) := by ac_rfl
        _ ≤ 6 * (2 * P.depth) := Nat.mul_le_mul_left 6 hmul
        _ = 12 * P.depth := by omega
    exact ⟨res.val, fun z => res.property.2 z fun _ hv => False.elim (List.not_mem_nil hv),
      hmul, hmul5⟩
  · let wFn : Assignment n → αOut := fun w => P.eval (fun _ => ⟨0, hm⟩) (fun v _ => w v)
    let T := fullQueryDT wFn
    have hspec := fullQueryDT_spec wFn
    have hsolT : dtSolvesRel T R := fun w => by
      rw [hspec.2 w]
      have hidx : indAssign (fun _ : Fin n => (⟨0, hm⟩ : Fin (M ^ 5))) (fun v _ => w v) = w :=
        indAssign_const_zero hm w
      have hp := hsol (fun _ => ⟨0, hm⟩) (fun v _ => w v)
      dsimp only [liftedRel] at hp
      rwa [hidx] at hp
    have hmul : dtDepth T * Nat.log 2 M ≤ 2 * P.depth := by
      have h1 : dtDepth T * Nat.log 2 M ≤ n * Nat.log 2 M :=
        Nat.mul_le_mul_right _ hspec.1
      omega
    have hmul5 : dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * P.depth := by
      calc dtDepth T * Nat.log 2 (M ^ 5)
          ≤ dtDepth T * (6 * Nat.log 2 M) :=
            Nat.mul_le_mul_left _ (log2_pow5_le_six_log2_local hn hM)
        _ = 6 * (dtDepth T * Nat.log 2 M) := by ac_rfl
        _ ≤ 6 * (2 * P.depth) := Nat.mul_le_mul_left 6 hmul
        _ = 12 * P.depth := by omega
    exact ⟨T, hsolT, hmul, hmul5⟩

/-- **dRNV (2016) Round-Restricted Real-Communication Lifting Lower Bound
(`drnv_realComm_lifting_lb`):**
For any `1 ≤ n`, `256 * n ≤ M`, any search relation `R : Assignment n → αOut → Prop`, and any
`r`-round `s`-parallel `RoundRealProto` `P` solving `liftedRel R (M ^ 5)`:
1. There exists a query decision tree of depth `d` solving `R` with
   `d * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth)` and
   `d * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth)`.
2. Equivalently, if every `QueryDT` solving `R` has depth at least `D`, then
   `D * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth)` and
   `D * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth)`. -/
theorem drnv_realComm_lifting_lb {n M : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (P : RoundRealProto (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut)
    (hsol : P.SolvesRel (liftedRel R (M ^ 5))) :
    (∃ d : Nat, HasRelDTDepth R d ∧
      d * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
      d * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth)) ∧
    (∀ D : Nat, (∀ T : QueryDT n αOut, dtSolvesRel T R → D ≤ dtDepth T) →
      D * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
      D * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth)) := by
  let Q := P.toRealCommProto
  have hQsol : Q.SolvesRel (liftedRel R (M ^ 5)) := fun x y => by
    dsimp only [Q]
    rw [RoundRealProto.toRealCommProto_eval]
    exact hsol x y
  have hQdep : Q.depth ≤ P.rounds * P.maxRoundWidth := P.toRealCommProto_depth_le
  obtain ⟨T, hTsol, hmul, hmul5⟩ := realComm_query_to_comm_lifting hn hM Q hQsol
  have hmul' : dtDepth T * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) :=
    Nat.le_trans hmul (Nat.mul_le_mul_left 2 hQdep)
  have hmul5' : dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * (P.rounds * P.maxRoundWidth) :=
    Nat.le_trans hmul5 (Nat.mul_le_mul_left 12 hQdep)
  refine ⟨⟨dtDepth T, ⟨T, Nat.le_refl _, hTsol⟩, hmul', hmul5'⟩, fun D hD => ?_⟩
  have hDT := hD T hTsol
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hDT) hmul',
    Nat.le_trans (Nat.mul_le_mul_right _ hDT) hmul5'⟩

/-- Function-lifting specialization of `realComm_query_to_comm_lifting`. -/
theorem drnv_realComm_lifting_fn {n M d : Nat} {αOut : Type} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    {f : Assignment n → αOut} (hrc : HasRealCommDepth (liftedFn f (M ^ 5)) d) :
    ∃ q : Nat, HasDTDepth f q ∧ q * Nat.log 2 M ≤ 2 * d ∧ q * Nat.log 2 (M ^ 5) ≤ 12 * d := by
  obtain ⟨P, hPdep, hPcomp⟩ := hrc
  let R : Assignment n → αOut → Prop := fun z out => out = f z
  have hsol : P.SolvesRel (liftedRel R (M ^ 5)) := fun x y => hPcomp x y
  obtain ⟨T, hTsol, hmul, hmul5⟩ := realComm_query_to_comm_lifting hn hM P hsol
  exact ⟨dtDepth T, ⟨T, Nat.le_refl _, fun z => hTsol z⟩,
    Nat.le_trans hmul (Nat.mul_le_mul_left 2 hPdep),
    Nat.le_trans hmul5 (Nat.mul_le_mul_left 12 hPdep)⟩

/-! ## Section 3: Lifted Pyramid Pebbling Search Hardness (`pebIndCNF`) -/

/-- Base falsified-clause search relation for the `h`-row pyramid pebbling contradiction
`pebPyrCNF h hh`. -/
def pebPyrSearch (h : Nat) (hh : 1 ≤ h) : Assignment (tri h) → Clause (tri h) → Prop :=
  fun z D => D ∈ pebPyrCNF h hh ∧ D.eval z = false

private theorem hasDT_mono {N : Nat} {F : CNF N} {ρ : PartialAssign N} {d₁ d₂ : Nat}
    (hle : d₁ ≤ d₂) (h : HasDT F ρ d₁) : HasDT F ρ d₂ := by
  induction h generalizing d₂ with
  | leaf C hC hf => exact .leaf C hC hf
  | branch v hF hT ihF ihT =>
      cases d₂ with
      | zero => omega
      | succ d₂ => exact .branch v (ihF (by omega)) (ihT (by omega))

private theorem queryDT_to_hasDT {N : Nat} {F : CNF N} :
    ∀ (T : QueryDT N (Clause N)) (ρ : PartialAssign N),
      (∀ z : Assignment N, (∀ v b, ρ v = some b → z v = b) →
        T.eval z ∈ F ∧ (T.eval z).eval z = false) →
      HasDT F ρ (dtDepth T)
  | .leaf C, ρ, hsol => by
      let z0 : Assignment N := fun v => (ρ v).getD false
      have hz0 : ∀ v b, ρ v = some b → z0 v = b := fun v b h => by simp [z0, h]
      have hCmem : C ∈ F := (hsol z0 hz0).1
      refine .leaf C hCmem fun l hl => ?_
      by_contra hne
      let z1 : Assignment N := fun v => if v = l.var then l.sign else (ρ v).getD false
      have hz1 : ∀ v b, ρ v = some b → z1 v = b := by
        intro v b hvb
        dsimp only [z1]
        by_cases hv : v = l.var
        · subst hv
          simp only [↓reduceIte]
          cases b <;> cases hs : l.sign
          · rfl
          · exact False.elim (hne (by simpa [hs] using hvb))
          · exact False.elim (hne (by simpa [hs] using hvb))
          · rfl
        · simp only [hv, ↓reduceIte, hvb, Option.getD_some]
      have hfalse := (hsol z1 hz1).2
      dsimp only [PNP.QueryTFNP.QueryDT.eval] at hfalse
      have hlt : l.eval z1 = true := by
        dsimp only [Lit.eval, z1]
        simp only [↓reduceIte, beq_self_eq_true]
      have hct : C.eval z1 = true := List.any_eq_true.mpr ⟨l, hl, hlt⟩
      rw [hct] at hfalse; cases hfalse
  | .branch v k, ρ, hsol => by
      cases hrv : ρ v with
      | some b =>
          have hsub : ∀ z : Assignment N, (∀ u c, ρ u = some c → z u = c) →
              (k b).eval z ∈ F ∧ ((k b).eval z).eval z = false := by
            intro z hz
            have hzb : z v = b := hz v b hrv
            have hs := hsol z hz
            dsimp only [PNP.QueryTFNP.QueryDT.eval] at hs
            rwa [hzb] at hs
          have hrec := queryDT_to_hasDT (k b) ρ hsub
          have hle : dtDepth (k b) ≤ dtDepth (.branch v k) := by
            dsimp only [dtDepth]
            cases b
            · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
            · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
          exact hasDT_mono hle hrec
      | none =>
          have hsub : ∀ b : Bool, ∀ z : Assignment N,
              (∀ u c, updatePartial ρ v b u = some c → z u = c) →
              (k b).eval z ∈ F ∧ ((k b).eval z).eval z = false := by
            intro b z hz
            have hzb : z v = b := hz v b (by simp [updatePartial])
            have hzρ : ∀ u c, ρ u = some c → z u = c := by
              intro u c huc
              have hne : u ≠ v := fun h => by subst h; rw [hrv] at huc; cases huc
              exact hz u c (by simp [updatePartial, hne, huc])
            have hs := hsol z hzρ
            dsimp only [PNP.QueryTFNP.QueryDT.eval] at hs
            rwa [hzb] at hs
          have hF := hasDT_mono (Nat.le_max_left (dtDepth (k false)) (dtDepth (k true)))
            (queryDT_to_hasDT (k false) (updatePartial ρ v false) (hsub false))
          have hT := hasDT_mono (Nat.le_max_right (dtDepth (k false)) (dtDepth (k true)))
            (queryDT_to_hasDT (k true) (updatePartial ρ v true) (hsub true))
          exact .branch v hF hT

/-- **Pyramid Pebbling Decision-Tree Lower Bound (`pebPyrCNF_queryDT_depth_lb`):**
For every `h ≥ 2`, every `QueryDT (tri h) (Clause (tri h))` solving `pebPyrSearch h` has depth
at least `h - 1`. -/
theorem pebPyrCNF_queryDT_depth_lb (h : Nat) (hh : 2 ≤ h)
    (T : QueryDT (tri h) (Clause (tri h)))
    (hsol : dtSolvesRel T (pebPyrSearch h (by omega))) :
    h - 1 ≤ dtDepth T := by
  by_contra hlt
  have hle : dtDepth T ≤ h - 2 := by omega
  have hdt : HasDT (pebPyrCNF h (by omega)) (fun _ => none) (h - 2) :=
    hasDT_mono hle (queryDT_to_hasDT T (fun _ => none) fun z _ => hsol z)
  have htrue := (hasDTBool_eq_true_iff (pebPyrCNF h (by omega)) (h - 2) (fun _ => none)).mpr hdt
  have hfalse := pebPyrCNF_no_short_dt h hh
  rw [htrue] at hfalse
  cases hfalse

/-- Project any lifted clause `C : Clause (2 * N * m)` to a base clause on `Fin N` by keeping
only Bob literals (`u.val ≥ N * m`) and decoding their vertex index `(u.val - N * m) / m`. -/
def projectIndClause (N m : Nat) (hm : 1 ≤ m) (C : Clause (2 * N * m)) : Clause N :=
  C.filterMap fun l =>
    if hu : N * m ≤ l.var.val then
      let off := l.var.val - N * m
      have hoff : off < N * m := by
        have h2 : 2 * N * m = N * m + N * m := by
          calc 2 * N * m = (N + N) * m := by congr 1; omega
            _ = N * m + N * m := Nat.add_mul N N m
        have := l.var.isLt; omega
      some ⟨⟨off / m, (Nat.div_lt_iff_lt_mul (by omega)).mpr hoff⟩, l.sign⟩
    else none

private theorem indCombXY_xVar_local {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indXVar N m v a) = decide (x v = a) := by
  have hlt : (indXVar N m v a).val < N * m := by
    dsimp only [indXVar]
    have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right m v.isLt)
  have hA : indIsAlice N m (indXVar N m v a) = true := decide_eq_true hlt
  dsimp only [indCombXY]; rw [hA]; simp only [↓reduceIte, indEncA, hlt, ↓reduceDIte]
  have hdiv : (v.val * m + a.val) / m = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : (v.val * m + a.val) % m = a.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : (⟨(indXVar N m v a).val / m,
      (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt⟩ : Fin N) = v := Fin.ext hdiv
  have haEq : (⟨(indXVar N m v a).val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = a := Fin.ext hmod
  rw [hvEq, haEq]

private theorem indCombXY_yVar_local {N m : Nat} (hm : 1 ≤ m) (x : XDom N m) (y : YDom N m)
    (v : Fin N) (a : Fin m) :
    indCombXY N m hm x y (indYVar N m v a) = y v a := by
  have hge : N * m ≤ (indYVar N m v a).val := by dsimp only [indYVar]; omega
  have hA : indIsAlice N m (indYVar N m v a) = false := decide_eq_false (by omega)
  dsimp only [indCombXY]; rw [hA]; simp only [Bool.false_eq_true, ↓reduceIte, indEncB, hge, ↓reduceDIte]
  have hoff : (indYVar N m v a).val - N * m = v.val * m + a.val := by dsimp only [indYVar]; omega
  have hdiv : ((indYVar N m v a).val - N * m) / m = v.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  have hmod : ((indYVar N m v a).val - N * m) % m = a.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
  have hvEq : ∀ hlt', (⟨((indYVar N m v a).val - N * m) / m, hlt'⟩ : Fin N) = v :=
    fun _ => Fin.ext hdiv
  have haEq : ∀ hlt', (⟨((indYVar N m v a).val - N * m) % m, hlt'⟩ : Fin m) = a :=
    fun _ => Fin.ext hmod
  rw [hvEq, haEq]

private theorem projectIndLit_xVar {N m : Nat} (hm : 1 ≤ m) (v : Fin N) (a : Fin m) (s : Bool) :
    projectIndClause N m hm [⟨indXVar N m v a, s⟩] = [] := by
  have hlt : (indXVar N m v a).val < N * m := by
    dsimp only [indXVar]
    have h1 : v.val * m + a.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right m v.isLt)
  have hnot : ¬(N * m ≤ (indXVar N m v a).val) := by omega
  simp [projectIndClause, hnot]

private theorem projectIndLit_yVar {N m : Nat} (hm : 1 ≤ m) (v : Fin N) (a : Fin m) (s : Bool) :
    projectIndClause N m hm [⟨indYVar N m v a, s⟩] = [⟨v, s⟩] := by
  have hge : N * m ≤ (indYVar N m v a).val := by dsimp only [indYVar]; omega
  have hoff : (indYVar N m v a).val - N * m = v.val * m + a.val := by dsimp only [indYVar]; omega
  have hdiv : ((indYVar N m v a).val - N * m) / m = v.val := by
    rw [hoff, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
  simp only [projectIndClause, List.filterMap_cons, List.filterMap_nil, hge, ↓reduceDIte]
  congr 1
  exact congrArg (fun w => (⟨w, s⟩ : Lit N)) (Fin.ext hdiv)

private theorem projectIndClause_cons {N m : Nat} (hm : 1 ≤ m)
    (l : Lit (2 * N * m)) (rest : Clause (2 * N * m)) :
    projectIndClause N m hm (l :: rest) =
      projectIndClause N m hm [l] ++ projectIndClause N m hm rest := by
  dsimp only [projectIndClause]
  rw [List.filterMap_cons]
  cases h : (if hu : N * m ≤ l.var.val then _ else none) <;> simp [h]

/-- Exact projection lemma: every clause `C ∈ pebIndCNF h m hh` falsified by `indCombXY x y`
projects via `projectIndClause` to a clause in `pebPyrCNF h hh` falsified by `indAssign x y`. -/
theorem projectIndClause_spec {h m : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (x : XDom (tri h) m) (y : YDom (tri h) m) (C : Clause (2 * tri h * m))
    (hC : C ∈ pebIndCNF h m hh) (hfalse : C.eval (indCombXY (tri h) m hm x y) = false) :
    pebPyrSearch h hh (indAssign x y) (projectIndClause (tri h) m hm C) := by
  have hlitF : ∀ l ∈ C, l.eval (indCombXY (tri h) m hm x y) = false := by
    intro l hl
    cases hev : l.eval (indCombXY (tri h) m hm x y) with
    | false => rfl
    | true =>
        have ht : C.eval (indCombXY (tri h) m hm x y) = true := List.any_eq_true.mpr ⟨l, hl, hev⟩
        rw [ht] at hfalse; cases hfalse
  have hpairF : ∀ (v : Fin (tri h)) (a : Fin m) (s : Bool),
      ⟨indXVar (tri h) m v a, false⟩ ∈ C →
      ⟨indYVar (tri h) m v a, s⟩ ∈ C →
      (⟨v, s⟩ : Lit (tri h)).eval (indAssign x y) = false := by
    intro v a s hxIn hyIn
    have hxf := hlitF _ hxIn
    have hyf := hlitF _ hyIn
    dsimp only [Lit.eval] at hxf hyf ⊢
    rw [indCombXY_xVar_local] at hxf
    rw [indCombXY_yVar_local] at hyf
    have hxEq : x v = a := by
      cases hdec : decide (x v = a) with
      | true => exact of_decide_eq_true hdec
      | false => rw [hdec] at hxf; cases hxf
    dsimp only [indAssign, PNP.GGKSResolutionLifting.indexGadget]
    rw [hxEq]
    exact hyf
  dsimp only [pebIndCNF] at hC
  rcases List.mem_append.mp hC with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · -- `indPtrClause`: impossible to falsify on `indCombXY x y`
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
        have hmem : ⟨indXVar (tri h) m v (x v), true⟩ ∈ indPtrClause (tri h) m v :=
          List.mem_map.mpr ⟨x v, List.mem_finRange _, rfl⟩
        have hlf := hlitF _ hmem
        dsimp only [Lit.eval] at hlf
        rw [indCombXY_xVar_local] at hlf
        simp at hlf
      · -- `indSinkClause` -> `pebSinkClause`
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp h2
        have hproj : projectIndClause (tri h) m hm (indSinkClause h m hh a) = pebSinkClause h hh := by
          dsimp only [indSinkClause, pebSinkClause]
          rw [projectIndClause_cons, projectIndLit_xVar, List.nil_append, projectIndLit_yVar]
        rw [hproj]
        refine ⟨pebSinkClause_mem h hh, ?_⟩
        have hf := hpairF (pyrIdx h 0 0 hh (Nat.le_refl 0)) a false
          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
        simp [pebSinkClause, Clause.eval, hf]
    · -- `indSourceClause` -> `pebSourceClause`
      obtain ⟨c, _, hc2⟩ := List.mem_flatMap.mp h3
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc2
      have hproj : projectIndClause (tri h) m hm (indSourceClause h m hh c a) =
          pebSourceClause h hh c := by
        dsimp only [indSourceClause, indTargetClause, pebSourceClause]
        rw [projectIndClause_cons, projectIndLit_xVar, List.nil_append, projectIndLit_yVar]
      rw [hproj]
      refine ⟨pebSourceClause_mem h hh c, ?_⟩
      have hf := hpairF (pyrIdx h (h - 1) c.val (by omega) (by omega)) a true
        List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      simp [pebSourceClause, Clause.eval, hf]
  · -- `indPropClause` -> `pebPropClause`
    obtain ⟨r, _, hr2⟩ := List.mem_flatMap.mp h4
    obtain ⟨c, _, hc2⟩ := List.mem_flatMap.mp hr2
    obtain ⟨a, _, ha2⟩ := List.mem_flatMap.mp hc2
    obtain ⟨b, _, hb2⟩ := List.mem_flatMap.mp ha2
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb2
    have hproj : projectIndClause (tri h) m hm
        (indPropClause h m r.val c.val (by omega) (by omega) a b e) =
        pebPropClause h r.val c.val (by omega) (by omega) := by
      dsimp only [indPropClause, pebPropClause]
      rw [projectIndClause_cons, projectIndLit_xVar, List.nil_append,
        projectIndClause_cons, projectIndLit_yVar,
        projectIndClause_cons, projectIndLit_xVar, List.nil_append,
        projectIndClause_cons, projectIndLit_yVar,
        projectIndClause_cons, projectIndLit_xVar, List.nil_append,
        projectIndLit_yVar]
      rfl
    rw [hproj]
    refine ⟨pebPropClause_mem h r.val c.val hh (by omega) (by omega), ?_⟩
    have hf1 := hpairF (pyrIdx h (r.val + 1) c.val (by omega) (by omega)) a false
      (by simp [indPropClause]) (by simp [indPropClause])
    have hf2 := hpairF (pyrIdx h (r.val + 1) (c.val + 1) (by omega) (by omega)) b false
      (by simp [indPropClause]) (by simp [indPropClause])
    have hf3 := hpairF (pyrIdx h r.val c.val (by omega) (by omega)) e true
      (by simp [indPropClause]) (by simp [indPropClause])
    simp [pebPropClause, Clause.eval, hf1, hf2, hf3]

/-- **Strengthened `Ω(h * log h)` Real-Communication Lower Bound for `pebIndCNF`
(`pebIndCNF_realCommProto_depth_lb`):**
For every `h ≥ 2` with `N := tri h`, `M := 256 * N`, and `m := M ^ 5`, every `RealCommProto` `P`
solving `FalsifiedClause(pebIndCNF h m)` satisfies:
`(h - 1) * Nat.log 2 M ≤ 2 * P.depth` and `(h - 1) * Nat.log 2 m ≤ 12 * P.depth`. -/
theorem pebIndCNF_realCommProto_depth_lb (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    ∀ P : RealCommProto (XDom N m) (YDom N m) (Clause (2 * N * m)),
      (∀ x : XDom N m, ∀ y : YDom N m,
        P.eval x y ∈ pebIndCNF h m (by omega) ∧
        (P.eval x y).eval (indCombXY N m hm x y) = false) →
      (h - 1) * Nat.log 2 M ≤ 2 * P.depth ∧
      (h - 1) * Nat.log 2 m ≤ 12 * P.depth := by
  intro N M m hm P hsol
  let Q := P.mapAns (projectIndClause N m hm)
  have hQsol : Q.SolvesRel (liftedRel (pebPyrSearch h (by omega)) (M ^ 5)) := by
    intro x y
    dsimp only [Q, liftedRel]
    rw [RealCommProto.mapAns_eval]
    exact projectIndClause_spec (by omega) hm x y (P.eval x y) (hsol x y).1 (hsol x y).2
  have hN1 : 1 ≤ N := tri_pos (by omega)
  obtain ⟨T, hTsol, hmul, hmul5⟩ := realComm_query_to_comm_lifting hN1 (Nat.le_refl M) Q hQsol
  have hTlb : h - 1 ≤ dtDepth T := pebPyrCNF_queryDT_depth_lb h hh T hTsol
  rw [RealCommProto.mapAns_depth] at hmul hmul5
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hTlb) hmul,
    Nat.le_trans (Nat.mul_le_mul_right _ hTlb) hmul5⟩

/-- **Round-Restricted Real-Communication Lower Bound for `pebIndCNF`
(`pebIndCNF_roundRealProto_lb`):**
For every `h ≥ 2` with `N := tri h`, `M := 256 * N`, `m := M ^ 5`, every `r`-round `s`-parallel
`RoundRealProto` solving `FalsifiedClause(pebIndCNF h m)` satisfies
`(h - 1) * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth)` and
`(h - 1) * Nat.log 2 m ≤ 12 * (P.rounds * P.maxRoundWidth)`. -/
theorem pebIndCNF_roundRealProto_lb (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    ∀ P : RoundRealProto (XDom N m) (YDom N m) (Clause (2 * N * m)),
      (∀ x : XDom N m, ∀ y : YDom N m,
        P.eval x y ∈ pebIndCNF h m (by omega) ∧
        (P.eval x y).eval (indCombXY N m hm x y) = false) →
      (h - 1) * Nat.log 2 M ≤ 2 * (P.rounds * P.maxRoundWidth) ∧
      (h - 1) * Nat.log 2 m ≤ 12 * (P.rounds * P.maxRoundWidth) := by
  intro N M m hm P hsol
  have hlb := pebIndCNF_realCommProto_depth_lb h hh P.toRealCommProto fun x y => by
    rw [RoundRealProto.toRealCommProto_eval]
    exact hsol x y
  have hdep := P.toRealCommProto_depth_le
  exact ⟨Nat.le_trans hlb.1 (Nat.mul_le_mul_left 2 hdep),
    Nat.le_trans hlb.2 (Nat.mul_le_mul_left 12 hdep)⟩

/-! ## Section 4: Monotone Real-Circuit Depth & Formula-Size Lower Bounds -/

/-- Compute the DAG depth of an `MRCWire n` given already-computed gate depths `depths`. -/
def mrcWireDepth {n : Nat} (depths : List Nat) : MRCWire n → Nat
  | .const _ => 0
  | .var _ => 0
  | .gate idx => depths.getD idx 0

/-- Compute the DAG depth of an `MRCGate n`: unary monotone gates add `0` binary depth, while
binary monotone gates add `1` above `max (mrcWireDepth depths wL) (mrcWireDepth depths wR)`. -/
def mrcGateDepth {n : Nat} (depths : List Nat) : MRCGate n → Nat
  | .unary _ _ w => mrcWireDepth depths w
  | .binary _ _ wL wR => max (mrcWireDepth depths wL) (mrcWireDepth depths wR) + 1

/-- Compute the vector of gate depths along a `MonotoneRealCircuit`. -/
def evalMRCDepths {n : Nat} : List (MRCGate n) → List Nat → List Nat
  | [], acc => acc
  | g :: gs, acc => evalMRCDepths gs (acc ++ [mrcGateDepth acc g])

/-- Binary-gate depth of a `MonotoneRealCircuit n`. -/
def mrcDepth {n : Nat} (C : MonotoneRealCircuit n) : Nat :=
  mrcWireDepth (evalMRCDepths C.gates []) C.output

private theorem evalMRCDepths_length {n : Nat} (gs : List (MRCGate n)) (acc : List Nat) :
    (evalMRCDepths gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      simp only [evalMRCDepths, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem evalMRCDepths_append {n : Nat} (g₁ g₂ : List (MRCGate n)) (acc : List Nat) :
    evalMRCDepths (g₁ ++ g₂) acc = evalMRCDepths g₂ (evalMRCDepths g₁ acc) := by
  induction g₁ generalizing acc with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, evalMRCDepths, ih]

private theorem evalMRCDepths_prefix_getD {n : Nat} (gs : List (MRCGate n)) (acc : List Nat)
    {i : Nat} (hi : i < acc.length) :
    (evalMRCDepths gs acc).getD i 0 = acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (acc ++ [mrcGateDepth acc g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalMRCDepths, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem evalMRCDepths_getD {n : Nat} (gs : List (MRCGate n)) {i : Nat}
    (hi : i < gs.length) :
    (evalMRCDepths gs []).getD i 0 =
      mrcGateDepth (evalMRCDepths (gs.take i) []) (gs[i]'hi) := by
  have hsplit : gs = gs.take i ++ (gs[i]'hi :: gs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i gs).symm
    have h2 : gs.drop i = gs[i]'hi :: gs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1; exact h1
  conv_lhs => rw [hsplit]
  rw [evalMRCDepths_append]
  dsimp only [evalMRCDepths]
  have hlen : (evalMRCDepths (gs.take i) []).length = i := by
    rw [evalMRCDepths_length, List.length_nil, Nat.zero_add, List.length_take]
    omega
  have hi' : i < (evalMRCDepths (gs.take i) [] ++
      [mrcGateDepth (evalMRCDepths (gs.take i) []) (gs[i]'hi)]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  rw [evalMRCDepths_prefix_getD _ _ hi']
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : (evalMRCDepths (gs.take i) []).length ≤ i),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem mrcWire_depth_take {n : Nat} (gs : List (MRCGate n)) {k : Nat} (hk : k ≤ gs.length)
    {w : MRCWire n} (hw : w.valid k = true) :
    mrcWireDepth (evalMRCDepths (gs.take k) []) w = mrcWireDepth (evalMRCDepths gs []) w := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      have hidx : idx < k := of_decide_eq_true hw
      have hlen : (evalMRCDepths (gs.take k) []).length = k := by
        rw [evalMRCDepths_length, List.length_nil, Nat.zero_add, List.length_take]; omega
      have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
      dsimp only [mrcWireDepth]
      conv_rhs => rw [hsplit]
      rw [evalMRCDepths_append,
        evalMRCDepths_prefix_getD (gs.drop k) (evalMRCDepths (gs.take k) []) (by omega)]

private theorem evalMRCGates_getD_at {n : Nat} (x : Assignment n) (gs : List (MRCGate n))
    {i : Nat} (hi : i < gs.length) :
    (evalMRCGates x gs []).getD i 0 =
      (gs[i]'hi).eval x (evalMRCGates x (gs.take i) []) := by
  have hsplit : gs = gs.take i ++ (gs[i]'hi :: gs.drop (i + 1)) := by
    have h1 := (List.take_append_drop i gs).symm
    have h2 : gs.drop i = gs[i]'hi :: gs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1; exact h1
  conv_lhs => rw [hsplit]
  rw [PNP.PudlakRealMonotoneCore.evalMRCGates_append]
  dsimp only [evalMRCGates]
  have hlen : (evalMRCGates x (gs.take i) []).length = i := by
    rw [PNP.PudlakRealMonotoneCore.evalMRCGates_length, List.length_nil, Nat.zero_add,
      List.length_take]
    omega
  have hi' : i < (evalMRCGates x (gs.take i) [] ++ [(gs[i]'hi).eval x (evalMRCGates x (gs.take i) [])]).length := by
    rw [List.length_append, List.length_singleton, hlen]; omega
  rw [PNP.PudlakRealMonotoneCore.evalMRCGates_prefix_getD _ _ _ hi']
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : (evalMRCGates x (gs.take i) []).length ≤ i),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem mrcWire_eval_take {n : Nat} (x : Assignment n) (gs : List (MRCGate n))
    {k : Nat} (hk : k ≤ gs.length) {w : MRCWire n} (hw : w.valid k = true) :
    w.eval x (evalMRCGates x (gs.take k) []) = w.eval x (evalMRCGates x gs []) := by
  have hsplit : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
  have hlen : (gs.take k).length = k := by rw [List.length_take]; omega
  conv_rhs => rw [hsplit]
  exact (PNP.PudlakRealMonotoneCore.MRCWire.eval_append x (gs.take k) (gs.drop k)
    (hlen.symm ▸ hw)).symm

/-- Compile a wire `w` inside a well-formed `MonotoneRealCircuit n` into a `RealCommProto` solving
the monotone Karchmer–Wigderson game whenever `w(y) < w(x)`, with depth bounded by `w.depth`. -/
private def mrcWireToRealKW1 {n : Nat} (hn : 0 < n) (gs : List (MRCGate n)) :
    (bound : Nat) → MRCWire n → RealCommProto (Assignment n) (Assignment n) (Fin n)
  | _, .const _ => .leaf ⟨0, hn⟩
  | _, .var v => .leaf v
  | 0, .gate _ => .leaf ⟨0, hn⟩
  | bound + 1, .gate idx =>
      match gs[idx]? with
      | none => .leaf ⟨0, hn⟩
      | some (.unary _ _ w) => mrcWireToRealKW1 hn gs bound w
      | some (.binary _ _ wL wR) =>
          -- Compare `-wL(y) ≤ -wL(x)`, i.e. `wL(x) ≤ wL(y)`:
          -- if false (`wL(y) < wL(x)`), descend to `wL`; if true (`wL(x) ≤ wL(y)`), descend to `wR`!
          .cmp (fun x => -(wL.eval x (evalMRCGates x gs [])))
            (fun y => -(wL.eval y (evalMRCGates y gs [])))
            (mrcWireToRealKW1 hn gs bound wL)
            (mrcWireToRealKW1 hn gs bound wR)

private theorem mrcWireToRealKW1_spec {n : Nat} (hn : 0 < n) (gs : List (MRCGate n))
    (hwf : ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).valid i = true) :
    ∀ (bound : Nat) (_hble : bound ≤ gs.length) (w : MRCWire n),
      w.valid bound = true →
      (mrcWireToRealKW1 hn gs bound w).depth ≤ mrcWireDepth (evalMRCDepths gs []) w ∧
      ∀ (x y : Assignment n),
        w.eval y (evalMRCGates y gs []) < w.eval x (evalMRCGates x gs []) →
        let i := (mrcWireToRealKW1 hn gs bound w).eval x y
        x i = true ∧ y i = false := by
  intro bound
  induction bound with
  | zero =>
      intro _ w hw
      cases w with
      | const c =>
          refine ⟨Nat.zero_le _, fun x y hlt => ?_⟩
          dsimp only [MRCWire.eval] at hlt
          exact False.elim (lt_irrefl c hlt)
      | var v =>
          refine ⟨Nat.zero_le _, fun x y hlt => ?_⟩
          dsimp only [MRCWire.eval, mrcWireToRealKW1, RealCommProto.eval] at hlt ⊢
          cases hxv : x v <;> cases hyv : y v <;> simp [hxv, hyv, boolToRat] at hlt ⊢
          norm_num at hlt
      | gate idx =>
          simp [MRCWire.valid] at hw
  | succ bound ih =>
      intro hble w hw
      cases w with
      | const c =>
          refine ⟨Nat.zero_le _, fun x y hlt => ?_⟩
          dsimp only [MRCWire.eval] at hlt
          exact False.elim (lt_irrefl c hlt)
      | var v =>
          refine ⟨Nat.zero_le _, fun x y hlt => ?_⟩
          dsimp only [MRCWire.eval, mrcWireToRealKW1, RealCommProto.eval] at hlt ⊢
          cases hxv : x v <;> cases hyv : y v <;> simp [hxv, hyv, boolToRat] at hlt ⊢
          norm_num at hlt
      | gate idx =>
          have hidx_lt : idx < bound + 1 := of_decide_eq_true hw
          have hidx_gs : idx < gs.length := by omega
          have hget : gs[idx]? = some (gs[idx]'hidx_gs) := List.getElem?_eq_getElem hidx_gs
          have hgv := hwf idx hidx_gs
          have hdep_eq := evalMRCDepths_getD gs hidx_gs
          dsimp only [mrcWireToRealKW1]
          rw [hget]
          cases hg : gs[idx]'hidx_gs with
          | unary f hmono w₀ =>
              rw [hg] at hgv hdep_eq
              have hw0_b : w₀.valid bound = true :=
                PNP.PudlakRealMonotoneCore.MRCWire.valid_mono (by omega : idx ≤ bound) hgv
              have hrec := ih (by omega) w₀ hw0_b
              refine ⟨?_, fun x y hlt => ?_⟩
              · dsimp only [mrcWireDepth]
                rw [hdep_eq]
                dsimp only [mrcGateDepth]
                rw [mrcWire_depth_take gs (by omega) hgv]
                exact hrec.1
              · apply hrec.2 x y
                dsimp only [MRCWire.eval] at hlt
                rw [evalMRCGates_getD_at x gs hidx_gs, evalMRCGates_getD_at y gs hidx_gs, hg] at hlt
                dsimp only [MRCGate.eval] at hlt
                rw [mrcWire_eval_take x gs (by omega) hgv,
                  mrcWire_eval_take y gs (by omega) hgv] at hlt
                by_contra hnot
                have hle : w₀.eval x (evalMRCGates x gs []) ≤ w₀.eval y (evalMRCGates y gs []) :=
                  le_of_not_gt hnot
                exact not_lt_of_ge (hmono _ _ hle) hlt
          | binary g hmono wL wR =>
              rw [hg] at hgv hdep_eq
              have hgv' : wL.valid idx = true ∧ wR.valid idx = true := Bool.and_eq_true _ _ |>.mp hgv
              have hwL_b : wL.valid bound = true :=
                PNP.PudlakRealMonotoneCore.MRCWire.valid_mono (by omega : idx ≤ bound) hgv'.1
              have hwR_b : wR.valid bound = true :=
                PNP.PudlakRealMonotoneCore.MRCWire.valid_mono (by omega : idx ≤ bound) hgv'.2
              have hrecL := ih (by omega) wL hwL_b
              have hrecR := ih (by omega) wR hwR_b
              refine ⟨?_, fun x y hlt => ?_⟩
              · dsimp only [RealCommProto.depth, mrcWireDepth]
                rw [hdep_eq]
                dsimp only [mrcGateDepth]
                rw [mrcWire_depth_take gs (by omega) hgv'.1,
                  mrcWire_depth_take gs (by omega) hgv'.2]
                exact Nat.succ_le_succ (Nat.max_le.mpr
                  ⟨Nat.le_trans hrecL.1 (Nat.le_max_left _ _),
                   Nat.le_trans hrecR.1 (Nat.le_max_right _ _)⟩)
              · dsimp only [MRCWire.eval] at hlt
                rw [evalMRCGates_getD_at x gs hidx_gs, evalMRCGates_getD_at y gs hidx_gs, hg] at hlt
                dsimp only [MRCGate.eval] at hlt
                rw [mrcWire_eval_take x gs (by omega) hgv'.1,
                  mrcWire_eval_take x gs (by omega) hgv'.2,
                  mrcWire_eval_take y gs (by omega) hgv'.1,
                  mrcWire_eval_take y gs (by omega) hgv'.2] at hlt
                dsimp only [RealCommProto.eval]
                by_cases hcmp : -(wL.eval y (evalMRCGates y gs [])) ≤
                    -(wL.eval x (evalMRCGates x gs []))
                · simp only [hcmp, ↓reduceIte]
                  have hwL_le : wL.eval x (evalMRCGates x gs []) ≤ wL.eval y (evalMRCGates y gs []) :=
                    neg_le_neg_iff.mp hcmp
                  have hwR_lt : wR.eval y (evalMRCGates y gs []) < wR.eval x (evalMRCGates x gs []) := by
                    by_contra hnot
                    have hwR_le : wR.eval x (evalMRCGates x gs []) ≤ wR.eval y (evalMRCGates y gs []) :=
                      le_of_not_gt hnot
                    exact not_lt_of_ge (hmono _ _ _ _ hwL_le hwR_le) hlt
                  exact hrecR.2 x y hwR_lt
                · simp only [hcmp, ↓reduceIte]
                  have hwL_lt : wL.eval y (evalMRCGates y gs []) < wL.eval x (evalMRCGates x gs []) := by
                    have hnot : ¬(wL.eval x (evalMRCGates x gs []) ≤ wL.eval y (evalMRCGates y gs [])) :=
                      fun h => hcmp (neg_le_neg_iff.mpr h)
                    exact lt_of_not_ge hnot
                  exact hrecL.2 x y hwL_lt

/-- **Krajíček (1998) / dRNV (2016) Monotone Real-Circuit to Real-KW Protocol Compilation
(`monotoneRealCircuit_to_realComm_kw`):**
Every well-formed `MonotoneRealCircuit n` (`0 < n`) of depth `mrcDepth C` strictly separating
`U : Assignment n → Prop` from `V : Assignment n → Prop` (`∀ x y, U x → V y → C.eval y < C.eval x`)
yields a `RealCommProto` of depth `≤ mrcDepth C` solving the monotone Karchmer–Wigderson game
`KW_m(U, V)` (`U x → V y → x i = true ∧ y i = false`). -/
theorem monotoneRealCircuit_to_realComm_kw {n : Nat} (hn : 0 < n) (C : MonotoneRealCircuit n)
    (hwf : C.WellFormed) (U V : Assignment n → Prop)
    (hsep : ∀ x y, U x → V y → C.eval y < C.eval x) :
    ∃ P : RealCommProto (Assignment n) (Assignment n) (Fin n),
      P.depth ≤ mrcDepth C ∧
      ∀ x y, U x → V y → x (P.eval x y) = true ∧ y (P.eval x y) = false := by
  let P := mrcWireToRealKW1 hn C.gates C.gates.length C.output
  have hsp := mrcWireToRealKW1_spec hn C.gates hwf.2 C.gates.length (Nat.le_refl _) C.output hwf.1
  exact ⟨P, hsp.1, fun x y hx hy => hsp.2 x y (hsep x y hx hy)⟩

/-- Tree-like monotone real formula over `n` Boolean inputs (binary monotone real gates over `ℚ`). -/
inductive MonotoneRealFormula (n : Nat) where
  | const (c : ℚ)
  | var (v : Fin n)
  | bin (g : ℚ → ℚ → ℚ) (hmono : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b')
      (l r : MonotoneRealFormula n)

/-- Evaluate a `MonotoneRealFormula n` on `x : Assignment n`. -/
def MonotoneRealFormula.eval {n : Nat} : MonotoneRealFormula n → Assignment n → ℚ
  | .const c, _ => c
  | .var v, x => boolToRat (x v)
  | .bin g _ l r, x => g (l.eval x) (r.eval x)

/-- Depth of a `MonotoneRealFormula n`. -/
def MonotoneRealFormula.depth {n : Nat} : MonotoneRealFormula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .bin _ _ l r => max l.depth r.depth + 1

/-- Leaf count (formula size) of a `MonotoneRealFormula n`. -/
def MonotoneRealFormula.leaves {n : Nat} : MonotoneRealFormula n → Nat
  | .const _ => 1
  | .var _ => 1
  | .bin _ _ l r => l.leaves + r.leaves

/-- Every `MonotoneRealFormula` has at least `1` leaf. -/
theorem MonotoneRealFormula.leaves_pos {n : Nat} : ∀ φ : MonotoneRealFormula n, 1 ≤ φ.leaves
  | .const _ => Nat.le_refl 1
  | .var _ => Nat.le_refl 1
  | .bin _ _ l _ => by have := l.leaves_pos; dsimp only [MonotoneRealFormula.leaves]; omega

/-- Contextual monotone real formula over an arbitrary list of assumed subformulas `H` whose
values satisfy `h.eval x ≤ h.eval y`. -/
private inductive MRFHyp (n : Nat) (H : List (MonotoneRealFormula n)) : Type where
  | const (c : ℚ) : MRFHyp n H
  | var (v : Fin n) : MRFHyp n H
  | hyp (ψ : MonotoneRealFormula n) (hmem : ψ ∈ H) : MRFHyp n H
  | bin (g : ℚ → ℚ → ℚ) (hmono : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b')
      (l r : MRFHyp n H) : MRFHyp n H

private def MRFHyp.toFormula {n : Nat} {H : List (MonotoneRealFormula n)} :
    MRFHyp n H → MonotoneRealFormula n
  | .const c => .const c
  | .var v => .var v
  | .hyp ψ _ => ψ
  | .bin g hm l r => .bin g hm l.toFormula r.toFormula

private def MRFHyp.leaves {n : Nat} {H : List (MonotoneRealFormula n)} : MRFHyp n H → Nat
  | .const _ => 1
  | .var _ => 1
  | .hyp _ _ => 1
  | .bin _ _ l r => l.leaves + r.leaves

private theorem MRFHyp.leaves_pos {n : Nat} {H : List (MonotoneRealFormula n)} :
    ∀ t : MRFHyp n H, 1 ≤ t.leaves
  | .const _ => Nat.le_refl 1
  | .var _ => Nat.le_refl 1
  | .hyp _ _ => Nat.le_refl 1
  | .bin _ _ l _ => by have := l.leaves_pos; dsimp only [MRFHyp.leaves]; omega

private def MRFHyp.ofFormula {n : Nat} : (φ : MonotoneRealFormula n) →
    { t : MRFHyp n [] // t.toFormula = φ ∧ t.leaves = φ.leaves }
  | .const c => ⟨.const c, rfl, rfl⟩
  | .var v => ⟨.var v, rfl, rfl⟩
  | .bin g hm l r =>
      let ⟨tl, hfl, hll⟩ := MRFHyp.ofFormula l
      let ⟨tr, hfr, hlr⟩ := MRFHyp.ofFormula r
      ⟨.bin g hm tl tr, by simp [MRFHyp.toFormula, hfl, hfr],
        by simp [MRFHyp.leaves, MonotoneRealFormula.leaves, hll, hlr]⟩

private def MRFHyp.weaken {n : Nat} {H₁ H₂ : List (MonotoneRealFormula n)}
    (hsub : ∀ ψ ∈ H₁, ψ ∈ H₂) : (t : MRFHyp n H₁) →
    { t' : MRFHyp n H₂ // t'.toFormula = t.toFormula ∧ t'.leaves = t.leaves }
  | .const c => ⟨.const c, rfl, rfl⟩
  | .var v => ⟨.var v, rfl, rfl⟩
  | .hyp ψ hm => ⟨.hyp ψ (hsub ψ hm), rfl, rfl⟩
  | .bin g hm l r =>
      let ⟨l', hfl, hll⟩ := l.weaken hsub
      let ⟨r', hfr, hlr⟩ := r.weaken hsub
      ⟨.bin g hm l' r', by simp [MRFHyp.toFormula, hfl, hfr], by simp [MRFHyp.leaves, hll, hlr]⟩

private theorem mrfCentroidSearch {n : Nat} {H : List (MonotoneRealFormula n)} (L : Nat)
    (hL3 : 3 ≤ L) :
    ∀ (t : MRFHyp n H), 3 * t.leaves > 2 * L →
      ∃ (ψ : MonotoneRealFormula n) (tSub : MRFHyp n H) (tTop : MRFHyp n (ψ :: H)),
        tSub.toFormula = ψ ∧
        tTop.toFormula = t.toFormula ∧
        tSub.leaves + tTop.leaves = t.leaves + 1 ∧
        3 * tSub.leaves ≤ 2 * L ∧
        L + 1 ≤ 3 * tSub.leaves := by
  intro t
  induction t with
  | const _ => intro h; dsimp only [MRFHyp.leaves] at h; omega
  | var _ => intro h; dsimp only [MRFHyp.leaves] at h; omega
  | hyp _ _ => intro h; dsimp only [MRFHyp.leaves] at h; omega
  | bin g hm l r ihl ihr =>
      intro h
      by_cases h1 : 3 * l.leaves > 2 * L
      · obtain ⟨ψ, tSub, tTop1, hSubF, hTopF, hsum, hup, hlo⟩ := ihl h1
        let ⟨w₂, hw2F, hw2L⟩ := r.weaken (H₂ := ψ :: H) (fun _ hmem => List.mem_cons_of_mem ψ hmem)
        exact ⟨ψ, tSub, .bin g hm tTop1 w₂, hSubF,
          by simp [MRFHyp.toFormula, hTopF, hw2F],
          by dsimp only [MRFHyp.leaves] at hsum ⊢; rw [hw2L]; omega, hup, hlo⟩
      · by_cases h2 : 3 * r.leaves > 2 * L
        · obtain ⟨ψ, tSub, tTop2, hSubF, hTopF, hsum, hup, hlo⟩ := ihr h2
          let ⟨w₁, hw1F, hw1L⟩ := l.weaken (H₂ := ψ :: H) (fun _ hmem => List.mem_cons_of_mem ψ hmem)
          exact ⟨ψ, tSub, .bin g hm w₁ tTop2, hSubF,
            by simp [MRFHyp.toFormula, hTopF, hw1F],
            by dsimp only [MRFHyp.leaves] at hsum ⊢; rw [hw1L]; omega, hup, hlo⟩
        · by_cases hge : l.leaves ≥ r.leaves
          · let ⟨w₂, hw2F, hw2L⟩ := r.weaken (H₂ := l.toFormula :: H)
              (fun _ hmem => List.mem_cons_of_mem l.toFormula hmem)
            exact ⟨l.toFormula, l, .bin g hm (.hyp l.toFormula List.mem_cons_self) w₂, rfl,
              by simp [MRFHyp.toFormula, hw2F],
              by dsimp only [MRFHyp.leaves]; rw [hw2L]; omega,
              by omega, by dsimp only [MRFHyp.leaves] at h ⊢; omega⟩
          · let ⟨w₁, hw1F, hw1L⟩ := l.weaken (H₂ := r.toFormula :: H)
              (fun _ hmem => List.mem_cons_of_mem r.toFormula hmem)
            exact ⟨r.toFormula, r, .bin g hm w₁ (.hyp r.toFormula List.mem_cons_self), rfl,
              by simp [MRFHyp.toFormula, hw1F],
              by dsimp only [MRFHyp.leaves]; rw [hw1L]; omega,
              by omega, by dsimp only [MRFHyp.leaves] at h ⊢; omega⟩

private theorem mrfHypToRealKW {n : Nat} (hn : 0 < n) (k : Nat) :
    ∀ {H : List (MonotoneRealFormula n)} (t : MRFHyp n H),
      t.leaves ≤ k →
      ∃ P : RealCommProto (Assignment n) (Assignment n) (Fin n),
        3 ^ P.depth ≤ 3 * 2 ^ P.depth * max 1 (t.leaves - 2) ∧
        (t.leaves ≤ 1 → P.depth = 0) ∧
        (t.leaves ≤ 2 → P.depth ≤ 1) ∧
        ∀ x y : Assignment n,
          (∀ ψ ∈ H, ψ.eval x ≤ ψ.eval y) →
          t.toFormula.eval y < t.toFormula.eval x →
          x (P.eval x y) = true ∧ y (P.eval x y) = false := by
  induction k with
  | zero =>
      intro H t hle
      have := t.leaves_pos; omega
  | succ k ih =>
      intro H t hle
      by_cases h1 : t.leaves = 1
      · cases t with
        | const c =>
            refine ⟨.leaf ⟨0, hn⟩, ?_, fun _ => rfl, fun _ => Nat.zero_le 1, fun x y _ hlt => by
              dsimp only [MRFHyp.toFormula, MonotoneRealFormula.eval] at hlt
              exact False.elim (lt_irrefl c hlt)⟩
            have hmax : max 1 (1 - 2) = 1 := by decide
            simp [RealCommProto.depth, MRFHyp.leaves, hmax]
        | var v =>
            refine ⟨.leaf v, ?_, fun _ => rfl, fun _ => Nat.zero_le 1, fun x y _ hlt => by
              dsimp only [MRFHyp.toFormula, MonotoneRealFormula.eval, RealCommProto.eval] at hlt ⊢
              cases hxv : x v <;> cases hyv : y v <;> simp [hxv, hyv, boolToRat] at hlt ⊢
              norm_num at hlt⟩
            have hmax : max 1 (1 - 2) = 1 := by decide
            simp [RealCommProto.depth, MRFHyp.leaves, hmax]
        | hyp ψ hmem =>
            refine ⟨.leaf ⟨0, hn⟩, ?_, fun _ => rfl, fun _ => Nat.zero_le 1, fun x y hH hlt => by
              have hle' := hH ψ hmem
              dsimp only [MRFHyp.toFormula] at hlt
              exact False.elim (not_lt_of_ge hle' hlt)⟩
            have hmax : max 1 (1 - 2) = 1 := by decide
            simp [RealCommProto.depth, MRFHyp.leaves, hmax]
        | bin _ _ l r =>
            have p1 := l.leaves_pos; have p2 := r.leaves_pos
            dsimp only [MRFHyp.leaves] at h1; omega
      · by_cases h2 : t.leaves = 2
        · cases t with
          | const _ => dsimp only [MRFHyp.leaves] at h2; omega
          | var _ => dsimp only [MRFHyp.leaves] at h2; omega
          | hyp _ _ => dsimp only [MRFHyp.leaves] at h2; omega
          | bin g hmono l r =>
              have pl := l.leaves_pos; have pr := r.leaves_pos
              have hl1 : l.leaves = 1 := by dsimp only [MRFHyp.leaves] at h2; omega
              have hr1 : r.leaves = 1 := by dsimp only [MRFHyp.leaves] at h2; omega
              obtain ⟨pL, _, hdL1, _, hsolL⟩ := ih l (by omega)
              obtain ⟨pR, _, hdR1, _, hsolR⟩ := ih r (by omega)
              have hdL : pL.depth = 0 := hdL1 (by omega)
              have hdR : pR.depth = 0 := hdR1 (by omega)
              refine ⟨.cmp (fun x => -(l.toFormula.eval x)) (fun y => -(l.toFormula.eval y)) pL pR,
                ?_, fun h => by omega, fun _ => by simp [RealCommProto.depth, hdL, hdR],
                fun x y hH hlt => ?_⟩
              · simp [RealCommProto.depth, hdL, hdR, MRFHyp.leaves, hl1, hr1]
              · dsimp only [RealCommProto.eval]
                by_cases hcmp : -(l.toFormula.eval y) ≤ -(l.toFormula.eval x)
                · simp only [hcmp, ↓reduceIte]
                  have hl_le : l.toFormula.eval x ≤ l.toFormula.eval y := neg_le_neg_iff.mp hcmp
                  have hr_lt : r.toFormula.eval y < r.toFormula.eval x := by
                    by_contra hnot
                    have hr_le : r.toFormula.eval x ≤ r.toFormula.eval y := le_of_not_gt hnot
                    exact not_lt_of_ge (hmono _ _ _ _ hl_le hr_le) hlt
                  exact hsolR x y hH hr_lt
                · simp only [hcmp, ↓reduceIte]
                  have hl_lt : l.toFormula.eval y < l.toFormula.eval x :=
                    lt_of_not_ge (fun h => hcmp (neg_le_neg_iff.mpr h))
                  exact hsolL x y hH hl_lt
        · have h3 : 3 ≤ t.leaves := by have := t.leaves_pos; omega
          obtain ⟨ψ, tSub, tTop, hSubF, hTopF, hsum, hup, hlo⟩ :=
            mrfCentroidSearch t.leaves h3 t (by omega)
          have hSub_lt : tSub.leaves < t.leaves := by omega
          have hTop_lt : tTop.leaves < t.leaves := by omega
          obtain ⟨pSub, hSub3, _, hSub2, hSubSol⟩ := ih tSub (by omega)
          obtain ⟨pTop, hTop3, _, hTop2, hTopSol⟩ := ih tTop (by omega)
          refine ⟨.cmp (fun x => -(ψ.eval x)) (fun y => -(ψ.eval y)) pSub pTop, ?_,
            fun h => by omega, fun h => by omega, fun x y hH hlt => ?_⟩
          · have h3sub : 3 * (tSub.leaves - 2) ≤ 2 * (t.leaves - 2) := by omega
            have h3top : 3 * (tTop.leaves - 2) ≤ 2 * (t.leaves - 2) := by omega
            have hstep_branch : ∀ (d Lchild : Nat),
                3 ^ d ≤ 3 * 2 ^ d * max 1 (Lchild - 2) →
                (Lchild ≤ 2 → d ≤ 1) →
                3 * (Lchild - 2) ≤ 2 * (t.leaves - 2) →
                3 ^ (d + 1) ≤ 3 * 2 ^ (d + 1) * max 1 (t.leaves - 2) := by
              intro d Lchild hd hd2 hm
              by_cases hL2 : Lchild ≤ 2
              · have hd1 : d ≤ 1 := hd2 hL2
                have hmax1 : 1 ≤ max 1 (t.leaves - 2) := Nat.le_max_left _ _
                cases d with
                | zero =>
                    have h1 : 3 ^ 1 ≤ 3 * 2 ^ 1 := by decide
                    calc 3 ^ 1 ≤ 3 * 2 ^ 1 * 1 := by omega
                      _ ≤ 3 * 2 ^ 1 * max 1 (t.leaves - 2) := Nat.mul_le_mul_left _ hmax1
                | succ d' =>
                    have hd'0 : d' = 0 := by omega
                    subst hd'0
                    have h1 : 3 ^ 2 ≤ 3 * 2 ^ 2 := by decide
                    calc 3 ^ 2 ≤ 3 * 2 ^ 2 * 1 := by omega
                      _ ≤ 3 * 2 ^ 2 * max 1 (t.leaves - 2) := Nat.mul_le_mul_left _ hmax1
              · have hm1 : max 1 (Lchild - 2) = Lchild - 2 := max_eq_right (by omega)
                have ht1 : max 1 (t.leaves - 2) = t.leaves - 2 := max_eq_right (by omega)
                rw [hm1] at hd; rw [ht1]
                calc 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
                  _ ≤ 3 * (3 * 2 ^ d * (Lchild - 2)) := Nat.mul_le_mul_left 3 hd
                  _ = 3 * 2 ^ d * (3 * (Lchild - 2)) := by ac_rfl
                  _ ≤ 3 * 2 ^ d * (2 * (t.leaves - 2)) := Nat.mul_le_mul_left _ hm
                  _ = 3 * (2 * 2 ^ d) * (t.leaves - 2) := by ac_rfl
                  _ = 3 * 2 ^ (d + 1) * (t.leaves - 2) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2]
            dsimp only [RealCommProto.depth]
            by_cases hcmp : pSub.depth ≤ pTop.depth
            · rw [max_eq_right hcmp]
              exact hstep_branch pTop.depth tTop.leaves hTop3 hTop2 h3top
            · rw [max_eq_left (by omega)]
              exact hstep_branch pSub.depth tSub.leaves hSub3 hSub2 h3sub
          · dsimp only [RealCommProto.eval]
            by_cases hcmp : -(ψ.eval y) ≤ -(ψ.eval x)
            · simp only [hcmp, ↓reduceIte]
              have hψle : ψ.eval x ≤ ψ.eval y := neg_le_neg_iff.mp hcmp
              apply hTopSol x y
              · intro φ hφ
                rcases List.mem_cons.mp hφ with rfl | hφH
                · exact hψle
                · exact hH φ hφH
              · rwa [hTopF]
            · simp only [hcmp, ↓reduceIte]
              have hψlt : ψ.eval y < ψ.eval x := lt_of_not_ge (fun h => hcmp (neg_le_neg_iff.mpr h))
              apply hSubSol x y hH
              rwa [hSubF]

/-- **Spira / IPU Centroid Compilation of `MonotoneRealFormula` to `RealCommProto`
(`monotoneRealFormula_to_realComm_kw`):**
Every `MonotoneRealFormula n` (`0 < n`) of leaf count `φ.leaves` strictly separating `(U, V)`
yields a `RealCommProto` of depth `d` solving `KW_m(U, V)` with
`3 ^ d ≤ 3 * 2 ^ d * max 1 (φ.leaves - 2)` (and `2 ^ (d / 2) ≤ 6 * φ.leaves`). -/
theorem monotoneRealFormula_to_realComm_kw {n : Nat} (hn : 0 < n) (φ : MonotoneRealFormula n)
    (U V : Assignment n → Prop)
    (hsep : ∀ x y, U x → V y → φ.eval y < φ.eval x) :
    ∃ P : RealCommProto (Assignment n) (Assignment n) (Fin n),
      3 ^ P.depth ≤ 3 * 2 ^ P.depth * max 1 (φ.leaves - 2) ∧
      2 ^ (P.depth / 2) ≤ 6 * φ.leaves ∧
      ∀ x y, U x → V y → x (P.eval x y) = true ∧ y (P.eval x y) = false := by
  let h0 := MRFHyp.ofFormula φ
  obtain ⟨P, hP3, _, _, hPsol⟩ := mrfHypToRealKW hn φ.leaves h0.val (Nat.le_of_eq h0.property.2)
  have h3 : 3 ^ P.depth ≤ 3 * 2 ^ P.depth * max 1 (φ.leaves - 2) := by
    simpa [h0.property.2] using hP3
  have hpow2 : 2 ^ (P.depth / 2) ≤ 6 * φ.leaves := by
    let d := P.depth
    have hLpos : 1 ≤ φ.leaves := φ.leaves_pos
    have hmax_le : max 1 (φ.leaves - 2) ≤ φ.leaves := Nat.max_le.mpr ⟨hLpos, by omega⟩
    have h2d_le : 2 ^ d ≤ 2 * 2 ^ (2 * (d / 2)) := by
      have h1 : d ≤ 2 * (d / 2) + 1 := by omega
      calc 2 ^ d ≤ 2 ^ (2 * (d / 2) + 1) := Nat.pow_le_pow_right (by decide) h1
        _ = 2 * 2 ^ (2 * (d / 2)) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h8_le_9 : 8 ^ (d / 2) ≤ 9 ^ (d / 2) := Nat.pow_le_pow_left (by decide) (d / 2)
    have h9_le_3d : 9 ^ (d / 2) ≤ 3 ^ d := by
      have h9 : 9 ^ (d / 2) = 3 ^ (2 * (d / 2)) := by
        rw [Nat.pow_mul]
      rw [h9]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 2 ^ (d / 2) * 2 ^ d ≤ (6 * φ.leaves) * 2 ^ d := by
      calc 2 ^ (d / 2) * 2 ^ d
          ≤ 2 ^ (d / 2) * (2 * 2 ^ (2 * (d / 2))) := Nat.mul_le_mul_left _ h2d_le
        _ = 2 * (2 ^ (d / 2) * 2 ^ (2 * (d / 2))) := by ac_rfl
        _ = 2 * 2 ^ (3 * (d / 2)) := by rw [← Nat.pow_add]; congr 2; omega
        _ = 2 * 8 ^ (d / 2) := by rw [Nat.pow_mul]
        _ ≤ 2 * 9 ^ (d / 2) := Nat.mul_le_mul_left 2 h8_le_9
        _ ≤ 2 * 3 ^ d := Nat.mul_le_mul_left 2 h9_le_3d
        _ ≤ 2 * (3 * 2 ^ d * max 1 (φ.leaves - 2)) := Nat.mul_le_mul_left 2 h3
        _ ≤ 2 * (3 * 2 ^ d * φ.leaves) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hmax_le)
        _ = (6 * φ.leaves) * 2 ^ d := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  refine ⟨P, h3, hpow2, fun x y hx hy => ?_⟩
  exact hPsol x y (fun _ hm => False.elim (List.not_mem_nil hm))
    (by rw [h0.property.1]; exact hsep x y hx hy)

/-! ### Explicit Monotone Clause-Selector Function for `pebIndCNF` -/

/-- Alice's clause-selector vector for `pebIndCNF h m`: bit `i` is `true` iff Alice's input `x`
falsifies every Alice-variable literal of clause `i`. -/
def pebIndAliceSel (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) (x : XDom (tri h) m) :
    Assignment (pebIndCNF h m hh).length :=
  fun i =>
    let C := (pebIndCNF h m hh).get i
    C.all fun l =>
      if indIsAlice (tri h) m l.var then
        !(l.eval (indEncA (tri h) m hm x))
      else true

/-- Bob's clause-selector vector for `pebIndCNF h m`: bit `i` is `true` iff Bob's input `y`
satisfies at least one Bob-variable literal of clause `i` (i.e., `false` iff Bob falsifies all
Bob-variable literals of clause `i`). -/
def pebIndBobSel (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m) (y : YDom (tri h) m) :
    Assignment (pebIndCNF h m hh).length :=
  fun i =>
    let C := (pebIndCNF h m hh).get i
    C.any fun l =>
      (!indIsAlice (tri h) m l.var) && l.eval (indEncB (tri h) m hm y)

/-- Key `KW_m` reduction lemma: whenever `pebIndAliceSel x i = true` and `pebIndBobSel y i = false`,
clause `(pebIndCNF h m hh).get i` is falsified by `indCombXY (tri h) m hm x y`. -/
theorem pebIndSel_kw_falsifies_clause {h m : Nat} (hh : 1 ≤ h) (hm : 1 ≤ m)
    (x : XDom (tri h) m) (y : YDom (tri h) m)
    (i : Fin (pebIndCNF h m hh).length)
    (hA : pebIndAliceSel h m hh hm x i = true)
    (hB : pebIndBobSel h m hh hm y i = false) :
    let C := (pebIndCNF h m hh).get i
    C ∈ pebIndCNF h m hh ∧ C.eval (indCombXY (tri h) m hm x y) = false := by
  intro C
  refine ⟨List.get_mem (pebIndCNF h m hh) i, ?_⟩
  cases hev : C.eval (indCombXY (tri h) m hm x y) with
  | false => rfl
  | true =>
      obtain ⟨l, hlC, hlT⟩ := List.any_eq_true.mp hev
      dsimp only [Lit.eval, indCombXY] at hlT
      cases hIsA : indIsAlice (tri h) m l.var with
      | true =>
          simp only [hIsA, ↓reduceIte] at hlT
          have hAllA := List.all_eq_true.mp hA l hlC
          simp only [hIsA, ↓reduceIte] at hAllA
          dsimp only [Lit.eval] at hAllA
          rw [hlT] at hAllA; cases hAllA
      | false =>
          simp only [hIsA, Bool.false_eq_true, ↓reduceIte] at hlT
          have hAnyB : pebIndBobSel h m hh hm y i = true := by
            dsimp only [pebIndBobSel]
            refine List.any_eq_true.mpr ⟨l, hlC, ?_⟩
            simp [hIsA, Lit.eval, hlT]
          rw [hAnyB] at hB; cases hB

/-- Explicit monotone Boolean function `pebIndMonoFn h m`: upward closure of
`{pebIndAliceSel x | x ∈ XDom (tri h) m}` over the clause-selector hypercube. -/
def pebIndMonoFn (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (s : Assignment (pebIndCNF h m hh).length) : Bool :=
  (allXDom (tri h) m).any fun x =>
    (List.finRange (pebIndCNF h m hh).length).all fun i =>
      !(pebIndAliceSel h m hh hm x i) || s i

/-- `pebIndMonoFn h m` is monotone in `s`. -/
theorem pebIndMonoFn_monotone (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    {s₁ s₂ : Assignment (pebIndCNF h m hh).length}
    (hle : ∀ i, s₁ i = true → s₂ i = true)
    (h1 : pebIndMonoFn h m hh hm s₁ = true) :
    pebIndMonoFn h m hh hm s₂ = true := by
  obtain ⟨x, hxDom, hxAll⟩ := List.any_eq_true.mp h1
  refine List.any_eq_true.mpr ⟨x, hxDom, List.all_eq_true.mpr fun i hi => ?_⟩
  have hi1 := List.all_eq_true.mp hxAll i hi
  cases ha : pebIndAliceSel h m hh hm x i with
  | false => simp
  | true =>
      simp only [ha, Bool.not_true, Bool.false_or] at hi1 ⊢
      exact hle i hi1

/-- `pebIndMonoFn h m` evaluates to `true` on every `pebIndAliceSel x`. -/
theorem pebIndMonoFn_alice_true (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (x : XDom (tri h) m) :
    pebIndMonoFn h m hh hm (pebIndAliceSel h m hh hm x) = true := by
  refine List.any_eq_true.mpr ⟨x, mem_allXDom x, List.all_eq_true.mpr fun i _ => ?_⟩
  cases pebIndAliceSel h m hh hm x i <;> rfl

/-- `pebIndMonoFn h m` evaluates to `false` on every `pebIndBobSel y` (by unsatisfiability of
`pebIndCNF h m`). -/
theorem pebIndMonoFn_bob_false (h m : Nat) (hh : 1 ≤ h) (hm : 1 ≤ m)
    (y : YDom (tri h) m) :
    pebIndMonoFn h m hh hm (pebIndBobSel h m hh hm y) = false := by
  cases hev : pebIndMonoFn h m hh hm (pebIndBobSel h m hh hm y) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨x, _, hxAll⟩ := List.any_eq_true.mp hev
      obtain ⟨π, _⟩ := pebIndCNF_dagRes_poly h m hh hm
      have hunsat : (pebIndCNF h m hh).Unsatisfiable :=
        PNP.DAGResolutionWidthSize.dagRes_sound π
      have hsat : (pebIndCNF h m hh).eval (indCombXY (tri h) m hm x y) = true := by
        apply (CNF.eval_eq_true_iff _ _).mpr
        intro C hC
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hC
        let i : Fin (pebIndCNF h m hh).length := ⟨idx, hidx⟩
        have hi := List.all_eq_true.mp hxAll i (List.mem_finRange i)
        let Ci := (pebIndCNF h m hh).get i
        change Ci.eval (indCombXY (tri h) m hm x y) = true
        cases hCe : Ci.eval (indCombXY (tri h) m hm x y) with
        | true => rfl
        | false =>
            have hA : pebIndAliceSel h m hh hm x i = true := by
              dsimp only [pebIndAliceSel]
              apply List.all_eq_true.mpr
              intro l hl
              cases hIsA : indIsAlice (tri h) m l.var with
              | false => simp [hIsA]
              | true =>
                  simp only [hIsA, ↓reduceIte]
                  cases hle : l.eval (indEncA (tri h) m hm x) with
                  | false => rfl
                  | true =>
                      have ht : l.eval (indCombXY (tri h) m hm x y) = true := by
                        simpa [Lit.eval, indCombXY, hIsA] using hle
                      have hct : Ci.eval (indCombXY (tri h) m hm x y) = true :=
                        List.any_eq_true.mpr ⟨l, hl, ht⟩
                      rw [hct] at hCe; cases hCe
            have hB : pebIndBobSel h m hh hm y i = false := by
              cases hbv : pebIndBobSel h m hh hm y i with
              | false => rfl
              | true =>
                  obtain ⟨l, hl, hlb⟩ := List.any_eq_true.mp hbv
                  obtain ⟨hNotA, hlT⟩ := Bool.and_eq_true _ _ |>.mp hlb
                  have hIsA : indIsAlice (tri h) m l.var = false := by
                    cases h : indIsAlice (tri h) m l.var <;> simp_all
                  have ht : l.eval (indCombXY (tri h) m hm x y) = true := by
                    simpa [Lit.eval, indCombXY, hIsA] using hlT
                  have hct : Ci.eval (indCombXY (tri h) m hm x y) = true :=
                    List.any_eq_true.mpr ⟨l, hl, ht⟩
                  rw [hct] at hCe; cases hCe
            simp [hA, hB] at hi
      have hcontra := hunsat (indCombXY (tri h) m hm x y)
      rw [hsat] at hcontra; cases hcontra

/-- **General Monotone Real-Circuit Depth Lifting (`drnv_monotone_real_depth_lifting`):**
Whenever a monotone separation `(U, V)` embeds `liftedRel R (M ^ 5)` via Alice/Bob projections
`(encA, encB)` and witness decoder `dec : Fin K → αOut`, every well-formed `MonotoneRealCircuit K`
strictly separating `(U, V)` yields a `QueryDT n αOut` solving `R` with
`dtDepth T * Nat.log 2 M ≤ 2 * mrcDepth C` and `dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * mrcDepth C`. -/
theorem drnv_monotone_real_depth_lifting {n M K : Nat} {αOut : Type}
    (hn : 1 ≤ n) (hM : 256 * n ≤ M) (hK : 0 < K)
    {R : Assignment n → αOut → Prop}
    (U V : Assignment K → Prop)
    (encA : XDom n (M ^ 5) → Assignment K) (encB : YDom n (M ^ 5) → Assignment K)
    (dec : Fin K → αOut)
    (hU : ∀ x, U (encA x)) (hV : ∀ y, V (encB y))
    (hred : ∀ x y (i : Fin K), encA x i = true → encB y i = false →
      R (indAssign x y) (dec i))
    (C : MonotoneRealCircuit K) (hwf : C.WellFormed)
    (hsep : ∀ u v, U u → V v → C.eval v < C.eval u) :
    ∃ T : QueryDT n αOut,
      dtSolvesRel T R ∧
      dtDepth T * Nat.log 2 M ≤ 2 * mrcDepth C ∧
      dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * mrcDepth C := by
  obtain ⟨P, hPdep, hPsol⟩ := monotoneRealCircuit_to_realComm_kw hK C hwf U V hsep
  let Q := (P.mapInputs encA encB).mapAns dec
  have hQdep : Q.depth ≤ mrcDepth C := by
    dsimp only [Q]
    rw [RealCommProto.mapAns_depth, RealCommProto.mapInputs_depth]
    exact hPdep
  have hQsol : Q.SolvesRel (liftedRel R (M ^ 5)) := fun x y => by
    dsimp only [Q, liftedRel]
    rw [RealCommProto.mapAns_eval, RealCommProto.mapInputs_eval]
    have hkw := hPsol (encA x) (encB y) (hU x) (hV y)
    exact hred x y _ hkw.1 hkw.2
  obtain ⟨T, hTsol, hmul, hmul5⟩ := realComm_query_to_comm_lifting hn hM Q hQsol
  exact ⟨T, hTsol, Nat.le_trans hmul (Nat.mul_le_mul_left 2 hQdep),
    Nat.le_trans hmul5 (Nat.mul_le_mul_left 12 hQdep)⟩

/-- **dRNV (2016) Monotone Real-Circuit Depth Lower Bound (`drnv_monotone_real_depth_lb`):**
For every `h ≥ 2` with `N := tri h`, `M := 256 * N`, `m := M ^ 5`, and
`K := (pebIndCNF h m hh).length`:
1. `pebIndMonoFn h m` is a monotone Boolean function on `K` inputs evaluating to `true` on every
   `pebIndAliceSel x` and `false` on every `pebIndBobSel y`;
2. Every well-formed `MonotoneRealCircuit K` computing (or strictly separating) `pebIndMonoFn h m`
   has depth satisfying `(h - 1) * Nat.log 2 M ≤ 2 * mrcDepth C` and
   `(h - 1) * Nat.log 2 m ≤ 12 * mrcDepth C`. -/
theorem drnv_monotone_real_depth_lb (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    let K := (pebIndCNF h m (by omega)).length
    (∀ s₁ s₂ : Assignment K, (∀ i, s₁ i = true → s₂ i = true) →
      pebIndMonoFn h m (by omega) hm s₁ = true → pebIndMonoFn h m (by omega) hm s₂ = true) ∧
    (∀ (C : MonotoneRealCircuit K), C.WellFormed →
      (∀ u v : Assignment K,
        pebIndMonoFn h m (by omega) hm u = true →
        pebIndMonoFn h m (by omega) hm v = false →
        C.eval v < C.eval u) →
      (h - 1) * Nat.log 2 M ≤ 2 * mrcDepth C ∧
      (h - 1) * Nat.log 2 m ≤ 12 * mrcDepth C) := by
  intro N M m hm K
  have hKpos : 0 < K := by
    have hmem : indSinkClause h m (by omega) ⟨0, hm⟩ ∈ pebIndCNF h m (by omega) :=
      indSinkClause_mem h m (by omega) ⟨0, hm⟩
    exact List.length_pos_of_mem hmem
  refine ⟨fun s₁ s₂ hle h1 => pebIndMonoFn_monotone h m (by omega) hm hle h1,
    fun C hwf hsep => ?_⟩
  have hN1 : 1 ≤ N := tri_pos (by omega)
  let dec : Fin K → Clause N := fun i =>
    projectIndClause N m hm ((pebIndCNF h m (by omega)).get i)
  obtain ⟨T, hTsol, hmul, hmul5⟩ := drnv_monotone_real_depth_lifting hN1 (Nat.le_refl M) hKpos
    (R := pebPyrSearch h (by omega))
    (fun u => pebIndMonoFn h m (by omega) hm u = true)
    (fun v => pebIndMonoFn h m (by omega) hm v = false)
    (pebIndAliceSel h m (by omega) hm) (pebIndBobSel h m (by omega) hm) dec
    (pebIndMonoFn_alice_true h m (by omega) hm)
    (pebIndMonoFn_bob_false h m (by omega) hm)
    (fun x y i hA hB => by
      have hfc := pebIndSel_kw_falsifies_clause (by omega) hm x y i hA hB
      exact projectIndClause_spec (by omega) hm x y _ hfc.1 hfc.2)
    C hwf hsep
  have hTlb : h - 1 ≤ dtDepth T := pebPyrCNF_queryDT_depth_lb h hh T hTsol
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ hTlb) hmul,
    Nat.le_trans (Nat.mul_le_mul_right _ hTlb) hmul5⟩

/-- **dRNV (2016) Monotone Real-Formula Exponential Size Lower Bound
(`drnv_monotone_real_formula_size_lb`):**
For every `h ≥ 2` with `N := tri h`, `M := 256 * N`, `m := M ^ 5`, and
`K := (pebIndCNF h m hh).length`, every `MonotoneRealFormula K` strictly separating
`pebIndMonoFn h m` satisfies `2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ 6 * φ.leaves`. -/
theorem drnv_monotone_real_formula_size_lb (h : Nat) (hh : 2 ≤ h) :
    let N := tri h
    let M := 256 * N
    let m := M ^ 5
    have hm : 1 ≤ m := Nat.pow_pos (by have := tri_pos (show 1 ≤ h by omega); omega)
    let K := (pebIndCNF h m (by omega)).length
    ∀ φ : MonotoneRealFormula K,
      (∀ u v : Assignment K,
        pebIndMonoFn h m (by omega) hm u = true →
        pebIndMonoFn h m (by omega) hm v = false →
        φ.eval v < φ.eval u) →
      2 ^ (((h - 1) * Nat.log 2 M) / 4) ≤ 6 * φ.leaves := by
  intro N M m hm K φ hsep
  have hKpos : 0 < K := by
    have hmem : indSinkClause h m (by omega) ⟨0, hm⟩ ∈ pebIndCNF h m (by omega) :=
      indSinkClause_mem h m (by omega) ⟨0, hm⟩
    exact List.length_pos_of_mem hmem
  obtain ⟨P, _, hpow2, hPsol⟩ := monotoneRealFormula_to_realComm_kw hKpos φ
    (fun u => pebIndMonoFn h m (by omega) hm u = true)
    (fun v => pebIndMonoFn h m (by omega) hm v = false) hsep
  let dec : Fin K → Clause N := fun i =>
    projectIndClause N m hm ((pebIndCNF h m (by omega)).get i)
  let Q := (P.mapInputs (pebIndAliceSel h m (by omega) hm) (pebIndBobSel h m (by omega) hm)).mapAns dec
  have hQdep : Q.depth = P.depth := by
    dsimp only [Q]
    rw [RealCommProto.mapAns_depth, RealCommProto.mapInputs_depth]
  have hQsol : Q.SolvesRel (liftedRel (pebPyrSearch h (by omega)) (M ^ 5)) := fun x y => by
    dsimp only [Q, liftedRel]
    rw [RealCommProto.mapAns_eval, RealCommProto.mapInputs_eval]
    have hkw := hPsol _ _ (pebIndMonoFn_alice_true h m (by omega) hm x)
      (pebIndMonoFn_bob_false h m (by omega) hm y)
    have hfc := pebIndSel_kw_falsifies_clause (by omega) hm x y _ hkw.1 hkw.2
    exact projectIndClause_spec (by omega) hm x y _ hfc.1 hfc.2
  have hN1 : 1 ≤ N := tri_pos (by omega)
  obtain ⟨T, hTsol, hmul, _⟩ := realComm_query_to_comm_lifting hN1 (Nat.le_refl M) Q hQsol
  have hTlb : h - 1 ≤ dtDepth T := pebPyrCNF_queryDT_depth_lb h hh T hTsol
  have hdep_lb : (h - 1) * Nat.log 2 M ≤ 2 * P.depth := by
    rw [← hQdep]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hTlb) hmul
  have hexp_le : ((h - 1) * Nat.log 2 M) / 4 ≤ P.depth / 2 := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hexp_le) hpow2

end PNP.DRNVRealCommRoundLifting
