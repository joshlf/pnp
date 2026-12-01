/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazMcKenzieLiftingTheorem
import PNP.GGKSResolutionLifting
import PNP.RectangleDAGCore
import PNP.QueryTFNPAndReductionsCore

/-!
# Deterministic Query-to-Communication Lifting Core & Partition Number Foundations

This module builds the shared foundation for the Göös–Pitassi–Watson (*FOCS 2015*, pp. 1077–1088;
*SIAM J. Comput.* 47(6):2435–2459, 2018, `doi:10.1137/16M1082007`) deterministic
query-to-communication lifting theorem and the separation between deterministic communication
complexity `D^{cc}(F)` and log partition number `log₂ χ(F)`:

1. **Finite Query Decision Trees (`QueryDT n α`), `dtDepth`, and Trivial Full Queries:**
   - Bridges directly to `PNP.QueryTFNP.QueryDT (Fin n) Bool α` (`QueryDT`), defines exact
     worst-case depth `dtDepth` and leaf count `dtLeaves`, characterizes `dtDepth t ≤ d ↔ t.DepthLe d`,
     and constructs the canonical full-query tree `fullQueryDT` showing `D^{dt}(f) ≤ n`
     constructively (`[propext, Quot.sound]`).
2. **Deterministic Communication Protocols (`DetCommProtocol X Y α`) & `RectDAG` Bridge:**
   - Defines `DetCommProtocol X Y α` together with round-trip translations `toBinComm` /
     `ofBinComm` to `BinCommProtocol X Y α`, communication cost `ccCost`, leaf count
     `leafCount ≤ 2 ^ ccCost`, function/relation solvability (`ComputesFn`, `SolvesRel`), and a
     faithful embedding `DetCommProtocol.toRectDAG` into `PNP.RectangleDAGCore.RectDAG`.
3. **Monochromatic Rectangle Partitions (`MonoRectPartition`) & Partition Number `χ(F)`:**
   - Defines disjoint monochromatic rectangle partitions `MonoRectPartition F` and proves
     `detComm_to_rectPartition` and `log2_rectPartition_le_ccCost`: every cost-`c` protocol
     computing `F` yields a monochromatic rectangle partition of size at most `2 ^ c`
     (`log₂ χ(F) ≤ D^{cc}(F)`).
4. **Indexing Gadget Lifting (`f ∘ Ind_m^n`), Trivial Upper Bound, & Subcube-Partition Lifting:**
   - Reuses `PNP.GGKSResolutionLifting.{indexGadget, indAssign}` for the `n`-fold indexing gadget
     composition `liftedFn f m` / `liftedRel R m`.
   - Constructs the pointer-transmission gadget `liftQueryDT` proving the trivial upper bound
     `D^{cc}(f ∘ Ind_m^n) ≤ D^{dt}(f) * (Nat.clog 2 m + 1) ≤ D^{dt}(f) * (Nat.log 2 m + 2)`.
   - Defines disjoint subcube partitions (`SubcubePartition f`) and proves
     `subcubePartition_lift_rectPartition`: any codimension-`≤ u` subcube partition of `f` lifts to
     a monochromatic rectangle partition of `liftedFn f m` of size at most `P.size * m ^ u ≤ (2 * m) ^ u`.

## References

- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, 56th IEEE FOCS (2015), pp. 1077–1088, `doi:10.1109/FOCS.2015.70`;
  *SIAM J. Comput.* 47(6):2435–2459 (2018), `doi:10.1137/16M1082007`.
- Ran Raz and Pierre McKenzie (1999), *Separation of the monotone NC hierarchy*, Combinatorica
  19(3):403–435.
- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2020), *Monotone circuit lower
  bounds from resolution*, *J. ACM* 67(6), Article 34.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DeterministicQueryLiftingCore

open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP (QueryTFNPProblem SolvesDT)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.TreeCPDensityCore (XDom YDom allXDom allYDom allXDom_nodup allYDom_nodup
  allXDom_length allYDom_length mem_allXDom mem_allYDom list_nodup_len_le_of_sub)
open PNP.GGKSResolutionLifting (indexGadget indAssign allXOn allXOn_length_le)
open PNP.PyramidPebblingAndDARTCore (BinCommProtocol)
open PNP.RectangleDAGCore (Rect RectDAG RectDAGNode)

/-! ## Section 1: Finite Query Decision Trees (`QueryDT n α`) & Depth Measures -/

/-- Deterministic Boolean query decision tree over `n` input bits `Fin n → Bool` outputting `α`,
specialized from `PNP.QueryTFNP.QueryDT`. -/
abbrev QueryDT (n : Nat) (α : Type) := PNP.QueryTFNP.QueryDT (Fin n) Bool α

/-- Exact worst-case query depth of a finite Boolean decision tree `QueryDT n α`. -/
def dtDepth {n : Nat} {α : Type} : QueryDT n α → Nat
  | .leaf _ => 0
  | .branch _ k => max (dtDepth (k false)) (dtDepth (k true)) + 1

/-- Total number of leaves in a decision tree `QueryDT n α`. -/
def dtLeaves {n : Nat} {α : Type} : QueryDT n α → Nat
  | .leaf _ => 1
  | .branch _ k => dtLeaves (k false) + dtLeaves (k true)

/-- Every `QueryDT n α` has at least one leaf (`1 ≤ dtLeaves t`). -/
theorem dtLeaves_pos {n : Nat} {α : Type} : ∀ t : QueryDT n α, 1 ≤ dtLeaves t
  | .leaf _ => Nat.le_refl 1
  | .branch _ k => by
      have h0 := dtLeaves_pos (k false)
      dsimp only [dtLeaves]
      omega

/-- A decision tree of depth `dtDepth t` has at most `2 ^ dtDepth t` leaves. -/
theorem dtLeaves_le_two_pow_dtDepth {n : Nat} {α : Type} :
    ∀ t : QueryDT n α, dtLeaves t ≤ 2 ^ dtDepth t
  | .leaf _ => Nat.le_refl 1
  | .branch _ k => by
      have hF := dtLeaves_le_two_pow_dtDepth (k false)
      have hT := dtLeaves_le_two_pow_dtDepth (k true)
      have h1 : 2 ^ dtDepth (k false) ≤ 2 ^ max (dtDepth (k false)) (dtDepth (k true)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ dtDepth (k true) ≤ 2 ^ max (dtDepth (k false)) (dtDepth (k true)) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      dsimp only [dtLeaves, dtDepth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Exact equivalence between `dtDepth t ≤ d` and `PNP.QueryTFNP.QueryDT.DepthLe d t`. -/
theorem dtDepth_le_iff_depthLe {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (d : Nat), dtDepth t ≤ d ↔ t.DepthLe d
  | .leaf _, d => by
      cases d <;> simp [dtDepth, PNP.QueryTFNP.QueryDT.DepthLe]
  | .branch q k, 0 => by
      simp [dtDepth, PNP.QueryTFNP.QueryDT.DepthLe]
  | .branch q k, d + 1 => by
      dsimp only [dtDepth, PNP.QueryTFNP.QueryDT.DepthLe]
      constructor
      · intro h a
        have ha : dtDepth (k a) ≤ d := by
          cases a
          · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ h)
          · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ h)
        exact (dtDepth_le_iff_depthLe (k a) d).mp ha
      · intro h
        have hF := (dtDepth_le_iff_depthLe (k false) d).mpr (h false)
        have hT := (dtDepth_le_iff_depthLe (k true) d).mpr (h true)
        exact Nat.succ_le_succ (max_le hF hT)

/-- Predicate asserting that decision tree `t` computes function `f : Assignment n → α` on all
inputs. -/
def dtComputeFn {n : Nat} {α : Type} (t : QueryDT n α) (f : Assignment n → α) : Prop :=
  ∀ x : Assignment n, t.eval x = f x

/-- Predicate asserting that decision tree `t` solves search relation `R : Assignment n → α → Prop`
on all inputs. -/
def dtSolvesRel {n : Nat} {α : Type} (t : QueryDT n α) (R : Assignment n → α → Prop) : Prop :=
  ∀ x : Assignment n, R x (t.eval x)

/-- Function `f` has deterministic decision-tree depth at most `d` (`D^{dt}(f) ≤ d`). -/
def HasDTDepth {n : Nat} {α : Type} (f : Assignment n → α) (d : Nat) : Prop :=
  ∃ t : QueryDT n α, dtDepth t ≤ d ∧ dtComputeFn t f

/-- Relation `R` has deterministic decision-tree depth at most `d` (`D^{dt}(R) ≤ d`). -/
def HasRelDTDepth {n : Nat} {α : Type} (R : Assignment n → α → Prop) (d : Nat) : Prop :=
  ∃ t : QueryDT n α, dtDepth t ≤ d ∧ dtSolvesRel t R

/-- Equivalence between `HasRelDTDepth` and `SolvesDT` for `Fin n → Bool` search problems `S`. -/
theorem hasRelDTDepth_iff_solvesDT {n : Nat} (S : QueryTFNPProblem)
    (hQ : S.Q = Fin n) (hAns : S.Ans = Bool) (d : Nat) :
    HasRelDTDepth (fun (x : Assignment n) (s : S.Sol) =>
      S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s) d ↔
    SolvesDT d (QueryTFNPProblem.mk (Fin n) Bool S.Sol
      (fun x s => S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s)
      (fun x => S.total (fun q => cast hAns.symm (x (cast hQ q))))) := by
  constructor
  · rintro ⟨t, hdep, hsol⟩
    exact ⟨t, (dtDepth_le_iff_depthLe t d).mp hdep, hsol⟩
  · rintro ⟨t, hdep, hsol⟩
    exact ⟨t, (dtDepth_le_iff_depthLe t d).mpr hdep, hsol⟩

private def fullQueryDTAux {n : Nat} {α : Type} (f : Assignment n → α) :
    (k : Nat) → k ≤ n → Assignment n → QueryDT n α
  | 0, _, acc => .leaf (f acc)
  | k + 1, hk, acc =>
      let v : Fin n := ⟨k, hk⟩
      .branch v fun b => fullQueryDTAux f k (Nat.le_of_lt hk) (fun u => if u = v then b else acc u)

private theorem fullQueryDTAux_depth {n : Nat} {α : Type} (f : Assignment n → α) :
    ∀ (k : Nat) (hk : k ≤ n) (acc : Assignment n), dtDepth (fullQueryDTAux f k hk acc) ≤ k
  | 0, _, _ => Nat.le_refl 0
  | k + 1, hk, acc => by
      dsimp only [fullQueryDTAux, dtDepth]
      have hF := fullQueryDTAux_depth f k (Nat.le_of_lt hk)
        (fun u => if u = ⟨k, hk⟩ then false else acc u)
      have hT := fullQueryDTAux_depth f k (Nat.le_of_lt hk)
        (fun u => if u = ⟨k, hk⟩ then true else acc u)
      exact Nat.succ_le_succ (max_le hF hT)

private theorem fullQueryDTAux_eval {n : Nat} {α : Type} (f : Assignment n → α) :
    ∀ (k : Nat) (hk : k ≤ n) (acc x : Assignment n),
      (∀ i : Fin n, k ≤ i.val → acc i = x i) →
      (fullQueryDTAux f k hk acc).eval x = f x
  | 0, _, acc, x, hag => by
      have heq : acc = x := funext fun i => hag i (Nat.zero_le i.val)
      simp [fullQueryDTAux, PNP.QueryTFNP.QueryDT.eval, heq]
  | k + 1, hk, acc, x, hag => by
      dsimp only [fullQueryDTAux, PNP.QueryTFNP.QueryDT.eval]
      apply fullQueryDTAux_eval f k (Nat.le_of_lt hk) _ x
      intro i hi
      by_cases hiv : i = ⟨k, hk⟩
      · subst hiv; simp
      · have hik : k + 1 ≤ i.val := by
          have hne : i.val ≠ k := fun h => hiv (Fin.ext h)
          omega
        simp only [hiv, ↓reduceIte]
        exact hag i hik

/-- Canonical full-query decision tree querying all `n` coordinates of `Fin n → Bool` in order
`n - 1, ..., 0` and evaluating `f`. -/
def fullQueryDT {n : Nat} {α : Type} (f : Assignment n → α) : QueryDT n α :=
  fullQueryDTAux f n (Nat.le_refl n) (fun _ => false)

/-- `fullQueryDT f` computes `f` exactly and has query depth at most `n`. -/
theorem fullQueryDT_spec {n : Nat} {α : Type} (f : Assignment n → α) :
    dtDepth (fullQueryDT f) ≤ n ∧ dtComputeFn (fullQueryDT f) f := by
  refine ⟨fullQueryDTAux_depth f n (Nat.le_refl n) _, fun x => ?_⟩
  exact fullQueryDTAux_eval f n (Nat.le_refl n) _ x fun i hi => by
    have := i.isLt; omega

/-- Every total function `f : Assignment n → α` satisfies `HasDTDepth f n`. -/
theorem hasDTDepth_n {n : Nat} {α : Type} (f : Assignment n → α) : HasDTDepth f n :=
  ⟨fullQueryDT f, (fullQueryDT_spec f).1, (fullQueryDT_spec f).2⟩

/-! ## Section 2: Deterministic Communication Protocols (`DetCommProtocol`) & `RectDAG` Bridge -/

/-- Deterministic two-party binary communication protocol between Alice (`X`) and Bob (`Y`)
emitting outputs in `α`. -/
inductive DetCommProtocol (X Y α : Type) where
  | leaf (out : α)
  | alice (f : X → Bool) (left right : DetCommProtocol X Y α)
  | bob (g : Y → Bool) (left right : DetCommProtocol X Y α)

/-- Execute a `DetCommProtocol X Y α` on inputs `(x, y)`. -/
def DetCommProtocol.eval {X Y α : Type} : DetCommProtocol X Y α → X → Y → α
  | .leaf out, _, _ => out
  | .alice f l r, x, y => if f x then r.eval x y else l.eval x y
  | .bob g l r, x, y => if g y then r.eval x y else l.eval x y

/-- Worst-case communication complexity (bits exchanged) of `π : DetCommProtocol X Y α`. -/
def DetCommProtocol.ccCost {X Y α : Type} : DetCommProtocol X Y α → Nat
  | .leaf _ => 0
  | .alice _ l r => max l.ccCost r.ccCost + 1
  | .bob _ l r => max l.ccCost r.ccCost + 1

/-- Total number of leaves in a `DetCommProtocol X Y α` tree. -/
def DetCommProtocol.leafCount {X Y α : Type} : DetCommProtocol X Y α → Nat
  | .leaf _ => 1
  | .alice _ l r => l.leafCount + r.leafCount
  | .bob _ l r => l.leafCount + r.leafCount

/-- Convert a `DetCommProtocol X Y α` to `BinCommProtocol X Y α`. -/
def DetCommProtocol.toBinComm {X Y α : Type} :
    DetCommProtocol X Y α → BinCommProtocol X Y α
  | .leaf out => .leaf out
  | .alice f l r => .alice f l.toBinComm r.toBinComm
  | .bob g l r => .bob g l.toBinComm r.toBinComm

/-- Convert a `BinCommProtocol X Y α` to `DetCommProtocol X Y α`. -/
def DetCommProtocol.ofBinComm {X Y α : Type} :
    BinCommProtocol X Y α → DetCommProtocol X Y α
  | .leaf out => .leaf out
  | .alice f l r => .alice f (DetCommProtocol.ofBinComm l) (DetCommProtocol.ofBinComm r)
  | .bob g l r => .bob g (DetCommProtocol.ofBinComm l) (DetCommProtocol.ofBinComm r)

/-- `toBinComm` preserves evaluation identically. -/
theorem DetCommProtocol.toBinComm_eval {X Y α : Type} (π : DetCommProtocol X Y α)
    (x : X) (y : Y) : π.toBinComm.eval x y = π.eval x y := by
  induction π with
  | leaf _ => rfl
  | alice f l r ihL ihR =>
      dsimp only [toBinComm, BinCommProtocol.eval, eval]
      cases f x <;> simp [ihL, ihR]
  | bob g l r ihL ihR =>
      dsimp only [toBinComm, BinCommProtocol.eval, eval]
      cases g y <;> simp [ihL, ihR]

/-- `toBinComm` preserves communication depth identically. -/
theorem DetCommProtocol.toBinComm_depth {X Y α : Type} (π : DetCommProtocol X Y α) :
    π.toBinComm.depth = π.ccCost := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihL ihR => simp [toBinComm, BinCommProtocol.depth, ccCost, ihL, ihR]
  | bob _ _ _ ihL ihR => simp [toBinComm, BinCommProtocol.depth, ccCost, ihL, ihR]

/-- Every `DetCommProtocol` has at least one leaf (`1 ≤ π.leafCount`). -/
theorem DetCommProtocol.leafCount_pos {X Y α : Type} :
    ∀ π : DetCommProtocol X Y α, 1 ≤ π.leafCount
  | .leaf _ => Nat.le_refl 1
  | .alice _ l _ => by
      have h := l.leafCount_pos
      dsimp only [DetCommProtocol.leafCount]
      omega
  | .bob _ l _ => by
      have h := l.leafCount_pos
      dsimp only [DetCommProtocol.leafCount]
      omega

/-- Every `DetCommProtocol` of communication cost `c` has at most `2 ^ c` leaves. -/
theorem DetCommProtocol.leafCount_le_two_pow_ccCost {X Y α : Type} :
    ∀ π : DetCommProtocol X Y α, π.leafCount ≤ 2 ^ π.ccCost
  | .leaf _ => Nat.le_refl 1
  | .alice _ l r => by
      have hL := l.leafCount_le_two_pow_ccCost
      have hR := r.leafCount_le_two_pow_ccCost
      have h1 : 2 ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      dsimp only [DetCommProtocol.leafCount, DetCommProtocol.ccCost]
      rw [Nat.pow_succ, Nat.mul_two]
      omega
  | .bob _ l r => by
      have hL := l.leafCount_le_two_pow_ccCost
      have hR := r.leafCount_le_two_pow_ccCost
      have h1 : 2 ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have h2 : 2 ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      dsimp only [DetCommProtocol.leafCount, DetCommProtocol.ccCost]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Predicate asserting that `π` computes `F : X → Y → α` on all input pairs `(x, y)`. -/
def DetCommProtocol.ComputesFn {X Y α : Type} (π : DetCommProtocol X Y α)
    (F : X → Y → α) : Prop :=
  ∀ x y, π.eval x y = F x y

/-- Predicate asserting that `π` solves search relation `R : X → Y → α → Prop` on all pairs. -/
def DetCommProtocol.SolvesRel {X Y α : Type} (π : DetCommProtocol X Y α)
    (R : X → Y → α → Prop) : Prop :=
  ∀ x y, R x y (π.eval x y)

/-- Two-party function `F` has deterministic communication complexity at most `c` (`D^{cc}(F) ≤ c`). -/
def HasCCCost {X Y α : Type} (F : X → Y → α) (c : Nat) : Prop :=
  ∃ π : DetCommProtocol X Y α, π.ccCost ≤ c ∧ π.ComputesFn F

/-- Two-party search relation `R` has deterministic communication complexity at most `c`. -/
def HasRelCCCost {X Y α : Type} (R : X → Y → α → Prop) (c : Nat) : Prop :=
  ∃ π : DetCommProtocol X Y α, π.ccCost ≤ c ∧ π.SolvesRel R

private def shiftRectDAGNodes {X Y Out : Type} (off : Nat) :
    List (RectDAGNode X Y Out) → List (RectDAGNode X Y Out)
  | [] => []
  | .leaf r o :: rest => .leaf r o :: shiftRectDAGNodes off rest
  | .internal r l rgt :: rest => .internal r (l + off) (rgt + off) :: shiftRectDAGNodes off rest

private theorem shiftRectDAGNodes_length {X Y Out : Type} (off : Nat) :
    ∀ ns : List (RectDAGNode X Y Out), (shiftRectDAGNodes off ns).length = ns.length
  | [] => rfl
  | .leaf _ _ :: rest => by simp [shiftRectDAGNodes, shiftRectDAGNodes_length off rest]
  | .internal _ _ _ :: rest => by simp [shiftRectDAGNodes, shiftRectDAGNodes_length off rest]

private theorem shiftRectDAGNodes_getElem {X Y Out : Type} (off : Nat) :
    ∀ (ns : List (RectDAGNode X Y Out)) (i : Nat) (hi : i < ns.length),
      GetElem.getElem (shiftRectDAGNodes off ns) i (by rw [shiftRectDAGNodes_length]; exact hi) =
        match ns[i]'hi with
        | .leaf r o => .leaf r o
        | .internal r l rgt => .internal r (l + off) (rgt + off)
  | .leaf _ _ :: _, 0, _ => rfl
  | .internal _ _ _ :: _, 0, _ => rfl
  | .leaf _ _ :: rest, i + 1, hi => shiftRectDAGNodes_getElem off rest i (by simpa using hi)
  | .internal _ _ _ :: rest, i + 1, hi => shiftRectDAGNodes_getElem off rest i (by simpa using hi)

private structure ProtocolDAGBuild {X Y α : Type} (R : X → Y → α → Prop) (rect : Rect X Y) where
  nodes : List (RectDAGNode X Y α)
  nonempty : nodes ≠ []
  root_eq : (nodes[0]'(List.length_pos_of_ne_nil nonempty)).rect = rect
  valid : ∀ (i : Nat) (hi : i < nodes.length),
    match nodes[i]'hi with
    | .leaf r o => ∀ x y, r.mem x y = true → R x y o
    | .internal r l rgt =>
        ∃ (hl : i < l ∧ l < nodes.length) (hr : i < rgt ∧ rgt < nodes.length),
          ∀ x y, r.mem x y = true →
            (nodes[l]'hl.2).rect.mem x y = true ∨ (nodes[rgt]'hr.2).rect.mem x y = true

private def protocolDAGStep {X Y α : Type} {R : X → Y → α → Prop}
    (rect rectL rectR : Rect X Y)
    (bL : ProtocolDAGBuild R rectL) (bR : ProtocolDAGBuild R rectR)
    (hsplit : ∀ x y, rect.mem x y = true → rectL.mem x y = true ∨ rectR.mem x y = true) :
    ProtocolDAGBuild R rect :=
  let offL : Nat := 1
  let offR : Nat := 1 + bL.nodes.length
  let sL := shiftRectDAGNodes offL bL.nodes
  let sR := shiftRectDAGNodes offR bR.nodes
  let ns : List (RectDAGNode X Y α) := .internal rect offL offR :: (sL ++ sR)
  have hsL_len : sL.length = bL.nodes.length := shiftRectDAGNodes_length offL bL.nodes
  have hsR_len : sR.length = bR.nodes.length := shiftRectDAGNodes_length offR bR.nodes
  have hbL_pos : 0 < bL.nodes.length := List.length_pos_of_ne_nil bL.nonempty
  have hbR_pos : 0 < bR.nodes.length := List.length_pos_of_ne_nil bR.nonempty
  { nodes := ns
    nonempty := by simp [ns]
    root_eq := rfl
    valid := fun i hi => by
      cases i with
      | zero =>
          have hl : 0 < offL ∧ offL < ns.length := by
            dsimp only [ns]
            simp only [List.length_cons, List.length_append, hsL_len, hsR_len, offL]
            omega
          have hr : 0 < offR ∧ offR < ns.length := by
            dsimp only [ns]
            simp only [List.length_cons, List.length_append, hsL_len, hsR_len, offR]
            omega
          refine ⟨hl, hr, fun x y hm => ?_⟩
          have hrectL : (ns[offL]'hl.2).rect = rectL := by
            have hget : ns[offL]'hl.2 = sL[0]'(by rw [hsL_len]; exact hbL_pos) := by
              dsimp only [ns, offL]
              rw [List.getElem_cons_succ, List.getElem_append_left (by rw [hsL_len]; exact hbL_pos)]
            rw [hget]; dsimp only [sL]
            rw [shiftRectDAGNodes_getElem offL bL.nodes 0 hbL_pos]
            cases h0 : bL.nodes[0]'hbL_pos with
            | leaf _ _ => have hreq := bL.root_eq; rw [h0] at hreq; exact hreq
            | internal _ _ _ => have hreq := bL.root_eq; rw [h0] at hreq; exact hreq
          have hrectR : (ns[offR]'hr.2).rect = rectR := by
            have hget : ns[offR]'hr.2 = sR[0]'(by rw [hsR_len]; exact hbR_pos) := by
              have hge : sL.length ≤ bL.nodes.length := by rw [hsL_len]
              dsimp only [ns, offR]
              simp only [Nat.add_comm 1 bL.nodes.length, List.getElem_cons_succ]
              rw [List.getElem_append_right hge]
              simp [hsL_len]
            rw [hget]; dsimp only [sR]
            rw [shiftRectDAGNodes_getElem offR bR.nodes 0 hbR_pos]
            cases h0 : bR.nodes[0]'hbR_pos with
            | leaf _ _ => have hreq := bR.root_eq; rw [h0] at hreq; exact hreq
            | internal _ _ _ => have hreq := bR.root_eq; rw [h0] at hreq; exact hreq
          rw [hrectL, hrectR]
          exact hsplit x y hm
      | succ j =>
          have hj : j < (sL ++ sR).length := by
            dsimp only [ns] at hi; simp only [List.length_cons] at hi; omega
          by_cases hjL : j < sL.length
          · have hjL' : j < bL.nodes.length := by rw [hsL_len] at hjL; exact hjL
            have hget : ns[j + 1]'hi = sL[j]'hjL := by
              dsimp only [ns]; rw [List.getElem_cons_succ, List.getElem_append_left hjL]
            rw [hget]; dsimp only [sL]
            rw [shiftRectDAGNodes_getElem offL bL.nodes j hjL']
            have hdv := bL.valid j hjL'
            cases hnd : bL.nodes[j]'hjL' with
            | leaf r0 o0 => rw [hnd] at hdv; exact hdv
            | internal r0 l0 r0' =>
                rw [hnd] at hdv
                obtain ⟨hl0, hr0, hcov0⟩ := hdv
                have hl1 : j + 1 < l0 + offL ∧ l0 + offL < ns.length := by
                  dsimp only [ns]; simp only [List.length_cons, List.length_append, hsL_len,
                    hsR_len, offL]; omega
                have hr1 : j + 1 < r0' + offL ∧ r0' + offL < ns.length := by
                  dsimp only [ns]; simp only [List.length_cons, List.length_append, hsL_len,
                    hsR_len, offL]; omega
                refine ⟨hl1, hr1, fun x y hm => ?_⟩
                have hc := hcov0 x y hm
                have hrect_l : (ns[l0 + offL]'hl1.2).rect = (bL.nodes[l0]'hl0.2).rect := by
                  have hgl : ns[l0 + offL]'hl1.2 = sL[l0]'(by rw [hsL_len]; exact hl0.2) := by
                    dsimp only [ns, offL]
                    rw [List.getElem_cons_succ, List.getElem_append_left (by rw [hsL_len]; exact hl0.2)]
                  rw [hgl]; dsimp only [sL]
                  rw [shiftRectDAGNodes_getElem offL bL.nodes l0 hl0.2]
                  cases bL.nodes[l0]'hl0.2 <;> rfl
                have hrect_r : (ns[r0' + offL]'hr1.2).rect = (bL.nodes[r0']'hr0.2).rect := by
                  have hgr : ns[r0' + offL]'hr1.2 = sL[r0']'(by rw [hsL_len]; exact hr0.2) := by
                    dsimp only [ns, offL]
                    rw [List.getElem_cons_succ, List.getElem_append_left (by rw [hsL_len]; exact hr0.2)]
                  rw [hgr]; dsimp only [sL]
                  rw [shiftRectDAGNodes_getElem offL bL.nodes r0' hr0.2]
                  cases bL.nodes[r0']'hr0.2 <;> rfl
                rw [hrect_l, hrect_r]
                exact hc
          · have hj_ge : sL.length ≤ j := Nat.le_of_not_lt hjL
            have hjR : j - sL.length < sR.length := by rw [List.length_append] at hj; omega
            have hjR' : j - sL.length < bR.nodes.length := by rw [hsR_len] at hjR; exact hjR
            have hget : ns[j + 1]'hi = sR[j - sL.length]'hjR := by
              dsimp only [ns]; rw [List.getElem_cons_succ, List.getElem_append_right hj_ge]
            rw [hget]; dsimp only [sR]
            rw [shiftRectDAGNodes_getElem offR bR.nodes (j - sL.length) hjR']
            have hdv := bR.valid (j - sL.length) hjR'
            cases hnd : bR.nodes[j - sL.length]'hjR' with
            | leaf r0 o0 => rw [hnd] at hdv; exact hdv
            | internal r0 l0 r0' =>
                rw [hnd] at hdv
                obtain ⟨hl0, hr0, hcov0⟩ := hdv
                have hl1 : j + 1 < l0 + offR ∧ l0 + offR < ns.length := by
                  dsimp only [ns]; simp only [List.length_cons, List.length_append, hsL_len,
                    hsR_len, offR] at hj_ge ⊢; omega
                have hr1 : j + 1 < r0' + offR ∧ r0' + offR < ns.length := by
                  dsimp only [ns]; simp only [List.length_cons, List.length_append, hsL_len,
                    hsR_len, offR] at hj_ge ⊢; omega
                refine ⟨hl1, hr1, fun x y hm => ?_⟩
                have hc := hcov0 x y hm
                have hrect_l : (ns[l0 + offR]'hl1.2).rect = (bR.nodes[l0]'hl0.2).rect := by
                  have hgl : ns[l0 + offR]'hl1.2 = sR[l0]'(by rw [hsR_len]; exact hl0.2) := by
                    dsimp only [ns, offR]
                    simp only [Nat.add_comm 1 bL.nodes.length, ← Nat.add_assoc,
                      List.getElem_cons_succ]
                    have hle_sL : sL.length ≤ l0 + bL.nodes.length := by rw [hsL_len]; omega
                    rw [List.getElem_append_right hle_sL]
                    have hsub : l0 + bL.nodes.length - sL.length = l0 := by rw [hsL_len]; omega
                    simp only [hsub]
                  rw [hgl]; dsimp only [sR]
                  rw [shiftRectDAGNodes_getElem offR bR.nodes l0 hl0.2]
                  cases bR.nodes[l0]'hl0.2 <;> rfl
                have hrect_r : (ns[r0' + offR]'hr1.2).rect = (bR.nodes[r0']'hr0.2).rect := by
                  have hgr : ns[r0' + offR]'hr1.2 = sR[r0']'(by rw [hsR_len]; exact hr0.2) := by
                    dsimp only [ns, offR]
                    simp only [Nat.add_comm 1 bL.nodes.length, ← Nat.add_assoc,
                      List.getElem_cons_succ]
                    have hle_sL : sL.length ≤ r0' + bL.nodes.length := by rw [hsL_len]; omega
                    rw [List.getElem_append_right hle_sL]
                    have hsub : r0' + bL.nodes.length - sL.length = r0' := by rw [hsL_len]; omega
                    simp only [hsub]
                  rw [hgr]; dsimp only [sR]
                  rw [shiftRectDAGNodes_getElem offR bR.nodes r0' hr0.2]
                  cases bR.nodes[r0']'hr0.2 <;> rfl
                rw [hrect_l, hrect_r]
                exact hc }

private theorem protocolDAGStep_length {X Y α : Type} {R : X → Y → α → Prop}
    (rect rectL rectR : Rect X Y)
    (bL : ProtocolDAGBuild R rectL) (bR : ProtocolDAGBuild R rectR)
    (hsplit : ∀ x y, rect.mem x y = true → rectL.mem x y = true ∨ rectR.mem x y = true) :
    (protocolDAGStep rect rectL rectR bL bR hsplit).nodes.length =
      1 + bL.nodes.length + bR.nodes.length := by
  dsimp only [protocolDAGStep]
  rw [List.length_cons, List.length_append, shiftRectDAGNodes_length, shiftRectDAGNodes_length]
  omega

private def protocolToDAGBuild {X Y α : Type} {R : X → Y → α → Prop} :
    ∀ (π : DetCommProtocol X Y α) (rect : Rect X Y),
      (∀ x y, rect.mem x y = true → R x y (π.eval x y)) →
      ProtocolDAGBuild R rect
  | .leaf a, rect, hsol =>
      { nodes := [.leaf rect a]
        nonempty := by simp
        root_eq := rfl
        valid := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact hsol }
  | .alice f l r, rect, hsol =>
      let rectL : Rect X Y := ⟨fun x => rect.A x && !f x, rect.B⟩
      let rectR : Rect X Y := ⟨fun x => rect.A x && f x, rect.B⟩
      let bL := protocolToDAGBuild l rectL fun x y hm => by
        simp only [Rect.mem_eq_true_iff, rectL, Bool.and_eq_true, Bool.not_eq_true'] at hm
        have hs := hsol x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.1.2] at hs
        exact hs
      let bR := protocolToDAGBuild r rectR fun x y hm => by
        simp only [Rect.mem_eq_true_iff, rectR, Bool.and_eq_true] at hm
        have hs := hsol x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.1.2] at hs
        exact hs
      protocolDAGStep rect rectL rectR bL bR fun x y hm => by
        simp only [Rect.mem_eq_true_iff] at hm
        cases hfx : f x
        · left; simp [Rect.mem_eq_true_iff, rectL, hm.1, hm.2, hfx]
        · right; simp [Rect.mem_eq_true_iff, rectR, hm.1, hm.2, hfx]
  | .bob g l r, rect, hsol =>
      let rectL : Rect X Y := ⟨rect.A, fun y => rect.B y && !g y⟩
      let rectR : Rect X Y := ⟨rect.A, fun y => rect.B y && g y⟩
      let bL := protocolToDAGBuild l rectL fun x y hm => by
        simp only [Rect.mem_eq_true_iff, rectL, Bool.and_eq_true, Bool.not_eq_true'] at hm
        have hs := hsol x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.2.2] at hs
        exact hs
      let bR := protocolToDAGBuild r rectR fun x y hm => by
        simp only [Rect.mem_eq_true_iff, rectR, Bool.and_eq_true] at hm
        have hs := hsol x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.2.2] at hs
        exact hs
      protocolDAGStep rect rectL rectR bL bR fun x y hm => by
        simp only [Rect.mem_eq_true_iff] at hm
        cases hgy : g y
        · left; simp [Rect.mem_eq_true_iff, rectL, hm.1, hm.2, hgy]
        · right; simp [Rect.mem_eq_true_iff, rectR, hm.1, hm.2, hgy]

private theorem protocolToDAGBuild_length {X Y α : Type} {R : X → Y → α → Prop}
    (π : DetCommProtocol X Y α) (rect : Rect X Y)
    (hsol : ∀ x y, rect.mem x y = true → R x y (π.eval x y)) :
    (protocolToDAGBuild π rect hsol).nodes.length = 2 * π.leafCount - 1 := by
  induction π generalizing rect with
  | leaf a => simp [protocolToDAGBuild, DetCommProtocol.leafCount]
  | alice f l r ihL ihR =>
      dsimp only [protocolToDAGBuild, DetCommProtocol.leafCount]
      rw [protocolDAGStep_length]
      have h1 := ihL ⟨fun x => rect.A x && !f x, rect.B⟩ fun x y hm => by
        simp only [Rect.mem_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true'] at hm
        have hs := hsol x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.1.2] at hs
        exact hs
      have h2 := ihR ⟨fun x => rect.A x && f x, rect.B⟩ fun x y hm => by
        simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm
        have hs := hsol x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.1.2] at hs
        exact hs
      have hp1 := l.leafCount_pos
      have hp2 := r.leafCount_pos
      omega
  | bob g l r ihL ihR =>
      dsimp only [protocolToDAGBuild, DetCommProtocol.leafCount]
      rw [protocolDAGStep_length]
      have h1 := ihL ⟨rect.A, fun y => rect.B y && !g y⟩ fun x y hm => by
        simp only [Rect.mem_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true'] at hm
        have hs := hsol x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.2.2] at hs
        exact hs
      have h2 := ihR ⟨rect.A, fun y => rect.B y && g y⟩ fun x y hm => by
        simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm
        have hs := hsol x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩)
        dsimp only [DetCommProtocol.eval] at hs
        rw [hm.2.2] at hs
        exact hs
      have hp1 := l.leafCount_pos
      have hp2 := r.leafCount_pos
      omega

/-- Compile any `DetCommProtocol X Y α` solving search relation `R` into a `RectDAG X Y α R`
of size `2 * π.leafCount - 1 ≤ 2 ^ (π.ccCost + 1)`. -/
def DetCommProtocol.toRectDAG {X Y α : Type} {R : X → Y → α → Prop}
    (π : DetCommProtocol X Y α) (hsol : π.SolvesRel R) : RectDAG X Y α R :=
  let b := protocolToDAGBuild π (Rect.univ X Y) fun x y _ => hsol x y
  { nodes := b.nodes
    nonempty := b.nonempty
    root_univ := fun x y => by
      rw [b.root_eq]
      simp [Rect.univ, Rect.mem]
    dag_valid := b.valid }

/-- Size bound for `DetCommProtocol.toRectDAG`: `size = 2 * π.leafCount - 1 ≤ 2 ^ (π.ccCost + 1)`. -/
theorem DetCommProtocol.toRectDAG_size_le {X Y α : Type} {R : X → Y → α → Prop}
    (π : DetCommProtocol X Y α) (hsol : π.SolvesRel R) :
    (π.toRectDAG hsol).size = 2 * π.leafCount - 1 ∧
    (π.toRectDAG hsol).size ≤ 2 ^ (π.ccCost + 1) := by
  have heq : (π.toRectDAG hsol).size = 2 * π.leafCount - 1 :=
    protocolToDAGBuild_length π (Rect.univ X Y) _
  have hlc := π.leafCount_le_two_pow_ccCost
  rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-! ## Section 3: Monochromatic Rectangle Partitions & Partition Number `χ(F)` -/

/-- A monochromatic rectangle over `X × Y` labeled with output `val : α`. -/
structure MonoRect (X Y α : Type) where
  A : X → Bool
  B : Y → Bool
  val : α

/-- Membership predicate `(x, y) ∈ r` for a monochromatic rectangle `r : MonoRect X Y α`. -/
def MonoRect.mem {X Y α : Type} (r : MonoRect X Y α) (x : X) (y : Y) : Bool :=
  r.A x && r.B y

/-- A finite **monochromatic rectangle partition** of `F : X → Y → α`, certifying exact
covering (`covers`), pairwise disjointness (`disjoint`), and `F`-monochromaticity
(`monochromatic`). -/
structure MonoRectPartition {X Y α : Type} (F : X → Y → α) where
  parts : List (MonoRect X Y α)
  covers : ∀ x y, ∃ r ∈ parts, r.mem x y = true
  disjoint : ∀ (i j : Nat) (hi : i < parts.length) (hj : j < parts.length),
    i ≠ j → ∀ x y, ¬ ((parts[i]'hi).mem x y = true ∧ (parts[j]'hj).mem x y = true)
  monochromatic : ∀ r ∈ parts, ∀ x y, r.mem x y = true → F x y = r.val

/-- Number of monochromatic rectangles in a partition `P : MonoRectPartition F`. -/
def MonoRectPartition.size {X Y α : Type} {F : X → Y → α} (P : MonoRectPartition F) : Nat :=
  P.parts.length

/-- Every monochromatic rectangle partition on nonempty domains has at least `1` rectangle. -/
theorem MonoRectPartition.one_le_size {X Y α : Type} {F : X → Y → α}
    (x₀ : X) (y₀ : Y) (P : MonoRectPartition F) : 1 ≤ P.size := by
  obtain ⟨r, hr, _⟩ := P.covers x₀ y₀
  exact List.length_pos_of_ne_nil (fun hnil => by rw [hnil] at hr; cases hr)

/-- Predicate `HasRectPartition F k`: `F` admits a monochromatic rectangle partition of size
at most `k` (`χ(F) ≤ k`). -/
def HasRectPartition {X Y α : Type} (F : X → Y → α) (k : Nat) : Prop :=
  ∃ P : MonoRectPartition F, P.size ≤ k

private theorem list_filter_len_one_unique {β : Type} (p : β → Bool) :
    ∀ (l : List β), (l.filter p).length ≤ 1 →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
        i ≠ j → ¬ (p (l[i]'hi) = true ∧ p (l[j]'hj) = true)
  | [], _, i, j, hi, _, _ => by simp at hi
  | a :: as, hlen, i, j, hi, hj, hne => by
      intro ⟨hpi, hpj⟩
      have hsub_le : (as.filter p).length ≤ 1 :=
        (List.Sublist.length_le ((List.sublist_cons_self a as).filter p)).trans hlen
      cases i with
      | zero =>
          cases j with
          | zero => exact hne rfl
          | succ j' =>
              have hpa : p a = true := hpi
              have hpj' : p (as[j']'(by simpa using hj)) = true := hpj
              have hmem : as[j']'(by simpa using hj) ∈ as.filter p :=
                List.mem_filter.mpr ⟨List.getElem_mem _, hpj'⟩
              have hpos : 0 < (as.filter p).length :=
                List.length_pos_of_ne_nil (fun hn => by rw [hn] at hmem; cases hmem)
              simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons] at hlen
              omega
      | succ i' =>
          cases j with
          | zero =>
              have hpa : p a = true := hpj
              have hpi' : p (as[i']'(by simpa using hi)) = true := hpi
              have hmem : as[i']'(by simpa using hi) ∈ as.filter p :=
                List.mem_filter.mpr ⟨List.getElem_mem _, hpi'⟩
              have hpos : 0 < (as.filter p).length :=
                List.length_pos_of_ne_nil (fun hn => by rw [hn] at hmem; cases hmem)
              simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons] at hlen
              omega
          | succ j' =>
              exact list_filter_len_one_unique p as hsub_le i' j'
                (by simpa using hi) (by simpa using hj) (by omega) ⟨hpi, hpj⟩

private theorem list_filter_len_one_exists {β : Type} (p : β → Bool) (l : List β)
    (hlen : (l.filter p).length = 1) : ∃ b ∈ l, p b = true := by
  have hne : l.filter p ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨b, (List.mem_filter.mp hb).1, (List.mem_filter.mp hb).2⟩

private def restrictMonoAlice {X Y α : Type} (f : X → Bool) (r : MonoRect X Y α) :
    MonoRect X Y α :=
  ⟨fun x => r.A x && f x, r.B, r.val⟩

private def restrictMonoBob {X Y α : Type} (g : Y → Bool) (r : MonoRect X Y α) :
    MonoRect X Y α :=
  ⟨r.A, fun y => r.B y && g y, r.val⟩

private def protocolRects {X Y α : Type} : DetCommProtocol X Y α → List (MonoRect X Y α)
  | .leaf a => [⟨fun _ => true, fun _ => true, a⟩]
  | .alice f l r =>
      (protocolRects l).map (restrictMonoAlice fun x => !f x) ++
      (protocolRects r).map (restrictMonoAlice f)
  | .bob g l r =>
      (protocolRects l).map (restrictMonoBob fun y => !g y) ++
      (protocolRects r).map (restrictMonoBob g)

private theorem protocolRects_length {X Y α : Type} :
    ∀ π : DetCommProtocol X Y α, (protocolRects π).length = π.leafCount
  | .leaf _ => rfl
  | .alice f l r => by
      dsimp only [protocolRects, DetCommProtocol.leafCount]
      rw [List.length_append, List.length_map, List.length_map,
        protocolRects_length l, protocolRects_length r]
  | .bob g l r => by
      dsimp only [protocolRects, DetCommProtocol.leafCount]
      rw [List.length_append, List.length_map, List.length_map,
        protocolRects_length l, protocolRects_length r]

private theorem list_filter_map_len {β γ : Type} (p : γ → Bool) (f : β → γ) :
    ∀ l : List β, ((l.map f).filter p).length = (l.filter (fun x => p (f x))).length
  | [] => rfl
  | b :: bs => by
      simp only [List.map_cons, List.filter_cons]
      cases p (f b) <;> simp [list_filter_map_len p f bs]

private theorem list_filter_false_len {β : Type} (p : β → Bool) (l : List β)
    (hf : ∀ b ∈ l, p b = false) : (l.filter p).length = 0 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.filter_cons, hf b List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      exact ih fun x hx => hf x (List.mem_cons_of_mem b hx)

private theorem list_filter_congr_len {β : Type} {p q : β → Bool} (l : List β)
    (h : ∀ b ∈ l, p b = q b) : (l.filter p).length = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.filter_cons, h b List.mem_cons_self]
      cases q b <;> simp [ih fun x hx => h x (List.mem_cons_of_mem b hx)]

private theorem protocolRects_filter_len {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (x : X) (y : Y),
      ((protocolRects π).filter (fun r => r.mem x y)).length = 1
  | .leaf a, x, y => by simp [protocolRects, MonoRect.mem]
  | .alice f l r, x, y => by
      dsimp only [protocolRects]
      rw [List.filter_append, List.length_append, list_filter_map_len, list_filter_map_len]
      cases hfx : f x with
      | false =>
          have hL : ((protocolRects l).filter fun rc =>
              (restrictMonoAlice (fun x => !f x) rc).mem x y).length =
              ((protocolRects l).filter fun rc => rc.mem x y).length :=
            list_filter_congr_len _ fun rc _ => by
              simp [restrictMonoAlice, MonoRect.mem, hfx]
          have hR : ((protocolRects r).filter fun rc =>
              (restrictMonoAlice f rc).mem x y).length = 0 :=
            list_filter_false_len _ _ fun rc _ => by
              simp [restrictMonoAlice, MonoRect.mem, hfx]
          rw [hL, hR, protocolRects_filter_len l x y, Nat.add_zero]
      | true =>
          have hL : ((protocolRects l).filter fun rc =>
              (restrictMonoAlice (fun x => !f x) rc).mem x y).length = 0 :=
            list_filter_false_len _ _ fun rc _ => by
              simp [restrictMonoAlice, MonoRect.mem, hfx]
          have hR : ((protocolRects r).filter fun rc =>
              (restrictMonoAlice f rc).mem x y).length =
              ((protocolRects r).filter fun rc => rc.mem x y).length :=
            list_filter_congr_len _ fun rc _ => by
              simp [restrictMonoAlice, MonoRect.mem, hfx]
          rw [hL, hR, protocolRects_filter_len r x y, Nat.zero_add]
  | .bob g l r, x, y => by
      dsimp only [protocolRects]
      rw [List.filter_append, List.length_append, list_filter_map_len, list_filter_map_len]
      cases hgy : g y with
      | false =>
          have hL : ((protocolRects l).filter fun rc =>
              (restrictMonoBob (fun y => !g y) rc).mem x y).length =
              ((protocolRects l).filter fun rc => rc.mem x y).length :=
            list_filter_congr_len _ fun rc _ => by
              simp [restrictMonoBob, MonoRect.mem, hgy]
          have hR : ((protocolRects r).filter fun rc =>
              (restrictMonoBob g rc).mem x y).length = 0 :=
            list_filter_false_len _ _ fun rc _ => by
              simp [restrictMonoBob, MonoRect.mem, hgy]
          rw [hL, hR, protocolRects_filter_len l x y, Nat.add_zero]
      | true =>
          have hL : ((protocolRects l).filter fun rc =>
              (restrictMonoBob (fun y => !g y) rc).mem x y).length = 0 :=
            list_filter_false_len _ _ fun rc _ => by
              simp [restrictMonoBob, MonoRect.mem, hgy]
          have hR : ((protocolRects r).filter fun rc =>
              (restrictMonoBob g rc).mem x y).length =
              ((protocolRects r).filter fun rc => rc.mem x y).length :=
            list_filter_congr_len _ fun rc _ => by
              simp [restrictMonoBob, MonoRect.mem, hgy]
          rw [hL, hR, protocolRects_filter_len r x y, Nat.zero_add]

private theorem protocolRects_sound {X Y α : Type} :
    ∀ (π : DetCommProtocol X Y α) (rc : MonoRect X Y α),
      rc ∈ protocolRects π → ∀ x y, rc.mem x y = true → π.eval x y = rc.val
  | .leaf a, rc, hmem, x, y, _ => by
      simp only [protocolRects, List.mem_singleton] at hmem
      subst hmem
      rfl
  | .alice f l r, rc, hmem, x, y, hrc => by
      dsimp only [protocolRects] at hmem
      rcases List.mem_append.mp hmem with hL | hR
      · obtain ⟨rc₀, hrc₀, rfl⟩ := List.mem_map.mp hL
        simp only [restrictMonoAlice, MonoRect.mem, Bool.and_eq_true, Bool.not_eq_true'] at hrc
        dsimp only [DetCommProtocol.eval]
        rw [hrc.1.2]
        exact protocolRects_sound l rc₀ hrc₀ x y (by simp [MonoRect.mem, hrc.1.1, hrc.2])
      · obtain ⟨rc₀, hrc₀, rfl⟩ := List.mem_map.mp hR
        simp only [restrictMonoAlice, MonoRect.mem, Bool.and_eq_true] at hrc
        dsimp only [DetCommProtocol.eval]
        rw [hrc.1.2]
        exact protocolRects_sound r rc₀ hrc₀ x y (by simp [MonoRect.mem, hrc.1.1, hrc.2])
  | .bob g l r, rc, hmem, x, y, hrc => by
      dsimp only [protocolRects] at hmem
      rcases List.mem_append.mp hmem with hL | hR
      · obtain ⟨rc₀, hrc₀, rfl⟩ := List.mem_map.mp hL
        simp only [restrictMonoBob, MonoRect.mem, Bool.and_eq_true, Bool.not_eq_true'] at hrc
        dsimp only [DetCommProtocol.eval]
        rw [hrc.2.2]
        exact protocolRects_sound l rc₀ hrc₀ x y (by simp [MonoRect.mem, hrc.1, hrc.2.1])
      · obtain ⟨rc₀, hrc₀, rfl⟩ := List.mem_map.mp hR
        simp only [restrictMonoBob, MonoRect.mem, Bool.and_eq_true] at hrc
        dsimp only [DetCommProtocol.eval]
        rw [hrc.2.2]
        exact protocolRects_sound r rc₀ hrc₀ x y (by simp [MonoRect.mem, hrc.1, hrc.2.1])

/-- **Protocol-to-Partition Theorem (`detComm_to_rectPartition`):**
Every deterministic communication protocol `π` computing `F : X → Y → α` induces a monochromatic
rectangle partition `MonoRectPartition F` with exactly `π.leafCount ≤ 2 ^ π.ccCost` rectangles. -/
def detComm_to_rectPartition {X Y α : Type} {F : X → Y → α}
    (π : DetCommProtocol X Y α) (hF : π.ComputesFn F) : MonoRectPartition F where
  parts := protocolRects π
  covers x y := list_filter_len_one_exists _ _ (protocolRects_filter_len π x y)
  disjoint i j hi hj hne x y :=
    list_filter_len_one_unique (fun rc => rc.mem x y) (protocolRects π)
      (by rw [protocolRects_filter_len π x y]) i j hi hj hne
  monochromatic rc hrc x y hm := by
    rw [← hF x y]
    exact protocolRects_sound π rc hrc x y hm

/-- Partition size of `detComm_to_rectPartition` equals `π.leafCount`. -/
theorem detComm_to_rectPartition_size {X Y α : Type} {F : X → Y → α}
    (π : DetCommProtocol X Y α) (hF : π.ComputesFn F) :
    (detComm_to_rectPartition π hF).size = π.leafCount :=
  protocolRects_length π

/-- **Upper Bound `χ(F) ≤ 2 ^ D^{cc}(F)`:**
Every cost-`c` deterministic protocol computing `F` gives a monochromatic rectangle partition of
size at most `2 ^ c`. -/
theorem rectPartition_le_two_pow_ccCost {X Y α : Type} {F : X → Y → α}
    (π : DetCommProtocol X Y α) (hF : π.ComputesFn F) :
    ∃ P : MonoRectPartition F, P.size ≤ 2 ^ π.ccCost :=
  ⟨detComm_to_rectPartition π hF, by
    rw [detComm_to_rectPartition_size]
    exact π.leafCount_le_two_pow_ccCost⟩

/-- **Logarithmic Partition Bound `log₂ χ(F) ≤ D^{cc}(F)`:**
Every cost-`c` protocol computing `F` gives a monochromatic rectangle partition `P` satisfying
`Nat.log 2 P.size ≤ π.ccCost`. -/
theorem log2_rectPartition_le_ccCost {X Y α : Type} {F : X → Y → α}
    (π : DetCommProtocol X Y α) (hF : π.ComputesFn F) :
    ∃ P : MonoRectPartition F, Nat.log 2 P.size ≤ π.ccCost := by
  obtain ⟨P, hP⟩ := rectPartition_le_two_pow_ccCost π hF
  refine ⟨P, ?_⟩
  by_cases h0 : P.size = 0
  · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
  · by_contra hgt
    have hlt : π.ccCost + 1 ≤ Nat.log 2 P.size := by omega
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt).trans
      (Nat.pow_log_le_self 2 (by omega))
    have h2 : 2 ^ π.ccCost < 2 ^ (π.ccCost + 1) := by
      rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ π.ccCost := Nat.pow_pos (by decide)
      omega
    omega

/-- Wrapper in terms of `HasCCCost` and `HasRectPartition`:
`HasCCCost F c → HasRectPartition F (2 ^ c)`. -/
theorem hasCCCost_implies_hasRectPartition {X Y α : Type} {F : X → Y → α} {c : Nat}
    (hcc : HasCCCost F c) : HasRectPartition F (2 ^ c) := by
  obtain ⟨π, hdep, hcomp⟩ := hcc
  obtain ⟨P, hP⟩ := rectPartition_le_two_pow_ccCost π hcomp
  exact ⟨P, Nat.le_trans hP (Nat.pow_le_pow_right (by decide) hdep)⟩

/-! ## Section 4: `n`-Fold Indexing Gadget Composition `f ∘ Ind_m^n` & Trivial Upper Bound -/

/-- Function composition with the `n`-fold `m`-pointer indexing gadget:
`(liftedFn f m) x y = f (indAssign x y)` where `indAssign x y i = y i (x i)`. -/
def liftedFn {n : Nat} {α : Type} (f : Assignment n → α) (m : Nat) :
    XDom n m → YDom n m → α :=
  fun x y => f (indAssign x y)

/-- Search-relation composition with the `n`-fold `m`-pointer indexing gadget:
`(liftedRel R m) x y a ↔ R (indAssign x y) a`. -/
def liftedRel {n : Nat} {α : Type} (R : Assignment n → α → Prop) (m : Nat) :
    XDom n m → YDom n m → α → Prop :=
  fun x y a => R (indAssign x y) a

/-- Choosing constant pointer `0` for Alice lets Bob realize any `w : Assignment n` directly
under `indAssign`. -/
theorem indAssign_const_zero {n m : Nat} (hm : 0 < m) (w : Assignment n) :
    indAssign (fun _ : Fin n => (⟨0, hm⟩ : Fin m)) (fun v _ => w v) = w := by
  funext v; rfl

private def sendBits {n m : Nat} {α : Type} (v : Fin n) :
    Nat → (Nat → DetCommProtocol (XDom n m) (YDom n m) α) → DetCommProtocol (XDom n m) (YDom n m) α
  | 0, leaf => leaf 0
  | j + 1, leaf =>
      .alice (fun x => Nat.testBit (x v).val j)
        (sendBits v j leaf)
        (sendBits v j (fun low => leaf (2 ^ j + low)))

private theorem sendBits_eval {n m : Nat} {α : Type} (v : Fin n) (x : XDom n m) (y : YDom n m) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol (XDom n m) (YDom n m) α),
      (sendBits v j leaf).eval x y = (leaf ((x v).val % 2 ^ j)).eval x y
  | 0, leaf => by simp [sendBits, DetCommProtocol.eval, Nat.mod_one]
  | j + 1, leaf => by
      dsimp only [sendBits, DetCommProtocol.eval]
      have hdiv : ((x v).val / 2 ^ j) % 2 = if Nat.testBit (x v).val j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hmod : ((x v).val / 2 ^ j) % 2 == 1 with
        | true =>
            have h1 : ((x v).val / 2 ^ j) % 2 = 1 := eq_of_beq hmod
            simp [h1]
        | false =>
            have h2 : ((x v).val / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hne : ((x v).val / 2 ^ j) % 2 ≠ 1 := fun h => by
              have : (((x v).val / 2 ^ j) % 2 == 1) = true := beq_iff_eq.mpr h
              rw [this] at hmod; cases hmod
            have h0 : ((x v).val / 2 ^ j) % 2 = 0 := by omega
            simp [h0]
      have hsplit : (x v).val % 2 ^ (j + 1) =
          (x v).val % 2 ^ j + 2 ^ j * (((x v).val / 2 ^ j) % 2) := by
        have hdm := (Nat.div_add_mod ((x v).val % 2 ^ (j + 1)) (2 ^ j)).symm
        have hmod : ((x v).val % 2 ^ (j + 1)) % 2 ^ j = (x v).val % 2 ^ j := by
          rw [Nat.pow_succ]
          exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
        have hdiv' : ((x v).val % 2 ^ (j + 1)) / 2 ^ j = ((x v).val / 2 ^ j) % 2 := by
          rw [Nat.pow_succ]
          exact Nat.mod_mul_right_div_self (x v).val (2 ^ j) 2
        rw [hdiv', hmod, Nat.add_comm (2 ^ j * ((x v).val / 2 ^ j % 2))] at hdm
        exact hdm
      by_cases htb : Nat.testBit (x v).val j = true
      · simp only [htb, ↓reduceIte]
        rw [sendBits_eval v x y j (fun low => leaf (2 ^ j + low))]
        rw [htb] at hdiv
        simp only [↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_one] at hsplit
        rw [hsplit, Nat.add_comm]
      · have htbf : Nat.testBit (x v).val j = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [sendBits_eval v x y j leaf]
        rw [htbf] at hdiv
        simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_zero] at hsplit
        rw [hsplit, Nat.add_zero]

private theorem sendBits_ccCost_le {n m : Nat} {α : Type} (v : Fin n) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol (XDom n m) (YDom n m) α) (d : Nat),
      (∀ k, (leaf k).ccCost ≤ d) →
      (sendBits v j leaf).ccCost ≤ d + j
  | 0, leaf, d, h => h 0
  | j + 1, leaf, d, h => by
      dsimp only [sendBits, DetCommProtocol.ccCost]
      have hL := sendBits_ccCost_le v j leaf d h
      have hR := sendBits_ccCost_le v j (fun low => leaf (2 ^ j + low)) d fun k => h (2 ^ j + k)
      omega

/-- Lift a single query on coordinate `v : Fin n` with continuation `cont : Bool → ...` through
`Index_m`: Alice transmits `(x v).val` in `Nat.clog 2 m` bits and Bob returns `y v (x v)` in `1` bit. -/
def queryIndexProtocol {n : Nat} {α : Type} (m : Nat) (_hm : 0 < m) (v : Fin n)
    (cont : Bool → DetCommProtocol (XDom n m) (YDom n m) α) :
    DetCommProtocol (XDom n m) (YDom n m) α :=
  sendBits v (Nat.clog 2 m) fun aVal =>
    .bob (fun y => if h : aVal < m then y v ⟨aVal, h⟩ else false) (cont false) (cont true)

/-- Semantics of `queryIndexProtocol`: evaluates `cont (y v (x v))` on `(x, y)`. -/
theorem queryIndexProtocol_eval {n : Nat} {α : Type} (m : Nat) (hm : 0 < m) (v : Fin n)
    (cont : Bool → DetCommProtocol (XDom n m) (YDom n m) α)
    (x : XDom n m) (y : YDom n m) :
    (queryIndexProtocol m hm v cont).eval x y = (cont (y v (x v))).eval x y := by
  dsimp only [queryIndexProtocol]
  rw [sendBits_eval]
  have hlt : (x v).val < 2 ^ Nat.clog 2 m :=
    Nat.lt_of_lt_of_le (x v).isLt (Nat.le_pow_clog (by decide) m)
  rw [Nat.mod_eq_of_lt hlt]
  dsimp only [DetCommProtocol.eval]
  simp only [(x v).isLt, ↓reduceDIte]
  cases y v (x v) <;> rfl

/-- Communication cost of `queryIndexProtocol`: at most `d + (Nat.clog 2 m + 1)` when both
continuations have cost `≤ d`. -/
theorem queryIndexProtocol_ccCost_le {n : Nat} {α : Type} (m : Nat) (hm : 0 < m) (v : Fin n)
    (cont : Bool → DetCommProtocol (XDom n m) (YDom n m) α) (d : Nat)
    (hcont : ∀ b, (cont b).ccCost ≤ d) :
    (queryIndexProtocol m hm v cont).ccCost ≤ d + (Nat.clog 2 m + 1) := by
  dsimp only [queryIndexProtocol]
  have hleaf : ∀ k, (DetCommProtocol.bob
      (fun y : YDom n m => if h : k < m then y v ⟨k, h⟩ else false)
      (cont false) (cont true)).ccCost ≤ d + 1 :=
    fun _ => Nat.succ_le_succ (max_le (hcont false) (hcont true))
  have hsb := sendBits_ccCost_le v (Nat.clog 2 m) _ (d + 1) hleaf
  omega

/-- Compile any query decision tree `t : QueryDT n α` into a deterministic communication protocol
`liftQueryDT m hm t` computing `fun x y => t.eval (indAssign x y)`. -/
def liftQueryDT {n : Nat} {α : Type} (m : Nat) (hm : 0 < m) :
    QueryDT n α → DetCommProtocol (XDom n m) (YDom n m) α
  | .leaf out => .leaf out
  | .branch v k => queryIndexProtocol m hm v fun b => liftQueryDT m hm (k b)

/-- Semantics of `liftQueryDT`: `(liftQueryDT m hm t).eval x y = t.eval (indAssign x y)`. -/
theorem liftQueryDT_eval {n : Nat} {α : Type} (m : Nat) (hm : 0 < m) :
    ∀ (t : QueryDT n α) (x : XDom n m) (y : YDom n m),
      (liftQueryDT m hm t).eval x y = t.eval (indAssign x y)
  | .leaf out, _, _ => rfl
  | .branch v k, x, y => by
      dsimp only [liftQueryDT]
      rw [queryIndexProtocol_eval, liftQueryDT_eval m hm (k (y v (x v))) x y]
      rfl

private theorem clog_two_le_log_two_succ (m : Nat) (_hm : 0 < m) :
    Nat.clog 2 m ≤ Nat.log 2 m + 1 := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt hlt)

/-- Exact communication cost bound for `liftQueryDT`:
`(liftQueryDT m hm t).ccCost ≤ dtDepth t * (Nat.clog 2 m + 1)`. -/
theorem liftQueryDT_ccCost_le_clog {n : Nat} {α : Type} (m : Nat) (hm : 0 < m) :
    ∀ (t : QueryDT n α), (liftQueryDT m hm t).ccCost ≤ dtDepth t * (Nat.clog 2 m + 1)
  | .leaf _ => Nat.zero_le _
  | .branch v k => by
      dsimp only [liftQueryDT, dtDepth]
      have hF := liftQueryDT_ccCost_le_clog m hm (k false)
      have hT := liftQueryDT_ccCost_le_clog m hm (k true)
      have hmax : ∀ b, (liftQueryDT m hm (k b)).ccCost ≤
          max (dtDepth (k false)) (dtDepth (k true)) * (Nat.clog 2 m + 1) := by
        intro b
        cases b
        · exact Nat.le_trans hF (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
        · exact Nat.le_trans hT (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
      have hq := queryIndexProtocol_ccCost_le m hm v (fun b => liftQueryDT m hm (k b))
        (max (dtDepth (k false)) (dtDepth (k true)) * (Nat.clog 2 m + 1)) hmax
      rwa [Nat.succ_mul]

/-- Communication cost bound for `liftQueryDT` in terms of `Nat.log 2 m + 2`:
`(liftQueryDT m hm t).ccCost ≤ dtDepth t * (Nat.log 2 m + 2)`. -/
theorem liftQueryDT_ccCost_le {n : Nat} {α : Type} (m : Nat) (hm : 0 < m) (t : QueryDT n α) :
    (liftQueryDT m hm t).ccCost ≤ dtDepth t * (Nat.log 2 m + 2) :=
  Nat.le_trans (liftQueryDT_ccCost_le_clog m hm t)
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (clog_two_le_log_two_succ m hm)))

/-- **Trivial Query-to-Communication Upper Bound (Functions):**
`HasDTDepth f d → HasCCCost (liftedFn f m) (d * (Nat.log 2 m + 2))` for every `0 < m`. -/
theorem gpw_trivial_cc_upper_bound_fn {n m d : Nat} {α : Type} (hm : 0 < m)
    {f : Assignment n → α} (hdt : HasDTDepth f d) :
    HasCCCost (liftedFn f m) (d * (Nat.log 2 m + 2)) := by
  obtain ⟨t, hdep, hcomp⟩ := hdt
  refine ⟨liftQueryDT m hm t, ?_, fun x y => ?_⟩
  · exact Nat.le_trans (liftQueryDT_ccCost_le m hm t) (Nat.mul_le_mul_right _ hdep)
  · rw [liftQueryDT_eval, hcomp (indAssign x y)]
    rfl

/-- **Trivial Query-to-Communication Upper Bound (Search Relations):**
`HasRelDTDepth R d → HasRelCCCost (liftedRel R m) (d * (Nat.log 2 m + 2))` for every `0 < m`. -/
theorem gpw_trivial_cc_upper_bound_rel {n m d : Nat} {α : Type} (hm : 0 < m)
    {R : Assignment n → α → Prop} (hdt : HasRelDTDepth R d) :
    HasRelCCCost (liftedRel R m) (d * (Nat.log 2 m + 2)) := by
  obtain ⟨t, hdep, hsol⟩ := hdt
  refine ⟨liftQueryDT m hm t, ?_, fun x y => ?_⟩
  · exact Nat.le_trans (liftQueryDT_ccCost_le m hm t) (Nat.mul_le_mul_right _ hdep)
  · rw [liftQueryDT_eval]
    exact hsol (indAssign x y)

/-! ## Section 5: Disjoint Subcube Partitions & Lifting to Rectangle Partitions -/

/-- A combinatorial subcube of `{0, 1}^n` fixing a duplicate-free coordinate list `fixed` to
`assign`, labeled with output value `val : α`. -/
structure Subcube (n : Nat) (α : Type) where
  fixed : List (Fin n)
  fixed_nodup : fixed.Nodup
  assign : Fin n → Bool
  val : α

/-- Membership predicate `c.mem z` testing whether `z : Assignment n` lies in subcube `c`. -/
def Subcube.mem {n : Nat} {α : Type} (c : Subcube n α) (z : Assignment n) : Bool :=
  c.fixed.all fun v => z v == c.assign v

/-- A finite **disjoint subcube partition** of `f : Assignment n → α` (certifying unambiguous
certificate complexity `UC(f)`): every input `z` belongs to a unique subcube in `cubes`, on each
of which `f` is constant equal to `c.val`. -/
structure SubcubePartition {n : Nat} {α : Type} (f : Assignment n → α) where
  cubes : List (Subcube n α)
  unique : ∀ z : Assignment n, (cubes.filter fun c => c.mem z).length = 1
  monochromatic : ∀ c ∈ cubes, ∀ z : Assignment n, c.mem z = true → f z = c.val

/-- Number of subcubes in a `SubcubePartition f`. -/
def SubcubePartition.size {n : Nat} {α : Type} {f : Assignment n → α}
    (P : SubcubePartition f) : Nat :=
  P.cubes.length

private theorem list_all_congr {β : Type} (l : List β) (p q : β → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih fun x hx => h x (List.mem_cons_of_mem a hx)]

private theorem mem_allAssignments_aux : ∀ {n : Nat} (x : Assignment n), x ∈ allAssignments n
  | 0, x => by
      have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hx]; exact List.mem_cons_self
  | n + 1, x => by
      dsimp only [allAssignments]
      let f : Assignment n := fun j => x j.succ
      have hf : f ∈ allAssignments n := mem_allAssignments_aux f
      have hre : x = fun i => Fin.cases (x 0) f i := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      cases hx0 : x 0 with
      | false =>
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩
      | true =>
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩

private theorem allAssignments_length_aux : ∀ n : Nat, (allAssignments n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      dsimp only [allAssignments]
      rw [List.length_append, List.length_map, List.length_map,
        allAssignments_length_aux n, Nat.pow_succ, Nat.mul_two]

private theorem allAssignments_nodup_aux : ∀ n : Nat, (allAssignments n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
      dsimp only [allAssignments]
      have ih := allAssignments_nodup_aux n
      let g : Bool → Assignment n → Assignment (n + 1) := fun b f i => Fin.cases b f i
      have hinj : ∀ b : Bool, Function.Injective (g b) := by
        intro b f₁ f₂ hEq
        funext j
        have := congrFun hEq j.succ
        simpa [g] using this
      rw [List.nodup_append]
      refine ⟨ih.map (hinj false), ih.map (hinj true), fun x hx y hy hxy => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      have h0 := congrFun hxy 0
      simp at h0

private theorem listFilterInvolutionHalf {β : Type} [DecidableEq β]
    (L : List β) (hnd : L.Nodup) (f : β → β) (q : β → Bool)
    (hinv : ∀ x ∈ L, f (f x) = x) (hmem : ∀ x ∈ L, f x ∈ L)
    (hflip : ∀ x ∈ L, q (f x) = !q x) :
    2 * (L.filter q).length = L.length := by
  let L1 := L.filter q
  let L0 := L.filter fun x => !q x
  have hsum : L1.length + L0.length = L.length := by
    dsimp only [L1, L0]
    clear hnd hinv hmem hflip
    induction L with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases q x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
  have hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := fun x hx y hy hEq => by
    rw [← hinv x hx, ← hinv y hy, hEq]
  have hmap_nd : ∀ (S : List β), S.Nodup → (∀ x ∈ S, x ∈ L) → (S.map f).Nodup := by
    intro S hSnd hSL
    induction S with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hSnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hxs_nd (fun y hy => hSL y (List.mem_cons_of_mem x hy))⟩
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
        have hxy := hinj y (hSL y (List.mem_cons_of_mem x hy)) x (hSL x List.mem_cons_self) hfy
        subst hxy; exact hx_not hy
  have h10 : L1.length ≤ L0.length := by
    have hnd1 := hmap_nd L1 (hnd.filter q) (fun x hx => (List.mem_filter.mp hx).1)
    have hsub : ∀ y ∈ L1.map f, y ∈ L0 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hxL, hqx⟩ := List.mem_filter.mp hx
      exact List.mem_filter.mpr ⟨hmem x hxL, by rw [hflip x hxL, hqx]; rfl⟩
    have := list_nodup_len_le_of_sub (L1.map f) L0 hnd1 hsub
    rwa [List.length_map] at this
  have h01 : L0.length ≤ L1.length := by
    have hnd0 := hmap_nd L0 (hnd.filter _) (fun x hx => (List.mem_filter.mp hx).1)
    have hsub : ∀ y ∈ L0.map f, y ∈ L1 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hxL, hqx⟩ := List.mem_filter.mp hx
      have hqf : q x = false := by cases h : q x <;> simp [h] at hqx ⊢
      exact List.mem_filter.mpr ⟨hmem x hxL, by rw [hflip x hxL, hqf]; rfl⟩
    have := list_nodup_len_le_of_sub (L0.map f) L1 hnd0 hsub
    rwa [List.length_map] at this
  change 2 * L1.length = L.length
  omega

private theorem count_subcube_assignments {n : Nat} {α : Type} (c : Subcube n α) :
    ((allAssignments n).filter fun z => c.mem z).length * 2 ^ c.fixed.length = 2 ^ n := by
  have hgen : ∀ (K : List (Fin n)) (assign : Fin n → Bool), K.Nodup →
      ((allAssignments n).filter fun z => K.all fun v => z v == assign v).length * 2 ^ K.length =
        2 ^ n := by
    intro K assign hKnd
    induction K with
    | nil =>
        simp only [List.all_nil, List.filter_true, List.length_nil, Nat.pow_zero, Nat.mul_one,
          allAssignments_length_aux]
    | cons v vs ih =>
        obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hKnd
        let L := (allAssignments n).filter fun z => vs.all fun u => z u == assign u
        have hLnd : L.Nodup := (allAssignments_nodup_aux n).filter _
        let flipAt : Assignment n → Assignment n := fun z u => if u = v then !z u else z u
        have hinv : ∀ z ∈ L, flipAt (flipAt z) = z := by
          intro z _
          funext u
          dsimp only [flipAt]
          split <;> simp
        have hmem : ∀ z ∈ L, flipAt z ∈ L := by
          intro z hz
          have hvs := List.all_eq_true.mp (List.mem_filter.mp hz).2
          refine List.mem_filter.mpr ⟨mem_allAssignments_aux _, List.all_eq_true.mpr fun u hu => ?_⟩
          have hne : u ≠ v := fun h => hv_not (h ▸ hu)
          dsimp only [flipAt]
          simp only [hne, ↓reduceIte]
          exact hvs u hu
        let q : Assignment n → Bool := fun z => z v == assign v
        have hflip : ∀ z ∈ L, q (flipAt z) = !q z := by
          intro z _
          dsimp only [q, flipAt]
          simp only [↓reduceIte]
          cases z v <;> cases assign v <;> rfl
        have hhalf := listFilterInvolutionHalf L hLnd flipAt q hinv hmem hflip
        have hfilt_eq : ((allAssignments n).filter fun z => (v :: vs).all fun u => z u == assign u) =
            L.filter q := by
          dsimp only [L, q]
          rw [List.filter_filter]
          simp only [List.all_cons]
        rw [hfilt_eq, List.length_cons, Nat.pow_succ]
        calc (L.filter q).length * (2 ^ vs.length * 2)
            = (2 * (L.filter q).length) * 2 ^ vs.length := by ac_rfl
          _ = L.length * 2 ^ vs.length := by rw [hhalf]
          _ = 2 ^ n := ih hvs_nd
  exact hgen c.fixed c.assign c.fixed_nodup

private theorem sum_filter_subcubes_eq {n : Nat} {α : Type}
    (cubes : List (Subcube n α)) :
    ∀ (zs : List (Assignment n)),
      (∀ z ∈ zs, (cubes.filter fun c => c.mem z).length = 1) →
      (cubes.map fun c => (zs.filter fun z => c.mem z).length).sum = zs.length
  | [], _ => by
      simp only [List.filter_nil, List.length_nil]
      induction cubes with
      | nil => rfl
      | cons _ _ ih => simp [ih]
  | z :: zs, hz => by
      have hz0 := hz z List.mem_cons_self
      have hzs := sum_filter_subcubes_eq cubes zs fun z' hz' => hz z' (List.mem_cons_of_mem z hz')
      have hstep : (cubes.map fun c => ((z :: zs).filter fun z' => c.mem z').length).sum =
          (cubes.map fun c => if c.mem z then 1 else 0).sum +
          (cubes.map fun c => (zs.filter fun z' => c.mem z').length).sum := by
        clear hz hz0 hzs
        induction cubes with
        | nil => simp
        | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons] at ih ⊢
            cases c.mem z <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      have hones : (cubes.map fun c => if c.mem z then 1 else 0).sum =
          (cubes.filter fun c => c.mem z).length := by
        clear hz hz0 hzs hstep
        induction cubes with
        | nil => simp
        | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            cases c.mem z <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      rw [hstep, hones, hz0, hzs, List.length_cons]
      omega

private theorem sum_map_const_mul_le {β : Type} (l : List β) (g : β → Nat) (c bound : Nat)
    (h : ∀ x ∈ l, bound ≤ g x * c) : l.length * bound ≤ (l.map g).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h x List.mem_cons_self
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      omega

/-- **Exact Upper Bound on Disjoint Subcube Partition Size:**
Any `SubcubePartition f` whose subcubes each fix at most `u` variables has at most `2 ^ u`
subcubes (`P.size ≤ 2 ^ u`). -/
theorem subcubePartition_size_le_two_pow {n u : Nat} {α : Type} {f : Assignment n → α}
    (P : SubcubePartition f) (hu : ∀ c ∈ P.cubes, c.fixed.length ≤ u) :
    P.size ≤ 2 ^ u := by
  have hsum := sum_filter_subcubes_eq P.cubes (allAssignments n) fun z _ => P.unique z
  have hterm : ∀ c ∈ P.cubes,
      2 ^ n ≤ ((allAssignments n).filter fun z => c.mem z).length * 2 ^ u := by
    intro c hc
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (hu c hc)
    have heq := count_subcube_assignments c
    exact Nat.le_trans (heq ▸ Nat.le_refl _) (Nat.mul_le_mul_left _ hpow)
  have hagg := sum_map_const_mul_le P.cubes
    (fun c => ((allAssignments n).filter fun z => c.mem z).length) (2 ^ u) (2 ^ n) hterm
  rw [hsum, allAssignments_length_aux, Nat.mul_comm (2 ^ n) (2 ^ u)] at hagg
  exact Nat.le_of_mul_le_mul_right hagg (Nat.pow_pos (by decide))

private theorem allXOn_filter_unique {n m : Nat} (hm : 0 < m) (x : XDom n m) :
    ∀ (I : List (Fin n)), I.Nodup →
      ((allXOn hm I).filter fun αx => I.all fun v => x v == αx v).length = 1
  | [], _ => by simp [allXOn]
  | v :: vs, hnd => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [allXOn]
      have hflat : ∀ (as : List (Fin m)), as.Nodup →
          ((as.flatMap fun a => (allXOn hm vs).map fun α => fun w => if w = v then a else α w).filter
            fun αx => (v :: vs).all fun u => x u == αx u).length =
            if x v ∈ as then 1 else 0 := by
        intro as has_nd
        induction as with
        | nil => simp
        | cons a rest ih =>
            obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp has_nd
            rw [List.flatMap_cons, List.filter_append, List.length_append, ih hrest_nd,
              list_filter_map_len]
            by_cases hax : a = x v
            · subst hax
              have hnot_in : x v ∉ rest := ha_not
              simp only [List.mem_cons_self, hnot_in, ↓reduceIte, Nat.add_zero]
              have hcongr := list_filter_congr_len (allXOn hm vs) (p := fun α =>
                  (v :: vs).all fun u => x u == if u = v then x v else α u)
                  (q := fun α => vs.all fun u => x u == α u) fun α _ => by
                simp only [List.all_cons, ↓reduceIte, beq_self_eq_true, Bool.true_and]
                apply list_all_congr
                intro u hu
                have hne : u ≠ v := fun h => hv_not (h ▸ hu)
                simp [hne]
              rw [hcongr, allXOn_filter_unique hm x vs hvs_nd]
            · have hfalse : ((allXOn hm vs).filter fun α =>
                  (v :: vs).all fun u => x u == if u = v then a else α u).length = 0 :=
                list_filter_false_len _ _ fun α _ => by
                  simp only [List.all_cons, ↓reduceIte, Bool.and_eq_false_iff]
                  left
                  exact beq_false_of_ne (Ne.symm hax)
              have hmem_iff : (x v ∈ a :: rest) ↔ (x v ∈ rest) := by
                simp [List.mem_cons, Ne.symm hax]
              rw [hfalse, Nat.zero_add]
              by_cases hxr : x v ∈ rest
              · simp [hmem_iff.mpr hxr, hxr]
              · have hxnr : x v ∉ a :: rest := fun h => hxr (hmem_iff.mp h)
                simp [hxr, hxnr]
      have hfin := hflat (List.finRange m) (List.nodup_finRange m)
      simpa [List.mem_finRange] using hfin

private def liftSubcube {n m : Nat} {α : Type} (hm : 0 < m) (c : Subcube n α) :
    List (MonoRect (XDom n m) (YDom n m) α) :=
  (allXOn hm c.fixed).map fun αx =>
    { A := fun x => c.fixed.all fun v => x v == αx v
      B := fun y => c.fixed.all fun v => y v (αx v) == c.assign v
      val := c.val }

private theorem liftSubcube_mem_iff {n m : Nat} {α : Type} (_hm : 0 < m)
    (c : Subcube n α) (x : XDom n m) (y : YDom n m) (αx : XDom n m) :
    ({ A := fun x => c.fixed.all fun v => x v == αx v,
       B := fun y => c.fixed.all fun v => y v (αx v) == c.assign v,
       val := c.val } : MonoRect (XDom n m) (YDom n m) α).mem x y =
      ((c.fixed.all fun v => x v == αx v) && c.mem (indAssign x y)) := by
  dsimp only [MonoRect.mem, Subcube.mem, indAssign, indexGadget]
  cases hx : c.fixed.all fun v => x v == αx v with
  | false => simp
  | true =>
      simp only [Bool.true_and]
      have hag := List.all_eq_true.mp hx
      apply list_all_congr
      intro v hv
      rw [eq_of_beq (hag v hv)]

private theorem liftSubcube_filter_len {n m : Nat} {α : Type} (hm : 0 < m)
    (c : Subcube n α) (x : XDom n m) (y : YDom n m) :
    ((liftSubcube hm c).filter fun rc => rc.mem x y).length =
      if c.mem (indAssign x y) then 1 else 0 := by
  dsimp only [liftSubcube]
  rw [list_filter_map_len]
  have hcongr := list_filter_congr_len (allXOn hm c.fixed)
    (q := fun αx => (c.fixed.all fun v => x v == αx v) && c.mem (indAssign x y))
    fun αx _ => liftSubcube_mem_iff hm c x y αx
  rw [hcongr]
  cases hc : c.mem (indAssign x y) with
  | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact list_filter_false_len _ _ fun _ _ => rfl
  | true =>
      simp only [Bool.and_true, ↓reduceIte]
      exact allXOn_filter_unique hm x c.fixed c.fixed_nodup

private theorem flatMap_filter_length_sum {β γ : Type} (l : List β) (f : β → List γ)
    (p : γ → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun b => ((f b).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih]

private theorem sum_map_ite_one_eq_filter_len {β : Type} (l : List β) (p : β → Bool) :
    (l.map fun b => if p b then 1 else 0).sum = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p b <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem flatMap_length_le_mul_of_all {β γ : Type} (l : List β) (f : β → List γ) (c : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := h x List.mem_cons_self
      have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
      omega

/-- **Unambiguous Subcube Cover Lifting (`subcubePartition_lift_rectPartition`):**
Any disjoint subcube partition `P : SubcubePartition f` whose subcubes each fix at most `u`
variables lifts along `Ind_m^n` (`0 < m`) to a monochromatic rectangle partition `R` of
`liftedFn f m` of size at most `P.size * m ^ u ≤ (2 * m) ^ u`. -/
def subcubePartition_lift_rectPartition {n m : Nat} {α : Type} (hm : 0 < m)
    {f : Assignment n → α} (P : SubcubePartition f) :
    MonoRectPartition (liftedFn f m) where
  parts := P.cubes.flatMap (liftSubcube hm)
  covers x y := by
    have hlen : ((P.cubes.flatMap (liftSubcube hm)).filter fun rc => rc.mem x y).length = 1 := by
      rw [flatMap_filter_length_sum]
      have hcongr : (P.cubes.map fun c => ((liftSubcube hm c).filter fun rc => rc.mem x y).length) =
          P.cubes.map fun c => if c.mem (indAssign x y) then 1 else 0 := by
        apply List.map_congr_left
        intro c _
        exact liftSubcube_filter_len hm c x y
      rw [hcongr, sum_map_ite_one_eq_filter_len]
      exact P.unique (indAssign x y)
    exact list_filter_len_one_exists _ _ hlen
  disjoint i j hi hj hne x y := by
    have hlen : ((P.cubes.flatMap (liftSubcube hm)).filter fun rc => rc.mem x y).length = 1 := by
      rw [flatMap_filter_length_sum]
      have hcongr : (P.cubes.map fun c => ((liftSubcube hm c).filter fun rc => rc.mem x y).length) =
          P.cubes.map fun c => if c.mem (indAssign x y) then 1 else 0 := by
        apply List.map_congr_left
        intro c _
        exact liftSubcube_filter_len hm c x y
      rw [hcongr, sum_map_ite_one_eq_filter_len]
      exact P.unique (indAssign x y)
    exact list_filter_len_one_unique (fun rc => rc.mem x y) _ (by omega) i j hi hj hne
  monochromatic rc hrc x y hmem := by
    obtain ⟨c, hc, hrc_in⟩ := List.mem_flatMap.mp hrc
    dsimp only [liftSubcube] at hrc_in
    obtain ⟨αx, _, rfl⟩ := List.mem_map.mp hrc_in
    rw [liftSubcube_mem_iff hm] at hmem
    have hcmem : c.mem (indAssign x y) = true := (Bool.and_eq_true_iff.mp hmem).2
    exact P.monochromatic c hc (indAssign x y) hcmem

/-- Size upper bound for `subcubePartition_lift_rectPartition`:
`(subcubePartition_lift_rectPartition hm P).size ≤ P.size * m ^ u` and `≤ (2 * m) ^ u`. -/
theorem subcubePartition_lift_rectPartition_size_le {n m u : Nat} {α : Type} (hm : 0 < m)
    {f : Assignment n → α} (P : SubcubePartition f)
    (hu : ∀ c ∈ P.cubes, c.fixed.length ≤ u) :
    (subcubePartition_lift_rectPartition hm P).size ≤ P.size * m ^ u ∧
    (subcubePartition_lift_rectPartition hm P).size ≤ (2 * m) ^ u := by
  have h1 : (subcubePartition_lift_rectPartition hm P).size ≤ P.size * m ^ u := by
    dsimp only [MonoRectPartition.size, subcubePartition_lift_rectPartition, SubcubePartition.size]
    apply flatMap_length_le_mul_of_all
    intro c hc
    dsimp only [liftSubcube]
    rw [List.length_map]
    exact Nat.le_trans (allXOn_length_le hm c.fixed) (Nat.pow_le_pow_right hm (hu c hc))
  have h2 : P.size * m ^ u ≤ (2 * m) ^ u := by
    have hP := subcubePartition_size_le_two_pow P hu
    calc P.size * m ^ u ≤ 2 ^ u * m ^ u := Nat.mul_le_mul_right _ hP
      _ = (2 * m) ^ u := (Nat.mul_pow 2 m u).symm
  exact ⟨h1, Nat.le_trans h1 h2⟩

end PNP.DeterministicQueryLiftingCore
