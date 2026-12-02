/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekCommInterpolationCore

/-!
# Communication Interpolation for Resolution and Bounded-Coefficient Cutting Planes

This module instantiates the communication-protocol framework of
`PNP.KrajicekCommInterpolationCore` for concrete proof systems, following J. Krajíček,
*Interpolation Theorems, Lower Bounds for Proof Systems, and Independence Results for Bounded
Arithmetic*, J. Symbolic Logic 62(2):457–486, 1997.

## Resolution (Sections 1–3)

Fix a split CNF `S : SplitCNF nA nB nZ` (`A(x, z) ∧ B(y, z)`). Alice holds `(x, z_A)` satisfying
`A` and Bob holds `(y, z_B)` satisfying `B`. The protocol walks a refutation from the empty
clause towards the axioms while keeping the current clause `C` *falsified on both sides*:
- Alice's side (`AFalse`): every `x`-literal of `C` is false under `x`, and every `z`-literal of
  `C` that is relevant to Alice is false under `z_A` (in the monotone case only positive
  `z`-literals are relevant to Alice, in the general case all of them),
- Bob's side (`BFalse`): every `y`-literal and every `z`-literal of `C` is false under `(y, z_B)`.

At a resolution step on `x_v` Alice announces `x_v`, on `y_v` Bob announces `y_v`, and on a shared
`z_v` both announce their values; they move to the premise whose pivot literal is false, or stop
with the coordinate `v` when their values disagree (`monoGadget`, `genGadget`). An axiom reached
on the walk would be falsified by a satisfying assignment, so axioms are never reached
(`axLeaf_ok`). Each refutation step becomes one protocol node with at most `2` bits of
communication:
- `krajicek_dagRes_comm_interp`: a `DAGResProof` with `S` steps yields a certified `2`-bit DAG
  protocol with `S` nodes and total cost `≤ 2 * S` (monotone game, `z` positive in `A`), hence a
  monotone interpolating circuit with `≤ 2 * S` gates;
- `krajicek_dagRes_comm_interp_general`: for arbitrary split CNFs, a protocol for the general
  game on doubled literals and a De Morgan interpolant with `≤ 3 * S` gates;
- `krajicek_treeRes_comm_interp`: a tree-like refutation of size `S` and height `h` yields a tree
  protocol with `≤ S` leaves and depth `≤ 2 * h`, hence a monotone interpolating *formula* with
  at most `S` leaves and depth at most `2 * h`.

## Bounded-coefficient Cutting Planes (Sections 4–7)

For Cutting Planes refutations whose coefficients are bounded by `M` (`CP*`), every proof line
`ℓ : a·x + b·y + c·z ≥ r` is split into Alice's partial sum `a·x` (`aliceVal`) and Bob's
partial sum `b·y + c·z` (`bobVal`). Protocol states are pairs `(ℓ, t)` with feasible rectangle
"`a·x ≤ t`" × "`b·y + c·z_B + t < r`". At an addition step Alice announces her partial sum for
the first premise (a value in `[-R, R]`, `R = (nA + nB + nZ) * M`, sent in binary with
`log₂ (2 * R + 1) + 1` bits, `sendBits`) and Bob answers one bit; scaling and division need no
communication. At an `A`-clause axiom the remaining task is a monotone threshold search over
the shared coordinates, carried out by `2`-bit search nodes (`hTree`). The node layout
(`blockSize`, `encM`, `encH`, `decodeNode`) places each step's search nodes before its main
nodes, so every jump targets a smaller index. `krajicek_cpStar_comm_interp` proves that a `CP*`
refutation with `S` lines and coefficient bound `M` yields a certified DAG protocol whose nodes
use `O(log (n * M))` bits, and hence a monotone interpolating circuit with at most
`S * (nZ * R + 2 * R + 1) * (4 * (2 * R + 1))` gates: polynomial in `S`, the number of
variables, and `M`. This recovers Krajíček's 1997 feasible interpolation theorem for `CP*` with Boolean monotone
circuits (unbounded coefficients require Pudlák's monotone real circuits instead).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.KrajicekResAndCPCommInterp

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.KrajicekCommInterpolationCore

variable {nA nB nZ : Nat}

/-! ## Section 1: Falsification Invariants for Clauses -/

/-- Literals whose falsity is tracked on Alice's side: `x`-literals, plus `z`-literals that are
positive (monotone game, `mono = true`) or arbitrary (general game, `mono = false`). -/
def aRel (mono : Bool) (l : Lit (nA + nB + nZ)) : Bool :=
  isVarX nA nB nZ l.var || (isVarZ nA nB nZ l.var && (l.sign || !mono))

/-- Literals whose falsity is tracked on Bob's side: `y`-literals and `z`-literals. -/
def bRel (l : Lit (nA + nB + nZ)) : Bool :=
  isVarY nA nB nZ l.var || isVarZ nA nB nZ l.var

/-- Alice's falsification invariant for clause `c` under her input `(x, z_A)`. -/
def AFalse (mono : Bool) (c : Clause (nA + nB + nZ)) (a : AliceInput nA nZ) : Prop :=
  ∀ l ∈ c, aRel mono l = true → l.eval (splitAssign a.1 (fun _ => false) a.2) = false

/-- Bob's falsification invariant for clause `c` under his input `(y, z_B)`. -/
def BFalse (c : Clause (nA + nB + nZ)) (b : BobInput nB nZ) : Prop :=
  ∀ l ∈ c, bRel l = true → l.eval (splitAssign (fun _ => false) b.1 b.2) = false

/-- Alice's side of the feasible rectangle attached to clause `c`. -/
def ResX (S : SplitCNF nA nB nZ) (mono : Bool) (c : Clause (nA + nB + nZ)) :
    AliceInput nA nZ → Prop :=
  fun a => InterpGameU S a ∧ AFalse mono c a

/-- Bob's side of the feasible rectangle attached to clause `c`. -/
def ResY (S : SplitCNF nA nB nZ) (c : Clause (nA + nB + nZ)) : BobInput nB nZ → Prop :=
  fun b => InterpGameV S b ∧ BFalse c b

/-- Every variable lies in exactly one block: not `x` and not `y` means `z`. -/
theorem isVarZ_of_not {v : Fin (nA + nB + nZ)} (hx : isVarX nA nB nZ v = false)
    (hy : isVarY nA nB nZ v = false) : isVarZ nA nB nZ v = true := by
  simp only [isVarX, isVarY, isVarZ, decide_eq_false_iff_not, decide_eq_true_eq,
    Bool.and_eq_false_iff] at hx hy ⊢
  omega

/-- The rectangle of the empty clause is the full input rectangle. -/
theorem resX_nil (S : SplitCNF nA nB nZ) (mono : Bool) (a : AliceInput nA nZ)
    (ha : InterpGameU S a) : ResX S mono [] a :=
  ⟨ha, fun _ h => absurd h List.not_mem_nil⟩

/-- The rectangle of the empty clause is the full input rectangle (Bob's side). -/
theorem resY_nil (S : SplitCNF nA nB nZ) (b : BobInput nB nZ) (hb : InterpGameV S b) :
    ResY S [] b :=
  ⟨hb, fun _ h => absurd h List.not_mem_nil⟩

/-- Rectangles grow when the clause shrinks (Alice's side). -/
theorem resX_of_subset {S : SplitCNF nA nB nZ} {mono : Bool} {c c' : Clause (nA + nB + nZ)}
    (hsub : ∀ l ∈ c', l ∈ c) {a : AliceInput nA nZ} (h : ResX S mono c a) : ResX S mono c' a :=
  ⟨h.1, fun l hl hr => h.2 l (hsub l hl) hr⟩

/-- Rectangles grow when the clause shrinks (Bob's side). -/
theorem resY_of_subset {S : SplitCNF nA nB nZ} {c c' : Clause (nA + nB + nZ)}
    (hsub : ∀ l ∈ c', l ∈ c) {b : BobInput nB nZ} (h : ResY S c b) : ResY S c' b :=
  ⟨h.1, fun l hl hr => h.2 l (hsub l hl) hr⟩

/-! ## Section 2: Local Trees for Axioms and Resolution Steps -/

/-- Leaf for an axiom clause: an `A`-clause cannot be falsified on Alice's side (`const false`),
and a `B`-clause cannot be falsified on Bob's side (`const true`). -/
def axLeaf {m : Nat} (S : SplitCNF nA nB nZ) (c : Clause (nA + nB + nZ)) :
    LocalTree (AliceInput nA nZ) (BobInput nB nZ) m :=
  if c ∈ S.clausesA then .leaf (.const false) else .leaf (.const true)

/-- **Axioms are never reached.** On the rectangle of an axiom clause the axiom leaf is locally
correct (in the monotone game this uses that `z` occurs only positively in `A`). -/
theorem axLeaf_ok {m : Nat} (pa : AliceInput nA nZ → Assignment m)
    (pb : BobInput nB nZ → Assignment m) (X : Nat → AliceInput nA nZ → Prop)
    (Y : Nat → BobInput nB nZ → Prop) (k : Nat) (S : SplitCNF nA nB nZ) (mono : Bool)
    (hpos : mono = true → S.zPosOnlyInA) {c : Clause (nA + nB + nZ)} (hc : c ∈ S.toCNF) :
    LocalOK pa pb X Y k (axLeaf S c) (ResX S mono c) (ResY S c) := by
  unfold axLeaf
  by_cases hA : c ∈ S.clausesA
  · simp only [hA, ↓reduceIte, LocalOK, LeafOK]
    intro a ⟨hU, hF⟩
    have hall := (CNF.eval_eq_true_iff _ _).mp hU c hA
    obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ _).mp hall
    have hnoY : isVarY nA nB nZ l.var = false := by
      have := List.all_eq_true.mp (S.onlyXZ c hA) l hl
      simpa only [Bool.not_eq_true'] using this
    have hrel : aRel mono l = true := by
      unfold aRel
      cases hx : isVarX nA nB nZ l.var with
      | true => rfl
      | false =>
          have hz := isVarZ_of_not hx hnoY
          cases hm : mono with
          | false => rw [hz]; cases l.sign <;> rfl
          | true => rw [hz, hpos hm c hA l hl hz]; rfl
    have := hF l hl hrel
    rw [hev] at this; cases this
  · simp only [hA, ↓reduceIte, LocalOK, LeafOK]
    have hB : c ∈ S.clausesB := by
      rcases List.mem_append.mp hc with h | h
      · exact absurd h hA
      · exact h
    intro b ⟨hV, hF⟩
    have hall := (CNF.eval_eq_true_iff _ _).mp hV c hB
    obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff _ _).mp hall
    have hnoX : isVarX nA nB nZ l.var = false := by
      have := List.all_eq_true.mp (S.onlyYZ c hB) l hl
      simpa only [Bool.not_eq_true'] using this
    have hrel : bRel l = true := by
      unfold bRel
      cases hy : isVarY nA nB nZ l.var with
      | true => rfl
      | false => simp only [isVarZ_of_not hnoX hy, Bool.or_true]
    have := hF l hl hrel
    rw [hev] at this; cases this

/-- Requirement on a gadget resolving on the shared coordinate `p`: it is locally correct as soon
as the left continuation is correct where both sides have `p = false`, and the right continuation
is correct where Bob has `p = true` (and, in the general game, Alice has `p = true`). -/
def ZGadgetOK {m : Nat} (pa : AliceInput nA nZ → Assignment m)
    (pb : BobInput nB nZ → Assignment m) (X : Nat → AliceInput nA nZ → Prop)
    (Y : Nat → BobInput nB nZ → Prop) (mono : Bool)
    (zg : Fin nZ → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m) : Prop :=
  ∀ (k : Nat) (p : Fin nZ) (L R : LocalTree (AliceInput nA nZ) (BobInput nB nZ) m)
    (Xs : AliceInput nA nZ → Prop) (Ys : BobInput nB nZ → Prop),
    LocalOK pa pb X Y k L (fun a => Xs a ∧ a.2 p = false) (fun b => Ys b ∧ b.2 p = false) →
    LocalOK pa pb X Y k R (fun a => Xs a ∧ (mono = true ∨ a.2 p = true))
      (fun b => Ys b ∧ b.2 p = true) →
    LocalOK pa pb X Y k (zg p L R) Xs Ys

/-- Monotone shared-variable gadget (`2` bits): Bob announces `z_B p`; if it is `0`, Alice
announces `z_A p` and the pair `z_A p = 1`, `z_B p = 0` ends the game with answer `p`. -/
def monoGadget (p : Fin nZ) (L R : LocalTree (AliceInput nA nZ) (BobInput nB nZ) nZ) :
    LocalTree (AliceInput nA nZ) (BobInput nB nZ) nZ :=
  .bob (fun b => b.2 p) (.alice (fun a => a.2 p) L (.leaf (.out p))) R

/-- General shared-variable gadget (`2` bits): both announce their value of `p`; disagreement
ends the game with the doubled literal recording the direction of the difference. -/
def genGadget (p : Fin nZ) (L R : LocalTree (AliceInput nA nZ) (BobInput nB nZ) (nZ + nZ)) :
    LocalTree (AliceInput nA nZ) (BobInput nB nZ) (nZ + nZ) :=
  .alice (fun a => a.2 p)
    (.bob (fun b => b.2 p) L (.leaf (.out (Fin.natAdd nZ p))))
    (.bob (fun b => b.2 p) (.leaf (.out (Fin.castAdd nZ p))) R)

/-- The monotone gadget satisfies the gadget requirement for the monotone game. -/
theorem monoGadget_ok (X : Nat → AliceInput nA nZ → Prop) (Y : Nat → BobInput nB nZ → Prop) :
    ZGadgetOK (nA := nA) (nB := nB) (nZ := nZ) Prod.snd Prod.snd X Y true monoGadget := by
  intro k p L R Xs Ys hL hR
  refine ⟨⟨hL, fun a ha => ha.2, fun b hb => hb.2⟩, ?_⟩
  exact LocalOK.mono R (fun a ha => ⟨ha, Or.inl rfl⟩) (fun b hb => hb) hR

/-- The general gadget satisfies the gadget requirement for the game on doubled literals. -/
theorem genGadget_ok (X : Nat → AliceInput nA nZ → Prop) (Y : Nat → BobInput nB nZ → Prop) :
    ZGadgetOK (nA := nA) (nB := nB) (nZ := nZ) (fun a => litEnc a.2) (fun b => litEnc b.2) X Y
      false genGadget := by
  intro k p L R Xs Ys hL hR
  have hcast : ∀ u : Assignment nZ, litEnc u (Fin.castAdd nZ p) = u p := by
    intro u; simp only [litEnc, Fin.val_castAdd, p.isLt, ↓reduceDIte]
  have hnat : ∀ u : Assignment nZ, litEnc u (Fin.natAdd nZ p) = !u p := by
    intro u
    have h1 : ¬ (nZ + p.val < nZ) := by omega
    simp only [litEnc, Fin.val_natAdd, h1, ↓reduceDIte, Nat.add_sub_cancel_left]
  refine ⟨⟨LocalOK.mono L (fun a ha => ha) (fun b hb => hb) hL, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha; show litEnc a.2 _ = true; rw [hnat, show a.2 p = false from ha.2]; rfl
  · intro b hb; show litEnc b.2 _ = false; rw [hnat, show b.2 p = true from hb.2]; rfl
  · exact ⟨fun a ha => by show litEnc a.2 _ = true; rw [hcast]; exact ha.2,
      fun b hb => by show litEnc b.2 _ = false; rw [hcast]; exact hb.2⟩
  · exact LocalOK.mono R (fun a ha => ⟨ha.1, Or.inr ha.2⟩) (fun b hb => hb) hR

/-- Local tree for resolving on variable `v` with continuations `L` (premise containing `v`)
and `R` (premise containing `¬v`). -/
def resNode {m : Nat}
    (zg : Fin nZ → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m)
    (v : Fin (nA + nB + nZ)) (L R : LocalTree (AliceInput nA nZ) (BobInput nB nZ) m) :
    LocalTree (AliceInput nA nZ) (BobInput nB nZ) m :=
  if hA : v.val < nA then .alice (fun a => a.1 ⟨v.val, hA⟩) L R
  else if hB : v.val < nA + nB then .bob (fun b => b.1 ⟨v.val - nA, by omega⟩) L R
  else zg ⟨v.val - (nA + nB), by omega⟩ L R

private theorem splitAssign_at_x {x : Assignment nA} {y : Assignment nB} {z : Assignment nZ}
    {v : Fin (nA + nB + nZ)} (hA : v.val < nA) : splitAssign x y z v = x ⟨v.val, hA⟩ := by
  simp only [splitAssign, hA, ↓reduceDIte]

private theorem splitAssign_at_y {x : Assignment nA} {y : Assignment nB} {z : Assignment nZ}
    {v : Fin (nA + nB + nZ)} (hA : ¬ v.val < nA) (hB : v.val < nA + nB) :
    splitAssign x y z v = y ⟨v.val - nA, by omega⟩ := by
  simp only [splitAssign, hA, hB, ↓reduceDIte]

private theorem splitAssign_at_z {x : Assignment nA} {y : Assignment nB} {z : Assignment nZ}
    {v : Fin (nA + nB + nZ)} (hA : ¬ v.val < nA) (hB : ¬ v.val < nA + nB) :
    splitAssign x y z v = z ⟨v.val - (nA + nB), by omega⟩ := by
  simp only [splitAssign, hA, hB, ↓reduceDIte]

/-- **Resolution steps are locally correct.** If the continuations are correct on the rectangles
of the premises, the resolution node is correct on the rectangle of the resolvent. -/
theorem resNode_ok {m : Nat} (pa : AliceInput nA nZ → Assignment m)
    (pb : BobInput nB nZ → Assignment m) (X : Nat → AliceInput nA nZ → Prop)
    (Y : Nat → BobInput nB nZ → Prop) (k : Nat) (S : SplitCNF nA nB nZ) (mono : Bool)
    {zg : Fin nZ → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m}
    (hzg : ZGadgetOK pa pb X Y mono zg) (v : Fin (nA + nB + nZ))
    {c cL cR : Clause (nA + nB + nZ)}
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    {L R : LocalTree (AliceInput nA nZ) (BobInput nB nZ) m}
    (hL : LocalOK pa pb X Y k L (ResX S mono cL) (ResY S cL))
    (hR : LocalOK pa pb X Y k R (ResX S mono cR) (ResY S cR)) :
    LocalOK pa pb X Y k (resNode zg v L R) (ResX S mono c) (ResY S c) := by
  unfold resNode
  by_cases hA : v.val < nA
  · simp only [hA, ↓reduceDIte]
    have hyv : bRel (⟨v, true⟩ : Lit (nA + nB + nZ)) = false ∧
        bRel (⟨v, false⟩ : Lit (nA + nB + nZ)) = false := by
      simp only [bRel, isVarY, isVarZ, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      omega
    refine ⟨LocalOK.mono L (fun a ha => ⟨ha.1.1, fun l hl hr => ?_⟩)
      (fun b hb => ⟨hb.1, fun l hl hr => ?_⟩) hL,
      LocalOK.mono R (fun a ha => ⟨ha.1.1, fun l hl hr => ?_⟩)
      (fun b hb => ⟨hb.1, fun l hl hr => ?_⟩) hR⟩
    · rcases hsubL l hl with rfl | hc
      · simp only [Lit.eval, splitAssign_at_x hA, ha.2]; rfl
      · exact ha.1.2 l hc hr
    · rcases hsubL l hl with rfl | hc
      · rw [hyv.1] at hr; cases hr
      · exact hb.2 l hc hr
    · rcases hsubR l hl with rfl | hc
      · simp only [Lit.eval, splitAssign_at_x hA, ha.2]; rfl
      · exact ha.1.2 l hc hr
    · rcases hsubR l hl with rfl | hc
      · rw [hyv.2] at hr; cases hr
      · exact hb.2 l hc hr
  · by_cases hB : v.val < nA + nB
    · simp only [hA, hB, ↓reduceDIte]
      have hxv : aRel mono (⟨v, true⟩ : Lit (nA + nB + nZ)) = false ∧
          aRel mono (⟨v, false⟩ : Lit (nA + nB + nZ)) = false := by
        simp only [aRel, isVarX, isVarZ, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        omega
      refine ⟨LocalOK.mono L (fun a ha => ⟨ha.1, fun l hl hr => ?_⟩)
        (fun b hb => ⟨hb.1.1, fun l hl hr => ?_⟩) hL,
        LocalOK.mono R (fun a ha => ⟨ha.1, fun l hl hr => ?_⟩)
        (fun b hb => ⟨hb.1.1, fun l hl hr => ?_⟩) hR⟩
      · rcases hsubL l hl with rfl | hc
        · rw [hxv.1] at hr; cases hr
        · exact ha.2 l hc hr
      · rcases hsubL l hl with rfl | hc
        · simp only [Lit.eval, splitAssign_at_y hA hB, hb.2]; rfl
        · exact hb.1.2 l hc hr
      · rcases hsubR l hl with rfl | hc
        · rw [hxv.2] at hr; cases hr
        · exact ha.2 l hc hr
      · rcases hsubR l hl with rfl | hc
        · simp only [Lit.eval, splitAssign_at_y hA hB, hb.2]; rfl
        · exact hb.1.2 l hc hr
    · simp only [hA, hB, ↓reduceDIte]
      apply hzg
      · refine LocalOK.mono L (fun a ha => ⟨ha.1.1, fun l hl hr => ?_⟩)
          (fun b hb => ⟨hb.1.1, fun l hl hr => ?_⟩) hL
        · rcases hsubL l hl with rfl | hc
          · simp only [Lit.eval, splitAssign_at_z hA hB, ha.2]; rfl
          · exact ha.1.2 l hc hr
        · rcases hsubL l hl with rfl | hc
          · simp only [Lit.eval, splitAssign_at_z hA hB, hb.2]; rfl
          · exact hb.1.2 l hc hr
      · refine LocalOK.mono R (fun a ha => ⟨ha.1.1, fun l hl hr => ?_⟩)
          (fun b hb => ⟨hb.1.1, fun l hl hr => ?_⟩) hR
        · rcases hsubR l hl with rfl | hc
          · have hm : mono = false := by
              cases hmo : mono with
              | false => rfl
              | true => simp only [aRel, hmo, Bool.not_true, Bool.and_false,
                  Bool.or_false, isVarX, decide_eq_true_eq] at hr; omega
            rcases ha.2 with h | h
            · rw [hm] at h; cases h
            · simp only [Lit.eval, splitAssign_at_z hA hB, h]; rfl
          · exact ha.1.2 l hc hr
        · rcases hsubR l hl with rfl | hc
          · simp only [Lit.eval, splitAssign_at_z hA hB, hb.2]; rfl
          · exact hb.1.2 l hc hr

/-! ## Section 3: Protocols from DAG-Like and Tree-Like Resolution -/

/-- Per-step validity of a DAG resolution derivation, relative to the clauses derived so far. -/
theorem dagStepsValid_get {N : Nat} {cnf : CNF N} :
    ∀ (steps : List (DAGResStep N)) (prev : List (Clause N)),
      dagStepsValid cnf prev steps = true → ∀ (k : Nat) (hk : k < steps.length),
        steps[k].isValid cnf (prev ++ (steps.take k).map DAGResStep.clause) = true := by
  intro steps
  induction steps with
  | nil => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | cons s ss ih =>
      intro prev h k hk
      simp only [dagStepsValid, Bool.and_eq_true] at h
      cases k with
      | zero => simpa only [List.getElem_cons_zero, List.take_zero, List.map_nil,
          List.append_nil] using h.1
      | succ k =>
          have := ih (prev ++ [s.clause]) h.2 k (by simp only [List.length_cons] at hk; omega)
          simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
            List.append_assoc, List.singleton_append] using this

/-- Clause derived at step `j` of a DAG resolution derivation (`[]` past the end). -/
def clauseAt {N : Nat} (steps : List (DAGResStep N)) (j : Nat) : Clause N :=
  (steps.getD j (.axiomClause [])).clause

private theorem prev_getElem_some {N : Nat} {steps : List (DAGResStep N)} {k idx : Nat}
    (hk : k ≤ steps.length) {c : Clause N}
    (h : getElem? (List.map DAGResStep.clause (steps.take k)) idx = some c) :
    idx < k ∧ c = clauseAt steps idx := by
  have hlt : idx < ((steps.take k).map DAGResStep.clause).length := by
    rcases Nat.lt_or_ge idx ((steps.take k).map DAGResStep.clause).length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  simp only [List.length_map, List.length_take] at hlt
  refine ⟨by omega, ?_⟩
  rw [List.getElem?_map, List.getElem?_take] at h
  simp only [show idx < k from by omega, ↓reduceIte, List.getElem?_eq_getElem (by omega : idx <
    steps.length), Option.map_some, Option.some.injEq] at h
  rw [← h]
  simp only [clauseAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : idx <
    steps.length), Option.getD_some]

/-- Local tree for one DAG resolution step: axioms are leaves, weakening jumps to its premise,
and resolution uses `resNode` with jumps to both premises. -/
def resLocal {m : Nat}
    (zg : Fin nZ → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m)
    (S : SplitCNF nA nB nZ) : DAGResStep (nA + nB + nZ) →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m
  | .axiomClause c => axLeaf S c
  | .weaken idx _ => .leaf (.goto idx)
  | .resolve v iL iR _ => resNode zg v (.leaf (.goto iL)) (.leaf (.goto iR))

/-- Communication protocol of a DAG resolution refutation: one node per proof step, rooted at
the final empty clause. -/
def resProto {m : Nat}
    (zg : Fin nZ → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m)
    (S : SplitCNF nA nB nZ) (π : DAGResProof S.toCNF) :
    DAGCommInterpProto (AliceInput nA nZ) (BobInput nB nZ) m :=
  { nodes := π.steps.map (resLocal zg S), root := π.steps.length - 1 }

/-- Certification of `resProto` for any gadget satisfying `ZGadgetOK`. -/
theorem resProto_solves {m : Nat} (pa : AliceInput nA nZ → Assignment m)
    (pb : BobInput nB nZ → Assignment m) (S : SplitCNF nA nB nZ) (mono : Bool)
    (hpos : mono = true → S.zPosOnlyInA)
    {zg : Fin nZ → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m}
    (hzg : ∀ X Y, ZGadgetOK pa pb X Y mono zg) (π : DAGResProof S.toCNF) :
    (resProto zg S π).SolvesMonoKW pa pb (InterpGameU S) (InterpGameV S) := by
  let X : Nat → AliceInput nA nZ → Prop := fun j => ResX S mono (clauseAt π.steps j)
  let Y : Nat → BobInput nB nZ → Prop := fun j => ResY S (clauseAt π.steps j)
  have hpos_len : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  refine ⟨X, Y, fun k hk => ?_, ?_, ?_, ?_⟩
  · have hk' : k < π.steps.length := by simpa only [resProto, List.length_map] using hk
    have hval := dagStepsValid_get π.steps [] π.valid k hk'
    rw [List.nil_append] at hval
    have hnode : (resProto zg S π).nodes[k] = resLocal zg S π.steps[k] := by
      simp only [resProto, List.getElem_map]
    have hck : clauseAt π.steps k = π.steps[k].clause := by
      simp only [clauseAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk',
        Option.getD_some]
    rw [hnode]
    show LocalOK pa pb X Y k _ (ResX S mono (clauseAt π.steps k)) (ResY S (clauseAt π.steps k))
    rw [hck]
    generalize hs : π.steps[k] = s at hval ⊢
    cases s with
    | axiomClause c =>
        exact axLeaf_ok pa pb X Y k S mono hpos (of_decide_eq_true hval)
    | weaken idx c =>
        simp only [DAGResStep.isValid] at hval
        split at hval
        · cases hval
        · rename_i c0 hc0
          obtain ⟨hidx, rfl⟩ := prev_getElem_some (Nat.le_of_lt hk') hc0
          have hsub : ∀ l ∈ clauseAt π.steps idx, l ∈ c := fun l hl =>
            of_decide_eq_true (List.all_eq_true.mp hval l hl)
          exact ⟨hidx, fun a ha => resX_of_subset hsub ha, fun b hb => resY_of_subset hsub hb⟩
    | resolve v iL iR c =>
        simp only [DAGResStep.isValid] at hval
        split at hval
        · rename_i cL cR hcL hcR
          obtain ⟨hiL, rfl⟩ := prev_getElem_some (Nat.le_of_lt hk') hcL
          obtain ⟨hiR, rfl⟩ := prev_getElem_some (Nat.le_of_lt hk') hcR
          simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
            at hval
          obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hval
          exact resNode_ok pa pb X Y k S mono (hzg X Y) v hsubL hsubR
            ⟨hiL, fun _ h => h, fun _ h => h⟩ ⟨hiR, fun _ h => h, fun _ h => h⟩
        · cases hval
  · simp only [resProto, List.length_map]; omega
  · intro a ha
    have hroot : clauseAt π.steps (π.steps.length - 1) = [] := by
      simp only [clauseAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (by omega : π.steps.length - 1 < π.steps.length), Option.getD_some]
      rw [← List.getLast_eq_getElem π.nonempty]
      exact π.last_nil
    show ResX S mono (clauseAt π.steps (π.steps.length - 1)) a
    rw [hroot]; exact resX_nil S mono a ha
  · intro b hb
    have hroot : clauseAt π.steps (π.steps.length - 1) = [] := by
      simp only [clauseAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (by omega : π.steps.length - 1 < π.steps.length), Option.getD_some]
      rw [← List.getLast_eq_getElem π.nonempty]
      exact π.last_nil
    show ResY S (clauseAt π.steps (π.steps.length - 1)) b
    rw [hroot]; exact resY_nil S b hb

/-- Cost and depth of a monotone resolution node: at most `2` gates and `2` bits. -/
theorem resNode_mono_cost (v : Fin (nA + nB + nZ))
    (L R : LocalTree (AliceInput nA nZ) (BobInput nB nZ) nZ) :
    (resNode monoGadget v L R).cost ≤ L.cost + R.cost + 2 ∧
    (resNode monoGadget v L R).depth ≤ max L.depth R.depth + 2 ∧
    (resNode monoGadget v L R).leafCount ≤ L.leafCount + R.leafCount + 1 := by
  unfold resNode
  split
  · simp only [LocalTree.cost, LocalTree.depth, LocalTree.leafCount]; omega
  · split
    · simp only [LocalTree.cost, LocalTree.depth, LocalTree.leafCount]; omega
    · simp only [monoGadget, LocalTree.cost, LocalTree.depth, LocalTree.leafCount]; omega

/-- Cost and depth of a general resolution node: at most `3` gates and `2` bits. -/
theorem resNode_gen_cost (v : Fin (nA + nB + nZ))
    (L R : LocalTree (AliceInput nA nZ) (BobInput nB nZ) (nZ + nZ)) :
    (resNode genGadget v L R).cost ≤ L.cost + R.cost + 3 ∧
    (resNode genGadget v L R).depth ≤ max L.depth R.depth + 2 := by
  unfold resNode
  split
  · simp only [LocalTree.cost, LocalTree.depth]; omega
  · split
    · simp only [LocalTree.cost, LocalTree.depth]; omega
    · simp only [genGadget, LocalTree.cost, LocalTree.depth]; omega

private theorem totalCost_resProto_le {m : Nat}
    {zg : Fin nZ → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m}
    (S : SplitCNF nA nB nZ) (π : DAGResProof S.toCNF) (w d : Nat)
    (hcost : ∀ s, (resLocal zg S s).cost ≤ w ∧ (resLocal zg S s).depth ≤ d) :
    (resProto zg S π).totalCost ≤ w * π.size ∧ (resProto zg S π).MaxBits d := by
  refine ⟨?_, ?_⟩
  · unfold DAGCommInterpProto.totalCost DAGResProof.size
    simp only [resProto, List.map_map]
    generalize π.steps = l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_le]
    | cons s ss ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp, Nat.mul_succ]
        have := (hcost s).1
        omega
  · intro t ht
    simp only [resProto, List.mem_map] at ht
    obtain ⟨s, _, rfl⟩ := ht
    exact (hcost s).2

/-- **Krajíček's communication interpolation for DAG resolution (monotone case).** If the shared
variables occur only positively in `A`, every DAG resolution refutation with `S` steps yields a
certified `2`-bit protocol with `S` nodes for the monotone interpolation game, of total cost at
most `2 * S`; consequently a well-formed monotone interpolating circuit with at most `2 * S`
gates. -/
theorem krajicek_dagRes_comm_interp (S : SplitCNF nA nB nZ) (hpos : S.zPosOnlyInA)
    (π : DAGResProof S.toCNF) :
    SolvesMonoInterpGame S (resProto monoGadget S π) ∧ (resProto monoGadget S π).size = π.size ∧
    (resProto monoGadget S π).MaxBits 2 ∧ (resProto monoGadget S π).totalCost ≤ 2 * π.size ∧
    ∃ I : MonotoneCircuit nZ, I.WellFormed ∧ I.size ≤ 2 * π.size ∧
      (∀ z, (∃ x, S.evalA x z = true) → I.eval z = true) ∧
      (∀ z, (∃ y, S.evalB y z = true) → I.eval z = false) := by
  have hsolve := resProto_solves Prod.snd Prod.snd S true (fun _ => hpos)
    (fun X Y => monoGadget_ok X Y) π
  have hc := totalCost_resProto_le (zg := monoGadget) S π 2 2 (fun s => by
    cases s with
    | axiomClause c =>
        simp only [resLocal, axLeaf]; split <;> simp only [LocalTree.cost, LocalTree.depth] <;>
          omega
    | weaken idx c => simp only [resLocal, LocalTree.cost, LocalTree.depth]; omega
    | resolve v iL iR c =>
        have := resNode_mono_cost v (.leaf (.goto iL)) (.leaf (.goto iR))
        simp only [resLocal, LocalTree.cost, LocalTree.depth] at this ⊢
        omega)
  obtain ⟨hwf, hsz, hA, hB⟩ := krajicek_monotone_interpolation S _ hsolve
  refine ⟨hsolve, by simp only [DAGCommInterpProto.size, resProto, List.length_map,
    DAGResProof.size], hc.2, hc.1, _, hwf, hsz ▸ hc.1, hA, hB⟩

/-- **Krajíček's communication interpolation for DAG resolution (general case).** For an
arbitrary split CNF, every DAG resolution refutation with `S` steps yields a certified `2`-bit
protocol for the general interpolation game on doubled literals, of total cost at most `3 * S`;
consequently a well-formed De Morgan interpolating circuit with at most `3 * S` gates. -/
theorem krajicek_dagRes_comm_interp_general (S : SplitCNF nA nB nZ) (π : DAGResProof S.toCNF) :
    SolvesInterpGame S (resProto genGadget S π) ∧ (resProto genGadget S π).MaxBits 2 ∧
    (resProto genGadget S π).totalCost ≤ 3 * π.size ∧
    ∃ I : InterpCircuit nZ, I.WellFormed ∧ I.size ≤ 3 * π.size ∧
      (∀ z, (∃ x, S.evalA x z = true) → I.eval z = true) ∧
      (∀ z, (∃ y, S.evalB y z = true) → I.eval z = false) := by
  have hsolve := resProto_solves (fun a => litEnc a.2) (fun b => litEnc b.2) S false
    (fun h => absurd h Bool.false_ne_true) (fun X Y => genGadget_ok X Y) π
  have hc := totalCost_resProto_le (zg := genGadget) S π 3 2 (fun s => by
    cases s with
    | axiomClause c =>
        simp only [resLocal, axLeaf]; split <;> simp only [LocalTree.cost, LocalTree.depth] <;>
          omega
    | weaken idx c => simp only [resLocal, LocalTree.cost, LocalTree.depth]; omega
    | resolve v iL iR c =>
        have := resNode_gen_cost v (.leaf (.goto iL)) (.leaf (.goto iR))
        simp only [resLocal, LocalTree.cost, LocalTree.depth] at this ⊢
        omega)
  obtain ⟨hwf, hsz, hA, hB⟩ := krajicek_general_interpolation S _ hsolve
  exact ⟨hsolve, hc.2, hc.1, _, hwf, hsz ▸ hc.1, hA, hB⟩

/-- Height (longest root-to-leaf path) of a tree-like resolution derivation. -/
def treeHeight {N : Nat} : TreeResTree N → Nat
  | .leaf _ => 0
  | .resolve _ _ l r => max (treeHeight l) (treeHeight r) + 1

/-- Tree protocol of a tree-like resolution derivation: the resolution tree with each step
replaced by `resNode`. -/
def treeResProto {m : Nat}
    (zg : Fin nZ → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m)
    (S : SplitCNF nA nB nZ) : TreeResTree (nA + nB + nZ) →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m
  | .leaf c => axLeaf S c
  | .resolve v _ l r => resNode zg v (treeResProto zg S l) (treeResProto zg S r)

/-- Certification of `treeResProto` on the rectangle of the root clause of every valid subtree. -/
theorem treeResProto_ok {m : Nat} (pa : AliceInput nA nZ → Assignment m)
    (pb : BobInput nB nZ → Assignment m) (S : SplitCNF nA nB nZ) (mono : Bool)
    (hpos : mono = true → S.zPosOnlyInA)
    {zg : Fin nZ → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m →
      LocalTree (AliceInput nA nZ) (BobInput nB nZ) m}
    (hzg : ∀ X Y, ZGadgetOK pa pb X Y mono zg) (t : TreeResTree (nA + nB + nZ))
    (hv : t.isValid S.toCNF = true) :
    LocalOK pa pb (fun _ _ => False) (fun _ _ => False) 0 (treeResProto zg S t)
      (ResX S mono t.rootClause) (ResY S t.rootClause) := by
  induction t with
  | leaf c => exact axLeaf_ok pa pb _ _ 0 S mono hpos (of_decide_eq_true hv)
  | resolve v c l r ihl ihr =>
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
      exact resNode_ok pa pb _ _ 0 S mono (hzg _ _) v hsubL hsubR (ihl hlv) (ihr hrv)

/-- Leaf count and depth of a monotone tree protocol: at most the proof size and twice the
proof height. -/
theorem treeResProto_mono_size (S : SplitCNF nA nB nZ) (t : TreeResTree (nA + nB + nZ)) :
    (treeResProto monoGadget S t).leafCount ≤ t.size ∧
    (treeResProto monoGadget S t).depth ≤ 2 * treeHeight t := by
  induction t with
  | leaf c =>
      simp only [treeResProto, axLeaf]
      split <;> simp only [LocalTree.leafCount, LocalTree.depth, TreeResTree.size] <;> omega
  | resolve v c l r ihl ihr =>
      have h := resNode_mono_cost v (treeResProto monoGadget S l) (treeResProto monoGadget S r)
      simp only [treeResProto, TreeResTree.size, treeHeight]
      refine ⟨by omega, ?_⟩
      have hmax : max (treeResProto monoGadget S l).depth (treeResProto monoGadget S r).depth ≤
          2 * max (treeHeight l) (treeHeight r) := by
        rcases Nat.le_total (treeHeight l) (treeHeight r) with hh | hh
        · rw [Nat.max_eq_right hh]; omega
        · rw [Nat.max_eq_left hh]; omega
      omega

/-- **Krajíček's communication interpolation for tree-like resolution.** If the shared variables
occur only positively in `A`, every tree-like refutation of size `S` and height `h` yields a
certified tree protocol for the monotone interpolation game with at most `S` leaves and depth at
most `2 * h`; consequently a monotone interpolating formula with at most `S` leaves (at most
`S` leaves counted by `LocalTree.leafCount`) and depth at most `2 * h`. -/
theorem krajicek_treeRes_comm_interp (S : SplitCNF nA nB nZ) (hpos : S.zPosOnlyInA)
    (t : TreeResProof S.toCNF) :
    TreeCommInterpProto.SolvesMonoKW (treeResProto monoGadget S t.tree) Prod.snd Prod.snd
      (InterpGameU S) (InterpGameV S) ∧
    (treeResProto monoGadget S t.tree).leafCount ≤ t.tree.size ∧
    (treeResProto monoGadget S t.tree).depth ≤ 2 * treeHeight t.tree ∧
    (∀ z, (∃ x, S.evalA x z = true) →
      (treeResProto monoGadget S t.tree).toMonoFormula.eval z = true) ∧
    (∀ z, (∃ y, S.evalB y z = true) →
      (treeResProto monoGadget S t.tree).toMonoFormula.eval z = false) := by
  have hok := treeResProto_ok Prod.snd Prod.snd S true (fun _ => hpos)
    (fun X Y => monoGadget_ok X Y) t.tree t.valid
  rw [t.root_nil] at hok
  have hsolve : TreeCommInterpProto.SolvesMonoKW (treeResProto monoGadget S t.tree) Prod.snd
      Prod.snd (InterpGameU S) (InterpGameV S) :=
    LocalOK.mono _ (fun a ha => resX_nil S true a ha) (fun b hb => resY_nil S b hb) hok
  obtain ⟨_, hA, hB⟩ := krajicek_tree_monotone_interpolation S _ hsolve
  have hsz := treeResProto_mono_size S t.tree
  exact ⟨hsolve, hsz.1, hsz.2, hA, hB⟩

/-! ## Section 4: Partial Sums of Cutting-Planes Lines -/

open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_cons intSum_add intSum_congr
  intSum_mul_left intSum_le_intSum intSum_nonneg intSum_ite_eq_of_nodup_mem intSum_const)

/-- Alice's partial sum of line `L`: the contribution of the private `x`-variables. -/
def aliceVal (L : CPLineq (nA + nB + nZ)) (x : Assignment nA) : Int :=
  L.lhs (splitAssign x (fun _ => false) (fun _ => false))

/-- Bob's partial sum of line `L`: the contribution of `y` and of the shared `z`. -/
def bobVal (L : CPLineq (nA + nB + nZ)) (y : Assignment nB) (z : Assignment nZ) : Int :=
  L.lhs (splitAssign (fun _ => false) y z)

/-- The left-hand side of a line splits into Alice's and Bob's partial sums. -/
theorem lhs_split (L : CPLineq (nA + nB + nZ)) (x : Assignment nA) (y : Assignment nB)
    (z : Assignment nZ) : L.lhs (splitAssign x y z) = aliceVal L x + bobVal L y z := by
  unfold aliceVal bobVal CPLineq.lhs
  rw [← intSum_add]
  refine intSum_congr fun i _ => ?_
  by_cases hA : i.val < nA
  · simp only [splitAssign, hA, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
  · by_cases hB : i.val < nA + nB
    · simp only [splitAssign, hA, hB, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    · simp only [splitAssign, hA, hB, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Int.zero_add]

/-- The left-hand side is additive in the line. -/
theorem lhs_add {N : Nat} (L₁ L₂ : CPLineq N) (w : Assignment N) :
    (L₁.add L₂).lhs w = L₁.lhs w + L₂.lhs w := by
  unfold CPLineq.lhs CPLineq.add
  rw [← intSum_add]
  exact intSum_congr fun i _ => by cases w i <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Int.add_zero]

/-- The left-hand side is homogeneous under non-negative scaling. -/
theorem lhs_scale {N : Nat} (k : Nat) (L : CPLineq N) (w : Assignment N) :
    (L.scale k).lhs w = (k : Int) * L.lhs w := by
  unfold CPLineq.lhs CPLineq.scale
  rw [intSum_mul_left]
  exact intSum_congr fun i _ => by cases w i <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Int.mul_zero]

/-- Exact division: when `d` divides every coefficient, `d` times the divided left-hand side is
the original left-hand side. -/
theorem lhs_div {N : Nat} (d : Nat) (L : CPLineq N) (w : Assignment N)
    (hdiv : ∀ i, L.coeffs i % (d : Int) = 0) : (d : Int) * (L.div d).lhs w = L.lhs w := by
  unfold CPLineq.lhs CPLineq.div
  rw [intSum_mul_left]
  refine intSum_congr fun i _ => ?_
  cases w i
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
  · simp only [↓reduceIte]
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (hdiv i))

/-- A line all of whose coefficients lie in `[-M, M]` has left-hand side in `[-N * M, N * M]`. -/
theorem lhs_bound {N : Nat} (L : CPLineq N) (M : Nat)
    (hM : ∀ i, -(M : Int) ≤ L.coeffs i ∧ L.coeffs i ≤ M) (w : Assignment N) :
    -((N * M : Nat) : Int) ≤ L.lhs w ∧ L.lhs w ≤ ((N * M : Nat) : Int) := by
  unfold CPLineq.lhs
  have hlen : ((List.finRange N).length : Int) = (N : Int) := by
    rw [List.length_finRange]
  have hup : intSum (List.finRange N) (fun i => if w i then L.coeffs i else 0) ≤
      intSum (List.finRange N) (fun _ => (M : Int)) :=
    intSum_le_intSum fun i _ => by
      have := hM i
      cases w i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hlo : intSum (List.finRange N) (fun _ => -(M : Int)) ≤
      intSum (List.finRange N) (fun i => if w i then L.coeffs i else 0) :=
    intSum_le_intSum fun i _ => by
      have := hM i
      cases w i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [intSum_const, hlen] at hup hlo
  push_cast
  constructor
  · rw [Int.mul_neg] at hlo; exact hlo
  · exact hup

/-- If no `x`-variable has a nonzero coefficient, Alice's partial sum vanishes. -/
theorem aliceVal_eq_zero (L : CPLineq (nA + nB + nZ))
    (h : ∀ i, isVarX nA nB nZ i = true → L.coeffs i = 0) (x : Assignment nA) :
    aliceVal L x = 0 := by
  unfold aliceVal CPLineq.lhs
  suffices hs : ∀ i ∈ List.finRange (nA + nB + nZ),
      (if splitAssign x (fun _ => false) (fun _ => false) i then L.coeffs i else 0) = (0 : Int) by
    rw [intSum_congr hs, intSum_const, Int.mul_zero]
  intro i _
  by_cases hA : i.val < nA
  · have := h i (decide_eq_true hA)
    simp only [this, ite_self]
  · simp only [splitAssign, hA, ↓reduceDIte]
    split <;> simp only [Bool.false_eq_true, ↓reduceIte]

/-- If no `y`-variable has a nonzero coefficient, Bob's partial sum ignores `y`. -/
theorem bobVal_indep_y (L : CPLineq (nA + nB + nZ))
    (h : ∀ i, isVarY nA nB nZ i = true → L.coeffs i = 0) (y : Assignment nB) (z : Assignment nZ) :
    bobVal L y z = bobVal L (fun _ => false) z := by
  unfold bobVal CPLineq.lhs
  refine intSum_congr fun i _ => ?_
  by_cases hA : i.val < nA
  · simp only [splitAssign, hA, ↓reduceDIte]
  · by_cases hB : i.val < nA + nB
    · have := h i (by simp only [isVarY, Bool.and_eq_true, decide_eq_true_eq]; omega)
      simp only [this, ite_self]
    · simp only [splitAssign, hA, hB, ↓reduceDIte]

/-! ## Section 5: Monotone Threshold Search over the Shared Variables -/

/-- Shared assignment restricted to coordinates `≥ k`. -/
def zMask (k : Nat) (z : Assignment nZ) : Assignment nZ :=
  fun k' => decide (k ≤ k'.val) && z k'

/-- Suffix sum of the `z`-part of line `L` over coordinates `≥ k`. -/
def zSuf (L : CPLineq (nA + nB + nZ)) (k : Nat) (z : Assignment nZ) : Int :=
  L.lhs (splitAssign (fun _ => false) (fun _ => false) (zMask k z))

/-- All `z`-coefficients of `L` are non-negative. -/
def ZNonneg (L : CPLineq (nA + nB + nZ)) : Prop :=
  ∀ k : Fin nZ, 0 ≤ L.coeffs (splitVarZ nA nB nZ k)

/-- The full suffix sum is Bob's partial sum with `y = 0`. -/
theorem zSuf_zero (L : CPLineq (nA + nB + nZ)) (z : Assignment nZ) :
    zSuf L 0 z = bobVal L (fun _ => false) z := by
  have hm : zMask 0 z = z := funext fun k => by simp only [zMask, Nat.zero_le, decide_true,
    Bool.true_and]
  simp only [zSuf, hm, bobVal]

/-- The empty suffix sum vanishes. -/
theorem zSuf_of_ge (L : CPLineq (nA + nB + nZ)) {k : Nat} (hk : nZ ≤ k) (z : Assignment nZ) :
    zSuf L k z = 0 := by
  unfold zSuf CPLineq.lhs
  suffices hs : ∀ i ∈ List.finRange (nA + nB + nZ),
      (if splitAssign (fun _ => false) (fun _ => false) (zMask k z) i then L.coeffs i else 0) =
        (0 : Int) by
    rw [intSum_congr hs, intSum_const, Int.mul_zero]
  intro i _
  have hf : splitAssign (fun _ => false) (fun _ => false) (zMask k z) i = false := by
    unfold splitAssign zMask
    split
    · rfl
    · split
      · rfl
      · have : ¬ (k ≤ i.val - (nA + nB)) := by omega
        simp only [this, decide_false, Bool.false_and]
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- One step of the suffix sum: peel off coordinate `k`. -/
theorem zSuf_step (L : CPLineq (nA + nB + nZ)) {k : Nat} (hk : k < nZ) (z : Assignment nZ) :
    zSuf L k z = (if z ⟨k, hk⟩ then L.coeffs (splitVarZ nA nB nZ ⟨k, hk⟩) else 0) +
      zSuf L (k + 1) z := by
  unfold zSuf CPLineq.lhs
  rw [← intSum_ite_eq_of_nodup_mem (List.nodup_finRange _) (List.mem_finRange
    (splitVarZ nA nB nZ ⟨k, hk⟩)) (fun i => if z ⟨k, hk⟩ then L.coeffs i else 0), ← intSum_add]
  refine intSum_congr fun i _ => ?_
  by_cases hi : splitVarZ nA nB nZ ⟨k, hk⟩ = i
  · subst hi
    have h1 : ¬ (nA + nB + k < nA) := by omega
    have h2 : ¬ (nA + nB + k < nA + nB) := by omega
    simp only [splitAssign, splitVarZ, zMask, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left,
      Nat.le_refl, decide_true, Bool.true_and, Nat.not_succ_le_self, decide_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (Int.add_zero _).symm
  · simp only [hi, ↓reduceIte, Int.zero_add]
    have hne : i.val ≠ nA + nB + k := fun h => hi (Fin.ext (by simp only [splitVarZ]; omega))
    unfold splitAssign zMask
    split
    · rfl
    · split
      · rfl
      · have : decide (k ≤ i.val - (nA + nB)) = decide (k + 1 ≤ i.val - (nA + nB)) := by
          apply decide_eq_decide.mpr; omega
        simp only [this]

/-- Suffix sums of a line with non-negative `z`-coefficients are non-negative. -/
theorem zSuf_nonneg {L : CPLineq (nA + nB + nZ)} (hL : ZNonneg L) (k : Nat) (z : Assignment nZ) :
    0 ≤ zSuf L k z := by
  unfold zSuf CPLineq.lhs
  refine intSum_nonneg fun i _ => ?_
  unfold splitAssign
  split
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.le_refl]
  · split
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.le_refl]
    · rename_i hA hB
      split
      · have := hL ⟨i.val - (nA + nB), by omega⟩
        have heq : splitVarZ nA nB nZ ⟨i.val - (nA + nB), by omega⟩ = i :=
          Fin.ext (by simp only [splitVarZ]; omega)
        rw [heq] at this; exact this
      · exact Int.le_refl 0

/-- Suffix sums of a line with coefficients in `[-M, M]` lie in `[-N * M, N * M]`. -/
theorem zSuf_bound {L : CPLineq (nA + nB + nZ)} {M : Nat}
    (hM : ∀ i, -(M : Int) ≤ L.coeffs i ∧ L.coeffs i ≤ M) (k : Nat) (z : Assignment nZ) :
    zSuf L k z ≤ (((nA + nB + nZ) * M : Nat) : Int) :=
  (lhs_bound L M hM _).2

/-! ## Section 6: Lines of a Cutting-Planes Refutation -/

/-- Line derived at step `j` of a Cutting Planes refutation. -/
def cpLine {N : Nat} {cnf : CNF N} (π : CPProof cnf) (j : Nat) : CPLineq N :=
  (cpRun [] π.steps).getD j (.zero N)

/-- `CP*` coefficient bound: every coefficient of every line lies in `[-M, M]`. -/
def CPStarBound {N : Nat} {cnf : CNF N} (π : CPProof cnf) (M : Nat) : Prop :=
  ∀ j, j < π.steps.length → ∀ i, -(M : Int) ≤ (cpLine π j).coeffs i ∧ (cpLine π j).coeffs i ≤ M

/-- `cpRun` only appends to the list of previously derived lines. -/
theorem cpRun_prefix {N : Nat} :
    ∀ (steps : List (CPStep N)) (prev : List (CPLineq N)), ∃ e, cpRun prev steps = prev ++ e
  | [], prev => ⟨[], (List.append_nil _).symm⟩
  | s :: ss, prev => by
      obtain ⟨e, he⟩ := cpRun_prefix ss (prev ++ [s.ineq prev])
      exact ⟨[s.ineq prev] ++ e, by simp only [cpRun, he, List.append_assoc]⟩

/-- The line at position `prev.length + k` of `cpRun prev steps` is produced by step `k` from the
lines before it, and step `k` is valid with respect to them. -/
theorem cpRun_get {N : Nat} {cnf : CNF N} :
    ∀ (steps : List (CPStep N)) (prev : List (CPLineq N)), cpStepsValid cnf prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        (cpRun prev steps).getD (prev.length + k) (.zero N) =
          steps[k].ineq ((cpRun prev steps).take (prev.length + k)) ∧
        steps[k].isValid cnf ((cpRun prev steps).take (prev.length + k)) = true := by
  intro steps
  induction steps with
  | nil => intro _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | cons s ss ih =>
      intro prev h k hk
      simp only [cpStepsValid, Bool.and_eq_true] at h
      obtain ⟨e, he⟩ := cpRun_prefix ss (prev ++ [s.ineq prev])
      cases k with
      | zero =>
          have htake : (cpRun prev (s :: ss)).take (prev.length + 0) = prev := by
            simp [cpRun, he]
          have hget : (cpRun prev (s :: ss)).getD (prev.length + 0) (.zero N) = s.ineq prev := by
            simp [cpRun, he, List.getD_eq_getElem?_getD]
          rw [htake, hget]
          exact ⟨rfl, h.1⟩
      | succ k =>
          have := ih (prev ++ [s.ineq prev]) h.2 k (by simp only [List.length_cons] at hk; omega)
          have hidx : (prev ++ [s.ineq prev]).length + k = prev.length + (k + 1) := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [hidx] at this
          simpa only [cpRun, List.getElem_cons_succ] using this

/-- Each line of a refutation is produced by its step from the earlier lines. -/
theorem cpLine_spec {N : Nat} {cnf : CNF N} (π : CPProof cnf) (j : Nat) (hj : j < π.steps.length) :
    cpLine π j = π.steps[j].ineq ((cpRun [] π.steps).take j) ∧
    π.steps[j].isValid cnf ((cpRun [] π.steps).take j) = true := by
  have := cpRun_get π.steps [] π.valid j hj
  simpa only [cpLine, List.length_nil, Nat.zero_add] using this

/-- The earlier lines visible at step `j` are the lines `cpLine π i`, `i < j`. -/
theorem prevLines_getD {N : Nat} {cnf : CNF N} (π : CPProof cnf) {i j : Nat} (hij : i < j) :
    ((cpRun [] π.steps).take j).getD i (.zero N) = cpLine π i := by
  simp only [cpLine, List.getD_eq_getElem?_getD, List.getElem?_take, hij, ↓reduceIte]

/-- Number of earlier lines visible at step `j < π.steps.length`. -/
theorem prevLines_length {N : Nat} {cnf : CNF N} (π : CPProof cnf) {j : Nat}
    (hj : j < π.steps.length) : ((cpRun [] π.steps).take j).length = j := by
  simp only [List.length_take, cpRun_length, List.length_nil, Nat.zero_add]; omega

/-- Left-hand side of a single-variable line `c * x_v ≥ r`. -/
theorem lhs_single {N : Nat} (v : Fin N) (c r : Int) (w : Assignment N) :
    (⟨fun u => if u == v then c else 0, r⟩ : CPLineq N).lhs w = if w v then c else 0 := by
  unfold CPLineq.lhs
  rw [← intSum_ite_eq_of_nodup_mem (List.nodup_finRange N) (List.mem_finRange v)
    (fun u => if w u then c else 0)]
  refine intSum_congr fun u _ => ?_
  by_cases h : v = u
  · subst h; simp only [beq_self_eq_true, ↓reduceIte]
  · have h' : (u == v) = false := beq_eq_false_iff_ne.mpr (fun e => h e.symm)
    simp only [h', Bool.false_eq_true, ↓reduceIte, h, ite_self]

/-- A clause line has coefficient `0` on variables not occurring in the clause. -/
theorem clauseLine_coeff_zero {N : Nat} (c : Clause N) (i : Fin N) (h : ∀ l ∈ c, l.var ≠ i) :
    (clauseToCPLineq c).coeffs i = 0 := by
  simp only [clauseToCPLineq]
  rw [intSum_congr (g := fun _ => (0 : Int)) (fun l hl => by
    have : (l.var == i) = false := beq_eq_false_iff_ne.mpr (h l hl)
    simp only [this, Bool.false_eq_true, ↓reduceIte]), intSum_const, Int.mul_zero]

/-- A clause line has a non-negative coefficient on variables occurring only positively. -/
theorem clauseLine_coeff_nonneg {N : Nat} (c : Clause N) (i : Fin N)
    (h : ∀ l ∈ c, l.var = i → l.sign = true) : 0 ≤ (clauseToCPLineq c).coeffs i := by
  simp only [clauseToCPLineq]
  refine intSum_nonneg fun l hl => ?_
  by_cases hv : l.var = i
  · simp only [hv, beq_self_eq_true, ↓reduceIte, h l hl hv]; decide
  · have : (l.var == i) = false := beq_eq_false_iff_ne.mpr hv
    simp only [this, Bool.false_eq_true, ↓reduceIte, Int.le_refl]

/-! ## Section 7: The `CP*` Protocol -/

/-- Number of protocol nodes per refutation step: `nZ * R` threshold-search nodes followed by
`2 * R + 1` main nodes (one per value `t ∈ [-R, R]`). -/
def blockSize (nZ R : Nat) : Nat := nZ * R + (2 * R + 1)

/-- Index of the main node `(j, t)`. -/
def encM (nZ R j : Nat) (t : Int) : Nat := j * blockSize nZ R + nZ * R + (t + R).toNat

/-- Index of the threshold-search node `(j, k, T)`; larger `k` gets a smaller index. -/
def encH (nZ R j k T : Nat) : Nat := j * blockSize nZ R + (nZ - 1 - k) * R + (T - 1)

/-- Decoded protocol node: a main node `(j, t)` or a threshold-search node `(j, k, T)`. -/
inductive CPNode where
  | main (j : Nat) (t : Int)
  | search (j k : Nat) (T : Int)

/-- Decode a node index. -/
def decodeNode (nZ R i : Nat) : CPNode :=
  if i % blockSize nZ R < nZ * R then
    .search (i / blockSize nZ R) (nZ - 1 - i % blockSize nZ R / R)
      ((i % blockSize nZ R % R + 1 : Nat) : Int)
  else .main (i / blockSize nZ R) (((i % blockSize nZ R - nZ * R : Nat) : Int) - R)

private theorem divmod_pair (a b w : Nat) (hb : b < w) : (a * w + b) / w = a ∧ (a * w + b) % w = b := by
  have hw : 0 < w := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Decoding a main-node index. -/
theorem decodeNode_encM (nZ R j : Nat) {t : Int} (h1 : -(R : Int) ≤ t) (h2 : t ≤ R) :
    decodeNode nZ R (encM nZ R j t) = .main j t := by
  have hlt : nZ * R + (t + R).toNat < blockSize nZ R := by unfold blockSize; omega
  obtain ⟨hd, hm⟩ := divmod_pair j _ _ hlt
  unfold decodeNode encM
  rw [Nat.add_assoc, hd, hm]
  have hn : ¬ (nZ * R + (t + R).toNat < nZ * R) := by omega
  simp only [hn, ↓reduceIte, CPNode.main.injEq, true_and]
  omega

/-- Decoding a threshold-search index. -/
theorem decodeNode_encH (nZ R j k T : Nat) (hk : k < nZ) (h1 : 1 ≤ T) (h2 : T ≤ R) :
    decodeNode nZ R (encH nZ R j k T) = .search j k T := by
  have hq : nZ - 1 - k < nZ := by omega
  have hr : (nZ - 1 - k) * R + (T - 1) < nZ * R := by
    have : (nZ - 1 - k) * R + R ≤ nZ * R := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hlt : (nZ - 1 - k) * R + (T - 1) < blockSize nZ R := by unfold blockSize; omega
  obtain ⟨hd, hm⟩ := divmod_pair j _ _ hlt
  obtain ⟨hd2, hm2⟩ := divmod_pair (nZ - 1 - k) (T - 1) R (by omega)
  unfold decodeNode encH
  rw [Nat.add_assoc, hd, hm, hd2, hm2]
  simp only [hr, ↓reduceIte, CPNode.search.injEq, true_and]
  omega

/-- Every node index decodes to a node whose parameters are in range and whose index is bounded
below by the start of its region. -/
theorem decodeNode_spec (nZ R i : Nat) :
    (∃ j k T, decodeNode nZ R i = .search j k T ∧ k < nZ ∧ 1 ≤ T ∧ T ≤ R ∧
      j = i / blockSize nZ R ∧ j * blockSize nZ R + (nZ - 1 - k) * R ≤ i) ∨
    (∃ j t, decodeNode nZ R i = .main j t ∧ -(R : Int) ≤ t ∧ t ≤ R ∧
      j = i / blockSize nZ R ∧ j * blockSize nZ R + nZ * R ≤ i) := by
  have hB : 0 < blockSize nZ R := by unfold blockSize; omega
  have hdm := Nat.div_add_mod i (blockSize nZ R)
  have hmlt := Nat.mod_lt i hB
  unfold decodeNode
  by_cases hr : i % blockSize nZ R < nZ * R
  · left
    have hR : 0 < R := by
      rcases Nat.eq_zero_or_pos R with h | h
      · subst h; simp only [Nat.mul_zero] at hr; omega
      · exact h
    have hq : i % blockSize nZ R / R < nZ := by
      rw [Nat.div_lt_iff_lt_mul hR]; exact hr
    have hs := Nat.mod_lt (i % blockSize nZ R) hR
    have hdm2 := Nat.div_add_mod (i % blockSize nZ R) R
    have hk1 : nZ - 1 - i % blockSize nZ R / R < nZ := by
      have := hq; generalize i % blockSize nZ R / R = q at this ⊢; omega
    have hT1 : (1 : Int) ≤ ((i % blockSize nZ R % R + 1 : Nat) : Int) := by
      generalize i % blockSize nZ R % R = q; omega
    have hT2 : ((i % blockSize nZ R % R + 1 : Nat) : Int) ≤ R := by
      have := hs; generalize i % blockSize nZ R % R = q at this ⊢; omega
    have hk : nZ - 1 - (nZ - 1 - i % blockSize nZ R / R) = i % blockSize nZ R / R := by
      have := hq; generalize i % blockSize nZ R / R = q at this ⊢; omega
    refine ⟨i / blockSize nZ R, nZ - 1 - i % blockSize nZ R / R,
      ((i % blockSize nZ R % R + 1 : Nat) : Int), by simp only [hr, ↓reduceIte], hk1,
      hT1, hT2, rfl, ?_⟩
    rw [hk, Nat.mul_comm (i / blockSize nZ R), Nat.mul_comm (i % blockSize nZ R / R)]
    generalize i % blockSize nZ R / R = q at hdm2 ⊢
    omega
  · right
    have hle : i % blockSize nZ R < nZ * R + (2 * R + 1) := hmlt
    refine ⟨i / blockSize nZ R, ((i % blockSize nZ R - nZ * R : Nat) : Int) - R,
      by simp only [hr, ↓reduceIte], by omega, by omega, rfl, ?_⟩
    rw [Nat.mul_comm (i / blockSize nZ R)]
    omega

/-- Alice's side of the rectangle of main node `(ℓ, t)`: `a·x ≤ t`. -/
def XM (S : SplitCNF nA nB nZ) (L : CPLineq (nA + nB + nZ)) (t : Int)
    (a : AliceInput nA nZ) : Prop :=
  InterpGameU S a ∧ aliceVal L a.1 ≤ t

/-- Bob's side of the rectangle of main node `(ℓ, t)`: `b·y + c·z + t < r`. -/
def YM (S : SplitCNF nA nB nZ) (L : CPLineq (nA + nB + nZ)) (t : Int)
    (b : BobInput nB nZ) : Prop :=
  InterpGameV S b ∧ bobVal L b.1 b.2 + t < L.rhs

/-- Alice's side of a threshold-search node: the suffix sum of her `z` is at least `T`. -/
def XH (S : SplitCNF nA nB nZ) (L : CPLineq (nA + nB + nZ)) (k : Nat) (T : Int)
    (a : AliceInput nA nZ) : Prop :=
  InterpGameU S a ∧ ZNonneg L ∧ T ≤ zSuf L k a.2

/-- Bob's side of a threshold-search node: the suffix sum of his `z` is below `T`. -/
def YH (S : SplitCNF nA nB nZ) (L : CPLineq (nA + nB + nZ)) (k : Nat) (T : Int)
    (b : BobInput nB nZ) : Prop :=
  InterpGameV S b ∧ ZNonneg L ∧ zSuf L k b.2 < T

/-- Alice's feasible set of protocol node `i`. -/
def cpX (S : SplitCNF nA nB nZ) (lines : Nat → CPLineq (nA + nB + nZ)) (R i : Nat) :
    AliceInput nA nZ → Prop :=
  match decodeNode nZ R i with
  | .main j t => XM S (lines j) t
  | .search j k T => XH S (lines j) k T

/-- Bob's feasible set of protocol node `i`. -/
def cpY (S : SplitCNF nA nB nZ) (lines : Nat → CPLineq (nA + nB + nZ)) (R i : Nat) :
    BobInput nB nZ → Prop :=
  match decodeNode nZ R i with
  | .main j t => YM S (lines j) t
  | .search j k T => YH S (lines j) k T

/-- Leaf deciding a rectangle that is empty on one side according to `t < thr`. -/
def signLeaf {m : Nat} (t thr : Int) : LocalTree (AliceInput nA nZ) (BobInput nB nZ) m :=
  if t < thr then .leaf (.const false) else .leaf (.const true)

/-- Jump to main node `(i, t)`, clamping `t` into `[-R, R]` (below `-R` Alice's side is empty). -/
def mJump (R i : Nat) (t : Int) : LocalTree (AliceInput nA nZ) (BobInput nB nZ) nZ :=
  if t < -(R : Int) then .leaf (.const false) else .leaf (.goto (encM nZ R i (min t R)))

/-- Jump to threshold-search node `(j, k, T)`, resolving trivial thresholds by constant leaves. -/
def hJump (R j k : Nat) (T : Int) : LocalTree (AliceInput nA nZ) (BobInput nB nZ) nZ :=
  if T ≤ 0 then .leaf (.const true)
  else if (R : Int) < T then .leaf (.const false)
  else if k < nZ then .leaf (.goto (encH nZ R j k T.toNat))
  else .leaf (.const false)

/-- Threshold-search node `(k, T)` for line `L`: both players announce coordinate `k`; Alice `1`
against Bob `0` ends the game, otherwise the threshold is updated and the search moves on. -/
def hTree (L : CPLineq (nA + nB + nZ)) (R j k : Nat) (T : Int) :
    LocalTree (AliceInput nA nZ) (BobInput nB nZ) nZ :=
  if hk : k < nZ then
    .bob (fun b => b.2 ⟨k, hk⟩)
      (.alice (fun a => a.2 ⟨k, hk⟩) (hJump R j (k + 1) T) (.leaf (.out ⟨k, hk⟩)))
      (.alice (fun a => a.2 ⟨k, hk⟩) (hJump R j (k + 1) T)
        (hJump R j (k + 1) (T - L.coeffs (splitVarZ nA nB nZ ⟨k, hk⟩))))
  else .leaf (.const false)

/-- Alice announces the value `g a < W` in binary using `c` bits (most significant first);
`acc` is the prefix announced so far. -/
def sendBits {m : Nat} (g : AliceInput nA nZ → Nat) (W : Nat)
    (cont : Nat → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m) :
    Nat → Nat → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m
  | 0, acc => if acc < W then cont acc else .leaf (.const false)
  | c + 1, acc =>
      .alice (fun a => decide (g a / 2 ^ c % 2 = 1))
        (sendBits g W cont c (2 * acc)) (sendBits g W cont c (2 * acc + 1))

/-- Number of bits used to announce a value in `[-R, R]`. -/
def valueBits (R : Nat) : Nat := Nat.log 2 (2 * R + 1) + 1

/-- Main node `(j, t)`: one local tree per kind of Cutting Planes step. -/
def mTree (S : SplitCNF nA nB nZ) (lines : Nat → CPLineq (nA + nB + nZ))
    (step : CPStep (nA + nB + nZ)) (R j : Nat) (t : Int) :
    LocalTree (AliceInput nA nZ) (BobInput nB nZ) nZ :=
  match step with
  | .axiomNonneg v => if v.val < nA then signLeaf t (lines j).rhs else signLeaf t 0
  | .axiomUpper v => if v.val < nA then signLeaf t (lines j).rhs else signLeaf t 0
  | .axiomClause c => if c ∈ S.clausesA then hJump R j 0 ((lines j).rhs - t) else signLeaf t 0
  | .add i₁ i₂ =>
      sendBits (fun a => (aliceVal (lines i₁) a.1 + R).toNat) (2 * R + 1)
        (fun v => .bob (fun b => decide (bobVal (lines i₁) b.1 b.2 + ((v : Int) - R) <
            (lines i₁).rhs))
          (mJump R i₂ (t - ((v : Int) - R))) (mJump R i₁ ((v : Int) - R)))
        (valueBits R) 0
  | .scale k i => if k = 0 then signLeaf t 0 else mJump R i (t / (k : Int))
  | .div d i => mJump R i ((d : Int) * t)

/-- Local tree at protocol node `i`. -/
def cpTreeAt (S : SplitCNF nA nB nZ) (lines : Nat → CPLineq (nA + nB + nZ))
    (steps : List (CPStep (nA + nB + nZ))) (R i : Nat) :
    LocalTree (AliceInput nA nZ) (BobInput nB nZ) nZ :=
  match decodeNode nZ R i with
  | .main j t => mTree S lines (steps.getD j (.scale 0 0)) R j t
  | .search j k T => hTree (lines j) R j k T

/-- **Krajíček's `CP*` protocol.** With `R = (nA + nB + nZ) * M`, each refutation step `j`
contributes `nZ * R` threshold-search nodes and `2 * R + 1` main nodes; the root is the main
node `(last step, 0)`. -/
def cpProto (S : SplitCNF nA nB nZ) (π : CPProof S.toCNF) (M : Nat) :
    DAGCommInterpProto (AliceInput nA nZ) (BobInput nB nZ) nZ :=
  { nodes := (List.range (π.steps.length * blockSize nZ ((nA + nB + nZ) * M))).map
      (cpTreeAt S (cpLine π) π.steps ((nA + nB + nZ) * M))
    root := encM nZ ((nA + nB + nZ) * M) (π.steps.length - 1) 0 }

/-! ## Section 8: Certification of the `CP*` Protocol -/

/-- A sign leaf is locally correct when the side it declares empty is indeed empty. -/
theorem signLeaf_ok {m : Nat} (pa : AliceInput nA nZ → Assignment m)
    (pb : BobInput nB nZ → Assignment m) (X : Nat → AliceInput nA nZ → Prop)
    (Y : Nat → BobInput nB nZ → Prop) (cur : Nat) (t thr : Int)
    (Xs : AliceInput nA nZ → Prop) (Ys : BobInput nB nZ → Prop)
    (hlt : t < thr → ∀ a, ¬ Xs a) (hge : thr ≤ t → ∀ b, ¬ Ys b) :
    LocalOK pa pb X Y cur (signLeaf t thr) Xs Ys := by
  unfold signLeaf
  split
  · rename_i h; simp only [LocalOK, LeafOK]; exact hlt h
  · rename_i h; simp only [LocalOK, LeafOK]; exact hge (by omega)

/-- Binary announcement is locally correct when every continuation is correct on the inputs
announcing its value. -/
theorem sendBits_ok {m : Nat} (pa : AliceInput nA nZ → Assignment m)
    (pb : BobInput nB nZ → Assignment m) (X : Nat → AliceInput nA nZ → Prop)
    (Y : Nat → BobInput nB nZ → Prop) (cur : Nat) (g : AliceInput nA nZ → Nat) (W : Nat)
    (cont : Nat → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m) (Ys : BobInput nB nZ → Prop) :
    ∀ (c acc : Nat) (Xs : AliceInput nA nZ → Prop),
      (∀ a, Xs a → g a / 2 ^ c = acc ∧ g a < W) →
      (∀ v, v < W → LocalOK pa pb X Y cur (cont v) (fun a => Xs a ∧ g a = v) Ys) →
      LocalOK pa pb X Y cur (sendBits g W cont c acc) Xs Ys := by
  intro c
  induction c with
  | zero =>
      intro acc Xs hX hcont
      simp only [sendBits]
      split
      · rename_i hacc
        refine LocalOK.mono _ (fun a ha => ⟨ha, ?_⟩) (fun b hb => hb) (hcont acc hacc)
        have := (hX a ha).1
        simpa only [Nat.pow_zero, Nat.div_one] using this
      · rename_i hacc
        simp only [LocalOK, LeafOK]
        intro a ha
        have h1 := (hX a ha).1
        have h2 := (hX a ha).2
        simp only [Nat.pow_zero, Nat.div_one] at h1
        omega
  | succ c ih =>
      intro acc Xs hX hcont
      have key : ∀ a, Xs a → g a / 2 ^ c = 2 * acc + g a / 2 ^ c % 2 := by
        intro a ha
        have h1 := (hX a ha).1
        have hdiv : g a / 2 ^ c / 2 = acc := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact h1
        have := Nat.div_add_mod (g a / 2 ^ c) 2
        omega
      refine ⟨ih (2 * acc) _ (fun a ha => ⟨?_, (hX a ha.1).2⟩)
          (fun v hv => LocalOK.mono _ (fun a ha => ⟨ha.1.1, ha.2⟩) (fun b hb => hb) (hcont v hv)),
        ih (2 * acc + 1) _ (fun a ha => ⟨?_, (hX a ha.1).2⟩)
          (fun v hv => LocalOK.mono _ (fun a ha => ⟨ha.1.1, ha.2⟩) (fun b hb => hb) (hcont v hv))⟩
      · have h2 : ¬ (g a / 2 ^ c % 2 = 1) := of_decide_eq_false ha.2
        have := key a ha.1
        omega
      · have h2 : g a / 2 ^ c % 2 = 1 := of_decide_eq_true ha.2
        have := key a ha.1
        omega

/-- Jumps to main nodes are locally correct (the target lies in an earlier block). -/
theorem mJump_ok (S : SplitCNF nA nB nZ) (lines : Nat → CPLineq (nA + nB + nZ)) (R i cur : Nat)
    (t' : Int) (Xs : AliceInput nA nZ → Prop) (Ys : BobInput nB nZ → Prop)
    (hX : ∀ a, Xs a → XM S (lines i) t' a) (hY : ∀ b, Ys b → YM S (lines i) t' b)
    (hbound : ∀ x, -(R : Int) ≤ aliceVal (lines i) x ∧ aliceVal (lines i) x ≤ R)
    (hcur : (i + 1) * blockSize nZ R ≤ cur) :
    LocalOK Prod.snd Prod.snd (cpX S lines R) (cpY S lines R) cur (mJump R i t') Xs Ys := by
  unfold mJump
  split
  · rename_i hlt
    simp only [LocalOK, LeafOK]
    intro a ha
    have h1 := (hX a ha).2
    have h2 := (hbound a.1).1
    omega
  · rename_i hlt
    have h1 : -(R : Int) ≤ min t' R := by omega
    have h2 : min t' (R : Int) ≤ R := by omega
    simp only [LocalOK, LeafOK]
    refine ⟨?_, fun a ha => ?_, fun b hb => ?_⟩
    · have hB : blockSize nZ R = nZ * R + (2 * R + 1) := rfl
      have hcur' : i * blockSize nZ R + blockSize nZ R ≤ cur := by rw [← Nat.succ_mul]; exact hcur
      unfold encM
      omega
    · unfold cpX
      rw [decodeNode_encM nZ R i h1 h2]
      refine ⟨(hX a ha).1, ?_⟩
      have := (hX a ha).2
      have := (hbound a.1).2
      omega
    · unfold cpY
      rw [decodeNode_encM nZ R i h1 h2]
      refine ⟨(hY b hb).1, ?_⟩
      have := (hY b hb).2
      omega

/-- Jumps to threshold-search nodes are locally correct. -/
theorem hJump_ok (S : SplitCNF nA nB nZ) (lines : Nat → CPLineq (nA + nB + nZ)) (R j k cur : Nat)
    (T : Int) (Xs : AliceInput nA nZ → Prop) (Ys : BobInput nB nZ → Prop)
    (hX : ∀ a, Xs a → XH S (lines j) k T a) (hY : ∀ b, Ys b → YH S (lines j) k T b)
    (hR : ∀ z, zSuf (lines j) k z ≤ R)
    (hcur : k < nZ → j * blockSize nZ R + (nZ - k) * R ≤ cur) :
    LocalOK Prod.snd Prod.snd (cpX S lines R) (cpY S lines R) cur (hJump R j k T) Xs Ys := by
  unfold hJump
  split
  · rename_i hT
    simp only [LocalOK, LeafOK]
    intro b hb
    have h1 := (hY b hb).2.2
    have h2 := zSuf_nonneg (hY b hb).2.1 k b.2
    omega
  · rename_i hT
    split
    · rename_i hRT
      simp only [LocalOK, LeafOK]
      intro a ha
      have h1 := (hX a ha).2.2
      have h2 := hR a.2
      omega
    · rename_i hRT
      split
      · rename_i hk
        have hT1 : 1 ≤ T.toNat := by omega
        have hT2 : T.toNat ≤ R := by omega
        have hTc : ((T.toNat : Nat) : Int) = T := Int.toNat_of_nonneg (by omega)
        simp only [LocalOK, LeafOK]
        refine ⟨?_, fun a ha => ?_, fun b hb => ?_⟩
        · have hc := hcur hk
          have hmul : (nZ - 1 - k) * R + R = (nZ - k) * R := by
            rw [← Nat.succ_mul]; congr 1; omega
          unfold encH
          omega
        · unfold cpX
          rw [decodeNode_encH nZ R j k T.toNat hk hT1 hT2, hTc]
          exact hX a ha
        · unfold cpY
          rw [decodeNode_encH nZ R j k T.toNat hk hT1 hT2, hTc]
          exact hY b hb
      · rename_i hk
        simp only [LocalOK, LeafOK]
        intro a ha
        have h1 := (hX a ha).2.2
        rw [zSuf_of_ge _ (by omega)] at h1
        omega

/-- Threshold-search nodes are locally correct on their rectangles. -/
theorem hTree_ok (S : SplitCNF nA nB nZ) (lines : Nat → CPLineq (nA + nB + nZ)) (R j k cur : Nat)
    (hk : k < nZ) (T : Int) (hR : ∀ k' z, zSuf (lines j) k' z ≤ R)
    (hcur : j * blockSize nZ R + (nZ - 1 - k) * R ≤ cur) :
    LocalOK Prod.snd Prod.snd (cpX S lines R) (cpY S lines R) cur (hTree (lines j) R j k T)
      (XH S (lines j) k T) (YH S (lines j) k T) := by
  have hcur' : k + 1 < nZ → j * blockSize nZ R + (nZ - (k + 1)) * R ≤ cur := by
    intro _
    have : nZ - (k + 1) = nZ - 1 - k := by omega
    rw [this]; exact hcur
  have hstep := fun z => zSuf_step (lines j) hk z
  unfold hTree
  simp only [hk, ↓reduceDIte]
  refine ⟨⟨?_, fun a ha => ?_, fun b hb => ?_⟩, ?_, ?_⟩
  · refine hJump_ok S lines R j (k + 1) cur T _ _ (fun a ha => ?_) (fun b hb => ?_) (hR (k + 1))
      hcur'
    · have h0 : a.2 ⟨k, hk⟩ = false := ha.2
      have h1 := ha.1
      refine ⟨h1.1, h1.2.1, ?_⟩
      have := hstep a.2
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Int.zero_add] at this
      have := h1.2.2
      omega
    · have h0 : b.2 ⟨k, hk⟩ = false := hb.2
      have h1 := hb.1
      refine ⟨h1.1, h1.2.1, ?_⟩
      have := hstep b.2
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Int.zero_add] at this
      have := h1.2.2
      omega
  · exact ha.2
  · exact hb.2
  · refine hJump_ok S lines R j (k + 1) cur T _ _ (fun a ha => ?_) (fun b hb => ?_) (hR (k + 1))
      hcur'
    · have h0 : a.2 ⟨k, hk⟩ = false := ha.2
      have h1 := ha.1
      refine ⟨h1.1, h1.2.1, ?_⟩
      have := hstep a.2
      simp only [h0, Bool.false_eq_true, ↓reduceIte, Int.zero_add] at this
      have := h1.2.2
      omega
    · have h0 : b.2 ⟨k, hk⟩ = true := hb.2
      have h1 := hb.1
      refine ⟨h1.1, h1.2.1, ?_⟩
      have := hstep b.2
      simp only [h0, ↓reduceIte] at this
      have := h1.2.2
      have := h1.2.1 ⟨k, hk⟩
      omega
  · refine hJump_ok S lines R j (k + 1) cur _ _ _ (fun a ha => ?_) (fun b hb => ?_) (hR (k + 1))
      hcur'
    · have h0 : a.2 ⟨k, hk⟩ = true := ha.2
      have h1 := ha.1
      refine ⟨h1.1, h1.2.1, ?_⟩
      have := hstep a.2
      simp only [h0, ↓reduceIte] at this
      have := h1.2.2
      omega
    · have h0 : b.2 ⟨k, hk⟩ = true := hb.2
      have h1 := hb.1
      refine ⟨h1.1, h1.2.1, ?_⟩
      have := hstep b.2
      simp only [h0, ↓reduceIte] at this
      have := h1.2.2
      omega

/-- If `X < ⌈r / d⌉` then `d * X < r` (for `d > 0`). -/
theorem mul_lt_of_lt_ceilDiv {X r : Int} {d : Nat} (hd : 0 < d) (h : X < ceilDiv r d) :
    (d : Int) * X < r := by
  unfold ceilDiv at h
  have hd' : (0 : Int) < d := by exact_mod_cast hd
  have h1 := Int.lt_ediv_add_one_mul_self (-r) hd'
  have h2 : (-r) / (d : Int) + 1 ≤ -X := by omega
  have h3 : ((-r) / (d : Int) + 1) * d ≤ (-X) * d := Int.mul_le_mul_of_nonneg_right h2 (by omega)
  rw [Int.neg_mul] at h3
  rw [Int.mul_comm]
  omega

/-- A line with all coefficients zero has left-hand side zero. -/
theorem lhs_eq_zero_of_coeffs {N : Nat} (L : CPLineq N) (h : ∀ i, L.coeffs i = 0)
    (w : Assignment N) : L.lhs w = 0 := by
  unfold CPLineq.lhs
  rw [intSum_congr (g := fun _ => (0 : Int)) (fun i _ => by simp only [h i, ite_self]),
    intSum_const, Int.mul_zero]

private theorem splitAssign_x00_ge {x : Assignment nA} {v : Fin (nA + nB + nZ)}
    (hA : ¬ v.val < nA) : splitAssign x (fun _ => false) (fun (_ : Fin nZ) => false) v = false := by
  simp only [splitAssign, hA, ↓reduceDIte]
  split <;> rfl

/-- Main nodes are locally correct on their rectangles, for every kind of Cutting Planes step. -/
theorem mTree_ok (S : SplitCNF nA nB nZ) (hpos : S.zPosOnlyInA) (π : CPProof S.toCNF)
    (M R : Nat) (hRdef : R = (nA + nB + nZ) * M) (hM : CPStarBound π M) (j : Nat)
    (hj : j < π.steps.length) (t : Int) (cur : Nat)
    (hcur : j * blockSize nZ R + nZ * R ≤ cur) :
    LocalOK Prod.snd Prod.snd (cpX S (cpLine π) R) (cpY S (cpLine π) R) cur
      (mTree S (cpLine π) π.steps[j] R j t) (XM S (cpLine π j) t) (YM S (cpLine π j) t) := by
  have hbnd : ∀ i, i < π.steps.length → ∀ w,
      -(R : Int) ≤ (cpLine π i).lhs w ∧ (cpLine π i).lhs w ≤ R := by
    intro i hi w; subst hRdef; exact lhs_bound _ M (hM i hi) w
  have hjump : ∀ i, i < j → ∀ (t' : Int) (Xs : AliceInput nA nZ → Prop)
      (Ys : BobInput nB nZ → Prop), (∀ a, Xs a → XM S (cpLine π i) t' a) →
      (∀ b, Ys b → YM S (cpLine π i) t' b) →
      LocalOK Prod.snd Prod.snd (cpX S (cpLine π) R) (cpY S (cpLine π) R) cur
        (mJump R i t') Xs Ys := by
    intro i hi t' Xs Ys hX hY
    refine mJump_ok S (cpLine π) R i cur t' Xs Ys hX hY (fun x => hbnd i (by omega) _) ?_
    have : (i + 1) * blockSize nZ R ≤ j * blockSize nZ R := Nat.mul_le_mul_right _ hi
    omega
  obtain ⟨hline, hval⟩ := cpLine_spec π j hj
  have hplen := prevLines_length π hj
  generalize hs : π.steps[j] = s at hline hval ⊢
  cases s with
  | axiomNonneg v =>
      simp only [CPStep.ineq] at hline
      have hL : ∀ w, (cpLine π j).lhs w = if w v then 1 else 0 := by
        intro w; rw [hline]; exact lhs_single v 1 0 w
      have hr : (cpLine π j).rhs = 0 := by rw [hline]
      simp only [mTree]
      split
      · rename_i hA
        refine signLeaf_ok _ _ _ _ cur t _ _ _ (fun hlt a ha => ?_) (fun hge b hb => ?_)
        · have h1 := ha.2
          unfold aliceVal at h1; rw [hL] at h1
          split at h1 <;> omega
        · have h1 := hb.2
          unfold bobVal at h1; rw [hL, splitAssign_at_x hA] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          omega
      · rename_i hA
        refine signLeaf_ok _ _ _ _ cur t _ _ _ (fun hlt a ha => ?_) (fun hge b hb => ?_)
        · have h1 := ha.2
          unfold aliceVal at h1; rw [hL, splitAssign_x00_ge hA] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          omega
        · have h1 := hb.2
          unfold bobVal at h1; rw [hL] at h1
          split at h1 <;> omega
  | axiomUpper v =>
      simp only [CPStep.ineq] at hline
      have hL : ∀ w, (cpLine π j).lhs w = if w v then -1 else 0 := by
        intro w; rw [hline]; exact lhs_single v (-1) (-1) w
      have hr : (cpLine π j).rhs = -1 := by rw [hline]
      simp only [mTree]
      split
      · rename_i hA
        refine signLeaf_ok _ _ _ _ cur t _ _ _ (fun hlt a ha => ?_) (fun hge b hb => ?_)
        · have h1 := ha.2
          unfold aliceVal at h1; rw [hL] at h1
          split at h1 <;> omega
        · have h1 := hb.2
          unfold bobVal at h1; rw [hL, splitAssign_at_x hA] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          omega
      · rename_i hA
        refine signLeaf_ok _ _ _ _ cur t _ _ _ (fun hlt a ha => ?_) (fun hge b hb => ?_)
        · have h1 := ha.2
          unfold aliceVal at h1; rw [hL, splitAssign_x00_ge hA] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          omega
        · have h1 := hb.2
          unfold bobVal at h1; rw [hL] at h1
          split at h1 <;> omega
  | axiomClause c =>
      simp only [CPStep.ineq] at hline
      have hc : c ∈ S.toCNF := of_decide_eq_true hval
      simp only [mTree]
      split
      · rename_i hA
        have hZN : ZNonneg (cpLine π j) := by
          intro k
          rw [hline]
          refine clauseLine_coeff_nonneg c _ (fun l hl hv => hpos c hA l hl ?_)
          rw [hv]; exact decide_eq_true (Nat.le_add_right (nA + nB) k.val)
        have hYc : ∀ i, isVarY nA nB nZ i = true → (cpLine π j).coeffs i = 0 := by
          intro i hi
          rw [hline]
          refine clauseLine_coeff_zero c i (fun l hl hv => ?_)
          have := List.all_eq_true.mp (S.onlyXZ c hA) l hl
          rw [hv, hi] at this; cases this
        refine hJump_ok S (cpLine π) R j 0 cur _ _ _ (fun a ha => ⟨ha.1, hZN, ?_⟩)
          (fun b hb => ⟨hb.1, hZN, ?_⟩) (fun z => ?_) (fun _ => by omega)
        · have hev := (CNF.eval_eq_true_iff _ _).mp ha.1 c hA
          have hcp := (CPLineq.eval_eq_true_iff _ _).mp (clauseToCPLineq_sound c _ hev)
          rw [← hline, lhs_split] at hcp
          rw [zSuf_zero]
          have := ha.2
          omega
        · rw [zSuf_zero, ← bobVal_indep_y _ hYc b.1]
          have := hb.2
          omega
        · have := (hbnd j hj (splitAssign (fun _ => false) (fun _ => false) (zMask 0 z))).2
          exact this
      · rename_i hA
        have hB : c ∈ S.clausesB := by
          rcases List.mem_append.mp hc with h | h
          · exact absurd h hA
          · exact h
        have hXc : ∀ i, isVarX nA nB nZ i = true → (cpLine π j).coeffs i = 0 := by
          intro i hi
          rw [hline]
          refine clauseLine_coeff_zero c i (fun l hl hv => ?_)
          have := List.all_eq_true.mp (S.onlyYZ c hB) l hl
          rw [hv, hi] at this; cases this
        refine signLeaf_ok _ _ _ _ cur t _ _ _ (fun hlt a ha => ?_) (fun hge b hb => ?_)
        · have h1 := ha.2
          rw [aliceVal_eq_zero _ hXc] at h1
          omega
        · have hev := (CNF.eval_eq_true_iff _ _).mp hb.1 c hB
          have hcp := (CPLineq.eval_eq_true_iff _ _).mp (clauseToCPLineq_sound c _ hev)
          rw [← hline] at hcp
          have h1 := hb.2
          unfold bobVal at h1
          omega
  | add i₁ i₂ =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hplen] at hval
      obtain ⟨hi₁, hi₂⟩ := hval
      simp only [CPStep.ineq, prevLines_getD π hi₁, prevLines_getD π hi₂] at hline
      have hα : ∀ x, aliceVal (cpLine π j) x = aliceVal (cpLine π i₁) x + aliceVal (cpLine π i₂) x :=
        fun x => by unfold aliceVal; rw [hline, lhs_add]
      have hβ : ∀ y z, bobVal (cpLine π j) y z = bobVal (cpLine π i₁) y z + bobVal (cpLine π i₂) y z :=
        fun y z => by unfold bobVal; rw [hline, lhs_add]
      have hr : (cpLine π j).rhs = (cpLine π i₁).rhs + (cpLine π i₂).rhs := by rw [hline]; rfl
      have hW : 2 * R + 1 < 2 ^ valueBits R := Nat.lt_pow_succ_log_self (by omega) _
      simp only [mTree]
      refine sendBits_ok _ _ _ _ cur _ (2 * R + 1) _ _ (valueBits R) 0 _ (fun a ha => ?_)
        (fun v hv => ?_)
      · have hb1 := hbnd i₁ (by omega) (splitAssign a.1 (fun _ => false) (fun _ => false))
        have hlt : (aliceVal (cpLine π i₁) a.1 + R).toNat < 2 * R + 1 := by
          unfold aliceVal; omega
        exact ⟨Nat.div_eq_of_lt (by omega), hlt⟩
      · refine ⟨hjump i₂ (by omega) _ _ _ (fun a ha => ⟨ha.1.1, ?_⟩) (fun b hb => ⟨hb.1.1, ?_⟩),
          hjump i₁ (by omega) _ _ _ (fun a ha => ⟨ha.1.1, ?_⟩) (fun b hb => ⟨hb.1.1, ?_⟩)⟩
        · have hb1 := hbnd i₁ (by omega) (splitAssign a.1 (fun _ => false) (fun _ => false))
          have hg : (aliceVal (cpLine π i₁) a.1 + R).toNat = v := ha.2
          have h2 := ha.1.2
          rw [hα] at h2
          unfold aliceVal at hg hb1 h2 ⊢
          omega
        · have hnb : ¬ (bobVal (cpLine π i₁) b.1 b.2 + ((v : Int) - R) < (cpLine π i₁).rhs) :=
            of_decide_eq_false hb.2
          have h2 := hb.1.2
          rw [hβ, hr] at h2
          omega
        · have hb1 := hbnd i₁ (by omega) (splitAssign a.1 (fun _ => false) (fun _ => false))
          have hg : (aliceVal (cpLine π i₁) a.1 + R).toNat = v := ha.2
          unfold aliceVal at hg hb1 ⊢
          omega
        · exact of_decide_eq_true hb.2
  | scale k i =>
      simp only [CPStep.isValid, decide_eq_true_eq, hplen] at hval
      simp only [CPStep.ineq, prevLines_getD π hval] at hline
      have hα : ∀ x, aliceVal (cpLine π j) x = (k : Int) * aliceVal (cpLine π i) x :=
        fun x => by unfold aliceVal; rw [hline, lhs_scale]
      have hβ : ∀ y z, bobVal (cpLine π j) y z = (k : Int) * bobVal (cpLine π i) y z :=
        fun y z => by unfold bobVal; rw [hline, lhs_scale]
      have hr : (cpLine π j).rhs = (k : Int) * (cpLine π i).rhs := by rw [hline]; rfl
      simp only [mTree]
      split
      · rename_i hk
        subst hk
        refine signLeaf_ok _ _ _ _ cur t _ _ _ (fun hlt a ha => ?_) (fun hge b hb => ?_)
        · have h1 := ha.2
          rw [hα] at h1
          simp only [Nat.cast_zero, Int.zero_mul] at h1
          omega
        · have h1 := hb.2
          rw [hβ, hr] at h1
          simp only [Nat.cast_zero, Int.zero_mul] at h1
          omega
      · rename_i hk
        have hk' : (0 : Int) < k := by omega
        refine hjump i hval _ _ _ (fun a ha => ⟨ha.1, ?_⟩) (fun b hb => ⟨hb.1, ?_⟩)
        · rw [Int.le_ediv_iff_mul_le hk', Int.mul_comm]
          have := ha.2
          rw [hα] at this
          exact this
        · have h1 := hb.2
          rw [hβ, hr] at h1
          have h2 : t / (k : Int) * k ≤ t := Int.ediv_mul_le t (by omega)
          by_contra hcon
          have h3 : (cpLine π i).rhs ≤ bobVal (cpLine π i) b.1 b.2 + t / (k : Int) := by omega
          have h4 := Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt hk')
          rw [Int.mul_add, Int.mul_comm (k : Int) (t / (k : Int))] at h4
          omega
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hplen,
        List.all_eq_true, beq_iff_eq] at hval
      obtain ⟨⟨hi, hd⟩, hdiv⟩ := hval
      simp only [CPStep.ineq, prevLines_getD π hi] at hline hdiv
      have hdiv' : ∀ v, (cpLine π i).coeffs v % (d : Int) = 0 :=
        fun v => hdiv v (List.mem_finRange v)
      have hα : ∀ x, (d : Int) * aliceVal (cpLine π j) x = aliceVal (cpLine π i) x :=
        fun x => by unfold aliceVal; rw [hline]; exact lhs_div d _ _ hdiv'
      have hβ : ∀ y z, (d : Int) * bobVal (cpLine π j) y z = bobVal (cpLine π i) y z :=
        fun y z => by unfold bobVal; rw [hline]; exact lhs_div d _ _ hdiv'
      have hr : (cpLine π j).rhs = ceilDiv (cpLine π i).rhs d := by rw [hline]; rfl
      simp only [mTree]
      have hd' : (0 : Int) ≤ d := by omega
      refine hjump i hi _ _ _ (fun a ha => ⟨ha.1, ?_⟩) (fun b hb => ⟨hb.1, ?_⟩)
      · rw [← hα]
        exact Int.mul_le_mul_of_nonneg_left ha.2 hd'
      · have h1 := hb.2
        rw [hr] at h1
        have h2 := mul_lt_of_lt_ceilDiv hd h1
        rw [Int.mul_add, hβ] at h2
        exact h2

/-- **Certification of Krajíček's `CP*` protocol.** If the shared variables occur only
positively in `A` and every coefficient of the refutation lies in `[-M, M]`, the protocol
solves the monotone interpolation game. -/
theorem cpProto_solves (S : SplitCNF nA nB nZ) (hpos : S.zPosOnlyInA) (π : CPProof S.toCNF)
    (M : Nat) (hM : CPStarBound π M) : SolvesMonoInterpGame S (cpProto S π M) := by
  let R := (nA + nB + nZ) * M
  have hbnd : ∀ i, i < π.steps.length → ∀ w,
      -(R : Int) ≤ (cpLine π i).lhs w ∧ (cpLine π i).lhs w ≤ R :=
    fun i hi w => lhs_bound _ M (hM i hi) w
  have hlen : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hB : 0 < blockSize nZ R := by unfold blockSize; omega
  refine ⟨cpX S (cpLine π) R, cpY S (cpLine π) R, fun c hc => ?_, ?_, ?_, ?_⟩
  · have hc' : c < π.steps.length * blockSize nZ R := by
      simpa only [cpProto, List.length_map, List.length_range] using hc
    have hnode : (cpProto S π M).nodes[c] = cpTreeAt S (cpLine π) π.steps R c := by
      simp only [cpProto, List.getElem_map, List.getElem_range]; rfl
    rw [hnode]
    have hjlt : c / blockSize nZ R < π.steps.length := (Nat.div_lt_iff_lt_mul hB).mpr hc'
    rcases decodeNode_spec nZ R c with ⟨j, k, T, hdec, hk, _, _, hj, hcur⟩ |
        ⟨j, t, hdec, _, _, hj, hcur⟩
    · unfold cpTreeAt cpX cpY
      rw [hdec]
      subst hj
      exact hTree_ok S (cpLine π) R _ k c hk T
        (fun k' z => (hbnd _ hjlt _).2) hcur
    · subst hj
      have hget : π.steps.getD (c / blockSize nZ R) (.scale 0 0) = π.steps[c / blockSize nZ R] := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
      unfold cpTreeAt cpX cpY
      simp only [hdec, hget]
      exact mTree_ok S hpos π M R rfl hM _ hjlt t c hcur
  · simp only [cpProto, List.length_map, List.length_range]
    rw [show (nA + nB + nZ) * M = R from rfl]
    have hB' : blockSize nZ R = nZ * R + (2 * R + 1) := rfl
    have : (π.steps.length - 1 + 1) * blockSize nZ R ≤ π.steps.length * blockSize nZ R :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    unfold encM
    omega
  · have hlast := π.last_contra
    simp only [CPLineq.isContradiction, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hlast
    intro a ha
    show cpX S (cpLine π) R (encM nZ R (π.steps.length - 1) 0) a
    unfold cpX
    rw [decodeNode_encM nZ R _ (by omega) (by omega)]
    refine ⟨ha, ?_⟩
    have hl1 : ∀ i, (cpLine π (π.steps.length - 1)).coeffs i = 0 :=
      fun i => hlast.1 i (List.mem_finRange i)
    unfold aliceVal
    rw [lhs_eq_zero_of_coeffs _ hl1]
  · have hlast := π.last_contra
    simp only [CPLineq.isContradiction, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hlast
    intro b hb
    show cpY S (cpLine π) R (encM nZ R (π.steps.length - 1) 0) b
    unfold cpY
    rw [decodeNode_encM nZ R _ (by omega) (by omega)]
    refine ⟨hb, ?_⟩
    have hl1 : ∀ i, (cpLine π (π.steps.length - 1)).coeffs i = 0 :=
      fun i => hlast.1 i (List.mem_finRange i)
    unfold bobVal
    rw [lhs_eq_zero_of_coeffs _ hl1]
    have := hlast.2
    simp only [cpLine] at this ⊢
    omega

/-- Cost and depth of a binary announcement whose continuations have cost `≤ K`, depth `≤ D`. -/
theorem sendBits_cost {m : Nat} (g : AliceInput nA nZ → Nat) (W : Nat)
    (cont : Nat → LocalTree (AliceInput nA nZ) (BobInput nB nZ) m) (K D : Nat)
    (hK : ∀ v, (cont v).cost ≤ K ∧ (cont v).depth ≤ D) :
    ∀ c acc, (sendBits g W cont c acc).cost + 1 ≤ 2 ^ c * (K + 1) ∧
      (sendBits g W cont c acc).depth ≤ c + D := by
  intro c
  induction c with
  | zero =>
      intro acc
      simp only [sendBits]
      split
      · have := hK acc; simp only [Nat.pow_zero, Nat.one_mul]; omega
      · simp only [LocalTree.cost, LocalTree.depth, Nat.pow_zero, Nat.one_mul]; omega
  | succ c ih =>
      intro acc
      have h1 := ih (2 * acc)
      have h2 := ih (2 * acc + 1)
      simp only [sendBits, LocalTree.cost, LocalTree.depth, Nat.pow_succ]
      refine ⟨?_, ?_⟩
      · have : 2 ^ c * 2 * (K + 1) = 2 ^ c * (K + 1) + 2 ^ c * (K + 1) := by
          rw [Nat.mul_assoc, Nat.two_mul, Nat.mul_add]
        omega
      · omega

/-- Every local tree of the `CP*` protocol has cost below `4 * (2 * R + 1)` and uses at most
`valueBits R + 1` bits. -/
theorem cpTreeAt_cost (S : SplitCNF nA nB nZ) (lines : Nat → CPLineq (nA + nB + nZ))
    (steps : List (CPStep (nA + nB + nZ))) (R i : Nat) :
    (cpTreeAt S lines steps R i).cost + 1 ≤ 4 * (2 * R + 1) ∧
    (cpTreeAt S lines steps R i).depth ≤ valueBits R + 1 := by
  have hmJ : ∀ i' t', (mJump (nA := nA) (nB := nB) (nZ := nZ) R i' t').cost = 0 ∧
      (mJump (nA := nA) (nB := nB) (nZ := nZ) R i' t').depth = 0 := by
    intro i' t'; unfold mJump; split <;> exact ⟨rfl, rfl⟩
  have hhJ : ∀ j k T, (hJump (nA := nA) (nB := nB) (nZ := nZ) R j k T).cost = 0 ∧
      (hJump (nA := nA) (nB := nB) (nZ := nZ) R j k T).depth = 0 := by
    intro j k T; unfold hJump
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
  have hsL : ∀ (t thr : Int), (signLeaf (nA := nA) (nB := nB) (nZ := nZ) (m := nZ) t thr).cost = 0 ∧
      (signLeaf (nA := nA) (nB := nB) (nZ := nZ) (m := nZ) t thr).depth = 0 := by
    intro t thr; unfold signLeaf; split <;> exact ⟨rfl, rfl⟩
  have hvb : 1 ≤ valueBits R := Nat.le_add_left 1 _
  unfold cpTreeAt
  split
  · rename_i j t _
    unfold mTree
    split
    · split
      · have := hsL t (lines j).rhs; omega
      · have := hsL t 0; omega
    · split
      · have := hsL t (lines j).rhs; omega
      · have := hsL t 0; omega
    · split
      · have := hhJ j 0 ((lines j).rhs - t); omega
      · have := hsL t 0; omega
    · rename_i i₁ i₂ _
      have hc := sendBits_cost (fun a => (aliceVal (lines i₁) a.1 + R).toNat) (2 * R + 1)
        (fun v => .bob (fun b => decide (bobVal (lines i₁) b.1 b.2 + ((v : Int) - R) <
            (lines i₁).rhs))
          (mJump R i₂ (t - ((v : Int) - R))) (mJump R i₁ ((v : Int) - R))) 1 1
        (fun v => by
          have h1 := hmJ i₂ (t - ((v : Int) - R))
          have h2 := hmJ i₁ ((v : Int) - R)
          simp only [LocalTree.cost, LocalTree.depth]; omega) (valueBits R) 0
      have hpow : 2 ^ valueBits R ≤ 2 * (2 * R + 1) := by
        unfold valueBits
        rw [Nat.pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      refine ⟨?_, hc.2⟩
      have : 2 ^ valueBits R * (1 + 1) ≤ 2 * (2 * R + 1) * 2 := Nat.mul_le_mul_right _ hpow
      omega
    · rename_i k i' _
      split
      · have := hsL t 0; omega
      · have := hmJ i' (t / (k : Int)); omega
    · rename_i d i' _
      have := hmJ i' ((d : Int) * t); omega
  · rename_i j k T _
    unfold hTree
    split
    · rename_i hk
      have h1 := hhJ j (k + 1) T
      have h2 := hhJ j (k + 1) (T - (lines j).coeffs (splitVarZ nA nB nZ ⟨k, hk⟩))
      simp only [LocalTree.cost, LocalTree.depth]
      omega
    · simp only [LocalTree.cost, LocalTree.depth]; omega

private theorem sum_map_le {γ : Type} (l : List γ) (f : γ → Nat) (K : Nat) (h : ∀ x ∈ l, f x ≤ K) :
    (l.map f).sum ≤ l.length * K := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.zero_le]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h x List.mem_cons_self
      have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

/-- **Krajíček's communication interpolation for bounded-coefficient Cutting Planes (`CP*`).**
Let `z` occur only positively in `A`, and let `π` be a Cutting Planes refutation of
`A(x, z) ∧ B(y, z)` with `S` lines whose coefficients all lie in `[-M, M]`. With
`R = (nA + nB + nZ) * M`, the protocol `cpProto S π M`
- solves the monotone interpolation game,
- has `S * (nZ * R + 2 * R + 1)` nodes, each using at most `log₂ (2 * R + 1) + 2` bits,
- has total cost at most `S * (nZ * R + 2 * R + 1) * (4 * (2 * R + 1))`,
and consequently there is a monotone interpolating circuit of at most that many gates. -/
theorem krajicek_cpStar_comm_interp (S : SplitCNF nA nB nZ) (hpos : S.zPosOnlyInA)
    (π : CPProof S.toCNF) (M : Nat) (hM : CPStarBound π M) :
    SolvesMonoInterpGame S (cpProto S π M) ∧
    (cpProto S π M).size = π.size * blockSize nZ ((nA + nB + nZ) * M) ∧
    (cpProto S π M).MaxBits (valueBits ((nA + nB + nZ) * M) + 1) ∧
    (cpProto S π M).totalCost ≤ π.size * blockSize nZ ((nA + nB + nZ) * M) *
      (4 * (2 * ((nA + nB + nZ) * M) + 1)) ∧
    ∃ I : MonotoneCircuit nZ, I.WellFormed ∧
      I.size ≤ π.size * (nZ * ((nA + nB + nZ) * M) + (2 * ((nA + nB + nZ) * M) + 1)) *
        (4 * (2 * ((nA + nB + nZ) * M) + 1)) ∧
      (∀ z, (∃ x, S.evalA x z = true) → I.eval z = true) ∧
      (∀ z, (∃ y, S.evalB y z = true) → I.eval z = false) := by
  have hsolve := cpProto_solves S hpos π M hM
  have hsize : (cpProto S π M).size = π.size * blockSize nZ ((nA + nB + nZ) * M) := by
    simp only [DAGCommInterpProto.size, cpProto, List.length_map, List.length_range,
      CPProof.size]
  have hbits : (cpProto S π M).MaxBits (valueBits ((nA + nB + nZ) * M) + 1) := by
    intro t ht
    simp only [cpProto, List.mem_map] at ht
    obtain ⟨i, _, rfl⟩ := ht
    exact (cpTreeAt_cost S _ _ _ i).2
  have hcost : (cpProto S π M).totalCost ≤ π.size * blockSize nZ ((nA + nB + nZ) * M) *
      (4 * (2 * ((nA + nB + nZ) * M) + 1)) := by
    unfold DAGCommInterpProto.totalCost
    rw [← hsize]
    unfold DAGCommInterpProto.size
    refine sum_map_le _ _ _ (fun t ht => ?_)
    simp only [cpProto, List.mem_map] at ht
    obtain ⟨i, _, rfl⟩ := ht
    have := (cpTreeAt_cost S (cpLine π) π.steps ((nA + nB + nZ) * M) i).1
    omega
  obtain ⟨hwf, hsz, hA, hB⟩ := krajicek_monotone_interpolation S _ hsolve
  exact ⟨hsolve, hsize, hbits, hcost, _, hwf, hsz ▸ hcost, hA, hB⟩

end PNP.KrajicekResAndCPCommInterp
