/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SemanticReadOnceNBPRectangleCore
import PNP.TreeEvalCatalyticSpace
import PNP.AlgebrizationBarrier
import Mathlib.Algebra.BigOperators.Fin

/-!
# EMP '18 `4`-Invertible `TreeEval` and `1-NBP` Lower Bounds (`2 ≤ h`)

This module formalizes the ternary `TreeEval` framework, `4`-invertible internal gates,
height threshold guards (`2 ≤ h`), explicit `h = 1` and `Bad` `4`-invertible counterexamples,
binary `T_4` `3`-pebble upper-bound contrasts, unconditional balanced tree-cut spine
extraction, and `1-NBP` size lower bounds following Edmonds, Medabalimi, and Pitassi (2018,
`doi:10.4230/LIPIcs.CCC.2018.15`):

1. **Ternary `GateTree`, `4`-Invertibility, and `TreeEvalTree` Bridge (`Section 1`):**
   Defines ternary leaf indices `LeafIdx h` (`3 ^ h` leaves), `GateTree k h` with explicit
   internal gates `Fin k → Fin k → Fin k → Fin k`, bottom-up evaluator `evalGateTree`, and an
   exact correspondence `evalTree_toTreeEvalTree` to `PNP.TreeEvalCatalyticSpace.TreeEvalTree`.
   Defines `IsFourInvertible` (every coordinate slice with the other two inputs and output
   fixed has preimage cardinality `≤ 4`) and constructs explicit `2`-invertible quadratic gates
   and `1`-invertible modular-sum gates over `ZMod p`.

2. **`2 ≤ h` Threshold Guard, `h = 1` Upper Bound, `Bad` `4`-Invertible Evasion & Binary `T_4`
   (`Section 2`):**
   Formalizes the EMP '18 Lemma 15 numerical guard `empLemma15Guard h := 512 < 2^(4h) * (9h)`,
   proving `¬ empLemma15Guard 1` (`144 ≤ 512`) and `2 ≤ h → empLemma15Guard h` (`4608 > 512`
   at `h = 2`).
   - Proves `h1_semantic_1nbp_upper_bound`: at `h = 1` (`3` leaves, `1` gate), any gate `F`
     admits an explicit `2 * k + 2`-vertex syntactic/semantic `1-NBP`.
   - Proves `sumMod_fourInvertible_evades_exp_lb`: `F(a, b, c) = (a + b + c) mod k` is
     `1`-invertible (`IsFourInvertible`) at every node yet admits an explicit
     `3 ^ h * k + 2`-vertex syntactic/semantic `1-NBP`, rigorously proving why rectangle
     avoidance (`¬Bad`) is necessary beyond `4`-invertibility alone.
   - Proves `binary_t4_three_pebble_contrast`: binary height-`4` trees (`TreeEvalTree 2 _ 3`)
     evaluate cleanly in `pebbleRun` using `≤ 3` registers (`O(k^3)` states vs. `k^4`),
     contrasting with ternary height-`h` trees.

3. **Unconditional Balanced Tree-Cut Spine Theorem & `4`-Invertible Fiber Bounds (`Section 3`):**
   Defines `IsBalancedCut h S` and proves `ternary_tree_balanced_cut_spine` by induction on `h`:
   every monotone leaf-by-leaf walk querying all `3 ^ h` leaves passes through a prefix `S`
   exhibiting `h` nested Red/White boundary levels (`IsBalancedCut h S`). Proves `4`-invertible
   fiber bounds (`≤ 4`) and establishes `empTreeEvalLB k n h := (k / (n ^ 26 * Nat.log2 k)) ^ h`
   with `(n ^ 26 * Nat.log2 k) ^ h` inside the outer `^ h` exponent.

4. **Honest Semantic & Syntactic `1-NBP` Lower Bounds (`Section 4`):**
   Defines the pure gate-tree rectangle-avoidance property `EMPNoLargeCutRectangle T target R`
   (depending solely on `(T, target, R)` and `IsBalancedCut`, never on the branching program)
   and proves cleanly without assumptions on `P`:
   - `emp18_syntactic_1nbp_treeEval_lb`: for `2 ≤ h`, every syntactic `1-NBP` solving
     `evalGateTree T = target` (querying all leaves on accepting walks) satisfies
     `empTreeEvalLB k n h ≤ P.numVertices` whenever `EMPNoLargeCutRectangle` bounds balanced
     cut rectangles to size `≤ acceptCount / empTreeEvalLB`.
   - `emp18_semantic_1nbp_k_ary_lb`: for arbitrary semantic `1-NBP`s (`IsSemanticReadOnceAccept`),
     summing over `(v, S)` gives `empTreeEvalLB k n h / 2 ^ (3 ^ h) ≤ P.numVertices`.
   Honest boundary: proving `∃ T` `4`-invertible satisfying `EMPNoLargeCutRectangle` via tensor
   switching over uniform `4`-invertible `[k]^3 → [k]` tables and lifting syntactic/`k`-ary cuts
   to unrestricted Boolean bit-level semantic `1-NBP` (`n^{26} * log_2 k` compression without the
   `2 ^ (3 ^ h)` factor) remain open outside the scope of this module.
-/

set_option autoImplicit false

namespace PNP.EMPFourInvertibleTreeEval1NBPLB

open scoped BigOperators
open PNP.SemanticReadOnce
open PNP.TreeEvalCatalyticSpace
open PNP.AlgebrizationBarrier

/-! ## Section 1: Ternary `GateTree`, `4`-Invertibility, and `TreeEvalTree` Bridge -/

/-- Recursive leaf index of a complete ternary (`3`-ary) tree of depth `h` (`3 ^ h` leaves). -/
def LeafIdx : Nat → Type
  | 0 => Unit
  | h + 1 => Fin 3 × LeafIdx h

/-- `Fintype` instance for `LeafIdx h`. -/
instance instFintypeLeafIdx : (h : Nat) → Fintype (LeafIdx h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 => @instFintypeProd (Fin 3) (LeafIdx h) _ (instFintypeLeafIdx h)

/-- `DecidableEq` instance for `LeafIdx h`. -/
instance instDecidableEqLeafIdx : (h : Nat) → DecidableEq (LeafIdx h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | h + 1 => @instDecidableEqProd (Fin 3) (LeafIdx h) _ (instDecidableEqLeafIdx h)

/-- Exact leaf cardinality `Fintype.card (LeafIdx h) = 3 ^ h`. -/
theorem card_leafIdx : ∀ h : Nat, Fintype.card (LeafIdx h) = 3 ^ h
  | 0 => rfl
  | h + 1 => by
      change Fintype.card (Fin 3 × LeafIdx h) = 3 ^ (h + 1)
      rw [Fintype.card_prod, Fintype.card_fin, card_leafIdx h, Nat.pow_succ']

/-- Canonical bijection `LeafIdx h ≃ Fin (3 ^ h)`. -/
def leafIdxEquiv : (h : Nat) → LeafIdx h ≃ Fin (3 ^ h)
  | 0 =>
      { toFun := fun _ => ⟨0, by decide⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun i => Fin.ext (Nat.lt_one_iff.mp i.isLt).symm }
  | h + 1 =>
      let eqh := leafIdxEquiv h
      { toFun := fun ⟨i, l⟩ =>
          ⟨i.1 * 3 ^ h + (eqh l).1, by
            have hl := (eqh l).isLt
            calc i.1 * 3 ^ h + (eqh l).1
                < i.1 * 3 ^ h + 3 ^ h := Nat.add_lt_add_left hl _
              _ = (i.1 + 1) * 3 ^ h := by ring
              _ ≤ 3 * 3 ^ h := Nat.mul_le_mul_right (3 ^ h) i.isLt
              _ = 3 ^ (h + 1) := Nat.pow_succ'.symm⟩
        invFun := fun idx =>
          let i : Fin 3 := ⟨idx.1 / 3 ^ h, by
            have hlt : idx.1 < 3 ^ h * 3 := by
              rw [Nat.mul_comm]
              simpa [Nat.pow_succ'] using idx.isLt
            exact Nat.div_lt_of_lt_mul hlt⟩
          let r : Fin (3 ^ h) := ⟨idx.1 % 3 ^ h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          (i, eqh.symm r)
        left_inv := fun ⟨i, l⟩ => by
          have hl := (eqh l).isLt
          have hpos : 0 < 3 ^ h := Nat.pow_pos (by decide)
          apply Prod.ext
          · apply Fin.ext
            change (i.1 * 3 ^ h + (eqh l).1) / 3 ^ h = i.1
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos,
              Nat.div_eq_of_lt hl, Nat.zero_add]
          · have hmod : (i.1 * 3 ^ h + (eqh l).1) % 3 ^ h = (eqh l).1 := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
            have hfin : (⟨(i.1 * 3 ^ h + (eqh l).1) % 3 ^ h,
                Nat.mod_lt _ hpos⟩ : Fin (3 ^ h)) = eqh l := Fin.ext hmod
            exact (congrArg eqh.symm hfin).trans (eqh.symm_apply_apply l)
        right_inv := fun idx => by
          apply Fin.ext
          have hdiv := Nat.div_add_mod idx.1 (3 ^ h)
          change (idx.1 / 3 ^ h) * 3 ^ h +
            (eqh (eqh.symm ⟨idx.1 % 3 ^ h, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)).1 = idx.1
          rw [eqh.apply_symm_apply]
          change (idx.1 / 3 ^ h) * 3 ^ h + idx.1 % 3 ^ h = idx.1
          rw [Nat.mul_comm]
          exact hdiv }

/-- Ternary gate tree of height `h` over alphabet `Fin k`, holding explicit ternary
gates `Fin k → Fin k → Fin k → Fin k` at each internal node. -/
inductive GateTree (k : Nat) : Nat → Type where
  -- Leaf position (`h = 0`), supplied by the input leaf assignment.
  | leaf : GateTree k 0
  -- Internal ternary gate combining three height-`h` subtrees.
  | node {h : Nat} (gate : Fin k → Fin k → Fin k → Fin k)
      (ch : Fin 3 → GateTree k h) : GateTree k (h + 1)

/-- Evaluate a `GateTree k h` on a leaf assignment `x : LeafIdx h → Fin k`. -/
def evalGateTree {k : Nat} : {h : Nat} → GateTree k h → (LeafIdx h → Fin k) → Fin k
  | 0, .leaf, x => x ()
  | _ + 1, .node gate ch, x =>
      gate
        (evalGateTree (ch 0) (fun l => x (0, l)))
        (evalGateTree (ch 1) (fun l => x (1, l)))
        (evalGateTree (ch 2) (fun l => x (2, l)))

/-- Convert a `(GateTree k h, x)` pair into a `PNP.TreeEvalCatalyticSpace.TreeEvalTree 3 (Fin k) h`. -/
def toTreeEvalTree {k : Nat} :
    {h : Nat} → GateTree k h → (LeafIdx h → Fin k) → TreeEvalTree 3 (Fin k) h
  | 0, .leaf, x => .leaf (x ())
  | _ + 1, .node gate ch, x =>
      .node (fun args => gate (args 0) (args 1) (args 2))
        (fun i => toTreeEvalTree (ch i) (fun l => x (i, l)))

/-- Exact semantic agreement between `evalTree (toTreeEvalTree T x)` and `evalGateTree T x`. -/
theorem evalTree_toTreeEvalTree {k : Nat} :
    ∀ {h : Nat} (T : GateTree k h) (x : LeafIdx h → Fin k),
      evalTree (toTreeEvalTree T x) = evalGateTree T x
  | 0, .leaf, _ => rfl
  | _ + 1, .node gate ch, x => by
      simp only [toTreeEvalTree, evalTree, evalGateTree,
        evalTree_toTreeEvalTree (ch 0), evalTree_toTreeEvalTree (ch 1),
        evalTree_toTreeEvalTree (ch 2)]

/-- Number of nodes in a complete ternary tree of depth `h` (`3^0 + 3^1 + ... + 3^h`). -/
def empNumNodes (h : Nat) : Nat := treeNodeCount 3 h

/-- Lower bound `3 ^ h ≤ empNumNodes h`. -/
theorem pow3_le_empNumNodes (h : Nat) : 3 ^ h ≤ empNumNodes h := by
  induction h with
  | zero => exact Nat.le_refl 1
  | succ h ih =>
      unfold empNumNodes at ih ⊢
      change 3 ^ (h + 1) ≤ 1 + 3 * treeNodeCount 3 h
      rw [Nat.pow_succ']
      calc 3 * 3 ^ h ≤ 3 * treeNodeCount 3 h := Nat.mul_le_mul_left 3 ih
        _ ≤ 1 + 3 * treeNodeCount 3 h := Nat.le_add_left _ 1

/-- EMP '18 `4`-invertibility of a ternary gate `F : Fin k → Fin k → Fin k → Fin k`:
fixing any two inputs and the output value determines the remaining third input up to at most
`4` values in `Fin k`. -/
def IsFourInvertible {k : Nat} (F : Fin k → Fin k → Fin k → Fin k) : Prop :=
  (∀ b c y : Fin k, (Finset.univ.filter fun a : Fin k => F a b c = y).card ≤ 4) ∧
  (∀ a c y : Fin k, (Finset.univ.filter fun b : Fin k => F a b c = y).card ≤ 4) ∧
  (∀ a b y : Fin k, (Finset.univ.filter fun c : Fin k => F a b c = y).card ≤ 4)

/-- Recursive `IsFourInvertible` predicate on all internal gates of a `GateTree k h`. -/
def GateTree.IsFourInvertibleTree {k : Nat} : {h : Nat} → GateTree k h → Prop
  | 0, .leaf => True
  | _ + 1, .node gate ch =>
      IsFourInvertible gate ∧ ∀ i : Fin 3, GateTree.IsFourInvertibleTree (ch i)

/-- Every `1`-invertible (Latin-cube) gate is automatically `4`-invertible. -/
theorem isFourInvertible_of_one {k : Nat} {F : Fin k → Fin k → Fin k → Fin k}
    (h1 : ∀ b c y, (Finset.univ.filter fun a => F a b c = y).card ≤ 1)
    (h2 : ∀ a c y, (Finset.univ.filter fun b => F a b c = y).card ≤ 1)
    (h3 : ∀ a b y, (Finset.univ.filter fun c => F a b c = y).card ≤ 1) :
    IsFourInvertible F :=
  ⟨fun b c y => le_trans (h1 b c y) (by decide),
   fun a c y => le_trans (h2 a c y) (by decide),
   fun a b y => le_trans (h3 a b y) (by decide)⟩

/-- Modular-sum ternary gate `(a + b + c) mod k` on `Fin k`. -/
def sumModGate (k : Nat) (hk : 1 ≤ k) : Fin k → Fin k → Fin k → Fin k :=
  fun a b c => ⟨(a.1 + b.1 + c.1) % k, Nat.mod_lt _ hk⟩

/-- Helper: addition with a common term modulo `k` is injective on `Fin k`. -/
private theorem add_mod_left_inj {k : Nat} {a1 a2 s y : Nat}
    (ha1 : a1 < k) (ha2 : a2 < k) (hm1 : (a1 + s) % k = y) (hm2 : (a2 + s) % k = y) :
    a1 = a2 := by
  let q1 := (a1 + s) / k
  let q2 := (a2 + s) / k
  have hd1 : k * q1 + y = a1 + s := hm1 ▸ Nat.div_add_mod (a1 + s) k
  have hd2 : k * q2 + y = a2 + s := hm2 ▸ Nat.div_add_mod (a2 + s) k
  rcases lt_trichotomy q1 q2 with hlt | hqeq | hgt
  · have hmul : k * (q1 + 1) ≤ k * q2 := Nat.mul_le_mul_left k hlt
    have hk_add : k * q1 + k = k * (q1 + 1) := by ring
    omega
  · rw [← hqeq] at hd2; omega
  · have hmul : k * (q2 + 1) ≤ k * q1 := Nat.mul_le_mul_left k hgt
    have hk_add : k * q2 + k = k * (q2 + 1) := by ring
    omega

/-- `sumModGate k hk` is `1`-invertible, hence `IsFourInvertible`. -/
theorem sumModGate_isFourInvertible (k : Nat) (hk : 1 ≤ k) :
    IsFourInvertible (sumModGate k hk) := by
  have h1 : ∀ b c y : Fin k,
      (Finset.univ.filter fun a : Fin k => sumModGate k hk a b c = y).card ≤ 1 := by
    intro b c y
    rw [Finset.card_le_one]
    intro a1 ha1 a2 ha2
    have h1 := (Finset.mem_filter.mp ha1).2
    have h2 := (Finset.mem_filter.mp ha2).2
    have hm1 : (a1.1 + (b.1 + c.1)) % k = y.1 := by
      rw [← Nat.add_assoc]; exact congrArg Fin.val h1
    have hm2 : (a2.1 + (b.1 + c.1)) % k = y.1 := by
      rw [← Nat.add_assoc]; exact congrArg Fin.val h2
    exact Fin.ext (add_mod_left_inj a1.isLt a2.isLt hm1 hm2)
  have h2 : ∀ a c y : Fin k,
      (Finset.univ.filter fun b : Fin k => sumModGate k hk a b c = y).card ≤ 1 := by
    intro a c y
    rw [Finset.card_le_one]
    intro b1 hb1 b2 hb2
    have e1 := (Finset.mem_filter.mp hb1).2
    have e2 := (Finset.mem_filter.mp hb2).2
    have hs1 : sumModGate k hk b1 a c = y := by
      apply Fin.ext
      change (b1.1 + a.1 + c.1) % k = y.1
      rw [show b1.1 + a.1 + c.1 = a.1 + b1.1 + c.1 by omega]
      exact congrArg Fin.val e1
    have hs2 : sumModGate k hk b2 a c = y := by
      apply Fin.ext
      change (b2.1 + a.1 + c.1) % k = y.1
      rw [show b2.1 + a.1 + c.1 = a.1 + b2.1 + c.1 by omega]
      exact congrArg Fin.val e2
    have hcard := h1 a c y
    rw [Finset.card_le_one] at hcard
    exact hcard b1 (Finset.mem_filter.mpr ⟨Finset.mem_univ b1, hs1⟩)
      b2 (Finset.mem_filter.mpr ⟨Finset.mem_univ b2, hs2⟩)
  have h3 : ∀ a b y : Fin k,
      (Finset.univ.filter fun c : Fin k => sumModGate k hk a b c = y).card ≤ 1 := by
    intro a b y
    rw [Finset.card_le_one]
    intro c1 hc1 c2 hc2
    have e1 := (Finset.mem_filter.mp hc1).2
    have e2 := (Finset.mem_filter.mp hc2).2
    have hs1 : sumModGate k hk c1 a b = y := by
      apply Fin.ext
      change (c1.1 + a.1 + b.1) % k = y.1
      rw [show c1.1 + a.1 + b.1 = a.1 + b.1 + c1.1 by omega]
      exact congrArg Fin.val e1
    have hs2 : sumModGate k hk c2 a b = y := by
      apply Fin.ext
      change (c2.1 + a.1 + b.1) % k = y.1
      rw [show c2.1 + a.1 + b.1 = a.1 + b.1 + c2.1 by omega]
      exact congrArg Fin.val e2
    have hcard := h1 a b y
    rw [Finset.card_le_one] at hcard
    exact hcard c1 (Finset.mem_filter.mpr ⟨Finset.mem_univ c1, hs1⟩)
      c2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c2, hs2⟩)
  exact isFourInvertible_of_one h1 h2 h3

/-- Helper evaluating the symmetric monic quadratic form over `ZMod (m + 1)`. -/
private def zmodQuadPoly (m : Nat) (α β γ a b c : ZMod (m + 1)) : ZMod (m + 1) :=
  a * a + b * b + c * c + α * a * b + β * b * c + γ * a * c

/-- Explicit prime-field monic-quadratic gate over `ZMod (m + 1)` (`IsPrimeModulus (m + 1)`):
`x^2 + y^2 + z^2 + α*x*y + β*y*z + γ*x*z`. -/
def quadFieldGate (m : Nat) (α β γ : ZMod (m + 1)) :
    Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) :=
  fun a b c => zmodQuadPoly m α β γ a b c

/-- Every monic quadratic equation `z^2 + B*z + C = 0` over prime field `ZMod (m + 1)` has at
most `2` distinct solutions (`≤ 2 ≤ 4`). -/
private theorem zmod_prime_quad_le_two (m : Nat)
    (hp : AlgebrizationBarrier.IsPrimeModulus (m + 1)) (B C : ZMod (m + 1)) :
    (Finset.univ.filter fun z : Fin (m + 1) =>
      let w : ZMod (m + 1) := z
      w * w + B * w + C = 0).card ≤ 2 := by
  classical
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun z =>
    let w : ZMod (m + 1) := z
    w * w + B * w + C = 0
  by_contra hlt
  rw [not_le] at hlt
  have hltS : 2 < S.card := hlt
  rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨r1, hr1⟩
  have hS1 : 2 ≤ (S.erase r1).card := by
    rw [Finset.card_erase_of_mem hr1]; omega
  rcases Finset.card_pos.mp (by omega : 0 < (S.erase r1).card) with ⟨r2, hr2⟩
  have hr2S : r2 ∈ S := Finset.mem_of_mem_erase hr2
  have hne12 : r2 ≠ r1 := Finset.ne_of_mem_erase hr2
  have hS2 : 1 ≤ ((S.erase r1).erase r2).card := by
    rw [Finset.card_erase_of_mem hr2]; omega
  rcases Finset.card_pos.mp hS2 with ⟨r3, hr3⟩
  have hr3_er1 : r3 ∈ S.erase r1 := Finset.mem_of_mem_erase hr3
  have hr3S : r3 ∈ S := Finset.mem_of_mem_erase hr3_er1
  have hne13 : r3 ≠ r1 := Finset.ne_of_mem_erase hr3_er1
  have hne23 : r3 ≠ r2 := Finset.ne_of_mem_erase hr3
  let z1 : ZMod (m + 1) := r1
  let z2 : ZMod (m + 1) := r2
  let z3 : ZMod (m + 1) := r3
  have hq1 : z1 * z1 + B * z1 + C = 0 := (Finset.mem_filter.mp hr1).2
  have hq2 : z2 * z2 + B * z2 + C = 0 := (Finset.mem_filter.mp hr2S).2
  have hq3 : z3 * z3 + B * z3 + C = 0 := (Finset.mem_filter.mp hr3S).2
  have hd12 : (z2 - z1) * (z2 + z1 + B) = 0 := by
    calc (z2 - z1) * (z2 + z1 + B)
        = (z2 * z2 + B * z2 + C) - (z1 * z1 + B * z1 + C) := by ring
      _ = 0 - 0 := by rw [hq2, hq1]
      _ = 0 := sub_self 0
  have hd13 : (z3 - z1) * (z3 + z1 + B) = 0 := by
    calc (z3 - z1) * (z3 + z1 + B)
        = (z3 * z3 + B * z3 + C) - (z1 * z1 + B * z1 + C) := by ring
      _ = 0 - 0 := by rw [hq3, hq1]
      _ = 0 := sub_self 0
  have hz12 : z2 + z1 + B = 0 :=
    (zmod_mul_eq_zero hp _ _ hd12).resolve_left (sub_ne_zero.mpr hne12)
  have hz13 : z3 + z1 + B = 0 :=
    (zmod_mul_eq_zero hp _ _ hd13).resolve_left (sub_ne_zero.mpr hne13)
  have hdiff : z3 - z2 = 0 := by
    calc z3 - z2 = (z3 + z1 + B) - (z2 + z1 + B) := by ring
      _ = 0 - 0 := by rw [hz13, hz12]
      _ = 0 := sub_self 0
  exact hne23 (sub_eq_zero.mp hdiff)

/-- Every `quadFieldGate m α β γ` (`IsPrimeModulus (m + 1)`) is `2`-invertible in all three
coordinates, hence `IsFourInvertible`. -/
theorem quadFieldGate_isFourInvertible (m : Nat)
    (hp : AlgebrizationBarrier.IsPrimeModulus (m + 1)) (α β γ : ZMod (m + 1)) :
    IsFourInvertible (quadFieldGate m α β γ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro b c y
    let yb : ZMod (m + 1) := b
    let zc : ZMod (m + 1) := c
    let wy : ZMod (m + 1) := y
    let S : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun a => quadFieldGate m α β γ a b c = y
    let T : Finset (Fin (m + 1)) := Finset.univ.filter fun x =>
      let w : ZMod (m + 1) := x
      w * w + (α * yb + γ * zc) * w + (yb * yb + zc * zc + β * yb * zc - wy) = 0
    have hsub : S ⊆ T := by
      intro x hx
      have hfx : quadFieldGate m α β γ x b c = y := (Finset.mem_filter.mp hx).2
      let w : ZMod (m + 1) := x
      have hval : w * w + yb * yb + zc * zc + α * w * yb + β * yb * zc + γ * w * zc = wy := hfx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change w * w + (α * yb + γ * zc) * w + (yb * yb + zc * zc + β * yb * zc - wy) = 0
      calc w * w + (α * yb + γ * zc) * w + (yb * yb + zc * zc + β * yb * zc - wy)
          = (w * w + yb * yb + zc * zc + α * w * yb + β * yb * zc + γ * w * zc) - wy := by ring
        _ = 0 := by rw [hval, sub_self]
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (zmod_prime_quad_le_two m hp _ _) (by decide))
  · intro a c y
    let xa : ZMod (m + 1) := a
    let zc : ZMod (m + 1) := c
    let wy : ZMod (m + 1) := y
    let S : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun b => quadFieldGate m α β γ a b c = y
    let T : Finset (Fin (m + 1)) := Finset.univ.filter fun x =>
      let w : ZMod (m + 1) := x
      w * w + (α * xa + β * zc) * w + (xa * xa + zc * zc + γ * xa * zc - wy) = 0
    have hsub : S ⊆ T := by
      intro x hx
      have hfx : quadFieldGate m α β γ a x c = y := (Finset.mem_filter.mp hx).2
      let w : ZMod (m + 1) := x
      have hval : xa * xa + w * w + zc * zc + α * xa * w + β * w * zc + γ * xa * zc = wy := hfx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change w * w + (α * xa + β * zc) * w + (xa * xa + zc * zc + γ * xa * zc - wy) = 0
      calc w * w + (α * xa + β * zc) * w + (xa * xa + zc * zc + γ * xa * zc - wy)
          = (xa * xa + w * w + zc * zc + α * xa * w + β * w * zc + γ * xa * zc) - wy := by ring
        _ = 0 := by rw [hval, sub_self]
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (zmod_prime_quad_le_two m hp _ _) (by decide))
  · intro a b y
    let xa : ZMod (m + 1) := a
    let yb : ZMod (m + 1) := b
    let wy : ZMod (m + 1) := y
    let S : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun c => quadFieldGate m α β γ a b c = y
    let T : Finset (Fin (m + 1)) := Finset.univ.filter fun x =>
      let w : ZMod (m + 1) := x
      w * w + (β * yb + γ * xa) * w + (xa * xa + yb * yb + α * xa * yb - wy) = 0
    have hsub : S ⊆ T := by
      intro x hx
      have hfx : quadFieldGate m α β γ a b x = y := (Finset.mem_filter.mp hx).2
      let w : ZMod (m + 1) := x
      have hval : xa * xa + yb * yb + w * w + α * xa * yb + β * yb * w + γ * xa * w = wy := hfx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change w * w + (β * yb + γ * xa) * w + (xa * xa + yb * yb + α * xa * yb - wy) = 0
      calc w * w + (β * yb + γ * xa) * w + (xa * xa + yb * yb + α * xa * yb - wy)
          = (xa * xa + yb * yb + w * w + α * xa * yb + β * yb * w + γ * xa * w) - wy := by ring
        _ = 0 := by rw [hval, sub_self]
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (zmod_prime_quad_le_two m hp _ _) (by decide))

/-! ## Section 2: `2 ≤ h` Threshold, `h = 1` Upper Bound, `sumMod` Evasion & Binary `T_4` -/

/-- Exact EMP '18 Lemma 15 numerical threshold condition: `512 < 2 ^ (4 * h) * (9 * h)`. -/
def empLemma15Guard (h : Nat) : Prop :=
  512 < 2 ^ (4 * h) * (9 * h)

/-- Lemma 15 guard FAILS at `h = 1` (`2^4 * 9 = 144 ≤ 512`). -/
theorem empLemma15Guard_false_at_one : ¬ empLemma15Guard 1 := by
  unfold empLemma15Guard
  norm_num

/-- Lemma 15 guard HOLDS for all `2 ≤ h` (`2^8 * 18 = 4608 > 512` at `h = 2`). -/
theorem empLemma15Guard_of_two_le {h : Nat} (hh : 2 ≤ h) : empLemma15Guard h := by
  unfold empLemma15Guard
  have hpow : 2 ^ (4 * 2) ≤ 2 ^ (4 * h) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hmul : 9 * 2 ≤ 9 * h := by omega
  have h2 : 512 < 2 ^ (4 * 2) * (9 * 2) := by norm_num
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul hpow hmul)

/-- Constructive `2 * k + 2`-vertex syntactic/semantic `1-NBP` for any depth-`1` (`3`-leaf)
ternary gate `F : Fin k → Fin k → Fin k → Fin k`:
- reads `x₀ = a` into `mid1 a` (`k` states);
- reads `x₁ = b` and guesses `c` with `F a b c = target` into `mid2 c` (`k` states);
- reads `x₂ = c` into `accept`. -/
def h1GateNBP {k : Nat} (F : Fin k → Fin k → Fin k → Fin k) (target : Fin k) :
    SemanticNBP 3 k where
  numVertices := 2 * k + 2
  start := ⟨0, by omega⟩
  accept := ⟨1, by omega⟩
  edges :=
    let l1 : List (NBPEdge (2 * k + 2) 3 k) :=
      (List.finRange k).map fun a =>
        ⟨⟨0, by omega⟩, ⟨2 + a.1, by omega⟩, ⟨0, by decide⟩, a⟩
    let l2 : List (NBPEdge (2 * k + 2) 3 k) :=
      (List.finRange k).flatMap fun a =>
        (List.finRange k).flatMap fun b =>
          (List.finRange k).filterMap fun c =>
            if F a b c = target then
              some ⟨⟨2 + a.1, by omega⟩, ⟨2 + k + c.1, by omega⟩, ⟨1, by decide⟩, b⟩
            else none
    let l3 : List (NBPEdge (2 * k + 2) 3 k) :=
      (List.finRange k).map fun c =>
        ⟨⟨2 + k + c.1, by omega⟩, ⟨1, by omega⟩, ⟨2, by decide⟩, c⟩
    l1 ++ l2 ++ l3

/-- Edge characterization for `h1GateNBP`. -/
private theorem mem_h1GateNBP_edges {k : Nat} (F : Fin k → Fin k → Fin k → Fin k)
    (target : Fin k) (e : NBPEdge (2 * k + 2) 3 k)
    (he : e ∈ (h1GateNBP F target).edges) :
    (e.src.1 = 0 ∧ ∃ a : Fin k, e.dst.1 = 2 + a.1 ∧ e.var = 0 ∧ e.val = a) ∨
    (∃ a b c : Fin k, e.src.1 = 2 + a.1 ∧ e.dst.1 = 2 + k + c.1 ∧
      e.var = 1 ∧ e.val = b ∧ F a b c = target) ∨
    (∃ c : Fin k, e.src.1 = 2 + k + c.1 ∧ e.dst.1 = 1 ∧ e.var = 2 ∧ e.val = c) := by
  change e ∈ _ at he
  dsimp only [h1GateNBP] at he
  rcases List.mem_append.mp he with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨a, _, rfl⟩
      exact Or.inl ⟨rfl, a, rfl, rfl, rfl⟩
    · rcases List.mem_flatMap.mp h2 with ⟨a, _, ha⟩
      rcases List.mem_flatMap.mp ha with ⟨b, _, hb⟩
      rcases List.mem_filterMap.mp hb with ⟨c, _, hc⟩
      by_cases hf : F a b c = target
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)] at hc
        cases hc
        exact Or.inr (Or.inl ⟨a, b, c, rfl, rfl, rfl, rfl, hf⟩)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)] at hc
        cases hc
  · rcases List.mem_map.mp h3 with ⟨c, _, rfl⟩
    exact Or.inr (Or.inr ⟨c, rfl, rfl, rfl, rfl⟩)

/-- **Depth `h = 1` Upper Bound (`h1_semantic_1nbp_upper_bound`):**
For ANY `3`-leaf gate `F : Fin k → Fin k → Fin k → Fin k` (`4`-invertible or arbitrary),
`h1GateNBP F target` computes `F (x 0) (x 1) (x 2) = target` as a syntactic and semantic
read-once `1-NBP` using only `2 * k + 2` vertices. -/
theorem h1_semantic_1nbp_upper_bound {k : Nat} (F : Fin k → Fin k → Fin k → Fin k)
    (target : Fin k) :
    let P := h1GateNBP F target
    P.numVertices = 2 * k + 2 ∧
    IsSyntacticReadOnce P ∧
    IsSemanticReadOnceAccept P ∧
    Accepts P (fun x : Fin 3 → Fin k => decide (F (x 0) (x 1) (x 2) = target)) := by
  intro P
  have hlayer : ∀ e ∈ P.edges,
      (e.src.1 = 0 ∧ 2 ≤ e.dst.1 ∧ e.dst.1 < 2 + k ∧ e.var.1 = 0) ∨
      (2 ≤ e.src.1 ∧ e.src.1 < 2 + k ∧ 2 + k ≤ e.dst.1 ∧ e.var.1 = 1) ∨
      (2 + k ≤ e.src.1 ∧ e.dst.1 = 1 ∧ e.var.1 = 2) := by
    intro e he
    rcases mem_h1GateNBP_edges F target e he with h1 | h2 | h3
    · rcases h1 with ⟨hs, a, hd, hv, _⟩
      exact Or.inl ⟨hs, by omega, by omega, congrArg Fin.val hv⟩
    · rcases h2 with ⟨a, b, c, hs, hd, hv, _⟩
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega, congrArg Fin.val hv⟩)
    · rcases h3 with ⟨c, hs, hd, hv, _⟩
      exact Or.inr (Or.inr ⟨by omega, hd, congrArg Fin.val hv⟩)
  have hwalk_inc : ∀ {u v : Fin P.numVertices} {p : List (NBPEdge P.numVertices 3 k)},
      IsWalkFrom P u v p →
      (p.map (fun e => e.var.1)).Pairwise (· < ·) := by
    have hvar_lt : ∀ {a b : NBPEdge P.numVertices 3 k},
        a ∈ P.edges → b ∈ P.edges → a.dst = b.src → a.var.1 < b.var.1 := by
      intro a b ha hb hab
      have heq : a.dst.1 = b.src.1 := congrArg Fin.val hab
      rcases hlayer a ha with ha1 | ha2 | ha3 <;> rcases hlayer b hb with hb1 | hb2 | hb3 <;>
        omega
    intro u v p
    induction p generalizing u with
    | nil =>
        intro _
        exact List.Pairwise.nil
    | cons e0 rest ih =>
        intro hp
        rcases hp with ⟨hmem, _, hrest⟩
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih hrest⟩
        intro x hx
        rcases List.mem_map.mp hx with ⟨e', he', rfl⟩
        have hlt_hd : ∀ {w : Fin P.numVertices} {q : List (NBPEdge P.numVertices 3 k)}
            {prev : NBPEdge P.numVertices 3 k},
            prev ∈ P.edges → IsWalkFrom P prev.dst w q →
            ∀ e'' ∈ q, prev.var.1 < e''.var.1 := by
          intro w q
          induction q generalizing w with
          | nil => intro _ _ _ _ heq; cases heq
          | cons e1 q1 ihq =>
              intro prev hprev hwalk e'' he''
              rcases hwalk with ⟨hm1, hs1, hrest1⟩
              have hlt01 : prev.var.1 < e1.var.1 := hvar_lt hprev hm1 hs1.symm
              rcases List.mem_cons.mp he'' with rfl | he_tail
              · exact hlt01
              · exact lt_trans hlt01 (ihq hm1 hrest1 e'' he_tail)
        exact hlt_hd hmem hrest e' he'
  have hsyn : IsSyntacticReadOnce P := by
    intro v p hp
    unfold PathReadOnce
    have hpw := hwalk_inc hp
    have hnod : (p.map (fun e => e.var.1)).Nodup := hpw.nodup
    have hmap : (p.map (fun e => e.var)).map Fin.val = p.map (fun e => e.var.1) := by
      simp [List.map_map]
    rw [← hmap] at hnod
    exact List.Nodup.of_map Fin.val hnod
  refine ⟨rfl, hsyn, isAllReachable_implies_accept (isSyntacticReadOnce_implies_allReachable hsyn),
    fun x => ?_⟩
  constructor
  · intro hdec
    have hF : F (x 0) (x 1) (x 2) = target := decide_eq_true_eq.mp hdec
    have hk_pos : 0 < k := target.pos
    let e1 : NBPEdge (h1GateNBP F target).numVertices 3 k :=
      ⟨⟨0, show 0 < 2 * k + 2 by omega⟩,
       ⟨2 + (x 0).1, show 2 + (x 0).1 < 2 * k + 2 by have := (x 0).isLt; omega⟩,
       ⟨0, by decide⟩, x 0⟩
    let e2 : NBPEdge (h1GateNBP F target).numVertices 3 k :=
      ⟨⟨2 + (x 0).1, show 2 + (x 0).1 < 2 * k + 2 by have := (x 0).isLt; omega⟩,
       ⟨2 + k + (x 2).1, show 2 + k + (x 2).1 < 2 * k + 2 by have := (x 2).isLt; omega⟩,
       ⟨1, by decide⟩, x 1⟩
    let e3 : NBPEdge (h1GateNBP F target).numVertices 3 k :=
      ⟨⟨2 + k + (x 2).1, show 2 + k + (x 2).1 < 2 * k + 2 by have := (x 2).isLt; omega⟩,
       ⟨1, show 1 < 2 * k + 2 by omega⟩,
       ⟨2, by decide⟩, x 2⟩
    have hm1 : e1 ∈ (h1GateNBP F target).edges := by
      unfold h1GateNBP
      apply List.mem_append_left; apply List.mem_append_left
      exact List.mem_map.mpr ⟨x 0, List.mem_finRange _, rfl⟩
    have hm2 : e2 ∈ (h1GateNBP F target).edges := by
      unfold h1GateNBP
      apply List.mem_append_left; apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨x 0, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨x 1, List.mem_finRange _,
        List.mem_filterMap.mpr ⟨x 2, List.mem_finRange _, ?_⟩⟩⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hF)]
      rfl
    have hm3 : e3 ∈ (h1GateNBP F target).edges := by
      unfold h1GateNBP
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨x 2, List.mem_finRange _, rfl⟩
    refine ⟨[e1, e2, e3], ⟨hm1, rfl, hm2, rfl, hm3, rfl, rfl⟩, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he2
    · rfl
    · rcases List.mem_cons.mp he2 with rfl | he3
      · rfl
      · rcases List.mem_cons.mp he3 with rfl | hnil
        · rfl
        · cases hnil
  · rintro ⟨p, hw, hc⟩
    cases p with
    | nil => cases hw.symm
    | cons e1 r1 =>
        rcases hw with ⟨hm1, hs1, hw1⟩
        rcases mem_h1GateNBP_edges F target e1 hm1 with ⟨_, a, ha_d, hv1, hval1⟩ |
            ⟨a, _, _, hs_a, _⟩ | ⟨c, hs_c, _⟩
        · cases r1 with
          | nil =>
              have h1 : (1 : Nat) = 2 + a.1 := (congrArg Fin.val hw1.symm).trans ha_d
              omega
          | cons e2 r2 =>
              rcases hw1 with ⟨hm2, hs2, hw2⟩
              have he2_src : e2.src.1 = 2 + a.1 :=
                (congrArg Fin.val hs2).trans ha_d
              rcases mem_h1GateNBP_edges F target e2 hm2 with ⟨h0, _⟩ |
                  ⟨a', b, c, hs_a', hc_d, hv2, hval2, hF⟩ | ⟨c', hs_c', _⟩
              · omega
              · have ha_eq : a' = a := Fin.ext (by omega)
                cases r2 with
                | nil =>
                    have h1 : (1 : Nat) = 2 + k + c.1 := (congrArg Fin.val hw2.symm).trans hc_d
                    omega
                | cons e3 r3 =>
                    rcases hw2 with ⟨hm3, hs3, hw3⟩
                    have he3_src : e3.src.1 = 2 + k + c.1 :=
                      (congrArg Fin.val hs3).trans hc_d
                    rcases mem_h1GateNBP_edges F target e3 hm3 with ⟨h0, _⟩ |
                        ⟨_, _, _, hs_2, _⟩ | ⟨c', hs_c', hd_c', hv3, hval3⟩
                    · omega
                    · omega
                    · have hx0 : x 0 = a := by
                        have := hc e1 List.mem_cons_self
                        simpa [hv1, hval1] using this
                      have hx1 : x 1 = b := by
                        have := hc e2 (List.mem_cons_of_mem _ List.mem_cons_self)
                        simpa [hv2, hval2] using this
                      have hx2 : x 2 = c := by
                        have := hc e3 (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ List.mem_cons_self))
                        have hc_eq : c' = c := Fin.ext (by omega)
                        rw [hc_eq] at hval3
                        simpa [hv3, hval3] using this
                      rw [decide_eq_true_eq, hx0, hx1, hx2, ← ha_eq]
                      exact hF
              · omega
        · have h0 : (0 : Nat) = 2 + a.1 := (congrArg Fin.val hs1).symm.trans hs_a
          omega
        · have h0 : (0 : Nat) = 2 + k + c.1 := (congrArg Fin.val hs1).symm.trans hs_c
          omega

/-- Uniform modular-sum ternary tree `sumModTree k hk h` where every internal node uses
`sumModGate k hk`. -/
def sumModTree (k : Nat) (hk : 1 ≤ k) : (h : Nat) → GateTree k h
  | 0 => .leaf
  | h + 1 => .node (sumModGate k hk) (fun _ => sumModTree k hk h)

/-- Every gate in `sumModTree k hk h` is `IsFourInvertible`. -/
theorem sumModTree_isFourInvertible (k : Nat) (hk : 1 ≤ k) :
    ∀ h : Nat, (sumModTree k hk h).IsFourInvertibleTree
  | 0 => trivial
  | h + 1 => ⟨sumModGate_isFourInvertible k hk, fun _ => sumModTree_isFourInvertible k hk h⟩

/-- Helper lemma: `(a % k + b % k + c % k) % k = (a + b + c) % k`. -/
private theorem add3_mod_eq (a b c k : Nat) :
    (a % k + b % k + c % k) % k = (a + b + c) % k := by
  rw [Nat.add_mod (a % k + b % k) (c % k), Nat.mod_mod_of_dvd _ (dvd_refl k),
    ← Nat.add_mod a b k, ← Nat.add_mod]

/-- Evaluating `sumModTree k hk h` yields `(∑ l : LeafIdx h, (x l).1) % k`. -/
theorem evalGateTree_sumModTree (k : Nat) (hk : 1 ≤ k) :
    ∀ {h : Nat} (x : LeafIdx h → Fin k),
      (evalGateTree (sumModTree k hk h) x).1 = (∑ l : LeafIdx h, (x l).1) % k
  | 0, x => by
      change (x ()).1 = (x ()).1 % k
      exact (Nat.mod_eq_of_lt (x ()).isLt).symm
  | h + 1, x => by
      have ih0 := evalGateTree_sumModTree k hk (fun l => x (0, l))
      have ih1 := evalGateTree_sumModTree k hk (fun l => x (1, l))
      have ih2 := evalGateTree_sumModTree k hk (fun l => x (2, l))
      change ((evalGateTree (sumModTree k hk h) (fun l => x (0, l))).1 +
        (evalGateTree (sumModTree k hk h) (fun l => x (1, l))).1 +
        (evalGateTree (sumModTree k hk h) (fun l => x (2, l))).1) % k =
        (∑ p : Fin 3 × LeafIdx h, (x p).1) % k
      rw [ih0, ih1, ih2, add3_mod_eq]
      have hsum : (∑ p : Fin 3 × LeafIdx h, (x p).1) =
          (∑ l : LeafIdx h, (x (0, l)).1) + (∑ l : LeafIdx h, (x (1, l)).1) +
            (∑ l : LeafIdx h, (x (2, l)).1) := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_three]
      rw [hsum]

/-- Edge list helper for `sumModNBP`, separated cleanly so `edges` unfolds without expanding
`SemanticNBP.numVertices`. -/
private def sumModEdges (m k : Nat) (hk : 1 ≤ k) (target : Fin k) : List (NBPEdge (m * k + 2) m k) :=
  if hm1 : m = 1 then
    [⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, target⟩]
  else if hm2 : 2 ≤ m then
    let initEdges : List (NBPEdge (m * k + 2) m k) :=
      (List.finRange k).map fun v =>
        ⟨⟨0, by omega⟩, ⟨2 + v.1, by
          have hv := v.isLt
          have hm_pos : 0 < m := by omega
          have hkm : k ≤ m * k := Nat.le_mul_of_pos_left k hm_pos
          omega⟩, ⟨0, by omega⟩, v⟩
    let midEdges : List (NBPEdge (m * k + 2) m k) :=
      (List.finRange (m - 2)).flatMap fun t =>
        (List.finRange k).flatMap fun s =>
          (List.finRange k).map fun v =>
            ⟨⟨2 + t.1 * k + s.1, by
                have := t.isLt; have := s.isLt
                calc 2 + t.1 * k + s.1 < 2 + t.1 * k + k := Nat.add_lt_add_left s.isLt _
                  _ = 2 + (t.1 + 1) * k := by ring
                  _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
                  _ = m * k + 2 := by omega⟩,
             ⟨2 + (t.1 + 1) * k + (s.1 + v.1) % k, by
                have ht := t.isLt
                have hm := Nat.mod_lt (s.1 + v.1) hk
                calc 2 + (t.1 + 1) * k + (s.1 + v.1) % k
                    < 2 + (t.1 + 1) * k + k := Nat.add_lt_add_left hm _
                  _ = 2 + (t.1 + 2) * k := by ring
                  _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
                  _ = m * k + 2 := by omega⟩,
             ⟨t.1 + 1, by omega⟩, v⟩
    let finEdges : List (NBPEdge (m * k + 2) m k) :=
      (List.finRange k).flatMap fun s =>
        (List.finRange k).filterMap fun v =>
          if (s.1 + v.1) % k = target.1 then
            some ⟨⟨2 + (m - 2) * k + s.1, by
                have hs := s.isLt
                calc 2 + (m - 2) * k + s.1 < 2 + (m - 2) * k + k := Nat.add_lt_add_left hs _
                  _ = 2 + ((m - 2) + 1) * k := by ring
                  _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
                  _ = m * k + 2 := by omega⟩,
              ⟨1, by omega⟩, ⟨m - 1, by omega⟩, v⟩
          else none
    initEdges ++ midEdges ++ finEdges
  else []

/-- Explicit linear-size `(m * k + 2)`-vertex syntactic/semantic `1-NBP` deciding modular sum
`(∑ i : Fin m, (x i).1) % k = target.1` (`1 ≤ m`, `1 ≤ k`). -/
def sumModNBP (m k : Nat) (hk : 1 ≤ k) (target : Fin k) : SemanticNBP m k where
  numVertices := m * k + 2
  start := ⟨0, by omega⟩
  accept := ⟨1, by omega⟩
  edges := sumModEdges m k hk target

private theorem sumModEdges_spec {m k : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (target : Fin k)
    (e : NBPEdge (m * k + 2) m k)
    (he : e ∈ sumModEdges m k hk target) :
    (e.src.1 = 0 ∧ e.var.1 = 0 ∧
      ((m = 1 ∧ e.dst.1 = 1 ∧ e.val = target) ∨
       (2 ≤ m ∧ e.dst.1 = 2 + e.val.1))) ∨
    (∃ t s : Nat, 2 ≤ m ∧ t < m - 2 ∧ s < k ∧
      e.src.1 = 2 + t * k + s ∧ e.var.1 = t + 1 ∧
      e.dst.1 = 2 + (t + 1) * k + (s + e.val.1) % k) ∨
    (∃ s : Nat, 2 ≤ m ∧ s < k ∧
      e.src.1 = 2 + (m - 2) * k + s ∧ e.var.1 = m - 1 ∧
      e.dst.1 = 1 ∧ (s + e.val.1) % k = target.1) := by
  unfold sumModEdges at he
  by_cases hm1 : m = 1
  · rw [dite_eq_left_of_eq_true (eq_true hm1)] at he
    rw [List.mem_singleton] at he
    cases he
    exact Or.inl ⟨rfl, rfl, Or.inl ⟨hm1, rfl, rfl⟩⟩
  · have hm2 : 2 ≤ m := by omega
    rw [dite_eq_right_of_eq_false (eq_false hm1), dite_eq_left_of_eq_true (eq_true hm2)] at he
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨v, _, rfl⟩
        exact Or.inl ⟨rfl, rfl, Or.inr ⟨hm2, rfl⟩⟩
      · rcases List.mem_flatMap.mp h2 with ⟨t, _, ht⟩
        rcases List.mem_flatMap.mp ht with ⟨s, _, hs⟩
        rcases List.mem_map.mp hs with ⟨v, _, rfl⟩
        exact Or.inr (Or.inl ⟨t.1, s.1, hm2, t.isLt, s.isLt, rfl, rfl, rfl⟩)
    · rcases List.mem_flatMap.mp h3 with ⟨s, _, hs⟩
      rcases List.mem_filterMap.mp hs with ⟨v, _, hv⟩
      by_cases hmod : (s.1 + v.1) % k = target.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hmod)] at hv
        cases hv
        exact Or.inr (Or.inr ⟨s.1, hm2, s.isLt, rfl, rfl, rfl, hmod⟩)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hmod)] at hv
        cases hv

/-- Edge invariant for `sumModNBP`: every edge strictly advances variable index `e.var` matching
vertex layer (`start -> layer 0 -> ... -> layer (m-2) -> accept`). -/
private theorem sumModNBP_edge_spec {m k : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (target : Fin k)
    (e : NBPEdge (sumModNBP m k hk target).numVertices m k)
    (he : e ∈ (sumModNBP m k hk target).edges) :
    (e.src.1 = 0 ∧ e.var.1 = 0 ∧
      ((m = 1 ∧ e.dst.1 = 1 ∧ e.val = target) ∨
       (2 ≤ m ∧ e.dst.1 = 2 + e.val.1))) ∨
    (∃ t s : Nat, 2 ≤ m ∧ t < m - 2 ∧ s < k ∧
      e.src.1 = 2 + t * k + s ∧ e.var.1 = t + 1 ∧
      e.dst.1 = 2 + (t + 1) * k + (s + e.val.1) % k) ∨
    (∃ s : Nat, 2 ≤ m ∧ s < k ∧
      e.src.1 = 2 + (m - 2) * k + s ∧ e.var.1 = m - 1 ∧
      e.dst.1 = 1 ∧ (s + e.val.1) % k = target.1) :=
  sumModEdges_spec hk hm target e he

/-- Every structural walk in `sumModNBP` strictly increases `e.var.1` along edges, proving
`IsSyntacticReadOnce (sumModNBP m k hk target)`. -/
theorem sumModNBP_syntactic_readOnce {m k : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (target : Fin k) :
    IsSyntacticReadOnce (sumModNBP m k hk target) := by
  let P := sumModNBP m k hk target
  have hvar_lt : ∀ {a b : NBPEdge P.numVertices m k},
      a ∈ P.edges → b ∈ P.edges → a.dst = b.src → a.var.1 < b.var.1 := by
    intro a b ha hb hab
    have heq : a.dst.1 = b.src.1 := congrArg Fin.val hab
    have ha_sp := sumModNBP_edge_spec hk hm target a ha
    have hb_sp := sumModNBP_edge_spec hk hm target b hb
    rcases ha_sp with ⟨_, ha0, ⟨hm1, hd1, _⟩ | ⟨hm2, hd⟩⟩ |
        ⟨t1, s1, hm2a, ht1, hs1, _, hav1, had1⟩ | ⟨s1, _, _, _, _, hd1, _⟩
    · rcases hb_sp with ⟨hb_s, _⟩ | ⟨t2, s2, _, _, _, hb_s, _⟩ | ⟨s2, _, _, hb_s, _⟩ <;> omega
    · rcases hb_sp with ⟨hb_s, _⟩ | ⟨t2, s2, _, ht2, hs2, hb_s, hbv2, _⟩ |
          ⟨s2, _, hs2, hb_s, hbv2, _⟩
      · omega
      · have : 0 * k + a.val.1 = t2 * k + s2 := by omega
        have ht0 : t2 = 0 := by
          by_contra hnz
          have hk_le : k ≤ t2 * k + s2 :=
            Nat.le_trans (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hnz)) (Nat.le_add_right _ _)
          have ha_lt := a.val.isLt
          omega
        omega
      · have : 0 * k + a.val.1 = (m - 2) * k + s2 := by omega
        have hm2_0 : m - 2 = 0 := by
          by_contra hnz
          have hk_le : k ≤ (m - 2) * k + s2 :=
            Nat.le_trans (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hnz)) (Nat.le_add_right _ _)
          have ha_lt := a.val.isLt
          omega
        omega
    · rcases hb_sp with ⟨hb_s, _⟩ | ⟨t2, s2, _, ht2, hs2, hb_s, hbv2, _⟩ |
          ⟨s2, _, hs2, hb_s, hbv2, _⟩
      · omega
      · have heqk : (t1 + 1) * k + (s1 + a.val.1) % k = t2 * k + s2 := by omega
        have hm_mod1 := Nat.mod_lt (s1 + a.val.1) hk
        have hteq : t2 = t1 + 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : t2 * k + s2 < (t1 + 1) * k := by nlinarith
            omega
          · have : (t1 + 1) * k + k ≤ t2 * k := by nlinarith
            omega
        omega
      · have heqk : (t1 + 1) * k + (s1 + a.val.1) % k = (m - 2) * k + s2 := by omega
        have hm_mod1 := Nat.mod_lt (s1 + a.val.1) hk
        have hteq : t1 + 1 = m - 2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (t1 + 1) * k + k ≤ (m - 2) * k := by nlinarith
            omega
          · have : (m - 2) * k + s2 < (t1 + 1) * k := by nlinarith
            omega
        omega
    · rcases hb_sp with ⟨hb_s, _⟩ | ⟨_, s2, _, _, _, hb_s, _⟩ | ⟨s2, _, _, hb_s, _⟩ <;> omega
  intro v p hp
  unfold PathReadOnce
  have hpw : ∀ {u v : Fin P.numVertices} {p : List (NBPEdge P.numVertices m k)},
      IsWalkFrom P u v p → (p.map (fun e => e.var.1)).Pairwise (· < ·) := by
    intro u v p
    induction p generalizing u with
    | nil =>
        intro _
        exact List.Pairwise.nil
    | cons e0 rest ih =>
        intro hp0
        rcases hp0 with ⟨hmem, _, hrest⟩
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih hrest⟩
        intro x hx
        rcases List.mem_map.mp hx with ⟨e', he', rfl⟩
        have hlt_hd : ∀ {w : Fin P.numVertices} {q : List (NBPEdge P.numVertices m k)}
            {prev : NBPEdge P.numVertices m k},
            prev ∈ P.edges → IsWalkFrom P prev.dst w q →
            ∀ e'' ∈ q, prev.var.1 < e''.var.1 := by
          intro w q
          induction q generalizing w with
          | nil => intro _ _ _ _ heq; cases heq
          | cons e1 q1 ihq =>
              intro prev hprev hwalk e'' he''
              rcases hwalk with ⟨hm1, hs1, hrest1⟩
              have hlt01 : prev.var.1 < e1.var.1 := hvar_lt hprev hm1 hs1.symm
              rcases List.mem_cons.mp he'' with rfl | he_tail
              · exact hlt01
              · exact lt_trans hlt01 (ihq hm1 hrest1 e'' he_tail)
        exact hlt_hd hmem hrest e' he'
  have hmap : (p.map (fun e => e.var)).map Fin.val = p.map (fun e => e.var.1) := by
    simp [List.map_map]
  exact List.Nodup.of_map Fin.val (by rw [hmap]; exact (hpw hp).nodup)

/-- Helper characterizing appending one final edge to `IsWalkFrom`. -/
private theorem isWalkFrom_append_singleton_iff {n d : Nat} {P : SemanticNBP n d}
    {u v : Fin P.numVertices} {p : List (NBPEdge P.numVertices n d)}
    {e : NBPEdge P.numVertices n d} :
    IsWalkFrom P u v (p ++ [e]) ↔ IsWalkFrom P u e.src p ∧ e ∈ P.edges ∧ e.dst = v := by
  induction p generalizing u with
  | nil =>
      simp only [List.nil_append, IsWalkFrom]
      constructor
      · rintro ⟨hm, hs, hd⟩; exact ⟨hs.symm, hm, hd⟩
      · rintro ⟨hs, hm, hd⟩; exact ⟨hm, hs.symm, hd⟩
  | cons a rest ih =>
      simp only [List.cons_append, IsWalkFrom, ih]
      tauto

/-- Exact acceptance of `sumModNBP m k hk target` on `∑ i : Fin m, (x i).1 ≡ target.1 (mod k)`. -/
theorem sumModNBP_accepts {m k : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) (target : Fin k) :
    Accepts (sumModNBP m k hk target)
      (fun x : Fin m → Fin k => decide ((∑ i : Fin m, (x i).1) % k = target.1)) := by
  let P := sumModNBP m k hk target
  have hlayer_reach : ∀ {v : Fin P.numVertices} {p : List (NBPEdge P.numVertices m k)},
      IsWalkFrom P P.start v p →
      ∀ x : Fin m → Fin k, PathConsistent x p →
        (v.1 = 0 ∧ p = []) ∨
        (v.1 = 1 ∧ (∑ i : Fin m, (x i).1) % k = target.1) ∨
        (∃ t s : Nat, ∃ ht : 2 ≤ m ∧ t < m - 1, s < k ∧
          v.1 = 2 + t * k + s ∧
          s = (∑ j : Fin (t + 1),
            (x ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩).1) % k) := by
    intro v p hp x hcons
    induction p using List.reverseRecOn generalizing v with
    | nil =>
        have hv : P.start = v := hp
        exact Or.inl ⟨congrArg Fin.val hv.symm, rfl⟩
    | append_singleton p0 e ih =>
        rw [isWalkFrom_append_singleton_iff] at hp
        rcases hp with ⟨hp0, hm_e, hed_v⟩
        rw [pathConsistent_append] at hcons
        rcases hcons with ⟨hc0, hce_list⟩
        have hce : x e.var = e.val := hce_list e (List.mem_singleton.mpr rfl)
        rcases ih hp0 hc0 with ⟨hs0, _⟩ | ⟨hs1, _⟩ | ⟨t, s, ⟨hm2, ht_lt⟩, hs_lt, hws, hsum_s⟩
        · rcases sumModNBP_edge_spec hk hm target e hm_e with
              ⟨_, hev, ⟨hm1, hed, heval⟩ | ⟨hm2, hed⟩⟩ |
              ⟨_, _, _, _, _, he_s, _⟩ | ⟨_, _, _, he_s, _⟩
          · have hed1 : v.1 = 1 := (congrArg Fin.val hed_v).symm.trans hed
            refine Or.inr (Or.inl ⟨hed1, ?_⟩)
            have hvar0 : e.var = ⟨0, hm⟩ := Fin.ext hev
            have hx0 : x ⟨0, hm⟩ = target := by rw [← hvar0, hce, heval]
            have hfun : (∑ i : Fin m, (x i).1) = (x ⟨0, hm⟩).1 := by
              have h1 : (∑ i : Fin m, (x i).1) =
                  ∑ i : Fin 1, (x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩).1 :=
                Fintype.sum_equiv (Fin.castOrderIso hm1).toEquiv _ _ fun _ => rfl
              rw [h1, Fin.sum_univ_one]
              rfl
            rw [hfun, hx0, Nat.mod_eq_of_lt target.isLt]
          · have hed2 : v.1 = 2 + 0 * k + e.val.1 := by
              have := (congrArg Fin.val hed_v).symm.trans hed; omega
            refine Or.inr (Or.inr ⟨0, e.val.1, ⟨hm2, by omega⟩, e.val.isLt, hed2, ?_⟩)
            have hvar0 : e.var = ⟨0, by omega⟩ := Fin.ext hev
            have hx0 : (x ⟨0, by omega⟩).1 = e.val.1 := congrArg Fin.val (hvar0 ▸ hce)
            rw [Fin.sum_univ_one]
            change e.val.1 = (x ⟨0, by omega⟩).1 % k
            rw [hx0, Nat.mod_eq_of_lt e.val.isLt]
          · omega
          · omega
        · rcases sumModNBP_edge_spec hk hm target e hm_e with
              ⟨h0, _⟩ | ⟨_, _, _, _, _, he_s, _⟩ | ⟨_, _, _, he_s, _⟩ <;> omega
        · rcases sumModNBP_edge_spec hk hm target e hm_e with
              ⟨h0, _⟩ | ⟨t', s', hm2', ht', hs', he_s', hev, hed⟩ |
              ⟨s', hm2', hs', he_s', hev, hed, hmod⟩
          · omega
          · have hts : t' * k + s' = t * k + s := by omega
            have ht_eq : t' = t := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : t' * k + s' < t * k := by
                  have hmul : (t' + 1) * k ≤ t * k := Nat.mul_le_mul_right k hlt
                  have hadd : t' * k + k = (t' + 1) * k := by ring
                  omega
                omega
              · have : t * k + s < t' * k := by
                  have hmul : (t + 1) * k ≤ t' * k := Nat.mul_le_mul_right k hgt
                  have hadd : t * k + k = (t + 1) * k := by ring
                  omega
                omega
            have hs_eq : s' = s := by
              rw [ht_eq] at hts
              omega
            rw [ht_eq] at hev hed
            rw [hs_eq] at hed
            have hed2 : v.1 = 2 + (t + 1) * k + (s + e.val.1) % k :=
              (congrArg Fin.val hed_v).symm.trans hed
            refine Or.inr (Or.inr ⟨t + 1, (s + e.val.1) % k, ⟨hm2, by omega⟩,
              Nat.mod_lt _ hk, hed2, ?_⟩)
            have hvar : e.var = ⟨t + 1, by omega⟩ := Fin.ext hev
            have hxv : (x ⟨t + 1, by omega⟩).1 = e.val.1 := congrArg Fin.val (hvar ▸ hce)
            conv_rhs =>
              rw [Fin.sum_univ_castSucc, Nat.add_mod]
              simp only [Fin.val_castSucc, Fin.val_last]
              rw [← hsum_s, ← Nat.mod_eq_of_lt hs_lt, ← Nat.add_mod, hxv]
          · have hts : (m - 2) * k + s' = t * k + s := by omega
            have ht_eq : t = m - 2 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : t * k + s < (m - 2) * k := by
                  have hmul : (t + 1) * k ≤ (m - 2) * k := Nat.mul_le_mul_right k hlt
                  have hadd : t * k + k = (t + 1) * k := by ring
                  omega
                omega
              · have : (m - 2) * k + s' < t * k := by
                  have hmul : (m - 2 + 1) * k ≤ t * k := Nat.mul_le_mul_right k hgt
                  have hadd : (m - 2) * k + k = (m - 2 + 1) * k := by ring
                  omega
                omega
            have hs_eq : s' = s := by
              rw [ht_eq] at hts
              omega
            have hsum_m2 : s = (∑ j : Fin (m - 1),
                (x ⟨j.1, by have := j.isLt; omega⟩).1) % k := by
              have hfun : (∑ j : Fin (t + 1),
                  (x ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩).1) =
                  ∑ j : Fin (m - 1), (x ⟨j.1, by have := j.isLt; omega⟩).1 :=
                Fintype.sum_equiv (Fin.castOrderIso (by omega : t + 1 = m - 1)).toEquiv
                  _ _ fun _ => rfl
              rw [← hfun]
              exact hsum_s
            have hed1 : v.1 = 1 := (congrArg Fin.val hed_v).symm.trans hed
            refine Or.inr (Or.inl ⟨hed1, ?_⟩)
            have hvar : e.var = ⟨m - 1, by omega⟩ := Fin.ext hev
            have hxv : (x ⟨m - 1, by omega⟩).1 = e.val.1 := congrArg Fin.val (hvar ▸ hce)
            have hm_eq : m = (m - 1) + 1 := by omega
            have hsplit : (∑ i : Fin m, (x i).1) =
                (∑ j : Fin (m - 1), (x ⟨j.1, by have := j.isLt; omega⟩).1) +
                  (x ⟨m - 1, by omega⟩).1 := by
              have hfun : (∑ i : Fin m, (x i).1) =
                  ∑ i : Fin ((m - 1) + 1), (x ⟨i.1, by have := i.isLt; omega⟩).1 :=
                Fintype.sum_equiv (Fin.castOrderIso hm_eq).toEquiv _ _ fun _ => rfl
              rw [hfun, Fin.sum_univ_castSucc]
              rfl
            rw [hsplit, Nat.add_mod, ← hsum_m2, ← Nat.mod_eq_of_lt hs_lt, ← Nat.add_mod, hxv,
              ← hs_eq]
            exact hmod
  intro x
  constructor
  · intro hdec
    have hsum : (∑ i : Fin m, (x i).1) % k = target.1 := decide_eq_true_eq.mp hdec
    by_cases hm1 : m = 1
    · subst hm1
      let e0 : NBPEdge (sumModNBP 1 k hk target).numVertices 1 k :=
        ⟨⟨0, show 0 < 1 * k + 2 by omega⟩,
         ⟨1, show 1 < 1 * k + 2 by omega⟩, ⟨0, by decide⟩, target⟩
      have hm_e : e0 ∈ (sumModNBP 1 k hk target).edges := by
        change e0 ∈ sumModEdges 1 k hk target
        unfold sumModEdges
        rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact List.mem_singleton.mpr rfl
      refine ⟨[e0], ⟨hm_e, rfl, rfl⟩, fun e he => ?_⟩
      rcases List.mem_singleton.mp he with rfl
      rw [Fin.sum_univ_one] at hsum
      have hx0 : (x 0).1 % k = (x 0).1 := Nat.mod_eq_of_lt (x 0).isLt
      exact Fin.ext (hx0.symm.trans hsum)
    · have hm2 : 2 ≤ m := by omega
      have hkm : k ≤ m * k := Nat.le_mul_of_pos_left k hm
      let pref : ∀ t : Nat, t ≤ m - 1 → Fin k := fun t ht =>
        ⟨(∑ j : Fin t, (x ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩).1) % k, Nat.mod_lt _ hk⟩
      have hex_walk : ∀ t : Nat, (ht : t ≤ m - 2) →
          ∃ p : List (NBPEdge (sumModNBP m k hk target).numVertices m k),
            IsWalkFrom (sumModNBP m k hk target) (sumModNBP m k hk target).start
              ⟨2 + t * k + (pref (t + 1) (by omega)).1, by
                have hp := (pref (t + 1) (by omega)).isLt
                calc 2 + t * k + (pref (t + 1) (by omega)).1
                    < 2 + t * k + k := Nat.add_lt_add_left hp _
                  _ = 2 + (t + 1) * k := by ring
                  _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
                  _ = m * k + 2 := by omega⟩ p ∧ PathConsistent x p := by
        intro t
        induction t with
        | zero =>
            intro _
            let e0 : NBPEdge (sumModNBP m k hk target).numVertices m k :=
              ⟨⟨0, show 0 < m * k + 2 by omega⟩,
               ⟨2 + (x ⟨0, by omega⟩).1, show 2 + (x ⟨0, by omega⟩).1 < m * k + 2 by
                  have := (x ⟨0, by omega⟩).isLt; omega⟩,
               ⟨0, by omega⟩, x ⟨0, by omega⟩⟩
            have hm_e : e0 ∈ (sumModNBP m k hk target).edges := by
              change e0 ∈ sumModEdges m k hk target
              unfold sumModEdges
              rw [dite_eq_right_of_eq_false (eq_false hm1),
                dite_eq_left_of_eq_true (eq_true hm2)]
              apply List.mem_append_left; apply List.mem_append_left
              exact List.mem_map.mpr ⟨x ⟨0, by omega⟩, List.mem_finRange _, rfl⟩
            have heq_dst : (⟨2 + (x ⟨0, by omega⟩).1, show 2 + (x ⟨0, by omega⟩).1 < m * k + 2 by
                  have := (x ⟨0, by omega⟩).isLt; omega⟩ :
                    Fin (sumModNBP m k hk target).numVertices) =
                ⟨2 + 0 * k + (pref 1 (by omega)).1, show 2 + 0 * k + (pref 1 (by omega)).1 < m * k + 2 by
                  have hp := (pref 1 (by omega)).isLt; omega⟩ := by
              apply Fin.ext
              change 2 + (x ⟨0, by omega⟩).1 = 2 + 0 * k +
                (∑ j : Fin 1, (x ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩).1) % k
              rw [Fin.sum_univ_one, Nat.zero_mul, Nat.add_zero]
              change 2 + (x ⟨0, by omega⟩).1 = 2 + (x ⟨0, by omega⟩).1 % k
              rw [Nat.mod_eq_of_lt (x ⟨0, by omega⟩).isLt]
            refine ⟨[e0], ⟨hm_e, rfl, heq_dst⟩, fun e he => ?_⟩
            rcases List.mem_singleton.mp he with rfl
            rfl
        | succ t ih =>
            intro ht
            rcases ih (by omega) with ⟨p0, hw0, hc0⟩
            let s := pref (t + 1) (by omega)
            let v := x ⟨t + 1, by omega⟩
            let eNext : NBPEdge (sumModNBP m k hk target).numVertices m k :=
              ⟨⟨2 + t * k + s.1, by
                  have hs := s.isLt
                  calc 2 + t * k + s.1 < 2 + t * k + k := Nat.add_lt_add_left hs _
                    _ = 2 + (t + 1) * k := by ring
                    _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
                    _ = m * k + 2 := by omega⟩,
               ⟨2 + (t + 1) * k + (s.1 + v.1) % k, by
                  have hml := Nat.mod_lt (s.1 + v.1) hk
                  calc 2 + (t + 1) * k + (s.1 + v.1) % k
                      < 2 + (t + 1) * k + k := Nat.add_lt_add_left hml _
                    _ = 2 + (t + 2) * k := by ring
                    _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
                    _ = m * k + 2 := by omega⟩,
               ⟨t + 1, by omega⟩, v⟩
            have hm_e : eNext ∈ (sumModNBP m k hk target).edges := by
              change eNext ∈ sumModEdges m k hk target
              unfold sumModEdges
              rw [dite_eq_right_of_eq_false (eq_false hm1),
                dite_eq_left_of_eq_true (eq_true hm2)]
              apply List.mem_append_left; apply List.mem_append_right
              exact List.mem_flatMap.mpr ⟨⟨t, by omega⟩, List.mem_finRange _,
                List.mem_flatMap.mpr ⟨s, List.mem_finRange _,
                List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩⟩⟩
            have heq_dst : (⟨2 + (t + 1) * k + (s.1 + v.1) % k, by
                  have hml := Nat.mod_lt (s.1 + v.1) hk
                  calc 2 + (t + 1) * k + (s.1 + v.1) % k
                      < 2 + (t + 1) * k + k := Nat.add_lt_add_left hml _
                    _ = 2 + (t + 2) * k := by ring
                    _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
                    _ = m * k + 2 := by omega⟩ :
                    Fin (sumModNBP m k hk target).numVertices) =
                ⟨2 + (t + 1) * k + (pref (t + 2) (by omega)).1, by
                  have hp := (pref (t + 2) (by omega)).isLt
                  calc 2 + (t + 1) * k + (pref (t + 2) (by omega)).1
                      < 2 + (t + 1) * k + k := Nat.add_lt_add_left hp _
                    _ = 2 + (t + 2) * k := by ring
                    _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
                    _ = m * k + 2 := by omega⟩ := by
              apply Fin.ext
              change 2 + (t + 1) * k + (s.1 + v.1) % k =
                2 + (t + 1) * k + (∑ j : Fin (t + 2),
                  (x ⟨j.1, Nat.lt_of_lt_of_le j.isLt (by omega)⟩).1) % k
              congr 1
              conv_rhs => rw [Fin.sum_univ_castSucc]
              rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl k), ← Nat.add_mod]
              rfl
            refine ⟨p0 ++ [eNext], hw0.append ⟨hm_e, rfl, heq_dst⟩,
              pathConsistent_append.mpr ⟨hc0, fun e he => ?_⟩⟩
            rcases List.mem_singleton.mp he with rfl
            rfl
      rcases hex_walk (m - 2) (le_refl _) with ⟨p0, hw0, hc0⟩
      let sLast := pref (m - 1) (le_refl _)
      let vLast := x ⟨m - 1, by omega⟩
      have hmod_last : (sLast.1 + vLast.1) % k = target.1 := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have hsplit : (∑ i : Fin m, (x i).1) =
            (∑ j : Fin (m - 1), (x ⟨j.1, by have := j.isLt; omega⟩).1) + vLast.1 := by
          have hfun : (∑ i : Fin m, (x i).1) =
              ∑ i : Fin ((m - 1) + 1), (x ⟨i.1, by have := i.isLt; omega⟩).1 :=
            Fintype.sum_equiv (Fin.castOrderIso hm_eq).toEquiv _ _ fun _ => rfl
          rw [hfun, Fin.sum_univ_castSucc]
          rfl
        dsimp only [sLast, pref]
        rw [← hsum, hsplit, Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl k), ← Nat.add_mod]
      let eLast : NBPEdge (sumModNBP m k hk target).numVertices m k :=
        ⟨⟨2 + (m - 2) * k + sLast.1, by
            have hs := sLast.isLt
            calc 2 + (m - 2) * k + sLast.1 < 2 + (m - 2) * k + k := Nat.add_lt_add_left hs _
              _ = 2 + ((m - 2) + 1) * k := by ring
              _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
              _ = m * k + 2 := by omega⟩,
         ⟨1, show 1 < m * k + 2 by omega⟩, ⟨m - 1, by omega⟩, vLast⟩
      have heq_src : (⟨2 + (m - 2) * k + (pref (m - 2 + 1) (by omega)).1, by
            have hp := (pref (m - 2 + 1) (by omega)).isLt
            calc 2 + (m - 2) * k + (pref (m - 2 + 1) (by omega)).1
                < 2 + (m - 2) * k + k := Nat.add_lt_add_left hp _
              _ = 2 + (m - 2 + 1) * k := by ring
              _ ≤ 2 + m * k := Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) 2
              _ = m * k + 2 := by omega⟩ :
              Fin (sumModNBP m k hk target).numVertices) = eLast.src := by
        apply Fin.ext
        change 2 + (m - 2) * k + (pref (m - 2 + 1) (by omega)).1 = 2 + (m - 2) * k + sLast.1
        dsimp only [sLast, pref]
        congr 2
        refine Fintype.sum_equiv (Fin.castOrderIso (by omega : m - 2 + 1 = m - 1)).toEquiv
          _ _ fun _ => rfl
      have hm_last : eLast ∈ (sumModNBP m k hk target).edges := by
        change eLast ∈ sumModEdges m k hk target
        unfold sumModEdges
        rw [dite_eq_right_of_eq_false (eq_false hm1),
          dite_eq_left_of_eq_true (eq_true hm2)]
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨sLast, List.mem_finRange _,
          List.mem_filterMap.mpr ⟨vLast, List.mem_finRange _, ?_⟩⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hmod_last)]
        rfl
      refine ⟨p0 ++ [eLast], hw0.append ⟨hm_last, heq_src.symm, rfl⟩,
        pathConsistent_append.mpr ⟨hc0, fun e he => ?_⟩⟩
      rcases List.mem_singleton.mp he with rfl
      rfl
  · rintro ⟨p, hw, hc⟩
    rcases hlayer_reach hw x hc with ⟨h0, _⟩ | ⟨_, hsum⟩ | ⟨t, s, _, hs_lt, h2, _⟩
    · have : (1 : Nat) = 0 := h0; omega
    · exact decide_eq_true_eq.mpr hsum
    · have : (1 : Nat) = 2 + t * k + s := h2; omega

/-- **Evasion Counterexample (`sumMod_fourInvertible_evades_exp_lb`):**
Every internal gate of `sumModTree k hk h` is `1`-invertible (`IsFourInvertible`), yet
`evalGateTree (sumModTree k hk h)` is computed by a syntactic/semantic `1-NBP` of only
`3 ^ h * k + 2` vertices (`O(n k)`). Thus `4`-invertibility alone does not yield exponential
lower bounds without rectangle avoidance (`EMPNoLargeCutRectangle`). -/
theorem sumMod_fourInvertible_evades_exp_lb (k h : Nat) (hk : 1 ≤ k) (target : Fin k) :
    (sumModTree k hk h).IsFourInvertibleTree ∧
    ∃ P : SemanticNBP (3 ^ h) k,
      P.numVertices = 3 ^ h * k + 2 ∧
      IsSyntacticReadOnce P ∧
      IsSemanticReadOnceAccept P ∧
      Accepts P (fun x : Fin (3 ^ h) → Fin k =>
        decide (evalGateTree (sumModTree k hk h) (fun l => x (leafIdxEquiv h l)) = target)) := by
  have hsyn := sumModNBP_syntactic_readOnce (m := 3 ^ h) hk (Nat.pow_pos (by decide)) target
  refine ⟨sumModTree_isFourInvertible k hk h,
    sumModNBP (3 ^ h) k hk target, rfl, hsyn,
    isAllReachable_implies_accept (isSyntacticReadOnce_implies_allReachable hsyn),
    fun x => ?_⟩
  have heq : evalGateTree (sumModTree k hk h) (fun l => x (leafIdxEquiv h l)) = target ↔
      (∑ i : Fin (3 ^ h), (x i).1) % k = target.1 := by
    have hsum_eq : (∑ l : LeafIdx h, (x (leafIdxEquiv h l)).1) = ∑ i : Fin (3 ^ h), (x i).1 :=
      Fintype.sum_equiv (leafIdxEquiv h) _ _ fun _ => rfl
    have hev := evalGateTree_sumModTree k hk (fun l => x (leafIdxEquiv h l))
    rw [hsum_eq] at hev
    constructor
    · intro ht
      rw [← hev, ht]
    · intro hm
      exact Fin.ext (hev.trans hm)
  have hacc := sumModNBP_accepts (m := 3 ^ h) hk (Nat.pow_pos (by decide)) target x
  dsimp only
  rw [decide_eq_decide.mpr heq]
  exact hacc

/-- **Binary `T_4` Contrast (`binary_t4_three_pebble_contrast`):**
A binary (`2`-ary) `TreeEvalTree 2 (Fin k) 3` (`4` levels of nodes = `T_4`, `8` leaves, `7` gates)
evaluates cleanly in `pebbleRun` using at most `3 * (2 - 1) + 1 = 4` registers (or `3` registers
beyond the root output: `O(k^3)` space, matching Cook–McKenzie '12), contrasting with ternary
height-`h` trees requiring `≥ h` black-white boundary levels. -/
theorem binary_t4_three_pebble_contrast {k : Nat} (T : TreeEvalTree 2 (Fin k) 3) :
    (pebbleRun T ⟨[], 0⟩).regs = [evalTree T] ∧
    (pebbleRun T ⟨[], 0⟩).maxRegs ≤ 4 := by
  have hs := pebbleRun_empty T
  simpa [pebbleRegs] using hs

/-! ## Section 3: Unconditional Balanced Tree-Cut Spine & `4`-Invertibility Bounds -/

open Classical in
/-- Projection of a leaf subset `S : Finset (LeafIdx (h + 1))` onto child `i : Fin 3`. -/
noncomputable def restrictCut {h : Nat} (i : Fin 3) (S : Finset (LeafIdx (h + 1))) :
    Finset (LeafIdx h) :=
  Finset.univ.filter fun l => (i, l) ∈ S

/-- Balanced mixed-spine cut invariant `IsBalancedCut h S`:
- `h = 0`: always `True`;
- `h = 1`: `S.Nonempty ∧ S ≠ Finset.univ` (`1 ≤ S.card ≤ 2`);
- `h + 2`: three distinct children `(i0, i1, i2)` of root such that child `i0` has at least one
  Red leaf (`(restrictCut i0 S).Nonempty`), child `i2` has at least one White leaf
  (`restrictCut i2 S ≠ Finset.univ`), and child `i1` recursively satisfies `IsBalancedCut`. -/
def IsBalancedCut : {h : Nat} → Finset (LeafIdx h) → Prop
  | 0, _ => True
  | 1, S => S.Nonempty ∧ S ≠ Finset.univ
  | _ + 2, S => ∃ i0 i1 i2 : Fin 3,
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      (restrictCut i0 S).Nonempty ∧
      restrictCut i2 S ≠ Finset.univ ∧
      IsBalancedCut (restrictCut i1 S)

open Classical in
/-- Every `IsBalancedCut h S` with `1 ≤ h` witnesses both a Red leaf and a White leaf. -/
theorem isBalancedCut_nonempty_ne_univ :
    ∀ {h : Nat} {S : Finset (LeafIdx h)}, 1 ≤ h → IsBalancedCut S →
      S.Nonempty ∧ S ≠ Finset.univ
  | 0, _, hh, _ => absurd hh (by decide)
  | 1, _, _, hs => hs
  | _ + 2, S, _, ⟨i0, _, i2, _, _, _, hr0, hw2, _⟩ => by
      constructor
      · rcases hr0 with ⟨l, hl⟩
        exact ⟨(i0, l), (Finset.mem_filter.mp hl).2⟩
      · intro huniv
        apply hw2
        rw [huniv]
        ext l
        exact ⟨fun _ => Finset.mem_univ l,
          fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.mem_univ _⟩⟩

open Classical in
/-- Monotonicity of `restrictCut i`: `S ⊆ T → restrictCut i S ⊆ restrictCut i T`. -/
private theorem restrictCut_mono {h : Nat} (i : Fin 3) {S T : Finset (LeafIdx (h + 1))}
    (hsub : S ⊆ T) : restrictCut i S ⊆ restrictCut i T := by
  intro l hl
  rw [restrictCut, Finset.mem_filter] at hl ⊢
  exact ⟨Finset.mem_univ _, hsub hl.2⟩

open Classical in
/-- Single-step cardinality bound on `restrictCut`: `(S' \ S).card ≤ 1` transfers to
`restrictCut i S' \ restrictCut i S`. -/
private theorem restrictCut_step_card {h : Nat} (i : Fin 3) {S S' : Finset (LeafIdx (h + 1))}
    (hs : (S' \ S).card ≤ 1) : (restrictCut i S' \ restrictCut i S).card ≤ 1 := by
  have hle : (restrictCut i S' \ restrictCut i S).card ≤ (S' \ S).card := by
    refine Finset.card_le_card_of_injOn (fun l => (i, l)) ?_ ?_
    · intro l hl
      have hdiff := Finset.mem_sdiff.mp hl
      have hl1 := (Finset.mem_filter.mp hdiff.1).2
      have hl2 : (i, l) ∉ S := fun hin =>
        hdiff.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩)
      exact Finset.mem_sdiff.mpr ⟨hl1, hl2⟩
    · intro l1 _ l2 _ heq
      exact (Prod.ext_iff.mp heq).2
  exact le_trans hle hs

/-- Sorting three natural numbers `(t0, t1, t2)` yields three distinct indices `(i0, i1, i2)` in
`Fin 3` with `f i0 ≤ f i1 ≤ f i2`. -/
private theorem sort_fin3_values (f : Fin 3 → Nat) :
    ∃ i0 i1 i2 : Fin 3,
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧ f i0 ≤ f i1 ∧ f i1 ≤ f i2 := by
  by_cases h01 : f 0 ≤ f 1
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    · by_cases h02 : f 0 ≤ f 2
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, by omega⟩
      · exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h01⟩
  · by_cases h02 : f 0 ≤ f 2
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, h02⟩
    · by_cases h12 : f 1 ≤ f 2
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, by omega⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

open Classical in
/-- **Unconditional Balanced Tree-Cut Spine Theorem (`ternary_tree_balanced_cut_spine`):**
For every height `1 ≤ h` and every monotone leaf-by-leaf sequence `S : Nat → Finset (LeafIdx h)`
from `S 0 = ∅` to `S M = Finset.univ` with single-step growth `(S (t + 1) \ S t).card ≤ 1`,
there exists a step `t ≤ M` whose Red/White cut `S t` satisfies `IsBalancedCut S t`. -/
theorem ternary_tree_balanced_cut_spine :
    ∀ (h : Nat), 1 ≤ h →
      ∀ (M : Nat) (S : Nat → Finset (LeafIdx h)),
        S 0 = ∅ →
        S M = Finset.univ →
        (∀ t < M, S t ⊆ S (t + 1) ∧ (S (t + 1) \ S t).card ≤ 1) →
        ∃ t ≤ M, IsBalancedCut (S t) := by
  intro h hh M S h0 hM hstep
  induction h generalizing M with
  | zero => exact absurd hh (by decide)
  | succ h ih =>
      cases h with
      | zero =>
          let P := fun t => t ≤ M ∧ 1 ≤ (S t).card
          have hM_mem : 1 ≤ (S M).card := by
            rw [hM, Finset.card_univ, card_leafIdx 1]
            decide
          have hex : ∃ t, P t := ⟨M, le_refl M, hM_mem⟩
          let t := Nat.find hex
          have ht_spec : t ≤ M ∧ 1 ≤ (S t).card := Nat.find_spec hex
          have ht_pos : 1 ≤ t := by
            by_contra h0t
            have ht0 : t = 0 := by omega
            have hc0 : (S t).card = 0 := by rw [ht0, h0, Finset.card_empty]
            omega
          have hprev_card : (S (t - 1)).card = 0 := by
            have hlt : t - 1 < t := by omega
            have hnot := Nat.find_min hex hlt
            dsimp only [P] at hnot
            by_contra hnz
            exact hnot ⟨by omega, by omega⟩
          have hstep_t := hstep (t - 1) (by omega)
          have ht_le1 : (S t).card ≤ 1 := by
            have heq_sub : t - 1 + 1 = t := by omega
            have hs_eq := Finset.card_sdiff_add_card_inter (S t) (S (t - 1))
            have hinter : (S t ∩ S (t - 1)).card ≤ (S (t - 1)).card :=
              Finset.card_le_card Finset.inter_subset_right
            have hsd : (S t \ S (t - 1)).card ≤ 1 := heq_sub ▸ hstep_t.2
            omega
          have hne_univ : S t ≠ Finset.univ := by
            intro huniv
            have h3 : (S t).card = 3 := by
              rw [huniv, Finset.card_univ, card_leafIdx 1]
              decide
            omega
          exact ⟨t, ht_spec.1, Finset.card_pos.mp ht_spec.2, hne_univ⟩
      | succ h' =>
          have ih' := ih (by omega)
          have hchild : ∀ i : Fin 3, ∃ ti ≤ M, IsBalancedCut (restrictCut i (S ti)) := by
            intro i
            refine ih' M (fun t => restrictCut i (S t)) ?_ ?_ ?_
            · ext l
              rw [restrictCut, Finset.mem_filter, h0]
              simp
            · ext l
              rw [hM]
              exact ⟨fun _ => Finset.mem_univ l,
                fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ l, Finset.mem_univ _⟩⟩
            · intro t ht
              have hst := hstep t ht
              exact ⟨restrictCut_mono i hst.1, restrictCut_step_card i hst.2⟩
          choose t_of ht_le ht_bal using hchild
          rcases sort_fin3_values t_of with ⟨i0, i1, i2, h01, h02, h12, hle01, hle12⟩
          let tStar := t_of i1
          have hmono : ∀ t1 t2 : Nat, t1 ≤ t2 → t2 ≤ M → S t1 ⊆ S t2 := by
            intro t1 t2 h12_le h2M
            induction h12_le with
            | refl => exact Finset.Subset.rfl
            | @step k hle ih_k =>
                exact Finset.Subset.trans (ih_k (by omega)) (hstep k (by omega)).1
          have hb0 := isBalancedCut_nonempty_ne_univ (by omega) (ht_bal i0)
          have hb2 := isBalancedCut_nonempty_ne_univ (by omega) (ht_bal i2)
          refine ⟨tStar, ht_le i1, i0, i1, i2, h01, h02, h12, ?_, ?_, ht_bal i1⟩
          · exact Finset.Nonempty.mono (restrictCut_mono i0 (hmono _ _ hle01 (ht_le i1))) hb0.1
          · intro huniv
            apply hb2.2
            exact Finset.eq_univ_iff_forall.mpr fun l =>
              restrictCut_mono i2 (hmono _ _ hle12 (ht_le i2))
                (huniv ▸ Finset.mem_univ l)

/-- `4`-invertibility fiber bound: for fixed `(a, b, y)` and `F` satisfying `IsFourInvertible`,
at most `4` choices of `c` produce `F a b c = y`. -/
theorem fourInvertible_fiber_bound {k : Nat} {F : Fin k → Fin k → Fin k → Fin k}
    (hF : IsFourInvertible F) (a b y : Fin k) :
    (Finset.univ.filter fun c : Fin k => F a b c = y).card ≤ 4 :=
  hF.2.2 a b y

/-- Exact EMP '18 size lower bound expression with `(n ^ 26 * Nat.log2 k) ^ h` strictly inside the
outer `^ h` exponent: `(k / (n ^ 26 * Nat.log2 k)) ^ h`. -/
def empTreeEvalLB (k n h : Nat) : Nat :=
  (k / (n ^ 26 * Nat.log2 k)) ^ h

/-- Exponent-preservation check: `empTreeEvalLB k n h * (n ^ 26 * Nat.log2 k) ^ h ≤ k ^ h`. -/
theorem empTreeEvalLB_mul_denom_le (k n h : Nat) :
    empTreeEvalLB k n h * (n ^ 26 * Nat.log2 k) ^ h ≤ k ^ h := by
  unfold empTreeEvalLB
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.div_mul_le_self k _) h

/-! ## Section 4: Honest Semantic & Syntactic `1-NBP` TreeEval Lower Bounds (`2 ≤ h`) -/

/-- Pure combinatorial rectangle-avoidance property `EMPNoLargeCutRectangle T target R` on a ternary
gate tree `(T, target)`: for every balanced tree cut `S` (`IsBalancedCut S`), every monochromatic
combinatorial rectangle `A × B ⊆ (evalGateTree T)⁻¹(target)` over `(S, Finset.univ \ S)` has
cardinality `A.card * B.card ≤ R`. Note this depends ONLY on `(T, target, R)`. -/
def EMPNoLargeCutRectangle {k h : Nat} (T : GateTree k h) (target : Fin k) (R : Nat) : Prop :=
  ∀ (S : Finset (LeafIdx h)), IsBalancedCut S →
    ∀ (A : Finset (S → Fin k)) (B : Finset ((Finset.univ \ S : Finset (LeafIdx h)) → Fin k)),
      (∀ a ∈ A, ∀ b ∈ B,
        evalGateTree T (fun l => if hl : l ∈ S then a ⟨l, hl⟩ else
          b ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩⟩) = target) →
      A.card * B.card ≤ R

/-- Helper lemma: along any read-once walk `p` of `P : SemanticNBP (3^h) k` from `start` to
`accept` querying all `3^h` variables, there is a cut vertex `v` whose prefix variables induce a
balanced tree cut `IsBalancedCut S`. -/
private theorem exists_balanced_cut_on_path {k h : Nat} (hh : 1 ≤ h)
    {P : SemanticNBP (3 ^ h) k} {p : List (NBPEdge P.numVertices (3 ^ h) k)}
    (hw : IsWalkFrom P P.start P.accept p) (hro : PathReadOnce p)
    (hlen : p.length = 3 ^ h) (x : Fin (3 ^ h) → Fin k) (hcons : PathConsistent x p) :
    ∃ (v : Fin P.numVertices) (p1 p2 : List (NBPEdge P.numVertices (3 ^ h) k)),
      p = p1 ++ p2 ∧
      IsWalkFrom P P.start v p1 ∧
      IsWalkFrom P v P.accept p2 ∧
      IsBalancedCut ((PathVars p1).map (leafIdxEquiv h).symm.toEmbedding) ∧
      (fun i : PathVars p1 => x i.1) ∈ SegmentAccepts P P.start v (PathVars p1) ∧
      (fun j : (Finset.univ \ PathVars p1 : Finset (Fin (3 ^ h))) => x j.1) ∈
        SegmentAccepts P v P.accept (Finset.univ \ PathVars p1) := by
  classical
  let seq : Nat → Finset (LeafIdx h) := fun t =>
    (PathVars (p.take t)).map (leafIdxEquiv h).symm.toEmbedding
  have hseq0 : seq 0 = ∅ := by simp [seq, PathVars]
  have hpv_univ : PathVars p = Finset.univ :=
    Finset.eq_univ_of_card _
      (by simp [pathVars_card_of_readOnce hro, hlen])
  have hseqM : seq p.length = Finset.univ := by
    ext l
    simp only [seq, List.take_length, hpv_univ, Finset.mem_map, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    rw [iff_true]
    exact ⟨leafIdxEquiv h l, (leafIdxEquiv h).symm_apply_apply l⟩
  have hstep : ∀ t < p.length, seq t ⊆ seq (t + 1) ∧ (seq (t + 1) \ seq t).card ≤ 1 := by
    intro t ht
    have htake : p.take (t + 1) = p.take t ++ [p[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht]
      rfl
    have hvars : PathVars (p.take (t + 1)) = insert (p[t].var) (PathVars (p.take t)) := by
      rw [htake, PathVars, List.map_append, List.map_singleton, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_comm]
      exact Finset.singleton_union _ _
    have hmap : seq (t + 1) = insert ((leafIdxEquiv h).symm p[t].var) (seq t) := by
      dsimp only [seq]
      rw [hvars, Finset.map_insert]
      rfl
    constructor
    · rw [hmap]
      exact Finset.subset_insert _ _
    · have hsub_sing : seq (t + 1) \ seq t ⊆ {((leafIdxEquiv h).symm p[t].var)} := by
        intro l hl
        rw [Finset.mem_sdiff, hmap, Finset.mem_insert] at hl
        rcases hl.1 with rfl | hin
        · exact Finset.mem_singleton_self _
        · exact absurd hin hl.2
      exact le_trans (Finset.card_le_card hsub_sing) (Finset.card_singleton _).le
  rcases ternary_tree_balanced_cut_spine h hh p.length seq hseq0 hseqM hstep with ⟨t, ht, hbal⟩
  rcases hw.split_at ht with ⟨v, hw1, hw2⟩
  let p1 := p.take t
  let p2 := p.drop t
  have hp_eq : p = p1 ++ p2 := (List.take_append_drop t p).symm
  have hro_app : PathReadOnce (p1 ++ p2) := hp_eq ▸ hro
  rw [pathReadOnce_append_iff] at hro_app
  rcases hro_app with ⟨hro1, hro2, hdisj⟩
  have hcons_app : PathConsistent x (p1 ++ p2) := hp_eq ▸ hcons
  rw [pathConsistent_append] at hcons_app
  rcases hcons_app with ⟨hcons1, hcons2⟩
  have hpv2_eq : PathVars p2 = Finset.univ \ PathVars p1 := by
    ext i
    have hi_all : i ∈ PathVars p1 ∪ PathVars p2 := by
      have : PathVars p1 ∪ PathVars p2 = Finset.univ := by
        rw [← hpv_univ, hp_eq]
        unfold PathVars
        rw [List.map_append, List.toFinset_append]
      rw [this]; exact Finset.mem_univ i
    rw [Finset.mem_sdiff]
    constructor
    · intro hi2
      exact ⟨Finset.mem_univ _, Finset.disjoint_right.mp hdisj hi2⟩
    · intro ⟨_, hi_not1⟩
      rcases Finset.mem_union.mp hi_all with hi1 | hi2
      · exact absurd hi1 hi_not1
      · exact hi2
  refine ⟨v, p1, p2, hp_eq, hw1, hw2, hbal, ?_, ?_⟩
  · exact ⟨p1, hw1, hro1, rfl, partialConsistent_of_pathConsistent Finset.Subset.rfl hcons1⟩
  · exact ⟨p2, hw2, hro2, hpv2_eq,
      partialConsistent_of_pathConsistent (by rw [hpv2_eq]) hcons2⟩

/-- Any `GateTree k h` with `1 ≤ h` and at least one accepting assignment satisfying
`EMPNoLargeCutRectangle T target R` forces `1 ≤ R`. -/
theorem empNoLargeCutRectangle_pos_of_accepting {k h R : Nat} (hh : 1 ≤ h)
    {T : GateTree k h} {target : Fin k}
    (hnoBad : EMPNoLargeCutRectangle T target R)
    (hex : ∃ x : LeafIdx h → Fin k, evalGateTree T x = target) :
    1 ≤ R := by
  classical
  rcases hex with ⟨x, hx⟩
  let seq : Nat → Finset (LeafIdx h) := fun t =>
    ((List.finRange (3 ^ h)).take t).toFinset.image (leafIdxEquiv h).symm
  have hseq0 : seq 0 = ∅ := by simp [seq]
  have hseqM : seq (3 ^ h) = Finset.univ := by
    ext l
    have htake_all : (List.finRange (3 ^ h)).take (3 ^ h) = List.finRange (3 ^ h) :=
      List.take_of_length_le (by simp)
    simp only [seq, htake_all, Finset.mem_image, List.mem_toFinset, List.mem_finRange,
      true_and, Finset.mem_univ]
    rw [iff_true]
    exact ⟨leafIdxEquiv h l, (leafIdxEquiv h).symm_apply_apply l⟩
  have hstep : ∀ t < 3 ^ h, seq t ⊆ seq (t + 1) ∧ (seq (t + 1) \ seq t).card ≤ 1 := by
    intro t ht
    have ht_len : t < (List.finRange (3 ^ h)).length := by simpa using ht
    let fr := List.finRange (3 ^ h)
    have ht_fr : t < fr.length := ht_len
    have htake : fr.take (t + 1) = fr.take t ++ [fr[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht_fr]
      rfl
    let idx := (leafIdxEquiv h).symm fr[t]
    have himg : seq (t + 1) = insert idx (seq t) := by
      ext l
      simp only [seq, fr, htake, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.image_union, Finset.image_singleton, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_insert, idx]
      exact or_comm
    constructor
    · rw [himg]
      exact Finset.subset_insert _ _
    · have hsub_sing : seq (t + 1) \ seq t ⊆ {idx} := by
        intro l hl
        rw [Finset.mem_sdiff, himg, Finset.mem_insert] at hl
        rcases hl.1 with rfl | hin
        · exact Finset.mem_singleton_self _
        · exact absurd hin hl.2
      exact le_trans (Finset.card_le_card hsub_sing) (Finset.card_singleton _).le
  rcases ternary_tree_balanced_cut_spine h hh (3 ^ h) seq hseq0 hseqM hstep with ⟨t, _, hbal⟩
  let S := seq t
  let a0 : S → Fin k := fun l => x l.1
  let b0 : (Finset.univ \ S : Finset (LeafIdx h)) → Fin k := fun l => x l.1
  have hmem : ∀ a ∈ ({a0} : Finset (S → Fin k)),
      ∀ b ∈ ({b0} : Finset ((Finset.univ \ S : Finset (LeafIdx h)) → Fin k)),
        evalGateTree T (fun l => if hl : l ∈ S then a ⟨l, hl⟩ else
          b ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩⟩) = target := by
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst ha hb
    have hfun : (fun l : LeafIdx h => if hl : l ∈ S then a0 ⟨l, hl⟩ else
        b0 ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩⟩) = x := by
      funext l
      by_cases hl : l ∈ S <;> simp [hl, a0, b0]
    rw [hfun]
    exact hx
  have hcard := hnoBad S hbal {a0} {b0} hmem
  simpa using hcard

open Classical in
/-- **Syntactic `1-NBP` Lower Bound for `4`-Invertible `TreeEval` (`emp18_syntactic_1nbp_treeEval_lb`):**
For `2 ≤ h` (`empLemma15Guard h`), any syntactic read-once branching program `P : SemanticNBP (3^h) k`
solving `evalGateTree T = target` (with at least one accepting input) and querying all leaves on
accepting walks satisfies `(k / (n ^ 26 * Nat.log2 k)) ^ h ≤ P.numVertices` whenever
`EMPNoLargeCutRectangle T target R` bounds balanced cut rectangles by
`empTreeEvalLB k n h * R ≤ acceptCount`. -/
theorem emp18_syntactic_1nbp_treeEval_lb {k n h R : Nat} (hh : 2 ≤ h)
    (T : GateTree k h) (_h4inv : T.IsFourInvertibleTree) (target : Fin k)
    (hnoBad : EMPNoLargeCutRectangle T target R)
    (hpos_ne : ∃ x : LeafIdx h → Fin k, evalGateTree T x = target)
    {P : SemanticNBP (3 ^ h) k}
    (hacc : Accepts P (fun x => decide (evalGateTree T (fun l => x (leafIdxEquiv h l)) = target)))
    (hsyn : IsSyntacticReadOnce P)
    (hall : ∀ x p, AcceptsPath P x p → p.length = 3 ^ h)
    (hmargin : empTreeEvalLB k n h * R ≤
      (Finset.univ.filter fun x : Fin (3 ^ h) → Fin k =>
        evalGateTree T (fun l => x (leafIdxEquiv h l)) = target).card) :
    empLemma15Guard h ∧ empTreeEvalLB k n h ≤ P.numVertices := by
  refine ⟨empLemma15Guard_of_two_le hh, ?_⟩
  let f : (Fin (3 ^ h) → Fin k) → Bool := fun x =>
    decide (evalGateTree T (fun l => x (leafIdxEquiv h l)) = target)
  let Pos := Finset.univ.filter fun x : Fin (3 ^ h) → Fin k => f x = true
  have hpos_eq : Pos = Finset.univ.filter fun x : Fin (3 ^ h) → Fin k =>
      evalGateTree T (fun l => x (leafIdxEquiv h l)) = target := by
    ext x
    simp [Pos, f, decide_eq_true_eq]
  let BalVerts := Finset.univ.filter fun v : Fin P.numVertices =>
    IsBalancedCut ((VarsPre P v).map (leafIdxEquiv h).symm.toEmbedding)
  let RectOf (v : Fin P.numVertices) : Finset (Fin (3 ^ h) → Fin k) :=
    SyntacticPreRect P v ∩ SyntacticSufRect P v
  have hcover : Pos ⊆ BalVerts.biUnion RectOf := by
    intro x hx
    have hfx : f x = true := (Finset.mem_filter.mp hx).2
    rcases (hacc x).mp hfx with ⟨p, hp⟩
    have hsem := isAllReachable_implies_accept (isSyntacticReadOnce_implies_allReachable hsyn)
    have hro := hsem x p hp
    have hlen := hall x p hp
    rcases exists_balanced_cut_on_path (by omega) hp.1 hro hlen x hp.2 with
      ⟨v, p1, p2, hp_eq, hw1, hw2, hbal1, _, _⟩
    have hpv_univ : PathVars p = Finset.univ :=
      Finset.eq_univ_of_card _
        (by simp [pathVars_card_of_readOnce hro, hlen])
    have hdisj_vs := varsPre_disjoint_varsSuf hsyn v
    have hpv1_sub : PathVars p1 ⊆ VarsPre P v := by
      intro i hi
      simp only [VarsPre, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p1, hw1, hi⟩
    have hpv2_sub : PathVars p2 ⊆ VarsSuf P v := by
      intro i hi
      simp only [VarsSuf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p2, hw2, hi⟩
    have hvars_eq : VarsPre P v = PathVars p1 := by
      apply Finset.Subset.antisymm _ hpv1_sub
      intro i hi
      have hnot_suf : i ∉ VarsSuf P v := Finset.disjoint_left.mp hdisj_vs hi
      have hnot_p2 : i ∉ PathVars p2 := fun h => hnot_suf (hpv2_sub h)
      have hi_union : i ∈ PathVars p1 ∪ PathVars p2 := by
        have hu : PathVars p1 ∪ PathVars p2 = Finset.univ := by
          rw [← hpv_univ, hp_eq]
          unfold PathVars
          rw [List.map_append, List.toFinset_append]
        rw [hu]; exact Finset.mem_univ i
      exact (Finset.mem_union.mp hi_union).resolve_right hnot_p2
    rw [Finset.mem_biUnion]
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvars_eq ▸ hbal1⟩, ?_⟩
    simp only [RectOf, Finset.mem_inter, SyntacticPreRect, SyntacticSufRect,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hcons_app := hp_eq ▸ hp.2
    rw [pathConsistent_append] at hcons_app
    exact ⟨⟨p1, hw1, hcons_app.1⟩, ⟨p2, hw2, hcons_app.2⟩⟩
  have hrect_le : ∀ v ∈ BalVerts, (RectOf v).card ≤ R := by
    intro v hv
    have hbalV : IsBalancedCut ((VarsPre P v).map (leafIdxEquiv h).symm.toEmbedding) :=
      (Finset.mem_filter.mp hv).2
    let SV := VarsPre P v
    let SLeaf := SV.map (leafIdxEquiv h).symm.toEmbedding
    let preProj : (Fin (3 ^ h) → Fin k) → (SLeaf → Fin k) := fun x l =>
      x ((leafIdxEquiv h) l.1)
    let sufProj : (Fin (3 ^ h) → Fin k) →
        ((Finset.univ \ SLeaf : Finset (LeafIdx h)) → Fin k) := fun x l =>
      x ((leafIdxEquiv h) l.1)
    let A : Finset (SLeaf → Fin k) := (SyntacticPreRect P v).image preProj
    let B : Finset ((Finset.univ \ SLeaf : Finset (LeafIdx h)) → Fin k) :=
      (SyntacticSufRect P v).image sufProj
    have hinj : Function.Injective (fun x : Fin (3 ^ h) → Fin k => (preProj x, sufProj x)) := by
      intro x y hxy
      funext i
      let l := (leafIdxEquiv h).symm i
      have hi_eq : (leafIdxEquiv h) l = i := (leafIdxEquiv h).apply_symm_apply i
      by_cases hl : l ∈ SLeaf
      · have := congrFun (Prod.ext_iff.mp hxy).1 ⟨l, hl⟩
        simpa [preProj, hi_eq] using this
      · have hlT : l ∈ (Finset.univ \ SLeaf : Finset (LeafIdx h)) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩
        have := congrFun (Prod.ext_iff.mp hxy).2 ⟨l, hlT⟩
        simpa [sufProj, hi_eq] using this
    have hcard_le : (RectOf v).card ≤ A.card * B.card := by
      calc (RectOf v).card ≤ (A ×ˢ B).card := by
            refine Finset.card_le_card_of_injOn (fun x => (preProj x, sufProj x)) ?_
              (fun x _ y _ hxy => hinj hxy)
            intro x hx
            have hx_mem : x ∈ SyntacticPreRect P v ∩ SyntacticSufRect P v := hx
            rw [Finset.mem_inter] at hx_mem
            exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx_mem.1, rfl⟩,
              Finset.mem_image.mpr ⟨x, hx_mem.2, rfl⟩⟩
        _ = A.card * B.card := Finset.card_product A B
    have hglue : ∀ a ∈ A, ∀ b ∈ B,
        evalGateTree T (fun l => if hl : l ∈ SLeaf then a ⟨l, hl⟩ else
          b ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩⟩) = target := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
      have hsyn_ok := syntactic_rectangle_property (f := f) hacc hsyn v hx hy
      have hz_eq : (fun l : LeafIdx h => if hl : l ∈ SLeaf then preProj x ⟨l, hl⟩ else
          sufProj y ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩⟩) =
          fun l => (if (leafIdxEquiv h l) ∈ VarsPre P v then x (leafIdxEquiv h l)
            else y (leafIdxEquiv h l)) := by
        funext l
        have hiff : l ∈ SLeaf ↔ (leafIdxEquiv h l) ∈ VarsPre P v := by
          dsimp only [SLeaf]
          rw [Finset.mem_map]
          constructor
          · rintro ⟨i, hi, heq⟩
            have heq' : (leafIdxEquiv h).symm i = l := heq
            have : leafIdxEquiv h l = i := ((leafIdxEquiv h).symm_apply_eq.mp heq').symm
            exact this ▸ hi
          · intro hl_v
            exact ⟨leafIdxEquiv h l, hl_v, (leafIdxEquiv h).symm_apply_apply l⟩
        by_cases hl : l ∈ SLeaf
        · have hl2 : (leafIdxEquiv h l) ∈ VarsPre P v := hiff.mp hl
          simp [hl, hl2, preProj]
        · have hl2 : (leafIdxEquiv h l) ∉ VarsPre P v := fun h => hl (hiff.mpr h)
          simp [hl, hl2, sufProj]
      rw [hz_eq]
      exact decide_eq_true_eq.mp hsyn_ok
    exact le_trans hcard_le (hnoBad SLeaf hbalV A B hglue)
  have hpos_le : Pos.card ≤ P.numVertices * R := by
    calc Pos.card ≤ (BalVerts.biUnion RectOf).card := Finset.card_le_card hcover
      _ ≤ ∑ v ∈ BalVerts, (RectOf v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ BalVerts, R := Finset.sum_le_sum hrect_le
      _ = BalVerts.card * R := by simp
      _ ≤ P.numVertices * R := by
          refine Nat.mul_le_mul_right R ?_
          have hb : BalVerts ⊆ Finset.univ := Finset.subset_univ _
          calc BalVerts.card ≤ (Finset.univ : Finset (Fin P.numVertices)).card :=
                Finset.card_le_card hb
            _ = P.numVertices := Finset.card_fin P.numVertices
  rw [hpos_eq] at hpos_le
  have hR_pos : 0 < R := empNoLargeCutRectangle_pos_of_accepting (by omega) hnoBad hpos_ne
  have hmul_le : empTreeEvalLB k n h * R ≤ P.numVertices * R := le_trans hmargin hpos_le
  exact Nat.le_of_mul_le_mul_right hmul_le hR_pos

open Classical in
/-- **Unrestricted `k`-ary Semantic `1-NBP` Lower Bound (`emp18_semantic_1nbp_k_ary_lb`):**
For any `2 ≤ h` (`empLemma15Guard h`), any `P : SemanticNBP (3^h) k` satisfying
`IsSemanticReadOnceAccept P` (no syntactic restriction!) solving `evalGateTree T = target`
(with at least one accepting input) and querying all leaves on accepting paths satisfies
`(empTreeEvalLB k n h) / 2 ^ (3 ^ h) ≤ P.numVertices` whenever `EMPNoLargeCutRectangle T target R`
holds with `empTreeEvalLB k n h * R ≤ acceptCount`. -/
theorem emp18_semantic_1nbp_k_ary_lb {k n h R : Nat} (hh : 2 ≤ h)
    (T : GateTree k h) (_h4inv : T.IsFourInvertibleTree) (target : Fin k)
    (hnoBad : EMPNoLargeCutRectangle T target R)
    (hpos_ne : ∃ x : LeafIdx h → Fin k, evalGateTree T x = target)
    {P : SemanticNBP (3 ^ h) k}
    (hacc : Accepts P (fun x => decide (evalGateTree T (fun l => x (leafIdxEquiv h l)) = target)))
    (hsem : IsSemanticReadOnceAccept P)
    (hall : ∀ x p, AcceptsPath P x p → p.length = 3 ^ h)
    (hmargin : empTreeEvalLB k n h * R ≤
      (Finset.univ.filter fun x : Fin (3 ^ h) → Fin k =>
        evalGateTree T (fun l => x (leafIdxEquiv h l)) = target).card) :
    empLemma15Guard h ∧ empTreeEvalLB k n h / 2 ^ (3 ^ h) ≤ P.numVertices := by
  refine ⟨empLemma15Guard_of_two_le hh, ?_⟩
  let f : (Fin (3 ^ h) → Fin k) → Bool := fun x =>
    decide (evalGateTree T (fun l => x (leafIdxEquiv h l)) = target)
  let Pos := Finset.univ.filter fun x : Fin (3 ^ h) → Fin k => f x = true
  have hpos_eq : Pos = Finset.univ.filter fun x : Fin (3 ^ h) → Fin k =>
      evalGateTree T (fun l => x (leafIdxEquiv h l)) = target := by
    ext x
    simp [Pos, f, decide_eq_true_eq]
  let BalPairs := ((Finset.univ : Finset (Fin P.numVertices)) ×ˢ
      (Finset.univ : Finset (Finset (Fin (3 ^ h))))).filter
    fun p => IsBalancedCut (p.2.map (leafIdxEquiv h).symm.toEmbedding)
  let Bucket (vs : Fin P.numVertices × Finset (Fin (3 ^ h))) :
      Finset (Fin (3 ^ h) → Fin k) :=
    Pos.filter fun x =>
      (fun i : vs.2 => x i.1) ∈ SegmentAccepts P P.start vs.1 vs.2 ∧
      (fun j : (Finset.univ \ vs.2 : Finset (Fin (3 ^ h))) => x j.1) ∈
        SegmentAccepts P vs.1 P.accept (Finset.univ \ vs.2)
  have hcover : Pos ⊆ BalPairs.biUnion Bucket := by
    intro x hx
    have hfx : f x = true := (Finset.mem_filter.mp hx).2
    rcases (hacc x).mp hfx with ⟨p, hp⟩
    have hro := hsem x p hp
    have hlen := hall x p hp
    rcases exists_balanced_cut_on_path (by omega) hp.1 hro hlen x hp.2 with
      ⟨v, p1, p2, _, _, _, hbal, hs1, hs2⟩
    rw [Finset.mem_biUnion]
    refine ⟨(v, PathVars p1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hbal⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hx, hs1, hs2⟩
  have hbucket_le : ∀ vs ∈ BalPairs, (Bucket vs).card ≤ R := by
    rintro ⟨v, S⟩ hvs
    have hbal : IsBalancedCut (S.map (leafIdxEquiv h).symm.toEmbedding) :=
      (Finset.mem_filter.mp hvs).2
    let SLeaf := S.map (leafIdxEquiv h).symm.toEmbedding
    let injMap : (Fin (3 ^ h) → Fin k) →
        (S → Fin k) × ((Finset.univ \ S : Finset (Fin (3 ^ h))) → Fin k) := fun x =>
      ((fun i : S => x i.1), (fun j : (Finset.univ \ S : Finset (Fin (3 ^ h))) => x j.1))
    have hinj : Function.Injective injMap := by
      intro x y hxy
      funext i
      by_cases hi : i ∈ S
      · have := congrFun (Prod.ext_iff.mp hxy).1 ⟨i, hi⟩
        simpa [injMap] using this
      · have hiT : i ∈ (Finset.univ \ S : Finset (Fin (3 ^ h))) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
        have := congrFun (Prod.ext_iff.mp hxy).2 ⟨i, hiT⟩
        simpa [injMap] using this
    let SegPre := Finset.univ.filter fun a : S → Fin k => a ∈ SegmentAccepts P P.start v S
    let SegSuf := Finset.univ.filter fun b : (Finset.univ \ S : Finset (Fin (3 ^ h))) → Fin k =>
      b ∈ SegmentAccepts P v P.accept (Finset.univ \ S)
    have hcard_le : (Bucket (v, S)).card ≤ SegPre.card * SegSuf.card := by
      calc (Bucket (v, S)).card ≤ (SegPre ×ˢ SegSuf).card := by
            refine Finset.card_le_card_of_injOn injMap ?_ (fun x _ y _ hxy => hinj hxy)
            intro x hx
            have hfx := (Finset.mem_filter.mp hx).2
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx.1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx.2⟩⟩
        _ = SegPre.card * SegSuf.card := Finset.card_product _ _
    let castA : (S → Fin k) → (SLeaf → Fin k) := fun a l =>
      a ⟨leafIdxEquiv h l.1, by
        have hl := (Finset.mem_map.mp l.2)
        rcases hl with ⟨i, hi, heq⟩
        have heq' : (leafIdxEquiv h).symm i = l.1 := heq
        have : leafIdxEquiv h l.1 = i := ((leafIdxEquiv h).symm_apply_eq.mp heq').symm
        exact this ▸ hi⟩
    let castB : ((Finset.univ \ S : Finset (Fin (3 ^ h))) → Fin k) →
        ((Finset.univ \ SLeaf : Finset (LeafIdx h)) → Fin k) := fun b l =>
      b ⟨leafIdxEquiv h l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hi =>
        (Finset.mem_sdiff.mp l.2).2
          (Finset.mem_map.mpr ⟨leafIdxEquiv h l.1, hi, (leafIdxEquiv h).symm_apply_apply l.1⟩)⟩⟩
    let A := SegPre.image castA
    let B := SegSuf.image castB
    have hA_eq : SegPre.card ≤ A.card := by
      refine Finset.card_le_card_of_injOn castA (fun _ ha => Finset.mem_image.mpr ⟨_, ha, rfl⟩) ?_
      intro a1 _ a2 _ h12
      funext ⟨i, hi⟩
      have hiS : (leafIdxEquiv h).symm i ∈ SLeaf := Finset.mem_map.mpr ⟨i, hi, rfl⟩
      have := congrFun h12 ⟨(leafIdxEquiv h).symm i, hiS⟩
      simpa [castA] using this
    have hB_eq : SegSuf.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn castB (fun _ hb => Finset.mem_image.mpr ⟨_, hb, rfl⟩) ?_
      intro b1 _ b2 _ h12
      funext ⟨i, hi⟩
      have hin : (leafIdxEquiv h).symm i ∈ (Finset.univ \ SLeaf : Finset (LeafIdx h)) := by
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hm => ?_⟩
        rcases Finset.mem_map.mp hm with ⟨j, hj, heqj⟩
        have heqj' : (leafIdxEquiv h).symm j = (leafIdxEquiv h).symm i := heqj
        have hij : j = i := (leafIdxEquiv h).symm.injective heqj'
        exact (Finset.mem_sdiff.mp hi).2 (hij ▸ hj)
      have := congrFun h12 ⟨(leafIdxEquiv h).symm i, hin⟩
      simpa [castB] using this
    have hglue : ∀ a' ∈ A, ∀ b' ∈ B,
        evalGateTree T (fun l => if hl : l ∈ SLeaf then a' ⟨l, hl⟩ else
          b' ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩⟩) = target := by
      intro a' ha' b' hb'
      rcases Finset.mem_image.mp ha' with ⟨a, ha_seg, rfl⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb_seg, rfl⟩
      rcases (Finset.mem_filter.mp ha_seg).2 with ⟨p1, hw1, _, hpv1, hpa1⟩
      rcases (Finset.mem_filter.mp hb_seg).2 with ⟨p2, hw2, _, hpv2, hpa2⟩
      let z : Fin (3 ^ h) → Fin k := fun i =>
        if hi : i ∈ S then a ⟨i, hi⟩
        else b ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩
      have hcp1 : PathConsistent z p1 := by
        intro e he
        have heS : e.var ∈ S := hpv1 ▸ mem_pathVars_iff.mpr ⟨e, he, rfl⟩
        have hp := hpa1 e he
        dsimp only [z]
        rw [dite_eq_left_of_eq_true (eq_true heS)]
        exact hp.2
      have hcp2 : PathConsistent z p2 := by
        intro e he
        have heT : e.var ∈ (Finset.univ \ S : Finset (Fin (3 ^ h))) :=
          hpv2 ▸ mem_pathVars_iff.mpr ⟨e, he, rfl⟩
        have hinS : e.var ∉ S := (Finset.mem_sdiff.mp heT).2
        have hp := hpa2 e he
        dsimp only [z]
        rw [dite_eq_right_of_eq_false (eq_false hinS)]
        exact hp.2
      have hfz : f z = true :=
        (hacc z).mpr ⟨p1 ++ p2, hw1.append hw2, pathConsistent_append.mpr ⟨hcp1, hcp2⟩⟩
      have hz_leaf : (fun l : LeafIdx h => if hl : l ∈ SLeaf then castA a ⟨l, hl⟩ else
          castB b ⟨l, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hl⟩⟩) =
          fun l => z (leafIdxEquiv h l) := by
        funext l
        have hiff : l ∈ SLeaf ↔ (leafIdxEquiv h l) ∈ S := by
          dsimp only [SLeaf]; rw [Finset.mem_map]
          constructor
          · rintro ⟨i, hi, heq⟩
            have heq' : (leafIdxEquiv h).symm i = l := heq
            exact ((leafIdxEquiv h).symm_apply_eq.mp heq').symm ▸ hi
          · intro hl; exact ⟨leafIdxEquiv h l, hl, (leafIdxEquiv h).symm_apply_apply l⟩
        by_cases hl : l ∈ SLeaf
        · have hl2 := hiff.mp hl
          simp [hl, hl2, z, castA]
        · have hl2 : (leafIdxEquiv h l) ∉ S := fun h => hl (hiff.mpr h)
          simp [hl, hl2, z, castB]
      rw [hz_leaf]
      exact decide_eq_true_eq.mp hfz
    have hAB_le := hnoBad SLeaf hbal A B hglue
    exact le_trans hcard_le (le_trans (Nat.mul_le_mul hA_eq hB_eq) hAB_le)
  have hbal_card : BalPairs.card ≤ P.numVertices * 2 ^ (3 ^ h) := by
    have hsub : BalPairs ⊆ (Finset.univ : Finset (Fin P.numVertices)) ×ˢ
        (Finset.univ : Finset (Finset (Fin (3 ^ h)))) := Finset.filter_subset _ _
    have hfs : (Finset.univ : Finset (Finset (Fin (3 ^ h)))) =
        (Finset.univ : Finset (Fin (3 ^ h))).powerset := Finset.powerset_univ.symm
    calc BalPairs.card ≤ ((Finset.univ : Finset (Fin P.numVertices)) ×ˢ
          (Finset.univ : Finset (Finset (Fin (3 ^ h))))).card := Finset.card_le_card hsub
      _ = P.numVertices * 2 ^ (3 ^ h) := by
          rw [Finset.card_product, Finset.card_fin, hfs, Finset.card_powerset, Finset.card_fin]
  have hpos_le : Pos.card ≤ P.numVertices * 2 ^ (3 ^ h) * R := by
    calc Pos.card ≤ (BalPairs.biUnion Bucket).card := Finset.card_le_card hcover
      _ ≤ ∑ vs ∈ BalPairs, (Bucket vs).card := Finset.card_biUnion_le
      _ ≤ ∑ _vs ∈ BalPairs, R := Finset.sum_le_sum hbucket_le
      _ = BalPairs.card * R := by simp
      _ ≤ P.numVertices * 2 ^ (3 ^ h) * R := Nat.mul_le_mul_right R hbal_card
  rw [hpos_eq] at hpos_le
  have hR_pos : 0 < R := empNoLargeCutRectangle_pos_of_accepting (by omega) hnoBad hpos_ne
  have hmul : empTreeEvalLB k n h ≤ P.numVertices * 2 ^ (3 ^ h) :=
    Nat.le_of_mul_le_mul_right (le_trans hmargin hpos_le) hR_pos
  exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])

end PNP.EMPFourInvertibleTreeEval1NBPLB
