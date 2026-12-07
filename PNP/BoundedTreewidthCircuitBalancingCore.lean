/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultDisjointCircuitEquivCore
import PNP.BagTreeCompactionCore
import PNP.CanonicalGraphWidthFamilies
import PNP.MonotoneAlgebraicCore

/-!
# Bounded-Treewidth Circuit Balancing Core (`Jansen–Sarma '10/'14`)

This module establishes the core bounded-treewidth balancing and monotone homomorphism hierarchy
theorems:

1. **Jansen–Sarma (`'10`/`'14`) Bounded-Treewidth Circuit Balancing (`SC^0[tw=O(1)] ⊆ NC^1`):**
   - Formalizes Boolean `B_2` DAG circuits (`BoolDAG n`), Boolean formulas (`BoolFormula n`),
     bounded-treewidth `BinBagTree` decompositions (`DAGTreeDecomp G k`), and `InBoolNC1`.
   - Implements the constructive balanced `1`-hole centroid separator compiler
     `jansenSarmaCompileBool` (*MFCS '10*, `doi:10.1007/978-3-642-13182-0_21`, `arXiv:0910.1427`;
     *Theory Comput. Syst.* 2014, `doi:10.1007/s00224-013-9519-3`), compiling any `tw ≤ k` size-`s`
     Boolean DAG into an equivalent `BoolFormula` of depth `O((k + 1)^2 * log s)` and size
     `2^{O(k * log s)} = poly(s)` for fixed `k` (`sc0_boundedTw_subset_nc1`), plus the algebraic
     `VP_{md}` depth-balancing companion via `PNP.MultDisjointCircuitEquivCore`.

2. **Komarath–Pandey–Rahul (`KPR '22/'23`) Monotone Homomorphism Hierarchy (`mVF ⊊ mVBP ⊊ mVP`):**
   - Formalizes homomorphism polynomials `Hom_{H, n}` (*Algorithmica* 2023,
     `doi:10.1007/s00453-023-01108-0`, `arXiv:2011.04778`), elimination treedepth (`td`),
     pathwidth (`pw`), and treewidth (`tw`), together with monotone compilers into formulas (`mVF`),
     ABPs (`mVBP`), and circuits (`mVP`).
   - Certifies exact `(tw, pw, td)` triples on paths `P_1..P_8` (`td = ⌊log_2 m⌋ + 1`, `pw = 1`
     for `m ≥ 2`) and Scheffler ternary trees `T_0..T_3` (`tw ≤ 1`, `pw(T_h) = h`), separating
     `mVF ⊊ mVBP ⊊ mVP`.

3. **Mandatory Falsifier Scope Guards:**
   - **Monotone-Only Scope of `Hom_{H,n}` (`homK3_traceCube_witness`):** Proves
     `6 * homK3_4 X = Matrix.trace (X * X * X)` on `4×4` symmetric zero-diagonal matrices, with
     choice-free `decide` witness `8088 / 6 = 1348` demonstrating why `Hom_{K_3, n}` drops
     non-monotonically from monotone `Θ(n^3)` to `O(n^ω)` via subtraction/division.
   - **Syntactic vs. Semantic Non-Transfer Guard (`syntactic_tw_non_transfer_guard`):** Constructs
     equivalent `BoolDAG`s computing `x₀` whose syntactic circuit DAGs have `tw = 0` vs `tw ≥ k`,
     proving syntactic `tw(C) = Ω(k)` on one DAG yields neither semantic `tw = ω(1)` nor a `B_2`
     functional lower bound, leaving non-monotone `VF ⊊ VBP ⊊ VP ⊊ VNP` and `P ⊄ NC^1` open.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.BoundedTreewidthCircuitBalancingCore

open scoped BigOperators
open Matrix
open PNP.DAGResolutionWidthSize
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies
open PNP.BagTreeCompactionCore
open PNP.WeaklySkewAndABPEquivCore
open PNP.MultDisjointCircuitEquivCore

/-! ## Section 1: Boolean `B_2` DAGs, Formulas, & Jansen–Sarma `O(k^2 log s)` Balancing -/

/-- Gates of a fan-in-`2` Boolean circuit DAG over `{const, var, not, and, or}` (`B_2`). -/
inductive BoolGate (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | not (u : Nat)
  | and (u v : Nat)
  | or (u v : Nat)
  deriving DecidableEq, Repr

/-- Children wire indices read by a `BoolGate n`. -/
def BoolGate.inputs {n : Nat} : BoolGate n → List Nat
  | .const _ => []
  | .var _ => []
  | .not u => [u]
  | .and u v => [u, v]
  | .or u v => [u, v]

/-- Topological Boolean DAG circuit (`BoolDAG n`) with designated output wire. -/
structure BoolDAG (n : Nat) where
  gates : List (BoolGate n)
  output : Nat
  deriving DecidableEq, Repr

/-- Wire-count size `gates.length + 1` of a `BoolDAG n`. -/
def BoolDAG.size {n : Nat} (G : BoolDAG n) : Nat :=
  G.gates.length + 1

/-- Check acyclicity (`u < idx`) on gate `idx` and output index bounds `output < gates.length`. -/
def BoolDAG.WellFormed {n : Nat} (G : BoolDAG n) : Bool :=
  decide (G.output < G.gates.length) &&
  (List.finRange G.gates.length).all fun idx =>
    (G.gates[idx]).inputs.all fun u => decide (u < idx.val)

/-- Evaluate a single `BoolGate n` from already-computed wire values `vals`. -/
def evalBoolGateAt {n : Nat} (x : Fin n → Bool) (vals : List Bool) : BoolGate n → Bool
  | .const b => b
  | .var i => x i
  | .not u => !(vals.getD u false)
  | .and u v => vals.getD u false && vals.getD v false
  | .or u v => vals.getD u false || vals.getD v false

/-- Sequentially compute all wire values of a gate list. -/
def evalBoolGateList {n : Nat} (x : Fin n → Bool) (gs : List (BoolGate n)) : List Bool :=
  gs.foldl (fun vals g => vals ++ [evalBoolGateAt x vals g]) []

/-- Evaluate the designated output wire of a `BoolDAG n` on input `x : Fin n → Bool`. -/
def BoolDAG.eval {n : Nat} (G : BoolDAG n) (x : Fin n → Bool) : Bool :=
  (evalBoolGateList x G.gates).getD G.output false

/-- Explicit Boolean `B_2` formula tree (`BoolFormula n`). -/
inductive BoolFormula (n : Nat) where
  | const (b : Bool)
  | var (i : Fin n)
  | not (a : BoolFormula n)
  | and (a b : BoolFormula n)
  | or (a b : BoolFormula n)
  deriving DecidableEq, Repr

/-- Leaf-and-gate count of a `BoolFormula n`. -/
def BoolFormula.size {n : Nat} : BoolFormula n → Nat
  | .const _ => 1
  | .var _ => 1
  | .not a => 1 + a.size
  | .and a b => 1 + a.size + b.size
  | .or a b => 1 + a.size + b.size

/-- Maximum nesting depth of a `BoolFormula n`. -/
def BoolFormula.depth {n : Nat} : BoolFormula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .not a => 1 + a.depth
  | .and a b => 1 + max a.depth b.depth
  | .or a b => 1 + max a.depth b.depth

/-- Evaluate a `BoolFormula n` on Boolean input `x : Fin n → Bool`. -/
def BoolFormula.eval {n : Nat} (x : Fin n → Bool) : BoolFormula n → Bool
  | .const b => b
  | .var i => x i
  | .not a => !(a.eval x)
  | .and a b => a.eval x && b.eval x
  | .or a b => a.eval x || b.eval x

/-- Monotonicity of `Nat.log2`. -/
theorem log2_mono_nat : ∀ {a b : Nat}, a ≤ b → Nat.log2 a ≤ Nat.log2 b
  | a, b, h => by
      by_cases ha : 2 ≤ a
      · have hb : 2 ≤ b := Nat.le_trans ha h
        rw [Nat.log2_def, ite_eq_left ha]
        conv_rhs => rw [Nat.log2_def, ite_eq_left hb]
        exact Nat.succ_le_succ (log2_mono_nat (Nat.div_le_div_right h))
      · have ha0 : Nat.log2 a = 0 := by rw [Nat.log2_def, ite_eq_right ha]
        rw [ha0]; exact Nat.zero_le _
termination_by _ b _ => b
decreasing_by omega

/-- Balanced binary conjunction over a list of `BoolFormula n`. -/
def balAndList {n : Nat} : List (BoolFormula n) → BoolFormula n
  | [] => .const true
  | [f] => f
  | a :: b :: cs =>
      let m := (a :: b :: cs).length / 2
      .and (balAndList ((a :: b :: cs).take m)) (balAndList ((a :: b :: cs).drop m))
termination_by fs => fs.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Balanced binary disjunction over a list of `BoolFormula n`. -/
def balOrList {n : Nat} : List (BoolFormula n) → BoolFormula n
  | [] => .const false
  | [f] => f
  | a :: b :: cs =>
      let m := (a :: b :: cs).length / 2
      .or (balOrList ((a :: b :: cs).take m)) (balOrList ((a :: b :: cs).drop m))
termination_by fs => fs.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- Semantic equivalence of `balAndList` with `List.all` on `.eval`. -/
theorem balAndList_eval {n : Nat} (x : Fin n → Bool) (fs : List (BoolFormula n)) :
    (balAndList fs).eval x = fs.all (fun f => f.eval x) := by
  suffices h : ∀ L (gs : List (BoolFormula n)), gs.length ≤ L →
      (balAndList gs).eval x = gs.all (fun f => f.eval x) from h fs.length fs le_rfl
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro gs hL
      cases gs with
      | nil => simp [balAndList, BoolFormula.eval]
      | cons a tl =>
          cases tl with
          | nil => simp [balAndList]
          | cons b cs =>
              have hlen : (a :: b :: cs).length = cs.length + 2 := List.length_cons
              have hm1 : ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length < L := by
                rw [List.length_take]; omega
              have hm2 : ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length < L := by
                rw [List.length_drop]; omega
              rw [balAndList]
              dsimp only [BoolFormula.eval]
              rw [ih _ hm1 _ le_rfl, ih _ hm2 _ le_rfl]
              have hsplit : (a :: b :: cs).take ((a :: b :: cs).length / 2) ++
                  (a :: b :: cs).drop ((a :: b :: cs).length / 2) = a :: b :: cs :=
                List.take_append_drop _ _
              conv_rhs => rw [← hsplit, List.all_append]

/-- Semantic equivalence of `balOrList` with `List.any` on `.eval`. -/
theorem balOrList_eval {n : Nat} (x : Fin n → Bool) (fs : List (BoolFormula n)) :
    (balOrList fs).eval x = fs.any (fun f => f.eval x) := by
  suffices h : ∀ L (gs : List (BoolFormula n)), gs.length ≤ L →
      (balOrList gs).eval x = gs.any (fun f => f.eval x) from h fs.length fs le_rfl
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro gs hL
      cases gs with
      | nil => simp [balOrList, BoolFormula.eval]
      | cons a tl =>
          cases tl with
          | nil => simp [balOrList]
          | cons b cs =>
              have hlen : (a :: b :: cs).length = cs.length + 2 := List.length_cons
              have hm1 : ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length < L := by
                rw [List.length_take]; omega
              have hm2 : ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length < L := by
                rw [List.length_drop]; omega
              rw [balOrList]
              dsimp only [BoolFormula.eval]
              rw [ih _ hm1 _ le_rfl, ih _ hm2 _ le_rfl]
              have hsplit : (a :: b :: cs).take ((a :: b :: cs).length / 2) ++
                  (a :: b :: cs).drop ((a :: b :: cs).length / 2) = a :: b :: cs :=
                List.take_append_drop _ _
              conv_rhs => rw [← hsplit, List.any_append]

/-- Tight height bound for balanced binary lists: `0` for `m ≤ 1`, `Nat.log2 (m - 1) + 1` for `m ≥ 2`. -/
def balListDepth (m : Nat) : Nat :=
  if m ≤ 1 then 0 else Nat.log2 (m - 1) + 1

private theorem balListDepth_mono : ∀ {a b : Nat}, a ≤ b → balListDepth a ≤ balListDepth b
  | a, b, h => by
      dsimp only [balListDepth]
      by_cases ha : a ≤ 1
      · rw [ite_eq_left ha]; exact Nat.zero_le _
      · have hb : ¬ (b ≤ 1) := by omega
        rw [ite_eq_right ha, ite_eq_right hb]
        exact Nat.succ_le_succ (log2_mono_nat (by omega))

private theorem balListDepth_le_self (m : Nat) : balListDepth m ≤ m := by
  dsimp only [balListDepth]
  by_cases hm : m ≤ 1
  · rw [ite_eq_left hm]; exact Nat.zero_le _
  · rw [ite_eq_right hm]
    have hpow := Nat.log2_self_le (by omega : m - 1 ≠ 0)
    have hlt : Nat.log2 (m - 1) < 2 ^ Nat.log2 (m - 1) :=
      Nat.lt_pow_self (by decide : 1 < 2)
    omega

private theorem log2_two_pow_sub_one (k : Nat) : Nat.log2 (2 ^ (k + 1) - 1) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hge2 : 2 ≤ 2 ^ (k + 1 + 1) - 1 := by
        have := Nat.one_le_two_pow (n := k + 1)
        rw [Nat.pow_succ']
        omega
      have hdiv : (2 ^ (k + 1 + 1) - 1) / 2 = 2 ^ (k + 1) - 1 := by
        have := Nat.one_le_two_pow (n := k + 1)
        rw [Nat.pow_succ']
        omega
      rw [Nat.log2_def, ite_eq_left hge2, hdiv, ih]

private theorem balListDepth_two_pow_le (K : Nat) : balListDepth (2 ^ K) ≤ K := by
  cases K with
  | zero => decide
  | succ k =>
      dsimp only [balListDepth]
      have hgt : ¬ (2 ^ (k + 1) ≤ 1) := by
        have := Nat.one_le_two_pow (n := k)
        rw [Nat.pow_succ']
        omega
      rw [ite_eq_right hgt, log2_two_pow_sub_one k]

/-- Log-depth bound `depth ≤ D + balListDepth fs.length` for `balAndList`. -/
theorem balAndList_depth_le {n : Nat} (fs : List (BoolFormula n)) (D : Nat)
    (hD : ∀ f ∈ fs, f.depth ≤ D) :
    (balAndList fs).depth ≤ D + balListDepth fs.length := by
  suffices h : ∀ L (gs : List (BoolFormula n)), gs.length ≤ L →
      (∀ f ∈ gs, f.depth ≤ D) → (balAndList gs).depth ≤ D + balListDepth gs.length from
    h fs.length fs le_rfl hD
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro gs hL hgs
      cases gs with
      | nil => simp [balAndList, BoolFormula.depth, balListDepth]
      | cons a tl =>
          cases tl with
          | nil =>
              simp only [balAndList, List.length_singleton]
              exact (hgs a List.mem_cons_self).trans (Nat.le_add_right _ _)
          | cons b cs =>
              have hlen : (a :: b :: cs).length = cs.length + 2 := List.length_cons
              have ht : ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length =
                  (a :: b :: cs).length / 2 := by rw [List.length_take]; omega
              have hd : ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length =
                  (a :: b :: cs).length - (a :: b :: cs).length / 2 := List.length_drop
              have h1 := ih ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length
                (by rw [ht]; omega) _ le_rfl fun z hz => hgs z (List.mem_of_mem_take hz)
              have h2 := ih ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length
                (by rw [hd]; omega) _ le_rfl fun z hz => hgs z (List.mem_of_mem_drop hz)
              rw [ht] at h1
              rw [hd] at h2
              have hge2 : ¬ ((a :: b :: cs).length ≤ 1) := by omega
              have hb1 : balListDepth ((a :: b :: cs).length / 2) + 1 ≤
                  balListDepth (a :: b :: cs).length := by
                by_cases h1le : (a :: b :: cs).length / 2 ≤ 1
                · simp only [balListDepth, ite_eq_left h1le, ite_eq_right hge2]; omega
                · simp only [balListDepth, ite_eq_right h1le, ite_eq_right hge2]
                  have hpos : 0 < (a :: b :: cs).length / 2 - 1 := by omega
                  have hmul : Nat.log2 ((a :: b :: cs).length / 2 - 1) + 1 =
                      Nat.log2 (2 * ((a :: b :: cs).length / 2 - 1)) := by
                    rw [Nat.log2_two_mul hpos.ne']
                  have hle := log2_mono_nat (by omega :
                    2 * ((a :: b :: cs).length / 2 - 1) ≤ (a :: b :: cs).length - 1)
                  omega
              have hb2 : balListDepth ((a :: b :: cs).length - (a :: b :: cs).length / 2) + 1 ≤
                  balListDepth (a :: b :: cs).length := by
                by_cases h2le : (a :: b :: cs).length - (a :: b :: cs).length / 2 ≤ 1
                · simp only [balListDepth, ite_eq_left h2le, ite_eq_right hge2]; omega
                · simp only [balListDepth, ite_eq_right h2le, ite_eq_right hge2]
                  have hpos : 0 < (a :: b :: cs).length - (a :: b :: cs).length / 2 - 1 := by omega
                  have hmul : Nat.log2 ((a :: b :: cs).length - (a :: b :: cs).length / 2 - 1) + 1 =
                      Nat.log2 (2 * ((a :: b :: cs).length - (a :: b :: cs).length / 2 - 1)) := by
                    rw [Nat.log2_two_mul hpos.ne']
                  have hle := log2_mono_nat (by omega :
                    2 * ((a :: b :: cs).length - (a :: b :: cs).length / 2 - 1) ≤
                      (a :: b :: cs).length - 1)
                  omega
              rw [balAndList]
              dsimp only [BoolFormula.depth]
              omega

/-- Log-depth bound `depth ≤ D + balListDepth fs.length` for `balOrList`. -/
theorem balOrList_depth_le {n : Nat} (fs : List (BoolFormula n)) (D : Nat)
    (hD : ∀ f ∈ fs, f.depth ≤ D) :
    (balOrList fs).depth ≤ D + balListDepth fs.length := by
  suffices h : ∀ L (gs : List (BoolFormula n)), gs.length ≤ L →
      (∀ f ∈ gs, f.depth ≤ D) → (balOrList gs).depth ≤ D + balListDepth gs.length from
    h fs.length fs le_rfl hD
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro gs hL hgs
      cases gs with
      | nil => simp [balOrList, BoolFormula.depth, balListDepth]
      | cons a tl =>
          cases tl with
          | nil =>
              simp only [balOrList, List.length_singleton]
              exact (hgs a List.mem_cons_self).trans (Nat.le_add_right _ _)
          | cons b cs =>
              have hlen : (a :: b :: cs).length = cs.length + 2 := List.length_cons
              have ht : ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length =
                  (a :: b :: cs).length / 2 := by rw [List.length_take]; omega
              have hd : ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length =
                  (a :: b :: cs).length - (a :: b :: cs).length / 2 := List.length_drop
              have h1 := ih ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length
                (by rw [ht]; omega) _ le_rfl fun z hz => hgs z (List.mem_of_mem_take hz)
              have h2 := ih ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length
                (by rw [hd]; omega) _ le_rfl fun z hz => hgs z (List.mem_of_mem_drop hz)
              rw [ht] at h1
              rw [hd] at h2
              have hge2 : ¬ ((a :: b :: cs).length ≤ 1) := by omega
              have hb1 : balListDepth ((a :: b :: cs).length / 2) + 1 ≤
                  balListDepth (a :: b :: cs).length := by
                by_cases h1le : (a :: b :: cs).length / 2 ≤ 1
                · simp only [balListDepth, ite_eq_left h1le, ite_eq_right hge2]; omega
                · simp only [balListDepth, ite_eq_right h1le, ite_eq_right hge2]
                  have hpos : 0 < (a :: b :: cs).length / 2 - 1 := by omega
                  have hmul : Nat.log2 ((a :: b :: cs).length / 2 - 1) + 1 =
                      Nat.log2 (2 * ((a :: b :: cs).length / 2 - 1)) := by
                    rw [Nat.log2_two_mul hpos.ne']
                  have hle := log2_mono_nat (by omega :
                    2 * ((a :: b :: cs).length / 2 - 1) ≤ (a :: b :: cs).length - 1)
                  omega
              have hb2 : balListDepth ((a :: b :: cs).length - (a :: b :: cs).length / 2) + 1 ≤
                  balListDepth (a :: b :: cs).length := by
                by_cases h2le : (a :: b :: cs).length - (a :: b :: cs).length / 2 ≤ 1
                · simp only [balListDepth, ite_eq_left h2le, ite_eq_right hge2]; omega
                · simp only [balListDepth, ite_eq_right h2le, ite_eq_right hge2]
                  have hpos : 0 < (a :: b :: cs).length - (a :: b :: cs).length / 2 - 1 := by omega
                  have hmul : Nat.log2 ((a :: b :: cs).length - (a :: b :: cs).length / 2 - 1) + 1 =
                      Nat.log2 (2 * ((a :: b :: cs).length - (a :: b :: cs).length / 2 - 1)) := by
                    rw [Nat.log2_two_mul hpos.ne']
                  have hle := log2_mono_nat (by omega :
                    2 * ((a :: b :: cs).length - (a :: b :: cs).length / 2 - 1) ≤
                      (a :: b :: cs).length - 1)
                  omega
              rw [balOrList]
              dsimp only [BoolFormula.depth]
              omega

/-- Size bound for `balAndList`: `(balAndList fs).size ≤ (fs.map BoolFormula.size).sum + max 1 (2 * fs.length - 1)`. -/
theorem balAndList_size_le {n : Nat} (fs : List (BoolFormula n)) :
    (balAndList fs).size ≤ (fs.map BoolFormula.size).sum + max 1 (2 * fs.length - 1) := by
  suffices h : ∀ L (gs : List (BoolFormula n)), gs.length ≤ L →
      (balAndList gs).size ≤ (gs.map BoolFormula.size).sum + max 1 (2 * gs.length - 1) from
    h fs.length fs le_rfl
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro gs hL
      cases gs with
      | nil => simp [balAndList, BoolFormula.size]
      | cons a tl =>
          cases tl with
          | nil => simp [balAndList]
          | cons b cs =>
              have hlen : (a :: b :: cs).length = cs.length + 2 := List.length_cons
              have ht : ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length =
                  (a :: b :: cs).length / 2 := by rw [List.length_take]; omega
              have hd : ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length =
                  (a :: b :: cs).length - (a :: b :: cs).length / 2 := List.length_drop
              have h1 := ih ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length
                (by omega) _ le_rfl
              have h2 := ih ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length
                (by omega) _ le_rfl
              rw [ht] at h1
              rw [hd] at h2
              have hsplit : (a :: b :: cs).take ((a :: b :: cs).length / 2) ++
                  (a :: b :: cs).drop ((a :: b :: cs).length / 2) = a :: b :: cs :=
                List.take_append_drop _ _
              have hsum : (((a :: b :: cs).take ((a :: b :: cs).length / 2)).map BoolFormula.size).sum +
                  (((a :: b :: cs).drop ((a :: b :: cs).length / 2)).map BoolFormula.size).sum =
                  ((a :: b :: cs).map BoolFormula.size).sum := by
                conv_rhs => rw [← hsplit, List.map_append, List.sum_append]
              rw [balAndList]
              dsimp only [BoolFormula.size]
              have hm1 : 1 ≤ (a :: b :: cs).length / 2 := by omega
              have hm2 : 1 ≤ (a :: b :: cs).length - (a :: b :: cs).length / 2 := by omega
              have hmax0 : max 1 (2 * (a :: b :: cs).length - 1) = 2 * (a :: b :: cs).length - 1 := by omega
              have hmax1 : max 1 (2 * ((a :: b :: cs).length / 2) - 1) =
                  2 * ((a :: b :: cs).length / 2) - 1 := by omega
              have hmax2 : max 1 (2 * ((a :: b :: cs).length - (a :: b :: cs).length / 2) - 1) =
                  2 * ((a :: b :: cs).length - (a :: b :: cs).length / 2) - 1 := by omega
              rw [hmax1] at h1
              rw [hmax2] at h2
              rw [hmax0]
              omega

/-- Size bound for `balOrList`: `(balOrList fs).size ≤ (fs.map BoolFormula.size).sum + max 1 (2 * fs.length - 1)`. -/
theorem balOrList_size_le {n : Nat} (fs : List (BoolFormula n)) :
    (balOrList fs).size ≤ (fs.map BoolFormula.size).sum + max 1 (2 * fs.length - 1) := by
  suffices h : ∀ L (gs : List (BoolFormula n)), gs.length ≤ L →
      (balOrList gs).size ≤ (gs.map BoolFormula.size).sum + max 1 (2 * gs.length - 1) from
    h fs.length fs le_rfl
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
      intro gs hL
      cases gs with
      | nil => simp [balOrList, BoolFormula.size]
      | cons a tl =>
          cases tl with
          | nil => simp [balOrList]
          | cons b cs =>
              have hlen : (a :: b :: cs).length = cs.length + 2 := List.length_cons
              have ht : ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length =
                  (a :: b :: cs).length / 2 := by rw [List.length_take]; omega
              have hd : ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length =
                  (a :: b :: cs).length - (a :: b :: cs).length / 2 := List.length_drop
              have h1 := ih ((a :: b :: cs).take ((a :: b :: cs).length / 2)).length
                (by omega) _ le_rfl
              have h2 := ih ((a :: b :: cs).drop ((a :: b :: cs).length / 2)).length
                (by omega) _ le_rfl
              rw [ht] at h1
              rw [hd] at h2
              have hsplit : (a :: b :: cs).take ((a :: b :: cs).length / 2) ++
                  (a :: b :: cs).drop ((a :: b :: cs).length / 2) = a :: b :: cs :=
                List.take_append_drop _ _
              have hsum : (((a :: b :: cs).take ((a :: b :: cs).length / 2)).map BoolFormula.size).sum +
                  (((a :: b :: cs).drop ((a :: b :: cs).length / 2)).map BoolFormula.size).sum =
                  ((a :: b :: cs).map BoolFormula.size).sum := by
                conv_rhs => rw [← hsplit, List.map_append, List.sum_append]
              rw [balOrList]
              dsimp only [BoolFormula.size]
              have hm1 : 1 ≤ (a :: b :: cs).length / 2 := by omega
              have hm2 : 1 ≤ (a :: b :: cs).length - (a :: b :: cs).length / 2 := by omega
              have hmax0 : max 1 (2 * (a :: b :: cs).length - 1) = 2 * (a :: b :: cs).length - 1 := by omega
              have hmax1 : max 1 (2 * ((a :: b :: cs).length / 2) - 1) =
                  2 * ((a :: b :: cs).length / 2) - 1 := by omega
              have hmax2 : max 1 (2 * ((a :: b :: cs).length - (a :: b :: cs).length / 2) - 1) =
                  2 * ((a :: b :: cs).length - (a :: b :: cs).length / 2) - 1 := by omega
              rw [hmax1] at h1
              rw [hmax2] at h2
              rw [hmax0]
              omega

/-- Width-`k` binary tree decomposition (`DAGTreeDecomp G k`) for a Boolean DAG `G : BoolDAG n`:
every bag has `≤ k + 1` distinct wire indices, satisfies `LocalRI`, and covers every wire and every
gate's wire neighborhood `{g} ∪ inputs(g)` inside a single bag. -/
structure DAGTreeDecomp {n : Nat} (G : BoolDAG n) (k : Nat) where
  tree : BinBagTree G.gates.length
  bag_bound : ∀ p s, tree.subtreeAt p = some s → s.bag.Nodup ∧ s.bag.length ≤ k + 1
  vert_covered : ∀ v : Fin G.gates.length, tree.hasVert v = true
  running_intersection : ∀ v : Fin G.gates.length, tree.LocalRI v
  gate_covered : ∀ g : Fin G.gates.length, ∃ p s, tree.subtreeAt p = some s ∧
    g ∈ s.bag ∧ ∀ u ∈ (G.gates[g]).inputs, ∃ hlt : u < G.gates.length, ⟨u, hlt⟩ ∈ s.bag

/-- `NC^1` Boolean language family: polynomial-size `O(log n)`-depth `BoolFormula n`. -/
def InBoolNC1 (L : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ (Φ : (n : Nat) → BoolFormula n) (cs ks cd dd : Nat),
    (∀ n : Nat, (Φ n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, (Φ n).depth ≤ cd * Nat.log2 (n + 2) + dd) ∧
    (∀ n : Nat, ∀ x : Fin n → Bool, (Φ n).eval x = L n x)

/-- Bounded-treewidth polynomial-size circuit family `SC^0[tw ≤ k]` (evaluated via `BoolDAG`
equipped with width-`≤ k` `DAGTreeDecomp`). -/
def InBoolBoundedTw (k : Nat) (L : (n : Nat) → (Fin n → Bool) → Bool) : Prop :=
  ∃ (G : (n : Nat) → BoolDAG n) (_td : ∀ n : Nat, DAGTreeDecomp (G n) k) (cs ks : Nat),
    (∀ n : Nat, (G n).WellFormed = true) ∧
    (∀ n : Nat, (G n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, ∀ x : Fin n → Bool, (G n).eval x = L n x)

/-! ### Section 1b: Linear-Size Compaction of `DAGTreeDecomp` -/

/-- Convert a `BinBagTree N` back into an arbitrary-arity `BagTree N` preserving bags,
vertex membership, and running intersection. -/
def binToBagTree {N : Nat} : BinBagTree N → BagTree N
  | .leaf b => .node b []
  | .unary b c => .node b [binToBagTree c]
  | .binary b l r => .node b [binToBagTree l, binToBagTree r]

private theorem binToBagTree_bag {N : Nat} (t : BinBagTree N) :
    (binToBagTree t).bag = t.bag := by
  cases t <;> rfl

private theorem binToBagTree_hasVert {N : Nat} (v : Fin N) :
    ∀ t : BinBagTree N, (binToBagTree t).hasVert v = t.hasVert v
  | .leaf b => by simp [binToBagTree, BinBagTree.hasVert, BagTree.hasVert_node]
  | .unary b c => by
      simp [binToBagTree, BinBagTree.hasVert, BagTree.hasVert_node, binToBagTree_hasVert v c]
  | .binary b l r => by
      simp [binToBagTree, BinBagTree.hasVert, BagTree.hasVert_node,
        binToBagTree_hasVert v l, binToBagTree_hasVert v r, Bool.or_assoc]

private theorem binToBagTree_allBags_iff {N : Nat} :
    ∀ (t : BinBagTree N) (b : List (Fin N)),
      b ∈ (binToBagTree t).allBags ↔ ∃ p s, t.subtreeAt p = some s ∧ s.bag = b
  | .leaf bag, b => by
      simp only [binToBagTree, BagTree.allBags_node, List.flatMap_nil, List.mem_singleton]
      constructor
      · intro h; exact ⟨[], .leaf bag, rfl, h.symm⟩
      · rintro ⟨p, s, hp, rfl⟩
        cases p with
        | nil => injection hp with hs; subst hs; rfl
        | cons _ _ => simp [BinBagTree.subtreeAt] at hp
  | .unary bag c, b => by
      simp only [binToBagTree, BagTree.allBags_node, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_cons]
      constructor
      · rintro (rfl | hc)
        · exact ⟨[], .unary b c, rfl, rfl⟩
        · obtain ⟨q, s, hqs, hbag⟩ := (binToBagTree_allBags_iff c b).mp hc
          exact ⟨false :: q, s, hqs, hbag⟩
      · rintro ⟨p, s, hp, rfl⟩
        cases p with
        | nil => injection hp with hs; subst hs; exact Or.inl rfl
        | cons d q =>
            cases d with
            | false => exact Or.inr ((binToBagTree_allBags_iff c _).mpr ⟨q, s, hp, rfl⟩)
            | true => simp [BinBagTree.subtreeAt] at hp
  | .binary bag l r, b => by
      simp only [binToBagTree, BagTree.allBags_node, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_cons, List.mem_append]
      constructor
      · rintro (rfl | hl | hr)
        · exact ⟨[], .binary b l r, rfl, rfl⟩
        · obtain ⟨q, s, hqs, hbag⟩ := (binToBagTree_allBags_iff l b).mp hl
          exact ⟨false :: q, s, hqs, hbag⟩
        · obtain ⟨q, s, hqs, hbag⟩ := (binToBagTree_allBags_iff r b).mp hr
          exact ⟨true :: q, s, hqs, hbag⟩
      · rintro ⟨p, s, hp, rfl⟩
        cases p with
        | nil => injection hp with hs; subst hs; exact Or.inl rfl
        | cons d q =>
            cases d with
            | false =>
                exact Or.inr (Or.inl ((binToBagTree_allBags_iff l _).mpr ⟨q, s, hp, rfl⟩))
            | true =>
                exact Or.inr (Or.inr ((binToBagTree_allBags_iff r _).mpr ⟨q, s, hp, rfl⟩))

private theorem binToBagTree_localRI {N : Nat} (v : Fin N) :
    ∀ t : BinBagTree N, t.LocalRI v → (binToBagTree t).LocalRI v
  | .leaf bag, _ => by
      rw [binToBagTree, BagTree.localRI_node]
      refine ⟨?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
      · intro _ _ hi; simp only [List.length_nil] at hi; exact absurd hi (Nat.not_lt_zero _)
  | .unary bag c, ⟨hri_c, hpar⟩ => by
      rw [binToBagTree, BagTree.localRI_node]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_singleton.mp hx with rfl
        exact binToBagTree_localRI v c hri_c
      · intro x hx hvb hvc
        rcases List.mem_singleton.mp hx with rfl
        rw [binToBagTree_hasVert] at hvc
        rw [binToBagTree_bag]
        exact hpar hvb hvc
      · intro i j hi hj hne _ _
        simp only [List.length_singleton] at hi hj
        omega
  | .binary bag l r, ⟨hri_l, hri_r, hpl, hpr, hsib⟩ => by
      rw [binToBagTree, BagTree.localRI_node]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact binToBagTree_localRI v l hri_l
        · rcases List.mem_singleton.mp hx' with rfl
          exact binToBagTree_localRI v r hri_r
      · intro x hx hvb hvc
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [binToBagTree_hasVert] at hvc; rw [binToBagTree_bag]; exact hpl hvb hvc
        · rcases List.mem_singleton.mp hx' with rfl
          rw [binToBagTree_hasVert] at hvc; rw [binToBagTree_bag]; exact hpr hvb hvc
      · intro i j hi hj hne hi_v hj_v
        simp only [List.length_cons, List.length_nil] at hi hj
        have hcase : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ,
            binToBagTree_hasVert] at hi_v hj_v
          exact hsib hi_v hj_v
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ,
            binToBagTree_hasVert] at hi_v hj_v
          exact hsib hj_v hi_v

/-- Linear-size compaction of any `DAGTreeDecomp G k` into an equivalent `DAGTreeDecomp G k`
whose underlying binary bag tree has `size ≤ 2 * G.gates.length + 1`. -/
def compactDAGTreeDecomp {n k : Nat} (G : BoolDAG n) (td : DAGTreeDecomp G k) :
    { td' : DAGTreeDecomp G k // td'.tree.size ≤ 2 * G.gates.length + 1 } :=
  let bt := binToBagTree td.tree
  let pt := pruneBagTree bt
  let ct := toBinBagTree pt
  have hbt_ri : ∀ v : Fin G.gates.length, bt.LocalRI v :=
    fun v => binToBagTree_localRI v td.tree (td.running_intersection v)
  have hpt := pruneBagTree_props bt hbt_ri
  have hct := toBinBagTree_props pt
  let td' : DAGTreeDecomp G k :=
    { tree := ct
      bag_bound := fun p s hs => by
        have h1 : s.bag ∈ pt.allBags := hct.1 p s hs
        have h2 : s.bag ∈ bt.allBags := hpt.1 s.bag h1
        obtain ⟨p0, s0, hs0, hbag0⟩ := (binToBagTree_allBags_iff td.tree s.bag).mp h2
        rw [← hbag0]
        exact td.bag_bound p0 s0 hs0
      vert_covered := fun v => by
        dsimp only [ct, pt, bt]
        rw [toBinBagTree_hasVert, hpt.2.1 v, binToBagTree_hasVert]
        exact td.vert_covered v
      running_intersection := fun v => hct.2.1 v (hpt.2.2.1 v)
      gate_covered := fun g => by
        obtain ⟨p0, s0, hs0, hg0, hinputs0⟩ := td.gate_covered g
        have hs0_mem : s0.bag ∈ bt.allBags :=
          (binToBagTree_allBags_iff td.tree s0.bag).mpr ⟨p0, s0, hs0, rfl⟩
        have hcov_pt := pruneBagTree_coversList s0.bag bt hbt_ri ⟨s0.bag, hs0_mem, fun _ h => h⟩
        obtain ⟨p, s, hs, hsub⟩ := toBinBagTree_coversList s0.bag pt hcov_pt
        refine ⟨p, s, hs, hsub g hg0, fun u hu => ?_⟩
        obtain ⟨hlt, hu0⟩ := hinputs0 u hu
        exact ⟨hlt, hsub ⟨u, hlt⟩ hu0⟩ }
  have hpt_sz : pt.treeSize ≤ G.gates.length + 1 :=
    pruned_treeSize_le_succ pt hpt.2.2.1 hpt.2.2.2.1
  have hct_sz : ct.size ≤ 2 * pt.treeSize - 1 := hct.2.2.2
  ⟨td', by dsimp only [td', ct]; omega⟩

/-! ### Section 1c: Jansen–Sarma `1`-Hole Centroid Balancing Compiler (`SC^0[tw ≤ k] ⊆ NC^1`) -/

/-- Exact Boolean wire value at wire `v : Fin G.gates.length` on input `x`. -/
def dagWireVal {n : Nat} (G : BoolDAG n) (x : Fin n → Bool) (v : Fin G.gates.length) : Bool :=
  (evalBoolGateList x G.gates).getD v.val false

private theorem evalBoolGateList_length {n : Nat} :
    ∀ (x : Fin n → Bool) (gs : List (BoolGate n)) (acc : List Bool),
      (gs.foldl (fun vals g => vals ++ [evalBoolGateAt x vals g]) acc).length =
        acc.length + gs.length
  | _, [], _ => by simp
  | x, g :: gs, acc => by
      rw [List.foldl_cons, evalBoolGateList_length x gs (acc ++ [evalBoolGateAt x acc g])]
      simp; omega

private theorem foldl_boolGate_prefix_getD {n : Nat} :
    ∀ (x : Fin n → Bool) (gs : List (BoolGate n)) (acc : List Bool) (u : Nat),
      u < acc.length →
      (gs.foldl (fun vals g => vals ++ [evalBoolGateAt x vals g]) acc).getD u false =
        acc.getD u false
  | _, [], _, _, _ => rfl
  | x, g :: gs, acc, u, hu => by
      have hu' : u < (acc ++ [evalBoolGateAt x acc g]).length := by simp; omega
      rw [List.foldl_cons, foldl_boolGate_prefix_getD x gs _ u hu']
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem foldl_boolGate_step_at {n : Nat} :
    ∀ (x : Fin n → Bool) (gs : List (BoolGate n)) (acc : List Bool) (i : Nat)
      (hi : i < gs.length),
      (gs.foldl (fun vals g => vals ++ [evalBoolGateAt x vals g]) acc).getD (acc.length + i) false =
        evalBoolGateAt x
          ((gs.take i).foldl (fun vals g => vals ++ [evalBoolGateAt x vals g]) acc) gs[i]
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x, g :: gs, acc, 0, _ => by
      have hlt : acc.length < (acc ++ [evalBoolGateAt x acc g]).length := by simp
      rw [List.foldl_cons, Nat.add_zero, List.take_zero, List.foldl_nil,
        foldl_boolGate_prefix_getD x gs _ acc.length hlt]
      simp [List.getD_eq_getElem?_getD]
  | x, g :: gs, acc, i + 1, hi => by
      have hlen : acc.length + (i + 1) = (acc ++ [evalBoolGateAt x acc g]).length + i := by
        simp; omega
      rw [List.foldl_cons, List.take_succ_cons, List.foldl_cons, List.getElem_cons_succ, hlen]
      exact foldl_boolGate_step_at x gs (acc ++ [evalBoolGateAt x acc g]) i
        (Nat.lt_of_succ_lt_succ hi)

private theorem evalBoolGateAt_congr {n : Nat} (x : Fin n → Bool) (v₁ v₂ : List Bool)
    (g : BoolGate n) (bound : Nat)
    (hb : ∀ u ∈ g.inputs, u < bound)
    (heq : ∀ u < bound, v₁.getD u false = v₂.getD u false) :
    evalBoolGateAt x v₁ g = evalBoolGateAt x v₂ g := by
  cases g with
  | const _ => rfl
  | var _ => rfl
  | not u =>
      simp only [BoolGate.inputs, List.mem_singleton] at hb
      dsimp only [evalBoolGateAt]
      rw [heq u (hb u rfl)]
  | and u v =>
      simp only [BoolGate.inputs, List.mem_cons, List.not_mem_nil, or_false] at hb
      dsimp only [evalBoolGateAt]
      rw [heq u (hb u (Or.inl rfl)), heq v (hb v (Or.inr rfl))]
  | or u v =>
      simp only [BoolGate.inputs, List.mem_cons, List.not_mem_nil, or_false] at hb
      dsimp only [evalBoolGateAt]
      rw [heq u (hb u (Or.inl rfl)), heq v (hb v (Or.inr rfl))]

/-- Local step semantics of a `BoolGate n` under wire valuation `α : Fin N → Bool`. -/
def evalGateStep {n N : Nat} (x : Fin n → Bool) (α : Fin N → Bool) : BoolGate n → Bool
  | .const b => b
  | .var i => x i
  | .not u => !(if hu : u < N then α ⟨u, hu⟩ else false)
  | .and u v =>
      (if hu : u < N then α ⟨u, hu⟩ else false) &&
      (if hv : v < N then α ⟨v, hv⟩ else false)
  | .or u v =>
      (if hu : u < N then α ⟨u, hu⟩ else false) ||
      (if hv : v < N then α ⟨v, hv⟩ else false)

/-- Wire evaluation in `dagWireVal` satisfies the gate equation at every well-formed gate `g`. -/
theorem dagWireVal_gate_eq {n : Nat} {G : BoolDAG n} (hWF : G.WellFormed = true)
    (x : Fin n → Bool) (g : Fin G.gates.length) :
    dagWireVal G x g = evalGateStep x (dagWireVal G x) (G.gates[g]) := by
  have hwf_all := (Bool.and_eq_true _ _).mp hWF
  have hgs_all := List.all_eq_true.mp hwf_all.2
  have hg_in := hgs_all g (List.mem_finRange g)
  have hb : ∀ u ∈ (G.gates[g]).inputs, u < g.val := by
    intro u hu
    exact of_decide_eq_true (List.all_eq_true.mp hg_in u hu)
  have hstep := foldl_boolGate_step_at x G.gates [] g.val g.isLt
  simp only [List.length_nil, Nat.zero_add] at hstep
  have htake_eq : ∀ u < g.val,
      ((G.gates.take g.val).foldl (fun vals gt => vals ++ [evalBoolGateAt x vals gt]) []).getD
        u false = (evalBoolGateList x G.gates).getD u false := by
    intro u hu
    have hlen : ((G.gates.take g.val).foldl
        (fun vals gt => vals ++ [evalBoolGateAt x vals gt]) []).length = g.val := by
      rw [evalBoolGateList_length, List.length_nil, Nat.zero_add,
        List.length_take_of_le (Nat.le_of_lt g.isLt)]
    have hsp : G.gates = G.gates.take g.val ++ G.gates.drop g.val :=
      (List.take_append_drop g.val G.gates).symm
    have hfold : evalBoolGateList x G.gates =
        (G.gates.drop g.val).foldl (fun vals gt => vals ++ [evalBoolGateAt x vals gt])
          ((G.gates.take g.val).foldl (fun vals gt => vals ++ [evalBoolGateAt x vals gt]) []) := by
      unfold evalBoolGateList
      conv_lhs => rw [hsp, List.foldl_append]
    rw [hfold, foldl_boolGate_prefix_getD x (G.gates.drop g.val) _ u (hlen.symm ▸ hu)]
  have hev := evalBoolGateAt_congr x _ (evalBoolGateList x G.gates) (G.gates[g]) g.val hb htake_eq
  dsimp only [dagWireVal, evalBoolGateList]
  rw [hstep]
  dsimp only [evalBoolGateList] at hev
  change evalBoolGateAt x
      (List.foldl (fun vals g => vals ++ [evalBoolGateAt x vals g]) [] (List.take g.val G.gates))
      G.gates[g] =
    evalGateStep x (dagWireVal G x) G.gates[g]
  rw [hev]
  cases hgg : G.gates[g] with
  | const b => rfl
  | var i => rfl
  | not u =>
      have hu : u < G.gates.length := by
        have : u ∈ (G.gates[g]).inputs := by simp [hgg, BoolGate.inputs]
        exact (hb u this).trans g.isLt
      simp [evalBoolGateAt, evalGateStep, hu, dagWireVal, evalBoolGateList]
  | and u v =>
      have hu : u < G.gates.length := by
        have : u ∈ (G.gates[g]).inputs := by simp [hgg, BoolGate.inputs]
        exact (hb u this).trans g.isLt
      have hv : v < G.gates.length := by
        have : v ∈ (G.gates[g]).inputs := by simp [hgg, BoolGate.inputs]
        exact (hb v this).trans g.isLt
      simp [evalBoolGateAt, evalGateStep, hu, hv, dagWireVal, evalBoolGateList]
  | or u v =>
      have hu : u < G.gates.length := by
        have : u ∈ (G.gates[g]).inputs := by simp [hgg, BoolGate.inputs]
        exact (hb u this).trans g.isLt
      have hv : v < G.gates.length := by
        have : v ∈ (G.gates[g]).inputs := by simp [hgg, BoolGate.inputs]
        exact (hb v this).trans g.isLt
      simp [evalBoolGateAt, evalGateStep, hu, hv, dagWireVal, evalBoolGateList]

/-- Unique characterization of `dagWireVal` from local gate consistency on a well-formed DAG. -/
theorem alpha_eq_dagWireVal_of_gates {n : Nat} {G : BoolDAG n}
    (hWF : G.WellFormed = true) (x : Fin n → Bool) (α : Fin G.gates.length → Bool)
    (hlocal : ∀ g : Fin G.gates.length, α g = evalGateStep x α (G.gates[g])) :
    ∀ g : Fin G.gates.length, α g = dagWireVal G x g := by
  have hwf_all := (Bool.and_eq_true _ _).mp hWF
  have hgs_all := List.all_eq_true.mp hwf_all.2
  suffices h : ∀ k (hk : k < G.gates.length), α ⟨k, hk⟩ = dagWireVal G x ⟨k, hk⟩ from
    fun g => h g.val g.isLt
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro hk
      let g : Fin G.gates.length := ⟨k, hk⟩
      have hb : ∀ u ∈ (G.gates[g]).inputs, u < k := fun u hu =>
        of_decide_eq_true (List.all_eq_true.mp (hgs_all g (List.mem_finRange g)) u hu)
      rw [hlocal g, dagWireVal_gate_eq hWF x g]
      cases hgg : G.gates[g] with
      | const _ => rfl
      | var _ => rfl
      | not u =>
          have hu_k : u < k := hb u (by simp [hgg, BoolGate.inputs])
          have hu_N : u < G.gates.length := hu_k.trans hk
          simp [evalGateStep, hu_N, ih u hu_k hu_N]
      | and u v =>
          have hu_k : u < k := hb u (by simp [hgg, BoolGate.inputs])
          have hv_k : v < k := hb v (by simp [hgg, BoolGate.inputs])
          have hu_N : u < G.gates.length := hu_k.trans hk
          have hv_N : v < G.gates.length := hv_k.trans hk
          simp [evalGateStep, hu_N, hv_N, ih u hu_k hu_N, ih v hv_k hv_N]
      | or u v =>
          have hu_k : u < k := hb u (by simp [hgg, BoolGate.inputs])
          have hv_k : v < k := hb v (by simp [hgg, BoolGate.inputs])
          have hu_N : u < G.gates.length := hu_k.trans hk
          have hv_N : v < G.gates.length := hv_k.trans hk
          simp [evalGateStep, hu_N, hv_N, ih u hu_k hu_N, ih v hv_k hv_N]

/-- Read bit corresponding to vertex `v` in bag `b` from natural-number bitmask `m`. -/
def maskGetBit {N : Nat} (v : Fin N) (m : Nat) : List (Fin N) → Bool
  | [] => false
  | w :: ws => if w = v then (m % 2 == 1) else maskGetBit v (m / 2) ws

/-- Encode valuation `f : Fin N → Bool` on bag `b` into a natural-number bitmask `< 2 ^ b.length`. -/
def encodeMask {N : Nat} (f : Fin N → Bool) : List (Fin N) → Nat
  | [] => 0
  | w :: ws => (if f w then 1 else 0) + 2 * encodeMask f ws

/-- Mask bound `encodeMask f b < 2 ^ b.length`. -/
theorem encodeMask_lt {N : Nat} (f : Fin N → Bool) :
    ∀ b : List (Fin N), encodeMask f b < 2 ^ b.length
  | [] => Nat.zero_lt_one
  | w :: ws => by
      have ih := encodeMask_lt f ws
      dsimp only [encodeMask, List.length_cons]
      rw [Nat.pow_succ']
      cases f w <;> simp <;> omega

/-- Mask decoding recovers `f v` for `v ∈ b` when `b.Nodup`. -/
theorem maskGetBit_encodeMask {N : Nat} (f : Fin N → Bool) :
    ∀ (b : List (Fin N)) (v : Fin N), b.Nodup → v ∈ b → maskGetBit v (encodeMask f b) b = f v
  | [], _, _, hv => nomatch hv
  | w :: ws, v, hnd, hv => by
      rw [List.nodup_cons] at hnd
      dsimp only [maskGetBit, encodeMask]
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte]
        cases f w <;> simp
      · simp only [hwv, ↓reduceIte]
        have hmem : v ∈ ws := by
          rcases List.mem_cons.mp hv with rfl | hmem
          · exact absurd rfl hwv
          · exact hmem
        have hdiv : ((if f w then 1 else 0) + 2 * encodeMask f ws) / 2 = encodeMask f ws := by
          cases f w <;> (simp; try omega)
        rw [hdiv]
        exact maskGetBit_encodeMask f ws v hnd.2 hmem

/-- Boolean compatibility test between two bag masks `m₁` on `b₁` and `m₂` on `b₂`. -/
def compatBool {N : Nat} (b₁ : List (Fin N)) (m₁ : Nat) (b₂ : List (Fin N)) (m₂ : Nat) : Bool :=
  b₁.all fun v => !memBool v b₂ || (maskGetBit v m₁ b₁ == maskGetBit v m₂ b₂)

/-- Shared valuation `f` induces compatible masks across duplicate-free bags. -/
theorem compatBool_encodeMask {N : Nat} (f : Fin N → Bool)
    {b₁ b₂ : List (Fin N)} (h₁ : b₁.Nodup) (h₂ : b₂.Nodup) :
    compatBool b₁ (encodeMask f b₁) b₂ (encodeMask f b₂) = true := by
  dsimp only [compatBool]
  rw [List.all_eq_true]
  intro v hv₁
  by_cases hv₂ : v ∈ b₂
  · rw [maskGetBit_encodeMask f b₁ v h₁ hv₁, maskGetBit_encodeMask f b₂ v h₂ hv₂]
    simp
  · have hnf : memBool v b₂ = false := by
      cases hm : memBool v b₂ with
      | false => rfl
      | true => exact absurd (memBool_iff.mp hm) hv₂
    simp [hnf]

/-- Compatible masks agree on every shared vertex `v ∈ b₁ ∩ b₂`. -/
theorem compatBool_eq_of_mem {N : Nat} {b₁ b₂ : List (Fin N)} {m₁ m₂ : Nat}
    (hc : compatBool b₁ m₁ b₂ m₂ = true) {v : Fin N} (hv₁ : v ∈ b₁) (hv₂ : v ∈ b₂) :
    maskGetBit v m₁ b₁ = maskGetBit v m₂ b₂ := by
  dsimp only [compatBool] at hc
  have h1 := List.all_eq_true.mp hc v hv₁
  simp only [memBool_iff.mpr hv₂, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
  exact h1

/-- Lookup a natural-number wire index `u` in bag `b` with fallback bit `false`. -/
def maskGetNatBit {N : Nat} (u : Nat) (m : Nat) (b : List (Fin N)) : Bool :=
  if hu : u < N then maskGetBit ⟨u, hu⟩ m b else false

/-- Test whether every input wire of gate `G.gates[g]` lies inside bag `b`. -/
def gateInputsInBag {n : Nat} (G : BoolDAG n) (b : List (Fin G.gates.length))
    (g : Fin G.gates.length) : Bool :=
  (G.gates[g]).inputs.all fun u =>
    if hu : u < G.gates.length then memBool ⟨u, hu⟩ b else false

/-- Formula verifying gate consistency for gate `g` at bag `b` under mask `m`
(and checking `m` sets `G.output` to `true` when `g.val = G.output`). -/
def gateCheckFormula {n : Nat} (G : BoolDAG n) (b : List (Fin G.gates.length))
    (m : Nat) (g : Fin G.gates.length) : BoolFormula n :=
  let gout := maskGetBit g m b
  let outCheck := if g.val = G.output then gout else true
  let gateCheck : BoolFormula n :=
    if !gateInputsInBag G b g then .const true
    else
      match G.gates[g] with
      | .const c => .const (gout == c)
      | .var i => if gout then .var i else .not (.var i)
      | .not u => .const (gout == !(maskGetNatBit u m b))
      | .and u v => .const (gout == (maskGetNatBit u m b && maskGetNatBit v m b))
      | .or u v => .const (gout == (maskGetNatBit u m b || maskGetNatBit v m b))
  if outCheck then gateCheck else .const false

/-- Balanced conjunction checking every gate `g ∈ b` inside bag `b` under mask `m`. -/
def bagCheckFormula {n : Nat} (G : BoolDAG n) (b : List (Fin G.gates.length))
    (m : Nat) : BoolFormula n :=
  balAndList (b.map (gateCheckFormula G b m))

private theorem gateCheckFormula_depth_le {n : Nat} (G : BoolDAG n)
    (b : List (Fin G.gates.length)) (m : Nat) (g : Fin G.gates.length) :
    (gateCheckFormula G b m g).depth ≤ 1 := by
  dsimp only [gateCheckFormula]
  split_ifs <;> try exact Nat.zero_le _
  all_goals (cases G.gates[g] <;> dsimp only [BoolFormula.depth]; all_goals omega)

/-- Depth bound `≤ 1 + balListDepth b.length` for `bagCheckFormula`. -/
theorem bagCheckFormula_depth_le {n : Nat} (G : BoolDAG n)
    (b : List (Fin G.gates.length)) (m : Nat) :
    (bagCheckFormula G b m).depth ≤ 1 + balListDepth b.length := by
  have h1 := balAndList_depth_le (b.map (gateCheckFormula G b m)) 1 fun f hf => by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    exact gateCheckFormula_depth_le G b m g
  rw [List.length_map] at h1
  exact h1

private theorem gateCheckFormula_eval_iff {n : Nat} (G : BoolDAG n)
    (b : List (Fin G.gates.length)) (_hbnd : b.Nodup) (m : Nat) (g : Fin G.gates.length)
    (hg : g ∈ b) (x : Fin n → Bool) (α : Fin G.gates.length → Bool)
    (hagree : ∀ v ∈ b, maskGetBit v m b = α v) :
    (gateCheckFormula G b m g).eval x = true ↔
      (g.val = G.output → α g = true) ∧
      (gateInputsInBag G b g = true → α g = evalGateStep x α (G.gates[g])) := by
  dsimp only [gateCheckFormula]
  have hmg : maskGetBit g m b = α g := hagree g hg
  by_cases hout : g.val = G.output
  · simp only [hout, ↓reduceIte]
    cases ha : α g
    · rw [hmg, ha]
      simp only [Bool.false_eq_true, ↓reduceIte, BoolFormula.eval]
      constructor
      · intro h; cases h
      · rintro ⟨h1, _⟩; exact absurd (h1 trivial) (by decide)
    · rw [hmg, ha]
      simp only [↓reduceIte, true_implies]
      by_cases hin : gateInputsInBag G b g = true
      · simp only [hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_implies]
        cases hgg : G.gates[g] with
        | const c => simp [BoolFormula.eval, evalGateStep]
        | var i =>
            simp only [BoolFormula.eval, evalGateStep]
            cases x i <;> simp
        | not u =>
            simp only [gateInputsInBag, hgg, BoolGate.inputs, List.all_cons, List.all_nil,
              Bool.and_true] at hin
            split at hin
            next hu =>
              have hu_mem : ⟨u, hu⟩ ∈ b := memBool_iff.mp hin
              simp [BoolFormula.eval, evalGateStep, maskGetNatBit, hu, hagree ⟨u, hu⟩ hu_mem]
            next => cases hin
        | and u v =>
            simp only [gateInputsInBag, hgg, BoolGate.inputs, List.all_cons, List.all_nil,
              Bool.and_true, Bool.and_eq_true] at hin
            split at hin
            · next hu =>
              split at hin
              · next hv =>
                have hu_mem : ⟨u, hu⟩ ∈ b := memBool_iff.mp hin.1
                have hv_mem : ⟨v, hv⟩ ∈ b := memBool_iff.mp hin.2
                simp [BoolFormula.eval, evalGateStep, maskGetNatBit, hu, hv,
                  hagree ⟨u, hu⟩ hu_mem, hagree ⟨v, hv⟩ hv_mem]
              · next => simp at hin
            · next => simp at hin
        | or u v =>
            simp only [gateInputsInBag, hgg, BoolGate.inputs, List.all_cons, List.all_nil,
              Bool.and_true, Bool.and_eq_true] at hin
            split at hin
            · next hu =>
              split at hin
              · next hv =>
                have hu_mem : ⟨u, hu⟩ ∈ b := memBool_iff.mp hin.1
                have hv_mem : ⟨v, hv⟩ ∈ b := memBool_iff.mp hin.2
                simp [BoolFormula.eval, evalGateStep, maskGetNatBit, hu, hv,
                  hagree ⟨u, hu⟩ hu_mem, hagree ⟨v, hv⟩ hv_mem]
              · next => simp at hin
            · next => simp at hin
      · have hfn : gateInputsInBag G b g = false := Bool.eq_false_iff.mpr hin
        simp [hfn, BoolFormula.eval]
  · simp only [hout, ↓reduceIte, false_implies, true_and]
    by_cases hin : gateInputsInBag G b g = true
    · simp only [hin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_implies]
      cases hgg : G.gates[g] with
      | const c => simp only [BoolFormula.eval, evalGateStep, hmg, beq_iff_eq]
      | var i =>
          simp only [evalGateStep, hmg]
          cases α g <;> cases hx : x i <;> simp [BoolFormula.eval, hx]
      | not u =>
          simp only [gateInputsInBag, hgg, BoolGate.inputs, List.all_cons, List.all_nil,
            Bool.and_true] at hin
          split at hin
          next hu =>
            have hu_mem : ⟨u, hu⟩ ∈ b := memBool_iff.mp hin
            simp [BoolFormula.eval, evalGateStep, maskGetNatBit, hu, hagree ⟨u, hu⟩ hu_mem,
              hmg, beq_iff_eq]
          next => cases hin
      | and u v =>
          simp only [gateInputsInBag, hgg, BoolGate.inputs, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true] at hin
          split at hin
          · next hu =>
            split at hin
            · next hv =>
              have hu_mem : ⟨u, hu⟩ ∈ b := memBool_iff.mp hin.1
              have hv_mem : ⟨v, hv⟩ ∈ b := memBool_iff.mp hin.2
              simp [BoolFormula.eval, evalGateStep, maskGetNatBit, hu, hv,
                hagree ⟨u, hu⟩ hu_mem, hagree ⟨v, hv⟩ hv_mem, hmg, beq_iff_eq]
            · next => simp at hin
          · next => simp at hin
      | or u v =>
          simp only [gateInputsInBag, hgg, BoolGate.inputs, List.all_cons, List.all_nil,
            Bool.and_true, Bool.and_eq_true] at hin
          split at hin
          · next hu =>
            split at hin
            · next hv =>
              have hu_mem : ⟨u, hu⟩ ∈ b := memBool_iff.mp hin.1
              have hv_mem : ⟨v, hv⟩ ∈ b := memBool_iff.mp hin.2
              simp [BoolFormula.eval, evalGateStep, maskGetNatBit, hu, hv,
                hagree ⟨u, hu⟩ hu_mem, hagree ⟨v, hv⟩ hv_mem, hmg, beq_iff_eq]
            · next => simp at hin
          · next => simp at hin
    · have hfn : gateInputsInBag G b g = false := Bool.eq_false_iff.mpr hin
      simp [hfn, BoolFormula.eval]

/-- Boolean semantics of `bagCheckFormula` on duplicate-free bags. -/
theorem bagCheckFormula_eval_iff {n : Nat} (G : BoolDAG n)
    (b : List (Fin G.gates.length)) (hbnd : b.Nodup) (m : Nat)
    (x : Fin n → Bool) (α : Fin G.gates.length → Bool)
    (hagree : ∀ v ∈ b, maskGetBit v m b = α v) :
    (bagCheckFormula G b m).eval x = true ↔
      ∀ g ∈ b, (g.val = G.output → α g = true) ∧
        (gateInputsInBag G b g = true → α g = evalGateStep x α (G.gates[g])) := by
  dsimp only [bagCheckFormula]
  rw [balAndList_eval, List.all_map, List.all_eq_true]
  constructor
  · intro h g hg
    exact (gateCheckFormula_eval_iff G b hbnd m g hg x α hagree).mp (h g hg)
  · intro h g hg
    exact (gateCheckFormula_eval_iff G b hbnd m g hg x α hagree).mpr (h g hg)

/-- Indexing `subtreeAt []` returns the root tree itself. -/
theorem subtreeAt_nil {N : Nat} (t : BinBagTree N) : t.subtreeAt [] = some t := by
  cases t <;> rfl

/-- Path composition identity for `BinBagTree.subtreeAt`. -/
theorem subtreeAt_append {N : Nat} :
    ∀ (t : BinBagTree N) (p q : List Bool),
      t.subtreeAt (p ++ q) = match t.subtreeAt p with | none => none | some sp => sp.subtreeAt q
  | t, [], q => by rw [List.nil_append, subtreeAt_nil]
  | .leaf _, _ :: _, _ => rfl
  | .unary _ c, false :: p, q => subtreeAt_append c p q
  | .unary _ _, true :: _, _ => rfl
  | .binary _ l _, false :: p, q => subtreeAt_append l p q
  | .binary _ _ r, true :: p, q => subtreeAt_append r p q

/-- Subtree size is bounded by the parent tree size (strictly for non-empty paths). -/
theorem subtreeAt_size_le {N : Nat} :
    ∀ (t : BinBagTree N) (p : List Bool) (s : BinBagTree N),
      t.subtreeAt p = some s → s.size ≤ t.size ∧ (p ≠ [] → s.size < t.size)
  | t, [], s, h => by
      rw [subtreeAt_nil] at h; injection h with hs; subst hs
      exact ⟨le_rfl, fun hne => absurd rfl hne⟩
  | .leaf _, _ :: _, _, h => by simp [BinBagTree.subtreeAt] at h
  | .unary _ c, false :: p, s, h => by
      have ih := subtreeAt_size_le c p s h
      dsimp only [BinBagTree.size]
      exact ⟨by omega, fun _ => by omega⟩
  | .unary _ _, true :: _, _, h => by simp [BinBagTree.subtreeAt] at h
  | .binary _ l r, false :: p, s, h => by
      have ih := subtreeAt_size_le l p s h
      dsimp only [BinBagTree.size]
      exact ⟨by omega, fun _ => by omega⟩
  | .binary _ l r, true :: p, s, h => by
      have ih := subtreeAt_size_le r p s h
      dsimp only [BinBagTree.size]
      exact ⟨by omega, fun _ => by omega⟩

/-- Running intersection `LocalRI` is inherited by every subtree along `subtreeAt`. -/
theorem subtreeAt_localRI {N : Nat} (v : Fin N) :
    ∀ (t : BinBagTree N) (p : List Bool) (s : BinBagTree N),
      t.LocalRI v → t.subtreeAt p = some s → s.LocalRI v
  | t, [], s, hri, h => by rw [subtreeAt_nil] at h; injection h with hs; exact hs ▸ hri
  | .leaf _, _ :: _, _, _, h => by simp [BinBagTree.subtreeAt] at h
  | .unary _ c, false :: p, s, hri, h => subtreeAt_localRI v c p s hri.1 h
  | .unary _ _, true :: _, _, _, h => by simp [BinBagTree.subtreeAt] at h
  | .binary _ l _, false :: p, s, hri, h => subtreeAt_localRI v l p s hri.1 h
  | .binary _ _ r, true :: p, s, hri, h => subtreeAt_localRI v r p s hri.2.1 h

/-- Any vertex appearing in a subtree bag lies in `t.hasVert`. -/
theorem hasVert_of_subtreeAt_mem {N : Nat} (v : Fin N) :
    ∀ (t : BinBagTree N) (q : List Bool) (s : BinBagTree N),
      t.subtreeAt q = some s → v ∈ s.bag → t.hasVert v = true
  | t, [], s, h, hv => by
      rw [subtreeAt_nil] at h; injection h with hs; subst hs
      cases t with
      | leaf b => exact memBool_iff.mpr hv
      | unary b _ => rw [BinBagTree.hasVert, Bool.or_eq_true]; exact Or.inl (memBool_iff.mpr hv)
      | binary b _ _ =>
          rw [BinBagTree.hasVert, Bool.or_eq_true, Bool.or_eq_true]
          exact Or.inl (Or.inl (memBool_iff.mpr hv))
  | .leaf _, _ :: _, _, h, _ => by simp [BinBagTree.subtreeAt] at h
  | .unary b c, false :: q, s, h, hv => by
      rw [BinBagTree.hasVert, Bool.or_eq_true]
      exact Or.inr (hasVert_of_subtreeAt_mem v c q s h hv)
  | .unary _ _, true :: _, _, h, _ => by simp [BinBagTree.subtreeAt] at h
  | .binary b l r, false :: q, s, h, hv => by
      rw [BinBagTree.hasVert, Bool.or_eq_true, Bool.or_eq_true]
      exact Or.inl (Or.inr (hasVert_of_subtreeAt_mem v l q s h hv))
  | .binary b l r, true :: q, s, h, hv => by
      rw [BinBagTree.hasVert, Bool.or_eq_true]
      exact Or.inr (hasVert_of_subtreeAt_mem v r q s h hv)

private theorem exists_subtreeAt_of_hasVert {N : Nat} (v : Fin N) :
    ∀ t : BinBagTree N, t.hasVert v = true → ∃ q s, t.subtreeAt q = some s ∧ v ∈ s.bag
  | .leaf b, h => ⟨[], .leaf b, rfl, memBool_iff.mp h⟩
  | .unary b c, h => by
      rw [BinBagTree.hasVert, Bool.or_eq_true] at h
      rcases h with hb | hc
      · exact ⟨[], .unary b c, rfl, memBool_iff.mp hb⟩
      · obtain ⟨q, s, hq, hv⟩ := exists_subtreeAt_of_hasVert v c hc
        exact ⟨false :: q, s, hq, hv⟩
  | .binary b l r, h => by
      rw [BinBagTree.hasVert, Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with (hb | hl) | hr
      · exact ⟨[], .binary b l r, rfl, memBool_iff.mp hb⟩
      · obtain ⟨q, s, hq, hv⟩ := exists_subtreeAt_of_hasVert v l hl
        exact ⟨false :: q, s, hq, hv⟩
      · obtain ⟨q, s, hq, hv⟩ := exists_subtreeAt_of_hasVert v r hr
        exact ⟨true :: q, s, hq, hv⟩

private theorem localRI_mem_prefix {N : Nat} (v : Fin N) :
    ∀ (t : BinBagTree N) (p : List Bool) (s : BinBagTree N),
      t.LocalRI v → v ∈ t.bag → t.subtreeAt p = some s → v ∈ s.bag →
      ∀ r : List Bool, r <+: p → ∃ sr, t.subtreeAt r = some sr ∧ v ∈ sr.bag
  | t, p, s, _, hv0, hp, hvs, [], _ => ⟨t, subtreeAt_nil t, hv0⟩
  | .leaf _, _ :: _, _, _, _, h, _, _ :: _, hpref => by simp [BinBagTree.subtreeAt] at h
  | .leaf _, [], _, _, hv0, _, _, _ :: _, hpref => by cases hpref with | intro _ hh => cases hh
  | .unary b c, [], _, _, _, _, _, _ :: _, hpref => by cases hpref with | intro _ hh => cases hh
  | .unary b c, false :: p, s, hri, hv0, hp, hvs, dr :: r', hpref => by
      rcases hpref with ⟨suf, hsuf⟩
      injection hsuf with hd htail
      subst hd
      have hcv : c.hasVert v = true := hasVert_of_subtreeAt_mem v c p s hp hvs
      have hv_c : v ∈ c.bag := hri.2 hv0 hcv
      exact localRI_mem_prefix v c p s hri.1 hv_c hp hvs r' ⟨suf, htail⟩
  | .unary _ _, true :: _, _, _, _, hp, _, _, _ => by simp [BinBagTree.subtreeAt] at hp
  | .binary _ _ _, [], _, _, _, _, _, _ :: _, hpref => by
      cases hpref with | intro _ hh => cases hh
  | .binary b l r, false :: p, s, hri, hv0, hp, hvs, dr :: r', hpref => by
      rcases hpref with ⟨suf, hsuf⟩
      injection hsuf with hd htail
      subst hd
      have hlv : l.hasVert v = true := hasVert_of_subtreeAt_mem v l p s hp hvs
      have hv_l : v ∈ l.bag := hri.2.2.1 hv0 hlv
      exact localRI_mem_prefix v l p s hri.1 hv_l hp hvs r' ⟨suf, htail⟩
  | .binary b l r, true :: p, s, hri, hv0, hp, hvs, dr :: r', hpref => by
      rcases hpref with ⟨suf, hsuf⟩
      injection hsuf with hd htail
      subst hd
      have hrv : r.hasVert v = true := hasVert_of_subtreeAt_mem v r p s hp hvs
      have hv_r : v ∈ r.bag := hri.2.2.2.1 hv0 hrv
      exact localRI_mem_prefix v r p s hri.2.1 hv_r hp hvs r' ⟨suf, htail⟩

/-- 1-hole running-intersection interface separation lemma. -/
theorem localRI_hole_interface {N : Nat} (v : Fin N) :
    ∀ (t : BinBagTree N) (hp : List Bool) (sh : BinBagTree N)
      (p : List Bool) (sp : BinBagTree N),
      t.LocalRI v → t.subtreeAt hp = some sh → t.subtreeAt p = some sp →
      ¬ (hp <+: p) → v ∈ sp.bag → sh.hasVert v = true → v ∈ sh.bag
  | _, [], _, _, _, _, _, _, hnot, _, _ => absurd (List.nil_prefix) hnot
  | .leaf _, _ :: _, _, _, _, _, hhp, _, _, _, _ => by simp [BinBagTree.subtreeAt] at hhp
  | .unary b c, true :: _, _, _, _, _, hhp, _, _, _, _ => by simp [BinBagTree.subtreeAt] at hhp
  | .unary b c, false :: hp', sh, [], sp, hri, hhp, hsp, _, hv_sp, hsh => by
      change c.subtreeAt hp' = some sh at hhp
      rw [subtreeAt_nil] at hsp; injection hsp with hs; subst hs
      have hcv : c.hasVert v = true := by
        obtain ⟨q, sq, hq, hvq⟩ := exists_subtreeAt_of_hasVert v sh hsh
        have hc_q : c.subtreeAt (hp' ++ q) = some sq := by
          rw [subtreeAt_append, hhp]; exact hq
        exact hasVert_of_subtreeAt_mem v c (hp' ++ q) sq hc_q hvq
      have hvc : v ∈ c.bag := hri.2 hv_sp hcv
      obtain ⟨q, sq, hq, hvq⟩ := exists_subtreeAt_of_hasVert v sh hsh
      have hc_q : c.subtreeAt (hp' ++ q) = some sq := by
        rw [subtreeAt_append, hhp]; exact hq
      obtain ⟨sr, hsr, hvsr⟩ :=
        localRI_mem_prefix v c (hp' ++ q) sq hri.1 hvc hc_q hvq hp' (List.prefix_append hp' q)
      rw [hhp] at hsr; injection hsr with heq; exact heq ▸ hvsr
  | .unary b c, false :: hp', sh, true :: _, _, _, _, hsp, _, _, _ => by
      simp [BinBagTree.subtreeAt] at hsp
  | .unary b c, false :: hp', sh, false :: p', sp, hri, hhp, hsp, hnot, hv_sp, hsh => by
      have hnot' : ¬ (hp' <+: p') := fun h => hnot (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      exact localRI_hole_interface v c hp' sh p' sp hri.1 hhp hsp hnot' hv_sp hsh
  | .binary b l r, false :: hp', sh, [], sp, hri, hhp, hsp, _, hv_sp, hsh => by
      change l.subtreeAt hp' = some sh at hhp
      rw [subtreeAt_nil] at hsp; injection hsp with hs; subst hs
      obtain ⟨q, sq, hq, hvq⟩ := exists_subtreeAt_of_hasVert v sh hsh
      have hl_q : l.subtreeAt (hp' ++ q) = some sq := by
        rw [subtreeAt_append, hhp]; exact hq
      have hlv : l.hasVert v = true := hasVert_of_subtreeAt_mem v l (hp' ++ q) sq hl_q hvq
      have hvl : v ∈ l.bag := hri.2.2.1 hv_sp hlv
      obtain ⟨sr, hsr, hvsr⟩ :=
        localRI_mem_prefix v l (hp' ++ q) sq hri.1 hvl hl_q hvq hp' (List.prefix_append hp' q)
      rw [hhp] at hsr; injection hsr with heq; exact heq ▸ hvsr
  | .binary b l r, true :: hp', sh, [], sp, hri, hhp, hsp, _, hv_sp, hsh => by
      change r.subtreeAt hp' = some sh at hhp
      rw [subtreeAt_nil] at hsp; injection hsp with hs; subst hs
      obtain ⟨q, sq, hq, hvq⟩ := exists_subtreeAt_of_hasVert v sh hsh
      have hr_q : r.subtreeAt (hp' ++ q) = some sq := by
        rw [subtreeAt_append, hhp]; exact hq
      have hrv : r.hasVert v = true := hasVert_of_subtreeAt_mem v r (hp' ++ q) sq hr_q hvq
      have hvr : v ∈ r.bag := hri.2.2.2.1 hv_sp hrv
      obtain ⟨sr, hsr, hvsr⟩ :=
        localRI_mem_prefix v r (hp' ++ q) sq hri.2.1 hvr hr_q hvq hp' (List.prefix_append hp' q)
      rw [hhp] at hsr; injection hsr with heq; exact heq ▸ hvsr
  | .binary b l r, false :: hp', sh, false :: p', sp, hri, hhp, hsp, hnot, hv_sp, hsh => by
      have hnot' : ¬ (hp' <+: p') := fun h => hnot (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      exact localRI_hole_interface v l hp' sh p' sp hri.1 hhp hsp hnot' hv_sp hsh
  | .binary b l r, true :: hp', sh, true :: p', sp, hri, hhp, hsp, hnot, hv_sp, hsh => by
      have hnot' : ¬ (hp' <+: p') := fun h => hnot (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      exact localRI_hole_interface v r hp' sh p' sp hri.2.1 hhp hsp hnot' hv_sp hsh
  | .binary b l r, false :: hp', sh, true :: p', sp, hri, hhp, hsp, _, hv_sp, hsh => by
      change l.subtreeAt hp' = some sh at hhp
      obtain ⟨q, sq, hq, hvq⟩ := exists_subtreeAt_of_hasVert v sh hsh
      have hl_q : l.subtreeAt (hp' ++ q) = some sq := by
        rw [subtreeAt_append, hhp]; exact hq
      have hlv : l.hasVert v = true := hasVert_of_subtreeAt_mem v l (hp' ++ q) sq hl_q hvq
      have hrv : r.hasVert v = true := hasVert_of_subtreeAt_mem v r p' sp hsp hv_sp
      have hvb : v ∈ b := hri.2.2.2.2 hlv hrv
      have hvl : v ∈ l.bag := hri.2.2.1 hvb hlv
      obtain ⟨sr, hsr, hvsr⟩ :=
        localRI_mem_prefix v l (hp' ++ q) sq hri.1 hvl hl_q hvq hp' (List.prefix_append hp' q)
      rw [hhp] at hsr; injection hsr with heq; exact heq ▸ hvsr
  | .binary b l r, true :: hp', sh, false :: p', sp, hri, hhp, hsp, _, hv_sp, hsh => by
      change r.subtreeAt hp' = some sh at hhp
      obtain ⟨q, sq, hq, hvq⟩ := exists_subtreeAt_of_hasVert v sh hsh
      have hr_q : r.subtreeAt (hp' ++ q) = some sq := by
        rw [subtreeAt_append, hhp]; exact hq
      have hrv : r.hasVert v = true := hasVert_of_subtreeAt_mem v r (hp' ++ q) sq hr_q hvq
      have hlv : l.hasVert v = true := hasVert_of_subtreeAt_mem v l p' sp hsp hv_sp
      have hvb : v ∈ b := hri.2.2.2.2 hlv hrv
      have hvr : v ∈ r.bag := hri.2.2.2.1 hvb hrv
      obtain ⟨sr, hsr, hvsr⟩ :=
        localRI_mem_prefix v r (hp' ++ q) sq hri.2.1 hvr hr_q hvq hp' (List.prefix_append hp' q)
      rw [hhp] at hsr; injection hsr with heq; exact heq ▸ hvsr

/-- Weight `sub.size - sh.size` of a `1`-hole context `(sub, hp)`. Returns `0` if invalid or empty. -/
def holeWeight {N : Nat} (sub : BinBagTree N) (hp : List Bool) : Nat :=
  match sub.subtreeAt hp with
  | none => 0
  | some sh => sub.size - sh.size

/-- Find deepest node `p` in `t` whose subtree has size `> thresh`. -/
def findDeepestGT {N : Nat} : BinBagTree N → Nat → List Bool
  | .leaf _, _ => []
  | .unary _ c, thresh => if c.size > thresh then false :: findDeepestGT c thresh else []
  | .binary _ l r, thresh =>
      if l.size > thresh then false :: findDeepestGT l thresh
      else if r.size > thresh then true :: findDeepestGT r thresh
      else []

/-- Centroid specification of `findDeepestGT t thresh` (`size > thresh`, children `≤ thresh`). -/
theorem findDeepestGT_spec {N : Nat} :
    ∀ (t : BinBagTree N) (thresh : Nat), thresh < t.size →
      ∃ s, t.subtreeAt (findDeepestGT t thresh) = some s ∧
        thresh < s.size ∧
        (∀ b c, s = .unary b c → c.size ≤ thresh) ∧
        (∀ b l r, s = .binary b l r → l.size ≤ thresh ∧ r.size ≤ thresh)
  | .leaf b, thresh, hlt => by
      refine ⟨.leaf b, rfl, hlt, ?_, ?_⟩
      · intro _ _ h; cases h
      · intro _ _ _ h; cases h
  | .unary b c, thresh, hlt => by
      dsimp only [findDeepestGT]
      by_cases hc : c.size > thresh
      · simp only [hc, ↓reduceIte]
        obtain ⟨s, hqs, hsz, hu, hb⟩ := findDeepestGT_spec c thresh hc
        exact ⟨s, hqs, hsz, hu, hb⟩
      · simp only [hc, ↓reduceIte]
        have hcle : c.size ≤ thresh := Nat.le_of_not_lt hc
        refine ⟨.unary b c, rfl, hlt, ?_, ?_⟩
        · intro b' c' h; cases h; exact hcle
        · intro _ _ _ h; cases h
  | .binary b l r, thresh, hlt => by
      dsimp only [findDeepestGT]
      by_cases hl : l.size > thresh
      · simp only [hl, ↓reduceIte]
        obtain ⟨s, hqs, hsz, hu, hb⟩ := findDeepestGT_spec l thresh hl
        exact ⟨s, hqs, hsz, hu, hb⟩
      · simp only [hl, ↓reduceIte]
        by_cases hr : r.size > thresh
        · simp only [hr, ↓reduceIte]
          obtain ⟨s, hqs, hsz, hu, hb⟩ := findDeepestGT_spec r thresh hr
          exact ⟨s, hqs, hsz, hu, hb⟩
        · simp only [hr, ↓reduceIte]
          have hll : l.size ≤ thresh := Nat.le_of_not_lt hl
          have hrl : r.size ≤ thresh := Nat.le_of_not_lt hr
          refine ⟨.binary b l r, rfl, hlt, ?_, ?_⟩
          · intro _ _ h; cases h
          · intro b' l' r' h; cases h; exact ⟨hll, hrl⟩

/-- Walk path `hp` accumulating removed-node weight `above` until crossing `thresh`. -/
def findPathSplitAux {N : Nat} : BinBagTree N → List Bool → Nat → Nat → Nat
  | _, [], _, _ => 0
  | .leaf _, _ :: _, _, _ => 0
  | .unary _ c, false :: ds, above, thresh =>
      let above' := above + 1
      if above' > thresh then 0 else findPathSplitAux c ds above' thresh + 1
  | .unary _ _, true :: _, _, _ => 0
  | .binary _ l r, false :: ds, above, thresh =>
      let above' := above + 1 + r.size
      if above' > thresh then 0 else findPathSplitAux l ds above' thresh + 1
  | .binary _ l r, true :: ds, above, thresh =>
      let above' := above + 1 + l.size
      if above' > thresh then 0 else findPathSplitAux r ds above' thresh + 1

/-- Closed-form hole weight `sub.size - sh.size` along valid subtree path `hp`. -/
theorem holeWeight_eq_sub {N : Nat} {t : BinBagTree N} {hp : List Bool} {sh : BinBagTree N}
    (h : t.subtreeAt hp = some sh) : holeWeight t hp = t.size - sh.size := by
  dsimp only [holeWeight]
  rw [h]

/-- Balanced path midpoint split specification for `findPathSplitAux`. -/
theorem findPathSplitAux_spec {N : Nat} :
    ∀ (t : BinBagTree N) (hp : List Bool) (sh : BinBagTree N) (above thresh : Nat),
      hp ≠ [] → t.subtreeAt hp = some sh → above ≤ thresh → above + (t.size - sh.size) > thresh →
      let j := findPathSplitAux t hp above thresh
      j < hp.length ∧
      ∃ sp c_d,
        t.subtreeAt (hp.take j) = some sp ∧
        sp.subtreeAt [hp.getD j false] = some c_d ∧
        c_d.subtreeAt (hp.drop (j + 1)) = some sh ∧
        t.size - sp.size ≤ thresh - above ∧
        above + (t.size - c_d.size) > thresh ∧
        (t.size - sh.size = (t.size - sp.size) + (sp.size - c_d.size) + (c_d.size - sh.size))
  | _, [], _, _, _, hne, _, _, _ => absurd rfl hne
  | .leaf _, _ :: _, _, _, _, _, hsub, _, _ => by simp [BinBagTree.subtreeAt] at hsub
  | .unary b c, true :: _, _, _, _, _, hsub, _, _ => by simp [BinBagTree.subtreeAt] at hsub
  | .unary b c, false :: ds, sh, above, thresh, _, hsub, hle, hgt => by
      change c.subtreeAt ds = some sh at hsub
      dsimp only [findPathSplitAux]
      have hsh_le : sh.size ≤ c.size := (subtreeAt_size_le c ds sh hsub).1
      by_cases hnow : above + 1 > thresh
      · simp only [hnow, ↓reduceIte]
        refine ⟨Nat.zero_lt_succ _, .unary b c, c, rfl, ?_, hsub, ?_, ?_, ?_⟩
        · simp [List.getD, BinBagTree.subtreeAt]
        · dsimp [BinBagTree.size]; omega
        · dsimp [BinBagTree.size]; omega
        · dsimp [BinBagTree.size]; omega
      · simp only [hnow, ↓reduceIte]
        have hds_ne : ds ≠ [] := by
          intro hds; subst hds; rw [subtreeAt_nil] at hsub; injection hsub with heq; subst heq
          dsimp [BinBagTree.size] at hgt; omega
        have hle' : above + 1 ≤ thresh := by omega
        have hgt' : (above + 1) + (c.size - sh.size) > thresh := by
          dsimp [BinBagTree.size] at hgt; omega
        obtain ⟨hj, sp, c_d, hsp, hcd, hsh, h1, h2, h3⟩ :=
          findPathSplitAux_spec c ds sh (above + 1) thresh hds_ne hsub hle' hgt'
        have htake : (false :: ds).take (findPathSplitAux c ds (above + 1) thresh + 1) =
            false :: ds.take (findPathSplitAux c ds (above + 1) thresh) := rfl
        have hgetd : (false :: ds).getD (findPathSplitAux c ds (above + 1) thresh + 1) false =
            ds.getD (findPathSplitAux c ds (above + 1) thresh) false := by
          simp [List.getD_eq_getElem?_getD]
        have hdrop : (false :: ds).drop (findPathSplitAux c ds (above + 1) thresh + 1 + 1) =
            ds.drop (findPathSplitAux c ds (above + 1) thresh + 1) := rfl
        refine ⟨Nat.succ_lt_succ hj, sp, c_d, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htake]; exact hsp
        · rw [hgetd]; exact hcd
        · rw [hdrop]; exact hsh
        · have := (subtreeAt_size_le c _ sp hsp).1
          dsimp [BinBagTree.size]; omega
        · have := (subtreeAt_size_le c _ sp hsp).1
          have := (subtreeAt_size_le sp _ c_d hcd).1
          dsimp [BinBagTree.size]; omega
        · have := (subtreeAt_size_le c _ sp hsp).1
          have := (subtreeAt_size_le sp _ c_d hcd).1
          have := (subtreeAt_size_le c_d _ sh hsh).1
          dsimp [BinBagTree.size]; omega
  | .binary b l r, false :: ds, sh, above, thresh, _, hsub, hle, hgt => by
      change l.subtreeAt ds = some sh at hsub
      dsimp only [findPathSplitAux]
      have hsh_le : sh.size ≤ l.size := (subtreeAt_size_le l ds sh hsub).1
      by_cases hnow : above + 1 + r.size > thresh
      · simp only [hnow, ↓reduceIte]
        refine ⟨Nat.zero_lt_succ _, .binary b l r, l, rfl, ?_, hsub, ?_, ?_, ?_⟩
        · simp [List.getD, BinBagTree.subtreeAt]
        · dsimp [BinBagTree.size]; omega
        · dsimp [BinBagTree.size]; omega
        · dsimp [BinBagTree.size]; omega
      · simp only [hnow, ↓reduceIte]
        have hds_ne : ds ≠ [] := by
          intro hds; subst hds; rw [subtreeAt_nil] at hsub; injection hsub with heq; subst heq
          dsimp [BinBagTree.size] at hgt; omega
        have hle' : above + 1 + r.size ≤ thresh := by omega
        have hgt' : (above + 1 + r.size) + (l.size - sh.size) > thresh := by
          dsimp [BinBagTree.size] at hgt; omega
        obtain ⟨hj, sp, c_d, hsp, hcd, hsh, h1, h2, h3⟩ :=
          findPathSplitAux_spec l ds sh (above + 1 + r.size) thresh hds_ne hsub hle' hgt'
        have htake : (false :: ds).take (findPathSplitAux l ds (above + 1 + r.size) thresh + 1) =
            false :: ds.take (findPathSplitAux l ds (above + 1 + r.size) thresh) := rfl
        have hgetd : (false :: ds).getD
            (findPathSplitAux l ds (above + 1 + r.size) thresh + 1) false =
            ds.getD (findPathSplitAux l ds (above + 1 + r.size) thresh) false := by
          simp [List.getD_eq_getElem?_getD]
        have hdrop : (false :: ds).drop
            (findPathSplitAux l ds (above + 1 + r.size) thresh + 1 + 1) =
            ds.drop (findPathSplitAux l ds (above + 1 + r.size) thresh + 1) := rfl
        refine ⟨Nat.succ_lt_succ hj, sp, c_d, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htake]; exact hsp
        · rw [hgetd]; exact hcd
        · rw [hdrop]; exact hsh
        · have := (subtreeAt_size_le l _ sp hsp).1
          dsimp [BinBagTree.size]; omega
        · have := (subtreeAt_size_le l _ sp hsp).1
          have := (subtreeAt_size_le sp _ c_d hcd).1
          dsimp [BinBagTree.size]; omega
        · have := (subtreeAt_size_le l _ sp hsp).1
          have := (subtreeAt_size_le sp _ c_d hcd).1
          have := (subtreeAt_size_le c_d _ sh hsh).1
          dsimp [BinBagTree.size]; omega
  | .binary b l r, true :: ds, sh, above, thresh, _, hsub, hle, hgt => by
      change r.subtreeAt ds = some sh at hsub
      dsimp only [findPathSplitAux]
      have hsh_le : sh.size ≤ r.size := (subtreeAt_size_le r ds sh hsub).1
      by_cases hnow : above + 1 + l.size > thresh
      · simp only [hnow, ↓reduceIte]
        refine ⟨Nat.zero_lt_succ _, .binary b l r, r, rfl, ?_, hsub, ?_, ?_, ?_⟩
        · simp [List.getD, BinBagTree.subtreeAt]
        · dsimp [BinBagTree.size]; omega
        · dsimp [BinBagTree.size]; omega
        · dsimp [BinBagTree.size]; omega
      · simp only [hnow, ↓reduceIte]
        have hds_ne : ds ≠ [] := by
          intro hds; subst hds; rw [subtreeAt_nil] at hsub; injection hsub with heq; subst heq
          dsimp [BinBagTree.size] at hgt; omega
        have hle' : above + 1 + l.size ≤ thresh := by omega
        have hgt' : (above + 1 + l.size) + (r.size - sh.size) > thresh := by
          dsimp [BinBagTree.size] at hgt; omega
        obtain ⟨hj, sp, c_d, hsp, hcd, hsh, h1, h2, h3⟩ :=
          findPathSplitAux_spec r ds sh (above + 1 + l.size) thresh hds_ne hsub hle' hgt'
        have htake : (true :: ds).take (findPathSplitAux r ds (above + 1 + l.size) thresh + 1) =
            true :: ds.take (findPathSplitAux r ds (above + 1 + l.size) thresh) := rfl
        have hgetd : (true :: ds).getD
            (findPathSplitAux r ds (above + 1 + l.size) thresh + 1) false =
            ds.getD (findPathSplitAux r ds (above + 1 + l.size) thresh) false := by
          simp [List.getD_eq_getElem?_getD]
        have hdrop : (true :: ds).drop
            (findPathSplitAux r ds (above + 1 + l.size) thresh + 1 + 1) =
            ds.drop (findPathSplitAux r ds (above + 1 + l.size) thresh + 1) := rfl
        refine ⟨Nat.succ_lt_succ hj, sp, c_d, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [htake]; exact hsp
        · rw [hgetd]; exact hcd
        · rw [hdrop]; exact hsh
        · have := (subtreeAt_size_le r _ sp hsp).1
          dsimp [BinBagTree.size]; omega
        · have := (subtreeAt_size_le r _ sp hsp).1
          have := (subtreeAt_size_le sp _ c_d hcd).1
          dsimp [BinBagTree.size]; omega
        · have := (subtreeAt_size_le r _ sp hsp).1
          have := (subtreeAt_size_le sp _ c_d hcd).1
          have := (subtreeAt_size_le c_d _ sh hsh).1
          dsimp [BinBagTree.size]; omega

/-- Balanced Boolean disjunction over all bitmasks `m < 2 ^ K`. -/
def maskOr {n : Nat} (K : Nat) (f : Nat → BoolFormula n) : BoolFormula n :=
  balOrList ((List.range (2 ^ K)).map f)

/-- Boolean evaluation equivalence for `maskOr`. -/
theorem maskOr_eval_iff {n : Nat} (K : Nat) (f : Nat → BoolFormula n) (x : Fin n → Bool) :
    (maskOr K f).eval x = true ↔ ∃ m < 2 ^ K, (f m).eval x = true := by
  dsimp only [maskOr]
  rw [balOrList_eval, List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨m, hm, hfx⟩
    exact ⟨m, List.mem_range.mp hm, hfx⟩
  · rintro ⟨m, hm, hfx⟩
    exact ⟨m, List.mem_range.mpr hm, hfx⟩

/-- Depth bound `≤ D + K + 1` for `maskOr`. -/
theorem maskOr_depth_le {n : Nat} (K : Nat) (f : Nat → BoolFormula n) (D : Nat)
    (hD : ∀ m < 2 ^ K, (f m).depth ≤ D) :
    (maskOr K f).depth ≤ D + K + 1 := by
  dsimp only [maskOr]
  have h1 := balOrList_depth_le ((List.range (2 ^ K)).map f) D fun g hg => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
    exact hD m (List.mem_range.mp hm)
  rw [List.length_map, List.length_range] at h1
  have h2 := balListDepth_two_pow_le K
  omega

/-- Balanced midpoint split index along `hp` in `sub`. -/
def pathSplitIdx {N : Nat} (sub : BinBagTree N) (hp : List Bool) : Nat :=
  findPathSplitAux sub hp 0 (holeWeight sub hp / 2)

mutual
  /-- Jansen–Sarma `0`-hole centroid compiler on a `BinBagTree G.gates.length` rooted at `sub`
  with fixed root-bag mask `m_root`. -/
  def compile0 {n : Nat} (G : BoolDAG n) (sub : BinBagTree G.gates.length)
      (m_root : Nat) : BoolFormula n :=
    if sub.size ≤ 1 then
      bagCheckFormula G sub.bag m_root
    else
      match sub.subtreeAt (findDeepestGT sub (sub.size / 2)) with
      | none => .const false
      | some sp =>
          if findDeepestGT sub (sub.size / 2) = [] then
            match sp with
            | .leaf b => bagCheckFormula G b m_root
            | .unary b c =>
                if _ : c.size < sub.size then
                  balAndList [bagCheckFormula G b m_root,
                    maskOr c.bag.length fun m_c =>
                      if compatBool b m_root c.bag m_c then compile0 G c m_c else .const false]
                else .const false
            | .binary b l r =>
                if _ : l.size < sub.size then
                  if _ : r.size < sub.size then
                    balAndList [bagCheckFormula G b m_root,
                      maskOr l.bag.length fun m_l =>
                        if compatBool b m_root l.bag m_l then compile0 G l m_l else .const false,
                      maskOr r.bag.length fun m_r =>
                        if compatBool b m_root r.bag m_r then compile0 G r m_r else .const false]
                  else .const false
                else .const false
          else
            if _ : holeWeight sub (findDeepestGT sub (sub.size / 2)) < sub.size then
              maskOr sp.bag.length fun m_sp =>
                let childPart : BoolFormula n :=
                  match sp with
                  | .leaf b => bagCheckFormula G b m_sp
                  | .unary b c =>
                      if _ : c.size < sub.size then
                        balAndList [bagCheckFormula G b m_sp,
                          maskOr c.bag.length fun m_c =>
                            if compatBool b m_sp c.bag m_c then compile0 G c m_c else .const false]
                      else .const false
                  | .binary b l r =>
                      if _ : l.size < sub.size then
                        if _ : r.size < sub.size then
                          balAndList [bagCheckFormula G b m_sp,
                            maskOr l.bag.length fun m_l =>
                              if compatBool b m_sp l.bag m_l then compile0 G l m_l else .const false,
                            maskOr r.bag.length fun m_r =>
                              if compatBool b m_sp r.bag m_r then compile0 G r m_r else .const false]
                        else .const false
                      else .const false
                balAndList [compile1 G sub (findDeepestGT sub (sub.size / 2)) m_root m_sp, childPart]
            else .const false
  termination_by 2 * sub.size
  decreasing_by all_goals omega

  /-- Jansen–Sarma `1`-hole centroid compiler on context `(sub, hp)` with fixed root mask `m_top`
  and fixed hole mask `m_hole`. -/
  def compile1 {n : Nat} (G : BoolDAG n) (sub : BinBagTree G.gates.length)
      (hp : List Bool) (m_top m_hole : Nat) : BoolFormula n :=
    if hp = [] then .const false
    else
      match sub.subtreeAt hp with
      | none => .const false
      | some _ =>
          let d := hp.getD (pathSplitIdx sub hp) false
          match sub.subtreeAt (hp.take (pathSplitIdx sub hp)) with
          | none => .const false
          | some sp =>
              let stepMid (m_pre : Nat) : BoolFormula n :=
                match sp with
                | .leaf _ => .const false
                | .unary b c =>
                    match d with
                    | true => .const false
                    | false =>
                        if hp.drop (pathSplitIdx sub hp + 1) = [] then
                          balAndList [bagCheckFormula G b m_pre,
                            .const (compatBool b m_pre c.bag m_hole)]
                        else
                          if _ : holeWeight c (hp.drop (pathSplitIdx sub hp + 1)) <
                              holeWeight sub hp then
                            balAndList [bagCheckFormula G b m_pre,
                              maskOr c.bag.length fun m_c =>
                                if compatBool b m_pre c.bag m_c then
                                  compile1 G c (hp.drop (pathSplitIdx sub hp + 1)) m_c m_hole
                                else .const false]
                          else .const false
                | .binary b l r =>
                    match d with
                    | false =>
                        if _ : r.size < holeWeight sub hp then
                          let sibF := maskOr r.bag.length fun m_r =>
                            if compatBool b m_pre r.bag m_r then compile0 G r m_r
                            else .const false
                          let lowF :=
                            if hp.drop (pathSplitIdx sub hp + 1) = [] then
                              .const (compatBool b m_pre l.bag m_hole)
                            else if _ : holeWeight l (hp.drop (pathSplitIdx sub hp + 1)) <
                                holeWeight sub hp then
                              maskOr l.bag.length fun m_l =>
                                if compatBool b m_pre l.bag m_l then
                                  compile1 G l (hp.drop (pathSplitIdx sub hp + 1)) m_l m_hole
                                else .const false
                            else .const false
                          balAndList [bagCheckFormula G b m_pre, sibF, lowF]
                        else .const false
                    | true =>
                        if _ : l.size < holeWeight sub hp then
                          let sibF := maskOr l.bag.length fun m_l =>
                            if compatBool b m_pre l.bag m_l then compile0 G l m_l
                            else .const false
                          let lowF :=
                            if hp.drop (pathSplitIdx sub hp + 1) = [] then
                              .const (compatBool b m_pre r.bag m_hole)
                            else if _ : holeWeight r (hp.drop (pathSplitIdx sub hp + 1)) <
                                holeWeight sub hp then
                              maskOr r.bag.length fun m_r =>
                                if compatBool b m_pre r.bag m_r then
                                  compile1 G r (hp.drop (pathSplitIdx sub hp + 1)) m_r m_hole
                                else .const false
                            else .const false
                          balAndList [bagCheckFormula G b m_pre, sibF, lowF]
                        else .const false
              if pathSplitIdx sub hp = 0 then stepMid m_top
              else
                if _ : holeWeight sub (hp.take (pathSplitIdx sub hp)) < holeWeight sub hp then
                  maskOr sp.bag.length fun m_pre =>
                    balAndList [compile1 G sub (hp.take (pathSplitIdx sub hp)) m_top m_pre,
                      stepMid m_pre]
                else .const false
  termination_by 2 * holeWeight sub hp + 1
  decreasing_by all_goals omega
end

/-- Top-level Jansen–Sarma `bool` formula compiled from a `BoolDAG n` and its `DAGTreeDecomp G k`. -/
def jansenSarmaCompileBool {n k : Nat} (G : BoolDAG n) (td : DAGTreeDecomp G k) : BoolFormula n :=
  let ctd := (compactDAGTreeDecomp G td).1
  maskOr ctd.tree.bag.length (compile0 G ctd.tree)

/-- Depth bound `≤ max a.depth b.depth + 1` for binary balanced conjunction. -/
theorem balAndList_depth_two_le {n : Nat} (a b : BoolFormula n) :
    (balAndList [a, b]).depth ≤ max a.depth b.depth + 1 := by
  have h := balAndList_depth_le [a, b] (max a.depth b.depth) fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> omega
  rw [show [a, b].length = 2 from rfl, show balListDepth 2 = 1 by decide] at h
  omega

/-- Depth bound `≤ max a.depth (max b.depth c.depth) + 2` for ternary balanced conjunction. -/
theorem balAndList_depth_three_le {n : Nat} (a b c : BoolFormula n) :
    (balAndList [a, b, c]).depth ≤ max a.depth (max b.depth c.depth) + 2 := by
  have h := balAndList_depth_le [a, b, c] (max a.depth (max b.depth c.depth)) fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> omega
  rw [show [a, b, c].length = 3 from rfl, show balListDepth 3 = 2 by decide] at h
  omega

/-- Combined `O((B + 1) * log s)` depth invariant for `compile0` and `compile1`. -/
theorem depth01_combined {n : Nat} (G : BoolDAG n) (B : Nat) :
    let C := 2 * B + 5
    ∀ M : Nat,
      (∀ (sub : BinBagTree G.gates.length) (m_root : Nat),
        2 * sub.size ≤ M →
        (∀ p s, sub.subtreeAt p = some s → s.bag.length ≤ B) →
        (compile0 G sub m_root).depth ≤ 2 * C * Nat.log2 sub.size + C) ∧
      (∀ (sub : BinBagTree G.gates.length) (hp : List Bool) (m_top m_hole : Nat),
        2 * holeWeight sub hp + 1 ≤ M →
        (∀ p s, sub.subtreeAt p = some s → s.bag.length ≤ B) →
        (compile1 G sub hp m_top m_hole).depth ≤
          if holeWeight sub hp = 0 then 0 else 2 * C * Nat.log2 (holeWeight sub hp) + 2 * C) := by
  intro C M
  induction M using Nat.strongRecOn with
  | ind M ih =>
      refine ⟨?_, ?_⟩
      · intro sub m_root hM hbag
        by_cases hsz : sub.size ≤ 1
        · rw [compile0, ite_eq_left hsz]
          have hbc := bagCheckFormula_depth_le G sub.bag m_root
          have hlen := hbag [] sub (subtreeAt_nil sub)
          have hbal := balListDepth_le_self sub.bag.length
          dsimp only [C]
          omega
        · rw [compile0, ite_eq_right hsz]
          have hsz2 : 2 ≤ sub.size := by omega
          have hhalf_lt : sub.size / 2 < sub.size := by omega
          let p := findDeepestGT sub (sub.size / 2)
          obtain ⟨sp, hsp_sub, hsp_gt, hsp_u, hsp_b⟩ :=
            findDeepestGT_spec sub (sub.size / 2) hhalf_lt
          dsimp only
          rw [hsp_sub]
          dsimp only
          have hsp_sub_bags : ∀ q s, sp.subtreeAt q = some s → s.bag.length ≤ B := by
            intro q s hqs
            apply hbag (p ++ q) s
            rw [subtreeAt_append, hsp_sub]
            exact hqs
          have hsp_bag_len : sp.bag.length ≤ B := hsp_sub_bags [] sp (subtreeAt_nil sp)
          have hlog_half : Nat.log2 (sub.size / 2) + 1 ≤ Nat.log2 sub.size := by
            have hpos : 0 < sub.size / 2 := by omega
            rw [← Nat.log2_two_mul hpos.ne']
            exact log2_mono_nat (by omega)
          have hexpand_depth : ∀ (m_sp : Nat) (hsp_sz : sp.size ≤ sub.size),
              BoolFormula.depth (match sp with
              | .leaf b => bagCheckFormula G b m_sp
              | .unary b c =>
                  if _ : c.size < sub.size then
                    balAndList [bagCheckFormula G b m_sp,
                      maskOr c.bag.length fun m_c =>
                        if compatBool b m_sp c.bag m_c then compile0 G c m_c else .const false]
                  else .const false
              | .binary b l r =>
                  if _ : l.size < sub.size then
                    if _ : r.size < sub.size then
                      balAndList [bagCheckFormula G b m_sp,
                        maskOr l.bag.length fun m_l =>
                          if compatBool b m_sp l.bag m_l then compile0 G l m_l else .const false,
                        maskOr r.bag.length fun m_r =>
                          if compatBool b m_sp r.bag m_r then compile0 G r m_r else .const false]
                    else .const false
                  else .const false) ≤
              2 * C * Nat.log2 (sub.size / 2) + C + B + 3 := by
            intro m_sp _
            cases sp with
            | leaf b =>
                have h1 := bagCheckFormula_depth_le G b m_sp
                have hbal := balListDepth_le_self b.length
                change b.length ≤ B at hsp_bag_len
                dsimp only [C]
                omega
            | unary b c =>
                dsimp only
                have hc_le : c.size ≤ sub.size / 2 := hsp_u b c rfl
                have hc_lt : c.size < sub.size := lt_of_le_of_lt hc_le hhalf_lt
                rw [dite_eq_left hc_lt]
                have hc_bags : ∀ q s, c.subtreeAt q = some s → s.bag.length ≤ B :=
                  fun q s hqs => hsp_sub_bags (false :: q) s hqs
                have hc_blen : c.bag.length ≤ B := hc_bags [] c (subtreeAt_nil c)
                have hih_c : ∀ m_c, (if compatBool b m_sp c.bag m_c then compile0 G c m_c
                    else .const false).depth ≤ 2 * C * Nat.log2 (sub.size / 2) + C := by
                  intro m_c
                  split_ifs
                  · have hcM : 2 * c.size < M := by omega
                    have hc_d := (ih (2 * c.size) hcM).1 c m_c le_rfl hc_bags
                    have hlg : Nat.log2 c.size ≤ Nat.log2 (sub.size / 2) := log2_mono_nat hc_le
                    have : (2 * C) * Nat.log2 c.size ≤ (2 * C) * Nat.log2 (sub.size / 2) :=
                      Nat.mul_le_mul_left (2 * C) hlg
                    omega
                  · simp [BoolFormula.depth]
                have hm_c := maskOr_depth_le c.bag.length _ _ (fun m _ => hih_c m)
                have hbc_b : (bagCheckFormula G b m_sp).depth ≤ B + 1 := by
                  have := bagCheckFormula_depth_le G b m_sp
                  have hbal := balListDepth_le_self b.length
                  change b.length ≤ B at hsp_bag_len
                  omega
                have hba := balAndList_depth_two_le (bagCheckFormula G b m_sp)
                  (maskOr c.bag.length fun m_c =>
                    if compatBool b m_sp c.bag m_c then compile0 G c m_c else .const false)
                dsimp only [C] at hm_c ⊢
                omega
            | binary b l r =>
                dsimp only
                have hlr_le := hsp_b b l r rfl
                have hl_lt : l.size < sub.size := lt_of_le_of_lt hlr_le.1 hhalf_lt
                have hr_lt : r.size < sub.size := lt_of_le_of_lt hlr_le.2 hhalf_lt
                rw [dite_eq_left hl_lt, dite_eq_left hr_lt]
                have hl_bags : ∀ q s, l.subtreeAt q = some s → s.bag.length ≤ B :=
                  fun q s hqs => hsp_sub_bags (false :: q) s hqs
                have hr_bags : ∀ q s, r.subtreeAt q = some s → s.bag.length ≤ B :=
                  fun q s hqs => hsp_sub_bags (true :: q) s hqs
                have hl_blen : l.bag.length ≤ B := hl_bags [] l (subtreeAt_nil l)
                have hr_blen : r.bag.length ≤ B := hr_bags [] r (subtreeAt_nil r)
                have hih_l : ∀ m_l, (if compatBool b m_sp l.bag m_l then compile0 G l m_l
                    else .const false).depth ≤ 2 * C * Nat.log2 (sub.size / 2) + C := by
                  intro m_l; split_ifs
                  · have hc_d := (ih (2 * l.size) (by omega)).1 l m_l le_rfl hl_bags
                    have hlg : Nat.log2 l.size ≤ Nat.log2 (sub.size / 2) := log2_mono_nat hlr_le.1
                    have : (2 * C) * Nat.log2 l.size ≤ (2 * C) * Nat.log2 (sub.size / 2) :=
                      Nat.mul_le_mul_left (2 * C) hlg
                    omega
                  · simp [BoolFormula.depth]
                have hih_r : ∀ m_r, (if compatBool b m_sp r.bag m_r then compile0 G r m_r
                    else .const false).depth ≤ 2 * C * Nat.log2 (sub.size / 2) + C := by
                  intro m_r; split_ifs
                  · have hc_d := (ih (2 * r.size) (by omega)).1 r m_r le_rfl hr_bags
                    have hlg : Nat.log2 r.size ≤ Nat.log2 (sub.size / 2) := log2_mono_nat hlr_le.2
                    have : (2 * C) * Nat.log2 r.size ≤ (2 * C) * Nat.log2 (sub.size / 2) :=
                      Nat.mul_le_mul_left (2 * C) hlg
                    omega
                  · simp [BoolFormula.depth]
                have hm_l := maskOr_depth_le l.bag.length _ _ (fun m _ => hih_l m)
                have hm_r := maskOr_depth_le r.bag.length _ _ (fun m _ => hih_r m)
                have hbc_b : (bagCheckFormula G b m_sp).depth ≤ B + 1 := by
                  have := bagCheckFormula_depth_le G b m_sp
                  have hbal := balListDepth_le_self b.length
                  change b.length ≤ B at hsp_bag_len
                  omega
                have hba := balAndList_depth_three_le (bagCheckFormula G b m_sp)
                  (maskOr l.bag.length fun m_l =>
                    if compatBool b m_sp l.bag m_l then compile0 G l m_l else .const false)
                  (maskOr r.bag.length fun m_r =>
                    if compatBool b m_sp r.bag m_r then compile0 G r m_r else .const false)
                dsimp only [C] at hm_l hm_r ⊢
                omega
          let childPartFn (sp' : BinBagTree G.gates.length) (m_sp : Nat) : BoolFormula n :=
            match sp' with
            | .leaf b => bagCheckFormula G b m_sp
            | .unary b c =>
                if _ : c.size < sub.size then
                  balAndList [bagCheckFormula G b m_sp,
                    maskOr c.bag.length fun m_c =>
                      if compatBool b m_sp c.bag m_c then compile0 G c m_c else .const false]
                else .const false
            | .binary b l r =>
                if _ : l.size < sub.size then
                  if _ : r.size < sub.size then
                    balAndList [bagCheckFormula G b m_sp,
                      maskOr l.bag.length fun m_l =>
                        if compatBool b m_sp l.bag m_l then compile0 G l m_l else .const false,
                      maskOr r.bag.length fun m_r =>
                        if compatBool b m_sp r.bag m_r then compile0 G r m_r else .const false]
                  else .const false
                else .const false
          by_cases hnil : findDeepestGT sub (sub.size / 2) = []
          · rw [ite_eq_left hnil]
            have hex := hexpand_depth m_root (subtreeAt_size_le sub p sp hsp_sub).1
            dsimp only [C] at hex ⊢
            nlinarith
          · rw [ite_eq_right hnil]
            have hw_eq : holeWeight sub p = sub.size - sp.size := holeWeight_eq_sub hsp_sub
            have hsp_pos : 1 ≤ sp.size := sp.one_le_size
            have hw_lt : holeWeight sub (findDeepestGT sub (sub.size / 2)) < sub.size := by
              change holeWeight sub p < sub.size; omega
            have hw_le : holeWeight sub p ≤ sub.size / 2 := by omega
            rw [dite_eq_left hw_lt]
            have hc_bound : ∀ m_sp,
                (balAndList [compile1 G sub p m_root m_sp, childPartFn sp m_sp]).depth ≤
                  2 * C * Nat.log2 (sub.size / 2) + 2 * C + 2 := by
              intro m_sp
              have h1_lt : 2 * holeWeight sub p + 1 < M := by omega
              have h1 := (ih (2 * holeWeight sub p + 1) h1_lt).2 sub p m_root m_sp le_rfl hbag
              have h1_d : (compile1 G sub p m_root m_sp).depth ≤
                  2 * C * Nat.log2 (sub.size / 2) + 2 * C := by
                split_ifs at h1
                · omega
                · have hlg : Nat.log2 (holeWeight sub p) ≤ Nat.log2 (sub.size / 2) :=
                    log2_mono_nat hw_le
                  have : 2 * C * Nat.log2 (holeWeight sub p) ≤ 2 * C * Nat.log2 (sub.size / 2) :=
                    Nat.mul_le_mul_left (2 * C) hlg
                  omega
              have h2 := hexpand_depth m_sp (subtreeAt_size_le sub p sp hsp_sub).1
              have hba := balAndList_depth_two_le (compile1 G sub p m_root m_sp)
                (childPartFn sp m_sp)
              dsimp only [childPartFn] at hba ⊢
              dsimp only [C] at h1_d h2 hba ⊢
              omega
            have hm := maskOr_depth_le sp.bag.length _ _ (fun m _ => hc_bound m)
            dsimp only [childPartFn] at hm
            refine hm.trans ?_
            dsimp only [C]
            nlinarith
      · intro sub hp m_top m_hole hM hbag
        cases hp with
        | nil =>
            rw [compile1, ite_eq_left rfl]
            have hw0 : holeWeight sub [] = 0 := by simp [holeWeight, subtreeAt_nil]
            simp [hw0, BoolFormula.depth]
        | cons d₀ ds₀ =>
            have hne_hp : d₀ :: ds₀ ≠ [] := List.cons_ne_nil _ _
            rw [compile1, ite_eq_right hne_hp]
            cases hsub : sub.subtreeAt (d₀ :: ds₀) with
            | none =>
                have hw0 : holeWeight sub (d₀ :: ds₀) = 0 := by simp [holeWeight, hsub]
                simp [hw0, BoolFormula.depth]
            | some sh =>
                have hw_eq : holeWeight sub (d₀ :: ds₀) = sub.size - sh.size := holeWeight_eq_sub hsub
                have hsh_lt : sh.size < sub.size := (subtreeAt_size_le sub _ sh hsub).2 hne_hp
                have hw_pos : 0 < holeWeight sub (d₀ :: ds₀) := by omega
                have hif : (if holeWeight sub (d₀ :: ds₀) = 0 then 0
                    else 2 * C * Nat.log2 (holeWeight sub (d₀ :: ds₀)) + 2 * C) =
                    2 * C * Nat.log2 (holeWeight sub (d₀ :: ds₀)) + 2 * C := by
                  rw [ite_eq_right hw_pos.ne']
                rw [hif]
                let W := holeWeight sub (d₀ :: ds₀)
                have hj_spec := findPathSplitAux_spec sub (d₀ :: ds₀) sh 0 (W / 2)
                  hne_hp hsub (Nat.zero_le _) (by dsimp only [W]; omega)
                obtain ⟨hj_lt, sp, c_d, hsp, hcd, hsh_suf, hup_le, hlow_gt, hsplit_sum⟩ := hj_spec
                let j := findPathSplitAux sub (d₀ :: ds₀) 0 (W / 2)
                let p_pre := (d₀ :: ds₀).take j
                let d := (d₀ :: ds₀).getD j false
                let p_suf := (d₀ :: ds₀).drop (j + 1)
                dsimp only
                rw [show pathSplitIdx sub (d₀ :: ds₀) = j from rfl, hsp]
                dsimp only
                have hsp_bags : ∀ q s, sp.subtreeAt q = some s → s.bag.length ≤ B := by
                  intro q s hqs
                  apply hbag (p_pre ++ q) s
                  rw [subtreeAt_append, hsp]
                  exact hqs
                have hsp_blen : sp.bag.length ≤ B := hsp_bags [] sp (subtreeAt_nil sp)
                have hstep_depth : ∀ m_pre,
                    BoolFormula.depth (match sp with
                    | .leaf _ => .const false
                    | .unary b c =>
                        match d with
                        | true => .const false
                        | false =>
                            if p_suf = [] then
                              balAndList [bagCheckFormula G b m_pre,
                                .const (compatBool b m_pre c.bag m_hole)]
                            else
                              if _ : holeWeight c p_suf < holeWeight sub (d₀ :: ds₀) then
                                balAndList [bagCheckFormula G b m_pre,
                                  maskOr c.bag.length fun m_c =>
                                    if compatBool b m_pre c.bag m_c then
                                      compile1 G c p_suf m_c m_hole
                                    else .const false]
                              else .const false
                    | .binary b l r =>
                        match d with
                        | false =>
                            if _ : r.size < holeWeight sub (d₀ :: ds₀) then
                              let sibF := maskOr r.bag.length fun m_r =>
                                if compatBool b m_pre r.bag m_r then compile0 G r m_r
                                else .const false
                              let lowF :=
                                if p_suf = [] then .const (compatBool b m_pre l.bag m_hole)
                                else if _ : holeWeight l p_suf < holeWeight sub (d₀ :: ds₀) then
                                  maskOr l.bag.length fun m_l =>
                                    if compatBool b m_pre l.bag m_l then
                                      compile1 G l p_suf m_l m_hole
                                    else .const false
                                else .const false
                              balAndList [bagCheckFormula G b m_pre, sibF, lowF]
                            else .const false
                        | true =>
                            if _ : l.size < holeWeight sub (d₀ :: ds₀) then
                              let sibF := maskOr l.bag.length fun m_l =>
                                if compatBool b m_pre l.bag m_l then compile0 G l m_l
                                else .const false
                              let lowF :=
                                if p_suf = [] then .const (compatBool b m_pre r.bag m_hole)
                                else if _ : holeWeight r p_suf < holeWeight sub (d₀ :: ds₀) then
                                  maskOr r.bag.length fun m_r =>
                                    if compatBool b m_pre r.bag m_r then
                                      compile1 G r p_suf m_r m_hole
                                    else .const false
                                else .const false
                              balAndList [bagCheckFormula G b m_pre, sibF, lowF]
                            else .const false) ≤
                    if W = 1 then B + 2
                    else max (2 * C * Nat.log2 (W / 2) + 2 * C)
                           (2 * C * Nat.log2 (W - 1) + C) + B + 3 := by
                  intro m_pre
                  have hlow_bounds : ∀ (c : BinBagTree G.gates.length), c_d = c →
                      p_suf ≠ [] →
                      holeWeight c p_suf ≤ W / 2 ∧ holeWeight c p_suf < W ∧ 2 ≤ W := by
                    intro c hc hps
                    have hsh_suf' : c.subtreeAt p_suf = some sh := by rw [← hc]; exact hsh_suf
                    have hwc : holeWeight c p_suf = c.size - sh.size := holeWeight_eq_sub hsh_suf'
                    have hsh_c : sh.size < c.size := (subtreeAt_size_le c p_suf sh hsh_suf').2 hps
                    have hcd' : sp.subtreeAt [d] = some c := by rw [← hc]; exact hcd
                    have hcs : c.size ≤ sp.size := (subtreeAt_size_le sp [d] c hcd').1
                    have hsp_s : sp.size ≤ sub.size := (subtreeAt_size_le sub p_pre sp hsp).1
                    have hc_sz : c.size = c_d.size := congrArg BinBagTree.size hc.symm
                    refine ⟨by omega, by omega, by omega⟩
                  have hsp_sz_sub : sp.size ≤ sub.size := (subtreeAt_size_le sub p_pre sp hsp).1
                  cases sp with
                  | leaf _ => simp [BoolFormula.depth]
                  | unary b c =>
                      dsimp only
                      cases hd : d with
                      | true => simp [BoolFormula.depth]
                      | false =>
                          dsimp only
                          have hcd_eq : c_d = c := by
                            rw [show (d₀ :: ds₀).getD (findPathSplitAux sub (d₀ :: ds₀) 0 (W / 2)) false =
                              d from rfl, hd] at hcd
                            dsimp only [BinBagTree.subtreeAt] at hcd
                            rw [subtreeAt_nil] at hcd
                            exact (Option.some.inj hcd).symm
                          have hbc : (bagCheckFormula G b m_pre).depth ≤ B + 1 := by
                            have := bagCheckFormula_depth_le G b m_pre
                            have hbal := balListDepth_le_self b.length
                            change b.length ≤ B at hsp_blen
                            omega
                          by_cases hps_nil : p_suf = []
                          · rw [ite_eq_left hps_nil]
                            have hba := balAndList_depth_two_le (bagCheckFormula G b m_pre)
                              (.const (compatBool b m_pre c.bag m_hole))
                            simp only [BoolFormula.depth] at hba
                            split_ifs <;> omega
                          · rw [ite_eq_right hps_nil]
                            obtain ⟨hwc_le, hwc_lt, hW2⟩ := hlow_bounds c hcd_eq hps_nil
                            have hwc_lt' : holeWeight c p_suf < holeWeight sub (d₀ :: ds₀) := hwc_lt
                            rw [dite_eq_left hwc_lt']
                            have hc_bags : ∀ q s, c.subtreeAt q = some s → s.bag.length ≤ B :=
                              fun q s hqs => hsp_bags (false :: q) s hqs
                            have hc_blen : c.bag.length ≤ B := hc_bags [] c (subtreeAt_nil c)
                            have hih_c : ∀ m_c, (if compatBool b m_pre c.bag m_c then
                                compile1 G c p_suf m_c m_hole else .const false).depth ≤
                                2 * C * Nat.log2 (W / 2) + 2 * C := by
                              intro m_c; split_ifs
                              · have hlt_M : 2 * holeWeight c p_suf + 1 < M := by omega
                                have hc_d := (ih (2 * holeWeight c p_suf + 1) hlt_M).2
                                  c p_suf m_c m_hole le_rfl hc_bags
                                split_ifs at hc_d
                                · exact hc_d.trans (Nat.zero_le _)
                                · have hlg : Nat.log2 (holeWeight c p_suf) ≤ Nat.log2 (W / 2) :=
                                    log2_mono_nat hwc_le
                                  have : 2 * C * Nat.log2 (holeWeight c p_suf) ≤
                                      2 * C * Nat.log2 (W / 2) := Nat.mul_le_mul_left (2 * C) hlg
                                  omega
                              · simp [BoolFormula.depth]
                            have hm_c := maskOr_depth_le c.bag.length _ _ (fun m _ => hih_c m)
                            have hba := balAndList_depth_two_le (bagCheckFormula G b m_pre)
                              (maskOr c.bag.length fun m_c =>
                                if compatBool b m_pre c.bag m_c then compile1 G c p_suf m_c m_hole
                                else .const false)
                            rw [ite_eq_right (by omega : W ≠ 1)]
                            omega
                  | binary b l r =>
                      dsimp only
                      have hbc : (bagCheckFormula G b m_pre).depth ≤ B + 1 := by
                        have := bagCheckFormula_depth_le G b m_pre
                        have hbal := balListDepth_le_self b.length
                        change b.length ≤ B at hsp_blen
                        omega
                      have hl_bags : ∀ q s, l.subtreeAt q = some s → s.bag.length ≤ B :=
                        fun q s hqs => hsp_bags (false :: q) s hqs
                      have hr_bags : ∀ q s, r.subtreeAt q = some s → s.bag.length ≤ B :=
                        fun q s hqs => hsp_bags (true :: q) s hqs
                      have hl_blen : l.bag.length ≤ B := hl_bags [] l (subtreeAt_nil l)
                      have hr_blen : r.bag.length ≤ B := hr_bags [] r (subtreeAt_nil r)
                      cases hd : d with
                      | false =>
                          dsimp only
                          have hcd_eq : c_d = l := by
                            rw [show (d₀ :: ds₀).getD (findPathSplitAux sub (d₀ :: ds₀) 0 (W / 2)) false =
                              d from rfl, hd] at hcd
                            dsimp only [BinBagTree.subtreeAt] at hcd
                            rw [subtreeAt_nil] at hcd
                            exact (Option.some.inj hcd).symm
                          have hl_sh : sh.size ≤ l.size :=
                            (subtreeAt_size_le l p_suf sh (hcd_eq ▸ hsh_suf)).1
                          have hsp_sz : (BinBagTree.binary b l r).size = 1 + l.size + r.size := rfl
                          have hr_pos : 1 ≤ r.size := r.one_le_size
                          have hW2 : 2 ≤ W := by omega
                          have hr_ltW : r.size < holeWeight sub (d₀ :: ds₀) := by
                            change r.size < W; omega
                          have hr_leW1 : r.size ≤ W - 1 := by omega
                          rw [dite_eq_left hr_ltW]
                          have hih_r : ∀ m_r, (if compatBool b m_pre r.bag m_r then compile0 G r m_r
                              else .const false).depth ≤ 2 * C * Nat.log2 (W - 1) + C := by
                            intro m_r; split_ifs
                            · have hc_d := (ih (2 * r.size) (by omega)).1 r m_r le_rfl hr_bags
                              have hlg : Nat.log2 r.size ≤ Nat.log2 (W - 1) := log2_mono_nat hr_leW1
                              have : 2 * C * Nat.log2 r.size ≤ 2 * C * Nat.log2 (W - 1) :=
                                Nat.mul_le_mul_left (2 * C) hlg
                              omega
                            · simp [BoolFormula.depth]
                          have hm_r := maskOr_depth_le r.bag.length _ _ (fun m _ => hih_r m)
                          have hlow_d : (if p_suf = [] then
                                .const (compatBool b m_pre l.bag m_hole)
                              else if _ : holeWeight l p_suf < holeWeight sub (d₀ :: ds₀) then
                                maskOr l.bag.length fun m_l =>
                                  if compatBool b m_pre l.bag m_l then
                                    compile1 G l p_suf m_l m_hole
                                  else .const false
                              else .const false).depth ≤
                              2 * C * Nat.log2 (W / 2) + 2 * C + B + 1 := by
                            by_cases hps_nil : p_suf = []
                            · rw [ite_eq_left hps_nil]; simp [BoolFormula.depth]
                            · rw [ite_eq_right hps_nil]
                              obtain ⟨hwl_le, hwl_lt, _⟩ := hlow_bounds l hcd_eq hps_nil
                              have hwl_lt' : holeWeight l p_suf < holeWeight sub (d₀ :: ds₀) := hwl_lt
                              rw [dite_eq_left hwl_lt']
                              have hih_l : ∀ m_l, (if compatBool b m_pre l.bag m_l then
                                  compile1 G l p_suf m_l m_hole else .const false).depth ≤
                                  2 * C * Nat.log2 (W / 2) + 2 * C := by
                                intro m_l; split_ifs
                                · have hlt_M : 2 * holeWeight l p_suf + 1 < M := by omega
                                  have hl_d := (ih (2 * holeWeight l p_suf + 1) hlt_M).2
                                    l p_suf m_l m_hole le_rfl hl_bags
                                  split_ifs at hl_d
                                  · exact hl_d.trans (Nat.zero_le _)
                                  · have hlg : Nat.log2 (holeWeight l p_suf) ≤ Nat.log2 (W / 2) :=
                                      log2_mono_nat hwl_le
                                    have : 2 * C * Nat.log2 (holeWeight l p_suf) ≤
                                        2 * C * Nat.log2 (W / 2) := Nat.mul_le_mul_left (2 * C) hlg
                                    omega
                                · simp [BoolFormula.depth]
                              have hm_l := maskOr_depth_le l.bag.length _ _ (fun m _ => hih_l m)
                              omega
                          have hba := balAndList_depth_three_le (bagCheckFormula G b m_pre)
                            (maskOr r.bag.length fun m_r =>
                              if compatBool b m_pre r.bag m_r then compile0 G r m_r
                              else .const false)
                            (if p_suf = [] then .const (compatBool b m_pre l.bag m_hole)
                             else if _ : holeWeight l p_suf < holeWeight sub (d₀ :: ds₀) then
                               maskOr l.bag.length fun m_l =>
                                 if compatBool b m_pre l.bag m_l then compile1 G l p_suf m_l m_hole
                                 else .const false
                             else .const false)
                          rw [ite_eq_right (by omega : W ≠ 1)]
                          omega
                      | true =>
                          dsimp only
                          have hcd_eq : c_d = r := by
                            rw [show (d₀ :: ds₀).getD (findPathSplitAux sub (d₀ :: ds₀) 0 (W / 2)) false =
                              d from rfl, hd] at hcd
                            dsimp only [BinBagTree.subtreeAt] at hcd
                            rw [subtreeAt_nil] at hcd
                            exact (Option.some.inj hcd).symm
                          have hr_sh : sh.size ≤ r.size :=
                            (subtreeAt_size_le r p_suf sh (hcd_eq ▸ hsh_suf)).1
                          have hsp_sz : (BinBagTree.binary b l r).size = 1 + l.size + r.size := rfl
                          have hl_pos : 1 ≤ l.size := l.one_le_size
                          have hW2 : 2 ≤ W := by omega
                          have hl_ltW : l.size < holeWeight sub (d₀ :: ds₀) := by
                            change l.size < W; omega
                          have hl_leW1 : l.size ≤ W - 1 := by omega
                          rw [dite_eq_left hl_ltW]
                          have hih_l : ∀ m_l, (if compatBool b m_pre l.bag m_l then compile0 G l m_l
                              else .const false).depth ≤ 2 * C * Nat.log2 (W - 1) + C := by
                            intro m_l; split_ifs
                            · have hc_d := (ih (2 * l.size) (by omega)).1 l m_l le_rfl hl_bags
                              have hlg : Nat.log2 l.size ≤ Nat.log2 (W - 1) := log2_mono_nat hl_leW1
                              have : 2 * C * Nat.log2 l.size ≤ 2 * C * Nat.log2 (W - 1) :=
                                Nat.mul_le_mul_left (2 * C) hlg
                              omega
                            · simp [BoolFormula.depth]
                          have hm_l := maskOr_depth_le l.bag.length _ _ (fun m _ => hih_l m)
                          have hlow_d : (if p_suf = [] then
                                .const (compatBool b m_pre r.bag m_hole)
                              else if _ : holeWeight r p_suf < holeWeight sub (d₀ :: ds₀) then
                                maskOr r.bag.length fun m_r =>
                                  if compatBool b m_pre r.bag m_r then
                                    compile1 G r p_suf m_r m_hole
                                  else .const false
                              else .const false).depth ≤
                              2 * C * Nat.log2 (W / 2) + 2 * C + B + 1 := by
                            by_cases hps_nil : p_suf = []
                            · rw [ite_eq_left hps_nil]; simp [BoolFormula.depth]
                            · rw [ite_eq_right hps_nil]
                              obtain ⟨hwr_le, hwr_lt, _⟩ := hlow_bounds r hcd_eq hps_nil
                              have hwr_lt' : holeWeight r p_suf < holeWeight sub (d₀ :: ds₀) := hwr_lt
                              rw [dite_eq_left hwr_lt']
                              have hih_r : ∀ m_r, (if compatBool b m_pre r.bag m_r then
                                  compile1 G r p_suf m_r m_hole else .const false).depth ≤
                                  2 * C * Nat.log2 (W / 2) + 2 * C := by
                                intro m_r; split_ifs
                                · have hlt_M : 2 * holeWeight r p_suf + 1 < M := by omega
                                  have hr_d := (ih (2 * holeWeight r p_suf + 1) hlt_M).2
                                    r p_suf m_r m_hole le_rfl hr_bags
                                  split_ifs at hr_d
                                  · exact hr_d.trans (Nat.zero_le _)
                                  · have hlg : Nat.log2 (holeWeight r p_suf) ≤ Nat.log2 (W / 2) :=
                                      log2_mono_nat hwr_le
                                    have : 2 * C * Nat.log2 (holeWeight r p_suf) ≤
                                        2 * C * Nat.log2 (W / 2) := Nat.mul_le_mul_left (2 * C) hlg
                                    omega
                                · simp [BoolFormula.depth]
                              have hm_r := maskOr_depth_le r.bag.length _ _ (fun m _ => hih_r m)
                              omega
                          have hba := balAndList_depth_three_le (bagCheckFormula G b m_pre)
                            (maskOr l.bag.length fun m_l =>
                              if compatBool b m_pre l.bag m_l then compile0 G l m_l
                              else .const false)
                            (if p_suf = [] then .const (compatBool b m_pre r.bag m_hole)
                             else if _ : holeWeight r p_suf < holeWeight sub (d₀ :: ds₀) then
                               maskOr r.bag.length fun m_r =>
                                 if compatBool b m_pre r.bag m_r then compile1 G r p_suf m_r m_hole
                                 else .const false
                             else .const false)
                          rw [ite_eq_right (by omega : W ≠ 1)]
                          omega
                by_cases hj0 : j = 0
                · rw [ite_eq_left hj0]
                  have hs := hstep_depth m_top
                  dsimp only [d, p_suf] at hs
                  by_cases hW1 : W = 1
                  · rw [ite_eq_left hW1] at hs
                    refine Nat.le_trans ?_
                      (by dsimp only [C]; omega : B + 2 ≤ 2 * C * Nat.log2 W + 2 * C)
                    revert hs
                    clear hsp hcd hup_le hsplit_sum hsp_bags hsp_blen hstep_depth
                    cases sp <;> cases (d₀ :: ds₀).getD j false <;> exact id
                  · rw [ite_eq_right hW1] at hs
                    have hW2 : 2 ≤ W := by omega
                    have hdiv_pos : 0 < W / 2 := by omega
                    have hlog_half : Nat.log2 (W / 2) + 1 ≤ Nat.log2 W := by
                      rw [← Nat.log2_two_mul hdiv_pos.ne']; exact log2_mono_nat (by omega)
                    have hlog_w1 : Nat.log2 (W - 1) ≤ Nat.log2 W := log2_mono_nat (by omega)
                    have hmul_half : 2 * C * Nat.log2 (W / 2) + 2 * C ≤ 2 * C * Nat.log2 W := by
                      nlinarith
                    have hmul_w1 : 2 * C * Nat.log2 (W - 1) ≤ 2 * C * Nat.log2 W :=
                      Nat.mul_le_mul_left (2 * C) hlog_w1
                    refine Nat.le_trans ?_ (by
                      dsimp only [C] at hmul_half hmul_w1 ⊢
                      omega : max (2 * C * Nat.log2 (W / 2) + 2 * C)
                                  (2 * C * Nat.log2 (W - 1) + C) + B + 3 ≤ 2 * C * Nat.log2 W + 2 * C)
                    revert hs
                    clear hsp hcd hup_le hsplit_sum hsp_bags hsp_blen hstep_depth
                    cases sp <;> cases (d₀ :: ds₀).getD j false <;> exact id
                · rw [ite_eq_right hj0]
                  have hp_pre_ne : p_pre ≠ [] := by
                    intro hpn
                    have hlen : p_pre.length = j := List.length_take_of_le (Nat.le_of_lt hj_lt)
                    rw [hpn, List.length_nil] at hlen
                    exact hj0 hlen.symm
                  have hw_up_eq : holeWeight sub p_pre = sub.size - sp.size := holeWeight_eq_sub hsp
                  have hsp_lt : sp.size < sub.size := (subtreeAt_size_le sub p_pre sp hsp).2 hp_pre_ne
                  have hW2 : 2 ≤ W := by
                    have := (subtreeAt_size_le sp [d] c_d hcd).2 (List.cons_ne_nil _ _)
                    have := (subtreeAt_size_le c_d p_suf sh hsh_suf).1
                    omega
                  have hw_up_lt : holeWeight sub p_pre < holeWeight sub (d₀ :: ds₀) := by
                    change holeWeight sub p_pre < W; omega
                  rw [dite_eq_left hw_up_lt]
                  have hdiv_pos : 0 < W / 2 := by omega
                  have hlog_half : Nat.log2 (W / 2) + 1 ≤ Nat.log2 W := by
                    rw [← Nat.log2_two_mul hdiv_pos.ne']; exact log2_mono_nat (by omega)
                  have hlog_w1 : Nat.log2 (W - 1) ≤ Nat.log2 W := log2_mono_nat (by omega)
                  let stepMidFn (sp' : BinBagTree G.gates.length) (d' : Bool) (p_suf' : List Bool)
                      (m_pre : Nat) : BoolFormula n :=
                    match sp' with
                    | .leaf _ => .const false
                    | .unary b c =>
                        match d' with
                        | true => .const false
                        | false =>
                            if p_suf' = [] then
                              balAndList [bagCheckFormula G b m_pre,
                                .const (compatBool b m_pre c.bag m_hole)]
                            else if _ : holeWeight c p_suf' < holeWeight sub (d₀ :: ds₀) then
                              balAndList [bagCheckFormula G b m_pre,
                                maskOr c.bag.length fun m_c =>
                                  if compatBool b m_pre c.bag m_c then
                                    compile1 G c p_suf' m_c m_hole
                                  else .const false]
                            else .const false
                    | .binary b l r =>
                        match d' with
                        | false =>
                            if _ : r.size < holeWeight sub (d₀ :: ds₀) then
                              balAndList [bagCheckFormula G b m_pre,
                                maskOr r.bag.length (fun m_r =>
                                  if compatBool b m_pre r.bag m_r then compile0 G r m_r
                                  else .const false),
                                if p_suf' = [] then .const (compatBool b m_pre l.bag m_hole)
                                else if _ : holeWeight l p_suf' < holeWeight sub (d₀ :: ds₀) then
                                  maskOr l.bag.length fun m_l =>
                                    if compatBool b m_pre l.bag m_l then
                                      compile1 G l p_suf' m_l m_hole
                                    else .const false
                                else .const false]
                            else .const false
                        | true =>
                            if _ : l.size < holeWeight sub (d₀ :: ds₀) then
                              balAndList [bagCheckFormula G b m_pre,
                                maskOr l.bag.length (fun m_l =>
                                  if compatBool b m_pre l.bag m_l then compile0 G l m_l
                                  else .const false),
                                if p_suf' = [] then .const (compatBool b m_pre r.bag m_hole)
                                else if _ : holeWeight r p_suf' < holeWeight sub (d₀ :: ds₀) then
                                  maskOr r.bag.length fun m_r =>
                                    if compatBool b m_pre r.bag m_r then
                                      compile1 G r p_suf' m_r m_hole
                                    else .const false
                                else .const false]
                            else .const false
                  have hc_bound : ∀ m_pre,
                      (balAndList [compile1 G sub p_pre m_top m_pre,
                        stepMidFn sp d p_suf m_pre]).depth ≤
                        max (2 * C * Nat.log2 (W / 2) + 2 * C)
                            (2 * C * Nat.log2 (W - 1) + C) + B + 4 := by
                    intro m_pre
                    have hlt_M : 2 * holeWeight sub p_pre + 1 < M := by omega
                    have hup_d := (ih (2 * holeWeight sub p_pre + 1) hlt_M).2
                      sub p_pre m_top m_pre le_rfl hbag
                    have hup_d' : (compile1 G sub p_pre m_top m_pre).depth ≤
                        2 * C * Nat.log2 (W / 2) + 2 * C := by
                      split_ifs at hup_d
                      · exact hup_d.trans (Nat.zero_le _)
                      · have hlg : Nat.log2 (holeWeight sub p_pre) ≤ Nat.log2 (W / 2) :=
                          log2_mono_nat (by omega)
                        have : 2 * C * Nat.log2 (holeWeight sub p_pre) ≤
                            2 * C * Nat.log2 (W / 2) := Nat.mul_le_mul_left (2 * C) hlg
                        omega
                    have hs := hstep_depth m_pre
                    rw [ite_eq_right (by omega : W ≠ 1)] at hs
                    have hs' : (stepMidFn sp d p_suf m_pre).depth ≤
                        max (2 * C * Nat.log2 (W / 2) + 2 * C)
                            (2 * C * Nat.log2 (W - 1) + C) + B + 3 := by
                      revert hs
                      clear hsp hcd hup_le hsplit_sum hsp_bags hsp_blen hstep_depth
                        hw_up_eq hsp_lt hlt_M hup_d hup_d'
                      dsimp only [stepMidFn]
                      cases sp <;> cases d <;> exact id
                    have hba := balAndList_depth_two_le (compile1 G sub p_pre m_top m_pre)
                      (stepMidFn sp d p_suf m_pre)
                    dsimp only [C] at hup_d' hs' hba ⊢
                    omega
                  have hm := maskOr_depth_le sp.bag.length _ _ (fun m _ => hc_bound m)
                  dsimp only [stepMidFn, p_pre, d, p_suf] at hm
                  have h1 : 2 * C * Nat.log2 (W / 2) + 2 * C ≤ 2 * C * Nat.log2 W := by nlinarith
                  have h2 : 2 * C * Nat.log2 (W - 1) ≤ 2 * C * Nat.log2 W :=
                    Nat.mul_le_mul_left (2 * C) hlog_w1
                  have hmax_le :
                      max (2 * C * Nat.log2 (W / 2) + 2 * C)
                          (2 * C * Nat.log2 (W - 1) + C) + B + 4 + sp.bag.length + 1 ≤
                        2 * C * Nat.log2 W + 2 * C := by
                    dsimp only [C] at h1 h2 ⊢
                    omega
                  change _ ≤ 2 * C * Nat.log2 W + 2 * C
                  exact hm.trans hmax_le


end PNP.BoundedTreewidthCircuitBalancingCore
