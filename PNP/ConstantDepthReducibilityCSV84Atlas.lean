/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.CSV84CompleteAC0HierarchyTheorem
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.SecondOrderBoundedArithCarrySave
import PNP.Depth3TC0AndPRFFrontier
import PNP.AC0ReducibleTFNPCore

/-!
# Constant-Depth Reducibility Atlas (Chandra, Stockmeyer, & Vishkin 1984)

This atlas unifies the three core modules of the Chandra–Stockmeyer–Vishkin (1984) constant-depth
reducibility development (`CSV84AC0ReducibilityCore`, `CSV84CarrySaveMajorityEquivCore`, and
`CSV84CompleteAC0HierarchyTheorem`) and connects them directly to five circuit-complexity, bounded-
arithmetic, and total-search modules in `PNP`:

1. `PNP.AC0ParityLowerBound` & `PNP.ThresholdAndNaturalProofsFrontier`:
   - `csv84_inAC0_implies_inAC0_3`: Every single-bit Boolean family in `InAC0` compiles via
     `compileToAC0Circuit` into `ThresholdAndNaturalProofsFrontier.InAC0_3`.
   - `compileMajToTC0Circuit`, `compileMajToTC0Circuit_spec`, and `csv84_ac0Maj_implies_inTC0`:
     Every single-bit Boolean family `AC⁰`-reducible to `MAJ` compiles structurally into a
     well-formed `TC0Circuit` of weight bound `maxAbsWeight ≤ 1`, placing `AC⁰(MAJ) ⊆ InTC0`
     (including `MAJ`, `PARITY`, `MOD_p`, and every output bit of `TH`, `EXACT`, `SORT`, `COUNT`,
     `ITER_ADD`, and `MULT`).
   - `csv84_bridges_parity_tc0_ac0_separation`: Connects the three-level hierarchy
     `AC⁰ ⊊ AC⁰(PARITY) ⊊ AC⁰(MAJ) ⊆ TC⁰` to `parity_not_in_AC0` and
     `parity_separates_TC0_from_AC0_3`.
2. `PNP.SecondOrderBoundedArithCarrySave`:
   - `csv84_carry_save_bridges_second_order_arith`: Pairs the non-uniform constant-depth 3-to-2
     carry-save reduction (`csa3to2_sum_invariant`, `csv84_iterAdd_equiv_count`,
     `csv84_mult_equiv_maj`) with the proof-theoretic second-order bounded-arithmetic carry-save
     embedding (`vnc1_derives_numOnes` and `vtc0_to_vnc1`), contrasting the constant-depth
     circuit collapse of iterated addition and multiplication into `TC⁰` with the `VTC⁰ ↪ VNC¹`
     proof-theoretic reduction via balanced carry-save trees.
3. `PNP.Depth3TC0AndPRFFrontier`:
   - `csv84_bridges_depth3_tc0_frontier`: Links CSV84's `TC⁰`-completeness web and the structural
     `AC⁰(MAJ) ⊆ TC⁰` compilation to the sharp depth-3 `TC⁰` lower-bound and Razborov–Rudich
     natural-proofs barrier (`g10_chokepoint2b_depth3_tc0_barrier_and_evasion`), illustrating where
     constant-depth separation techniques halt.
4. `PNP.AC0ReducibleTFNPCore`:
   - `csv84_bridges_ac0_tfnp_reductions`: Juxtaposes CSV84's constant-depth decision/function
     reducibility (`AC0Reduces`, `AC0Equiv`) with total-search (`TFNP`) `AC⁰` many-one
     reducibility (`iter_reduces_to_sod`, `sod_reduces_to_localSearch`, `iter_reduces_to_eol`).

## Reduction Depth and Size Summary

The constructive constant-depth reductions formalized across the companion modules achieve the
following explicit depth and polynomial size bounds (all non-uniform, unbounded fan-in):

- `ADD_2 ∈ AC⁰` (`csv84_binary_addition_in_ac0`): depth `≤ 5`, size `O(n²)` via explicit
  carry-lookahead (`g_i = a_i ∧ b_i`, `p_i = a_i ∨ b_i`) and `xor3`.
- Symmetric functions & `PARITY ≤_{AC⁰} MAJ` (`csv84_symmetric_reduces_to_maj`,
  `csv84_parity_reduces_to_maj`, `csv84_modP_reduces_to_maj`): depth `≤ 3`, size `O(n²)`.
- `TH ≤_{AC⁰} MAJ` and `MAJ ≤_{AC⁰} TH`: depth `1`, size `O(n²)`.
- `SORT ≤_{AC⁰} TH` (depth `1`, `O(n²)`) and `TH ≤_{AC⁰} SORT` (depth `≤ 2`, `O(n²)`).
- `EXACT ≤_{AC⁰} TH` and `TH ≤_{AC⁰} EXACT`: depth `≤ 2`, size `O(n²)`.
- `COUNT ≤_{AC⁰} EXACT` (depth `≤ 2`, `O(n²)`) and `TH ≤_{AC⁰} COUNT` (depth `≤ 4`, `O(n²)` via
  lexicographic binary comparison `geConstCircuit`).
- `ITER_ADD ≤_{AC⁰} COUNT` (`csv84_iterAdd_reduces_to_count`): depth `≤ 9`, size `O(n⁶)` via
  two-stage column-`COUNT`, `O(log log n)`-bit block summation, and carry-lookahead `ADD_2`.
- `MULT ≤_{AC⁰} ITER_ADD` (`csv84_mult_reduces_to_iterAdd`): depth `≤ 2`, size `O(n²)`.
- `COUNT ≤_{AC⁰} MULT` (`csv84_count_reduces_to_mult`): depth `1`, size `O(n²)` via CSV84
  bit-packing (`csv84_bitpacking_extract`).

## Related Work and Scope Caveats

- **Related work:** Carry-save 3-to-2 addition has also been mechanized independently in
  `cslib-frontier`'s `CarrySave.lean` and in `PNP.SecondOrderBoundedArithCarrySave` (for balanced
  4-to-2 trees in `VNC¹`); the present development builds a self-contained constant-depth
  oracle-circuit reducibility framework tailored to Chandra–Stockmeyer–Vishkin (1984).
- **Non-uniformity:** `AC0Reduces`, `InAC0`, `InAC0_3`, and `InTC0` are non-uniform circuit
  classes. Establishing `DLOGTIME`-uniformity of the reductions is out of scope here.
- **Integer division:** Integer division `DIV ≡_{AC⁰} MULT` (Beame–Cook–Hoover 1986;
  Chiu–Davida–Litow 2001; Hesse–Allender–Barrington 2002) is out of scope here; this atlas covers
  the Chandra–Stockmeyer–Vishkin (1984) equivalence web `MAJ ≡ TH ≡ EXACT ≡ SORT ≡ COUNT ≡
  ITER_ADD ≡ MULT` and strict three-level separation `AC⁰ ⊊ AC⁰(PARITY) ⊊ AC⁰(MAJ) = TC⁰`.

## References

- A. K. Chandra, L. Stockmeyer, and U. Vishkin, "Constant Depth Reducibility", *SIAM J. Comput.*
  13(2):423–439, 1984, `doi:10.1137/0213028` (preliminary *FOCS* 1982, `doi:10.1109/sfcs.1982.3`).
- M. Furst, J. B. Saxe, and M. Sipser, "Parity, Circuits, and the Polynomial-Time Hierarchy",
  *Math. Systems Theory* 17(1):13–27, 1984.
- A. A. Razborov, "Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition", *Math. Notes* 41(4):333–338, 1987.
- R. Smolensky, "Algebraic methods in the theory of lower bounds for Boolean circuit complexity",
  *STOC* 1987, pp. 77–82.
-/

namespace PNP.ConstantDepthReducibilityCSV84Atlas

open PNP.CSV84AC0ReducibilityCore
open PNP.CSV84CarrySaveMajorityEquivCore
open PNP.CSV84CompleteAC0HierarchyTheorem
open PNP.AC0ParityLowerBound
open PNP.ConstructiveKarpLipton
open PNP.NaturalProofsBarrier
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.Depth3TC0AndPRFFrontier
open PNP.KNTSecondOrder

/-! ## Section 1: Word-Language Embedding and Structural `AC⁰(MAJ) ⊆ TC⁰` Compilation -/

/-- Extracts the single-bit word language determined by a `BoolFnFamily` whose output length is
`1` at every input size `n`. -/
def singleBitWordLang (f : BoolFnFamily) (hf : ∀ n, f.outLen n = 1) (x : PNP.OracleCircuit.Word) :
    Bool :=
  f.eval x.length (fun i => PNP.OracleCircuit.lookup x i.val) ⟨0, by rw [hf]; exact Nat.zero_lt_one⟩

/-- Every single-bit Boolean family in `InAC0` compiles via `compileToAC0Circuit` into a
constant-depth polynomial-size `AC0Circuit` family witnessing
`ThresholdAndNaturalProofsFrontier.InAC0_3`. -/
theorem csv84_inAC0_implies_inAC0_3 (f : BoolFnFamily) (hf : ∀ n, f.outLen n = 1) (h : InAC0 f) :
    InAC0_3 (singleBitWordLang f hf) := by
  obtain ⟨d, A, k, C, hd, hsz, hev⟩ := h
  let bit0 (n : Nat) : Fin (f.outLen n) := ⟨0, by rw [hf]; exact Nat.zero_lt_one⟩
  refine ⟨d, A, k, fun n => compileToAC0Circuit (C n (bit0 n)), ?_, ?_, ?_, ?_, ?_⟩
  · intro n; exact (compileToAC0Circuit_spec (C n (bit0 n))).1
  · intro n; exact (compileToAC0Circuit_spec (C n (bit0 n))).2.1
  · intro n
    exact Nat.le_trans (compileToAC0Circuit_spec (C n (bit0 n))).2.2.1 (hd n (bit0 n))
  · intro n
    exact Nat.le_trans (compileToAC0Circuit_spec (C n (bit0 n))).2.2.2.1 (hsz n (bit0 n))
  · intro n x hx
    have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    rw [(compileToAC0Circuit_spec (C n (bit0 n))).2.2.2.2 x, hev n (bit0 n)]
    subst hlen
    rfl

private theorem tc0EvalGates_length_eq (x : PNP.OracleCircuit.Word) (gs : List TC0GateOp)
    (prev : List Bool) :
    (tc0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [tc0EvalGates]
  | cons g gs ih =>
      simp only [tc0EvalGates, List.foldl_cons, List.length_cons]
      have h := ih (prev ++ [g.eval x prev])
      simp only [tc0EvalGates, List.length_append, List.length_singleton] at h
      omega

private theorem tc0EvalGates_append_eq (x : PNP.OracleCircuit.Word) (gs₁ gs₂ : List TC0GateOp)
    (prev : List Bool) :
    tc0EvalGates x (gs₁ ++ gs₂) prev = tc0EvalGates x gs₂ (tc0EvalGates x gs₁ prev) :=
  List.foldl_append

private theorem tc0EvalGates_lookup_lt (x : PNP.OracleCircuit.Word) (gs : List TC0GateOp)
    (prev : List Bool) (i : Nat) (hi : i < prev.length) :
    PNP.OracleCircuit.lookup (tc0EvalGates x gs prev) i = PNP.OracleCircuit.lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [tc0EvalGates, List.foldl_cons]
      have hlen : i < (prev ++ [g.eval x prev]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hih := ih (prev ++ [g.eval x prev]) hlen
      simp only [tc0EvalGates] at hih
      rw [hih]
      simp [PNP.OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem tc0EvalGates_lookup_last (x : PNP.OracleCircuit.Word) (g : TC0GateOp)
    (prev : List Bool) :
    PNP.OracleCircuit.lookup (tc0EvalGates x [g] prev) prev.length = g.eval x prev := by
  simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil, PNP.OracleCircuit.lookup]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private def tc0DepthsFrom (prevD : List Nat) (gs : List TC0GateOp) : List Nat :=
  gs.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) prevD

private theorem tc0DepthsFrom_length (prevD : List Nat) (gs : List TC0GateOp) :
    (tc0DepthsFrom prevD gs).length = prevD.length + gs.length := by
  induction gs generalizing prevD with
  | nil => simp [tc0DepthsFrom]
  | cons g gs ih =>
      simp only [tc0DepthsFrom, List.foldl_cons, List.length_cons]
      have h := ih (prevD ++ [tc0GateDepth prevD g])
      simp only [tc0DepthsFrom, List.length_append, List.length_singleton] at h
      omega

private theorem tc0DepthsFrom_append (prevD : List Nat) (gs₁ gs₂ : List TC0GateOp) :
    tc0DepthsFrom prevD (gs₁ ++ gs₂) = tc0DepthsFrom (tc0DepthsFrom prevD gs₁) gs₂ :=
  List.foldl_append

private theorem tc0DepthsFrom_getD_lt (prevD : List Nat) (gs : List TC0GateOp) (i : Nat)
    (hi : i < prevD.length) :
    (tc0DepthsFrom prevD gs).getD i 0 = prevD.getD i 0 := by
  induction gs generalizing prevD with
  | nil => rfl
  | cons g gs ih =>
      simp only [tc0DepthsFrom, List.foldl_cons]
      have hlen : i < (prevD ++ [tc0GateDepth prevD g]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hih := ih (prevD ++ [tc0GateDepth prevD g]) hlen
      simp only [tc0DepthsFrom] at hih
      rw [hih]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem tc0DepthsFrom_getD_last (prevD : List Nat) (g : TC0GateOp) :
    (tc0DepthsFrom prevD [g]).getD prevD.length 0 = tc0GateDepth prevD g := by
  simp only [tc0DepthsFrom, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem foldl_max_le_nat {α : Type} (l : List α) (f : α → Nat) (init d : Nat)
    (hi : init ≤ d) (hl : ∀ a ∈ l, f a ≤ d) :
    l.foldl (fun acc a => max acc (f a)) init ≤ d := by
  induction l generalizing init with
  | nil => exact hi
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        (fun b hb => hl b (List.mem_cons_of_mem _ hb))

private theorem ltfWireSum_ones (prev : List Bool) (outs : List Nat) :
    ltfWireSum prev outs (List.replicate outs.length 1) =
      ((outs.countP (PNP.OracleCircuit.lookup prev) : Nat) : Int) := by
  induction outs with
  | nil => rfl
  | cons s ss ih =>
      simp only [ltfWireSum, List.length_cons, List.replicate_succ, List.zip_cons_cons,
        List.countP_cons]
      have hcons : ((s, (1 : Int)) :: ss.zip (List.replicate ss.length 1)) =
          [(s, (1 : Int))] ++ ss.zip (List.replicate ss.length 1) := rfl
      rw [hcons, intSum_append]
      have htail : intSum (ss.zip (List.replicate ss.length 1))
          (fun pr => if PNP.OracleCircuit.lookup prev pr.1 then pr.2 else 0) =
          ((ss.countP (PNP.OracleCircuit.lookup prev) : Nat) : Int) := ih
      rw [htail]
      have hhead : intSum [(s, (1 : Int))]
          (fun pr => if PNP.OracleCircuit.lookup prev pr.1 then pr.2 else 0) =
          (if PNP.OracleCircuit.lookup prev s then (1 : Int) else 0) := by
        simp [intSum]
      rw [hhead]
      cases PNP.OracleCircuit.lookup prev s
      · simp
      · simp; omega

private theorem countP_eq_length_iff_all {α : Type} (l : List α) (p : α → Bool) :
    l.length ≤ l.countP p ↔ l.all p = true := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have hle : as.countP p ≤ as.length := List.countP_le_length
      simp only [List.length_cons, List.countP_cons, List.all_cons, Bool.and_eq_true]
      cases p a
      · simp; omega
      · simp only [↓reduceIte, true_and]
        exact ⟨fun h => ih.mp (by omega), fun h => by have := ih.mpr h; omega⟩

private theorem one_le_countP_iff_any {α : Type} (l : List α) (p : α → Bool) :
    1 ≤ l.countP p ↔ l.any p = true := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.countP_cons, List.any_cons, Bool.or_eq_true]
      cases p a
      · simp [ih]
      · simp

private theorem countP_map_lookup_eq_hammingWeight {α : Type} (l : List α) (f : α → Bool) :
    hammingWeight (fun i : Fin l.length => f (l[i.val]'i.isLt)) = l.countP f := by
  rw [hammingWeight_map_list l f]
  simp [List.countP_map]

private theorem tc0_valid_append_getElem {n base k : Nat} {l l₁ l₂ : List TC0GateOp}
    (hl : l = l₁ ++ l₂) (hk : k < l.length)
    (h1 : ∀ (j : Nat) (hj : j < l₁.length), (l₁[j]'hj).valid n (base + j) = true)
    (h2 : ∀ (j : Nat) (hj : j < l₂.length),
      (l₂[j]'hj).valid n (base + l₁.length + j) = true) :
    (l[k]'hk).valid n (base + k) = true := by
  subst hl
  by_cases hlt : k < l₁.length
  · rw [List.getElem_append_left hlt]; exact h1 k hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hlt2 : k - l₁.length < l₂.length := by rw [List.length_append] at hk; omega
    have hv := h2 (k - l₁.length) hlt2
    have hidx : base + l₁.length + (k - l₁.length) = base + k := by omega
    rwa [hidx] at hv

private def tc0GateMaxAbsWeight : TC0GateOp → Nat
  | .ltf _ ws _ => ws.foldl (fun m w => max m w.natAbs) 0
  | _ => 0

private theorem tc0GateMaxAbsWeight_ones (outs : List Nat) (t : Int) :
    tc0GateMaxAbsWeight (.ltf outs (List.replicate outs.length 1) t) ≤ 1 := by
  dsimp only [tc0GateMaxAbsWeight]
  apply foldl_max_le_nat (List.replicate outs.length (1 : Int)) Int.natAbs 0 1 (Nat.zero_le 1)
  intro w hw
  have h1 := List.eq_of_mem_replicate hw
  subst h1
  exact Nat.le_refl 1

private theorem foldl_maxAbsWeight_le (gs : List TC0GateOp) (init d : Nat)
    (hi : init ≤ d) (hg : ∀ g ∈ gs, tc0GateMaxAbsWeight g ≤ d) :
    gs.foldl
      (fun acc g =>
        match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc)
      init ≤ d := by
  induction gs generalizing init with
  | nil => exact hi
  | cons g gs ih =>
      simp only [List.foldl_cons]
      have hcur : tc0GateMaxAbsWeight g ≤ d := hg g List.mem_cons_self
      have hrest : ∀ g' ∈ gs, tc0GateMaxAbsWeight g' ≤ d :=
        fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
      cases g with
      | const _ | input _ | neg _ | maj _ => exact ih init hi hrest
      | ltf _ ws _ =>
          exact ih _ (Nat.max_le.mpr ⟨hi, hcur⟩) hrest

/-- Flattens an `AC0OracleCircuit majFamily n` into a topologically ordered list of weight-`1`
`TC0GateOp` gates starting at wire offset `base`:
- `.bigAnd` compiles to `.ltf outs (replicate |outs| 1) |outs|`,
- `.bigOr` compiles to `.ltf outs (replicate |outs| 1) 1`,
- `.oracle 0` (`majFamily`) compiles to `.ltf outs (replicate |outs| 1) ⌈|outs|/2⌉`. -/
def compileMajGatesAux {n : Nat} (base : Nat) :
    AC0OracleCircuit majFamily n → List TC0GateOp
  | .var i => [.input i.val]
  | .const b => [.const b]
  | .neg c =>
      let gs := compileMajGatesAux base c
      gs ++ [.neg (base + gs.length - 1)]
  | .bigAnd cs =>
      let (gs, outs) := compileList base cs
      gs ++ [.ltf outs (List.replicate outs.length 1) (outs.length : Int)]
  | .bigOr cs =>
      let (gs, outs) := compileList base cs
      gs ++ [.ltf outs (List.replicate outs.length 1) 1]
  | .oracle j cs =>
      if j = 0 then
        let (gs, outs) := compileList base cs
        gs ++ [.ltf outs (List.replicate outs.length 1) (((outs.length + 1) / 2 : Nat) : Int)]
      else
        [.const false]
where
  -- Compiles child circuits sequentially, returning concatenated gates and output wire indices.
  compileList (cur : Nat) : List (AC0OracleCircuit majFamily n) → List TC0GateOp × List Nat
    | [] => ([], [])
    | c :: cs =>
        let gs₁ := compileMajGatesAux cur c
        let out₁ := cur + gs₁.length - 1
        let (gs₂, outs₂) := compileList (cur + gs₁.length) cs
        (gs₁ ++ gs₂, out₁ :: outs₂)

/-- Compiles an `AC0OracleCircuit majFamily n` into a well-formed, weight-`1`
`ThresholdAndNaturalProofsFrontier.TC0Circuit` over `n` variables. -/
def compileMajToTC0Circuit {n : Nat} (c : AC0OracleCircuit majFamily n) : TC0Circuit :=
  let gs := compileMajGatesAux 0 c
  { varCount := n, gates := gs, output := gs.length - 1 }

private theorem compileMajGatesAux_inv {n : Nat} (c : AC0OracleCircuit majFamily n) :
    ∀ base : Nat,
      let gs := compileMajGatesAux base c
      1 ≤ gs.length ∧
      gs.length ≤ c.size ∧
      (∀ (k : Nat) (hk : k < gs.length), (gs[k]'hk).valid n (base + k) = true) ∧
      (∀ g ∈ gs, tc0GateMaxAbsWeight g ≤ 1) ∧
      (∀ (x : PNP.OracleCircuit.Word) (prev : List Bool), prev.length = base →
        PNP.OracleCircuit.lookup (tc0EvalGates x gs prev) (base + gs.length - 1) =
          c.eval (fun i => PNP.OracleCircuit.lookup x i.val)) ∧
      (∀ (prevD : List Nat), prevD.length = base →
        ∀ k < gs.length, (tc0DepthsFrom prevD gs).getD (base + k) 0 ≤ c.depth) := by
  -- Helper proving the invariants for `compileMajGatesAux.compileList` on any list of children.
  have hlist : ∀ (l : List (AC0OracleCircuit majFamily n)),
      (∀ a ∈ l, ∀ b,
        let gs := compileMajGatesAux b a
        1 ≤ gs.length ∧ gs.length ≤ a.size ∧
        (∀ (k : Nat) (hk : k < gs.length), (gs[k]'hk).valid n (b + k) = true) ∧
        (∀ g ∈ gs, tc0GateMaxAbsWeight g ≤ 1) ∧
        (∀ (x : PNP.OracleCircuit.Word) (prev : List Bool), prev.length = b →
          PNP.OracleCircuit.lookup (tc0EvalGates x gs prev) (b + gs.length - 1) =
            a.eval (fun i => PNP.OracleCircuit.lookup x i.val)) ∧
        (∀ (prevD : List Nat), prevD.length = b →
          ∀ k < gs.length, (tc0DepthsFrom prevD gs).getD (b + k) 0 ≤ a.depth)) →
      ∀ cur : Nat,
        let pr := compileMajGatesAux.compileList cur l
        pr.1.length ≤ AC0OracleCircuit.size.listSumSize l ∧
        pr.2.length = l.length ∧
        (∀ (k : Nat) (hk : k < pr.1.length), (pr.1[k]'hk).valid n (cur + k) = true) ∧
        (∀ g ∈ pr.1, tc0GateMaxAbsWeight g ≤ 1) ∧
        (∀ s ∈ pr.2, cur ≤ s ∧ s < cur + pr.1.length) ∧
        (∀ (x : PNP.OracleCircuit.Word) (prev : List Bool), prev.length = cur →
          pr.2.countP (PNP.OracleCircuit.lookup (tc0EvalGates x pr.1 prev)) =
            l.countP (fun a => a.eval (fun i => PNP.OracleCircuit.lookup x i.val))) ∧
        (∀ (prevD : List Nat), prevD.length = cur →
          ∀ k < pr.1.length,
            (tc0DepthsFrom prevD pr.1).getD (cur + k) 0 ≤
              AC0OracleCircuit.depth.listMaxDepth l) := by
    intro l
    induction l with
    | nil =>
        intro _ cur
        refine ⟨Nat.le_refl 0, rfl,
          fun k hk => by simp [compileMajGatesAux.compileList] at hk,
          fun g hg => by simp [compileMajGatesAux.compileList] at hg,
          fun _ h => by simp [compileMajGatesAux.compileList] at h,
          fun _ _ _ => rfl,
          fun _ _ k hk => by simp [compileMajGatesAux.compileList] at hk⟩
    | cons a as ihas =>
        intro hmem cur
        obtain ⟨hp1, hs1, hv1, hw1, he1, hd1⟩ := hmem a List.mem_cons_self cur
        set gs₁ := compileMajGatesAux cur a
        obtain ⟨hs2, hl2, hv2, hw2, ho2, he2, hd2⟩ :=
          ihas (fun b hb => hmem b (List.mem_cons_of_mem _ hb)) (cur + gs₁.length)
        set pr₂ := compileMajGatesAux.compileList (cur + gs₁.length) as
        have hpr : compileMajGatesAux.compileList cur (a :: as) =
            (gs₁ ++ pr₂.1, (cur + gs₁.length - 1) :: pr₂.2) := rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [AC0OracleCircuit.size.listSumSize]
          rw [hpr]; dsimp only; rw [List.length_append]; omega
        · rw [hpr]; dsimp only; simp [hl2]
        · intro k hk
          exact tc0_valid_append_getElem (l₁ := gs₁) (l₂ := pr₂.1) (congrArg Prod.fst hpr) hk
            hv1 hv2
        · intro g hg
          rw [hpr] at hg; dsimp only at hg
          rcases List.mem_append.mp hg with hg1 | hg2
          · exact hw1 g hg1
          · exact hw2 g hg2
        · intro s hs
          rw [hpr] at hs ⊢; dsimp only at hs ⊢
          rw [List.length_append]
          rcases List.mem_cons.mp hs with rfl | htail
          · omega
          · have := ho2 s htail; omega
        · intro x prev hprev
          rw [hpr]; dsimp only
          rw [tc0EvalGates_append_eq, List.countP_cons, List.countP_cons]
          have hlen1 : (tc0EvalGates x gs₁ prev).length = cur + gs₁.length := by
            rw [tc0EvalGates_length_eq, hprev]
          have hhead :
              PNP.OracleCircuit.lookup (tc0EvalGates x pr₂.1 (tc0EvalGates x gs₁ prev))
                (cur + gs₁.length - 1) =
              a.eval (fun i => PNP.OracleCircuit.lookup x i.val) := by
            rw [tc0EvalGates_lookup_lt _ _ _ _ (by omega), he1 x prev hprev]
          rw [hhead, he2 x (tc0EvalGates x gs₁ prev) hlen1]
        · intro prevD hprevD k hk
          rw [hpr] at hk ⊢; dsimp only at hk ⊢
          rw [tc0DepthsFrom_append]
          dsimp only [AC0OracleCircuit.depth.listMaxDepth]
          by_cases hlt : k < gs₁.length
          · have hlt1 : cur + k < (tc0DepthsFrom prevD gs₁).length := by
              rw [tc0DepthsFrom_length, hprevD]; omega
            rw [tc0DepthsFrom_getD_lt _ _ _ hlt1]
            exact Nat.le_trans (hd1 prevD hprevD k hlt) (Nat.le_max_left _ _)
          · have hlen1 : (tc0DepthsFrom prevD gs₁).length = cur + gs₁.length := by
              rw [tc0DepthsFrom_length, hprevD]
            have hlt2 : k - gs₁.length < pr₂.1.length := by
              rw [List.length_append] at hk; omega
            have hidx : cur + k = cur + gs₁.length + (k - gs₁.length) := by omega
            rw [hidx]
            exact Nat.le_trans (hd2 (tc0DepthsFrom prevD gs₁) hlen1 (k - gs₁.length) hlt2)
              (Nat.le_max_right _ _)
  induction c using AC0OracleCircuit.ind with
  | hvar i =>
      intro base
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by simp [compileMajGatesAux] at hk; omega
        subst hk0
        simp [compileMajGatesAux, TC0GateOp.valid, i.isLt]
      · intro g hg
        simp only [compileMajGatesAux, List.mem_singleton] at hg
        subst hg; exact Nat.zero_le 1
      · intro x prev hprev
        simp only [compileMajGatesAux, List.length_singleton, Nat.add_sub_cancel]
        rw [← hprev, tc0EvalGates_lookup_last]
        simp [TC0GateOp.eval]
      · intro prevD hprevD k hk
        have hk0 : k = 0 := by simp [compileMajGatesAux] at hk; omega
        subst hk0
        simp only [compileMajGatesAux, Nat.add_zero]
        rw [← hprevD, tc0DepthsFrom_getD_last]
        simp [tc0GateDepth]
  | hconst b =>
      intro base
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, ?_, ?_, ?_, ?_⟩
      · intro k hk
        have hk0 : k = 0 := by simp [compileMajGatesAux] at hk; omega
        subst hk0
        simp [compileMajGatesAux, TC0GateOp.valid]
      · intro g hg
        simp only [compileMajGatesAux, List.mem_singleton] at hg
        subst hg; exact Nat.zero_le 1
      · intro x prev hprev
        simp only [compileMajGatesAux, List.length_singleton, Nat.add_sub_cancel]
        rw [← hprev, tc0EvalGates_lookup_last]
        simp [TC0GateOp.eval]
      · intro prevD hprevD k hk
        have hk0 : k = 0 := by simp [compileMajGatesAux] at hk; omega
        subst hk0
        simp only [compileMajGatesAux, Nat.add_zero]
        rw [← hprevD, tc0DepthsFrom_getD_last]
        simp [tc0GateDepth]
  | hneg c ih =>
      intro base
      obtain ⟨hpos, hsz, hval, hw, hev, hdep⟩ := ih base
      set gs₁ := compileMajGatesAux base c
      have hcomp : compileMajGatesAux base (.neg c) = gs₁ ++ [TC0GateOp.neg (base + gs₁.length - 1)] :=
        rfl
      have hlen : (compileMajGatesAux base (.neg c)).length = gs₁.length + 1 := by
        rw [hcomp, List.length_append, List.length_singleton]
      refine ⟨by omega, by dsimp only [AC0OracleCircuit.size]; omega, ?_, ?_, ?_, ?_⟩
      · intro k hk
        exact tc0_valid_append_getElem (l₁ := gs₁)
          (l₂ := [TC0GateOp.neg (base + gs₁.length - 1)]) hcomp hk hval (fun j hj => by
            have hj0 : j = 0 := by simp at hj; omega
            subst hj0
            simp only [List.getElem_cons_zero, TC0GateOp.valid, decide_eq_true_eq]
            omega)
      · intro g hg
        rw [hcomp] at hg
        rcases List.mem_append.mp hg with hg1 | hg2
        · exact hw g hg1
        · simp only [List.mem_singleton] at hg2; subst hg2; exact Nat.zero_le 1
      · intro x prev hprev
        have hlen_sub : base + (compileMajGatesAux base (.neg c)).length - 1 = base + gs₁.length := by
          omega
        rw [hlen_sub, hcomp, tc0EvalGates_append_eq]
        have hlen1 : (tc0EvalGates x gs₁ prev).length = base + gs₁.length := by
          rw [tc0EvalGates_length_eq, hprev]
        have hlast := tc0EvalGates_lookup_last x (TC0GateOp.neg (base + gs₁.length - 1))
          (tc0EvalGates x gs₁ prev)
        rw [hlen1] at hlast
        rw [hlast]
        dsimp only [TC0GateOp.eval]
        rw [hev x prev hprev, AC0OracleCircuit.eval_neg]
      · intro prevD hprevD k hk
        rw [hcomp, tc0DepthsFrom_append]
        by_cases hlt : k < gs₁.length
        · have hlt1 : base + k < (tc0DepthsFrom prevD gs₁).length := by
            rw [tc0DepthsFrom_length, hprevD]; omega
          rw [tc0DepthsFrom_getD_lt _ _ _ hlt1]
          exact hdep prevD hprevD k hlt
        · have hkeq : k = gs₁.length := by omega
          subst hkeq
          have hlen1 : (tc0DepthsFrom prevD gs₁).length = base + gs₁.length := by
            rw [tc0DepthsFrom_length, hprevD]
          have hlast := tc0DepthsFrom_getD_last (tc0DepthsFrom prevD gs₁)
            (TC0GateOp.neg (base + gs₁.length - 1))
          rw [hlen1] at hlast
          rw [hlast]
          dsimp only [tc0GateDepth, AC0OracleCircuit.depth]
          have hidx : base + gs₁.length - 1 = base + (gs₁.length - 1) := by omega
          rw [hidx]
          exact hdep prevD hprevD (gs₁.length - 1) (by omega)
  | hand cs ih =>
      intro base
      obtain ⟨hsz, hlen_out, hval, hw, houts, hcnt, hdep⟩ := hlist cs ih base
      set pr := compileMajGatesAux.compileList base cs
      set topG : TC0GateOp := .ltf pr.2 (List.replicate pr.2.length 1) (pr.2.length : Int)
      have hcomp : compileMajGatesAux base (.bigAnd cs) = pr.1 ++ [topG] := rfl
      refine ⟨by rw [hcomp, List.length_append, List.length_singleton]; omega,
        by rw [hcomp, List.length_append, List.length_singleton]; dsimp only [AC0OracleCircuit.size]; omega,
        ?_, ?_, ?_, ?_⟩
      · intro k hk
        exact tc0_valid_append_getElem (l₁ := pr.1) (l₂ := [topG]) hcomp hk hval (fun j hj => by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simp only [List.getElem_cons_zero, topG, TC0GateOp.valid, List.length_replicate,
            decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq, Nat.add_zero]
          intro s hs; exact (houts s hs).2)
      · intro g hg
        rw [hcomp] at hg
        rcases List.mem_append.mp hg with hg1 | hg2
        · exact hw g hg1
        · simp only [List.mem_singleton] at hg2; subst hg2
          exact tc0GateMaxAbsWeight_ones pr.2 (pr.2.length : Int)
      · intro x prev hprev
        have hidx : base + (compileMajGatesAux base (.bigAnd cs)).length - 1 = base + pr.1.length := by
          rw [hcomp, List.length_append, List.length_singleton]; omega
        rw [hidx, hcomp, tc0EvalGates_append_eq]
        have hlen1 : (tc0EvalGates x pr.1 prev).length = base + pr.1.length := by
          rw [tc0EvalGates_length_eq, hprev]
        have hlast := tc0EvalGates_lookup_last x topG (tc0EvalGates x pr.1 prev)
        rw [hlen1] at hlast
        rw [hlast]
        dsimp only [topG, TC0GateOp.eval]
        rw [ltfWireSum_ones, hcnt x prev hprev, hlen_out, AC0OracleCircuit.eval_bigAnd]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, Int.ofNat_le, countP_eq_length_iff_all]
      · intro prevD hprevD k hk
        rw [hcomp] at hk ⊢
        rw [tc0DepthsFrom_append]
        dsimp only [AC0OracleCircuit.depth]
        by_cases hlt : k < pr.1.length
        · have hlt1 : base + k < (tc0DepthsFrom prevD pr.1).length := by
            rw [tc0DepthsFrom_length, hprevD]; omega
          rw [tc0DepthsFrom_getD_lt _ _ _ hlt1]
          exact Nat.le_trans (hdep prevD hprevD k hlt) (Nat.le_add_left _ 1)
        · have hkeq : k = pr.1.length := by
            rw [List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          have hlen1 : (tc0DepthsFrom prevD pr.1).length = base + pr.1.length := by
            rw [tc0DepthsFrom_length, hprevD]
          have hlast := tc0DepthsFrom_getD_last (tc0DepthsFrom prevD pr.1) topG
          rw [hlen1] at hlast
          rw [hlast]
          dsimp only [topG, tc0GateDepth]
          have hfold := foldl_max_le_nat pr.2 (fun s => (tc0DepthsFrom prevD pr.1).getD s 0) 0
            (AC0OracleCircuit.depth.listMaxDepth cs) (Nat.zero_le _) (fun s hs => by
              have hsb := houts s hs
              have hidx : s = base + (s - base) := by omega
              rw [hidx]
              exact hdep prevD hprevD (s - base) (by omega))
          omega
  | hor cs ih =>
      intro base
      obtain ⟨hsz, _, hval, hw, houts, hcnt, hdep⟩ := hlist cs ih base
      set pr := compileMajGatesAux.compileList base cs
      set topG : TC0GateOp := .ltf pr.2 (List.replicate pr.2.length 1) 1
      have hcomp : compileMajGatesAux base (.bigOr cs) = pr.1 ++ [topG] := rfl
      refine ⟨by rw [hcomp, List.length_append, List.length_singleton]; omega,
        by rw [hcomp, List.length_append, List.length_singleton]; dsimp only [AC0OracleCircuit.size]; omega,
        ?_, ?_, ?_, ?_⟩
      · intro k hk
        exact tc0_valid_append_getElem (l₁ := pr.1) (l₂ := [topG]) hcomp hk hval (fun j hj => by
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simp only [List.getElem_cons_zero, topG, TC0GateOp.valid, List.length_replicate,
            decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq, Nat.add_zero]
          intro s hs; exact (houts s hs).2)
      · intro g hg
        rw [hcomp] at hg
        rcases List.mem_append.mp hg with hg1 | hg2
        · exact hw g hg1
        · simp only [List.mem_singleton] at hg2; subst hg2
          exact tc0GateMaxAbsWeight_ones pr.2 1
      · intro x prev hprev
        have hidx : base + (compileMajGatesAux base (.bigOr cs)).length - 1 = base + pr.1.length := by
          rw [hcomp, List.length_append, List.length_singleton]; omega
        rw [hidx, hcomp, tc0EvalGates_append_eq]
        have hlen1 : (tc0EvalGates x pr.1 prev).length = base + pr.1.length := by
          rw [tc0EvalGates_length_eq, hprev]
        have hlast := tc0EvalGates_lookup_last x topG (tc0EvalGates x pr.1 prev)
        rw [hlen1] at hlast
        rw [hlast]
        dsimp only [topG, TC0GateOp.eval]
        rw [ltfWireSum_ones, hcnt x prev hprev, AC0OracleCircuit.eval_bigOr]
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, show (1 : Int) = ((1 : Nat) : Int) from rfl, Int.ofNat_le,
          one_le_countP_iff_any]
      · intro prevD hprevD k hk
        rw [hcomp] at hk ⊢
        rw [tc0DepthsFrom_append]
        dsimp only [AC0OracleCircuit.depth]
        by_cases hlt : k < pr.1.length
        · have hlt1 : base + k < (tc0DepthsFrom prevD pr.1).length := by
            rw [tc0DepthsFrom_length, hprevD]; omega
          rw [tc0DepthsFrom_getD_lt _ _ _ hlt1]
          exact Nat.le_trans (hdep prevD hprevD k hlt) (Nat.le_add_left _ 1)
        · have hkeq : k = pr.1.length := by
            rw [List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          have hlen1 : (tc0DepthsFrom prevD pr.1).length = base + pr.1.length := by
            rw [tc0DepthsFrom_length, hprevD]
          have hlast := tc0DepthsFrom_getD_last (tc0DepthsFrom prevD pr.1) topG
          rw [hlen1] at hlast
          rw [hlast]
          dsimp only [topG, tc0GateDepth]
          have hfold := foldl_max_le_nat pr.2 (fun s => (tc0DepthsFrom prevD pr.1).getD s 0) 0
            (AC0OracleCircuit.depth.listMaxDepth cs) (Nat.zero_le _) (fun s hs => by
              have hsb := houts s hs
              have hidx : s = base + (s - base) := by omega
              rw [hidx]
              exact hdep prevD hprevD (s - base) (by omega))
          omega
  | horacle j cs ih =>
      intro base
      by_cases hj : j = 0
      · subst hj
        obtain ⟨hsz, hlen_out, hval, hw, houts, hcnt, hdep⟩ := hlist cs ih base
        set pr := compileMajGatesAux.compileList base cs
        set topG : TC0GateOp :=
          .ltf pr.2 (List.replicate pr.2.length 1) (((pr.2.length + 1) / 2 : Nat) : Int)
        have hcomp : compileMajGatesAux base (.oracle 0 cs) = pr.1 ++ [topG] := by
          simp [compileMajGatesAux, pr, topG]
        refine ⟨by rw [hcomp, List.length_append, List.length_singleton]; omega,
          by rw [hcomp, List.length_append, List.length_singleton]; dsimp only [AC0OracleCircuit.size]; omega,
          ?_, ?_, ?_, ?_⟩
        · intro k hk
          exact tc0_valid_append_getElem (l₁ := pr.1) (l₂ := [topG]) hcomp hk hval (fun r hr => by
            have hr0 : r = 0 := by simp at hr; omega
            subst hr0
            simp only [List.getElem_cons_zero, topG, TC0GateOp.valid, List.length_replicate,
              decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq, Nat.add_zero]
            intro s hs; exact (houts s hs).2)
        · intro g hg
          rw [hcomp] at hg
          rcases List.mem_append.mp hg with hg1 | hg2
          · exact hw g hg1
          · simp only [List.mem_singleton] at hg2; subst hg2
            exact tc0GateMaxAbsWeight_ones pr.2 (((pr.2.length + 1) / 2 : Nat) : Int)
        · intro x prev hprev
          have hidx : base + (compileMajGatesAux base (.oracle 0 cs)).length - 1 = base + pr.1.length := by
            rw [hcomp, List.length_append, List.length_singleton]; omega
          rw [hidx, hcomp, tc0EvalGates_append_eq]
          have hlen1 : (tc0EvalGates x pr.1 prev).length = base + pr.1.length := by
            rw [tc0EvalGates_length_eq, hprev]
          have hlast := tc0EvalGates_lookup_last x topG (tc0EvalGates x pr.1 prev)
          rw [hlen1] at hlast
          rw [hlast]
          dsimp only [topG, TC0GateOp.eval]
          rw [ltfWireSum_ones, hcnt x prev hprev, hlen_out, AC0OracleCircuit.eval_oracle]
          have hbit : majFamily.bit cs.length 0
              (fun i : Fin cs.length =>
                (cs[i.val]'i.isLt).eval (fun idx => PNP.OracleCircuit.lookup x idx.val)) =
              decide (cs.length ≤ 2 * hammingWeight (fun i : Fin cs.length =>
                (cs[i.val]'i.isLt).eval (fun idx => PNP.OracleCircuit.lookup x idx.val))) := rfl
          rw [hbit, countP_map_lookup_eq_hammingWeight cs
            (fun a => a.eval (fun idx => PNP.OracleCircuit.lookup x idx.val))]
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_eq, decide_eq_true_eq, Int.ofNat_le]
          omega
        · intro prevD hprevD k hk
          rw [hcomp] at hk ⊢
          rw [tc0DepthsFrom_append]
          dsimp only [AC0OracleCircuit.depth]
          by_cases hlt : k < pr.1.length
          · have hlt1 : base + k < (tc0DepthsFrom prevD pr.1).length := by
              rw [tc0DepthsFrom_length, hprevD]; omega
            rw [tc0DepthsFrom_getD_lt _ _ _ hlt1]
            exact Nat.le_trans (hdep prevD hprevD k hlt) (Nat.le_add_left _ 1)
          · have hkeq : k = pr.1.length := by
              rw [List.length_append, List.length_singleton] at hk; omega
            subst hkeq
            have hlen1 : (tc0DepthsFrom prevD pr.1).length = base + pr.1.length := by
              rw [tc0DepthsFrom_length, hprevD]
            have hlast := tc0DepthsFrom_getD_last (tc0DepthsFrom prevD pr.1) topG
            rw [hlen1] at hlast
            rw [hlast]
            dsimp only [topG, tc0GateDepth]
            have hfold := foldl_max_le_nat pr.2 (fun s => (tc0DepthsFrom prevD pr.1).getD s 0) 0
              (AC0OracleCircuit.depth.listMaxDepth cs) (Nat.zero_le _) (fun s hs => by
                have hsb := houts s hs
                have hidx : s = base + (s - base) := by omega
                rw [hidx]
                exact hdep prevD hprevD (s - base) (by omega))
            omega
      · have hcomp : compileMajGatesAux base (.oracle j cs) = [TC0GateOp.const false] := by
          simp [compileMajGatesAux, hj]
        refine ⟨by rw [hcomp]; exact Nat.le_refl 1,
          by rw [hcomp]; exact AC0OracleCircuit.size_pos (.oracle j cs), ?_, ?_, ?_, ?_⟩
        · intro k hk
          have hsingle : ∀ (l : List TC0GateOp) (hl : l = [TC0GateOp.const false])
              (hk' : k < l.length), (l[k]'hk').valid n (base + k) = true := by
            intro l hl hk'
            subst hl
            have hk0 : k = 0 := by simp at hk'; omega
            subst hk0
            rfl
          exact hsingle _ hcomp hk
        · intro g hg
          rw [hcomp, List.mem_singleton] at hg; subst hg; exact Nat.zero_le 1
        · intro x prev hprev
          rw [hcomp]
          simp only [List.length_singleton, Nat.add_sub_cancel]
          rw [← hprev, tc0EvalGates_lookup_last, AC0OracleCircuit.eval_oracle]
          have hge : ¬ j < majFamily.outLen cs.length := by
            dsimp only [majFamily, BoolFnFamily.ofPred]; omega
          simp [TC0GateOp.eval, BoolFnFamily.bit, hge]
        · intro prevD hprevD k hk
          have hk0 : k = 0 := by rw [hcomp] at hk; simp at hk; omega
          subst hk0
          rw [hcomp, Nat.add_zero, ← hprevD, tc0DepthsFrom_getD_last]
          simp [tc0GateDepth]

/-- Full structural specification of `compileMajToTC0Circuit`: well-formedness, `varCount = n`,
threshold depth `≤ c.depth`, gate count `≤ c.size`, unit weight bound `maxAbsWeight ≤ 1`, and
exact Boolean evaluation on all input words `x`. -/
theorem compileMajToTC0Circuit_spec {n : Nat} (c : AC0OracleCircuit majFamily n) :
    (compileMajToTC0Circuit c).WellFormed ∧
    (compileMajToTC0Circuit c).varCount = n ∧
    (compileMajToTC0Circuit c).depth ≤ c.depth ∧
    (compileMajToTC0Circuit c).gates.length ≤ c.size ∧
    (compileMajToTC0Circuit c).maxAbsWeight ≤ 1 ∧
    ∀ x : PNP.OracleCircuit.Word,
      (compileMajToTC0Circuit c).eval x = c.eval (fun i => PNP.OracleCircuit.lookup x i.val) := by
  obtain ⟨hpos, hsz, hval, hw, hev, hdep⟩ := compileMajGatesAux_inv c 0
  refine ⟨?_, rfl, ?_, hsz, ?_, ?_⟩
  · refine ⟨by dsimp only [compileMajToTC0Circuit]; omega, fun ⟨i, hi⟩ => ?_⟩
    dsimp only [compileMajToTC0Circuit] at hi ⊢
    have hv := hval i hi
    rw [Nat.zero_add] at hv
    exact hv
  · dsimp only [compileMajToTC0Circuit, TC0Circuit.depth]
    have hdepths_eq : tc0Depths (compileMajGatesAux 0 c) =
        tc0DepthsFrom [] (compileMajGatesAux 0 c) := rfl
    rw [hdepths_eq]
    apply foldl_max_le_nat _ id 0 c.depth (Nat.zero_le _)
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have hlen : (tc0DepthsFrom [] (compileMajGatesAux 0 c)).length =
        (compileMajGatesAux 0 c).length := by
      rw [tc0DepthsFrom_length, List.length_nil, Nat.zero_add]
    have hget := hdep [] rfl k (by omega)
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hget
    exact hget
  · dsimp only [compileMajToTC0Circuit, TC0Circuit.maxAbsWeight]
    exact foldl_maxAbsWeight_le (compileMajGatesAux 0 c) 0 1 (Nat.zero_le 1) hw
  · intro x
    dsimp only [compileMajToTC0Circuit, TC0Circuit.eval]
    have h := hev x [] rfl
    simpa only [Nat.zero_add] using h

/-- **Structural `AC⁰(MAJ) ⊆ TC⁰` Compilation (`csv84_ac0Maj_implies_inTC0`):**
Every single-bit Boolean family `f` satisfying `AC0Reduces f majFamily` compiles into a
weight-`1`, constant-depth, polynomial-size `TC0Circuit` family, proving
`ThresholdAndNaturalProofsFrontier.InTC0 (singleBitWordLang f hf)`. -/
theorem csv84_ac0Maj_implies_inTC0 (f : BoolFnFamily) (hf : ∀ n, f.outLen n = 1)
    (h : AC0Reduces f majFamily) :
    InTC0 (singleBitWordLang f hf) := by
  obtain ⟨d, A, k, C, hd, hsz, hev⟩ := h
  let bit0 (n : Nat) : Fin (f.outLen n) := ⟨0, by rw [hf]; exact Nat.zero_lt_one⟩
  refine ⟨d, max A 1, k, fun n => compileMajToTC0Circuit (C n (bit0 n)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; exact (compileMajToTC0Circuit_spec (C n (bit0 n))).1
  · intro n; exact (compileMajToTC0Circuit_spec (C n (bit0 n))).2.1
  · intro n
    exact Nat.le_trans (compileMajToTC0Circuit_spec (C n (bit0 n))).2.2.1 (hd n (bit0 n))
  · intro n
    exact Nat.le_trans (compileMajToTC0Circuit_spec (C n (bit0 n))).2.2.2.1
      (Nat.le_trans (hsz n (bit0 n)) (Nat.mul_le_mul_right _ (Nat.le_max_left A 1)))
  · intro n
    have h1 := (compileMajToTC0Circuit_spec (C n (bit0 n))).2.2.2.2.1
    have hpow : 1 ≤ (n + 2) ^ k := Nat.one_le_pow k (n + 2) (by omega)
    have hm : 1 ≤ max A 1 := Nat.le_max_right A 1
    exact Nat.le_trans h1 (by simpa using Nat.mul_le_mul hm hpow)
  · intro n x hx
    have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    rw [(compileMajToTC0Circuit_spec (C n (bit0 n))).2.2.2.2.2 x, hev n (bit0 n)]
    subst hlen
    rfl

/-- Concrete consequence of `csv84_ac0Maj_implies_inTC0`: the majority word language belongs to
`ThresholdAndNaturalProofsFrontier.InTC0`. -/
theorem csv84_maj_in_tc0 : InTC0 (singleBitWordLang majFamily (fun _ => rfl)) :=
  csv84_ac0Maj_implies_inTC0 majFamily (fun _ => rfl) (ac0Reduces_refl majFamily)

/-- Concrete consequence of `csv84_ac0Maj_implies_inTC0`: for every fixed modulus `p ≥ 2`, the
`MOD_p` word language belongs to `ThresholdAndNaturalProofsFrontier.InTC0`. -/
theorem csv84_modP_in_tc0 (p : Nat) :
    InTC0 (singleBitWordLang (modPFamily p) (fun _ => rfl)) :=
  csv84_ac0Maj_implies_inTC0 (modPFamily p) (fun _ => rfl) (csv84_modP_reduces_to_maj p)

/-! ## Section 2: Cross-Module Bridges to Live `PNP` Frontiers -/

/-- **Bridge 1 (`PNP.AC0ParityLowerBound` + `PNP.ThresholdAndNaturalProofsFrontier`):**
Unites CSV84's strict three-level hierarchy `AC⁰ ⊊ AC⁰(PARITY) ⊊ AC⁰(MAJ)` with structural
compilations `InAC0 → InAC0_3` and `AC⁰(MAJ) → InTC0`, `MAJ ∈ TC⁰`, `MOD_p ∈ TC⁰`, and the
direct `PARITY` separation `InTC0 parityWord ∧ ¬ InAC0_3 parityWord`. -/
theorem csv84_bridges_parity_tc0_ac0_separation :
    (∀ (f : BoolFnFamily) (hf : ∀ n, f.outLen n = 1),
      InAC0 f → InAC0_3 (singleBitWordLang f hf)) ∧
    (∀ (f : BoolFnFamily) (hf : ∀ n, f.outLen n = 1),
      AC0Reduces f majFamily → InTC0 (singleBitWordLang f hf)) ∧
    InTC0 (singleBitWordLang majFamily (fun _ => rfl)) ∧
    (∀ p : Nat, InTC0 (singleBitWordLang (modPFamily p) (fun _ => rfl))) ∧
    InTC0 parityWord ∧
    ¬ InAC0_3 parityWord ∧
    ¬ InAC0 parityFamily ∧
    ¬ AC0Reduces majFamily parityFamily :=
  ⟨csv84_inAC0_implies_inAC0_3,
   csv84_ac0Maj_implies_inTC0,
   csv84_maj_in_tc0,
   csv84_modP_in_tc0,
   parity_separates_TC0_from_AC0_3.1,
   parity_separates_TC0_from_AC0_3.2.1,
   csv84_parity_not_in_ac0,
   csv84_maj_not_reduces_to_parity⟩

/-- **Bridge 2 (`PNP.SecondOrderBoundedArithCarrySave`):**
Connects CSV84's non-uniform constant-depth 3-to-2 carry-save reduction (`csa3to2_sum_invariant`,
`ITER_ADD ≡_{AC⁰} COUNT`, `MULT ≡_{AC⁰} MAJ`) to the second-order bounded-arithmetic carry-save
formalization (`VNC¹` derives `numOnes` and interprets `VTC⁰` via `vtc0_to_vnc1`). -/
theorem csv84_carry_save_bridges_second_order_arith :
    (∀ {w : Nat} (a b c : Fin w → Bool),
      bitsToNat (csa3to2Sum a b c) + bitsToNat (csa3to2Carry a b c) =
        bitsToNat a + bitsToNat b + bitsToNat c) ∧
    AC0Equiv iterAddFamily countFamily ∧
    AC0Equiv multFamily majFamily ∧
    (∀ (X Y : Nat) (nTerm wTerm : NumTerm),
      Y ≠ X → nTerm.hasStrVar Y = false → wTerm.hasStrVar Y = false →
      Nonempty (VNC1Proof [] [] [.bExStr Y (.mul (.add nTerm .one) wTerm)
        (numOnesForm X Y nTerm wTerm)])) ∧
    (∀ (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form),
      Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) :=
  ⟨fun a b c => csa3to2_sum_invariant a b c,
   csv84_iterAdd_equiv_count,
   csv84_mult_equiv_maj,
   fun X Y nTerm wTerm hYX hYn hYw => ⟨vnc1_derives_numOnes X Y nTerm wTerm hYX hYn hYw⟩,
   fun _ _ _ ⟨π⟩ => ⟨vtc0_to_vnc1 π⟩⟩

/-- **Bridge 3 (`PNP.Depth3TC0AndPRFFrontier`):**
Connects CSV84's constant-depth `TC⁰`-completeness (`MULT ≡_{AC⁰} MAJ`) and unit-weight
`AC⁰(MAJ) ⊆ TC⁰` compilation to the depth-3 `TC⁰` lower-bound and Razborov–Rudich natural-proofs
frontier (`InDepth3TC0 ⊋ InDepth2PolyWeightTC0`, `InDepth3TC0 ⊆ InPPoly`, and the depth-3 `TC⁰`
PRF natural-proofs barrier). -/
theorem csv84_bridges_depth3_tc0_frontier :
    AC0Equiv multFamily majFamily ∧
    (∀ (f : BoolFnFamily) (hf : ∀ n, f.outLen n = 1),
      AC0Reduces f majFamily → InTC0 (singleBitWordLang f hf)) ∧
    (InDepth3TC0 (keyedDepth3TC0Family []) ∧
      ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family [])) ∧
    (∀ L : PNP.OracleCircuit.Word → Bool, InDepth3TC0 L → InPPoly L) ∧
    (∀ A k invDenom, TC0Depth3PRF A k invDenom → ∀ P : TruthTableProperty,
      ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k)) :=
  ⟨csv84_mult_equiv_maj,
   csv84_ac0Maj_implies_inTC0,
   g10_chokepoint2b_depth3_tc0_barrier_and_evasion.1.2.2,
   g10_chokepoint2b_depth3_tc0_barrier_and_evasion.2.1.1,
   g10_chokepoint2b_depth3_tc0_barrier_and_evasion.2.1.2⟩

/-- **Bridge 4 (`PNP.AC0ReducibleTFNPCore`):**
Juxtaposes CSV84's decision/arithmetic constant-depth reducibility (`ADD_2 ∈ AC⁰`, `MULT ≰ ADD_2`,
reflexivity and transitivity of `AC0Reduces`) with the total-search (`TFNP`) `AC⁰` many-one
reducibility web (`ITER ≤_{AC⁰} SoD ≤_{AC⁰} PLS` and `ITER ≤_{AC⁰} EoL`). -/
theorem csv84_bridges_ac0_tfnp_reductions :
    (∀ f : BoolFnFamily, AC0Reduces f f) ∧
    (∀ {f g h : BoolFnFamily}, AC0Reduces f g → AC0Reduces g h → AC0Reduces f h) ∧
    InAC0 add2Family ∧
    ¬ AC0Reduces multFamily add2Family ∧
    Nonempty (AC0ManyOneReduces iterAC0Problem sodAC0Problem) ∧
    Nonempty (AC0ManyOneReduces sodAC0Problem sodLocalSearch.toSearchProblem) ∧
    Nonempty (AC0ManyOneReduces iterAC0Problem iterToEoL.toSearchProblem) :=
  ⟨ac0Reduces_refl,
   fun hfg hgh => ac0Reduces_trans hfg hgh,
   csv84_binary_addition_in_ac0,
   csv84_add2_vs_mult_separation.2.2.2.1,
   ⟨iter_reduces_to_sod⟩,
   ⟨sod_reduces_to_localSearch⟩,
   ⟨iter_reduces_to_eol⟩⟩

/-! ## Section 3: Unified CSV84 Constant-Depth Reducibility Atlas Capstone -/

/-- **Unified Constant-Depth Reducibility Atlas (`constant_depth_reducibility_csv84_atlas`):**
Master theorem assembling the complete Chandra–Stockmeyer–Vishkin (1984) constant-depth
reducibility hierarchy (`AC⁰ ⊊ AC⁰(PARITY) ⊊ AC⁰(MAJ) = TC⁰`), the seven-family `TC⁰`-completeness
web (`MAJ ≡ TH ≡ EXACT ≡ SORT ≡ COUNT ≡ ITER_ADD ≡ MULT`), prime modular incomparability, and
live cross-module bridges to `AC0ParityLowerBound`, `ThresholdAndNaturalProofsFrontier`,
`SecondOrderBoundedArithCarrySave`, `Depth3TC0AndPRFFrontier`, and `AC0ReducibleTFNPCore`. -/
theorem constant_depth_reducibility_csv84_atlas :
    -- Part 1: Strict three-level hierarchy AC⁰ ⊊ AC⁰(PARITY) ⊊ AC⁰(MAJ) = TC⁰
    ((InAC0 add2Family ∧ AC0Reduces add2Family parityFamily ∧
        ¬ InAC0 parityFamily ∧ ¬ AC0Reduces parityFamily add2Family) ∧
      (AC0Reduces parityFamily majFamily ∧ ¬ AC0Reduces majFamily parityFamily ∧
        AC0Equiv parityFamily (modPFamily 2))) ∧
    -- Part 2: Complete seven-family TC⁰-completeness web & arithmetic lower bounds
    ((AC0Equiv majFamily thFamily ∧ AC0Equiv thFamily exactFamily ∧
        AC0Equiv exactFamily sortFamily ∧ AC0Equiv sortFamily countFamily ∧
        AC0Equiv countFamily iterAddFamily ∧ AC0Equiv iterAddFamily multFamily ∧
        AC0Equiv multFamily majFamily) ∧
      (¬ AC0Reduces multFamily parityFamily ∧ ¬ AC0Reduces sortFamily parityFamily ∧
        ¬ AC0Reduces countFamily parityFamily ∧ ¬ AC0Reduces iterAddFamily parityFamily ∧
        ¬ AC0Reduces multFamily add2Family)) ∧
    -- Part 3: Structural AC⁰ → InAC0_3 and AC⁰(MAJ) → InTC0 compilations & PARITY separation
    ((∀ (f : BoolFnFamily) (hf : ∀ n, f.outLen n = 1),
        InAC0 f → InAC0_3 (singleBitWordLang f hf)) ∧
      (∀ (f : BoolFnFamily) (hf : ∀ n, f.outLen n = 1),
        AC0Reduces f majFamily → InTC0 (singleBitWordLang f hf)) ∧
      InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
    -- Part 4: Carry-save bridge to second-order bounded arithmetic (VTC⁰ ↪ VNC¹)
    ((∀ {w : Nat} (a b c : Fin w → Bool),
        bitsToNat (csa3to2Sum a b c) + bitsToNat (csa3to2Carry a b c) =
          bitsToNat a + bitsToNat b + bitsToNat c) ∧
      (∀ (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form),
        Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ))) ∧
    -- Part 5: Depth-3 TC⁰ PRF frontier & AC⁰-reducible TFNP search-problem bridges
    ((InDepth3TC0 (keyedDepth3TC0Family []) ∧
        ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family []) ∧
        (∀ A k invDenom, TC0Depth3PRF A k invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k))) ∧
      (Nonempty (AC0ManyOneReduces iterAC0Problem sodAC0Problem) ∧
        Nonempty (AC0ManyOneReduces sodAC0Problem sodLocalSearch.toSearchProblem) ∧
        Nonempty (AC0ManyOneReduces iterAC0Problem iterToEoL.toSearchProblem))) :=
  ⟨⟨csv84_complete_ac0_hierarchy_theorem.1,
    csv84_complete_ac0_hierarchy_theorem.2.1⟩,
   ⟨csv84_complete_ac0_hierarchy_theorem.2.2.1,
    csv84_complete_ac0_hierarchy_theorem.2.2.2.1⟩,
   ⟨csv84_inAC0_implies_inAC0_3,
    csv84_ac0Maj_implies_inTC0,
    parity_separates_TC0_from_AC0_3.1,
    parity_separates_TC0_from_AC0_3.2.1⟩,
   ⟨fun a b c => csa3to2_sum_invariant a b c,
    fun _ _ _ ⟨π⟩ => ⟨vtc0_to_vnc1 π⟩⟩,
   ⟨⟨g10_chokepoint2b_depth3_tc0_barrier_and_evasion.1.2.2.1,
     g10_chokepoint2b_depth3_tc0_barrier_and_evasion.1.2.2.2,
     g10_chokepoint2b_depth3_tc0_barrier_and_evasion.2.1.2⟩,
    ⟨⟨iter_reduces_to_sod⟩,
     ⟨sod_reduces_to_localSearch⟩,
     ⟨iter_reduces_to_eol⟩⟩⟩⟩

end PNP.ConstantDepthReducibilityCSV84Atlas
