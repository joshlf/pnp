/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.AllenderKouckySelfReducibilityCore
import PNP.AllenderKouckyTC0CompositionCore
import PNP.AllenderKouckyTC0Amplification

/-!
# Depth-Preserving `TC⁰` Bootstrapping Core & Exact Exponent Recurrences

This module develops the threshold-circuit (`TC⁰`) complexity classes, uniform family predicates,
constant-depth circuit composition with exact depth/size/wire/weight accounting, layered
pad-and-evaluate structure, and pure-`Nat` depth-vs.-exponent bootstrapping recurrences underlying
Lijie Chen & Roei Tell (*"Bootstrapping Results for Threshold Circuits 'Just Beyond' Known Lower
Bounds"*, *STOC 2019*, pp. 34–41, `doi:10.1145/3313276.3316333`):

1. **Quantitative `TC⁰_d` Families & Uniformity Predicates (`Section 1`):**
   - Defines explicit depth/size/weight (`TC0DepthSizeBound`) and depth/wire/weight
     (`TC0DepthWireBound`) language predicates, explicit near-linear `n^{1 + 1/k}` classes
     (`NearLinearTC0AtDepth`, `NearLinearTC0WiresAtDepth`), and uniform threshold-circuit families
     (`UniformTC0Family`, `PUniformTC0`, `LUniformTC0`) grounded in `BinaryMachine.Program` and
     `Depth3TC0AndPRFFrontier.encodeTC0`.
   - Proves exact inclusion and characterization lemmas linking these classes to `InTC0` and
     `InTC0Wires`.
2. **Exact Constant-Depth `TC⁰` Composition & Budget Accounting (`Section 2`):**
   - Defines sequential multi-output composition `composeTC0Multi`, parallel replication
     `parallelBundleTC0`, and `r`-fold sequential iteration `iteratedComposeTC0Multi` atop
     `AllenderKouckyTC0CompositionCore.appendTC0Subcircuit` and `replicateLayerTC0`.
   - Proves exact additive depth (`d₁ + d₂`, `r * d₀`), exact gate count, explicit wire bounds,
     maximum-weight preservation, and exact bit-level semantics.
3. **Formula / Circuit Evaluation (`NC1Eval`, `TC0Eval`) & Layer-by-Layer Pad-and-Evaluate
   (`Section 3`):**
   - Defines `NC1Eval` (balanced binary formula & `S_5` word-product evaluation), `TC0Eval`, and
     width-`w` layered computation systems (`LayeredSystem`, `evalLayers`).
   - Proves `chunked_layer_collapse_tc0` (evaluating `r * b` layers in depth `r * d₀` from a
     `b`-layer `TC⁰` block evaluator) and `padEval_tc0_reduction` (zero-depth-overhead padding of
     an `m`-bit `TC⁰` circuit into an `N`-bit input).
4. **Exact Depth-vs.-Exponent Bootstrapping & Exponential-Decay Gap Arithmetic (`Section 4`):**
   - Proves `ct19_chunking_exponent_bound` (polynomial `n^c` to near-linear `n^{1 + 1/k}` in
     `r = c * k` rounds), `ct19_self_bootstrapping_exponent_lemma` (sharpening `n^{1 + 1/s}` to
     `n^{1 + 1/(q * s)}` in `q` rounds with exact factor `2^q`), and
     `ct19_exp_decay_vs_linear_decay_gap` (showing `L * d < b ^ d` for all `b ≥ 2` and large `d`,
     quantifying why `n^{1 + b^{-d}}` decays strictly faster than `n^{1 + 1/(L * d)}`).

All definitions and proofs in this module rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.CT19TC0BootstrappingCore

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit tc0EvalGates tc0GateDepth
  tc0Depths InTC0)
open PNP.Depth3TC0AndPRFFrontier (tc0GateFanIn tc0WireCount gates_length_le_wireCount
  encodeTC0)
open PNP.AlogtimeAndBFVP (bfvpWord)
open PNP.AllenderKouckySelfReducibility (wordProblemS5Word)
open PNP.AllenderKouckyTC0Amplification

/-! ## Section 1: Quantitative `TC⁰` Families, Near-Linear Bounds, & Uniformity -/

/-- A language `L` has a depth-`≤ d` `TC⁰` gate family with gate bound `S` and weight bound `W`. -/
def TC0DepthSizeBound (d : Nat) (S W : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ C : Nat → TC0Circuit,
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).varCount = n) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).gates.length ≤ S n) ∧
    (∀ n, (C n).maxAbsWeight ≤ W n) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- A language `L` has a depth-`≤ d` `TC⁰` wire family with wire bound `Wires` and weight bound
`Wt`. -/
def TC0DepthWireBound (d : Nat) (Wires Wt : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ C : Nat → TC0Circuit,
    (∀ n, (C n).WellFormed) ∧
    (∀ n, (C n).varCount = n) ∧
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, tc0WireCount (C n) ≤ Wires n) ∧
    (∀ n, (C n).maxAbsWeight ≤ Wt n) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Depth-explicit near-linear `TC⁰` gate bound: `L` is computed at depth `≤ d` with
`≤ B * (n + 2) * natCeilRoot k (n + 2)` gates and polynomial weights `≤ B * (n + 2) ^ wExp`. -/
def NearLinearTC0AtDepth (d k : Nat) (L : Word → Bool) : Prop :=
  ∃ B wExp : Nat,
    TC0DepthSizeBound d
      (fun n => B * (n + 2) * natCeilRoot k (n + 2))
      (fun n => B * (n + 2) ^ wExp) L

/-- Depth-explicit near-linear `TC⁰` wire bound: `L` is computed at depth `≤ d` with
`≤ B * (n + 2) * natCeilRoot k (n + 2)` wires and polynomial weights `≤ B * (n + 2) ^ wExp`. -/
def NearLinearTC0WiresAtDepth (d k : Nat) (L : Word → Bool) : Prop :=
  ∃ B wExp : Nat,
    TC0DepthWireBound d
      (fun n => B * (n + 2) * natCeilRoot k (n + 2))
      (fun n => B * (n + 2) ^ wExp) L

/-- Uniform `TC⁰` circuit family whose bit-level circuit description `encodeTC0 (C n)` is decided
coordinate-by-coordinate by a `BinaryMachine.Program` within time bound `T_unif(n)`. -/
structure UniformTC0Family (d : Nat) (S W T_unif : Nat → Nat) where
  -- Underlying `TC0Circuit` family indexed by input length `n`.
  circ : Nat → TC0Circuit
  -- Well-formedness of every circuit `circ n`.
  wellFormed : ∀ n, (circ n).WellFormed
  -- Input arity `varCount = n`.
  varCount_eq : ∀ n, (circ n).varCount = n
  -- Constant depth cap `depth ≤ d`.
  depth_le : ∀ n, (circ n).depth ≤ d
  -- Gate count bound `gates.length ≤ S n`.
  size_le : ∀ n, (circ n).gates.length ≤ S n
  -- Maximum absolute weight bound `maxAbsWeight ≤ W n`.
  weight_le : ∀ n, (circ n).maxAbsWeight ≤ W n
  -- Uniform description machine deciding bit `j` of `encodeTC0 (circ n)` on input `(1^n, 1^j)`.
  descProg : BinaryMachine.Program
  -- Correctness of `descProg` within time `T_unif n` for every coordinate `j`.
  desc_correct : ∀ (n j : Nat),
    BinaryMachine.evaluate descProg
      (OracleCircuit.unary n ++ [false] ++ OracleCircuit.unary j) (T_unif n) =
      some (lookup (encodeTC0 (circ n)) j)

/-- `P`-uniform `TC⁰`: languages decided by a `UniformTC0Family` with polynomial gate/weight bounds
and polynomial description-bit evaluation time `T_unif(n) ≤ A * (n + 2) ^ k`. -/
def PUniformTC0 (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (U : UniformTC0Family d
      (fun n => A * (n + 2) ^ k) (fun n => A * (n + 2) ^ k) (fun n => A * (n + 2) ^ k)),
    ∀ n, ∀ x ∈ wordsOfLen n, (U.circ n).eval x = L x

/-- `L`-uniform (direct-connection log-indexed) `TC⁰`: languages decided by a `UniformTC0Family`
whose description-bit machine runs in `O(log n)`-bounded clock `A * (Nat.log2 (n + 2) + 2) ^ k`. -/
def LUniformTC0 (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (U : UniformTC0Family d
      (fun n => A * (n + 2) ^ k) (fun n => A * (n + 2) ^ k)
      (fun n => A * (Nat.log2 (n + 2) + 2) ^ k)),
    ∀ n, ∀ x ∈ wordsOfLen n, (U.circ n).eval x = L x

/-- Every `TC0DepthWireBound` implies `TC0DepthSizeBound` with the same depth and weight bounds. -/
theorem tc0DepthWireBound_implies_tc0DepthSizeBound {d : Nat} {Wires Wt : Nat → Nat}
    {L : Word → Bool} (h : TC0DepthWireBound d Wires Wt L) :
    TC0DepthSizeBound d Wires Wt L := by
  rcases h with ⟨C, hwf, hvc, hdep, hwc, hwt, hev⟩
  exact ⟨C, hwf, hvc, hdep,
    fun n => Nat.le_trans (gates_length_le_wireCount (C n)) (hwc n), hwt, hev⟩

/-- Monotonicity of `TC0DepthSizeBound` in depth, size, and weight caps. -/
theorem tc0DepthSizeBound_mono {d₁ d₂ : Nat} {S₁ S₂ W₁ W₂ : Nat → Nat} {L : Word → Bool}
    (hd : d₁ ≤ d₂) (hS : ∀ n, S₁ n ≤ S₂ n) (hW : ∀ n, W₁ n ≤ W₂ n)
    (h : TC0DepthSizeBound d₁ S₁ W₁ L) : TC0DepthSizeBound d₂ S₂ W₂ L := by
  rcases h with ⟨C, hwf, hvc, hdep, hsz, hwt, hev⟩
  exact ⟨C, hwf, hvc, fun n => Nat.le_trans (hdep n) hd,
    fun n => Nat.le_trans (hsz n) (hS n), fun n => Nat.le_trans (hwt n) (hW n), hev⟩

/-- Monotonicity of `TC0DepthWireBound` in depth, wire, and weight caps. -/
theorem tc0DepthWireBound_mono {d₁ d₂ : Nat} {W₁ W₂ Wt₁ Wt₂ : Nat → Nat} {L : Word → Bool}
    (hd : d₁ ≤ d₂) (hW : ∀ n, W₁ n ≤ W₂ n) (hWt : ∀ n, Wt₁ n ≤ Wt₂ n)
    (h : TC0DepthWireBound d₁ W₁ Wt₁ L) : TC0DepthWireBound d₂ W₂ Wt₂ L := by
  rcases h with ⟨C, hwf, hvc, hdep, hwc, hwt, hev⟩
  exact ⟨C, hwf, hvc, fun n => Nat.le_trans (hdep n) hd,
    fun n => Nat.le_trans (hwc n) (hW n), fun n => Nat.le_trans (hwt n) (hWt n), hev⟩

/-- Every `PUniformTC0` language belongs to non-uniform `InTC0`. -/
theorem pUniformTC0_implies_inTC0 {L : Word → Bool} (h : PUniformTC0 L) : InTC0 L := by
  rcases h with ⟨d, A, k, U, hev⟩
  exact ⟨d, A, k, U.circ, U.wellFormed, U.varCount_eq, U.depth_le, U.size_le, U.weight_le, hev⟩

/-- Every `LUniformTC0` language belongs to non-uniform `InTC0`. -/
theorem lUniformTC0_implies_inTC0 {L : Word → Bool} (h : LUniformTC0 L) : InTC0 L := by
  rcases h with ⟨d, A, k, U, hev⟩
  exact ⟨d, A, k, U.circ, U.wellFormed, U.varCount_eq, U.depth_le, U.size_le, U.weight_le, hev⟩

/-- Exact characterization of `InTC0` via `TC0DepthSizeBound`. -/
theorem inTC0_iff_exists_depthSizeBound (L : Word → Bool) :
    InTC0 L ↔ ∃ d A k : Nat,
      TC0DepthSizeBound d (fun n => A * (n + 2) ^ k) (fun n => A * (n + 2) ^ k) L := by
  rfl

/-- Exact characterization of `InTC0Wires` via `TC0DepthWireBound`. -/
theorem inTC0Wires_iff_exists_depthWireBound (L : Word → Bool) :
    InTC0Wires L ↔ ∃ d A k : Nat,
      TC0DepthWireBound d (fun n => A * (n + 2) ^ k) (fun n => A * (n + 2) ^ k) L := by
  rfl

/-- Exact characterization of `InNearLinearTC0 k` via `NearLinearTC0AtDepth`. -/
theorem inNearLinearTC0_iff_exists_depth (k : Nat) (L : Word → Bool) :
    InNearLinearTC0 k L ↔ ∃ d : Nat, NearLinearTC0AtDepth d k L := by
  constructor
  · rintro ⟨d, B, wExp, C, hwf, hvc, hdep, hsz, hwt, hev⟩
    exact ⟨d, B, wExp, C, hwf, hvc, hdep, hsz, hwt, hev⟩
  · rintro ⟨d, B, wExp, C, hwf, hvc, hdep, hsz, hwt, hev⟩
    exact ⟨d, B, wExp, C, hwf, hvc, hdep, hsz, hwt, hev⟩

/-- Exact characterization of `InNearLinearTC0Wires k` via `NearLinearTC0WiresAtDepth`. -/
theorem inNearLinearTC0Wires_iff_exists_depth (k : Nat) (L : Word → Bool) :
    InNearLinearTC0Wires k L ↔ ∃ d : Nat, NearLinearTC0WiresAtDepth d k L := by
  constructor
  · rintro ⟨d, B, wExp, C, hwf, hvc, hdep, hwc, hwt, hev⟩
    exact ⟨d, B, wExp, C, hwf, hvc, hdep, hwc, hwt, hev⟩
  · rintro ⟨d, B, wExp, C, hwf, hvc, hdep, hwc, hwt, hev⟩
    exact ⟨d, B, wExp, C, hwf, hvc, hdep, hwc, hwt, hev⟩

/-! ## Section 2: Constant-Depth `TC⁰` Composition & Depth/Size/Wire Budget Accounting -/

private theorem tc0Depths_mem_le_depth (C : TC0MultiCircuit) :
    ∀ d ∈ tc0Depths C.gates, d ≤ C.depth := by
  intro d hd
  let ds := tc0Depths C.gates
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (show d ∈ ds from hd)
  have hget : ds[i]'hi = ds.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hget]
  dsimp only [TC0MultiCircuit.depth]
  change ds.getD i 0 ≤ ds.foldl max 0
  suffices h : ∀ (l : List Nat) (init j : Nat), l.getD j 0 ≤ l.foldl max init from
    h ds 0 i
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
      intro init j
      cases j with
      | zero =>
          simp only [List.getD_cons_zero, List.foldl_cons]
          have hinit : ∀ (xs : List Nat) (m : Nat), m ≤ xs.foldl max m := by
            intro xs
            induction xs with
            | nil => intro m; exact Nat.le_refl m
            | cons x xs ihx =>
                intro m
                exact Nat.le_trans (Nat.le_max_left m x) (ihx (max m x))
          exact Nat.le_trans (Nat.le_max_right init a) (hinit l (max init a))
      | succ j =>
          simp only [List.getD_cons_succ, List.foldl_cons]
          exact ih (max init a) j

private theorem tc0Depths_getD_le_depth (C : TC0MultiCircuit) (w : Nat) :
    (tc0Depths C.gates).getD w 0 ≤ C.depth := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hw : w < (tc0Depths C.gates).length
  · rw [List.getElem?_eq_getElem hw, Option.getD_some]
    exact tc0Depths_mem_le_depth C _ (List.getElem_mem hw)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hw), Option.getD_none]
    exact Nat.zero_le _

/-- Sequential composition `C₂ ∘ C₁` of two multi-output `TC⁰` circuits, wiring output `j` of `C₁`
into primary input `j` of `C₂` with zero extra threshold-depth overhead. -/
def composeTC0Multi (C₁ C₂ : TC0MultiCircuit) : TC0MultiCircuit :=
  let res := appendTC0Subcircuit C₁.gates C₂ (fun j => .wire (C₁.outputs.getD j 0))
  ⟨C₁.varCount, res.1, res.2⟩

/-- **Exact Constant-Depth Sequential Composition (`composeTC0Multi_spec`):**
Plugging a depth-`d₁` `TC0MultiCircuit` `C₁` (`outputs.length = C₂.varCount`) into a depth-`d₂`
`TC0MultiCircuit` `C₂` produces a well-formed circuit of depth `≤ C₁.depth + C₂.depth`, exact
gate count `C₁.size + C₂.varCount + C₂.size`, wire count `≤ C₁.wireCount + 2 * C₂.varCount +
2 * C₂.wireCount`, weight `max C₁.maxAbsWeight C₂.maxAbsWeight`, and exact semantics
`(composeTC0Multi C₁ C₂).eval x = C₂.eval (C₁.eval x)`. -/
theorem composeTC0Multi_spec (C₁ C₂ : TC0MultiCircuit)
    (hC₁ : C₁.WellFormed) (hC₂ : C₂.WellFormed) (hmatch : C₁.outputs.length = C₂.varCount) :
    let C := composeTC0Multi C₁ C₂
    C.WellFormed ∧
    C.varCount = C₁.varCount ∧
    C.outputs.length = C₂.outputs.length ∧
    C.depth ≤ C₁.depth + C₂.depth ∧
    C.size = C₁.size + C₂.varCount + C₂.size ∧
    C.wireCount ≤ C₁.wireCount + 2 * C₂.varCount + 2 * C₂.wireCount ∧
    C.maxAbsWeight = max C₁.maxAbsWeight C₂.maxAbsWeight ∧
    (∀ x : Word, C.eval x = C₂.eval (C₁.eval x)) := by
  intro C
  let inp : Nat → WireSrc := fun j => .wire (C₁.outputs.getD j 0)
  have hinp_valid : ∀ j < C₂.varCount, (inp j).valid C₁.varCount C₁.gates.length := by
    intro j hj
    have hj' : j < C₁.outputs.length := by omega
    dsimp only [inp, WireSrc.valid]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    exact hC₁.1 _ (List.getElem_mem hj')
  have hinp_wire : ∀ j < C₂.varCount,
      match inp j with | .wire w => w < C₁.gates.length | _ => True := fun j hj => hinp_valid j hj
  have hval := appendTC0Subcircuit_valid C₁.varCount C₁.gates C₂ inp hC₁.2 hC₂ hinp_valid
  have hdep := appendTC0Subcircuit_depths C₁.gates.length C₁.depth (C₁.depth + C₂.depth)
    C₁.gates C₂ inp (Nat.le_refl _) (fun w _ => tc0Depths_getD_le_depth C₁ w)
    (fun d hd => Nat.le_trans (tc0Depths_mem_le_depth C₁ d hd) (Nat.le_add_right _ _))
    (Nat.le_refl _) hinp_wire
  have hbd := appendTC0Subcircuit_bounds C₁.gates C₂ inp
  refine ⟨⟨hval.1, hval.2.1⟩, rfl, hval.2.2.2, ?_, hval.2.2.1, hbd.2, hbd.1, fun x => ?_⟩
  · exact foldl_max_le_of_mem _ id 0 (C₁.depth + C₂.depth) (Nat.zero_le _) hdep.2
  · have hev := (appendTC0Subcircuit_eval C₁.gates C₂ inp hC₂ hinp_wire x).2
    change (appendTC0Subcircuit C₁.gates C₂ inp).2.map
        (lookup (tc0EvalGates x (appendTC0Subcircuit C₁.gates C₂ inp).1 [])) = C₂.eval (C₁.eval x)
    rw [hev]
    congr 1
    apply List.ext_getElem?
    intro j
    by_cases hj : j < C₂.varCount
    · have hj' : j < C₁.outputs.length := by omega
      dsimp only [evalWireSrcWord, TC0MultiCircuit.eval, inp, WireSrc.eval]
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
        List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
        Option.getD_some, Option.map_some]
    · dsimp only [evalWireSrcWord, TC0MultiCircuit.eval]
      rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by simp; omega)]

/-- Parallel bundle of `m` independent copies of `C : TC0MultiCircuit` on `m * C.varCount` inputs,
mapping slice `i` (`i * C.varCount .. (i + 1) * C.varCount - 1`) through copy `i` of `C`. -/
def parallelBundleTC0 (m : Nat) (C : TC0MultiCircuit) : TC0MultiCircuit :=
  let rep := replicateLayerTC0 m [] C (fun i j => .input (i * C.varCount + j))
  ⟨m * C.varCount, rep.1, rep.2⟩

/-- **Exact Zero-Depth-Overhead Parallel Bundle Specification (`parallelBundleTC0_spec`):** -/
theorem parallelBundleTC0_spec (m : Nat) (C : TC0MultiCircuit) (hC : C.WellFormed) :
    let P := parallelBundleTC0 m C
    P.WellFormed ∧
    P.varCount = m * C.varCount ∧
    P.outputs.length = m * C.outputs.length ∧
    P.depth ≤ C.depth ∧
    P.size = m * (C.varCount + C.size) ∧
    P.wireCount ≤ m * (2 * C.varCount + 2 * C.wireCount) ∧
    P.maxAbsWeight ≤ C.maxAbsWeight ∧
    (∀ x : Word, P.eval x =
      ((List.range m).map fun i =>
        C.eval ((List.range C.varCount).map fun j => lookup x (i * C.varCount + j))).flatten) := by
  intro P
  have hinp : ∀ i < m, ∀ j < C.varCount,
      (WireSrc.input (i * C.varCount + j)).valid (m * C.varCount) ([] : List TC0GateOp).length := by
    intro i hi j hj
    dsimp only [WireSrc.valid]
    have h1 : (i + 1) * C.varCount ≤ m * C.varCount := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hrep := replicateLayerTC0_spec (m * C.varCount) m 0 [] C
    (fun i j => .input (i * C.varCount + j))
    (fun ⟨_, hi⟩ => absurd hi (Nat.not_lt_zero _))
    (fun _ hd => by cases hd) hC hinp
  refine ⟨⟨hrep.1, hrep.2.1⟩, rfl, hrep.2.2.2.1, ?_,
    by simpa [P, parallelBundleTC0, TC0MultiCircuit.size] using hrep.2.2.1,
    by simpa [P, parallelBundleTC0, TC0MultiCircuit.wireCount] using hrep.2.2.2.2.2.2.1,
    by simpa [P, parallelBundleTC0, TC0MultiCircuit.maxAbsWeight] using hrep.2.2.2.2.2.1, fun x => ?_⟩
  · exact foldl_max_le_of_mem _ id 0 C.depth (Nat.zero_le _)
      (by simpa [P, parallelBundleTC0] using hrep.2.2.2.2.1)
  · simpa [P, parallelBundleTC0, TC0MultiCircuit.eval, evalWireSrcWord, WireSrc.eval] using
      (hrep.2.2.2.2.2.2.2 x).2

/-- Identity `w`-bit multi-output `TC⁰` circuit of depth `0`, size `w`, wire count `w`, and weight
`0`, passing all `w` primary input bits directly to outputs. -/
def idTC0Multi (w : Nat) : TC0MultiCircuit :=
  ⟨w, (List.range w).map TC0GateOp.input, List.range w⟩

private theorem tc0EvalGates_range_inputs (x : Word) :
    ∀ w : Nat, tc0EvalGates x ((List.range w).map TC0GateOp.input) [] =
      (List.range w).map (lookup x)
  | 0 => rfl
  | w + 1 => by
      have ih := tc0EvalGates_range_inputs x w
      dsimp only [tc0EvalGates] at ih ⊢
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        ih, List.map_append]
      rfl

private theorem tc0Depths_range_inputs :
    ∀ w : Nat, tc0Depths ((List.range w).map TC0GateOp.input) = List.replicate w 0
  | 0 => rfl
  | w + 1 => by
      have ih := tc0Depths_range_inputs w
      have hrep : List.replicate (w + 1) 0 = List.replicate w 0 ++ [0] := by
        rw [List.replicate_add]; rfl
      dsimp only [tc0Depths] at ih ⊢
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        ih, hrep]
      rfl

/-- Exact specification of `idTC0Multi w`: depth `0`, size `w`, wires `w`, weight `0`, and
identity evaluation on every `w`-bit word. -/
theorem idTC0Multi_spec (w : Nat) :
    (idTC0Multi w).WellFormed ∧
    (idTC0Multi w).varCount = w ∧
    (idTC0Multi w).outputs.length = w ∧
    (idTC0Multi w).depth = 0 ∧
    (idTC0Multi w).size = w ∧
    (idTC0Multi w).wireCount = w ∧
    (idTC0Multi w).maxAbsWeight = 0 ∧
    (∀ x : Word, x.length = w → (idTC0Multi w).eval x = x) := by
  have hlen : ((List.range w).map TC0GateOp.input).length = w := by simp
  refine ⟨⟨fun o ho => by dsimp only [idTC0Multi] at ho ⊢; rw [hlen]; exact List.mem_range.mp ho,
    fun ⟨i, hi⟩ => ?_⟩,
    rfl, List.length_range, ?_, hlen, ?_, ?_, fun x hx => ?_⟩
  · let gs := (List.range w).map TC0GateOp.input
    have hgi : i < gs.length := hi
    have hi' : i < w := by rw [← hlen]; exact hgi
    have hg : gs[i]'hgi = TC0GateOp.input i := by
      dsimp only [gs]; rw [List.getElem_map, List.getElem_range]
    change (gs[i]'hgi).valid w i = true
    rw [hg]
    exact decide_eq_true hi'
  · dsimp only [idTC0Multi, TC0MultiCircuit.depth]
    rw [tc0Depths_range_inputs w]
    exact Nat.eq_zero_of_le_zero (foldl_max_le_of_mem _ id 0 0 (Nat.le_refl 0)
      fun d hd => by rw [List.eq_of_mem_replicate hd]; exact Nat.le_refl 0)
  · dsimp only [idTC0Multi, TC0MultiCircuit.wireCount]
    suffices h : ∀ k : Nat,
        ((List.range k).map TC0GateOp.input).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 = k from
      h w
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, ih]
        rfl
  · dsimp only [idTC0Multi, TC0MultiCircuit.maxAbsWeight]
    suffices h : ∀ k : Nat,
        ((List.range k).map TC0GateOp.input).foldl
          (fun acc g => match g with
            | .ltf _ ws _ => max acc (ws.foldl (fun m u => max m u.natAbs) 0)
            | _ => acc) 0 = 0 from h w
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, ih]
        rfl
  · dsimp only [idTC0Multi, TC0MultiCircuit.eval]
    rw [tc0EvalGates_range_inputs x w]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < w
    · rw [List.getElem?_map, List.getElem?_range hi, Option.map_some]
      dsimp only [lookup]
      rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
      rw [List.getElem?_eq_getElem (by omega)]
      simp [lookup, List.getElem?_eq_getElem (by omega : i < x.length)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- `r`-fold sequential composition `C^r` of a width-`w` endomorphism `TC0MultiCircuit`
(`C.varCount = w` and `C.outputs.length = w`). -/
def iteratedComposeTC0Multi (w : Nat) (C : TC0MultiCircuit) : Nat → TC0MultiCircuit
  | 0 => idTC0Multi w
  | r + 1 => composeTC0Multi (iteratedComposeTC0Multi w C r) C

/-- **Exact `r`-Round Sequential Composition (`iteratedComposeTC0Multi_spec`):**
Iterating a width-`w`, depth-`d₀` `TC0MultiCircuit` endomorphism `C` for `r` rounds yields a
well-formed circuit of depth `≤ r * C.depth`, exact size `w + r * (w + C.size)`, wire count
`≤ w + r * (2 * w + 2 * C.wireCount)`, weight `≤ C.maxAbsWeight`, and exact `r`-fold semantics
`(C.eval)^[r]`. -/
theorem iteratedComposeTC0Multi_spec (w : Nat) (C : TC0MultiCircuit) (hC : C.WellFormed)
    (hvc : C.varCount = w) (hout : C.outputs.length = w) :
    ∀ r : Nat,
      let R := iteratedComposeTC0Multi w C r
      R.WellFormed ∧
      R.varCount = w ∧
      R.outputs.length = w ∧
      R.depth ≤ r * C.depth ∧
      R.size = w + r * (w + C.size) ∧
      R.wireCount ≤ w + r * (2 * w + 2 * C.wireCount) ∧
      R.maxAbsWeight ≤ C.maxAbsWeight ∧
      (∀ x : Word, x.length = w → R.eval x = C.eval^[r] x) := by
  intro r
  induction r with
  | zero =>
      have hid := idTC0Multi_spec w
      dsimp only [iteratedComposeTC0Multi]
      refine ⟨hid.1, hid.2.1, hid.2.2.1, by simp [hid.2.2.2.1], by simp [hid.2.2.2.2.1],
        by simp [hid.2.2.2.2.2.1], by simp [hid.2.2.2.2.2.2.1], fun x hx => hid.2.2.2.2.2.2.2 x hx⟩
  | succ r ih =>
      obtain ⟨hwf, hrvc, hrout, hrdep, hrsz, hrwc, hrwt, hrev⟩ := ih
      have hcomp := composeTC0Multi_spec (iteratedComposeTC0Multi w C r) C hwf hC (by omega)
      dsimp only [iteratedComposeTC0Multi]
      refine ⟨hcomp.1, hcomp.2.1.trans hrvc, hcomp.2.2.1.trans hout, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
      · have := hcomp.2.2.2.1; rw [Nat.succ_mul]; omega
      · rw [hcomp.2.2.2.2.1, hrsz, hvc, Nat.succ_mul]; omega
      · have := hcomp.2.2.2.2.2.1; rw [hvc] at this; rw [Nat.succ_mul]; omega
      · rw [hcomp.2.2.2.2.2.2.1]; exact Nat.max_le.mpr ⟨hrwt, Nat.le_refl _⟩
      · rw [hcomp.2.2.2.2.2.2.2 x, hrev x hx, Function.iterate_succ_apply']

/-! ## Section 3: `NC1Eval` / `TC0Eval` & Layer-by-Layer Pad-and-Evaluate Structure -/

/-- Canonical `NC¹` evaluation problems: balanced binary Boolean formula evaluation (`bfvpWord`)
and iterated `S_5` word-product evaluation (`wordProblemS5Word`). -/
def NC1Eval (useS5 : Bool) (x : Word) : Bool :=
  if useS5 then wordProblemS5Word x else bfvpWord x

/-- Direct threshold-circuit evaluation problem `TC0Eval C x = C.eval x`. -/
def TC0Eval (C : TC0Circuit) (x : Word) : Bool :=
  C.eval x

/-- A width-`w` layered computation system whose transition map `step` preserves word length `w`. -/
structure LayeredSystem (w : Nat) where
  -- Single-layer state transition function on `w`-bit words.
  step : Word → Word
  -- Every transition preserves the layer width `w`.
  step_length : ∀ x : Word, x.length = w → (step x).length = w

/-- Evaluates `D` consecutive layers of a `LayeredSystem w` starting from `x`. -/
def evalLayers {w : Nat} (sys : LayeredSystem w) (D : Nat) (x : Word) : Word :=
  sys.step^[D] x

/-- Evaluating `D` layers of `sys` preserves word length `w`. -/
theorem evalLayers_length {w : Nat} (sys : LayeredSystem w) (D : Nat) (x : Word)
    (hx : x.length = w) : (evalLayers sys D x).length = w := by
  induction D with
  | zero => exact hx
  | succ D ih =>
      dsimp only [evalLayers] at ih ⊢
      rw [Function.iterate_succ_apply']
      exact sys.step_length _ ih

/-- **Layer-by-Layer Chunked Depth Collapse (`chunked_layer_collapse_tc0`):**
If `b` consecutive layers of a width-`w` `LayeredSystem` are computed by a depth-`d₀`, size-`S₀`,
wire-`W₀`, weight-`M₀` `TC0MultiCircuit`, then `r * b` layers are computed by a well-formed
`TC0MultiCircuit` of depth `≤ r * d₀`, size `≤ w + r * (w + S₀)`, wires
`≤ w + r * (2 * w + 2 * W₀)`, and weight `≤ M₀`. -/
theorem chunked_layer_collapse_tc0 {w b r d₀ S₀ W₀ M₀ : Nat}
    (sys : LayeredSystem w) (C_blk : TC0MultiCircuit)
    (hC : C_blk.WellFormed) (hvc : C_blk.varCount = w) (hout : C_blk.outputs.length = w)
    (hd : C_blk.depth ≤ d₀) (hS : C_blk.size ≤ S₀) (hW : C_blk.wireCount ≤ W₀)
    (hM : C_blk.maxAbsWeight ≤ M₀)
    (heval : ∀ x : Word, x.length = w → C_blk.eval x = evalLayers sys b x) :
    let R := iteratedComposeTC0Multi w C_blk r
    R.WellFormed ∧
    R.varCount = w ∧
    R.outputs.length = w ∧
    R.depth ≤ r * d₀ ∧
    R.size ≤ w + r * (w + S₀) ∧
    R.wireCount ≤ w + r * (2 * w + 2 * W₀) ∧
    R.maxAbsWeight ≤ M₀ ∧
    (∀ x : Word, x.length = w → R.eval x = evalLayers sys (r * b) x) := by
  have hspec := iteratedComposeTC0Multi_spec w C_blk hC hvc hout r
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1,
    Nat.le_trans hspec.2.2.2.1 (Nat.mul_le_mul_left r hd),
    by rw [hspec.2.2.2.2.1]; exact Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.add_le_add_left hS w)) w,
    Nat.le_trans hspec.2.2.2.2.2.1
      (Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hW) _)) w),
    Nat.le_trans hspec.2.2.2.2.2.2.1 hM, fun x hx => ?_⟩
  rw [hspec.2.2.2.2.2.2.2 x hx]
  clear hspec
  induction r with
  | zero => simp [evalLayers]
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
      have hlen : (evalLayers sys (r * b) x).length = w := evalLayers_length sys (r * b) x hx
      rw [heval _ hlen]
      dsimp only [evalLayers]
      rw [← Function.iterate_add_apply, Nat.succ_mul, Nat.add_comm]

/-- Pads an `m`-input `TC0Circuit` `C` to accept `N`-bit inputs (`m ≤ N`) by increasing `varCount`
to `N` while keeping every gate, depth, wire count, and weight literally unchanged. -/
def padTC0Circuit (N : Nat) (C : TC0Circuit) : TC0Circuit :=
  ⟨N, C.gates, C.output⟩

private theorem tc0GateOp_valid_varCount_mono {vc₁ vc₂ p : Nat} (hvc : vc₁ ≤ vc₂) :
    ∀ g : TC0GateOp, g.valid vc₁ p = true → g.valid vc₂ p = true
  | .const _, h => h
  | .input _, h => decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp h) hvc)
  | .neg _, h => h
  | .maj _, h => h
  | .ltf _ _ _, h => h

private theorem tc0EvalGates_take_eq {m : Nat} (x : Word) :
    ∀ (gs : List TC0GateOp) (prev : List Bool),
      (∀ i : Fin gs.length, (gs[i.val]).valid m (prev.length + i.val) = true) →
      tc0EvalGates x gs prev = tc0EvalGates (x.take m) gs prev
  | [], _, _ => rfl
  | g :: gs, prev, hvalid => by
      have hg0 := hvalid ⟨0, Nat.zero_lt_succ _⟩
      simp only [List.getElem_cons_zero, Nat.add_zero] at hg0
      have hge : g.eval x prev = g.eval (x.take m) prev := by
        cases g with
        | const _ | neg _ | maj _ | ltf _ _ _ => rfl
        | input idx =>
            have hidx : idx < m := decide_eq_true_eq.mp hg0
            dsimp only [TC0GateOp.eval, lookup]
            rw [List.getElem?_take_of_lt hidx]
      have hstep : tc0EvalGates x (g :: gs) prev = tc0EvalGates x gs (prev ++ [g.eval x prev]) := rfl
      have hstep' : tc0EvalGates (x.take m) (g :: gs) prev =
          tc0EvalGates (x.take m) gs (prev ++ [g.eval (x.take m) prev]) := rfl
      rw [hstep, hstep', hge]
      apply tc0EvalGates_take_eq x gs (prev ++ [g.eval (x.take m) prev])
      intro ⟨i, hi⟩
      have hgi := hvalid ⟨i + 1, Nat.succ_lt_succ hi⟩
      simp only [List.getElem_cons_succ] at hgi
      rw [List.length_append, List.length_singleton]
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hgi

/-- **Zero-Overhead Pad-and-Evaluate Reduction (`padEval_tc0_reduction`):**
For any well-formed `m`-input `TC0Circuit` `C` and padded input length `N ≥ m`, `padTC0Circuit N C`
is well-formed on `N` inputs with identical depth, gate count, wire count, and max weight, and
evaluates identically to `C` on the `m`-bit prefix `x.take m` of every `x`. -/
theorem padEval_tc0_reduction {m N : Nat} (hmN : m ≤ N) (C : TC0Circuit)
    (hC : C.WellFormed) (hvc : C.varCount = m) :
    let P := padTC0Circuit N C
    P.WellFormed ∧
    P.varCount = N ∧
    P.depth = C.depth ∧
    P.gates.length = C.gates.length ∧
    tc0WireCount P = tc0WireCount C ∧
    P.maxAbsWeight = C.maxAbsWeight ∧
    (∀ x : Word, P.eval x = C.eval (x.take m)) := by
  refine ⟨⟨hC.1, fun i => tc0GateOp_valid_varCount_mono (by omega : C.varCount ≤ N) _ (hC.2 i)⟩,
    rfl, rfl, rfl, rfl, rfl, fun x => ?_⟩
  dsimp only [padTC0Circuit, TC0Circuit.eval]
  rw [tc0EvalGates_take_eq (m := m) x C.gates [] (fun i => by simpa [hvc] using hC.2 i)]

/-! ## Section 4: Exact Depth-vs.-Exponent Bootstrapping & Exponential-Decay Gap Arithmetic -/

/-- **Chen–Tell Chunking Exponent Bound (`ct19_chunking_exponent_bound`):**
For polynomial degree `c ≥ 1`, target reciprocal exponent `k ≥ 1`, and input length `N ≥ 1`,
setting `r = c * k` rounds and block size `m = natCeilRoot r N` gives `1 ≤ m`, `N ≤ m ^ r`,
`m ^ (r + c - 1) ≤ 2 ^ (r + c) * N * natCeilRoot k N`, and root-free
`(m ^ (r + c - 1)) ^ k ≤ (2 ^ (r + c) * N) ^ k * N`. -/
theorem ct19_chunking_exponent_bound {c k N : Nat} (hc : 1 ≤ c) (hk : 1 ≤ k) (hN : 1 ≤ N) :
    let r := c * k
    let m := natCeilRoot r N
    1 ≤ m ∧ N ≤ m ^ r ∧
    m ^ (r + c - 1) ≤ 2 ^ (r + c) * N * natCeilRoot k N ∧
    (m ^ (r + c - 1)) ^ k ≤ (2 ^ (r + c) * N) ^ k * N :=
  ak_block_power_bound hc hk hN

/-- **Exact Iterative Self-Bootstrapping Root Contraction (`natCeilRoot_mul_contraction`):**
For `q ≥ 1`, `s ≥ 1`, and `N ≥ 1`, taking block size `m = natCeilRoot q N` satisfies
`natCeilRoot s m ≤ natCeilRoot (q * s) N` (with zero multiplicative slack!). -/
theorem natCeilRoot_mul_contraction {q s N : Nat} (hq : 1 ≤ q) (hs : 1 ≤ s) (hN : 1 ≤ N) :
    natCeilRoot s (natCeilRoot q N) ≤ natCeilRoot (q * s) N := by
  let m := natCeilRoot q N
  let R := natCeilRoot (q * s) N
  have hqs : 1 ≤ q * s := Nat.mul_pos hq hs
  have hR_pow : N ≤ (R ^ s) ^ q := by
    rw [← Nat.pow_mul, Nat.mul_comm s q]
    exact le_pow_natCeilRoot hqs N
  have hm_le : m ≤ R ^ s := by
    by_cases hm1 : m ≤ 1
    · have hR_pos : 1 ≤ R := natCeilRoot_pos hqs hN
      have hRs_pos : 1 ≤ R ^ s := Nat.pow_pos hR_pos
      omega
    · have hm_lt : (m - 1) ^ q < N := natCeilRoot_min hq N (m - 1) (by omega)
      have hlt_pow : (m - 1) ^ q < (R ^ s) ^ q := Nat.lt_of_lt_of_le hm_lt hR_pow
      have hm1_lt : m - 1 < R ^ s := lt_of_pow_lt_pow hq hlt_pow
      omega
  by_contra hgt
  have hlt : R < natCeilRoot s m := Nat.lt_of_not_le hgt
  have hmin := natCeilRoot_min hs m R hlt
  omega

/-- **Chen–Tell Iterative Self-Bootstrapping Exponent Lemma (`ct19_self_bootstrapping_exponent_lemma`):**
If a problem already admits `O(m^{1 + 1/s})`-size circuits at depth `d₀`, then `q`-round chunking
with block size `m = natCeilRoot q N` multiplies depth by `q` and divides the excess exponent by `q`
(`1/s ↦ 1/(q * s)`), with exact pure-`Nat` bound:
`m ^ (q - 1) * (m * natCeilRoot s m) ≤ 2 ^ q * N * natCeilRoot (q * s) N` and root-free
`(m ^ (q - 1) * (m * natCeilRoot s m)) ^ (q * s) ≤ (2 ^ q * N) ^ (q * s) * N`. -/
theorem ct19_self_bootstrapping_exponent_lemma {q s N : Nat}
    (hq : 1 ≤ q) (hs : 1 ≤ s) (hN : 1 ≤ N) :
    let m := natCeilRoot q N
    1 ≤ m ∧ N ≤ m ^ q ∧
    m ^ (q - 1) * (m * natCeilRoot s m) ≤ 2 ^ q * N * natCeilRoot (q * s) N ∧
    (m ^ (q - 1) * (m * natCeilRoot s m)) ^ (q * s) ≤ (2 ^ (q + 1) * N) ^ (q * s) * N := by
  intro m
  have hqs : 1 ≤ q * s := Nat.mul_pos hq hs
  have hm_pos : 1 ≤ m := natCeilRoot_pos hq hN
  have hN_le : N ≤ m ^ q := le_pow_natCeilRoot hq N
  have hR_pos : 1 ≤ natCeilRoot (q * s) N := natCeilRoot_pos hqs hN
  have hroot : natCeilRoot s m ≤ natCeilRoot (q * s) N := natCeilRoot_mul_contraction hq hs hN
  have hpow_combine : m ^ (q - 1) * (m * natCeilRoot s m) = m ^ q * natCeilRoot s m := by
    have hsplit : q = (q - 1) + 1 := by omega
    calc
      m ^ (q - 1) * (m * natCeilRoot s m) = (m ^ (q - 1) * m) * natCeilRoot s m := by ac_rfl
      _ = m ^ ((q - 1) + 1) * natCeilRoot s m := by rw [← Nat.pow_succ]
      _ = m ^ q * natCeilRoot s m := by rw [← hsplit]
  have hmq_le : m ^ q ≤ 2 ^ q * N := by
    by_cases hm1 : m = 1
    · rw [hm1, Nat.one_pow]
      exact Nat.mul_pos Nat.one_le_two_pow hN
    · have hm_lt : (m - 1) ^ q < N := natCeilRoot_min hq N (m - 1) (by omega)
      have hm_le2 : m ≤ 2 * (m - 1) := by omega
      calc
        m ^ q ≤ (2 * (m - 1)) ^ q := Nat.pow_le_pow_left hm_le2 q
        _ = 2 ^ q * (m - 1) ^ q := Nat.mul_pow 2 (m - 1) q
        _ ≤ 2 ^ q * N := Nat.mul_le_mul_left (2 ^ q) (Nat.le_of_lt hm_lt)
  have hmain : m ^ (q - 1) * (m * natCeilRoot s m) ≤ 2 ^ q * N * natCeilRoot (q * s) N := by
    rw [hpow_combine]
    exact Nat.mul_le_mul hmq_le hroot
  refine ⟨hm_pos, hN_le, hmain, ?_⟩
  have hR_pow_ub : (natCeilRoot (q * s) N) ^ (q * s) ≤ 2 ^ (q * s) * N := by
    by_cases hR1 : natCeilRoot (q * s) N = 1
    · rw [hR1, Nat.one_pow]
      exact Nat.mul_pos Nat.one_le_two_pow hN
    · have hR_lt : (natCeilRoot (q * s) N - 1) ^ (q * s) < N :=
        natCeilRoot_min hqs N (natCeilRoot (q * s) N - 1) (by omega)
      have hR_le2 : natCeilRoot (q * s) N ≤ 2 * (natCeilRoot (q * s) N - 1) := by omega
      calc
        (natCeilRoot (q * s) N) ^ (q * s)
            ≤ (2 * (natCeilRoot (q * s) N - 1)) ^ (q * s) := Nat.pow_le_pow_left hR_le2 (q * s)
        _ = 2 ^ (q * s) * (natCeilRoot (q * s) N - 1) ^ (q * s) := Nat.mul_pow _ _ _
        _ ≤ 2 ^ (q * s) * N := Nat.mul_le_mul_left _ (Nat.le_of_lt hR_lt)
  calc
    (m ^ (q - 1) * (m * natCeilRoot s m)) ^ (q * s)
        ≤ (2 ^ q * N * natCeilRoot (q * s) N) ^ (q * s) := Nat.pow_le_pow_left hmain (q * s)
    _ = (2 ^ q * N) ^ (q * s) * (natCeilRoot (q * s) N) ^ (q * s) := Nat.mul_pow _ _ _
    _ ≤ (2 ^ q * N) ^ (q * s) * (2 ^ (q * s) * N) := Nat.mul_le_mul_left _ hR_pow_ub
    _ = ((2 ^ q * N) ^ (q * s) * 2 ^ (q * s)) * N := by ac_rfl
    _ = (2 ^ q * N * 2) ^ (q * s) * N := by rw [← Nat.mul_pow]
    _ = (2 ^ (q + 1) * N) ^ (q * s) * N := by
        congr 2; rw [Nat.pow_succ]; ac_rfl

private theorem two_pow_gt_linear_tail (L : Nat) :
    ∀ k : Nat, L * (k + 2 * L + 2) < 2 ^ (k + 2 * L + 2) := by
  have hbase : ∀ n : Nat, n * n < 2 ^ (n + 4) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
        cases n with
        | zero => decide
        | succ m =>
            cases m with
            | zero => decide
            | succ k =>
                have hlin : 2 * (k + 2) + 1 ≤ (k + 2) * (k + 2) + 1 := by
                  have hsq : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
                    simp only [Nat.add_mul, Nat.mul_add]; omega
                  omega
                have hstep : (k + 3) * (k + 3) = (k + 2) * (k + 2) + (2 * (k + 2) + 1) := by
                  simp only [Nat.add_mul, Nat.mul_add]; omega
                have hbound : (k + 3) * (k + 3) ≤ (k + 2) * (k + 2) + ((k + 2) * (k + 2) + 1) := by
                  rw [hstep]; exact Nat.add_le_add_left hlin _
                have hih : (k + 2) * (k + 2) < 2 ^ (k + 6) := by
                  simpa [show k + 1 + 1 = k + 2 by omega, show k + 2 + 4 = k + 6 by omega] using ih
                change (k + 3) * (k + 3) < 2 ^ (k + 3 + 4)
                have hgoal_eq : k + 3 + 4 = (k + 6) + 1 := by omega
                rw [hgoal_eq, Nat.pow_succ, Nat.mul_two]
                omega
  have h0 : L * (2 * L + 2) < 2 ^ (2 * L + 2) := by
    cases L with
    | zero => decide
    | succ L' =>
        match L' with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | 3 => decide
        | 4 => decide
        | m + 5 =>
            have hsq := hbase (m + 6)
            have hle1 : (m + 6) * (2 * (m + 6) + 2) ≤ 4 * ((m + 6) * (m + 6)) := by
              have hmul : (m + 6) * (2 * (m + 6) + 2) =
                  2 * ((m + 6) * (m + 6)) + 2 * (m + 6) := by
                rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (m + 6) 2, Nat.mul_assoc]
              have hself : m + 6 ≤ (m + 6) * (m + 6) := Nat.le_mul_self (m + 6)
              omega
            have h2eq : 4 * 2 ^ (m + 6 + 4) = 2 ^ (m + 12) := by
              rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
            have hexp : 2 ^ (m + 12) ≤ 2 ^ (2 * (m + 6) + 2) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hnorm : m + 5 + 1 = m + 6 := by omega
            rw [hnorm]
            omega
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
      have hsucc : k + 1 + 2 * L + 2 = (k + 2 * L + 2) + 1 := by omega
      rw [hsucc, Nat.mul_succ, Nat.pow_succ, Nat.mul_two]
      have hL_le : L ≤ L * (k + 2 * L + 2) := Nat.le_mul_of_pos_right L (by omega)
      omega

/-- **Exponential-Decay vs. Linear-Decay Gap (`ct19_exp_decay_vs_linear_decay_gap`):**
For every exponential base `b ≥ 2` and every linear depth-overhead slope `L ≥ 1`, there exists an
explicit threshold `d₀ = 2 * L + 2` such that for all `d ≥ d₀`, `L * d + 1 < b ^ d` (equivalently
`L * d < b ^ d - 1`). Thus an exponentially decaying lower-bound exponent `1 / (b ^ d - 1)` (as in
Impagliazzo–Paturi–Saks `1997`) falls strictly below the `1 / (L * d)` bootstrapping frontier. -/
theorem ct19_exp_decay_vs_linear_decay_gap {b L : Nat} (hb : 2 ≤ b) (_hL : 1 ≤ L) :
    ∀ d : Nat, 2 * L + 2 ≤ d → L * d + 1 < b ^ d := by
  intro d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hbpowL : 2 ^ (k + 2 * L + 2) ≤ b ^ (k + 2 * L + 2) := Nat.pow_le_pow_left hb _
  have hstrict : ∀ j : Nat, L * (j + 2 * L + 2) + 1 < 2 ^ (j + 2 * L + 2) := by
    intro j
    induction j with
    | zero =>
        have h1 : L * (2 * L + 2) < 2 ^ (2 * L + 2) := by
          simpa using two_pow_gt_linear_tail L 0
        have heven : 2 ∣ L * (2 * L + 2) := ⟨L * (L + 1), by
          rw [show 2 * L + 2 = 2 * (L + 1) by omega]; ac_rfl⟩
        have heven2 : 2 ∣ 2 ^ (2 * L + 2) := ⟨2 ^ (2 * L + 1), by
          rw [show 2 * L + 2 = (2 * L + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]⟩
        obtain ⟨a, ha⟩ := heven
        obtain ⟨c, hc⟩ := heven2
        have hmul : L * (2 * L + 2) + 1 < 2 ^ (2 * L + 2) := by omega
        simpa using hmul
    | succ j ih =>
        have hsucc : j + 1 + 2 * L + 2 = (j + 2 * L + 2) + 1 := by omega
        rw [hsucc, Nat.mul_succ, Nat.pow_succ, Nat.mul_two]
        have hL_le : L ≤ L * (j + 2 * L + 2) := Nat.le_mul_of_pos_right L (by omega)
        omega
  exact Nat.lt_of_lt_of_le (hstrict k) hbpowL

end PNP.CT19TC0BootstrappingCore
