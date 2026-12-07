/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StructuredPHPCore
import PNP.RamseyBoundedArithAndTFNP
import PNP.ProofComplexityGenerators

/-!
# Krajíček Pullback Reductions, Binary-Tree Iteration, & Iterability ⇒ Hard `DomSet` Tautologies

This module formalizes the pullback reductions, search-problem reductions, tree/DAG iteration
games, and iterability-to-hardness theorem of Jan Krajíček,
*Structured Pigeonhole Principle, Search Problems and Hard Tautologies*
(*The Journal of Symbolic Logic* 70(2):619–630, 2005, `doi:10.2178/jsl/1120224731`):

1. **Section 1 — Krajíček's Pullback Principle & Circuit-Level Structure Composition:**
   - Formalizes hereditary forbidden-pattern properties `ForbidsPattern R k Φ` and general
     relational pullbacks `pullbackRelStruct R f tie`, proving unconditionally that any
     `k`-tuple realizing `Φ` in `f^* R` forces a collision `f (xs i) = f (xs j)` (`i ≠ j`)
     (`pullback_witness_forces_collision`).
   - Formalizes exact Boolean-circuit composition `circuitPullbackStruct g R` pulling back an
     `ExpStruct m` along a `CircuitPullbackMap n m` in `2 * g.gates.length + R.gates.length`
     gates (`circuitPullbackStruct_evalRel`).
2. **Section 2 — Search-Problem Reductions (`WPHP → Ramsey`, `dWPHP → DomSet`, `WPHP → Order`):**
   - `wphp_collision_reduces_to_ramsey`: for `k ≥ 4`, `2 * k ≤ M_bits`, and `N_bits ≤ k / 2`,
     exhibits a `(k, k)`-Ramsey-free template graph `H` on `{0,1}^{N_bits}` such that for every
     compressing map `f : Fin (2 ^ M_bits) → Fin (2 ^ N_bits)`, `pullbackGraph (graphEdge H) f`
     admits a `k`-Ramsey witness and every monochromatic `k`-set constructively yields an ordered
     collision `u < v` with `f u = f v`.
   - `dwphp_nonimage_reduces_to_domset` and `dwphp_bits_reduces_to_domset`: pulling back an
     Erdős (1963) paradoxical tournament `T` on `Fin M` (`M ≥ paradoxThreshold n`) along any map
     `g : Fin (2 ^ n) → Fin M` (injective or not!) produces a tournament on `Fin (2 ^ n)` whose
     `≤ n`-vertex dominating set `D` always yields an undefeated vertex `b : Fin M` outside the
     range of `g` (`∀ x, g x ≠ b`).
   - `wphp_collision_reduces_to_linear_order`: pulling back `linearOrderRel M` along any
     `f : Fin N → Fin M` with `M < N` exposes a collision on any `(M + 1)`-element subset.
3. **Section 3 — Binary-Tree Iteration (`treeIterMap`, `treeIterTauCNF`) & `IsIterable P g`:**
   - Formalizes depth-`d` binary-tree iteration `treeIterMap G n d` of a doubling circuit map
     `G : {0,1}^n → {0,1}^{2n}` (`n ↦ 2^d · n`), its gate-free bottom-up Student `treeIterStudent`,
     and the exact game equivalence `treeIterTauCNF_unsat_iff` (`(2^d - 1)` rounds).
   - Formalizes iterability `IsIterable P g` (Krajíček 2005 §2), proving `isIterable_iff_iterHardFor`,
     `isIterable_implies_hardFor`, `isIterable_implies_iterTau_hard`,
     `isIterable_implies_treeIter_hard`, and downward transfer `isIterable_of_pSimulates`.
4. **Section 4 — Structured `DomSet(g)` Tautologies & `hard_domset_of_iterable_map`:**
   - Defines `domSetGenCNF G T` as the pullback tournament dominating-set CNF of a generator
     circuit `G` against a tournament `T`, proves unconditional unsatisfiability
     (`domSetGenCNF_unsat`), and establishes Krajíček's **Iterability ⇒ Hard Tournament Tautology
     Theorem** (`hard_domset_of_iterable_map`, `hard_domset_of_hard_gen`) under explicit,
     transparent proof-system simulation interfaces (`DomSetIterSimulation`, `DomSetTauSimulation`).

## Scope & Honesty Note

Sections 1–3 and the unsatisfiability / search-problem reductions of Section 4 are proved
unconditionally. The proof-size lower bounds `hard_domset_of_iterable_map` and
`hard_domset_of_hard_gen` are explicitly conditional on `IsIterable P g` (or `HardFor P g`) and
the explicit propositional simulation interface `DomSetIterSimulation P g T` (or
`DomSetTauSimulation P g T`).

## References

- Jan Krajíček, *Structured pigeonhole principle, search problems and hard tautologies*,
  The Journal of Symbolic Logic 70(2):619–630, 2005, `doi:10.2178/jsl/1120224731`.
- Jan Krajíček, *Dual weak pigeonhole principle, pseudo-surjective functions, and provability
  of circuit lower bounds*, The Journal of Symbolic Logic 69(1):265–286, 2004.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekPullbackAndIterability

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.PropositionalRamseyCore
open PNP.RamseyBoundedArithAndTFNP
open PNP.ImplicitProofs
open PNP.StructuredPHP
open PNP.ProofComplexityGenerators
open PNP.RangeAvoidanceAndNktAsymmetry hiding Word
open PNP.OracleCircuit (lookup)
open PNP.NearMaxCircuitAndLinearBounds (lookup_eq_getElem lookup_append_left_lt)

/-! ## Section 1: Krajíček's Pullback Principle & Circuit-Level Composition -/

/-- A relational structure `R : RelStruct M` **forbids pattern `Φ` of arity `k`** if no injective
`k`-tuple `ys : Fin k → Fin M` induces a sub-relation satisfying `Φ`. -/
def ForbidsPattern {M : Nat} (R : RelStruct M) (k : Nat)
    (Φ : (Fin k → Fin k → Bool) → Prop) : Prop :=
  ∀ ys : Fin k → Fin M, Function.Injective ys → ¬ Φ (fun i j => R.rel (ys i) (ys j))

/-- General relational pullback `f^* R` on `Fin N` with collision tie-breaker `tie`:
uses `R.rel (f u) (f v)` whenever `f u ≠ f v`, and `tie u v` when `f u = f v`. -/
def pullbackRelStruct {N M : Nat} (R : RelStruct M) (f : PullbackMap N M)
    (tie : Fin N → Fin N → Bool) : RelStruct N where
  rel := fun u v => if f u ≠ f v then R.rel (f u) (f v) else tie u v

/-- **Krajíček's General Pullback Principle (`pullback_witness_forces_collision`):**
If `R : RelStruct M` forbids a pattern `Φ` of size `k`, then for every map `f : Fin N → Fin M`,
every tie-breaker `tie` agreeing with `R` on the diagonal (`∀ u, tie u u = R.rel (f u) (f u)`),
and every `k`-tuple `xs : Fin k → Fin N` realizing `Φ` in `pullbackRelStruct R f tie`, there
exist distinct indices `i ≠ j` with `f (xs i) = f (xs j)`. -/
theorem pullback_witness_forces_collision {N M k : Nat} {R : RelStruct M}
    {Φ : (Fin k → Fin k → Bool) → Prop} (hforb : ForbidsPattern R k Φ)
    (f : PullbackMap N M) (tie : Fin N → Fin N → Bool)
    (hdiag : ∀ u : Fin N, tie u u = R.rel (f u) (f u))
    (xs : Fin k → Fin N)
    (hwit : Φ (fun i j => (pullbackRelStruct R f tie).rel (xs i) (xs j))) :
    ∃ i j : Fin k, i ≠ j ∧ f (xs i) = f (xs j) := by
  by_contra hno
  have hinj : Function.Injective (fun i => f (xs i)) := by
    intro i j hij
    by_contra hne
    exact hno ⟨i, j, hne, hij⟩
  have hrel : (fun i j => R.rel (f (xs i)) (f (xs j))) =
      (fun i j => (pullbackRelStruct R f tie).rel (xs i) (xs j)) := by
    funext i j
    by_cases hij : i = j
    · subst hij
      simp [pullbackRelStruct, hdiag]
    · have hne : f (xs i) ≠ f (xs j) := fun heq => hij (hinj heq)
      simp [pullbackRelStruct, hne]
  exact hforb (fun i => f (xs i)) hinj (hrel.symm ▸ hwit)

/-- Off-diagonal pattern predicate: depends only on pairs `(i, j)` with `i ≠ j`. -/
def OffDiagPattern {k : Nat} (Φ : (Fin k → Fin k → Bool) → Prop) : Prop :=
  ∀ A B : Fin k → Fin k → Bool, (∀ i j, i ≠ j → A i j = B i j) → (Φ A ↔ Φ B)

/-- **Off-Diagonal Krajíček Pullback Principle (`pullback_offdiag_witness_forces_collision`):**
For any off-diagonal pattern `Φ` forbidden by `R : RelStruct M` (such as `k`-cliques,
`k`-independent sets, or directed cycles), any `k`-tuple `xs : Fin k → Fin N` realizing `Φ` in
`pullbackRelStruct R f tie` must contain a collision `i ≠ j` with `f (xs i) = f (xs j)`. -/
theorem pullback_offdiag_witness_forces_collision {N M k : Nat} {R : RelStruct M}
    {Φ : (Fin k → Fin k → Bool) → Prop} (hoff : OffDiagPattern Φ)
    (hforb : ForbidsPattern R k Φ) (f : PullbackMap N M) (tie : Fin N → Fin N → Bool)
    (xs : Fin k → Fin N)
    (hwit : Φ (fun i j => (pullbackRelStruct R f tie).rel (xs i) (xs j))) :
    ∃ i j : Fin k, i ≠ j ∧ f (xs i) = f (xs j) := by
  by_contra hno
  have hinj : Function.Injective (fun i => f (xs i)) := by
    intro i j hij
    by_contra hne
    exact hno ⟨i, j, hne, hij⟩
  have hagree : ∀ i j : Fin k, i ≠ j →
      R.rel (f (xs i)) (f (xs j)) = (pullbackRelStruct R f tie).rel (xs i) (xs j) := by
    intro i j hij
    have hne : f (xs i) ≠ f (xs j) := fun heq => hij (hinj heq)
    simp [pullbackRelStruct, hne]
  exact hforb (fun i => f (xs i)) hinj ((hoff _ _ hagree).mpr hwit)

/-- Instantiate a raw gate list on input wires `inp : Fin k → Wire` placed starting at wire `next`. -/
def instRawGates (k next : Nat) (inp : Fin k → Wire) (gs : List Gate) : List Gate :=
  gs.map fun g => (remapWire k next inp g.1, remapWire k next inp g.2)

/-- Length of `instRawGates` equals the original gate count. -/
@[simp] theorem instRawGates_length (k next : Nat) (inp : Fin k → Wire) (gs : List Gate) :
    (instRawGates k next inp gs).length = gs.length := by
  simp [instRawGates]

/-- Exact evaluation of a wire after instantiating a gate list on bounded input wires `inp`. -/
theorem instRawGates_eval {k : Nat} (gs : List Gate) (inp : Fin k → Wire) (ws : List Bool)
    (hinp : ∀ i, (inp i).Bounded ws.length) (x : Wire) :
    (remapWire k ws.length inp x).eval (evalGates ws (instRawGates k ws.length inp gs)) =
      x.eval (evalGates (List.ofFn fun i => (inp i).eval ws) gs) := by
  have I0 : InstInv k ws.length inp ws (List.ofFn fun i => (inp i).eval ws) ws 0 := by
    refine ⟨by simp, by simp, fun i h => getD_ofFn _ i h, fun t => ?_, fun _ _ => rfl⟩
    rw [getD_ofFn_ge _ _ (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]; rfl
  exact (InstInv.run rfl hinp gs _ _ 0 I0).remap_eval rfl hinp x

/-- Clamped output wire specification for `instRawGates`: evaluates identically and stays bounded. -/
theorem instRawGates_outWire {k : Nat} (gs : List Gate) (inp : Fin k → Wire) (ws : List Bool)
    (hinp : ∀ i, (inp i).Bounded ws.length) (x : Wire) :
    (outWire k ws.length gs.length inp x).eval (evalGates ws (instRawGates k ws.length inp gs)) =
      x.eval (evalGates (List.ofFn fun i => (inp i).eval ws) gs) ∧
    (outWire k ws.length gs.length inp x).Bounded (ws.length + gs.length) := by
  refine ⟨?_, remapWire_bounded hinp (Wire.bounded_clamp _ x)⟩
  rw [outWire, instRawGates_eval gs inp ws hinp]
  have hl : (evalGates (List.ofFn fun i => (inp i).eval ws) gs).length = k + gs.length := by
    simp
  rw [← hl]
  exact Wire.eval_clamp_self _ x

/-- **Circuit-Level Relational Pullback (`circuitPullbackStruct`):**
Given a circuit-presented map `g : CircuitPullbackMap n m` and a circuit-compressed structure
`R : ExpStruct m`, composes two copies of `g` (on the `n`-bit inputs `u` and `v`) with `R`
in `2 * g.gates.length + R.gates.length` gates. -/
def circuitPullbackStruct {n m : Nat} (g : CircuitPullbackMap n m) (R : ExpStruct m) :
    ExpStruct n where
  gates :=
    let inU : Fin n → Wire := fun i => .var i.val true
    let inV : Fin n → Wire := fun i => .var (n + i.val) true
    let n1 := 2 * n + g.gates.length
    let n2 := n1 + g.gates.length
    let gU := instRawGates n (2 * n) inU g.gates
    let gV := instRawGates n n1 inV g.gates
    let outUV : Fin (2 * m) → Wire := fun j =>
      if h : j.val < m then
        outWire n (2 * n) g.gates.length inU (g.outs ⟨j.val, h⟩)
      else
        outWire n n1 g.gates.length inV (g.outs ⟨j.val - m, by omega⟩)
    gU ++ gV ++ instRawGates (2 * m) n2 outUV R.gates
  out :=
    let inU : Fin n → Wire := fun i => .var i.val true
    let inV : Fin n → Wire := fun i => .var (n + i.val) true
    let n1 := 2 * n + g.gates.length
    let n2 := n1 + g.gates.length
    let outUV : Fin (2 * m) → Wire := fun j =>
      if h : j.val < m then
        outWire n (2 * n) g.gates.length inU (g.outs ⟨j.val, h⟩)
      else
        outWire n n1 g.gates.length inV (g.outs ⟨j.val - m, by omega⟩)
    outWire (2 * m) n2 R.gates.length outUV R.out

/-- Gate count of `circuitPullbackStruct g R` equals `2 * g.gates.length + R.gates.length`. -/
theorem circuitPullbackStruct_size {n m : Nat} (g : CircuitPullbackMap n m) (R : ExpStruct m) :
    (circuitPullbackStruct g R).size = 2 * g.gates.length + R.gates.length := by
  simp [circuitPullbackStruct, ExpStruct.size]; omega

/-- **Exactness of Circuit-Level Pullback (`circuitPullbackStruct_evalRel`):**
Evaluating `circuitPullbackStruct g R` on `(u, v)` agrees identically with evaluating `R` on
`(g.evalFin u, g.evalFin v)`. -/
theorem circuitPullbackStruct_evalRel {n m : Nat} (g : CircuitPullbackMap n m) (R : ExpStruct m)
    (u v : Fin (2 ^ n)) :
    (circuitPullbackStruct g R).evalRel u v = R.evalRel (g.evalFin u) (g.evalFin v) := by
  dsimp only [ExpStruct.evalRel, circuitPullbackStruct]
  set ws0 := pairVertexList n u v with hws0
  have hl0 : ws0.length = 2 * n := pairVertexList_length n u v
  let inU : Fin n → Wire := fun i => .var i.val true
  let inV : Fin n → Wire := fun i => .var (n + i.val) true
  have hinU : ∀ i : Fin n, (inU i).Bounded ws0.length := fun i => by
    rw [hl0]; show i.val < 2 * n; omega
  have hinV0 : ∀ i : Fin n, (inV i).Bounded ws0.length := fun i => by
    rw [hl0]; show n + i.val < 2 * n; omega
  have hevU : (fun i : Fin n => (inU i).eval ws0) = vertexBits n u := by
    funext i
    show (ws0.getD i.val false == true) = vertexBits n u i
    rw [hws0, pairVertexList, getD_append_lt (by simp), getD_ofFn _ i.val i.isLt]
    simp
  have hevV0 : (fun i : Fin n => (inV i).eval ws0) = vertexBits n v := by
    funext i
    show (ws0.getD (n + i.val) false == true) = vertexBits n v i
    rw [hws0, pairVertexList]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp : (List.ofFn (vertexBits n u)).length ≤ n + i.val),
      List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some, beq_true]
  set ws1 := evalGates ws0 (instRawGates n (2 * n) inU g.gates) with hws1
  have hl1 : ws1.length = 2 * n + g.gates.length := by simp [ws1, hl0]
  have hinV1 : ∀ i : Fin n, (inV i).Bounded ws1.length := fun i =>
    (hinV0 i).mono (by omega)
  have hevV1 : (fun i : Fin n => (inV i).eval ws1) = vertexBits n v := by
    funext i
    rw [hws1, Wire.eval_evalGates (hinV0 i)]
    exact congrFun hevV0 i
  set ws2 := evalGates ws1 (instRawGates n (2 * n + g.gates.length) inV g.gates) with hws2
  have hl2 : ws2.length = 2 * n + g.gates.length + g.gates.length := by simp [ws2, hl1]
  let outUV : Fin (2 * m) → Wire := fun j =>
    if h : j.val < m then
      outWire n (2 * n) g.gates.length inU (g.outs ⟨j.val, h⟩)
    else
      outWire n (2 * n + g.gates.length) g.gates.length inV (g.outs ⟨j.val - m, by omega⟩)
  have houtUV_spec : ∀ j : Fin (2 * m),
      (outUV j).eval ws2 =
        (if h : j.val < m then vertexBits m (g.evalFin u) ⟨j.val, h⟩
         else vertexBits m (g.evalFin v) ⟨j.val - m, by omega⟩) ∧
      (outUV j).Bounded ws2.length := by
    intro j
    dsimp only [outUV]
    by_cases h : j.val < m
    · simp only [h, ↓reduceDIte]
      have hspec := instRawGates_outWire g.gates inU ws0 hinU (g.outs ⟨j.val, h⟩)
      rw [hl0] at hspec
      have hb1 : (outWire n (2 * n) g.gates.length inU (g.outs ⟨j.val, h⟩)).Bounded ws1.length := by
        rw [hl1]; exact hspec.2
      refine ⟨?_, hb1.mono (by omega)⟩
      rw [hws2, Wire.eval_evalGates hb1, hspec.1, hevU]
      simp [CircuitPullbackMap.evalFin]
    · simp only [h, ↓reduceDIte]
      have hspec := instRawGates_outWire g.gates inV ws1 hinV1 (g.outs ⟨j.val - m, by omega⟩)
      rw [hl1] at hspec
      refine ⟨?_, by rw [hl2]; exact hspec.2⟩
      rw [hws2, hspec.1, hevV1]
      simp [CircuitPullbackMap.evalFin]
  rw [evalGates_append, evalGates_append]
  have hfinal := instRawGates_outWire R.gates outUV ws2 (fun j => (houtUV_spec j).2) R.out
  rw [hl2] at hfinal
  rw [hfinal.1]
  have hlist : (List.ofFn fun j : Fin (2 * m) => (outUV j).eval ws2) =
      pairVertexList m (g.evalFin u) (g.evalFin v) := by
    apply List.ext_getElem
    · simp [pairVertexList]; omega
    · intro i hi1 hi2
      dsimp only [pairVertexList] at hi2 ⊢
      simp only [List.getElem_ofFn, (houtUV_spec ⟨i, by simpa using hi1⟩).1]
      by_cases h : i < m
      · simp only [h, ↓reduceDIte]
        rw [List.getElem_append_left (by simp [h])]
        simp
      · simp only [h, ↓reduceDIte]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
  rw [hlist]

/-! ## Section 2: Search-Problem Reductions (`WPHP → Ramsey`, `dWPHP → DomSet`, `WPHP → Order`) -/

/-- **Krajíček's `WPHP → Ramsey` Collision Reduction (`wphp_collision_reduces_to_ramsey`):**
For every `k ≥ 4`, `2 * k ≤ M_bits`, and `N_bits ≤ k / 2`, there exists a `(k, k)`-Ramsey-free
template graph `H` on `{0,1}^{N_bits}` such that for every compressing map
`f : Fin (2 ^ M_bits) → Fin (2 ^ N_bits)`:
1. The pullback graph `wphpPullbackAssign H f` on `2 ^ M_bits` vertices admits a verified
   `k`-Ramsey witness `w`, and
2. Every verified `k`-Ramsey witness `w` is an independent set (`w.color = false`) whose
   collision scan `findCollisionInList f w.verts` constructively returns an ordered collision
   `u < v` with `f u = f v`. -/
theorem wphp_collision_reduces_to_ramsey {k M_bits N_bits : Nat} (hk : 4 ≤ k)
    (hM : 2 * k ≤ M_bits) (hN : N_bits ≤ k / 2) :
    ∃ H : Assignment (ramseyNumVars (2 ^ N_bits)),
      (diagRamseyCNF k (2 ^ N_bits)).eval H = true ∧
      ∀ f : Fin (2 ^ M_bits) → Fin (2 ^ N_bits),
        (∃ w : QueryRamseyWitness (2 ^ M_bits),
          checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true) ∧
        ∀ w : QueryRamseyWitness (2 ^ M_bits),
          checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true →
          w.color = false ∧
          ∃ p : Fin (2 ^ M_bits) × Fin (2 ^ M_bits),
            findCollisionInList f w.verts = some p ∧
            p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2 := by
  have h4k : 4 ^ k ≤ 2 ^ M_bits := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hM
  have h2half : 2 ^ N_bits ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by decide) hN
  obtain ⟨H, hH, hall⟩ := erdos_wphp_collision_via_ramsey hk h4k h2half
  exact ⟨H, hH, fun f => ⟨(hall f).1, fun w hw => wphp_reduces_to_queryRamsey hH f hw⟩⟩

/-- **Krajíček's `dWPHP → DomSet` Non-Surjectivity Reduction (`dwphp_nonimage_reduces_to_domset`):**
For every `n ≥ 1` and every paradoxical tournament `T` on `Fin M` admitting no dominating set of
size `≤ n`, pulling `T` back along **any** map `g : Fin (2 ^ n) → Fin M` (injective or not)
produces a tournament `pullbackTournament T g` on `Fin (2 ^ n)` such that:
1. `pullbackTournament T g` unconditionally has a duplicate-free dominating set `D` of size `≤ n`;
2. For **every** dominating set `D` of `pullbackTournament T g` of length `≤ n`, there exists a
   vertex `b : Fin M` undefeated by `D.map g` in `T`, and **every** such vertex `b` lies strictly
   outside the range of `g` (`∀ x : Fin (2 ^ n), g x ≠ b`). -/
theorem dwphp_nonimage_reduces_to_domset {n M : Nat} (hn : 1 ≤ n)
    {T : Fin M → Fin M → Bool} (hT : IsTournament T)
    (hpara : ∀ L : List (Fin M), L.length ≤ n → ¬ IsDominatingSet T L)
    (g : Fin (2 ^ n) → Fin M) :
    IsTournament (pullbackTournament T g) ∧
    (∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length ≤ n ∧
      IsDominatingSet (pullbackTournament T g) D) ∧
    ∀ D : List (Fin (2 ^ n)), D.length ≤ n → IsDominatingSet (pullbackTournament T g) D →
      (∃ b : Fin M, b ∉ D.map g ∧ ∀ u ∈ D, T (g u) b = false) ∧
      ∀ b : Fin M, b ∉ D.map g → (∀ u ∈ D, T (g u) b = false) →
        ∀ x : Fin (2 ^ n), g x ≠ b := by
  have hTg : IsTournament (pullbackTournament T g) := pullbackTournament_isTournament hT g
  refine ⟨hTg, tournament_domset_exists hn hTg, fun D hDlen hDdom => ⟨?_, ?_⟩⟩
  · have hnot : ¬ IsDominatingSet T (D.map g) := hpara (D.map g) (by simpa using hDlen)
    by_contra hnone
    apply hnot
    intro b
    by_cases hb : b ∈ D.map g
    · exact Or.inl hb
    · by_cases hex : ∃ u ∈ D, T (g u) b = true
      · obtain ⟨u, hu, hub⟩ := hex
        exact Or.inr ⟨g u, List.mem_map_of_mem hu, hub⟩
      · exfalso
        refine hnone ⟨b, hb, fun u hu => ?_⟩
        cases h : T (g u) b with
        | false => rfl
        | true => exact absurd ⟨u, hu, h⟩ hex
  · intro b hbnin hbeat x hgx
    rcases hDdom x with hxD | ⟨u, huD, hux⟩
    · exact hbnin (hgx ▸ List.mem_map_of_mem hxD)
    · have hne : g u ≠ g x := fun heq => hbnin (hgx ▸ heq ▸ List.mem_map_of_mem huD)
      dsimp only [pullbackTournament] at hux
      simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hux
      rw [hgx, hbeat u huD] at hux
      cases hux

/-- **Bit-Vector `dWPHP → DomSet` Reduction (`dwphp_bits_reduces_to_domset`):**
For every `n ≥ 1` and `m ≥ 3 * n + 4`, there exists a tournament `T` on `{0,1}^m` such that for
every stretching map `g : (Fin n → Bool) → (Fin m → Bool)`, pulling `T` back along `g` yields a
tournament on `{0,1}^n` whose `≤ n`-vertex dominating set always produces a non-image
`b : Fin m → Bool` (`∀ x, g x ≠ b`). -/
theorem dwphp_bits_reduces_to_domset {n m : Nat} (hn : 1 ≤ n) (hm : 3 * n + 4 ≤ m) :
    ∃ T : Fin (2 ^ m) → Fin (2 ^ m) → Bool,
      IsTournament T ∧
      ∀ g : (Fin n → Bool) → (Fin m → Bool),
        let gf : Fin (2 ^ n) → Fin (2 ^ m) := fun u => bitsToVertex m (g (vertexBits n u))
        (∃ D : List (Fin (2 ^ n)), D.Nodup ∧ D.length ≤ n ∧
          IsDominatingSet (pullbackTournament T gf) D) ∧
        ∀ D : List (Fin (2 ^ n)), D.length ≤ n → IsDominatingSet (pullbackTournament T gf) D →
          ∃ b : Fin m → Bool, ∀ x : Fin n → Bool, g x ≠ b := by
  have hthresh : paradoxThreshold n ≤ 2 ^ m := by
    have h1 : 3 * n ^ 2 + 4 * n + 3 ≤ 2 ^ (2 * n + 4) := by
      clear hn hm
      induction n with
      | zero => decide
      | succ k ih =>
          have hstep : 2 ^ (2 * (k + 1) + 4) = 4 * 2 ^ (2 * k + 4) := by
            rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, Nat.pow_add]; ring
          rw [hstep]
          have h4 : 3 * (k + 1) ^ 2 + 4 * (k + 1) + 3 ≤ 4 * (3 * k ^ 2 + 4 * k + 3) := by nlinarith
          omega
    have h2 : paradoxThreshold n < 2 ^ (3 * n + 4) := by
      dsimp only [paradoxThreshold]
      have hk_lt : n < 2 ^ n := Nat.lt_two_pow_self
      have hsub : (3 * n ^ 2 + 4 * n + 2) * (2 ^ n - 1) ≤ (3 * n ^ 2 + 4 * n + 2) * 2 ^ n :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hsum : n + (3 * n ^ 2 + 4 * n + 2) * (2 ^ n - 1) < (3 * n ^ 2 + 4 * n + 3) * 2 ^ n := by
        have hlin : (3 * n ^ 2 + 4 * n + 3) * 2 ^ n = (3 * n ^ 2 + 4 * n + 2) * 2 ^ n + 2 ^ n := by
          ring
        omega
      have h3 : (3 * n ^ 2 + 4 * n + 3) * 2 ^ n ≤ 2 ^ (2 * n + 4) * 2 ^ n :=
        Nat.mul_le_mul_right _ h1
      have h4 : 2 ^ (2 * n + 4) * 2 ^ n = 2 ^ (3 * n + 4) := by
        rw [← Nat.pow_add]; congr 1; omega
      omega
    exact Nat.le_trans (Nat.le_of_lt h2) (Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨σ, hσ⟩ := erdos_paradoxical_tournament_exists hn hthresh
  refine ⟨tourEdge σ, tourEdge_isTournament σ, fun g => ?_⟩
  let gf : Fin (2 ^ n) → Fin (2 ^ m) := fun u => bitsToVertex m (g (vertexBits n u))
  obtain ⟨_, hdom, hred⟩ := dwphp_nonimage_reduces_to_domset hn (tourEdge_isTournament σ) hσ gf
  refine ⟨hdom, fun D hDlen hDdom => ?_⟩
  obtain ⟨⟨b, hbnin, hbeat⟩, hnon⟩ := hred D hDlen hDdom
  refine ⟨vertexBits m b, fun x hgx => ?_⟩
  have hgfx : gf (bitsToVertex n x) = b := by
    dsimp only [gf]
    rw [vertexBits_bitsToVertex, hgx, bitsToVertex_vertexBits]
  exact hnon b hbnin hbeat (bitsToVertex n x) hgfx

/-- **Linear-Order Pullback Collision Theorem (`wphp_collision_reduces_to_linear_order`):**
For any compressing map `f : Fin N → Fin M` with `M < N`, any duplicate-free list `S` of length
`M + 1` in `Fin N` contains a colliding pair `u ≠ v` with `f u = f v` (and in particular `Fin N`
contains `u.val < v.val` with `f u = f v`). -/
theorem wphp_collision_reduces_to_linear_order {N M : Nat} (f : Fin N → Fin M)
    {S : List (Fin N)} (hnd : S.Nodup) (hlen : M < S.length) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ f u = f v := by
  by_contra hno
  have hinj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u ≠ f v := fun u hu v hv hne hfeq =>
    hno ⟨u, hu, v, hv, hne, hfeq⟩
  have hnd_map : (S.map f).Nodup := by
    have haux : ∀ {L : List (Fin N)}, L.Nodup →
        (∀ u ∈ L, ∀ v ∈ L, u ≠ v → f u ≠ f v) → (L.map f).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons x xs ih =>
          intro hndL hinjL
          obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hndL
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd' (fun u hu v hv hne hfeq =>
            hinjL u (List.mem_cons_of_mem x hu) v (List.mem_cons_of_mem x hv) hne hfeq)⟩
          intro hm
          obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
          exact hinjL x List.mem_cons_self y (List.mem_cons_of_mem x hy)
            (fun heq => hx (heq ▸ hy)) hfy.symm
    exact haux hnd hinj
  have hsub : ∀ y ∈ S.map f, y ∈ List.finRange M := fun y _ => List.mem_finRange y
  have hle := nodup_length_le_of_subset (S.map f) (List.finRange M) hnd_map hsub
  simp only [List.length_map, List.length_finRange] at hle
  omega

/-! ## Section 3: Binary-Tree Iteration (`treeIterMap`, `treeIterTauCNF`) & `IsIterable` -/

/-- Number of internal nodes `2 ^ d - 1` of a complete binary tree of depth `d`. -/
def treeRounds : Nat → Nat
  | 0 => 0
  | d + 1 => 2 * treeRounds d + 1

/-- Closed form: `treeRounds d + 1 = 2 ^ d`. -/
theorem treeRounds_add_one : ∀ d : Nat, treeRounds d + 1 = 2 ^ d
  | 0 => rfl
  | d + 1 => by
      have ih := treeRounds_add_one d
      dsimp only [treeRounds]
      rw [Nat.pow_succ]; omega

/-- **Binary-tree iteration (`treeIterMap G n d x`):** iterates a doubling circuit map
`G : {0,1}^n → {0,1}^{2n}` along a complete binary tree of depth `d`, stretching `n` seed bits
to `2 ^ d * n` leaf bits by splitting each `2 * n`-bit output into left and right `n`-bit halves. -/
def treeIterMap (G : MultiOutputCircuit) (n : Nat) : Nat → Word → Word
  | 0, x => x
  | d + 1, x =>
      let y := evalMulti G x
      treeIterMap G n d (y.take n) ++ treeIterMap G n d (y.drop n)

/-- Length of `treeIterMap G n d x` equals `2 ^ d * n` whenever `G` outputs `2 * n` bits. -/
theorem treeIterMap_length (G : MultiOutputCircuit) (n : Nat) (hout : G.outputs.length = 2 * n) :
    ∀ (d : Nat) (x : Word), x.length = n → (treeIterMap G n d x).length = 2 ^ d * n
  | 0, x, hx => by simp [treeIterMap, hx]
  | d + 1, x, _ => by
      have hy : (evalMulti G x).length = 2 * n := (evalMulti_length G x).trans hout
      have hL : ((evalMulti G x).take n).length = n := by rw [List.length_take, hy]; omega
      have hR : ((evalMulti G x).drop n).length = n := by rw [List.length_drop, hy]; omega
      rw [treeIterMap, List.length_append, treeIterMap_length G n hout d _ hL,
        treeIterMap_length G n hout d _ hR, Nat.pow_succ]
      ring

/-- Every binary-tree iterate of depth `d ≥ 1` on `n ≥ 1` seed bits misses some `2 ^ d * n`-bit
word (by finite counting). -/
theorem treeIterMap_exists_non_image (G : MultiOutputCircuit) {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ b : Word, b.length = 2 ^ d * n ∧ ∀ x : Word, x.length = n → treeIterMap G n d x ≠ b := by
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  have hlt_exp : n < 2 ^ d * n := by
    have : 2 * n ≤ 2 ^ d * n := Nat.mul_le_mul_right n h2d
    omega
  have hlt : ((PNP.ConstructiveKarpLipton.wordsOfLen n).map (treeIterMap G n d)).length <
      (PNP.ConstructiveKarpLipton.wordsOfLen (2 ^ d * n)).length := by
    rw [List.length_map, PNP.ConstructiveKarpLipton.wordsOfLen_length,
      PNP.ConstructiveKarpLipton.wordsOfLen_length]
    exact two_pow_lt_two_pow hlt_exp
  obtain ⟨b, hb, hnot⟩ := PNP.ConstructiveKarpLipton.exists_not_mem_of_nodup_length_lt
    (PNP.ConstructiveKarpLipton.wordsOfLen_nodup (2 ^ d * n)) hlt
  refine ⟨b, (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff _ b).mp hb, fun x hx hxb => ?_⟩
  exact hnot (List.mem_map.mpr
    ⟨x, (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx, hxb⟩)

/-- Bottom-up post-order Student–Teacher strategy for depth-`d` binary-tree iteration:
in rounds `0 .. r - 1` challenges the left subtree, in rounds `r .. 2r - 1` challenges the right
subtree, and in the final round `2r` concatenates the two subtree roots. -/
def treeIterStrategy (n : Nat) : Nat → Word → List Word → Word
  | 0, _, _ => []
  | d + 1, b, pre =>
      let r := treeRounds d
      let half := 2 ^ d * n
      if pre.length < r then
        treeIterStrategy n d (b.take half) pre
      else if pre.length < r + r then
        treeIterStrategy n d (b.drop half) (pre.drop r)
      else
        let yL := if r = 0 then b.take n else pre.getD (r - 1) []
        let yR := if r = 0 then (b.drop n).take n else pre.getD (r + r - 1) []
        yL ++ yR

/-- Strengthened exact correspondence tracking the exact root word `x`:
`treeIterMap G n d x = b` iff there exists a refuting transcript `xs` of length `treeRounds d`
for `treeIterStrategy n d b` whose final element (when `d ≥ 1`) equals `x`! -/
private theorem treeIter_eq_iff_refuting_root (G : MultiOutputCircuit) (n : Nat)
    (hin : G.inLen = n) (hout : G.outputs.length = 2 * n) :
    ∀ (d : Nat) (b : Word), b.length = 2 ^ d * n →
      ∀ (x : Word), x.length = n →
        (treeIterMap G n d x = b ↔
          ∃ xs : List Word,
            RefutingTranscript G (treeRounds d) (treeIterStrategy n d b) xs ∧
            (d = 0 → x = b) ∧
            (0 < d → xs.getD (treeRounds d - 1) [] = x))
  | 0, b, hb, x, hx => by
      constructor
      · intro hxb
        exact ⟨[], ⟨rfl, fun _ h => absurd h List.not_mem_nil,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩,
          fun _ => hxb, fun h => absurd h (Nat.not_lt_zero _)⟩
      · rintro ⟨_, _, h0, _⟩
        exact h0 rfl
  | d + 1, b, hb, x, hx => by
      set r := treeRounds d with hr
      set half := 2 ^ d * n with hhalf
      have hble : half + half = b.length := by rw [hb, hhalf, Nat.pow_succ]; ring
      have hbtake : (b.take half).length = half := by rw [List.length_take]; omega
      have hbdrop : (b.drop half).length = half := by rw [List.length_drop]; omega
      have h2r : treeRounds (d + 1) = r + r + 1 := by dsimp only [treeRounds]; omega
      constructor
      · intro hxb
        have hy : (evalMulti G x).length = 2 * n := (evalMulti_length G x).trans hout
        have hyL : ((evalMulti G x).take n).length = n := by rw [List.length_take, hy]; omega
        have hyR : ((evalMulti G x).drop n).length = n := by rw [List.length_drop, hy]; omega
        have hLlen : (treeIterMap G n d ((evalMulti G x).take n)).length = half :=
          treeIterMap_length G n hout d _ hyL
        have hbL : treeIterMap G n d ((evalMulti G x).take n) = b.take half := by
          rw [← hxb, treeIterMap, List.take_left' hLlen]
        have hbR : treeIterMap G n d ((evalMulti G x).drop n) = b.drop half := by
          rw [← hxb, treeIterMap, List.drop_left' hLlen]
        obtain ⟨xsL, ⟨hL_len, hL_ws, hL_ref⟩, hL0, hLpos⟩ :=
          (treeIter_eq_iff_refuting_root G n hin hout d (b.take half) hbtake _ hyL).mp hbL
        obtain ⟨xsR, ⟨hR_len, hR_ws, hR_ref⟩, hR0, hRpos⟩ :=
          (treeIter_eq_iff_refuting_root G n hin hout d (b.drop half) hbdrop _ hyR).mp hbR
        have hL_len' : xsL.length = r := hL_len
        have hR_len' : xsR.length = r := hR_len
        let xs := xsL ++ xsR ++ [x]
        have hxs_len : xs.length = treeRounds (d + 1) := by
          simp only [xs, List.length_append, List.length_singleton, hL_len', hR_len', h2r]
        have hxs_last : xs.getD (treeRounds (d + 1) - 1) [] = x := by
          have hidx : treeRounds (d + 1) - 1 = (xsL ++ xsR).length := by
            simp [hL_len', hR_len', h2r]
          rw [hidx]; simp [xs, List.getD_eq_getElem?_getD]
        refine ⟨xs, ⟨hxs_len, ?_, ?_⟩, fun h => absurd h (Nat.succ_ne_zero d), fun _ => hxs_last⟩
        · intro z hz
          simp only [xs, List.mem_append, List.mem_singleton] at hz
          rcases hz with (hzL | hzR) | rfl
          · exact hL_ws z hzL
          · exact hR_ws z hzR
          · rw [hin]; exact hx
        · intro i hi
          rw [h2r] at hi
          by_cases h1 : i < r
          · have htake : xs.take i = xsL.take i := by
              rw [show xs = xsL ++ (xsR ++ [x]) by simp [xs, List.append_assoc],
                List.take_append_of_le_length (by omega)]
            have hget : xs.getD i [] = xsL.getD i [] := by
              simp only [List.getD_eq_getElem?_getD, xs, List.append_assoc,
                List.getElem?_append_left (by omega : i < xsL.length)]
            have hlen_t : (xs.take i).length = i := by rw [List.length_take, hxs_len, h2r]; omega
            rw [hget, treeIterStrategy]
            simp only [← hr, ← hhalf, hlen_t, h1, ↓reduceIte]
            rw [htake]
            exact hL_ref i h1
          · by_cases h2 : i < r + r
            · have hlen_t : (xs.take i).length = i := by
                rw [List.length_take, hxs_len, h2r]; omega
              have hdrop : (xs.take i).drop r = xsR.take (i - r) := by
                have hxs_eq : xs = xsL ++ (xsR ++ [x]) := by simp [xs, List.append_assoc]
                rw [hxs_eq, List.take_append, List.take_of_length_le (by omega : xsL.length ≤ i),
                  List.drop_left' hL_len', hL_len',
                  List.take_append_of_le_length (by omega : i - r ≤ xsR.length)]
              have hget : xs.getD i [] = xsR.getD (i - r) [] := by
                simp only [List.getD_eq_getElem?_getD, xs, List.append_assoc]
                rw [List.getElem?_append_right (by omega : xsL.length ≤ i), hL_len',
                  List.getElem?_append_left (by omega : i - r < xsR.length)]
              rw [hget, treeIterStrategy]
              simp only [← hr, ← hhalf, hlen_t, h1, h2, ↓reduceIte, hdrop]
              exact hR_ref (i - r) (by omega)
            · have hi_eq : i = r + r := by omega
              subst hi_eq
              have hlen_t : (xs.take (r + r)).length = r + r := by
                rw [List.length_take, hxs_len, h2r]; omega
              have htake_eq : xs.take (r + r) = xsL ++ xsR := by
                dsimp only [xs]; rw [List.take_left' (by simp [hL_len', hR_len'])]
              have hget : xs.getD (r + r) [] = x := by
                have := hxs_last; rwa [h2r, Nat.add_sub_cancel] at this
              rw [hget, treeIterStrategy]
              simp only [← hr, ← hhalf, hlen_t, Nat.lt_irrefl, ↓reduceIte,
                show ¬ r + r < r by omega]
              rw [htake_eq]
              cases hd : d with
              | zero =>
                  have hr0 : r = 0 := by rw [hr, hd]; rfl
                  have hL' : (evalMulti G x).take n = b.take n := by
                    simpa [hd, hhalf] using hL0 hd
                  have hR' : (evalMulti G x).drop n = (b.drop n).take n := by
                    have h1 : (evalMulti G x).drop n = b.drop n := by
                      simpa [hd, hhalf] using hR0 hd
                    rw [← h1, List.take_of_length_le (Nat.le_of_eq hyR)]
                  simp only [hr0, ↓reduceIte, ← hL', ← hR', List.take_append_drop]
              | succ d' =>
                  have hrne : r ≠ 0 := by rw [hr, hd, treeRounds]; omega
                  have hgetL : (xsL ++ xsR).getD (r - 1) [] = xsL.getD (r - 1) [] := by
                    simp only [List.getD_eq_getElem?_getD,
                      List.getElem?_append_left (by omega : r - 1 < xsL.length)]
                  have hgetR : (xsL ++ xsR).getD (r + r - 1) [] = xsR.getD (r - 1) [] := by
                    simp only [List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (by omega : xsL.length ≤ r + r - 1), hL_len']
                    congr 2; omega
                  simp only [hrne, ↓reduceIte, hgetL, hgetR]
                  rw [hr, hLpos (by omega), hRpos (by omega), List.take_append_drop]
      · rintro ⟨xs, ⟨hxs_len, hxs_ws, hxs_ref⟩, _, hlast⟩
        have hxs_last : xs.getD (r + r) [] = x := by
          have := hlast (Nat.succ_pos d); rwa [h2r, Nat.add_sub_cancel] at this
        have hxs_r_le : r ≤ xs.length := by rw [hxs_len, h2r]; omega
        have hxs_2r_le : r + r ≤ xs.length := by rw [hxs_len, h2r]; omega
        let xsL := xs.take r
        let xsR := (xs.drop r).take r
        have hL_len : xsL.length = r := by simp [xsL, hxs_r_le]
        have hR_len : xsR.length = r := by simp [xsR, List.length_drop]; omega
        have hL_ref : RefutingTranscript G r (treeIterStrategy n d (b.take half)) xsL := by
          refine ⟨hL_len, fun z hz => hxs_ws z (List.mem_of_mem_take hz), fun i hi => ?_⟩
          have hget : xsL.getD i [] = xs.getD i [] := by
            simp only [xsL, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
          have htk : xsL.take i = xs.take i := by
            simp only [xsL, List.take_take, Nat.min_eq_left (Nat.le_of_lt hi)]
          have h := hxs_ref i (by rw [h2r]; omega)
          have hlen_t : (xs.take i).length = i := by rw [List.length_take, hxs_len, h2r]; omega
          rw [treeIterStrategy] at h
          simp only [← hr, ← hhalf, hlen_t, hi, ↓reduceIte] at h
          rw [hget, htk]; exact h
        have hR_ref : RefutingTranscript G r (treeIterStrategy n d (b.drop half)) xsR := by
          refine ⟨hR_len, fun z hz => hxs_ws z (List.mem_of_mem_drop (List.mem_of_mem_take hz)),
            fun i hi => ?_⟩
          have hget : xsR.getD i [] = xs.getD (r + i) [] := by
            simp only [xsR, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte,
              List.getElem?_drop]
          have htk : xsR.take i = (xs.take (r + i)).drop r := by
            dsimp only [xsR]
            rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi), List.drop_take,
              Nat.add_sub_cancel_left]
          have h := hxs_ref (r + i) (by rw [h2r]; omega)
          have hlen_t : (xs.take (r + i)).length = r + i := by
            rw [List.length_take, hxs_len, h2r]; omega
          rw [treeIterStrategy] at h
          simp only [← hr, ← hhalf, hlen_t, show ¬ r + i < r by omega,
            show r + i < r + r by omega, ↓reduceIte] at h
          rw [hget, htk]; exact h
        have hroot_eq : evalMulti G x =
            (if r = 0 then b.take n else xs.getD (r - 1) []) ++
            (if r = 0 then (b.drop n).take n else xs.getD (r + r - 1) []) := by
          have h := hxs_ref (r + r) (by rw [h2r]; omega)
          have hlen_t : (xs.take (r + r)).length = r + r := by
            rw [List.length_take, hxs_len, h2r]; omega
          rw [hxs_last, treeIterStrategy] at h
          simp only [← hr, ← hhalf, hlen_t, Nat.lt_irrefl, show ¬ r + r < r by omega,
            ↓reduceIte] at h
          rw [h]
          by_cases hr0 : r = 0
          · simp [hr0]
          · simp only [hr0, ↓reduceIte]
            have hg1 : (xs.take (r + r)).getD (r - 1) [] = xs.getD (r - 1) [] :=
              getD_take_of_lt xs (by omega)
            have hg2 : (xs.take (r + r)).getD (r + r - 1) [] = xs.getD (r + r - 1) [] :=
              getD_take_of_lt xs (by omega)
            rw [hg1, hg2]
        by_cases hd0 : d = 0
        · have hr0 : r = 0 := by rw [hr, hd0]; rfl
          have hnb : b.length = 2 * n := by simpa [hd0] using hb
          simp only [hr0, ↓reduceIte] at hroot_eq
          have hL1 : (b.take n).length = n := by rw [List.length_take, hnb]; omega
          rw [treeIterMap, hroot_eq, List.take_left' hL1, List.drop_left' hL1, hd0]
          simp only [treeIterMap]
          have hdrop_eq : (b.drop n).take n = b.drop n :=
            List.take_of_length_le (by rw [List.length_drop, hnb]; omega)
          rw [hdrop_eq, List.take_append_drop]
        · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
          have hrpos : 0 < r := by
            have := treeRounds_add_one d
            have h2d : 2 ≤ 2 ^ d := by
              calc 2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hdpos
            omega
          have hrne : r ≠ 0 := by omega
          simp only [hrne, ↓reduceIte] at hroot_eq
          have hlen1 : (xs.getD (r - 1) []).length = n := by
            have hmem : xs.getD (r - 1) [] ∈ xs := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : r - 1 < xs.length)]
              exact List.getElem_mem _
            rw [← hin]; exact hxs_ws _ hmem
          have hlen2 : (xs.getD (r + r - 1) []).length = n := by
            have hmem : xs.getD (r + r - 1) [] ∈ xs := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : r + r - 1 < xs.length)]
              exact List.getElem_mem _
            rw [← hin]; exact hxs_ws _ hmem
          have hL_last : xsL.getD (r - 1) [] = xs.getD (r - 1) [] :=
            getD_take_of_lt xs (by omega)
          have hR_last : xsR.getD (r - 1) [] = xs.getD (r + r - 1) [] := by
            simp only [xsR, List.getD_eq_getElem?_getD, List.getElem?_take,
              show r - 1 < r by omega, ↓reduceIte, List.getElem?_drop]
            congr 2; omega
          have hmapL : treeIterMap G n d (xs.getD (r - 1) []) = b.take half := by
            refine (treeIter_eq_iff_refuting_root G n hin hout d (b.take half) hbtake _ hlen1).mpr
              ⟨xsL, hL_ref, fun h0 => absurd h0 hd0, fun _ => hL_last⟩
          have hmapR : treeIterMap G n d (xs.getD (r + r - 1) []) = b.drop half := by
            refine (treeIter_eq_iff_refuting_root G n hin hout d (b.drop half) hbdrop _ hlen2).mpr
              ⟨xsR, hR_ref, fun h0 => absurd h0 hd0, fun _ => hR_last⟩
          rw [treeIterMap, hroot_eq, List.take_left' hlen1, List.drop_left' hlen1, hmapL, hmapR,
            List.take_append_drop]

/-- **Binary-tree non-image equivalence (`treeIterMap_non_image_iff_kptWins`):**
A word `b` of length `2 ^ d * n` avoids the range of `treeIterMap G n d` iff `treeIterStrategy`
wins the `(2 ^ d - 1)`-round Student–Teacher game for `G`. -/
theorem treeIterMap_non_image_iff_kptWins (G : MultiOutputCircuit) (n : Nat)
    (hin : G.inLen = n) (hout : G.outputs.length = 2 * n) (d : Nat) {b : Word}
    (hb : b.length = 2 ^ d * n) :
    (∀ x : Word, x.length = n → treeIterMap G n d x ≠ b) ↔
      KPTWins G (treeRounds d) (treeIterStrategy n d b) := by
  rw [kptWins_iff_no_refuting_transcript]
  constructor
  · rintro hnon ⟨xs, htr⟩
    cases d with
    | zero =>
        exact hnon b (by simpa using hb) rfl
    | succ d' =>
        have hrpos : 0 < treeRounds (d' + 1) := by dsimp [treeRounds]; omega
        have hx_mem : xs.getD (treeRounds (d' + 1) - 1) [] ∈ xs := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [htr.1]; omega)]
          exact List.getElem_mem _
        have hx_len : (xs.getD (treeRounds (d' + 1) - 1) []).length = n := by
          rw [← hin]; exact htr.2.1 _ hx_mem
        have heq := (treeIter_eq_iff_refuting_root G n hin hout (d' + 1) b hb _ hx_len).mpr
          ⟨xs, htr, fun h => absurd h (Nat.succ_ne_zero d'), fun _ => rfl⟩
        exact hnon _ hx_len heq
  · intro hno x hx hxb
    obtain ⟨xs, htr, _, _⟩ :=
      (treeIter_eq_iff_refuting_root G n hin hout d b hb x hx).mp hxb
    exact hno ⟨xs, htr⟩

/-- Wire-level move function for the gate-free binary-tree Student. -/
def treeIterMove (n : Nat) : Nat → Word → Nat → Nat → Nat → StudentWire
  | 0, _, _, _, _ => .const false
  | d + 1, b, off, i, j =>
      let r := treeRounds d
      let half := 2 ^ d * n
      if i < off + r then
        treeIterMove n d (b.take half) off i j
      else if i < off + r + r then
        treeIterMove n d (b.drop half) (off + r) i j
      else if j < n then
        if r = 0 then .const (lookup b j)
        else .answer ((off + r - 1) * n + j)
      else
        if r = 0 then .const (lookup b (n + (j - n)))
        else .answer ((off + r + r - 1) * n + (j - n))

/-- **Gate-free binary-tree iteration Student (`treeIterStudent`):** implements `treeIterStrategy`
with zero gates (`gates := []`). -/
def treeIterStudent (n : Nat) (b : Word) (d : Nat) : Student where
  gates := []
  move := fun i j => treeIterMove n d b 0 i j

private theorem treeIterMove_eval (n : Nat) :
    ∀ (d : Nat) (b : Word) (off : Nat) (pre : List Word) (j : Nat),
      b.length = 2 ^ d * n →
      off ≤ pre.length →
      pre.length < off + treeRounds d →
      (∀ x ∈ pre, x.length = n) →
      j < 2 * n →
      (treeIterStudent n b d).wireVal (transcriptWord n pre) (treeIterMove n d b off pre.length j) =
        lookup (treeIterStrategy n d b (pre.drop off)) j
  | 0, _, off, pre, _, _, hle, hlt, _, _ => by
      dsimp only [treeRounds] at hlt; omega
  | d + 1, b, off, pre, j, hb, hle, hlt, hws, hj => by
      set r := treeRounds d with hr
      set half := 2 ^ d * n with hhalf
      have hble : half + half = b.length := by rw [hb, hhalf, Nat.pow_succ]; ring
      have hbtake : (b.take half).length = half := by rw [List.length_take]; omega
      have hbdrop : (b.drop half).length = half := by rw [List.length_drop]; omega
      have hdrop_len : (pre.drop off).length = pre.length - off := List.length_drop
      dsimp only [treeIterMove, treeIterStrategy]
      by_cases h1 : pre.length < off + r
      · have h1' : (pre.drop off).length < r := by rw [hdrop_len]; omega
        simp only [← hr, ← hhalf, h1, h1', ↓reduceIte]
        have ih := treeIterMove_eval n d (b.take half) off pre j hbtake hle h1 hws hj
        simpa [treeIterStudent, Student.wireVal] using ih
      · by_cases h2 : pre.length < off + r + r
        · have h1' : ¬ (pre.drop off).length < r := by rw [hdrop_len]; omega
          have h2' : (pre.drop off).length < r + r := by rw [hdrop_len]; omega
          simp only [← hr, ← hhalf, h1, h2, h1', h2', ↓reduceIte, List.drop_drop]
          have ih := treeIterMove_eval n d (b.drop half) (off + r) pre j hbdrop (by omega) h2 hws hj
          simpa [treeIterStudent, Student.wireVal] using ih
        · have h1' : ¬ (pre.drop off).length < r := by rw [hdrop_len]; omega
          have h2' : ¬ (pre.drop off).length < r + r := by rw [hdrop_len]; omega
          have hpre_eq : pre.length = off + r + r := by
            dsimp only [treeRounds] at hlt; omega
          simp only [← hr, ← hhalf, h1, h2, h1', h2', ↓reduceIte]
          have hlenL : (if r = 0 then b.take n else (pre.drop off).getD (r - 1) []).length = n := by
            by_cases hr0 : r = 0
            · simp only [hr0, ↓reduceIte, List.length_take]
              have hnb : n ≤ b.length := by
                have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
                rw [hb, Nat.pow_succ]; nlinarith
              omega
            · simp only [hr0, ↓reduceIte]
              have hlt1 : r - 1 < (pre.drop off).length := by rw [hdrop_len]; omega
              have hmem : (pre.drop off).getD (r - 1) [] ∈ pre := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]
                exact List.mem_of_mem_drop (List.getElem_mem hlt1)
              exact hws _ hmem
          by_cases hjn : j < n
          · simp only [hjn, ↓reduceIte]
            rw [lookup_append_left_lt (by rw [hlenL]; exact hjn)]
            by_cases hr0 : r = 0
            · simp only [hr0, ↓reduceIte, Student.wireVal, lookup_take_of_lt hjn]
            · simp only [hr0, ↓reduceIte, Student.wireVal]
              have hidx : (off + r - 1) * n + j < pre.length * n := by
                exact block_lt (by omega) hjn
              rw [lookup_transcriptWord, block_div hjn, block_mod hjn]
              simp only [hidx, decide_true, Bool.true_and]
              have hget : (pre.drop off).getD (r - 1) [] = pre.getD (off + r - 1) [] := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
                congr 2; omega
              rw [hget]
          · simp only [hjn, ↓reduceIte]
            have hjr : j - n < n := by omega
            have hR := lookup_append_right_add
              (if r = 0 then b.take n else (pre.drop off).getD (r - 1) [])
              (if r = 0 then (b.drop n).take n else (pre.drop off).getD (r + r - 1) [])
              (j - n)
            rw [hlenL, show n + (j - n) = j by omega] at hR
            rw [hR]
            by_cases hr0 : r = 0
            · simp only [hr0, ↓reduceIte, Student.wireVal, lookup_take_of_lt hjr, lookup_drop]
            · simp only [hr0, ↓reduceIte, Student.wireVal]
              have hidx : (off + r + r - 1) * n + (j - n) < pre.length * n :=
                block_lt (by omega) hjr
              rw [lookup_transcriptWord, block_div hjr, block_mod hjr]
              simp only [hidx, decide_true, Bool.true_and]
              have hget : (pre.drop off).getD (r + r - 1) [] = pre.getD (off + r + r - 1) [] := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
                congr 2; omega
              rw [hget]

/-- On fewer than `treeRounds d` well-formed answers, `treeIterStudent` computes `treeIterStrategy`. -/
theorem treeIterStudent_strategy (n : Nat) (b : Word) (d : Nat) (hb : b.length = 2 ^ d * n)
    (pre : List Word) (hpre : pre.length < treeRounds d) (hws : ∀ x ∈ pre, x.length = n) :
    (treeIterStudent n b d).strategy n (2 * n) pre = treeIterStrategy n d b pre := by
  have hlen : (treeIterStrategy n d b pre).length = 2 * n := by
    have haux : ∀ (d' : Nat) (b' : Word) (p' : List Word),
        b'.length = 2 ^ d' * n → p'.length < treeRounds d' → (∀ x ∈ p', x.length = n) →
        (treeIterStrategy n d' b' p').length = 2 * n := by
      intro d'
      induction d' with
      | zero => intro _ _ _ hp _; dsimp [treeRounds] at hp; omega
      | succ k ih =>
          intro b' p' hb' hp' hws'
          set r := treeRounds k with hr
          set half := 2 ^ k * n with hhalf
          have hble : half + half = b'.length := by rw [hb', hhalf, Nat.pow_succ]; ring
          dsimp only [treeIterStrategy]
          by_cases h1 : p'.length < r
          · simp only [← hr, ← hhalf, h1, ↓reduceIte]
            exact ih (b'.take half) p' (by rw [List.length_take]; omega) h1 hws'
          · by_cases h2 : p'.length < r + r
            · simp only [← hr, ← hhalf, h1, h2, ↓reduceIte]
              exact ih (b'.drop half) (p'.drop r) (by rw [List.length_drop]; omega)
                (by rw [List.length_drop]; omega) (fun x hx => hws' x (List.mem_of_mem_drop hx))
            · simp only [← hr, ← hhalf, h1, h2, ↓reduceIte]
              rw [List.length_append]
              have hL : (if r = 0 then b'.take n else p'.getD (r - 1) []).length = n := by
                by_cases hr0 : r = 0
                · simp only [hr0, ↓reduceIte, List.length_take]
                  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                  have hnb : n ≤ b'.length := by rw [hb', Nat.pow_succ]; nlinarith
                  omega
                · simp only [hr0, ↓reduceIte]
                  have hlt1 : r - 1 < p'.length := by omega
                  have hmem : p'.getD (r - 1) [] ∈ p' := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]
                    exact List.getElem_mem hlt1
                  exact hws' _ hmem
              have hR : (if r = 0 then (b'.drop n).take n else p'.getD (r + r - 1) []).length = n := by
                by_cases hr0 : r = 0
                · simp only [hr0, ↓reduceIte, List.length_take, List.length_drop]
                  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                  have hnb : 2 * n ≤ b'.length := by rw [hb', Nat.pow_succ]; nlinarith
                  omega
                · simp only [hr0, ↓reduceIte]
                  have hlt2 : r + r - 1 < p'.length := by omega
                  have hmem : p'.getD (r + r - 1) [] ∈ p' := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]
                    exact List.getElem_mem hlt2
                  exact hws' _ hmem
              rw [hL, hR]; omega
    exact haux d b pre hb hpre hws
  refine word_ext_lookup ?_ fun j hj => ?_
  · rw [Student.strategy, Student.candidate_length, hlen]
  · have hj' : j < 2 * n := by rwa [Student.strategy, Student.candidate_length] at hj
    rw [Student.strategy, lookup_candidate _ _ _ _ hj']
    have hev := treeIterMove_eval n d b 0 pre j hb (Nat.zero_le _) (by simpa using hpre) hws hj'
    simpa [treeIterStudent] using hev

/-- **The `τ`-formula of the depth-`d` binary-tree iterate (`treeIterTauCNF`):**
game CNF over `treeRounds d = 2 ^ d - 1` rounds asserting `b` lies in the range of
`treeIterMap G n d`. -/
def treeIterTauCNF (G : MultiOutputCircuit) (n : Nat) (b : Word) (d : Nat) :
    CNF (treeRounds d * blockWidth G (treeIterStudent n b d)) :=
  gameCNF (treeRounds d * blockWidth G (treeIterStudent n b d)) G (treeIterStudent n b d)
    (treeRounds d)

/-- **Exact semantic characterization of `treeIterTauCNF` (`treeIterTauCNF_unsat_iff`):**
`treeIterTauCNF G n b d` is unsatisfiable iff `b` lies outside the range of `treeIterMap G n d`. -/
theorem treeIterTauCNF_unsat_iff (G : MultiOutputCircuit) (n : Nat)
    (hin : G.inLen = n) (hout : G.outputs.length = 2 * n) (d : Nat) {b : Word}
    (hb : b.length = 2 ^ d * n) :
    (treeIterTauCNF G n b d).Unsatisfiable ↔
      ∀ x : Word, x.length = n → treeIterMap G n d x ≠ b := by
  rw [treeIterTauCNF, gameCNF_unsat_iff_kptWins G _ rfl,
    treeIterMap_non_image_iff_kptWins G n hin hout d hb, hin, hout]
  constructor
  · exact kptWins_congr fun pre hpre hws =>
      treeIterStudent_strategy n b d hb pre hpre (fun x hx => by rw [← hin]; exact hws x hx)
  · exact kptWins_congr fun pre hpre hws =>
      (treeIterStudent_strategy n b d hb pre hpre
        (fun x hx => by rw [← hin]; exact hws x hx)).symm

/-- **Iterability of a Map `g` for a Proof System `P` (`IsIterable P g`, Krajíček 2005 §2):**
A proof complexity generator `g : PCGen` is *iterable* for `P : CNFProofSystem` if `P` has no
polynomial-size refutations of any `k`-round Student–Teacher / iterated-`τ` game formula of `g`
for polynomial-size winning circuit Students. -/
def IsIterable (P : CNFProofSystem) (g : PCGen) : Prop :=
  IterHardFor P g

/-- Exact equivalence between `IsIterable P g` and `IterHardFor P g`. -/
theorem isIterable_iff_iterHardFor (P : CNFProofSystem) (g : PCGen) :
    IsIterable P g ↔ IterHardFor P g :=
  Iff.rfl

/-- Iterability implies standard generator hardness (`HardFor P g`, i.e., no short `P`-proofs of
`τ_b(g)`). -/
theorem isIterable_implies_hardFor {P : CNFProofSystem} {g : PCGen} (h : IsIterable P g) :
    HardFor P g :=
  iterHardFor_implies_hardFor h

/-- Iterability implies hardness of all `k`-fold chain iterates `iterTauCNF`. -/
theorem isIterable_implies_iterTau_hard {P : CNFProofSystem} {g : PCGen}
    (e : Nat → Nat) (hout : ∀ n, (g.circ n).outputs.length = e n + (g.circ n).inLen)
    (h : IsIterable P g) (k : Nat) :
    ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∀ b : Word,
      b.length = k * e n + (g.circ n).inLen →
      (∀ x : Word, x.length = (g.circ n).inLen → iterMap (g.circ n) (e n) k x ≠ b) →
      ∀ π : P.Proof (iterTauCNF (g.circ n) (e n) b k),
        c * (g.tauSize n + 1) ^ d < P.size π :=
  iterated_generator_hardness_amplification e hout h k

/-- Iterability implies hardness of all depth-`depth` binary-tree iterates `treeIterTauCNF` for
doubling generators (`outLen = 2 * inLen`). -/
theorem isIterable_implies_treeIter_hard {P : CNFProofSystem} {g : PCGen}
    (hout : ∀ n, (g.circ n).outputs.length = 2 * (g.circ n).inLen)
    (h : IsIterable P g) (depth : Nat) :
    ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → ∀ b : Word,
      b.length = 2 ^ depth * (g.circ n).inLen →
      (∀ x : Word, x.length = (g.circ n).inLen →
        treeIterMap (g.circ n) (g.circ n).inLen depth x ≠ b) →
      ∀ π : P.Proof (treeIterTauCNF (g.circ n) (g.circ n).inLen b depth),
        c * (g.tauSize n + 1) ^ d < P.size π := by
  intro c d
  obtain ⟨n₀, hn₀⟩ := h (treeRounds depth) c d
  refine ⟨n₀, fun n hn b hb hnon π => ?_⟩
  have hwin : KPTWins (g.circ n) (treeRounds depth)
      ((treeIterStudent (g.circ n).inLen b depth).strategy
        (g.circ n).inLen (g.circ n).outputs.length) := by
    have hunsat := (treeIterTauCNF_unsat_iff (g.circ n) (g.circ n).inLen rfl (hout n) depth hb).mpr
      hnon
    exact (gameCNF_unsat_iff_kptWins (g.circ n) _ rfl).mp hunsat
  exact hn₀ n hn (treeIterStudent (g.circ n).inLen b depth) _ rfl (Nat.zero_le _) hwin π

/-- Iterability transfers down along polynomial simulations (`Q ≥_p P`). -/
theorem isIterable_of_pSimulates {Q P : CNFProofSystem}
    (hsim : ProofComplexityGenerators.PSimulates Q P) {g : PCGen}
    (h : IsIterable Q g) : IsIterable P g := by
  obtain ⟨c, d, hsim⟩ := hsim
  intro k c₀ d₀
  obtain ⟨n₀, hn₀⟩ := h k (max c₀ (c * (c₀ + 1) ^ d)) (max d₀ (d₀ * d))
  refine ⟨n₀, fun n hn St N hN hSt hwin π => Nat.lt_of_not_le fun hle => ?_⟩
  obtain ⟨π', hπ'⟩ := hsim _ _ π
  have hT1 : 1 ≤ g.tauSize n + 1 := Nat.succ_pos _
  have hSt' : St.gates.length ≤ max c₀ (c * (c₀ + 1) ^ d) * (g.tauSize n + 1) ^ max d₀ (d₀ * d) := by
    calc St.gates.length
        ≤ c₀ * (g.tauSize n + 1) ^ d₀ := hSt
      _ ≤ max c₀ (c * (c₀ + 1) ^ d) * (g.tauSize n + 1) ^ d₀ :=
          Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      _ ≤ max c₀ (c * (c₀ + 1) ^ d) * (g.tauSize n + 1) ^ max d₀ (d₀ * d) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT1 (Nat.le_max_left _ _))
  have hlt := hn₀ n hn St N hN hSt' hwin π'
  have hTpow : 1 ≤ (g.tauSize n + 1) ^ d₀ := Nat.one_le_pow _ _ hT1
  have h1 : P.size π + 1 ≤ (c₀ + 1) * (g.tauSize n + 1) ^ d₀ := by
    rw [Nat.add_one_mul]; omega
  have h2 : (P.size π + 1) ^ d ≤ (c₀ + 1) ^ d * (g.tauSize n + 1) ^ (d₀ * d) :=
    calc (P.size π + 1) ^ d ≤ ((c₀ + 1) * (g.tauSize n + 1) ^ d₀) ^ d :=
          Nat.pow_le_pow_left h1 d
      _ = (c₀ + 1) ^ d * (g.tauSize n + 1) ^ (d₀ * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have h3 : Q.size π' ≤ max c₀ (c * (c₀ + 1) ^ d) * (g.tauSize n + 1) ^ max d₀ (d₀ * d) := by
    calc Q.size π' ≤ c * (P.size π + 1) ^ d := hπ'
      _ ≤ c * ((c₀ + 1) ^ d * (g.tauSize n + 1) ^ (d₀ * d)) := Nat.mul_le_mul_left c h2
      _ = (c * (c₀ + 1) ^ d) * (g.tauSize n + 1) ^ (d₀ * d) := (Nat.mul_assoc _ _ _).symm
      _ ≤ max c₀ (c * (c₀ + 1) ^ d) * (g.tauSize n + 1) ^ (d₀ * d) :=
          Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      _ ≤ max c₀ (c * (c₀ + 1) ^ d) * (g.tauSize n + 1) ^ max d₀ (d₀ * d) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT1 (Nat.le_max_right _ _))
  exact absurd hlt (Nat.not_lt.mpr h3)

/-! ## Section 4: Structured `DomSet(g)` Tautologies & `hard_domset_of_iterable_map` -/

/-- Convert a vertex `u : Fin (2 ^ n)` to its little-endian `n`-bit `Word`. -/
def vertexToWord (n : Nat) (u : Fin (2 ^ n)) : Word :=
  List.ofFn (vertexBits n u)

/-- Length of `vertexToWord n u` equals `n`. -/
@[simp] theorem vertexToWord_length (n : Nat) (u : Fin (2 ^ n)) :
    (vertexToWord n u).length = n := by
  simp [vertexToWord]

/-- Convert a `Word` to a vertex in `Fin (2 ^ m)` via its first `m` bits. -/
def wordToVertex (m : Nat) (w : Word) : Fin (2 ^ m) :=
  bitsToVertex m (fun j => w.getD j.val false)

/-- Round-trip: `wordToVertex n (vertexToWord n u) = u`. -/
@[simp] theorem wordToVertex_vertexToWord (n : Nat) (u : Fin (2 ^ n)) :
    wordToVertex n (vertexToWord n u) = u := by
  have hfun : (fun j : Fin n => (vertexToWord n u).getD j.val false) = vertexBits n u := by
    funext j; exact getD_ofFn (vertexBits n u) j.val j.isLt
  dsimp only [wordToVertex]
  rw [hfun]
  exact bitsToVertex_vertexBits n u

/-- Round-trip: `vertexToWord m (wordToVertex m w) = w` for any word `w` of length `m`. -/
theorem vertexToWord_wordToVertex {m : Nat} {w : Word} (hw : w.length = m) :
    vertexToWord m (wordToVertex m w) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi1 hi2
    simp only [vertexToWord, List.getElem_ofFn, wordToVertex, vertexBits_bitsToVertex,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Evaluate a `MultiOutputCircuit` `G` as a finite map
`Fin (2 ^ G.inLen) → Fin (2 ^ G.outputs.length)`. -/
def evalMultiToFin (G : MultiOutputCircuit) :
    Fin (2 ^ G.inLen) → Fin (2 ^ G.outputs.length) :=
  fun u => wordToVertex G.outputs.length (evalMulti G (vertexToWord G.inLen u))

/-- A vertex `b : Fin (2 ^ G.outputs.length)` avoids `evalMultiToFin G` iff `vertexToWord _ b`
is a range-avoidance solution (`IsAvoidSolution G`). -/
theorem avoid_evalMultiToFin_iff (G : MultiOutputCircuit) (b : Fin (2 ^ G.outputs.length)) :
    (∀ u : Fin (2 ^ G.inLen), evalMultiToFin G u ≠ b) ↔
      IsAvoidSolution G (vertexToWord G.outputs.length b) := by
  constructor
  · intro h
    refine ⟨vertexToWord_length _ b, fun x hx hev => ?_⟩
    apply h (wordToVertex G.inLen x)
    dsimp only [evalMultiToFin]
    rw [vertexToWord_wordToVertex hx, hev, wordToVertex_vertexToWord]
  · rintro ⟨_, h⟩ u heq
    apply h (vertexToWord G.inLen u) (vertexToWord_length _ u)
    have hlen : (evalMulti G (vertexToWord G.inLen u)).length = G.outputs.length :=
      evalMulti_length G _
    rw [← vertexToWord_wordToVertex hlen]
    exact congrArg (vertexToWord G.outputs.length) heq

/-- **Structured Tournament Dominating-Set CNF for a Generator (`domSetGenCNF G T`):**
Pulls back a target relational structure `T` on `{0,1}^{G.outputs.length}` along `evalMultiToFin G`
to a tournament on `{0,1}^{G.inLen}` and encodes the non-existence of an `G.inLen`-element
dominating set. -/
def domSetGenCNF (G : MultiOutputCircuit) (T : RelStruct (2 ^ G.outputs.length)) :
    CNF (domSetNumVars (2 ^ G.inLen) G.inLen) :=
  fixedTourDomSetCNF (pullbackTournament T.rel (evalMultiToFin G)) G.inLen

/-- **Unconditional Unsatisfiability of `domSetGenCNF G T` (`domSetGenCNF_unsat`):**
Whenever `1 ≤ G.inLen` and `T.rel` is a tournament, `domSetGenCNF G T` is unsatisfiable. -/
theorem domSetGenCNF_unsat (G : MultiOutputCircuit) (hin : 1 ≤ G.inLen)
    (T : RelStruct (2 ^ G.outputs.length)) (hT : IsTournament T.rel) :
    (domSetGenCNF G T).Unsatisfiable :=
  fixedTourDomSetCNF_unsat hin (pullbackTournament_isTournament hT (evalMultiToFin G))

/-- **Explicit Proof-System Simulation Interface (`DomSetIterSimulation P g T`):**
Captures Krajíček's (2005 §2) simulation hypothesis cleanly as an explicit interface: from any
`P`-refutation of `domSetGenCNF (g.circ n) (T n)`, one extracts in polynomial proof-size overhead
a winning `k`-round circuit Student `St` of polynomial gate size together with a `P`-refutation of
the corresponding `k`-round game formula `gameCNF`. -/
structure DomSetIterSimulation (P : CNFProofSystem) (g : PCGen)
    (T : ∀ n, RelStruct (2 ^ (g.circ n).outputs.length)) where
  -- Constant number of Student–Teacher rounds `k`.
  rounds : Nat
  -- Polynomial bound coefficients `(cSt, dSt)` for the extracted Student's gate count.
  cSt : Nat
  dSt : Nat
  -- Polynomial overhead `(cSim, dSim)` translating `P`-proofs of `DomSet(g)` into `gameCNF`.
  cSim : Nat
  dSim : Nat
  -- Threshold index above which the simulation holds.
  n0 : Nat
  -- Simulation property.
  simulate : ∀ n, n0 ≤ n →
    ∀ π : P.Proof (domSetGenCNF (g.circ n) (T n)),
      ∃ (St : Student) (π' : P.Proof (gameCNF (rounds * blockWidth (g.circ n) St)
          (g.circ n) St rounds)),
        St.gates.length ≤ cSt * (g.tauSize n + 1) ^ dSt ∧
        KPTWins (g.circ n) rounds (St.strategy (g.circ n).inLen (g.circ n).outputs.length) ∧
        P.size π' ≤ cSim * (P.size π + g.tauSize n + 1) ^ dSim

/-- **Explicit 1-Round Non-Image Simulation Interface (`DomSetTauSimulation P g T`):**
Special case where a `P`-refutation of `domSetGenCNF (g.circ n) (T n)` converts directly into a
`P`-refutation of `tauCNF (g.circ n) b` for some non-image `b` of `g.circ n`. -/
structure DomSetTauSimulation (P : CNFProofSystem) (g : PCGen)
    (T : ∀ n, RelStruct (2 ^ (g.circ n).outputs.length)) where
  -- Polynomial overhead `(cSim, dSim)` translating `P`-proofs of `DomSet(g)` into `tauCNF`.
  cSim : Nat
  dSim : Nat
  -- Threshold index above which the simulation holds.
  n0 : Nat
  -- 1-round simulation property.
  simulate : ∀ n, n0 ≤ n →
    ∀ π : P.Proof (domSetGenCNF (g.circ n) (T n)),
      ∃ (b : Word) (π' : P.Proof (tauCNF (g.circ n) b)),
        IsAvoidSolution (g.circ n) b ∧
        P.size π' ≤ cSim * (P.size π + g.tauSize n + 1) ^ dSim

private theorem cnfProof_size_cast (P : CNFProofSystem) {N₁ N₂ : Nat} (h : N₁ = N₂)
    (F : ∀ N, CNF N) (π : P.Proof (F N₁)) :
    P.size (h ▸ π : P.Proof (F N₂)) = P.size π := by
  subst h; rfl

/-- Any 1-round `DomSetTauSimulation` instantiates `DomSetIterSimulation` with `rounds = 1` and
gate-free constant Students `constStudent b`. -/
def DomSetTauSimulation.toIter {P : CNFProofSystem} {g : PCGen}
    {T : ∀ n, RelStruct (2 ^ (g.circ n).outputs.length)}
    (h : DomSetTauSimulation P g T) : DomSetIterSimulation P g T where
  rounds := 1
  cSt := 0
  dSt := 0
  cSim := h.cSim
  dSim := h.dSim
  n0 := h.n0
  simulate := fun n hn π => by
    obtain ⟨b, π', hb, hsz⟩ := h.simulate n hn π
    have hlay : (g.circ n).inLen + (g.circ n).gates.length =
        1 * blockWidth (g.circ n) (constStudent b) := tau_layout (g.circ n) b
    refine ⟨constStudent b, hlay ▸ π', Nat.zero_le _,
      (kptWins_one_const_iff (g.circ n) hb.1).mpr hb, ?_⟩
    rw [cnfProof_size_cast P hlay (fun N => gameCNF N (g.circ n) (constStudent b) 1) π']
    exact hsz

/-- **Krajíček's Iterability ⇒ Hard Tournament Tautology Theorem (`hard_domset_of_iterable_map`):**
If `g : PCGen` is iterable for proof system `P` (`IsIterable P g`) and `P` admits the explicit
simulation interface `DomSetIterSimulation P g T`, then the structured tournament dominating-set
tautology family `domSetGenCNF (g.circ n) (T n)` has no polynomial-size `P`-refutations: for
every `(c, d)`, from some index `n₀` onward every `P`-refutation has size `> c * (g.tauSize n + 1) ^ d`. -/
theorem hard_domset_of_iterable_map {P : CNFProofSystem} {g : PCGen}
    {T : ∀ n, RelStruct (2 ^ (g.circ n).outputs.length)}
    (hiter : IsIterable P g) (hsim : DomSetIterSimulation P g T) :
    ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n →
      ∀ π : P.Proof (domSetGenCNF (g.circ n) (T n)),
        c * (g.tauSize n + 1) ^ d < P.size π := by
  intro c d
  let Cbig := max hsim.cSt (hsim.cSim * (c + 1) ^ hsim.dSim)
  let Dbig := max hsim.dSt (max d 1 * hsim.dSim)
  obtain ⟨n₁, hn₁⟩ := hiter hsim.rounds Cbig Dbig
  refine ⟨max hsim.n0 n₁, fun n hn π => Nat.lt_of_not_le fun hle => ?_⟩
  obtain ⟨St, π', hSt, hwin, hsz⟩ := hsim.simulate n (Nat.le_trans (Nat.le_max_left _ _) hn) π
  have hT1 : 1 ≤ g.tauSize n + 1 := Nat.succ_pos _
  have hSt_big : St.gates.length ≤ Cbig * (g.tauSize n + 1) ^ Dbig := by
    calc St.gates.length
        ≤ hsim.cSt * (g.tauSize n + 1) ^ hsim.dSt := hSt
      _ ≤ Cbig * (g.tauSize n + 1) ^ hsim.dSt :=
          Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
      _ ≤ Cbig * (g.tauSize n + 1) ^ Dbig :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT1 (Nat.le_max_left _ _))
  have hlt := hn₁ n (Nat.le_trans (Nat.le_max_right _ _) hn) St _ rfl hSt_big hwin π'
  have hd_le : d ≤ max d 1 := Nat.le_max_left d 1
  have h1_le : 1 ≤ max d 1 := Nat.le_max_right d 1
  have hT_le : g.tauSize n + 1 ≤ (g.tauSize n + 1) ^ max d 1 := by
    calc g.tauSize n + 1 = (g.tauSize n + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (g.tauSize n + 1) ^ max d 1 := Nat.pow_le_pow_right hT1 h1_le
  have hbase : P.size π + g.tauSize n + 1 ≤ (c + 1) * (g.tauSize n + 1) ^ max d 1 := by
    have hπ1 : P.size π ≤ c * (g.tauSize n + 1) ^ max d 1 :=
      Nat.le_trans hle (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hT1 hd_le))
    rw [Nat.add_one_mul]; omega
  have hpow : (P.size π + g.tauSize n + 1) ^ hsim.dSim ≤
      (c + 1) ^ hsim.dSim * (g.tauSize n + 1) ^ (max d 1 * hsim.dSim) := by
    calc (P.size π + g.tauSize n + 1) ^ hsim.dSim
        ≤ ((c + 1) * (g.tauSize n + 1) ^ max d 1) ^ hsim.dSim :=
          Nat.pow_le_pow_left hbase hsim.dSim
      _ = (c + 1) ^ hsim.dSim * (g.tauSize n + 1) ^ (max d 1 * hsim.dSim) := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
  have hbound : P.size π' ≤ Cbig * (g.tauSize n + 1) ^ Dbig := by
    calc P.size π'
        ≤ hsim.cSim * (P.size π + g.tauSize n + 1) ^ hsim.dSim := hsz
      _ ≤ hsim.cSim * ((c + 1) ^ hsim.dSim * (g.tauSize n + 1) ^ (max d 1 * hsim.dSim)) :=
          Nat.mul_le_mul_left _ hpow
      _ = (hsim.cSim * (c + 1) ^ hsim.dSim) * (g.tauSize n + 1) ^ (max d 1 * hsim.dSim) :=
          (Nat.mul_assoc _ _ _).symm
      _ ≤ Cbig * (g.tauSize n + 1) ^ (max d 1 * hsim.dSim) :=
          Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      _ ≤ Cbig * (g.tauSize n + 1) ^ Dbig :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT1 (Nat.le_max_right _ _))
  exact absurd hlt (Nat.not_lt.mpr hbound)

/-- **1-Round Variant (`hard_domset_of_hard_gen`):**
If `g : PCGen` is hard for `P` (`HardFor P g`) and `P` admits the explicit 1-round non-image
simulation interface `DomSetTauSimulation P g T`, then `domSetGenCNF (g.circ n) (T n)` has no
polynomial-size `P`-refutations. -/
theorem hard_domset_of_hard_gen {P : CNFProofSystem} {g : PCGen}
    {T : ∀ n, RelStruct (2 ^ (g.circ n).outputs.length)}
    (hhard : HardFor P g) (hsim : DomSetTauSimulation P g T) :
    ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n →
      ∀ π : P.Proof (domSetGenCNF (g.circ n) (T n)),
        c * (g.tauSize n + 1) ^ d < P.size π := by
  intro c d
  let Cbig := hsim.cSim * (c + 1) ^ hsim.dSim
  let Dbig := max d 1 * hsim.dSim
  obtain ⟨n₁, hn₁⟩ := hhard Cbig Dbig
  refine ⟨max hsim.n0 n₁, fun n hn π => Nat.lt_of_not_le fun hle => ?_⟩
  obtain ⟨b, π', hb, hsz⟩ := hsim.simulate n (Nat.le_trans (Nat.le_max_left _ _) hn) π
  have hlt := hn₁ n (Nat.le_trans (Nat.le_max_right _ _) hn) b hb π'
  have hT1 : 1 ≤ g.tauSize n + 1 := Nat.succ_pos _
  have hT_le : g.tauSize n + 1 ≤ (g.tauSize n + 1) ^ max d 1 := by
    calc g.tauSize n + 1 = (g.tauSize n + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (g.tauSize n + 1) ^ max d 1 := Nat.pow_le_pow_right hT1 (Nat.le_max_right d 1)
  have hbase : P.size π + g.tauSize n + 1 ≤ (c + 1) * (g.tauSize n + 1) ^ max d 1 := by
    have hπ1 : P.size π ≤ c * (g.tauSize n + 1) ^ max d 1 :=
      Nat.le_trans hle (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hT1 (Nat.le_max_left d 1)))
    rw [Nat.add_one_mul]; omega
  have hpow : (P.size π + g.tauSize n + 1) ^ hsim.dSim ≤
      (c + 1) ^ hsim.dSim * (g.tauSize n + 1) ^ Dbig := by
    calc (P.size π + g.tauSize n + 1) ^ hsim.dSim
        ≤ ((c + 1) * (g.tauSize n + 1) ^ max d 1) ^ hsim.dSim :=
          Nat.pow_le_pow_left hbase hsim.dSim
      _ = (c + 1) ^ hsim.dSim * (g.tauSize n + 1) ^ Dbig := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
  have hbound : P.size π' ≤ Cbig * (g.tauSize n + 1) ^ Dbig := by
    calc P.size π'
        ≤ hsim.cSim * (P.size π + g.tauSize n + 1) ^ hsim.dSim := hsz
      _ ≤ hsim.cSim * ((c + 1) ^ hsim.dSim * (g.tauSize n + 1) ^ Dbig) :=
          Nat.mul_le_mul_left _ hpow
      _ = Cbig * (g.tauSize n + 1) ^ Dbig := (Nat.mul_assoc _ _ _).symm
  exact absurd hlt (Nat.not_lt.mpr hbound)

/-- Super-polynomial `DomSet(g)` lower bounds transfer downward along `p`-simulations (`Q ≥_p P`). -/
theorem hard_domset_transfer_pSimulates {Q P : CNFProofSystem}
    (hsim : ProofComplexityGenerators.PSimulates Q P) {g : PCGen}
    {T : ∀ n, RelStruct (2 ^ (g.circ n).outputs.length)}
    (hQ : ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n →
      ∀ π : Q.Proof (domSetGenCNF (g.circ n) (T n)),
        c * (g.tauSize n + 1) ^ d < Q.size π) :
    ∀ c d : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n →
      ∀ π : P.Proof (domSetGenCNF (g.circ n) (T n)),
        c * (g.tauSize n + 1) ^ d < P.size π := by
  obtain ⟨cs, ds, hsim⟩ := hsim
  intro c d
  obtain ⟨n₀, hn₀⟩ := hQ (cs * (c + 1) ^ ds) (d * ds)
  refine ⟨n₀, fun n hn π => Nat.lt_of_not_le fun hle => ?_⟩
  obtain ⟨π', hπ'⟩ := hsim _ _ π
  have hlt := hn₀ n hn π'
  have hT1 : 1 ≤ (g.tauSize n + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1 : P.size π + 1 ≤ (c + 1) * (g.tauSize n + 1) ^ d := by
    rw [Nat.add_one_mul]; omega
  have h2 : (P.size π + 1) ^ ds ≤ (c + 1) ^ ds * (g.tauSize n + 1) ^ (d * ds) :=
    calc (P.size π + 1) ^ ds ≤ ((c + 1) * (g.tauSize n + 1) ^ d) ^ ds :=
          Nat.pow_le_pow_left h1 ds
      _ = (c + 1) ^ ds * (g.tauSize n + 1) ^ (d * ds) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have h3 : Q.size π' ≤ cs * (c + 1) ^ ds * (g.tauSize n + 1) ^ (d * ds) := by
    calc Q.size π' ≤ cs * (P.size π + 1) ^ ds := hπ'
      _ ≤ cs * ((c + 1) ^ ds * (g.tauSize n + 1) ^ (d * ds)) := Nat.mul_le_mul_left cs h2
      _ = cs * (c + 1) ^ ds * (g.tauSize n + 1) ^ (d * ds) := (Nat.mul_assoc _ _ _).symm
  exact absurd hlt (Nat.not_lt.mpr h3)

end PNP.KrajicekPullbackAndIterability
