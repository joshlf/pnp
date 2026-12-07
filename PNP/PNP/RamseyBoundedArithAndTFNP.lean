/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PropositionalRamseyCore
import PNP.BoundedDepthFregeAndInterpolation
import PNP.WeakPigeonholeTFNPSubclasses
import PNP.APC2HigherApproxCounting
import PNP.ColoredPLSAndT22Core

/-!
# Ramsey's Theorem in Bounded Arithmetic & `TFNP`: `WPHP` Pullbacks & Black-Box `PLS` Separation

This module formalizes the bounded-arithmetic and `TFNP` landscape of Ramsey's theorem —
uniting **Pudlák (1991)**, **Beame–Cook–Edmonds–Impagliazzo–Pitassi (*JCSS* 1998)**,
**Krajíček (*JSL* 2005)**, **Buss–Kołodziejczyk–Thapen (*JSL* 2014)**, and
**Lauria–Pudlák–Rödl–Thapen (*Combinatorica* 2017)** — and wires it directly into
`PNP.PropositionalRamseyCore`, `PNP.WeakPigeonholeTFNPSubclasses`,
`PNP.APC2HigherApproxCounting`, and `PNP.ColoredPLSAndT22Core`:

1. **Section 1 — Succinct-Circuit `RAMSEY` & White-Box Query `RAMSEY` in `TFNP`:**
   - Formalizes `SuccinctRamseyInstance k` over Boolean circuits `InterpCircuit (4 * k)` implicitly
     2-coloring the `4 ^ k = 2 ^ (2 * k)` vertices encoded by `2 * k`-bit words (`finVertexBits`,
     symmetrized via `pairVertexAssign`), together with `SuccinctRamseyWitness k` and polynomial-time
     Boolean witness checker `SuccinctRamseyInstance.checkWitness` (`O(k²)` circuit evaluations).
   - Proves exact semantic soundness (`checkWitness_eq_true_iff`) and unconditional totality
     (`succinctRamsey_total`: `∀ k ≥ 2, ∀ inst, ∃ w, inst.checkWitness w = true`).
   - Formalizes explicit white-box/oracle `QueryRamseyWitness N` and `checkQueryRamseyWitness`,
     proving constructive totality above `ramseyNumber s t` (`queryRamsey_total`).
2. **Section 2 — Krajíček–Pudlák–Thapen `WPHP ↔ RAMSEY` Pullbacks & Bounded Arithmetic (`APC₂`, `T²₂`):**
   - Formalizes Krajíček's (*JSL* 2005) structured pullback `wphpPullbackAssign H f`: given any
     `(s, t)`-Ramsey-free template graph `H` on `M` holes, pulling `H` back along a compressing map
     `f : Fin N → Fin M` yields a graph on `N` vertices in which `s`-cliques are impossible and every
     `t`-independent set constructively exposes a `WPHP` collision `u < v` with `f u = f v`
     (`wphp_reduces_to_queryRamsey`, `erdos_wphp_collision_via_ramsey`, `wphp_reduces_to_succinctRamsey`).
   - Lifts the pullback syntactically to Cobham `PV₁` (`pv1WPHPPullbackRamsey`,
     `pv1_ramsey_extracts_wphp_collision`) and synthesizes the bounded-arithmetic landscape across
     `PV1RamseyInstance`, `RamseyAvoidanceBridge` (`LossyCode`/`sWPHP`/`dWPHP`), `T¹₂ + WPHP(PV₁)`,
     `APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))` (`apc2_proves_ramsey`), and `T²₂` / `S³₂`
     (`ramsey_bounded_arith_landscape`).
3. **Section 3 — Unconditional Black-Box Decision-Tree & `PLS` Separations (`RAMSEY ⊈ PLS`):**
   - Formalizes edge-query decision trees `EdgeDTree N α` and lazy partial vertex embeddings into
     Erdős `(k, k)`-Ramsey-free graphs on `M = 2 ^ (k / 2)` vertices.
   - Proves `queryRamsey_decision_tree_exp_lb`: for `k ≥ 4` and `N ≥ 4 ^ k`, `QueryRamsey k k N` is
     total, yet every deterministic decision tree of depth `d` with `2 * d + k ≤ 2 ^ (k / 2)` fails
     on an explicit adversarial graph `σ`.
   - Proves `queryRamsey_not_reducible_to_pls`: for `k ≥ 4`, `N ≥ 4 ^ k`, arbitrary state space
     `State`, and any black-box `PLS` reduction `(init, costTree, nextTree, witTree)` of query depth
     `≤ d` with `8 * d + k ≤ 2 ^ (k / 2)` (ruling out all `poly(k)`-query reductions at `N = 4 ^ k`),
     there exist an explicit graph `σ` and a certified `PLS` local optimum `sStar` whose extracted
     candidate witness fails `checkQueryRamseyWitness k k σ`.

## References

- Pavel Pudlák, *Ramsey's theorem in bounded arithmetic*, in Computer Science Logic (CSL '90),
  LNCS 533, pp. 308–317, Springer, 1991.
- Paul Beame, Stephen Cook, Jeff Edmonds, Russell Impagliazzo, and Toniann Pitassi, *The relative
  complexity of NP search problems*, Journal of Computer and System Sciences 57(1):3–19, 1998.
- Jan Krajíček, *Structured pigeonhole principle, search problems and hard tautologies*, Journal of
  Symbolic Logic 70(2):619–630, 2005.
- Samuel R. Buss, Leszek A. Kołodziejczyk, and Neil Thapen, *Fragments of approximate counting*,
  Journal of Symbolic Logic 79(3):725–754, 2014.
- Massimo Lauria, Pavel Pudlák, Vojtěch Rödl, and Neil Thapen, *The complexity of proving that a
  graph is Ramsey*, Combinatorica 37(2):253–268, 2017.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RamseyBoundedArithAndTFNP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.PropositionalRamseyCore
open PNP.BoundedDepthFregeAndInterpolation hiding Word

/-! ## Section 1: Succinct-Circuit `RAMSEY` & White-Box Query `RAMSEY` in `TFNP` -/

/-- Binary encoding of a vertex `u : Fin (4 ^ k)` as a `(2 * k)`-bit Boolean assignment. -/
def finVertexBits (k : Nat) (u : Fin (4 ^ k)) : Assignment (2 * k) :=
  fun i => u.val.testBit i.val

/-- Symmetrized `(4 * k)`-bit Boolean assignment encoding the unordered pair `{u, v}` of vertices
in `Fin (4 ^ k)` via `(min u.val v.val, max u.val v.val)`. -/
def pairVertexAssign (k : Nat) (u v : Fin (4 ^ k)) : Assignment (4 * k) :=
  fun i =>
    if i.val < 2 * k then
      (Nat.min u.val v.val).testBit i.val
    else
      (Nat.max u.val v.val).testBit (i.val - 2 * k)

/-- `pairVertexAssign k u v` is symmetric in `u` and `v`. -/
theorem pairVertexAssign_symm (k : Nat) (u v : Fin (4 ^ k)) :
    pairVertexAssign k u v = pairVertexAssign k v u := by
  funext i
  simp only [pairVertexAssign, Nat.min_comm, Nat.max_comm]

/-- Succinct-circuit **`RAMSEY`** instance on `4 ^ k = 2 ^ (2 * k)` vertices: a general Boolean DAG
circuit `circuit : InterpCircuit (4 * k)` taking `(min u v, max u v)` on `4 * k` input wires and
outputting the undirected edge color in `Bool`. -/
structure SuccinctRamseyInstance (k : Nat) where
  -- Underlying Boolean DAG circuit over `4 * k` vertex-coordinate input wires.
  circuit : InterpCircuit (4 * k)
  deriving DecidableEq, Repr

/-- Gate count of a `SuccinctRamseyInstance`. -/
def SuccinctRamseyInstance.size {k : Nat} (inst : SuccinctRamseyInstance k) : Nat :=
  inst.circuit.size

/-- Undirected loopless edge color induced by `inst : SuccinctRamseyInstance k` on `Fin (4 ^ k)`. -/
def SuccinctRamseyInstance.edgeColor {k : Nat} (inst : SuccinctRamseyInstance k)
    (u v : Fin (4 ^ k)) : Bool :=
  if u = v then false else inst.circuit.eval (pairVertexAssign k u v)

/-- `inst.edgeColor` is irreflexive. -/
@[simp] theorem SuccinctRamseyInstance.edgeColor_irrefl {k : Nat}
    (inst : SuccinctRamseyInstance k) (u : Fin (4 ^ k)) :
    inst.edgeColor u u = false := by
  simp [SuccinctRamseyInstance.edgeColor]

/-- `inst.edgeColor` is symmetric. -/
theorem SuccinctRamseyInstance.edgeColor_symm {k : Nat}
    (inst : SuccinctRamseyInstance k) (u v : Fin (4 ^ k)) :
    inst.edgeColor u v = inst.edgeColor v u := by
  by_cases h : u = v
  · subst h; rfl
  · have h' : v ≠ u := Ne.symm h
    simp only [SuccinctRamseyInstance.edgeColor, h, h', ↓reduceIte, pairVertexAssign_symm]

/-- Full propositional edge assignment `Assignment (ramseyNumVars (4 ^ k))` induced by `inst`. -/
def SuccinctRamseyInstance.toEdgeAssignment {k : Nat} (inst : SuccinctRamseyInstance k) :
    Assignment (ramseyNumVars (4 ^ k)) :=
  fun e =>
    let uv := (decodeEdgeVar e).1
    inst.circuit.eval (pairVertexAssign k uv.1 uv.2)

/-- `graphEdge inst.toEdgeAssignment` coincides identically with `inst.edgeColor` on all pairs. -/
theorem SuccinctRamseyInstance.graphEdge_toEdgeAssignment {k : Nat}
    (inst : SuccinctRamseyInstance k) (u v : Fin (4 ^ k)) :
    graphEdge inst.toEdgeAssignment u v = inst.edgeColor u v := by
  by_cases h : u = v
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne (fun he => h (Fin.ext he)) with hlt | hgt
    · rw [graphEdge_of_lt _ hlt]
      simp only [SuccinctRamseyInstance.toEdgeAssignment, decodeEdgeVar_edgeVar u v hlt,
        SuccinctRamseyInstance.edgeColor, h, ↓reduceIte]
    · rw [graphEdge_symm, graphEdge_of_lt _ hgt]
      simp only [SuccinctRamseyInstance.toEdgeAssignment, decodeEdgeVar_edgeVar v u hgt,
        SuccinctRamseyInstance.edgeColor, h, ↓reduceIte, pairVertexAssign_symm k v u]

/-- Boolean check that a list of `Fin N` vertices is strictly increasing (`u_0 < u_1 < ...`). -/
def isStrictlyIncFin {N : Nat} : List (Fin N) → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => decide (u.val < v.val) && isStrictlyIncFin (v :: rest)

/-- `isStrictlyIncFin xs = true` iff `xs` is pairwise `<` on vertex indices. -/
theorem isStrictlyIncFin_eq_true_iff {N : Nat} :
    ∀ xs : List (Fin N), isStrictlyIncFin xs = true ↔ xs.Pairwise (fun u v => u.val < v.val)
  | [] => by simp [isStrictlyIncFin]
  | [_] => by simp [isStrictlyIncFin]
  | u :: v :: rest => by
      simp only [isStrictlyIncFin, Bool.and_eq_true, decide_eq_true_eq,
        isStrictlyIncFin_eq_true_iff (v :: rest), List.pairwise_cons]
      constructor
      · rintro ⟨huv, hvr, hrest⟩
        refine ⟨fun w hw => ?_, hvr, hrest⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact huv
        · exact Nat.lt_trans huv (hvr w hw')
      · rintro ⟨hu, hvr, hrest⟩
        exact ⟨hu v List.mem_cons_self, hvr, hrest⟩

/-- Candidate witness for `SuccinctRamseyInstance k`: a target edge color `color : Bool` and an
explicit list of `k` vertices in `Fin (4 ^ k)`. -/
structure SuccinctRamseyWitness (k : Nat) where
  -- Monochromatic color (`true` for clique, `false` for independent set).
  color : Bool
  -- Candidate `k`-element strictly increasing vertex list in `Fin (4 ^ k)`.
  verts : List (Fin (4 ^ k))
  deriving DecidableEq, Repr

/-- Polynomial-time Boolean witness verifier for `SuccinctRamseyInstance k`: checks in `O(k)`
comparisons that `w.verts` has length `k` and strictly increasing indices, and evaluates
`inst.circuit` on all `Nat.choose k 2` ordered pairs in `w.verts`. -/
def SuccinctRamseyInstance.checkWitness {k : Nat} (inst : SuccinctRamseyInstance k)
    (w : SuccinctRamseyWitness k) : Bool :=
  decide (w.verts.length = k) &&
  isStrictlyIncFin w.verts &&
  (orderedPairs w.verts).all (fun p => inst.edgeColor p.1 p.2 == w.color)

/-- Number of circuit edge queries performed by `checkWitness` equals `Nat.choose w.verts.length 2`. -/
theorem SuccinctRamseyInstance.checkWitness_pair_count {k : Nat} (w : SuccinctRamseyWitness k) :
    (orderedPairs w.verts).length = Nat.choose w.verts.length 2 :=
  length_orderedPairs w.verts

private theorem rba_mem_orderedPairs_of_pairwise_lt {N : Nat} :
    ∀ {S : List (Fin N)}, S.Pairwise (fun u v => u.val < v.val) →
      ∀ {u v : Fin N}, (u, v) ∈ orderedPairs S ↔ u ∈ S ∧ v ∈ S ∧ u.val < v.val
  | [], _, _, _ => by simp [orderedPairs]
  | x :: xs, hpw, u, v => by
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
      simp only [orderedPairs, List.mem_append, List.mem_map]
      rw [rba_mem_orderedPairs_of_pairwise_lt hxs]
      constructor
      · rintro (⟨y, hy, heq⟩ | ⟨hu, hv, hlt⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨List.mem_cons_self, List.mem_cons_of_mem x hy, hx y hy⟩
        · exact ⟨List.mem_cons_of_mem x hu, List.mem_cons_of_mem x hv, hlt⟩
      · rintro ⟨hu, hv, hlt⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd hlt (Nat.lt_irrefl _)
          · exact Or.inl ⟨v, hv', rfl⟩
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd (Nat.lt_trans hlt (hx u hu')) (Nat.lt_irrefl _)
          · exact Or.inr ⟨hu', hv', hlt⟩

private theorem rba_nodup_map_of_inj_on {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs.Nodup → (∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → f u ≠ f v) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, rba_nodup_map_of_inj_on f hnd.2 (fun u hu v hv =>
        hinj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
      intro hm
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      exact hinj x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
        (fun heq => hnd.1 (heq ▸ hy)) hfy.symm

private theorem rba_all_orderedPairs_iff_monochromatic {N : Nat}
    (σ : Assignment (ramseyNumVars N)) (color : Bool) {S : List (Fin N)}
    (hpw : S.Pairwise (fun u v => u.val < v.val)) :
    ((orderedPairs S).all (fun p => graphEdge σ p.1 p.2 == color) = true) ↔
      IsMonochromaticList σ color S := by
  have hnd : S.Nodup := hpw.imp (fun h he => Nat.ne_of_lt h (congrArg Fin.val he))
  rw [List.all_eq_true]
  constructor
  · intro hall
    refine ⟨hnd, fun u hu v hv hne => ?_⟩
    rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
    · have hp : (u, v) ∈ orderedPairs S :=
        rba_mem_orderedPairs_of_pairwise_lt hpw |>.mpr ⟨hu, hv, hlt⟩
      exact of_decide_eq_true (by simpa only [beq_iff_eq, decide_eq_true_eq] using hall (u, v) hp)
    · rw [graphEdge_symm]
      have hp : (v, u) ∈ orderedPairs S :=
        rba_mem_orderedPairs_of_pairwise_lt hpw |>.mpr ⟨hv, hu, hgt⟩
      exact of_decide_eq_true (by simpa only [beq_iff_eq, decide_eq_true_eq] using hall (v, u) hp)
  · rintro ⟨_, hhom⟩ ⟨u, v⟩ hp
    obtain ⟨hu, hv, hlt⟩ := (rba_mem_orderedPairs_of_pairwise_lt hpw).mp hp
    have hne : u ≠ v := fun he => Nat.ne_of_lt hlt (congrArg Fin.val he)
    simp [hhom u hu v hv hne]

/-- Exact semantic characterization of `SuccinctRamseyInstance.checkWitness`. -/
theorem SuccinctRamseyInstance.checkWitness_eq_true_iff {k : Nat}
    (inst : SuccinctRamseyInstance k) (w : SuccinctRamseyWitness k) :
    inst.checkWitness w = true ↔
      w.verts.length = k ∧
      w.verts.Pairwise (fun u v => u.val < v.val) ∧
      IsMonochromaticList inst.toEdgeAssignment w.color w.verts := by
  simp only [SuccinctRamseyInstance.checkWitness, Bool.and_eq_true, decide_eq_true_eq,
    isStrictlyIncFin_eq_true_iff]
  have hcongr : (orderedPairs w.verts).all (fun p => inst.edgeColor p.1 p.2 == w.color) =
      (orderedPairs w.verts).all
        (fun p => graphEdge inst.toEdgeAssignment p.1 p.2 == w.color) := by
    congr 1; funext p; rw [inst.graphEdge_toEdgeAssignment]
  rw [hcongr]
  constructor
  · rintro ⟨⟨hlen, hpw⟩, hall⟩
    exact ⟨hlen, hpw, (rba_all_orderedPairs_iff_monochromatic _ _ hpw).mp hall⟩
  · rintro ⟨hlen, hpw, hmono⟩
    exact ⟨⟨hlen, hpw⟩, (rba_all_orderedPairs_iff_monochromatic _ _ hpw).mpr hmono⟩

/-- Candidate witness for white-box / query `(s, t)`-Ramsey search on `Fin N`. -/
structure QueryRamseyWitness (N : Nat) where
  -- Target color (`true` for an `s`-clique, `false` for a `t`-independent set).
  color : Bool
  -- Strictly increasing candidate vertex list in `Fin N`.
  verts : List (Fin N)
  deriving DecidableEq, Repr

/-- Polynomial-time Boolean witness verifier for `(s, t)`-Ramsey search on `Fin N`. -/
def checkQueryRamseyWitness (s t : Nat) {N : Nat}
    (σ : Assignment (ramseyNumVars N)) (w : QueryRamseyWitness N) : Bool :=
  decide (w.verts.length = if w.color then s else t) &&
  isStrictlyIncFin w.verts &&
  (orderedPairs w.verts).all (fun p => graphEdge σ p.1 p.2 == w.color)

/-- Exact semantic characterization of `checkQueryRamseyWitness`. -/
theorem checkQueryRamseyWitness_eq_true_iff {s t N : Nat}
    (σ : Assignment (ramseyNumVars N)) (w : QueryRamseyWitness N) :
    checkQueryRamseyWitness s t σ w = true ↔
      w.verts.length = (if w.color then s else t) ∧
      w.verts.Pairwise (fun u v => u.val < v.val) ∧
      IsMonochromaticList σ w.color w.verts := by
  simp only [checkQueryRamseyWitness, Bool.and_eq_true, decide_eq_true_eq,
    isStrictlyIncFin_eq_true_iff]
  constructor
  · rintro ⟨⟨hlen, hpw⟩, hall⟩
    exact ⟨hlen, hpw, (rba_all_orderedPairs_iff_monochromatic _ _ hpw).mp hall⟩
  · rintro ⟨hlen, hpw, hmono⟩
    exact ⟨⟨hlen, hpw⟩, (rba_all_orderedPairs_iff_monochromatic _ _ hpw).mpr hmono⟩

private theorem rba_finRange_pairwise_lt (N : Nat) :
    (List.finRange N).Pairwise (fun u v : Fin N => u.val < v.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ _ hij
  simpa using hij

private theorem rba_extract_witness_of_eval_false {s t N : Nat}
    {σ : Assignment (ramseyNumVars N)} (hf : (ramseyCNF s t N).eval σ = false) :
    ∃ w : QueryRamseyWitness N, checkQueryRamseyWitness s t σ w = true := by
  have hfr := rba_finRange_pairwise_lt N
  cases hfindC : (kSublists s (List.finRange N)).find?
      (fun S => checkQueryRamseyWitness s t σ ⟨true, S⟩) with
  | some S =>
      exact ⟨⟨true, S⟩, (List.find?_eq_some_iff_append.mp hfindC).1⟩
  | none =>
      cases hfindI : (kSublists t (List.finRange N)).find?
          (fun T => checkQueryRamseyWitness s t σ ⟨false, T⟩) with
      | some T =>
          exact ⟨⟨false, T⟩, (List.find?_eq_some_iff_append.mp hfindI).1⟩
      | none =>
          exfalso
          have htrue : (ramseyCNF s t N).eval σ = true := by
            refine (eval_ramseyCNF_eq_true_iff σ).mpr ⟨?_, ?_⟩
            · rintro ⟨S₀, hlen₀, hnd₀, hhom₀⟩
              let S := (List.finRange N).filter (fun u => decide (u ∈ S₀))
              have hmemS : ∀ u : Fin N, u ∈ S ↔ u ∈ S₀ := fun u => by simp [S, List.mem_finRange]
              have hpw : S.Pairwise (fun u v => u.val < v.val) := hfr.filter _
              have hnd : S.Nodup := (List.nodup_finRange N).filter _
              have hlen : S.length = s :=
                ((List.perm_ext_iff_of_nodup hnd hnd₀).mpr hmemS).length_eq.trans hlen₀
              have hsub : S ∈ kSublists s (List.finRange N) :=
                hlen ▸ filter_mem_kSublists (List.finRange N) _
              have hchk : checkQueryRamseyWitness s t σ ⟨true, S⟩ = true :=
                (checkQueryRamseyWitness_eq_true_iff σ ⟨true, S⟩).mpr
                  ⟨by simp [hlen], hpw, hnd,
                    fun u hu v hv => hhom₀ u ((hmemS u).mp hu) v ((hmemS v).mp hv)⟩
              have hn := List.find?_eq_none.mp hfindC S hsub
              rw [hchk] at hn; exact hn rfl
            · rintro ⟨T₀, hlen₀, hnd₀, hhom₀⟩
              let T := (List.finRange N).filter (fun u => decide (u ∈ T₀))
              have hmemT : ∀ u : Fin N, u ∈ T ↔ u ∈ T₀ := fun u => by simp [T, List.mem_finRange]
              have hpw : T.Pairwise (fun u v => u.val < v.val) := hfr.filter _
              have hnd : T.Nodup := (List.nodup_finRange N).filter _
              have hlen : T.length = t :=
                ((List.perm_ext_iff_of_nodup hnd hnd₀).mpr hmemT).length_eq.trans hlen₀
              have hsub : T ∈ kSublists t (List.finRange N) :=
                hlen ▸ filter_mem_kSublists (List.finRange N) _
              have hchk : checkQueryRamseyWitness s t σ ⟨false, T⟩ = true :=
                (checkQueryRamseyWitness_eq_true_iff σ ⟨false, T⟩).mpr
                  ⟨by simp [hlen], hpw, hnd,
                    fun u hu v hv => hhom₀ u ((hmemT u).mp hu) v ((hmemT v).mp hv)⟩
              have hn := List.find?_eq_none.mp hfindI T hsub
              rw [hchk] at hn; exact hn rfl
          rw [hf] at htrue; cases htrue

/-- **Totality of White-Box / Query Ramsey Above `ramseyNumber s t` (`queryRamsey_total`):**
For all `s, t ≥ 2`, `N ≥ ramseyNumber s t`, and every 2-coloring `σ : Assignment (ramseyNumVars N)`,
there exists a verified monochromatic witness `w : QueryRamseyWitness N` with
`checkQueryRamseyWitness s t σ w = true`. -/
theorem queryRamsey_total {s t N : Nat} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hN : ramseyNumber s t ≤ N) (σ : Assignment (ramseyNumVars N)) :
    ∃ w : QueryRamseyWitness N, checkQueryRamseyWitness s t σ w = true := by
  have hunsatR := (ramseyNumber_spec hs ht).2.2.1
  have hfalse : (ramseyCNF s t N).eval σ = false := by
    cases hsat : (ramseyCNF s t N).eval σ with
    | false => rfl
    | true =>
        obtain ⟨σ₀, hσ₀⟩ := ramseyCNF_sat_of_le hN hsat
        exact absurd hσ₀ (by rw [hunsatR σ₀]; decide)
  exact rba_extract_witness_of_eval_false hfalse

/-- **Totality of Succinct-Circuit `RAMSEY` in `TFNP` (`succinctRamsey_total`):**
For every `k ≥ 2` and every Boolean-circuit graph `inst : SuccinctRamseyInstance k` on `4 ^ k`
vertices, there exists a polynomial-size witness `w : SuccinctRamseyWitness k` accepted by the
polynomial-time verifier `inst.checkWitness w = true`. -/
theorem succinctRamsey_total {k : Nat} (_hk : 2 ≤ k) (inst : SuccinctRamseyInstance k) :
    ∃ w : SuccinctRamseyWitness k, inst.checkWitness w = true := by
  have hfalse : (diagRamseyCNF k (4 ^ k)).eval inst.toEdgeAssignment = false :=
    diagRamseyCNF_unsat_four_pow k inst.toEdgeAssignment
  obtain ⟨⟨color, S⟩, hw⟩ := rba_extract_witness_of_eval_false hfalse
  rw [checkQueryRamseyWitness_eq_true_iff] at hw
  have hlen : S.length = k := by cases color <;> simpa using hw.1
  exact ⟨⟨color, S⟩, (inst.checkWitness_eq_true_iff ⟨color, S⟩).mpr ⟨hlen, hw.2.1, hw.2.2⟩⟩

/-! ## Section 2: Krajíček–Pudlák–Thapen `WPHP ↔ RAMSEY` Pullbacks & Bounded Arithmetic -/

/-- **Krajíček (*JSL* 2005) Structured `WPHP` Pullback Coloring (`wphpPullbackAssign`):**
Given a template graph `H` on `Fin M` and a compressing map `f : Fin N → Fin M`, assigns edge
`{u, v}` color `true` iff `f u ≠ f v` and `{f u, f v}` has color `true` in `H` (so colliding pairs
`f u = f v` always receive color `false`). -/
def wphpPullbackAssign {N M : Nat} (H : Assignment (ramseyNumVars M))
    (f : Fin N → Fin M) : Assignment (ramseyNumVars N) :=
  fun e =>
    let uv := (decodeEdgeVar e).1
    decide (f uv.1 ≠ f uv.2) && graphEdge H (f uv.1) (f uv.2)

/-- Undirected edge semantics of `wphpPullbackAssign H f` on any distinct `u ≠ v`. -/
theorem graphEdge_wphpPullbackAssign {N M : Nat} (H : Assignment (ramseyNumVars M))
    (f : Fin N → Fin M) {u v : Fin N} (hne : u ≠ v) :
    graphEdge (wphpPullbackAssign H f) u v =
      (decide (f u ≠ f v) && graphEdge H (f u) (f v)) := by
  rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
  · rw [graphEdge_of_lt _ hlt]
    simp only [wphpPullbackAssign, decodeEdgeVar_edgeVar u v hlt]
  · rw [graphEdge_symm, graphEdge_of_lt _ hgt]
    simp only [wphpPullbackAssign, decodeEdgeVar_edgeVar v u hgt]
    have hdec : decide (f v ≠ f u) = decide (f u ≠ f v) := by
      by_cases h : f u = f v <;> simp [h, eq_comm]
    rw [hdec, graphEdge_symm H (f v) (f u)]

/-- Computable `O(|S|²)` collision extractor scanning `orderedPairs S` for `f u = f v`. -/
def findCollisionInList {N M : Nat} (f : Fin N → Fin M)
    (S : List (Fin N)) : Option (Fin N × Fin N) :=
  (orderedPairs S).find? (fun p => decide (f p.1 = f p.2))

/-- **Krajíček (*JSL* 2005) / Pudlák–Thapen Combinatorial `WPHP → RAMSEY` Reduction
(`wphp_reduces_to_queryRamsey`):**
If `H` is an `(s, t)`-Ramsey-free coloring on `Fin M` (`(ramseyCNF s t M).eval H = true`), then for
any map `f : Fin N → Fin M` and any valid `(s, t)`-Ramsey witness `w` on `wphpPullbackAssign H f`:
1. `w.color = false` (no `s`-clique exists in `wphpPullbackAssign H f`), and
2. `findCollisionInList f w.verts` constructively returns an ordered collision pair `(u, v)` with
   `u ∈ w.verts`, `v ∈ w.verts`, `u.val < v.val`, and `f u = f v`. -/
theorem wphp_reduces_to_queryRamsey {s t N M : Nat}
    {H : Assignment (ramseyNumVars M)} (hH : (ramseyCNF s t M).eval H = true)
    (f : Fin N → Fin M) {w : QueryRamseyWitness N}
    (hw : checkQueryRamseyWitness s t (wphpPullbackAssign H f) w = true) :
    w.color = false ∧
    ∃ p : Fin N × Fin N,
      findCollisionInList f w.verts = some p ∧
      p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2 := by
  obtain ⟨hlen, hpw, hnd, hhom⟩ := (checkQueryRamseyWitness_eq_true_iff _ w).mp hw
  obtain ⟨hnoCliqueH, hnoIndepH⟩ := (eval_ramseyCNF_eq_true_iff H).mp hH
  have hcol_false : w.color = false := by
    cases hc : w.color with
    | false => rfl
    | true =>
        exfalso
        rw [hc] at hlen hhom
        simp only [↓reduceIte] at hlen
        have hinj : ∀ u ∈ w.verts, ∀ v ∈ w.verts, u ≠ v → f u ≠ f v := by
          intro u hu v hv hne
          have he := hhom u hu v hv hne
          rw [graphEdge_wphpPullbackAssign H f hne, Bool.and_eq_true, decide_eq_true_eq] at he
          exact he.1
        have hnd_map : (w.verts.map f).Nodup := rba_nodup_map_of_inj_on f hnd hinj
        refine hnoCliqueH ⟨w.verts.map f, by simp [hlen], hnd_map, fun a ha b hb hne_ab => ?_⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        have hne_uv : u ≠ v := fun he => hne_ab (by subst he; rfl)
        have he := hhom u hu v hv hne_uv
        rw [graphEdge_wphpPullbackAssign H f hne_uv, Bool.and_eq_true] at he
        exact he.2
  refine ⟨hcol_false, ?_⟩
  cases hfind : findCollisionInList f w.verts with
  | some p =>
      have hmem := List.mem_of_find?_eq_some hfind
      obtain ⟨hp1, hp2, hlt⟩ := (rba_mem_orderedPairs_of_pairwise_lt hpw).mp hmem
      have hfeq : f p.1 = f p.2 :=
        of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
      exact ⟨p, rfl, hp1, hp2, hlt, hfeq⟩
  | none =>
      exfalso
      rw [hcol_false] at hlen hhom
      simp only [Bool.false_eq_true, ↓reduceIte] at hlen
      have hinj : ∀ u ∈ w.verts, ∀ v ∈ w.verts, u ≠ v → f u ≠ f v := by
        intro u hu v hv hne
        rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
        · have hp : (u, v) ∈ orderedPairs w.verts :=
            (rba_mem_orderedPairs_of_pairwise_lt hpw).mpr ⟨hu, hv, hlt⟩
          have hn := List.find?_eq_none.mp hfind (u, v) hp
          simpa only [decide_eq_true_eq] using hn
        · have hp : (v, u) ∈ orderedPairs w.verts :=
            (rba_mem_orderedPairs_of_pairwise_lt hpw).mpr ⟨hv, hu, hgt⟩
          have hn := List.find?_eq_none.mp hfind (v, u) hp
          intro hfeq
          exact (by simpa only [decide_eq_true_eq] using hn : f v ≠ f u) hfeq.symm
      have hnd_map : (w.verts.map f).Nodup := rba_nodup_map_of_inj_on f hnd hinj
      refine hnoIndepH ⟨w.verts.map f, by simp [hlen], hnd_map, fun a ha b hb hne_ab => ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      have hne_uv : u ≠ v := fun he => hne_ab (by subst he; rfl)
      have he := hhom u hu v hv hne_uv
      rw [graphEdge_wphpPullbackAssign H f hne_uv, decide_eq_true hne_ab, Bool.true_and] at he
      exact he

/-- **Exponential Weak Pigeonhole (`4 ^ k → 2 ^ (k / 2)`) Collision Extraction via Ramsey
(`erdos_wphp_collision_via_ramsey`):**
For every `k ≥ 4`, `N ≥ 4 ^ k`, and `M ≤ 2 ^ (k / 2)`, Erdős's counting bound supplies a
`(k, k)`-Ramsey-free template `H` on `Fin M` such that for every map `f : Fin N → Fin M`,
`wphpPullbackAssign H f` admits a verified `k`-Ramsey witness `w` and **every** verified `k`-Ramsey
witness `w` constructively yields an ordered collision `u < v` with `f u = f v`. -/
theorem erdos_wphp_collision_via_ramsey {k N M : Nat} (hk : 4 ≤ k)
    (hN : 4 ^ k ≤ N) (hM : M ≤ 2 ^ (k / 2)) :
    ∃ H : Assignment (ramseyNumVars M),
      (diagRamseyCNF k M).eval H = true ∧
      ∀ f : Fin N → Fin M,
        (∃ w : QueryRamseyWitness N,
          checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true) ∧
        ∀ w : QueryRamseyWitness N,
          checkQueryRamseyWitness k k (wphpPullbackAssign H f) w = true →
          ∃ p : Fin N × Fin N,
            findCollisionInList f w.verts = some p ∧
            p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2 := by
  obtain ⟨H, hH⟩ := erdos_ramsey_sat_two_pow_half hk hM
  refine ⟨H, hH, fun f => ⟨?_, fun w hw => (wphp_reduces_to_queryRamsey hH f hw).2⟩⟩
  have hR_le : ramseyNumber k k ≤ N :=
    Nat.le_trans (diagRamseyNumber_bounds hk).2.1
      (Nat.le_trans (diagRamseyNumber_bounds hk).2.2.1
        (Nat.le_trans (diagRamseyNumber_bounds hk).2.2.2.1 hN))
  exact queryRamsey_total (by omega) (by omega) hR_le (wphpPullbackAssign H f)

/-- **Circuit-Level `WPHP → SuccinctRamsey` Reduction (`wphp_reduces_to_succinctRamsey`):**
Whenever `inst : SuccinctRamseyInstance k` (`k ≥ 2`) computes the pullback edge relation of a
compressing map `f : Fin (4 ^ k) → Fin M` against a `(k, k)`-Ramsey-free graph `H` on `Fin M`,
`inst` admits a verified `SuccinctRamseyWitness` `w` (`succinctRamsey_total`) and every verified
witness `w` constructively yields a collision `u < v` with `f u = f v` in `O(k²)` checks. -/
theorem wphp_reduces_to_succinctRamsey {k M : Nat} (hk : 2 ≤ k)
    {H : Assignment (ramseyNumVars M)} (hH : (diagRamseyCNF k M).eval H = true)
    (f : Fin (4 ^ k) → Fin M) (inst : SuccinctRamseyInstance k)
    (hinst : ∀ u v : Fin (4 ^ k), u ≠ v →
      inst.edgeColor u v = (decide (f u ≠ f v) && graphEdge H (f u) (f v))) :
    (∃ w : SuccinctRamseyWitness k, inst.checkWitness w = true) ∧
    ∀ w : SuccinctRamseyWitness k, inst.checkWitness w = true →
      w.color = false ∧
      ∃ p : Fin (4 ^ k) × Fin (4 ^ k),
        findCollisionInList f w.verts = some p ∧
        p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2 := by
  refine ⟨succinctRamsey_total hk inst, fun w hw => ?_⟩
  obtain ⟨hlen, hpw, hnd, hhom⟩ := (inst.checkWitness_eq_true_iff w).mp hw
  have hqw : checkQueryRamseyWitness k k (wphpPullbackAssign H f) ⟨w.color, w.verts⟩ = true := by
    rw [checkQueryRamseyWitness_eq_true_iff]
    refine ⟨by simp [hlen], hpw, hnd, fun u hu v hv hne => ?_⟩
    rw [graphEdge_wphpPullbackAssign H f hne, ← hinst u v hne, ← inst.graphEdge_toEdgeAssignment]
    exact hhom u hu v hv hne
  exact wphp_reduces_to_queryRamsey hH f hqw

section BoundedArithBridge

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat
open PNP.S12FreeCutElimination
open PNP.BoundedArithHierarchyCore
open PNP.KPTStudentTeacherAndT12PLS
open PNP.TFNPBoundedArithLattice
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.APC1WitnessingAndPPLS
open PNP.APC2HigherApproxCounting
open PNP.ColoredPLSAndT22Core

/-- **Syntactic `PV₁` Structured `WPHP → RamseyTFNP` Pullback (`pv1WPHPPullbackRamsey`):**
Given length parameter `lenParam` (`k = |lenParam(ρ)| + 1`, graph size `4 ^ k`), a pure `PV₁`
compressing map `fTerm(u, ρ)` (`slot 0 = u`), and a pure `PV₁` undirected template coloring
`templateEdge(a, b, ρ)` (`slot 0 = a`, `slot 1 = b`), builds the `PV1RamseyInstance ctx` assigning
edge `{u, v}` color `1` iff `f(u) ≠ f(v)` and `templateEdge(min(f(u), f(v)), max(f(u), f(v)), ρ) ≠ 0`. -/
def pv1WPHPPullbackRamsey {ctx : Nat} (lenParam : PV1Term false ctx)
    (fTerm : PV1Term false (ctx + 1)) (templateEdge : PV1Term false (ctx + 2)) :
    PV1RamseyInstance ctx where
  lenParam := lenParam
  edgeRaw :=
    let rho2 : Fin ctx → PV1Term false (ctx + 2) := fun r => .var r.succ.succ
    let fu := fTerm.subst (Fin.cases (.var 0) rho2)
    let fv := fTerm.subst (Fin.cases (.var 1) rho2)
    let lo := minTerm fu fv
    let hi := .app (max2Func (b := false)) (vec2 fu fv)
    let tpl := templateEdge.subst (Fin.cases lo (Fin.cases hi rho2))
    condSharp (.conj (.neg (.eq fu fv)) (.neg (.eq tpl zeroTerm))) oneTerm zeroTerm

/-- **Syntactic `PV₁` Collision Extraction from `RamseyTFNP` (`pv1_ramsey_extracts_wphp_collision`):**
Whenever `templateEdge` has no monochromatic `(k + 1)`-subset on `[0, M)` at parameter environment
`ρ` (`¬ ∃ c S, S.length = k + 1 ∧ IsHomogList ... M c S`) and `fTerm` maps `[0, 4 ^ k)` (indeed all
extracted witness vertices) into `[0, M)`, every `PV1RamseyInstance.IsSolution` `w` of
`pv1WPHPPullbackRamsey lenParam fTerm templateEdge` at `ρ` constructively contains indices
`i < j ≤ k` whose decoded vertices `v_i ≠ v_j` collide under `fTerm`! -/
theorem pv1_ramsey_extracts_wphp_collision {ctx : Nat}
    (lenParam : PV1Term false ctx) (fTerm : PV1Term false (ctx + 1))
    (templateEdge : PV1Term false (ctx + 2)) (ρ : Fin ctx → Nat) (M : Nat)
    (hRange : ∀ u : Nat, evalTermPure (consEnv u ρ) fTerm < M)
    (hFree : ¬ ∃ (c : Bool) (S : List Nat),
      S.length = bitLen (evalTermPure ρ lenParam) + 2 ∧
      IsHomogList (fun a b => decide (evalTermPure (consEnv a (consEnv b ρ)) templateEdge ≠ 0))
        M c S)
    {w : Nat}
    (hw : (pv1WPHPPullbackRamsey lenParam fTerm templateEdge).IsSolution ρ w) :
    let I := pv1WPHPPullbackRamsey lenParam fTerm templateEdge
    let k := bitLen (evalTermPure ρ lenParam) + 1
    let seq := BussS12Witnessing.pairNat
      (BussS12Witnessing.pairNat (evalTermPure ρ I.vertexBound) (evalTermPure ρ I.lenMask))
      (sndNat w)
    fstNat w = 0 ∧
    ∃ i ≤ k, ∃ j ≤ k, i < j ∧
      BussS12Witnessing.seqGetNat seq i ≠ BussS12Witnessing.seqGetNat seq j ∧
      evalTermPure (consEnv (BussS12Witnessing.seqGetNat seq i) ρ) fTerm =
        evalTermPure (consEnv (BussS12Witnessing.seqGetNat seq j) ρ) fTerm := by
  set I := pv1WPHPPullbackRamsey lenParam fTerm templateEdge
  set k := bitLen (evalTermPure ρ lenParam) + 1
  set seq := BussS12Witnessing.pairNat
    (BussS12Witnessing.pairNat (evalTermPure ρ I.vertexBound) (evalTermPure ρ I.lenMask))
    (sndNat w)
  let cTpl : Nat → Nat → Bool :=
    fun a b => decide (evalTermPure (consEnv a (consEnv b ρ)) templateEdge ≠ 0)
  let fEval : Nat → Nat := fun u => evalTermPure (consEnv u ρ) fTerm
  have hedgeEval : ∀ a b : Nat,
      decide (evalTermPure (consEnv a (consEnv b ρ)) I.edgeRaw ≠ 0) =
        (decide (fEval a ≠ fEval b) && symEdge cTpl (fEval a) (fEval b)) := by
    intro a b
    dsimp only [I, pv1WPHPPullbackRamsey]
    set env := consEnv a (consEnv b ρ)
    have hfu : evalTermPure env (fTerm.subst (Fin.cases (.var 0) fun r => .var r.succ.succ)) =
        fEval a := by
      rw [evalTermPure_subst]; congr 1; funext r; cases r using Fin.cases <;> rfl
    have hfv : evalTermPure env (fTerm.subst (Fin.cases (.var 1) fun r => .var r.succ.succ)) =
        fEval b := by
      rw [evalTermPure_subst]; congr 1; funext r; cases r using Fin.cases <;> rfl
    have hlo : evalTermPure env
        (minTerm (fTerm.subst (Fin.cases (.var 0) fun r => .var r.succ.succ))
          (fTerm.subst (Fin.cases (.var 1) fun r => .var r.succ.succ))) =
        Nat.min (fEval a) (fEval b) := by
      rw [evalTermPure_minTerm, hfu, hfv]
    have hhi : evalTermPure env
        (.app (max2Func (b := false))
          (vec2 (fTerm.subst (Fin.cases (.var 0) fun r => .var r.succ.succ))
            (fTerm.subst (Fin.cases (.var 1) fun r => .var r.succ.succ)))) =
        Nat.max (fEval a) (fEval b) := by
      change evalPV1Pure (max2Func (b := false)) _ = _
      rw [BussS12Witnessing.evalPV1Pure_max2, BussS12Witnessing.vec2_zero,
        BussS12Witnessing.vec2_one]
      change Nat.max (evalTermPure env _) (evalTermPure env _) = _
      rw [hfu, hfv]
    have htpl : evalTermPure env (templateEdge.subst
        (Fin.cases (minTerm (fTerm.subst (Fin.cases (.var 0) fun r => .var r.succ.succ))
            (fTerm.subst (Fin.cases (.var 1) fun r => .var r.succ.succ)))
          (Fin.cases (.app (max2Func (b := false))
              (vec2 (fTerm.subst (Fin.cases (.var 0) fun r => .var r.succ.succ))
                (fTerm.subst (Fin.cases (.var 1) fun r => .var r.succ.succ))))
            fun r => .var r.succ.succ))) =
        evalTermPure (consEnv (Nat.min (fEval a) (fEval b))
          (consEnv (Nat.max (fEval a) (fEval b)) ρ)) templateEdge := by
      rw [evalTermPure_subst]
      congr 1; funext r; cases r using Fin.cases with
      | zero => exact hlo
      | succ q => cases q using Fin.cases with
        | zero => exact hhi
        | succ _ => rfl
    have hraw : evalTermPure env I.edgeRaw =
        if (!decide (fEval a = fEval b) &&
            !decide (evalTermPure (consEnv (Nat.min (fEval a) (fEval b))
              (consEnv (Nat.max (fEval a) (fEval b)) ρ)) templateEdge = 0)) = true
        then 1 else 0 := by
      dsimp only [I, pv1WPHPPullbackRamsey]
      rw [evalTermPure_condSharp]
      simp only [evalSharp, hfu, hfv, htpl, evalTermPure_zeroTerm, evalTermPure_oneTerm]
    change decide (evalTermPure env I.edgeRaw ≠ 0) =
      (decide (fEval a ≠ fEval b) && symEdge cTpl (fEval a) (fEval b))
    rw [hraw]
    dsimp only [symEdge, cTpl]
    by_cases h1 : fEval a = fEval b <;>
      by_cases h3 : evalTermPure (consEnv (Nat.min (fEval a) (fEval b))
        (consEnv (Nat.max (fEval a) (fEval b)) ρ)) templateEdge = 0 <;>
      simp [h1, h3]
  rcases hw with ⟨_, hsol⟩
  let idxs := List.range (k + 1)
  let V := idxs.map (fun i => BussS12Witnessing.seqGetNat seq i)
  let FV := V.map fEval
  have hcol_or_homog : (∃ i ≤ k, ∃ j ≤ k, i < j ∧
      BussS12Witnessing.seqGetNat seq i ≠ BussS12Witnessing.seqGetNat seq j ∧
      fEval (BussS12Witnessing.seqGetNat seq i) =
        fEval (BussS12Witnessing.seqGetNat seq j)) := by
    by_contra hnoCol
    have hinjF : ∀ i ≤ k, ∀ j ≤ k, i < j →
        fEval (BussS12Witnessing.seqGetNat seq i) ≠
          fEval (BussS12Witnessing.seqGetNat seq j) := by
      intro i hi j hj hij hfeq
      exact hnoCol ⟨i, hi, j, hj, hij, (hsol i hi j hj hij).1, hfeq⟩
    have hFV_nd : FV.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [FV, V, idxs, List.length_map, List.length_range] at hi hj
      simp only [FV, V, idxs, List.getElem_map, List.getElem_range] at heq
      rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd heq (hinjF i (by omega) j (by omega) hlt)
      · rfl
      · exact absurd heq.symm (hinjF j (by omega) i (by omega) hgt)
    refine hFree ⟨decide (fstNat w ≠ 0), FV, ?_, ?_, hFV_nd, ?_⟩
    · simp [FV, V, idxs, k]
    · intro x hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      exact hRange u
    · intro a ha b hb hne_ab
      obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp (by simpa only [FV, V, idxs, List.map_map] using ha)
      obtain ⟨j, hj_mem, rfl⟩ := List.mem_map.mp (by simpa only [FV, V, idxs, List.map_map] using hb)
      have hi : i ≤ k := by have := List.mem_range.mp hi_mem; omega
      have hj : j ≤ k := by have := List.mem_range.mp hj_mem; omega
      have hij_ne : i ≠ j := fun he => hne_ab (by subst he; rfl)
      rcases Nat.lt_or_gt_of_ne hij_ne with hlt | hgt
      · have hs := (hsol i hi j hj hlt).2
        rw [hedgeEval] at hs
        have hminMax : symEdge cTpl
            (fEval (min (BussS12Witnessing.seqGetNat seq i)
              (BussS12Witnessing.seqGetNat seq j)))
            (fEval (max (BussS12Witnessing.seqGetNat seq i)
              (BussS12Witnessing.seqGetNat seq j))) =
            symEdge cTpl (fEval (BussS12Witnessing.seqGetNat seq i))
              (fEval (BussS12Witnessing.seqGetNat seq j)) := by
          rcases Nat.le_total (BussS12Witnessing.seqGetNat seq i)
              (BussS12Witnessing.seqGetNat seq j) with hle | hge
          · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
          · rw [Nat.min_eq_right hge, Nat.max_eq_left hge, symEdge_symm]
        have hne_f : fEval (min (BussS12Witnessing.seqGetNat seq i)
            (BussS12Witnessing.seqGetNat seq j)) ≠
            fEval (max (BussS12Witnessing.seqGetNat seq i)
              (BussS12Witnessing.seqGetNat seq j)) := by
          rcases Nat.le_total (BussS12Witnessing.seqGetNat seq i)
              (BussS12Witnessing.seqGetNat seq j) with hle | hge
          · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hne_ab
          · rw [Nat.min_eq_right hge, Nat.max_eq_left hge]; exact hne_ab.symm
        rw [decide_eq_true hne_f, Bool.true_and, hminMax] at hs
        exact hs
      · rw [symEdge_symm]
        have hs := (hsol j hj i hi hgt).2
        rw [hedgeEval] at hs
        have hminMax : symEdge cTpl
            (fEval (min (BussS12Witnessing.seqGetNat seq j)
              (BussS12Witnessing.seqGetNat seq i)))
            (fEval (max (BussS12Witnessing.seqGetNat seq j)
              (BussS12Witnessing.seqGetNat seq i))) =
            symEdge cTpl (fEval (BussS12Witnessing.seqGetNat seq j))
              (fEval (BussS12Witnessing.seqGetNat seq i)) := by
          rcases Nat.le_total (BussS12Witnessing.seqGetNat seq j)
              (BussS12Witnessing.seqGetNat seq i) with hle | hge
          · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
          · rw [Nat.min_eq_right hge, Nat.max_eq_left hge, symEdge_symm]
        have hne_f : fEval (min (BussS12Witnessing.seqGetNat seq j)
            (BussS12Witnessing.seqGetNat seq i)) ≠
            fEval (max (BussS12Witnessing.seqGetNat seq j)
              (BussS12Witnessing.seqGetNat seq i)) := by
          rcases Nat.le_total (BussS12Witnessing.seqGetNat seq j)
              (BussS12Witnessing.seqGetNat seq i) with hle | hge
          · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hne_ab.symm
          · rw [Nat.min_eq_right hge, Nat.max_eq_left hge]; exact hne_ab
        rw [decide_eq_true hne_f, Bool.true_and, hminMax] at hs
        exact hs
  obtain ⟨i, hi, j, hj, hij, hne_v, hfeq⟩ := hcol_or_homog
  have hfst0 : fstNat w = 0 := by
    by_contra hne0
    have hs := (hsol i hi j hj hij).2
    rw [hedgeEval, decide_eq_true hne0] at hs
    have hfeq_mm : fEval (min (BussS12Witnessing.seqGetNat seq i)
        (BussS12Witnessing.seqGetNat seq j)) =
        fEval (max (BussS12Witnessing.seqGetNat seq i)
          (BussS12Witnessing.seqGetNat seq j)) := by
      rcases Nat.le_total (BussS12Witnessing.seqGetNat seq i)
          (BussS12Witnessing.seqGetNat seq j) with hle | hge
      · rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; exact hfeq
      · rw [Nat.min_eq_right hge, Nat.max_eq_left hge]; exact hfeq.symm
    change (decide (fEval (min (BussS12Witnessing.seqGetNat seq i)
          (BussS12Witnessing.seqGetNat seq j)) ≠
        fEval (max (BussS12Witnessing.seqGetNat seq i)
          (BussS12Witnessing.seqGetNat seq j))) && _) = true at hs
    simp [hfeq_mm] at hs
  exact ⟨hfst0, i, hi, j, hj, hij, hne_v, hfeq⟩

/-- **Bounded-Arithmetic & Weak-Pigeonhole `TFNP` Synthesis for Ramsey
(`ramsey_bounded_arith_landscape`):**
Unites inside `PV₁`, `T¹₂ + WPHP(PV₁)`, `APC₂ = S¹₂(PV) + dWPHP(PV(Σ₁ᵇ))`, and `T²₂` / `S³₂`:
1. Constructive totality of `PV1RamseyInstance` (`ramsey_total`),
2. Dual `LossyCode` (`sWPHP` ↔ `PWPP`) collision + `dWPHP` non-monochromatic graph avoidance
   (`ramsey_avoidance_bridge_total`) and Erdős–Szekeres step density (`ramsey_majority_split_density`),
3. Syntactic provability of `LossyCode` in `T¹₂ + WPHP(PV₁)` and `dWPHP` in `APC₂`
   (`apc2_proves_ramsey`),
4. `PV₁` many-one reductions `sWPHP ↔_m PWPP`, `sWPHP ↔_m LossyCode`, `sWPHP ≤_m PPP`, and
   `sWPHP ≤_m PPLS`, alongside `T²₂` and `S³₂` totality of `CPLS` (`t22_proves_cpls`,
   `s32_proves_cpls`). -/
theorem ramsey_bounded_arith_landscape :
    (∀ {ctx : Nat} (I : PV1RamseyInstance ctx) (ρ : Fin ctx → Nat), ∃ w, I.IsSolution ρ w) ∧
    (∀ {ctx : Nat} (B : RamseyAvoidanceBridge ctx) (ρ : Fin ctx → Nat),
      (∃ w, B.toLossyCode.IsSolution ρ w) ∧ (∃ g, B.toDWPHP.IsAvoided ρ g)) ∧
    (∀ (c : Nat → Nat → Bool) (v₀ : Nat) (V' : List Nat),
      2 * (V'.filter (fun v => symEdge c v₀ v)).length ≥ V'.length ∨
      2 * (V'.filter (fun v => !symEdge c v₀ v)).length ≥ V'.length) ∧
    (∀ {ctx : Nat} (B : RamseyAvoidanceBridge ctx) (I : PV1RamseyInstance ctx),
      (∃ π : T12PlusWPHPProof true [] [B.toLossyCode.toSearchProblem.toSigma1b],
        π.maxAxDepth ≤ 2) ∧
      APC2Proof [] [dwphp2Form (.app (.ofPV1 1 succFunc) (fun _ => .ofPV1 B.toDWPHP.domBound))
        (.ofPV1 B.toDWPHP.fRaw)] ∧
      (∀ ρ : Fin ctx → Nat, ∃ w, I.IsSolution ρ w)) ∧
    (∀ {ctx : Nat} (S : PV1SWPHPInstance ctx),
      Nonempty (ManyOneReduces S.toSearchProblem (swphpToWeakPigeon S).toSearchProblem) ∧
      Nonempty (ManyOneReduces S.toSearchProblem S.toPigeon.toSearchProblem) ∧
      Nonempty (ManyOneReduces S.toSearchProblem
        (PV1PPLSInstance.mk (trivialPLSInstance ctx) (swphpToWeakPigeon S)).toSearchProblem)) ∧
    (∀ {ctx : Nat} (C : PV1CPLSInstance ctx),
      Nonempty (Ti2Proof 2 [] [C.totalityBussForm]) ∧
      Nonempty (Si2Proof 3 [] [C.totalityBussForm])) :=
  ⟨fun I ρ => ramsey_total I ρ,
   fun B ρ => ramsey_avoidance_bridge_total B ρ,
   fun c v₀ V' => ramsey_majority_split_density c v₀ V',
   fun B I => apc2_proves_ramsey B I,
   fun S => ⟨⟨swphp_reduces_to_pwpp S⟩, ⟨swphp_reduces_to_ppp S⟩, ⟨swphp_reduces_to_ppls S⟩⟩,
   fun C => ⟨⟨t22_proves_cpls C⟩, ⟨s32_proves_cpls C⟩⟩⟩

end BoundedArithBridge

/-! ## Section 3: Unconditional Black-Box Decision-Tree & `PLS` Separations (`RAMSEY ⊈ PLS`) -/

/-- Deterministic black-box decision tree querying undirected edge variables in
`Fin (ramseyNumVars N)` and returning an answer in `α`. -/
inductive EdgeDTree (N : Nat) (α : Type) where
  | leaf (val : α) : EdgeDTree N α
  | query (e : Fin (ramseyNumVars N)) (next : Bool → EdgeDTree N α) : EdgeDTree N α

/-- Worst-case edge-query depth of an `EdgeDTree`. -/
def EdgeDTree.depth {N : Nat} {α : Type} : EdgeDTree N α → Nat
  | .leaf _ => 0
  | .query _ next => 1 + Nat.max (next false).depth (next true).depth

/-- Evaluate an `EdgeDTree N α` against an undirected graph `σ : Assignment (ramseyNumVars N)`. -/
def EdgeDTree.eval {N : Nat} {α : Type} :
    EdgeDTree N α → Assignment (ramseyNumVars N) → α
  | .leaf val, _ => val
  | .query e next, σ => (next (σ e)).eval σ

private def RbaValidEmb {N M : Nat} (emb : List (Fin N × Fin M)) : Prop :=
  (emb.map Prod.fst).Nodup ∧ (emb.map Prod.snd).Nodup

private theorem rba_validEmb_nil {N M : Nat} : RbaValidEmb ([] : List (Fin N × Fin M)) :=
  ⟨List.nodup_nil, List.nodup_nil⟩

private def rbaMapEmbVertex {N M : Nat} (hM : 0 < M)
    (emb : List (Fin N × Fin M)) (u : Fin N) : Fin M :=
  match emb.find? (fun p => decide (p.1 = u)) with
  | some p => p.2
  | none => ⟨0, hM⟩

private theorem rba_mapEmbVertex_eq_of_mem {N M : Nat} (hM : 0 < M)
    {emb : List (Fin N × Fin M)} (hv : RbaValidEmb emb)
    {u : Fin N} {a : Fin M} (hmem : (u, a) ∈ emb) :
    rbaMapEmbVertex hM emb u = a := by
  dsimp only [rbaMapEmbVertex]
  cases hf : emb.find? (fun p => decide (p.1 = u)) with
  | none =>
      exfalso
      have hn := List.find?_eq_none.mp hf (u, a) hmem
      simp at hn
  | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hpu : p.1 = u := of_decide_eq_true (List.find?_eq_some_iff_append.mp hf).1
      clear hf
      induction emb with
      | nil => cases hmem
      | cons q qs ih =>
          obtain ⟨hnd1, hnd2⟩ := hv
          rw [List.map_cons, List.nodup_cons] at hnd1 hnd2
          rcases List.mem_cons.mp hmem with rfl | hmem' <;>
            rcases List.mem_cons.mp hp_mem with rfl | hp_mem'
          · rfl
          · exfalso
            exact hnd1.1 (List.mem_map.mpr ⟨p, hp_mem', hpu⟩)
          · exfalso
            exact hnd1.1 (List.mem_map.mpr ⟨(u, a), hmem', hpu.symm⟩)
          · exact ih ⟨hnd1.2, hnd2.2⟩ hmem' hp_mem'

private theorem rba_mapEmbVertex_inj_on_mem {N M : Nat} (hM : 0 < M)
    {emb : List (Fin N × Fin M)} (hv : RbaValidEmb emb)
    {u₁ u₂ : Fin N} {a₁ a₂ : Fin M}
    (hm₁ : (u₁, a₁) ∈ emb) (hm₂ : (u₂, a₂) ∈ emb)
    (heq : rbaMapEmbVertex hM emb u₁ = rbaMapEmbVertex hM emb u₂) : u₁ = u₂ := by
  rw [rba_mapEmbVertex_eq_of_mem hM hv hm₁, rba_mapEmbVertex_eq_of_mem hM hv hm₂] at heq
  subst heq
  induction emb with
  | nil => cases hm₁
  | cons q qs ih =>
      obtain ⟨hnd1, hnd2⟩ := hv
      rw [List.map_cons, List.nodup_cons] at hnd1 hnd2
      rcases List.mem_cons.mp hm₁ with rfl | hm₁'
      · rcases List.mem_cons.mp hm₂ with heq2 | hm₂'
        · exact (Prod.mk.inj heq2).1.symm
        · exfalso; exact hnd2.1 (List.mem_map.mpr ⟨(u₂, a₁), hm₂', rfl⟩)
      · rcases List.mem_cons.mp hm₂ with rfl | hm₂'
        · exfalso; exact hnd2.1 (List.mem_map.mpr ⟨(u₁, a₁), hm₁', rfl⟩)
        · exact ih ⟨hnd1.2, hnd2.2⟩ hm₁' hm₂'

private def rbaCompleteAssign {N M : Nat} (H : Assignment (ramseyNumVars M)) (hM : 0 < M)
    (emb : List (Fin N × Fin M)) : Assignment (ramseyNumVars N) :=
  fun e =>
    let uv := (decodeEdgeVar e).1
    graphEdge H (rbaMapEmbVertex hM emb uv.1) (rbaMapEmbVertex hM emb uv.2)

private theorem rba_graphEdge_completeAssign {N M : Nat}
    (H : Assignment (ramseyNumVars M)) (hM : 0 < M)
    (emb : List (Fin N × Fin M)) {u v : Fin N} (hne : u ≠ v) :
    graphEdge (rbaCompleteAssign H hM emb) u v =
      graphEdge H (rbaMapEmbVertex hM emb u) (rbaMapEmbVertex hM emb v) := by
  rcases Nat.lt_or_gt_of_ne (fun he => hne (Fin.ext he)) with hlt | hgt
  · rw [graphEdge_of_lt _ hlt]
    simp only [rbaCompleteAssign, decodeEdgeVar_edgeVar u v hlt]
  · rw [graphEdge_symm, graphEdge_of_lt _ hgt]
    simp only [rbaCompleteAssign, decodeEdgeVar_edgeVar v u hgt]
    exact graphEdge_symm H _ _

private def rbaExtendEmbOne {N M : Nat} (emb : List (Fin N × Fin M))
    (u : Fin N) : List (Fin N × Fin M) :=
  if decide (u ∈ emb.map Prod.fst) then
    emb
  else
    match (List.finRange M).filter (fun a => !decide (a ∈ emb.map Prod.snd)) with
    | a :: _ => (u, a) :: emb
    | [] => emb

private theorem rba_extendEmbOne_spec {N M : Nat} {emb : List (Fin N × Fin M)}
    (hv : RbaValidEmb emb) (hlen : emb.length < M) (u : Fin N) :
    let emb' := rbaExtendEmbOne emb u
    RbaValidEmb emb' ∧
    (∀ p ∈ emb, p ∈ emb') ∧
    emb'.length ≤ emb.length + 1 ∧
    (∃ a : Fin M, (u, a) ∈ emb') := by
  dsimp only [rbaExtendEmbOne]
  by_cases hu : u ∈ emb.map Prod.fst
  · simp only [decide_eq_true hu, ↓reduceIte]
    obtain ⟨⟨u', a⟩, hp, hfst⟩ := List.mem_map.mp hu
    dsimp only at hfst
    subst hfst
    exact ⟨hv, fun _ h => h, Nat.le_succ _, a, hp⟩
  · simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
    cases hfree : (List.finRange M).filter (fun a => !decide (a ∈ emb.map Prod.snd)) with
    | nil =>
        exfalso
        have hall : ∀ a ∈ List.finRange M, a ∈ emb.map Prod.snd := by
          intro a ha
          have hf := List.filter_eq_nil_iff.mp hfree a ha
          by_cases hm : a ∈ emb.map Prod.snd
          · exact hm
          · simp [hm] at hf
        have hsub : (List.finRange M).toFinset ⊆ (emb.map Prod.snd).toFinset := by
          intro a ha
          exact List.mem_toFinset.mpr (hall a (List.mem_toFinset.mp ha))
        have hcard1 : (List.finRange M).toFinset.card = M := by
          rw [List.toFinset_card_of_nodup (List.nodup_finRange M), List.length_finRange]
        have hcard2 : (emb.map Prod.snd).toFinset.card ≤ emb.length := by
          calc (emb.map Prod.snd).toFinset.card ≤ (emb.map Prod.snd).length :=
                List.toFinset_card_le _
            _ = emb.length := List.length_map _
        have hle := Finset.card_le_card hsub
        omega
    | cons a rest =>
        have ha_mem : a ∈ (List.finRange M).filter (fun b => !decide (b ∈ emb.map Prod.snd)) := by
          rw [hfree]; exact List.mem_cons_self
        have ha_not : a ∉ emb.map Prod.snd := by
          have hp := (List.mem_filter.mp ha_mem).2
          simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hp
        have hv' : RbaValidEmb ((u, a) :: emb) :=
          ⟨by rw [List.map_cons, List.nodup_cons]; exact ⟨hu, hv.1⟩,
           by rw [List.map_cons, List.nodup_cons]; exact ⟨ha_not, hv.2⟩⟩
        exact ⟨hv', fun _ h => List.mem_cons_of_mem _ h, Nat.le_refl _, a, List.mem_cons_self⟩

private def rbaExtendEmbList {N M : Nat} :
    List (Fin N × Fin M) → List (Fin N) → List (Fin N × Fin M)
  | emb, [] => emb
  | emb, u :: us => rbaExtendEmbList (rbaExtendEmbOne emb u) us

private theorem rba_extendEmbList_spec {N M : Nat} :
    ∀ (vs : List (Fin N)) {emb : List (Fin N × Fin M)},
      RbaValidEmb emb → emb.length + vs.length ≤ M →
      let emb' := rbaExtendEmbList emb vs
      RbaValidEmb emb' ∧
      (∀ p ∈ emb, p ∈ emb') ∧
      emb'.length ≤ emb.length + vs.length ∧
      (∀ u ∈ vs, ∃ a : Fin M, (u, a) ∈ emb')
  | [], emb, hv, _ => by
      dsimp only [rbaExtendEmbList]
      exact ⟨hv, fun _ h => h, Nat.le_add_right _ _, nofun⟩
  | u :: us, emb, hv, hbd => by
      dsimp only [rbaExtendEmbList]
      simp only [List.length_cons] at hbd
      obtain ⟨hv1, hsub1, hlen1, a, hua1⟩ := rba_extendEmbOne_spec hv (by omega) u
      obtain ⟨hv2, hsub2, hlen2, hall2⟩ :=
        rba_extendEmbList_spec us hv1 (by omega)
      refine ⟨hv2, fun p hp => hsub2 p (hsub1 p hp), by simp only [List.length_cons]; omega, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨a, hsub2 (w, a) hua1⟩
      · exact hall2 w hw'

private def rbaSimTree {N M : Nat} {α : Type} (H : Assignment (ramseyNumVars M)) (hM : 0 < M) :
    List (Fin N × Fin M) → EdgeDTree N α → α × List (Fin N × Fin M) × List (Fin N)
  | emb, .leaf val => (val, emb, [])
  | emb, .query e next =>
      let uv := (decodeEdgeVar e).1
      let emb₁ := rbaExtendEmbList emb [uv.1, uv.2]
      let bit := graphEdge H (rbaMapEmbVertex hM emb₁ uv.1) (rbaMapEmbVertex hM emb₁ uv.2)
      let res := rbaSimTree H hM emb₁ (next bit)
      (res.1, res.2.1, uv.1 :: uv.2 :: res.2.2)

private theorem rba_simTree_spec {N M : Nat} {α : Type}
    (H : Assignment (ramseyNumVars M)) (hM : 0 < M) :
    ∀ (T : EdgeDTree N α) {emb : List (Fin N × Fin M)},
      RbaValidEmb emb → emb.length + 2 * T.depth ≤ M →
      let res := rbaSimTree H hM emb T
      RbaValidEmb res.2.1 ∧
      (∀ p ∈ emb, p ∈ res.2.1) ∧
      res.2.1.length ≤ emb.length + 2 * T.depth ∧
      res.2.2.length ≤ 2 * T.depth ∧
      (∀ u ∈ res.2.2, ∃ a : Fin M, (u, a) ∈ res.2.1) ∧
      (∀ embFinal : List (Fin N × Fin M),
        RbaValidEmb embFinal →
        (∀ u ∈ res.2.2, ∀ a : Fin M, (u, a) ∈ res.2.1 → (u, a) ∈ embFinal) →
        T.eval (rbaCompleteAssign H hM embFinal) = res.1)
  | .leaf val, emb, hv, _ => by
      dsimp only [rbaSimTree, EdgeDTree.depth, EdgeDTree.eval]
      exact ⟨hv, fun _ h => h, Nat.le_add_right _ _, Nat.zero_le _, nofun, fun _ _ _ => rfl⟩
  | .query e next, emb, hv, hbd => by
      dsimp only [rbaSimTree, EdgeDTree.depth] at hbd ⊢
      set uv := (decodeEdgeVar e).1
      obtain ⟨hv1, hsub1, hlen1, hall1⟩ :=
        rba_extendEmbList_spec [uv.1, uv.2] hv (by simp; omega)
      simp only [List.length_cons, List.length_nil] at hlen1
      set bit := graphEdge H (rbaMapEmbVertex hM (rbaExtendEmbList emb [uv.1, uv.2]) uv.1)
        (rbaMapEmbVertex hM (rbaExtendEmbList emb [uv.1, uv.2]) uv.2)
      have hdepth_bit : (next bit).depth ≤ Nat.max (next false).depth (next true).depth := by
        cases bit
        · exact Nat.le_max_left _ _
        · exact Nat.le_max_right _ _
      obtain ⟨hv2, hsub2, hlen2, hqlen2, hqmem2, heval2⟩ :=
        rba_simTree_spec H hM (next bit) hv1 (by omega)
      obtain ⟨a₁, ha₁⟩ := hall1 uv.1 List.mem_cons_self
      obtain ⟨a₂, ha₂⟩ := hall1 uv.2 (List.mem_cons_of_mem _ List.mem_cons_self)
      have ha₁_2 : (uv.1, a₁) ∈ (rbaSimTree H hM (rbaExtendEmbList emb [uv.1, uv.2]) (next bit)).2.1 :=
        hsub2 _ ha₁
      have ha₂_2 : (uv.2, a₂) ∈ (rbaSimTree H hM (rbaExtendEmbList emb [uv.1, uv.2]) (next bit)).2.1 :=
        hsub2 _ ha₂
      refine ⟨hv2, fun p hp => hsub2 p (hsub1 p hp), by omega,
        by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw1
        · exact ⟨a₁, ha₁_2⟩
        · rcases List.mem_cons.mp hw1 with rfl | hw2
          · exact ⟨a₂, ha₂_2⟩
          · exact hqmem2 w hw2
      · intro embFinal hvF hagree
        dsimp only [EdgeDTree.eval]
        have ha₁_F : (uv.1, a₁) ∈ embFinal := hagree uv.1 List.mem_cons_self a₁ ha₁_2
        have ha₂_F : (uv.2, a₂) ∈ embFinal :=
          hagree uv.2 (List.mem_cons_of_mem _ List.mem_cons_self) a₂ ha₂_2
        have he_eq : rbaCompleteAssign H hM embFinal e = bit := by
          dsimp only [rbaCompleteAssign, bit, uv]
          rw [rba_mapEmbVertex_eq_of_mem hM hvF ha₁_F,
            rba_mapEmbVertex_eq_of_mem hM hvF ha₂_F,
            rba_mapEmbVertex_eq_of_mem hM hv1 ha₁,
            rba_mapEmbVertex_eq_of_mem hM hv1 ha₂]
        rw [he_eq]
        exact heval2 embFinal hvF (fun w hw a ha =>
          hagree w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) a ha)

private def rbaRestrictEmb {N M : Nat} (emb : List (Fin N × Fin M))
    (qVerts : List (Fin N)) : List (Fin N × Fin M) :=
  emb.filter (fun p => decide (p.1 ∈ qVerts))

private theorem rba_restrictEmb_spec {N M : Nat} {emb : List (Fin N × Fin M)}
    (hv : RbaValidEmb emb) (qVerts : List (Fin N)) :
    let embR := rbaRestrictEmb emb qVerts
    RbaValidEmb embR ∧
    embR.length ≤ qVerts.length ∧
    (∀ u ∈ qVerts, ∀ a : Fin M, (u, a) ∈ emb → (u, a) ∈ embR) := by
  let embR := rbaRestrictEmb emb qVerts
  have hsub : embR.Sublist emb := List.filter_sublist
  have hvR : RbaValidEmb embR :=
    ⟨hv.1.sublist (hsub.map Prod.fst), hv.2.sublist (hsub.map Prod.snd)⟩
  have hsub_fin : (embR.map Prod.fst).toFinset ⊆ qVerts.toFinset := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    exact List.mem_toFinset.mpr (of_decide_eq_true (List.mem_filter.mp hp).2)
  have hlenR : embR.length ≤ qVerts.length := by
    have hc1 : (embR.map Prod.fst).toFinset.card = embR.length := by
      rw [List.toFinset_card_of_nodup hvR.1, List.length_map]
    have hc2 : qVerts.toFinset.card ≤ qVerts.length := List.toFinset_card_le qVerts
    have hle := Finset.card_le_card hsub_fin
    omega
  refine ⟨hvR, hlenR, fun u hu a ha => ?_⟩
  exact List.mem_filter.mpr ⟨ha, decide_eq_true hu⟩

private theorem rba_false_of_embedded_witness {s t N M : Nat}
    {H : Assignment (ramseyNumVars M)} (hH : (ramseyCNF s t M).eval H = true)
    (hM : 0 < M) {emb : List (Fin N × Fin M)} (hv : RbaValidEmb emb)
    (w : QueryRamseyWitness N)
    (hemb : ∀ u ∈ w.verts.take (if w.color then s else t), ∃ a : Fin M, (u, a) ∈ emb) :
    checkQueryRamseyWitness s t (rbaCompleteAssign H hM emb) w = false := by
  cases hchk : checkQueryRamseyWitness s t (rbaCompleteAssign H hM emb) w with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨hlen, _, hnd, hhom⟩ := (checkQueryRamseyWitness_eq_true_iff _ w).mp hchk
      obtain ⟨hnoCliqueH, hnoIndepH⟩ := (eval_ramseyCNF_eq_true_iff H).mp hH
      have hall_mem : ∀ u ∈ w.verts, ∃ a : Fin M, (u, a) ∈ emb := by
        intro u hu
        have htake : w.verts.take (if w.color then s else t) = w.verts := by
          rw [← hlen, List.take_length]
        rw [← htake] at hu
        exact hemb u hu
      let fMap : Fin N → Fin M := rbaMapEmbVertex hM emb
      have hinj : ∀ u ∈ w.verts, ∀ v ∈ w.verts, u ≠ v → fMap u ≠ fMap v := by
        intro u hu v hv_mem hne hfeq
        obtain ⟨au, hau⟩ := hall_mem u hu
        obtain ⟨av, hav⟩ := hall_mem v hv_mem
        exact hne (rba_mapEmbVertex_inj_on_mem hM hv hau hav hfeq)
      have hnd_map : (w.verts.map fMap).Nodup := rba_nodup_map_of_inj_on fMap hnd hinj
      have hmono_map : IsMonochromaticList H w.color (w.verts.map fMap) := by
        refine ⟨hnd_map, fun a ha b hb hne_ab => ?_⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        have hne_uv : u ≠ v := fun he => hne_ab (by subst he; rfl)
        have he := hhom u hu v hv hne_uv
        rwa [rba_graphEdge_completeAssign H hM emb hne_uv] at he
      cases hc : w.color with
      | true =>
          rw [hc] at hlen hmono_map
          simp only [↓reduceIte] at hlen
          exact hnoCliqueH ⟨w.verts.map fMap, by simp [hlen], hmono_map⟩
      | false =>
          rw [hc] at hlen hmono_map
          simp only [Bool.false_eq_true, ↓reduceIte] at hlen
          exact hnoIndepH ⟨w.verts.map fMap, by simp [hlen], hmono_map⟩

/-- **Unconditional Exponential Decision-Tree Lower Bound on `QueryRamsey`
(`queryRamsey_decision_tree_exp_lb`):**
For every `k ≥ 4` and `N ≥ 4 ^ k`:
1. `QueryRamsey k k N` is total (`∀ σ, ∃ w, checkQueryRamseyWitness k k σ w = true`), and
2. for every deterministic edge-query decision tree `T : EdgeDTree N (QueryRamseyWitness N)` with
   `2 * T.depth + k ≤ 2 ^ (k / 2)` (in particular any `poly(k)`-depth tree at `N = 4 ^ k`), there
   exists an explicit graph `σ : Assignment (ramseyNumVars N)` on which `T.eval σ` fails
   `checkQueryRamseyWitness k k σ`. -/
theorem queryRamsey_decision_tree_exp_lb {k N : Nat} (hk : 4 ≤ k) (hN : 4 ^ k ≤ N)
    (T : EdgeDTree N (QueryRamseyWitness N))
    (hdepth : 2 * T.depth + k ≤ 2 ^ (k / 2)) :
    (∀ σ : Assignment (ramseyNumVars N),
      ∃ w : QueryRamseyWitness N, checkQueryRamseyWitness k k σ w = true) ∧
    (∃ σ : Assignment (ramseyNumVars N),
      checkQueryRamseyWitness k k σ (T.eval σ) = false) := by
  have hR_le : ramseyNumber k k ≤ N :=
    Nat.le_trans (diagRamseyNumber_bounds hk).2.1
      (Nat.le_trans (diagRamseyNumber_bounds hk).2.2.1
        (Nat.le_trans (diagRamseyNumber_bounds hk).2.2.2.1 hN))
  refine ⟨queryRamsey_total (by omega) (by omega) hR_le, ?_⟩
  let M := 2 ^ (k / 2)
  have hM : 0 < M := Nat.two_pow_pos (k / 2)
  obtain ⟨H, hH⟩ := erdos_ramsey_sat_two_pow_half hk (Nat.le_refl M)
  obtain ⟨hv1, _, hlen1, _, _, heval1⟩ :=
    rba_simTree_spec H hM T rba_validEmb_nil (by simp [M]; omega)
  simp only [List.length_nil, Nat.zero_add] at hlen1
  let wOut := (rbaSimTree H hM [] T).1
  let cand := wOut.verts.take (if wOut.color then k else k)
  have hcand_len : cand.length ≤ k := by simp [cand]
  have hbd2 : (rbaSimTree H hM [] T).2.1.length + cand.length ≤ M :=
    Nat.le_trans (Nat.add_le_add hlen1 hcand_len) hdepth
  obtain ⟨hv2, hsub2, _, hall2⟩ := rba_extendEmbList_spec cand hv1 hbd2
  let emb₂ := rbaExtendEmbList (rbaSimTree H hM [] T).2.1 cand
  refine ⟨rbaCompleteAssign H hM emb₂, ?_⟩
  have heq : T.eval (rbaCompleteAssign H hM emb₂) = wOut :=
    heval1 emb₂ hv2 (fun u _ a ha => hsub2 (u, a) ha)
  rw [heq]
  exact rba_false_of_embedded_witness hH hM hv2 wOut hall2

/-- Black-box query reduction from `(k, k)`-Ramsey search on `N` vertices to Polynomial Local
Search (`PLS`) over state space `State`: specifies an initial state `init`, edge-query decision
trees `costTree s` and `nextTree s` defining the `PLS` objective and neighborhood step, and a
witness-extraction decision tree `witTree s` mapping any `PLS` local optimum to a candidate
`QueryRamseyWitness N`. -/
structure BlackBoxPLSReduction (N : Nat) (State : Type) where
  -- Distinguished initial `PLS` state.
  init : State
  -- Edge-query decision tree computing the natural-number `PLS` cost at state `s`.
  costTree : State → EdgeDTree N Nat
  -- Edge-query decision tree computing the neighbor `next(s)` at state `s`.
  nextTree : State → EdgeDTree N State
  -- Edge-query decision tree extracting a candidate Ramsey witness from a `PLS` solution `s`.
  witTree : State → EdgeDTree N (QueryRamseyWitness N)

/-- Uniform query-depth bound `d` on all decision trees of a `BlackBoxPLSReduction`. -/
def BlackBoxPLSReduction.MaxDepth {N : Nat} {State : Type}
    (R : BlackBoxPLSReduction N State) (d : Nat) : Prop :=
  ∀ s : State,
    (R.costTree s).depth ≤ d ∧
    (R.nextTree s).depth ≤ d ∧
    (R.witTree s).depth ≤ d

/-- `PLS` local-optimality condition under `σ`: moving from `s` to `(R.nextTree s).eval σ` does
not strictly decrease `R.costTree`. -/
def BlackBoxPLSReduction.IsLocalOpt {N : Nat} {State : Type}
    (R : BlackBoxPLSReduction N State) (σ : Assignment (ramseyNumVars N)) (s : State) : Prop :=
  (R.costTree s).eval σ ≤ (R.costTree ((R.nextTree s).eval σ)).eval σ

private theorem rba_pls_adversary_descent {k N M d : Nat} {State : Type}
    (R : BlackBoxPLSReduction N State) (hd : R.MaxDepth d)
    {H : Assignment (ramseyNumVars M)} (hH : (diagRamseyCNF k M).eval H = true)
    (hM : 0 < M) (hbudget : 8 * d + k ≤ M) :
    ∀ (c : Nat) (s : State) (emb : List (Fin N × Fin M)),
      RbaValidEmb emb →
      emb.length ≤ 2 * d →
      (∀ embFinal : List (Fin N × Fin M),
        RbaValidEmb embFinal → (∀ p ∈ emb, p ∈ embFinal) →
        (R.costTree s).eval (rbaCompleteAssign H hM embFinal) = c) →
      ∃ (σ : Assignment (ramseyNumVars N)) (sStar : State),
        R.IsLocalOpt σ sStar ∧
        checkQueryRamseyWitness k k σ ((R.witTree sStar).eval σ) = false := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      intro s emb hv hlen hevalC
      have hd_s := hd s
      have hbd1 : emb.length + 2 * (R.nextTree s).depth ≤ M := by
        have := hd_s.2.1; omega
      obtain ⟨hv1, hsub1, hlen1, _, _, hevalNext⟩ :=
        rba_simTree_spec H hM (R.nextTree s) hv hbd1
      have hlen1_4d : (rbaSimTree H hM emb (R.nextTree s)).2.1.length ≤ 4 * d := by
        have := hd_s.2.1; omega
      let s' := (rbaSimTree H hM emb (R.nextTree s)).1
      have hd_s' := hd s'
      have hbd2 : (rbaSimTree H hM emb (R.nextTree s)).2.1.length + 2 * (R.costTree s').depth ≤ M := by
        have := hd_s'.1; omega
      obtain ⟨hv2, hsub2, hlen2, hqlen2, _, hevalCost'⟩ :=
        rba_simTree_spec H hM (R.costTree s') hv1 hbd2
      have hlen2_6d :
          (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1 (R.costTree s')).2.1.length ≤
            6 * d := by
        have := hd_s'.1; omega
      have hqlen2_2d :
          (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1 (R.costTree s')).2.2.length ≤
            2 * d :=
        Nat.le_trans hqlen2 (Nat.mul_le_mul_left 2 hd_s'.1)
      let c' := (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1 (R.costTree s')).1
      by_cases hlt : c' < c
      · obtain ⟨hvR, hlenR, hagreeR⟩ := rba_restrictEmb_spec hv2
          (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1 (R.costTree s')).2.2
        exact ih c' hlt s' _ hvR (Nat.le_trans hlenR hqlen2_2d)
          (fun embFinal hvF hsubF =>
            hevalCost' embFinal hvF (fun u hu a ha => hsubF _ (hagreeR u hu a ha)))
      · have hle_cc' : c ≤ c' := Nat.le_of_not_lt hlt
        have hbd3 :
            (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1 (R.costTree s')).2.1.length +
              2 * (R.witTree s).depth ≤ M := by
          have := hd_s.2.2; omega
        obtain ⟨hv3, hsub3, hlen3, _, _, hevalWit⟩ :=
          rba_simTree_spec H hM (R.witTree s) hv2 hbd3
        have hlen3_8d :
            (rbaSimTree H hM
              (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1 (R.costTree s')).2.1
              (R.witTree s)).2.1.length ≤ 8 * d := by
          have := hd_s.2.2; omega
        let wOut :=
          (rbaSimTree H hM
            (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1 (R.costTree s')).2.1
            (R.witTree s)).1
        let cand := wOut.verts.take (if wOut.color then k else k)
        have hcand_len : cand.length ≤ k := by simp [cand]
        have hbd4 :
            (rbaSimTree H hM
              (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1 (R.costTree s')).2.1
              (R.witTree s)).2.1.length + cand.length ≤ M :=
          Nat.le_trans (Nat.add_le_add hlen3_8d hcand_len) hbudget
        obtain ⟨hv4, hsub4, _, hall4⟩ := rba_extendEmbList_spec cand hv3 hbd4
        let emb₃ :=
          (rbaSimTree H hM
            (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1 (R.costTree s')).2.1
            (R.witTree s)).2.1
        let emb₄ := rbaExtendEmbList emb₃ cand
        let σ := rbaCompleteAssign H hM emb₄
        have h24 : ∀ p ∈ (rbaSimTree H hM (rbaSimTree H hM emb (R.nextTree s)).2.1
            (R.costTree s')).2.1, p ∈ emb₄ := fun p hp => hsub4 _ (hsub3 _ hp)
        have h14 : ∀ p ∈ (rbaSimTree H hM emb (R.nextTree s)).2.1, p ∈ emb₄ :=
          fun p hp => h24 _ (hsub2 _ hp)
        have h04 : ∀ p ∈ emb, p ∈ emb₄ := fun p hp => h14 _ (hsub1 _ hp)
        have hc_eq : (R.costTree s).eval σ = c := hevalC emb₄ hv4 h04
        have hs'_eq : (R.nextTree s).eval σ = s' :=
          hevalNext emb₄ hv4 (fun _ _ a ha => h14 _ ha)
        have hc'_eq : (R.costTree s').eval σ = c' :=
          hevalCost' emb₄ hv4 (fun _ _ a ha => h24 _ ha)
        have hw_eq : (R.witTree s).eval σ = wOut :=
          hevalWit emb₄ hv4 (fun _ _ a ha => hsub4 _ ha)
        refine ⟨σ, s, ?_, ?_⟩
        · dsimp only [BlackBoxPLSReduction.IsLocalOpt]
          rw [hc_eq, hs'_eq, hc'_eq]
          exact hle_cc'
        · rw [hw_eq]
          exact rba_false_of_embedded_witness hH hM hv4 wOut hall4

/-- **Unconditional Black-Box Separation `RAMSEY ⊈ PLS` (`queryRamsey_not_reducible_to_pls`,
Buss–Kołodziejczyk–Thapen *JSL* 2014 / Beame–Cook–Edmonds–Impagliazzo–Pitassi *JCSS* 1998):**
For every `k ≥ 4`, `N ≥ 4 ^ k`, arbitrary `PLS` state space `State`, and black-box `PLS` reduction
`R : BlackBoxPLSReduction N State` of query depth `≤ d` with `8 * d + k ≤ 2 ^ (k / 2)` (so every
`poly(k)`-query reduction at `N = 4 ^ k` is ruled out for sufficiently large `k`):
1. `QueryRamsey k k N` is total on all `2 ^ (ramseyNumVars N)` graphs, yet
2. there exist an explicit graph `σ : Assignment (ramseyNumVars N)` and a certified `PLS` local
   optimum `sStar : State` (`R.IsLocalOpt σ sStar`) whose extracted output `(R.witTree sStar).eval σ`
   fails `checkQueryRamseyWitness k k σ`. -/
theorem queryRamsey_not_reducible_to_pls {k N d : Nat} {State : Type}
    (hk : 4 ≤ k) (hN : 4 ^ k ≤ N) (R : BlackBoxPLSReduction N State)
    (hd : R.MaxDepth d) (hbudget : 8 * d + k ≤ 2 ^ (k / 2)) :
    (∀ σ : Assignment (ramseyNumVars N),
      ∃ w : QueryRamseyWitness N, checkQueryRamseyWitness k k σ w = true) ∧
    (∃ (σ : Assignment (ramseyNumVars N)) (sStar : State),
      R.IsLocalOpt σ sStar ∧
      checkQueryRamseyWitness k k σ ((R.witTree sStar).eval σ) = false) := by
  have hR_le : ramseyNumber k k ≤ N :=
    Nat.le_trans (diagRamseyNumber_bounds hk).2.1
      (Nat.le_trans (diagRamseyNumber_bounds hk).2.2.1
        (Nat.le_trans (diagRamseyNumber_bounds hk).2.2.2.1 hN))
  refine ⟨queryRamsey_total (by omega) (by omega) hR_le, ?_⟩
  let M := 2 ^ (k / 2)
  have hM : 0 < M := Nat.two_pow_pos (k / 2)
  obtain ⟨H, hH⟩ := erdos_ramsey_sat_two_pow_half hk (Nat.le_refl M)
  have hd_init := (hd R.init).1
  obtain ⟨hv0, _, _, hqlen0, _, heval0⟩ :=
    rba_simTree_spec H hM (R.costTree R.init) rba_validEmb_nil (by simp [M]; omega)
  have hqlen0_2d : (rbaSimTree H hM [] (R.costTree R.init)).2.2.length ≤ 2 * d :=
    Nat.le_trans hqlen0 (Nat.mul_le_mul_left 2 hd_init)
  obtain ⟨hvR, hlenR, hagreeR⟩ := rba_restrictEmb_spec hv0
    (rbaSimTree H hM [] (R.costTree R.init)).2.2
  exact rba_pls_adversary_descent R hd hH hM hbudget
    (rbaSimTree H hM [] (R.costTree R.init)).1 R.init _ hvR
    (Nat.le_trans hlenR hqlen0_2d) (fun embFinal hvF hsubF =>
      heval0 embFinal hvF (fun u hu a ha => hsubF _ (hagreeR u hu a ha)))

end PNP.RamseyBoundedArithAndTFNP
