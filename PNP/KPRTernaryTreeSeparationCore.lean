/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KPRHomomorphismSeparationsCore

/-!
# KPR Ternary Tree Separation: `mVBP ⊊ mVP`

This module formalizes Section 3 of Komarath, Pandey, and Rahul (*Algorithmica* 2023,
`doi:10.1007/s00453-023-01108-0`, `arXiv:2011.04778`), proving the strict monotone
separation `mVBP ⊊ mVP`:

1. **Ternary Tree Homomorphism Polynomials (`lhomTernaryTreeFamily`):**
   - Sets `ternaryHeight n = Nat.log2 (n + 1) + 1`, giving complete ternary trees
     `T_3(h(n))` with `|V(T_3(h(n)))| ≤ 9 * (n + 1)^2` and `|E(T_3(h(n)))| < 9 * (n + 1)^2`,
     and verifies `NoIsolatedVerts (ternaryTreeGraph h)` for `h ≥ 1`.
2. **`mVP` Upper Bound via Bottom-Up Tree DP (`lhomTernaryTreeFamily_inMVP`):**
   - Constructs a `MonotoneAlgCirc` `emitTreeDP` evaluating `treeDPGen` bottom-up over
     `T_3(h)`, proves the root-fixed DP identity `treeDPGen_eq_root_sum`, establishes
     `WellFormed` and `O((n + 1)^4)` gate complexity, and concludes `lhomTernaryTreeFamily ∈ mVP`.
3. **`mVBP` Lower Bound via Prefix/Suffix ABP Decomposition (`lhomTernaryTreeFamily_not_inMVBP`):**
   - For any monotone ABP `A` computing `LHom_{T_3(h), V}`, builds forward prefix polynomials
     `monoABPPrefixPoly` and backward suffix polynomials `monoABPSuffixPoly` at every ABP vertex.
   - Extracts a gradual monotone edge-sweep chain along any monomial trace to sink `A.numVerts - 1`,
     invokes `ternaryTree_edgeSweep_bottleneck` and `lhom_twoFactor_card_le` to prove the
     unconditional lower bound `V ^ h ≤ A.size`, and concludes `lhomTernaryTreeFamily ∉ mVBP`.
4. **Strict Monotone Hierarchy Theorem (`kpr_monotone_hierarchy_separations`):**
   - Combines `imvf_subset_imvbp`, `imvbp_subset_imvp`, `mvp_subset_vp`,
     `lhomPathFamily_inMVBP`, `lhomPathFamily_not_inMVF`, `lhomTernaryTreeFamily_inMVP`,
     and `lhomTernaryTreeFamily_not_inMVBP` into `mVF ⊊ mVBP ⊊ mVP ⊆ VP`.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.KPRTernaryTreeSeparationCore

open scoped BigOperators
open PNP.MonotoneAlgebraicCore
open PNP.MonotoneHomomorphismHierarchyCore
open PNP.KPRHomomorphismSeparationsCore

/-! ## Section 1: Ternary Tree Bounds & Polynomial Family -/

/-- Height schedule `h(n) = ⌊log₂(n + 1)⌋ + 1 ≥ 1` for the KPR ternary tree family. -/
def ternaryHeight (n : Nat) : Nat :=
  Nat.log2 (n + 1) + 1

private theorem two_mul_ternaryVertCount_add_one :
    ∀ h : Nat, 2 * ternaryVertCount h + 1 = 3 ^ (h + 1)
  | 0 => rfl
  | h + 1 => by
      have ih := two_mul_ternaryVertCount_add_one h
      dsimp only [ternaryVertCount]
      rw [pow_succ']
      omega

/-- Every complete ternary tree satisfies `ternaryVertCount h ≤ 3 ^ (h + 1)`. -/
theorem ternaryVertCount_le_pow (h : Nat) : ternaryVertCount h ≤ 3 ^ (h + 1) := by
  have h2 := two_mul_ternaryVertCount_add_one h
  omega

/-- Every `h : Nat` satisfies `h ≤ ternaryVertCount h`. -/
theorem height_le_ternaryVertCount : ∀ h : Nat, h ≤ ternaryVertCount h
  | 0 => by decide
  | h + 1 => by
      have ih := height_le_ternaryVertCount h
      dsimp only [ternaryVertCount]
      omega

private theorem two_pow_log2_le : ∀ m : Nat, 1 ≤ m → 2 ^ Nat.log2 m ≤ m
  | m, hm => by
      by_cases h2 : 2 ≤ m
      · rw [Nat.log2_def, ite_eq_left h2]
        have ih := two_pow_log2_le (m / 2) (by omega)
        rw [Nat.pow_succ]
        omega
      · have hm1 : m = 1 := by omega
        subst hm1
        decide
termination_by m _ => m
decreasing_by omega

/-- For every positive `m`, `3 ^ Nat.log2 m ≤ m ^ 2`. -/
theorem three_pow_log2_le_sq {m : Nat} (hm : 1 ≤ m) : 3 ^ Nat.log2 m ≤ m ^ 2 := by
  have h1 : 3 ^ Nat.log2 m ≤ 4 ^ Nat.log2 m :=
    Nat.pow_le_pow_left (by decide : 3 ≤ 4) (Nat.log2 m)
  have h2 : 4 ^ Nat.log2 m = (2 ^ Nat.log2 m) ^ 2 := by
    calc 4 ^ Nat.log2 m = (2 * 2) ^ Nat.log2 m := rfl
      _ = 2 ^ Nat.log2 m * 2 ^ Nat.log2 m := Nat.mul_pow 2 2 (Nat.log2 m)
      _ = (2 ^ Nat.log2 m) ^ 2 := by ring
  have h3 : (2 ^ Nat.log2 m) ^ 2 ≤ m ^ 2 :=
    Nat.pow_le_pow_left (two_pow_log2_le m hm) 2
  exact Nat.le_trans h1 (h2 ▸ h3)

/-- Vertex count of `T_3(ternaryHeight n)` is bounded by `9 * (n + 1) ^ 2`. -/
theorem ternaryVertCount_ternaryHeight_le (n : Nat) :
    ternaryVertCount (ternaryHeight n) ≤ 9 * (n + 1) ^ 2 := by
  have hpow : ternaryVertCount (ternaryHeight n) ≤ 3 ^ (Nat.log2 (n + 1) + 2) :=
    ternaryVertCount_le_pow (ternaryHeight n)
  have h3 := three_pow_log2_le_sq (Nat.succ_pos n)
  have hmul : 3 ^ (Nat.log2 (n + 1) + 2) = 9 * 3 ^ Nat.log2 (n + 1) := by
    rw [pow_add]
    ring
  rw [hmul] at hpow
  exact Nat.le_trans hpow (Nat.mul_le_mul_left 9 h3)

private theorem ternaryTreeEdges_len : ∀ h : Nat, (ternaryTreeEdges h).length = ternaryEdgeCount h
  | 0 => rfl
  | h + 1 => by
      have ih := ternaryTreeEdges_len h
      dsimp only [ternaryTreeEdges, ternaryEdgeCount]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, ih]
      omega

/-- Every complete ternary tree of height `h ≥ 1` has no isolated vertices. -/
theorem ternaryTree_noIsolated : ∀ h : Nat, 1 ≤ h → NoIsolatedVerts (ternaryTreeGraph h)
  | 0, hh => absurd hh (by decide)
  | 1, _ => by
      intro v
      dsimp only [ternaryTreeGraph, ternaryTreeEdges, ternaryVertCount] at v ⊢
      fin_cases v
      · exact ⟨⟨0, by decide⟩, Or.inl (by decide)⟩
      · exact ⟨⟨0, by decide⟩, Or.inr (by decide)⟩
      · exact ⟨⟨1, by decide⟩, Or.inr (by decide)⟩
      · exact ⟨⟨2, by decide⟩, Or.inr (by decide)⟩
  | h + 2, _ => by
      have ih := ternaryTree_noIsolated (h + 1) (Nat.succ_pos h)
      let H := h + 1
      let n := ternaryVertCount H
      have hn_pos : 0 < n := by
        have h1 : ternaryEdgeCount H + 1 = ternaryVertCount H := ternaryEdgeCount_add_one H
        change 0 < ternaryVertCount H
        omega
      intro v
      by_cases hv0 : v.val = 0
      · refine ⟨⟨0, by dsimp [ternaryTreeGraph, ternaryTreeEdges]; simp⟩, Or.inl ?_⟩
        apply Fin.ext
        dsimp only [edgeU, ternaryTreeGraph, ternaryTreeEdges]
        exact hv0.symm
      · have hpos_v : 1 ≤ v.val := Nat.pos_of_ne_zero hv0
        have hv_lt : v.val < 1 + 3 * n := v.isLt
        let rem := v.val - 1
        let k := rem / n
        let r := rem % n
        have hk_lt : k < 3 := by dsimp [k, rem]; exact Nat.div_lt_of_lt_mul (by omega)
        have hr_lt : r < n := Nat.mod_lt rem hn_pos
        have hv_eq : v.val = r + (1 + k * n) := by
          have hdm := Nat.div_add_mod' rem n
          dsimp only [k, r, rem] at hdm ⊢
          omega
        obtain ⟨es, hinc⟩ := ih ⟨r, hr_lt⟩
        have hes_mem : (ternaryTreeGraph H).edges[es] ∈ ternaryTreeEdges H :=
          List.getElem_mem es.isLt
        have hmapped_mem :
            (((ternaryTreeGraph H).edges[es]).1 + (1 + k * n),
             ((ternaryTreeGraph H).edges[es]).2 + (1 + k * n)) ∈
            ternaryTreeEdges (H + 1) := by
          dsimp only [ternaryTreeEdges]
          have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
            generalize hk_v : k = kv at hk_lt ⊢
            omega
          rcases hk_cases with hk' | hk' | hk'
          · rw [hk']
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
            exact List.mem_map.mpr ⟨_, hes_mem, Prod.ext (by omega) (by omega)⟩
          · rw [hk']
            refine List.mem_append_left _ (List.mem_append_right _ ?_)
            exact List.mem_map.mpr ⟨_, hes_mem, Prod.ext (by dsimp [n]; omega) (by dsimp [n]; omega)⟩
          · rw [hk']
            refine List.mem_append_right _ ?_
            exact List.mem_map.mpr ⟨_, hes_mem, Prod.ext (by dsimp [n]; omega) (by dsimp [n]; omega)⟩
        obtain ⟨idx, hidx, he_eq⟩ := List.mem_iff_getElem.mp hmapped_mem
        let ep : Fin (ternaryTreeGraph (H + 1)).edges.length := ⟨idx, hidx⟩
        refine ⟨ep, ?_⟩
        rcases hinc with hU | hV
        · left
          apply Fin.ext
          have hr1 : ((ternaryTreeGraph H).edges[es]).1 = r := congrArg Fin.val hU
          have hfst : ((ternaryTreeGraph (H + 1)).edges[ep]).1 =
              ((ternaryTreeGraph H).edges[es]).1 + (1 + k * n) :=
            congrArg Prod.fst he_eq
          change ((ternaryTreeGraph (H + 1)).edges[ep]).1 = v.val
          rw [hfst, hr1, hv_eq]
        · right
          apply Fin.ext
          have hr2 : ((ternaryTreeGraph H).edges[es]).2 = r := congrArg Fin.val hV
          have hsnd : ((ternaryTreeGraph (H + 1)).edges[ep]).2 =
              ((ternaryTreeGraph H).edges[es]).2 + (1 + k * n) :=
            congrArg Prod.snd he_eq
          change ((ternaryTreeGraph (H + 1)).edges[ep]).2 = v.val
          rw [hsnd, hr2, hv_eq]

/-- Layered ternary-tree homomorphism polynomial family `LHom_{T_3(h(n)), n + 2}`. -/
def lhomTernaryTreeFamily : PolyFamily :=
  lhomPolyFamily (fun n => ternaryTreeGraph (ternaryHeight n)) (fun n => n + 2)

/-! ## Section 2: `mVP` Upper Bound via Bottom-Up Tree DP (`emitTreeDP`) -/

private theorem wire_valid_mono {N : Nat} {a b : Nat} (h : a ≤ b) (w : MonoAlgWire N) :
    w.valid a = true → w.valid b = true := by
  cases w with
  | const _ => intro _; rfl
  | var _ => intro _; rfl
  | gate idx =>
      simp only [MonoAlgWire.valid, decide_eq_true_eq]
      omega

private theorem gate_valid_mono {N : Nat} {a b : Nat} (h : a ≤ b) (g : MonoAlgGate N) :
    g.valid a = true → g.valid b = true := by
  cases g with
  | add l r =>
      simp only [MonoAlgGate.valid, Bool.and_eq_true]
      exact fun ⟨hl, hr⟩ => ⟨wire_valid_mono h l hl, wire_valid_mono h r hr⟩
  | mul l r =>
      simp only [MonoAlgGate.valid, Bool.and_eq_true]
      exact fun ⟨hl, hr⟩ => ⟨wire_valid_mono h l hl, wire_valid_mono h r hr⟩

private theorem evalMonoAlgGates_len {N : Nat} {S : Type*} [Semiring S] (x : Fin N → S) :
    ∀ (gs : List (MonoAlgGate N)) (acc : List S),
      (evalMonoAlgGates x gs acc).length = acc.length + gs.length
  | [], acc => by simp [evalMonoAlgGates]
  | g :: gs, acc => by
      unfold evalMonoAlgGates
      rw [List.foldl_cons]
      have ih := evalMonoAlgGates_len x gs (acc ++ [g.eval x acc])
      unfold evalMonoAlgGates at ih
      rw [ih, List.length_append, List.length_singleton]
      rw [List.length_cons]
      omega

private theorem evalMonoAlgGates_getD_prefix {N : Nat} {S : Type*} [Semiring S] (x : Fin N → S) :
    ∀ (gs : List (MonoAlgGate N)) (acc : List S) (idx : Nat),
      idx < acc.length → (evalMonoAlgGates x gs acc).getD idx 0 = acc.getD idx 0
  | [], acc, _, _ => rfl
  | g :: gs, acc, idx, hidx => by
      have ih := evalMonoAlgGates_getD_prefix x gs (acc ++ [g.eval x acc]) idx
        (by rw [List.length_append, List.length_singleton]; omega)
      have hp : (acc ++ [g.eval x acc]).getD idx 0 = acc.getD idx 0 := by
        simp only [List.getD, List.getElem?_append_left hidx]
      exact ih.trans hp

private theorem evalMonoAlgGates_append {N : Nat} {S : Type*} [Semiring S] (x : Fin N → S)
    (gs₁ gs₂ : List (MonoAlgGate N)) (acc : List S) :
    evalMonoAlgGates x (gs₁ ++ gs₂) acc = evalMonoAlgGates x gs₂ (evalMonoAlgGates x gs₁ acc) := by
  unfold evalMonoAlgGates
  exact List.foldl_append

private theorem wire_eval_extend {N : Nat} {S : Type*} [Semiring S] (x : Fin N → S)
    (gs : List (MonoAlgGate N)) (acc : List S) (w : MonoAlgWire N)
    (hw : w.valid acc.length = true) :
    w.eval x (evalMonoAlgGates x gs acc) = w.eval x acc := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      simp only [MonoAlgWire.valid, decide_eq_true_eq] at hw
      exact evalMonoAlgGates_getD_prefix x gs acc idx hw

/-- Specification invariant for a monotone gate-list builder extending `gs`. -/
private def GatesExtend {N : Nat} (gs gs' : List (MonoAlgGate N)) : Prop :=
  (∃ ext, gs' = gs ++ ext) ∧
    ∀ i (hi : i < gs'.length), gs.length ≤ i → gs'[i].valid i = true

private theorem gatesExtend_refl {N : Nat} (gs : List (MonoAlgGate N)) :
    GatesExtend gs gs :=
  ⟨⟨[], (List.append_nil gs).symm⟩, fun _ hi hge => absurd hge (Nat.not_le_of_gt hi)⟩

private theorem gatesExtend_trans {N : Nat} {gs₁ gs₂ gs₃ : List (MonoAlgGate N)}
    (h12 : GatesExtend gs₁ gs₂) (h23 : GatesExtend gs₂ gs₃) :
    GatesExtend gs₁ gs₃ := by
  rcases h12 with ⟨⟨e1, rfl⟩, hv12⟩
  rcases h23 with ⟨⟨e2, rfl⟩, hv23⟩
  refine ⟨⟨e1 ++ e2, by rw [List.append_assoc]⟩, fun i hi hge => ?_⟩
  by_cases hmid : i < (gs₁ ++ e1).length
  · have hlt2 := hv12 i hmid hge
    let gs12 := gs₁ ++ e1
    let gs123 := gs12 ++ e2
    have hget : gs123[i] = gs12[i] := List.getElem_append_left hmid
    rw [hget]
    exact hlt2
  · have hge2 : (gs₁ ++ e1).length ≤ i := Nat.le_of_not_gt hmid
    exact hv23 i hi hge2

private theorem gatesExtend_len_le {N : Nat} {gs gs' : List (MonoAlgGate N)}
    (h : GatesExtend gs gs') : gs.length ≤ gs'.length := by
  rcases h with ⟨⟨ext, rfl⟩, _⟩
  rw [List.length_append]
  exact Nat.le_add_right _ _

private theorem gatesExtend_eval_pres {N : Nat} {S : Type*} [Semiring S] (x : Fin N → S)
    {gs gs' : List (MonoAlgGate N)} (h : GatesExtend gs gs') (w : MonoAlgWire N)
    (hw : w.valid gs.length = true) :
    w.eval x (evalMonoAlgGates x gs' []) = w.eval x (evalMonoAlgGates x gs []) := by
  rcases h with ⟨⟨ext, rfl⟩, _⟩
  rw [evalMonoAlgGates_append]
  apply wire_eval_extend
  rw [evalMonoAlgGates_len, List.length_nil, Nat.zero_add]
  exact hw

private theorem evalMonoAlgGates_cons {N : Nat} {S : Type*} [Semiring S] (x : Fin N → S)
    (g : MonoAlgGate N) (gs : List (MonoAlgGate N)) (acc : List S) :
    evalMonoAlgGates x (g :: gs) acc = evalMonoAlgGates x gs (acc ++ [g.eval x acc]) := rfl

private theorem append_gate_extend {N : Nat} (gs : List (MonoAlgGate N)) (g : MonoAlgGate N)
    (hg : g.valid gs.length = true) :
    GatesExtend gs (gs ++ [g]) ∧
      ∀ {S : Type} [Semiring S] (x : Fin N → S),
        (MonoAlgWire.gate gs.length).eval x (evalMonoAlgGates x (gs ++ [g]) []) =
          g.eval x (evalMonoAlgGates x gs []) := by
  refine ⟨⟨⟨[g], rfl⟩, fun i hi hge => ?_⟩, fun x => ?_⟩
  · have hi_eq : i = gs.length := by
      rw [List.length_append, List.length_singleton] at hi
      omega
    subst hi_eq
    let gs' := gs ++ [g]
    have hget : gs'[gs.length]'(by simp [gs']) = g := by simp [gs']
    rw [hget]
    exact hg
  · rw [evalMonoAlgGates_append, evalMonoAlgGates_cons, evalMonoAlgGates]
    dsimp only [MonoAlgWire.eval]
    have hlen : (evalMonoAlgGates x gs []).length = gs.length := by
      rw [evalMonoAlgGates_len, List.length_nil, Nat.zero_add]
    have hidx : ((evalMonoAlgGates x gs [] ++ [g.eval x (evalMonoAlgGates x gs [])])).getD
        gs.length 0 = g.eval x (evalMonoAlgGates x gs []) := by
      simp only [List.getD]
      rw [List.getElem?_append_right (by rw [hlen])]
      simp [hlen]
    exact hidx

/-- Append gates computing the sum of a list of wires, returning the updated gate list and output wire. -/
private def emitWireListSum {N : Nat} :
    List (MonoAlgWire N) → List (MonoAlgGate N) → List (MonoAlgGate N) × MonoAlgWire N
  | [], gs => (gs, .const 0)
  | [w], gs => (gs, w)
  | w₁ :: w₂ :: ws, gs =>
      let idx := gs.length
      emitWireListSum (.gate idx :: ws) (gs ++ [.add w₁ w₂])
termination_by ws _ => ws.length
decreasing_by simp

private theorem emitWireListSum_spec {N : Nat} :
    ∀ (ws : List (MonoAlgWire N)) (gs : List (MonoAlgGate N)),
      (∀ w ∈ ws, w.valid gs.length = true) →
      let res := emitWireListSum ws gs
      GatesExtend gs res.1 ∧
        res.2.valid res.1.length = true ∧
        res.1.length ≤ gs.length + ws.length ∧
        ∀ {S : Type} [Semiring S] (x : Fin N → S),
          res.2.eval x (evalMonoAlgGates x res.1 []) =
            (ws.map fun w => w.eval x (evalMonoAlgGates x gs [])).sum := by
  suffices h : ∀ (len : Nat) (ws : List (MonoAlgWire N)) (gs : List (MonoAlgGate N)),
      ws.length = len →
      (∀ w ∈ ws, w.valid gs.length = true) →
      let res := emitWireListSum ws gs
      GatesExtend gs res.1 ∧
        res.2.valid res.1.length = true ∧
        res.1.length ≤ gs.length + ws.length ∧
        ∀ {S : Type} [Semiring S] (x : Fin N → S),
          res.2.eval x (evalMonoAlgGates x res.1 []) =
            (ws.map fun w => w.eval x (evalMonoAlgGates x gs [])).sum from
    fun ws gs hw => h ws.length ws gs rfl hw
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro ws gs hlen hw
      cases ws with
      | nil =>
          change GatesExtend gs (emitWireListSum [] gs).1 ∧
            (emitWireListSum [] gs).2.valid (emitWireListSum [] gs).1.length = true ∧
            (emitWireListSum [] gs).1.length ≤ gs.length + [].length ∧
            ∀ {S : Type} [Semiring S] (x : Fin N → S),
              (emitWireListSum [] gs).2.eval x (evalMonoAlgGates x (emitWireListSum [] gs).1 []) =
                (([] : List (MonoAlgWire N)).map fun w => w.eval x (evalMonoAlgGates x gs [])).sum
          rw [emitWireListSum]
          exact ⟨gatesExtend_refl gs, rfl, Nat.le_add_right _ _, fun x => by
            simp [MonoAlgWire.eval]⟩
      | cons w₁ tail =>
          cases tail with
          | nil =>
              change GatesExtend gs (emitWireListSum [w₁] gs).1 ∧
                (emitWireListSum [w₁] gs).2.valid (emitWireListSum [w₁] gs).1.length = true ∧
                (emitWireListSum [w₁] gs).1.length ≤ gs.length + [w₁].length ∧
                ∀ {S : Type} [Semiring S] (x : Fin N → S),
                  (emitWireListSum [w₁] gs).2.eval x (evalMonoAlgGates x (emitWireListSum [w₁] gs).1 []) =
                    ([w₁].map fun w => w.eval x (evalMonoAlgGates x gs [])).sum
              rw [emitWireListSum]
              exact ⟨gatesExtend_refl gs, hw w₁ List.mem_cons_self, by simp, fun x => by simp⟩
          | cons w₂ ws =>
              have hw1 := hw w₁ List.mem_cons_self
              have hw2 := hw w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
              have hg : (MonoAlgGate.add w₁ w₂).valid gs.length = true := by
                simp [MonoAlgGate.valid, hw1, hw2]
              obtain ⟨hext_step, heval_step⟩ := append_gate_extend gs (.add w₁ w₂) hg
              let gs₁ := gs ++ [MonoAlgGate.add w₁ w₂]
              have hlen1 : gs₁.length = gs.length + 1 := by simp [gs₁]
              have hvalid' : ∀ w ∈ (MonoAlgWire.gate gs.length :: ws), w.valid gs₁.length = true := by
                intro w hmem
                rcases List.mem_cons.mp hmem with rfl | htail
                · simp [MonoAlgWire.valid, hlen1]
                · exact wire_valid_mono (by rw [hlen1]; exact Nat.le_succ _) w
                    (hw w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htail)))
              have hlt_len : (MonoAlgWire.gate gs.length :: ws).length < len := by
                simp only [List.length_cons] at hlen ⊢; omega
              obtain ⟨hext_tail, hret_valid, hlen_tail, heval_tail⟩ :=
                ih (MonoAlgWire.gate gs.length :: ws).length hlt_len
                  (MonoAlgWire.gate gs.length :: ws) gs₁ rfl hvalid'
              have hrec : emitWireListSum (w₁ :: w₂ :: ws) gs =
                  emitWireListSum (.gate gs.length :: ws) gs₁ := by
                rw [emitWireListSum]
              change GatesExtend gs (emitWireListSum (w₁ :: w₂ :: ws) gs).1 ∧
                (emitWireListSum (w₁ :: w₂ :: ws) gs).2.valid
                  (emitWireListSum (w₁ :: w₂ :: ws) gs).1.length = true ∧
                (emitWireListSum (w₁ :: w₂ :: ws) gs).1.length ≤
                  gs.length + (w₁ :: w₂ :: ws).length ∧
                ∀ {S : Type} [Semiring S] (x : Fin N → S),
                  (emitWireListSum (w₁ :: w₂ :: ws) gs).2.eval x
                    (evalMonoAlgGates x (emitWireListSum (w₁ :: w₂ :: ws) gs).1 []) =
                    ((w₁ :: w₂ :: ws).map fun w => w.eval x (evalMonoAlgGates x gs [])).sum
              rw [hrec]
              refine ⟨gatesExtend_trans hext_step hext_tail, hret_valid, ?_, fun x => ?_⟩
              · simp only [List.length_cons] at hlen_tail ⊢
                omega
              · rw [heval_tail x]
                dsimp only [gs₁]
                simp only [List.map_cons, List.sum_cons, heval_step x, MonoAlgGate.eval]
                rw [add_assoc]
                congr 2
                congr 1
                refine List.map_congr_left fun u hu => ?_
                exact gatesExtend_eval_pres x hext_step u
                  (hw u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))

/-- Append product gates `[x(v c) * w c | c : Fin V]` followed by their tree-like list sum. -/
private def emitSumProd {N : Nat} (V : Nat) (varK : Fin V → Fin N)
    (wChild : Fin V → MonoAlgWire N) (gs : List (MonoAlgGate N)) :
    List (MonoAlgGate N) × MonoAlgWire N :=
  let base := gs.length
  let prodGates := (List.finRange V).map fun c => MonoAlgGate.mul (.var (varK c)) (wChild c)
  let gs₁ := gs ++ prodGates
  let sumWires := (List.finRange V).map fun c => MonoAlgWire.gate (base + c.val)
  emitWireListSum sumWires gs₁

private theorem emitSumProd_spec {N : Nat} (V : Nat) (varK : Fin V → Fin N)
    (wChild : Fin V → MonoAlgWire N) (gs : List (MonoAlgGate N))
    (hw : ∀ c : Fin V, (wChild c).valid gs.length = true) :
    let res := emitSumProd V varK wChild gs
    GatesExtend gs res.1 ∧
      res.2.valid res.1.length = true ∧
      res.1.length ≤ gs.length + 2 * V ∧
      ∀ {S : Type} [CommSemiring S] (x : Fin N → S),
        res.2.eval x (evalMonoAlgGates x res.1 []) =
          ∑ c : Fin V, x (varK c) * (wChild c).eval x (evalMonoAlgGates x gs []) := by
  let base := gs.length
  let prodGates := (List.finRange V).map fun c => MonoAlgGate.mul (.var (varK c)) (wChild c)
  let gs₁ := gs ++ prodGates
  have hprod_len : prodGates.length = V := by simp [prodGates]
  have hgs1_len : gs₁.length = gs.length + V := by simp [gs₁, hprod_len]
  have hext_prods : GatesExtend gs gs₁ := by
    refine ⟨⟨prodGates, rfl⟩, fun i hi hge => ?_⟩
    rw [hgs1_len] at hi
    let j : Fin V := ⟨i - gs.length, by omega⟩
    have hij : i = gs.length + j.val := by dsimp [j]; omega
    have hj_prod : i - gs.length < prodGates.length := by rw [hprod_len]; exact j.isLt
    have hget : gs₁[i] = prodGates[i - gs.length]'hj_prod :=
      List.getElem_append_right hge
    have hpg : prodGates[i - gs.length]'hj_prod =
        MonoAlgGate.mul (.var (varK j)) (wChild j) := by
      dsimp only [prodGates]
      rw [List.getElem_map, List.getElem_finRange]
      congr 1
    rw [hget, hpg]
    simp only [MonoAlgGate.valid, MonoAlgWire.valid, Bool.true_and]
    exact wire_valid_mono hge (wChild j) (hw j)
  have hsumWires_valid : ∀ w ∈ (List.finRange V).map (fun c => (MonoAlgWire.gate (base + c.val) : MonoAlgWire N)),
      w.valid gs₁.length = true := by
    intro w hmem
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
    simp only [MonoAlgWire.valid, decide_eq_true_eq, hgs1_len, base]
    omega
  obtain ⟨hext_sum, hret_valid, hlen_sum, heval_sum⟩ :=
    emitWireListSum_spec
      ((List.finRange V).map fun c => (MonoAlgWire.gate (base + c.val) : MonoAlgWire N))
      gs₁ hsumWires_valid
  dsimp only [emitSumProd]
  refine ⟨gatesExtend_trans hext_prods hext_sum, hret_valid, ?_, fun x => ?_⟩
  · have hwl : ((List.finRange V).map fun c =>
        (MonoAlgWire.gate (base + c.val) : MonoAlgWire N)).length = V := by
      simp
    rw [hwl, hgs1_len] at hlen_sum
    dsimp only [gs₁, prodGates, base] at hlen_sum
    omega
  · rw [heval_sum x, List.map_map, sum_map_finRange]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [Function.comp_def, MonoAlgWire.eval]
    have hc_lt : base + c.val < gs₁.length := by rw [hgs1_len]; dsimp [base]; omega
    have hvals_len : (evalMonoAlgGates x gs₁ []).length = gs₁.length := by
      rw [evalMonoAlgGates_len, List.length_nil, Nat.zero_add]
    have hget_gate_val : (evalMonoAlgGates x gs₁ []).getD (base + c.val) 0 =
        x (varK c) * (wChild c).eval x (evalMonoAlgGates x gs []) := by
      let prefixG := prodGates.take c.val
      let g_c := MonoAlgGate.mul (.var (varK c)) (wChild c)
      let suffixG := prodGates.drop (c.val + 1)
      have hc_p : c.val < prodGates.length := by rw [hprod_len]; exact c.isLt
      have hprod_c : prodGates[c.val]'hc_p = g_c := by
        dsimp only [prodGates, g_c]
        rw [List.getElem_map, List.getElem_finRange]
        rfl
      have hsplit : prodGates = prefixG ++ [g_c] ++ suffixG := by
        calc prodGates
            = prodGates.take c.val ++ prodGates.drop c.val := (List.take_append_drop c.val prodGates).symm
          _ = prefixG ++ (g_c :: suffixG) := by
              rw [List.drop_eq_getElem_cons hc_p, hprod_c]
          _ = prefixG ++ [g_c] ++ suffixG := by simp [List.append_assoc]
      have hgs1_split : gs₁ = (gs ++ prefixG) ++ [g_c] ++ suffixG := by
        dsimp only [gs₁]; rw [hsplit]; simp only [List.append_assoc]
      have hpref_len : (gs ++ prefixG).length = base + c.val := by
        rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hc_p)]
      rw [hgs1_split, evalMonoAlgGates_append]
      have hext_pref : GatesExtend gs (gs ++ prefixG) := by
        refine ⟨⟨prefixG, rfl⟩, fun i hi hge => ?_⟩
        have hlt_gp : i < gs.length + prefixG.length := by rwa [← List.length_append]
        have hi_gs1 : i < gs₁.length := by
          have hp_len : prefixG.length ≤ prodGates.length := by
            dsimp [prefixG]; rw [List.length_take]; exact Nat.min_le_right _ _
          rw [hgs1_len]; rw [hprod_len] at hp_len; omega
        let gsp := gs ++ prefixG
        have hp_len : prefixG.length ≤ prodGates.length := by
          dsimp [prefixG]; rw [List.length_take]; exact Nat.min_le_right _ _
        have hget_gp : gsp[i] = gs₁[i] := by
          have h1 : gsp[i] = prefixG[i - gs.length]'(by omega) :=
            List.getElem_append_right hge
          have h2 : gs₁[i] = prodGates[i - gs.length]'(by omega) :=
            List.getElem_append_right hge
          rw [h1, h2]
          dsimp [prefixG]
          rw [List.getElem_take]
        rw [hget_gp]
        exact hext_prods.2 i hi_gs1 hge
      have hg_valid : g_c.valid (gs ++ prefixG).length = true := by
        simp only [MonoAlgGate.valid, MonoAlgWire.valid, Bool.true_and, g_c]
        exact wire_valid_mono (gatesExtend_len_le hext_pref) (wChild c) (hw c)
      obtain ⟨_, heval_gc⟩ := append_gate_extend (gs ++ prefixG) g_c hg_valid
      have hlen_m : (gs ++ prefixG ++ [g_c]).length = base + c.val + 1 := by
        rw [List.length_append, List.length_singleton, hpref_len]
      have hpref_get := evalMonoAlgGates_getD_prefix x suffixG
        (evalMonoAlgGates x ((gs ++ prefixG) ++ [g_c]) []) (base + c.val) (by
          rw [evalMonoAlgGates_len, List.length_nil, Nat.zero_add, hlen_m]; omega)
      rw [hpref_get, ← hpref_len]
      change (MonoAlgWire.gate (gs ++ prefixG).length).eval x
        (evalMonoAlgGates x ((gs ++ prefixG) ++ [g_c]) []) = _
      rw [heval_gc x]
      dsimp only [g_c, MonoAlgGate.eval]
      rw [gatesExtend_eval_pres x hext_pref (wChild c) (hw c)]
      rfl
    exact hget_gate_val

private theorem append_two_muls_spec {N : Nat} (w₀ w₁ w₂ : MonoAlgWire N)
    (gs : List (MonoAlgGate N))
    (h0 : w₀.valid gs.length = true) (h1 : w₁.valid gs.length = true)
    (h2 : w₂.valid gs.length = true) :
    let gs₁ := gs ++ [.mul w₀ w₁]
    let gs₂ := gs₁ ++ [.mul (.gate gs.length) w₂]
    GatesExtend gs gs₂ ∧
      (MonoAlgWire.gate gs₁.length : MonoAlgWire N).valid gs₂.length = true ∧
      gs₂.length = gs.length + 2 ∧
      ∀ {S : Type} [CommSemiring S] (x : Fin N → S),
        (MonoAlgWire.gate gs₁.length).eval x (evalMonoAlgGates x gs₂ []) =
          w₀.eval x (evalMonoAlgGates x gs []) *
            w₁.eval x (evalMonoAlgGates x gs []) *
            w₂.eval x (evalMonoAlgGates x gs []) := by
  have hg1 : (MonoAlgGate.mul w₀ w₁).valid gs.length = true := by
    simp [MonoAlgGate.valid, h0, h1]
  obtain ⟨hext1, heval1⟩ := append_gate_extend gs (.mul w₀ w₁) hg1
  let gs₁ := gs ++ [MonoAlgGate.mul w₀ w₁]
  have hlen1 : gs₁.length = gs.length + 1 := by simp [gs₁]
  have hw2' : w₂.valid gs₁.length = true :=
    wire_valid_mono (by rw [hlen1]; exact Nat.le_succ _) w₂ h2
  have hg2 : (MonoAlgGate.mul (.gate gs.length) w₂).valid gs₁.length = true := by
    dsimp only [MonoAlgGate.valid]
    rw [hw2', Bool.and_true]
    simp [MonoAlgWire.valid, hlen1]
  obtain ⟨hext2, heval2⟩ := append_gate_extend gs₁ (.mul (.gate gs.length) w₂) hg2
  let gs₂ := gs₁ ++ [MonoAlgGate.mul (.gate gs.length) w₂]
  have hvalid2 : (MonoAlgWire.gate gs₁.length : MonoAlgWire N).valid gs₂.length = true := by
    simp only [MonoAlgWire.valid, decide_eq_true_eq, gs₂, List.length_append, List.length_singleton]
    omega
  have hlen2 : gs₂.length = gs.length + 2 := by
    simp [gs₂, gs₁]
  refine ⟨gatesExtend_trans hext1 hext2, hvalid2, hlen2, fun x => ?_⟩
  rw [heval2 x]
  dsimp only [MonoAlgGate.eval]
  rw [heval1 x, gatesExtend_eval_pres x hext1 w₂ h2]
  dsimp only [MonoAlgGate.eval]

/-- Root-edge variable lookup inside `d + 1` ternary tree. -/
private def ternaryRootEdgeIdx (d : Nat) (k : Fin 3) : Fin (ternaryEdgeCount (d + 1)) :=
  ⟨k.val, by dsimp [ternaryEdgeCount]; omega⟩

/-- Subtree-edge variable lookup inside branch `k` of a `d + 1` ternary tree. -/
private def ternaryChildEdgeIdx (d : Nat) (k : Fin 3) (i : Fin (ternaryEdgeCount d)) :
    Fin (ternaryEdgeCount (d + 1)) :=
  ⟨3 + k.val * ternaryEdgeCount d + i.val, by
    dsimp [ternaryEdgeCount]
    have hk := Nat.le_of_lt_succ k.isLt
    have hi := i.isLt
    have : k.val * ternaryEdgeCount d ≤ 2 * ternaryEdgeCount d :=
      Nat.mul_le_mul_right _ hk
    omega⟩

/-- Pure semiring bottom-up DP over `T_3(d)` indexed by root color `c₀ : Fin V`. -/
private def treeDPGen : ∀ (d V : Nat) {S : Type*} [CommSemiring S],
    (Fin (ternaryEdgeCount d) → Fin V → Fin V → S) → Fin V → S
  | 0, _, _, _, _, _ => 1
  | d + 1, V, _, _, w, c₀ =>
      ∏ k : Fin 3, ∑ c : Fin V,
        w (ternaryRootEdgeIdx d k) c₀ c *
          treeDPGen d V (fun i => w (ternaryChildEdgeIdx d k i)) c

/-- Loop building root-color output wires sequentially for a list `cs : List (Fin V)`. -/
private def emitColorLoop {N V : Nat}
    (step : Fin V → List (MonoAlgGate N) → List (MonoAlgGate N) × MonoAlgWire N) :
    List (Fin V) → List (MonoAlgGate N) → List (MonoAlgGate N) × (Fin V → MonoAlgWire N)
  | [], gs => (gs, fun _ => .const 0)
  | c₀ :: cs, gs =>
      let p := step c₀ gs
      let tl := emitColorLoop step cs p.1
      (tl.1, fun c => if c = c₀ then p.2 else tl.2 c)

/-- Clean recursive monotone DP builder using `emitColorLoop`. -/
private def emitTreeDPWires {N : Nat} (V : Nat) :
    ∀ (d : Nat), (Fin (ternaryEdgeCount d) → Fin V → Fin V → Fin N) →
      List (MonoAlgGate N) →
      List (MonoAlgGate N) × (Fin V → MonoAlgWire N)
  | 0, _, gs => (gs, fun _ => .const 1)
  | d + 1, ev, gs =>
      let r0 := emitTreeDPWires V d (fun i => ev (ternaryChildEdgeIdx d ⟨0, by decide⟩ i)) gs
      let r1 := emitTreeDPWires V d (fun i => ev (ternaryChildEdgeIdx d ⟨1, by decide⟩ i)) r0.1
      let r2 := emitTreeDPWires V d (fun i => ev (ternaryChildEdgeIdx d ⟨2, by decide⟩ i)) r1.1
      let step : Fin V → List (MonoAlgGate N) → List (MonoAlgGate N) × MonoAlgWire N :=
        fun c₀ gAcc =>
          let b0 := emitSumProd V (fun c => ev (ternaryRootEdgeIdx d ⟨0, by decide⟩) c₀ c) r0.2 gAcc
          let b1 := emitSumProd V (fun c => ev (ternaryRootEdgeIdx d ⟨1, by decide⟩) c₀ c) r1.2 b0.1
          let b2 := emitSumProd V (fun c => ev (ternaryRootEdgeIdx d ⟨2, by decide⟩) c₀ c) r2.2 b1.1
          let gM1 := b2.1 ++ [.mul b0.2 b1.2]
          let gM2 := gM1 ++ [.mul (.gate b2.1.length) b2.2]
          (gM2, .gate gM1.length)
      emitColorLoop step (List.finRange V) r2.1

/-- Emit the complete `MonotoneAlgCirc` summing `emitTreeDPWires` over all root colors. -/
private def emitTreeDP (d V : Nat) : MonotoneAlgCirc (lhomNumVars (ternaryTreeGraph d) V) :=
  let ev : Fin (ternaryEdgeCount d) → Fin V → Fin V → Fin (lhomNumVars (ternaryTreeGraph d) V) :=
    fun i a b => lhomVarIdx (ternaryTreeGraph d) V
      ⟨i.val, by change i.val < (ternaryTreeEdges d).length; rw [ternaryTreeEdges_len]; exact i.isLt⟩
      a b
  let body := emitTreeDPWires V d ev []
  let out := emitWireListSum ((List.finRange V).map body.2) body.1
  { gates := out.1, output := out.2 }

private theorem emitTreeDPWires_spec {N : Nat} (V : Nat) :
    ∀ (d : Nat) (ev : Fin (ternaryEdgeCount d) → Fin V → Fin V → Fin N)
      (gs : List (MonoAlgGate N)),
      let res := emitTreeDPWires V d ev gs
      GatesExtend gs res.1 ∧
        (∀ c : Fin V, (res.2 c).valid res.1.length = true) ∧
        res.1.length ≤ gs.length + ternaryVertCount d * (V * (6 * V + 2)) ∧
        ∀ (c : Fin V) {S : Type} [CommSemiring S] (x : Fin N → S),
          (res.2 c).eval x (evalMonoAlgGates x res.1 []) =
            treeDPGen d V (fun i a b => x (ev i a b)) c
  | 0, _, gs =>
      ⟨gatesExtend_refl gs, fun _ => rfl, Nat.le_add_right _ _, fun _ S _ x => by
        simp [emitTreeDPWires, treeDPGen, MonoAlgWire.eval]⟩
  | d + 1, ev, gs => by
      let ev0 := fun i => ev (ternaryChildEdgeIdx d ⟨0, by decide⟩ i)
      let ev1 := fun i => ev (ternaryChildEdgeIdx d ⟨1, by decide⟩ i)
      let ev2 := fun i => ev (ternaryChildEdgeIdx d ⟨2, by decide⟩ i)
      obtain ⟨hext0, hv0, hlen0, hev0⟩ := emitTreeDPWires_spec V d ev0 gs
      let r0 := emitTreeDPWires V d ev0 gs
      obtain ⟨hext1, hv1, hlen1, hev1⟩ := emitTreeDPWires_spec V d ev1 r0.1
      let r1 := emitTreeDPWires V d ev1 r0.1
      obtain ⟨hext2, hv2, hlen2, hev2⟩ := emitTreeDPWires_spec V d ev2 r1.1
      let r2 := emitTreeDPWires V d ev2 r1.1
      let hext02 : GatesExtend r0.1 r2.1 := gatesExtend_trans hext1 hext2
      let hext12 : GatesExtend r1.1 r2.1 := hext2
      let step : Fin V → List (MonoAlgGate N) → List (MonoAlgGate N) × MonoAlgWire N :=
        fun c₀ gAcc =>
          let b0 := emitSumProd V (fun c => ev (ternaryRootEdgeIdx d ⟨0, by decide⟩) c₀ c) r0.2 gAcc
          let b1 := emitSumProd V (fun c => ev (ternaryRootEdgeIdx d ⟨1, by decide⟩) c₀ c) r1.2 b0.1
          let b2 := emitSumProd V (fun c => ev (ternaryRootEdgeIdx d ⟨2, by decide⟩) c₀ c) r2.2 b1.1
          let gM1 := b2.1 ++ [.mul b0.2 b1.2]
          let gM2 := gM1 ++ [.mul (.gate b2.1.length) b2.2]
          (gM2, .gate gM1.length)
      let valFn : Fin V → {R : Type} → [CommSemiring R] → (Fin N → R) → R :=
        fun c₀ R _ x => treeDPGen (d + 1) V (fun i a b => x (ev i a b)) c₀
      have hstep_base : ∀ c₀ gAcc, GatesExtend r2.1 gAcc →
          let p := step c₀ gAcc
          GatesExtend gAcc p.1 ∧
            p.2.valid p.1.length = true ∧
            p.1.length ≤ gAcc.length + (6 * V + 2) ∧
            ∀ {S : Type} [CommSemiring S] (x : Fin N → S),
              p.2.eval x (evalMonoAlgGates x p.1 []) =
                treeDPGen (d + 1) V (fun i a b => x (ev i a b)) c₀ := by
        intro c₀ gAcc hrg
        have hr0_g : ∀ c, (r0.2 c).valid gAcc.length = true := fun c =>
          wire_valid_mono (gatesExtend_len_le (gatesExtend_trans hext02 hrg)) _ (hv0 c)
        have hr1_g : ∀ c, (r1.2 c).valid gAcc.length = true := fun c =>
          wire_valid_mono (gatesExtend_len_le (gatesExtend_trans hext12 hrg)) _ (hv1 c)
        have hr2_g : ∀ c, (r2.2 c).valid gAcc.length = true := fun c =>
          wire_valid_mono (gatesExtend_len_le hrg) _ (hv2 c)
        obtain ⟨he_b0, hv_b0, hlen_b0, hev_b0⟩ :=
          emitSumProd_spec V (fun c => ev (ternaryRootEdgeIdx d ⟨0, by decide⟩) c₀ c) r0.2 gAcc hr0_g
        let b0 := emitSumProd V (fun c => ev (ternaryRootEdgeIdx d ⟨0, by decide⟩) c₀ c) r0.2 gAcc
        have hr1_b0 : ∀ c, (r1.2 c).valid b0.1.length = true := fun c =>
          wire_valid_mono (gatesExtend_len_le he_b0) _ (hr1_g c)
        obtain ⟨he_b1, hv_b1, hlen_b1, hev_b1⟩ :=
          emitSumProd_spec V (fun c => ev (ternaryRootEdgeIdx d ⟨1, by decide⟩) c₀ c) r1.2 b0.1 hr1_b0
        let b1 := emitSumProd V (fun c => ev (ternaryRootEdgeIdx d ⟨1, by decide⟩) c₀ c) r1.2 b0.1
        have hr2_b1 : ∀ c, (r2.2 c).valid b1.1.length = true := fun c =>
          wire_valid_mono (gatesExtend_len_le (gatesExtend_trans he_b0 he_b1)) _ (hr2_g c)
        obtain ⟨he_b2, hv_b2, hlen_b2, hev_b2⟩ :=
          emitSumProd_spec V (fun c => ev (ternaryRootEdgeIdx d ⟨2, by decide⟩) c₀ c) r2.2 b1.1 hr2_b1
        let b2 := emitSumProd V (fun c => ev (ternaryRootEdgeIdx d ⟨2, by decide⟩) c₀ c) r2.2 b1.1
        have hvb0_b2 : b0.2.valid b2.1.length = true :=
          wire_valid_mono (gatesExtend_len_le (gatesExtend_trans he_b1 he_b2)) _ hv_b0
        have hvb1_b2 : b1.2.valid b2.1.length = true :=
          wire_valid_mono (gatesExtend_len_le he_b2) _ hv_b1
        obtain ⟨he_mul, hv_mul, hlen_mul, hev_mul⟩ :=
          append_two_muls_spec b0.2 b1.2 b2.2 b2.1 hvb0_b2 hvb1_b2 hv_b2
        have hlen_m2 :
            (b2.1 ++ [MonoAlgGate.mul b0.2 b1.2] ++
              [MonoAlgGate.mul (MonoAlgWire.gate b2.1.length) b2.2]).length =
              b2.1.length + 2 := by
          simp
        dsimp only [step]
        refine ⟨gatesExtend_trans he_b0 (gatesExtend_trans he_b1 (gatesExtend_trans he_b2 he_mul)),
          hv_mul, ?_, fun x => ?_⟩
        · change (b2.1 ++ [MonoAlgGate.mul b0.2 b1.2] ++
              [MonoAlgGate.mul (MonoAlgWire.gate b2.1.length) b2.2]).length ≤ _
          rw [hlen_m2]
          have h0_le : b0.1.length ≤ gAcc.length + 2 * V := hlen_b0
          have h1_le : b1.1.length ≤ b0.1.length + 2 * V := hlen_b1
          have h2_le : b2.1.length ≤ b1.1.length + 2 * V := hlen_b2
          omega
        · rw [hev_mul x]
          rw [gatesExtend_eval_pres x he_b2 b1.2 hv_b1,
            gatesExtend_eval_pres x (gatesExtend_trans he_b1 he_b2) b0.2 hv_b0]
          rw [hev_b0 x, hev_b1 x, hev_b2 x]
          have hf0 : ∀ c : Fin V,
              (r0.2 c).eval x (evalMonoAlgGates x gAcc []) =
                treeDPGen d V (fun i => fun a b => x (ev0 i a b)) c := fun c => by
            rw [gatesExtend_eval_pres x (gatesExtend_trans hext02 hrg) (r0.2 c) (hv0 c)]
            exact hev0 c x
          have hf1 : ∀ c : Fin V,
              (r1.2 c).eval x (evalMonoAlgGates x b0.1 []) =
                treeDPGen d V (fun i => fun a b => x (ev1 i a b)) c := fun c => by
            rw [gatesExtend_eval_pres x (gatesExtend_trans hext12 (gatesExtend_trans hrg he_b0))
              (r1.2 c) (hv1 c)]
            exact hev1 c x
          have hf2 : ∀ c : Fin V,
              (r2.2 c).eval x (evalMonoAlgGates x b1.1 []) =
                treeDPGen d V (fun i => fun a b => x (ev2 i a b)) c := fun c => by
            rw [gatesExtend_eval_pres x (gatesExtend_trans hrg (gatesExtend_trans he_b0 he_b1))
              (r2.2 c) (hv2 c)]
            exact hev2 c x
          simp_rw [hf0, hf1, hf2]
          dsimp only [treeDPGen]
          rw [Fin.prod_univ_three]
          rfl
      -- Need `emitColorLoop` spec threading invariant `GatesExtend r2.1 gAcc`.
      have hloop_rec : ∀ (cs : List (Fin V)) (gAcc : List (MonoAlgGate N)),
          GatesExtend r2.1 gAcc → cs.Nodup →
          let res := emitColorLoop step cs gAcc
          GatesExtend gAcc res.1 ∧
            (∀ c ∈ cs, (res.2 c).valid res.1.length = true) ∧
            res.1.length ≤ gAcc.length + cs.length * (6 * V + 2) ∧
            ∀ c ∈ cs, ∀ {S : Type} [CommSemiring S] (x : Fin N → S),
              (res.2 c).eval x (evalMonoAlgGates x res.1 []) = valFn c x := by
        intro cs
        induction cs with
        | nil =>
            intro gAcc _ _
            refine ⟨gatesExtend_refl gAcc, fun _ h => absurd h List.not_mem_nil, ?_,
              fun _ h => absurd h List.not_mem_nil⟩
            dsimp [emitColorLoop]; simp
        | cons c₀ cs ihc =>
            intro gAcc hrg hnd
            obtain ⟨hnin, hnd_cs⟩ := List.nodup_cons.mp hnd
            obtain ⟨he1, hv1', hlen1', hev1'⟩ := hstep_base c₀ gAcc hrg
            obtain ⟨he2, hv2', hlen2', hev2'⟩ :=
              ihc (step c₀ gAcc).1 (gatesExtend_trans hrg he1) hnd_cs
            dsimp only [emitColorLoop]
            refine ⟨gatesExtend_trans he1 he2, fun c hc => ?_, ?_, fun c hc S _ x => ?_⟩
            · rcases List.mem_cons.mp hc with rfl | hc_cs
              · rw [ite_eq_left rfl]
                exact wire_valid_mono (gatesExtend_len_le he2) (step c gAcc).2 hv1'
              · have hne : c ≠ c₀ := fun h => hnin (h ▸ hc_cs)
                rw [ite_eq_right hne]
                exact hv2' c hc_cs
            · rw [List.length_cons, show (cs.length + 1) * (6 * V + 2) =
                  (6 * V + 2) + cs.length * (6 * V + 2) from by ring, ← Nat.add_assoc]
              exact Nat.le_trans hlen2' (Nat.add_le_add_right hlen1' _)
            · rcases List.mem_cons.mp hc with rfl | hc_cs
              · rw [ite_eq_left rfl, gatesExtend_eval_pres x he2 (step c gAcc).2 hv1']
                exact hev1' x
              · have hne : c ≠ c₀ := fun h => hnin (h ▸ hc_cs)
                rw [ite_eq_right hne]
                exact hev2' c hc_cs x
      obtain ⟨hext_loop, hv_loop, hlen_loop, hev_loop⟩ :=
        hloop_rec (List.finRange V) r2.1 (gatesExtend_refl r2.1) (List.nodup_finRange V)
      dsimp only [emitTreeDPWires]
      refine ⟨gatesExtend_trans hext0 (gatesExtend_trans hext1 (gatesExtend_trans hext2 hext_loop)),
        fun c => hv_loop c (List.mem_finRange c), ?_, fun c S _ x => hev_loop c (List.mem_finRange c) x⟩
      have hlen_fr : (List.finRange V).length = V := List.length_finRange
      rw [hlen_fr] at hlen_loop
      have htv : ternaryVertCount (d + 1) = 1 + 3 * ternaryVertCount d := rfl
      rw [htv]
      have harith : 1 + 3 * ternaryVertCount d = ternaryVertCount d + ternaryVertCount d +
          ternaryVertCount d + 1 := by omega
      rw [harith, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have h0_le : r0.1.length ≤ gs.length + ternaryVertCount d * (V * (6 * V + 2)) := hlen0
      have h1_le : r1.1.length ≤ r0.1.length + ternaryVertCount d * (V * (6 * V + 2)) := hlen1
      have h2_le : r2.1.length ≤ r1.1.length + ternaryVertCount d * (V * (6 * V + 2)) := hlen2
      have hlp_le : (emitColorLoop step (List.finRange V) r2.1).1.length ≤
          r2.1.length + V * (6 * V + 2) := hlen_loop
      exact Nat.le_trans hlp_le (by omega)

private theorem emitTreeDP_wf_size (d V : Nat) :
    (emitTreeDP d V).WellFormed ∧
      (emitTreeDP d V).size ≤ ternaryVertCount d * (V * (6 * V + 2)) + V := by
  dsimp only [emitTreeDP, MonotoneAlgCirc.size, MonotoneAlgCirc.WellFormed]
  let ev : Fin (ternaryEdgeCount d) → Fin V → Fin V → Fin (lhomNumVars (ternaryTreeGraph d) V) :=
    fun i a b => lhomVarIdx (ternaryTreeGraph d) V
      ⟨i.val, by change i.val < (ternaryTreeEdges d).length; rw [ternaryTreeEdges_len]; exact i.isLt⟩
      a b
  obtain ⟨hext_b, hv_b, hlen_b, _⟩ := emitTreeDPWires_spec V d ev []
  let body := emitTreeDPWires V d ev []
  have hmem_valid : ∀ w ∈ (List.finRange V).map body.2, w.valid body.1.length = true := by
    intro w hm
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
    exact hv_b c
  obtain ⟨hext_o, hv_o, hlen_o, _⟩ :=
    emitWireListSum_spec ((List.finRange V).map body.2) body.1 hmem_valid
  have hext_all := gatesExtend_trans hext_b hext_o
  refine ⟨⟨hv_o, fun i hi => ?_⟩, ?_⟩
  · exact hext_all.2 i hi (Nat.zero_le i)
  · dsimp only [body] at hlen_o
    dsimp only [ev] at hlen_b hlen_o
    simp only [List.length_nil, Nat.zero_add, List.length_map, List.length_finRange] at hlen_b hlen_o
    omega

private theorem emitTreeDP_eval (d V : Nat) {S : Type} [CommSemiring S]
    (x : Fin (lhomNumVars (ternaryTreeGraph d) V) → S) :
    evalMonotone (emitTreeDP d V) x =
      ∑ c₀ : Fin V, treeDPGen d V
        (fun i a b => x (lhomVarIdx (ternaryTreeGraph d) V
          ⟨i.val, by change i.val < (ternaryTreeEdges d).length; rw [ternaryTreeEdges_len]; exact i.isLt⟩
          a b))
        c₀ := by
  dsimp only [emitTreeDP, evalMonotone]
  let ev : Fin (ternaryEdgeCount d) → Fin V → Fin V → Fin (lhomNumVars (ternaryTreeGraph d) V) :=
    fun i a b => lhomVarIdx (ternaryTreeGraph d) V
      ⟨i.val, by change i.val < (ternaryTreeEdges d).length; rw [ternaryTreeEdges_len]; exact i.isLt⟩
      a b
  obtain ⟨hext_b, hv_b, _, hev_b⟩ := emitTreeDPWires_spec V d ev []
  let body := emitTreeDPWires V d ev []
  have hmem_valid : ∀ w ∈ (List.finRange V).map body.2, w.valid body.1.length = true := by
    intro w hm
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hm
    exact hv_b c
  obtain ⟨_, _, _, hev_o⟩ := emitWireListSum_spec ((List.finRange V).map body.2) body.1 hmem_valid
  rw [hev_o x, List.map_map, sum_map_finRange]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  exact hev_b c₀ x

/-- Indexed edge endpoint helper inside `ternaryTreeGraph d` for root-fixed DP correctness. -/
private theorem ternaryTreeGraph_edge_root (d : Nat) (k : Fin 3) :
    (ternaryTreeGraph (d + 1)).edges[
      (⟨k.val, by
        change k.val < (ternaryTreeEdges (d + 1)).length
        rw [ternaryTreeEdges_len]; dsimp [ternaryEdgeCount]; omega⟩ :
        Fin (ternaryTreeGraph (d + 1)).edges.length)] =
      (0, 1 + k.val * ternaryVertCount d) := by
  dsimp only [ternaryTreeGraph, ternaryTreeEdges]
  have hk_lt : k.val < 3 := k.isLt
  let n := ternaryVertCount d
  let b0 : List (Nat × Nat) := [(0, 1), (0, 1 + n), (0, 1 + 2 * n)]
  let rest : List (Nat × Nat) :=
    ((ternaryTreeEdges d).map fun e => (e.1 + 1, e.2 + 1)) ++
    ((ternaryTreeEdges d).map fun e => (e.1 + 1 + n, e.2 + 1 + n)) ++
    ((ternaryTreeEdges d).map fun e => (e.1 + 1 + 2 * n, e.2 + 1 + 2 * n))
  have hb0_len : b0.length = 3 := rfl
  let all := b0 ++ rest
  have hk_b0 : k.val < b0.length := by rw [hb0_len]; exact k.isLt
  have h0 : all[k.val]'(by dsimp [all]; rw [List.length_append]; omega) = b0[k.val]'hk_b0 :=
    List.getElem_append_left hk_b0
  change all[k.val]'(by dsimp [all]; rw [List.length_append]; omega) = (0, 1 + k.val * n)
  rw [h0]
  fin_cases k <;> simp [b0]

private theorem ternaryTreeGraph_edge_child (d : Nat) (k : Fin 3)
    (i : Fin (ternaryEdgeCount d)) :
    let e_sub : Fin (ternaryTreeGraph d).edges.length :=
      ⟨i.val, by change i.val < (ternaryTreeEdges d).length; rw [ternaryTreeEdges_len]; exact i.isLt⟩
    let e_full : Fin (ternaryTreeGraph (d + 1)).edges.length :=
      ⟨3 + k.val * ternaryEdgeCount d + i.val, by
        change 3 + k.val * ternaryEdgeCount d + i.val < (ternaryTreeEdges (d + 1)).length
        rw [ternaryTreeEdges_len]
        exact (ternaryChildEdgeIdx d k i).isLt⟩
    (ternaryTreeGraph (d + 1)).edges[e_full] =
      (((ternaryTreeGraph d).edges[e_sub]).1 + (1 + k.val * ternaryVertCount d),
       ((ternaryTreeGraph d).edges[e_sub]).2 + (1 + k.val * ternaryVertCount d)) := by
  let n := ternaryVertCount d
  let m := ternaryEdgeCount d
  let sub := ternaryTreeEdges d
  have hsub_len : sub.length = m := ternaryTreeEdges_len d
  let b0 : List (Nat × Nat) := [(0, 1), (0, 1 + n), (0, 1 + 2 * n)]
  let s1 := sub.map fun e => (e.1 + 1, e.2 + 1)
  let s2 := sub.map fun e => (e.1 + 1 + n, e.2 + 1 + n)
  let s3 := sub.map fun e => (e.1 + 1 + 2 * n, e.2 + 1 + 2 * n)
  have hs1 : s1.length = m := by simp [s1, hsub_len]
  have hs2 : s2.length = m := by simp [s2, hsub_len]
  have hs3 : s3.length = m := by simp [s3, hsub_len]
  let b01 := b0 ++ s1
  let b012 := b01 ++ s2
  let all := b012 ++ s3
  have hb0_len : b0.length = 3 := rfl
  have hb01_len : b01.length = 3 + m := by dsimp [b01]; rw [List.length_append, hb0_len, hs1]
  have hb012_len : b012.length = 3 + 2 * m := by
    dsimp [b012]; rw [List.length_append, hb01_len, hs2]; omega
  have hall_len : all.length = 3 + 3 * m := by
    dsimp [all]; rw [List.length_append, hb012_len, hs3]; omega
  fin_cases k
  · have hi_lt := i.isLt
    have hlt : 3 + 0 * m + i.val < b012.length := by omega
    have hlt1 : 3 + 0 * m + i.val < b01.length := by omega
    have hge : b0.length ≤ 3 + 0 * m + i.val := by omega
    change all[3 + 0 * m + i.val]'(by rw [hall_len]; omega) = _
    dsimp only [all, b012, b01]
    rw [List.getElem_append_left hlt, List.getElem_append_left hlt1, List.getElem_append_right hge]
    have hidx : 3 + 0 * m + i.val - b0.length = i.val := by omega
    simp only [hidx]
    dsimp only [s1]
    rw [List.getElem_map]
    ext <;> simp [ternaryTreeGraph, sub]
  · have hi_lt := i.isLt
    have hlt : 3 + 1 * m + i.val < b012.length := by omega
    have hge : b01.length ≤ 3 + 1 * m + i.val := by omega
    change all[3 + 1 * m + i.val]'(by rw [hall_len]; omega) = _
    dsimp only [all, b012]
    rw [List.getElem_append_left hlt, List.getElem_append_right hge]
    have hidx : 3 + 1 * m + i.val - b01.length = i.val := by omega
    simp only [hidx]
    dsimp only [s2]
    rw [List.getElem_map]
    ext <;> simp [ternaryTreeGraph, sub, n, Nat.add_assoc]
  · have hi_lt := i.isLt
    have hge : b012.length ≤ 3 + 2 * m + i.val := by omega
    change all[3 + 2 * m + i.val]'(by rw [hall_len]; omega) = _
    dsimp only [all]
    rw [List.getElem_append_right hge]
    have hidx : 3 + 2 * m + i.val - b012.length = i.val := by omega
    simp only [hidx]
    dsimp only [s3]
    rw [List.getElem_map]
    ext <;> simp [ternaryTreeGraph, sub, n, Nat.add_assoc]

/-- **Root-Fixed Tree DP Identity (`treeDPGen_eq_root_sum`):**
Evaluating `treeDPGen` at depth `d` and root color `c₀` equals the sum of edge-weight
products over all vertex colorings `φ : Fin (ternaryVertCount d) → Fin V` assigning root `0` to `c₀`. -/
private theorem treeDPGen_eq_root_sum :
    ∀ (d : Nat) (V : Nat) {S : Type*} [CommSemiring S]
      (w : Fin (ternaryEdgeCount d) → Fin V → Fin V → S) (c₀ : Fin V),
      treeDPGen d V w c₀ =
        ∑ φ : Fin (ternaryVertCount d) → Fin V,
          if φ ⟨0, by rw [← ternaryEdgeCount_add_one]; exact Nat.succ_pos _⟩ = c₀ then
            ∏ i : Fin (ternaryEdgeCount d),
              let e : Fin (ternaryTreeGraph d).edges.length :=
                ⟨i.val, by change i.val < (ternaryTreeEdges d).length
                           rw [ternaryTreeEdges_len]; exact i.isLt⟩
              w i (φ (edgeU (ternaryTreeGraph d) e)) (φ (edgeV (ternaryTreeGraph d) e))
          else 0
  | 0, V, S, _, w, c₀ => by
      dsimp only [treeDPGen]
      let φc : Fin (ternaryVertCount 0) → Fin V := fun _ => c₀
      symm
      rw [Finset.sum_eq_single φc]
      · dsimp only [φc]
        rw [ite_eq_left rfl]
        apply Finset.prod_eq_one
        intro i _
        exact absurd i.isLt (Nat.not_lt_zero _)
      · intro φ _ hne
        have hneq : φ ⟨0, by decide⟩ ≠ c₀ := by
          intro h0; apply hne; funext v; fin_cases v; exact h0
        change (if φ ⟨0, by decide⟩ = c₀ then _ else 0) = 0
        rw [ite_eq_right hneq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  | d + 1, V, S, _, w, c₀ => by
      let n := ternaryVertCount d
      let m := ternaryEdgeCount d
      have hn_pos : 0 < n := by
        change 0 < ternaryVertCount d
        rw [← ternaryEdgeCount_add_one d]
        exact Nat.succ_pos _
      let equV : (Fin V × ((Fin n → Fin V) × (Fin n → Fin V) × (Fin n → Fin V))) ≃
          (Fin (ternaryVertCount (d + 1)) → Fin V) :=
        { toFun := fun ⟨r, φ0, φ1, φ2⟩ v =>
            if h0 : v.val = 0 then r
            else
              let rem := v.val - 1
              if h1 : rem < n then φ0 ⟨rem, h1⟩
              else if h2 : rem < 2 * n then φ1 ⟨rem - n, by omega⟩
              else φ2 ⟨rem - 2 * n, by have := v.isLt; dsimp [ternaryVertCount] at this; omega⟩
          invFun := fun φ =>
            (φ ⟨0, by dsimp [ternaryVertCount]; omega⟩,
             (fun r => φ ⟨1 + r.val, by dsimp [ternaryVertCount]; have := r.isLt; omega⟩,
              fun r => φ ⟨1 + n + r.val, by dsimp [ternaryVertCount]; have := r.isLt; omega⟩,
              fun r => φ ⟨1 + 2 * n + r.val, by dsimp [ternaryVertCount]; have := r.isLt; omega⟩))
          left_inv := fun ⟨r, φ0, φ1, φ2⟩ => by
            refine Prod.ext (by simp) (Prod.ext (funext fun x => ?_)
              (Prod.ext (funext fun x => ?_) (funext fun x => ?_)))
            · have hx : x.val < n := x.isLt
              dsimp
              split_ifs <;> first | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp; omega)
            · have hx : x.val < n := x.isLt
              dsimp
              split_ifs <;> first | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp; omega)
            · have hx : x.val < n := x.isLt
              dsimp
              split_ifs <;> first | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp; omega)
          right_inv := fun φ => by
            funext v
            have hv := v.isLt
            dsimp
            split_ifs <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega }
      let equE : (Fin 3 ⊕ (Fin 3 × Fin m)) ≃ Fin (ternaryEdgeCount (d + 1)) :=
        { toFun := fun s =>
            match s with
            | Sum.inl k => ternaryRootEdgeIdx d k
            | Sum.inr (k, i) => ternaryChildEdgeIdx d k i
          invFun := fun i =>
            if h : i.val < 3 then Sum.inl ⟨i.val, h⟩
            else
              let q := (i.val - 3) / m
              let rem := (i.val - 3) % m
              have hm_pos : 0 < m := by
                have := i.isLt; dsimp [ternaryEdgeCount] at this; omega
              Sum.inr (⟨q, by have := i.isLt; dsimp [ternaryEdgeCount] at this
                              exact Nat.div_lt_of_lt_mul (by omega)⟩,
                       ⟨rem, Nat.mod_lt _ hm_pos⟩)
          left_inv := fun s => by
            cases s with
            | inl k =>
                dsimp [ternaryRootEdgeIdx]
                rw [dite_eq_left k.isLt]
            | inr ki =>
                rcases ki with ⟨k, i⟩
                dsimp [ternaryChildEdgeIdx]
                split_ifs
                · exfalso; omega
                · have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
                  have hsub : 3 + k.val * m + i.val - 3 = i.val + k.val * m := by omega
                  congr 1
                  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
                  · change (3 + k.val * ternaryEdgeCount d + i.val - 3) / m = k.val
                    rw [show ternaryEdgeCount d = m from rfl, hsub,
                      Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
                  · change (3 + k.val * ternaryEdgeCount d + i.val - 3) % m = i.val
                    rw [show ternaryEdgeCount d = m from rfl, hsub,
                      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
          right_inv := fun i => by
            by_cases h : i.val < 3
            · simp [h, ternaryRootEdgeIdx]
            · simp only [h, ↓reduceDIte, ternaryChildEdgeIdx]
              have hm_pos : 0 < m := by
                have := i.isLt; dsimp [ternaryEdgeCount] at this; omega
              apply Fin.ext
              have hdm := Nat.div_add_mod' (i.val - 3) m
              change 3 + (i.val - 3) / m * m + (i.val - 3) % m = i.val
              omega }
      have hroot_eval : ∀ (r : Fin V) (φ0 φ1 φ2 : Fin n → Fin V) (k : Fin 3),
          let e : Fin (ternaryTreeGraph (d + 1)).edges.length :=
            ⟨k.val, by
              change k.val < (ternaryTreeEdges (d + 1)).length
              rw [ternaryTreeEdges_len]; dsimp [ternaryEdgeCount]; omega⟩
          w (ternaryRootEdgeIdx d k)
            (equV (r, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) e))
            (equV (r, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) e)) =
            w (ternaryRootEdgeIdx d k) r
              (match k.val with
               | 0 => φ0 ⟨0, hn_pos⟩
               | 1 => φ1 ⟨0, hn_pos⟩
               | _ => φ2 ⟨0, hn_pos⟩) := by
        intro r φ0 φ1 φ2 k
        rcases k with ⟨kv, hk⟩
        have hkv3 : kv < 3 := hk
        rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 by omega) with rfl | rfl | rfl <;>
        · let k : Fin 3 := ⟨_, hk⟩
          let e : Fin (ternaryTreeGraph (d + 1)).edges.length :=
            ⟨k.val, by
              change k.val < (ternaryTreeEdges (d + 1)).length
              rw [ternaryTreeEdges_len]; dsimp [ternaryEdgeCount]; omega⟩
          have hed := ternaryTreeGraph_edge_root d k
          have hu0 : (edgeU (ternaryTreeGraph (d + 1)) e).val = 0 := congrArg Prod.fst hed
          have hv0 : (edgeV (ternaryTreeGraph (d + 1)) e).val = 1 + k.val * n :=
            congrArg Prod.snd hed
          congr 1
          have hv_fin : edgeV (ternaryTreeGraph (d + 1)) e =
              ⟨1 + k.val * n, show 1 + k.val * n < 1 + 3 * n from by
                have hk2 : k.val ≤ 2 := by dsimp [k]; omega
                have hkn : k.val * n ≤ 2 * n := Nat.mul_le_mul_right n hk2
                omega⟩ := Fin.ext hv0
          erw [hv_fin]
          dsimp [equV, k]
          split_ifs <;> first | (exfalso; omega) | (congr 1; apply Fin.ext; dsimp; omega)
      have hchild_eval : ∀ (r : Fin V) (φ0 φ1 φ2 : Fin n → Fin V) (k : Fin 3) (i : Fin m),
          let e : Fin (ternaryTreeGraph (d + 1)).edges.length :=
            ⟨3 + k.val * m + i.val, by
              change 3 + k.val * m + i.val < (ternaryTreeEdges (d + 1)).length
              rw [ternaryTreeEdges_len]; exact (ternaryChildEdgeIdx d k i).isLt⟩
          let esub : Fin (ternaryTreeGraph d).edges.length :=
            ⟨i.val, by change i.val < (ternaryTreeEdges d).length
                       rw [ternaryTreeEdges_len]; exact i.isLt⟩
          let φk := match k.val with | 0 => φ0 | 1 => φ1 | _ => φ2
          w (ternaryChildEdgeIdx d k i)
            (equV (r, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) e))
            (equV (r, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) e)) =
            w (ternaryChildEdgeIdx d k i)
              (φk (edgeU (ternaryTreeGraph d) esub))
              (φk (edgeV (ternaryTreeGraph d) esub)) := by
        intro r φ0 φ1 φ2 k i
        rcases k with ⟨kv, hk⟩
        have hkv3 : kv < 3 := hk
        rcases (show kv = 0 ∨ kv = 1 ∨ kv = 2 by omega) with rfl | rfl | rfl <;>
        · let k : Fin 3 := ⟨_, hk⟩
          let e : Fin (ternaryTreeGraph (d + 1)).edges.length :=
            ⟨3 + k.val * m + i.val, by
              change 3 + k.val * m + i.val < (ternaryTreeEdges (d + 1)).length
              rw [ternaryTreeEdges_len]; exact (ternaryChildEdgeIdx d k i).isLt⟩
          let esub : Fin (ternaryTreeGraph d).edges.length :=
            ⟨i.val, by change i.val < (ternaryTreeEdges d).length
                       rw [ternaryTreeEdges_len]; exact i.isLt⟩
          have hed := ternaryTreeGraph_edge_child d k i
          have hu_val : (edgeU (ternaryTreeGraph (d + 1)) e).val =
              (edgeU (ternaryTreeGraph d) esub).val + (1 + k.val * n) := by
            dsimp [edgeU]; exact congrArg Prod.fst hed
          have hv_val : (edgeV (ternaryTreeGraph (d + 1)) e).val =
              (edgeV (ternaryTreeGraph d) esub).val + (1 + k.val * n) := by
            dsimp [edgeV]; exact congrArg Prod.snd hed
          have hu_lt : (edgeU (ternaryTreeGraph d) esub).val < n := (edgeU (ternaryTreeGraph d) esub).isLt
          have hv_lt : (edgeV (ternaryTreeGraph d) esub).val < n := (edgeV (ternaryTreeGraph d) esub).isLt
          have hu_fin : edgeU (ternaryTreeGraph (d + 1)) e =
              ⟨(edgeU (ternaryTreeGraph d) esub).val + (1 + k.val * n),
                show (edgeU (ternaryTreeGraph d) esub).val + (1 + k.val * n) < 1 + 3 * n from by
                  have hk2 : k.val ≤ 2 := by dsimp [k]; omega
                  have hkn : k.val * n ≤ 2 * n := Nat.mul_le_mul_right n hk2
                  omega⟩ := Fin.ext hu_val
          have hv_fin : edgeV (ternaryTreeGraph (d + 1)) e =
              ⟨(edgeV (ternaryTreeGraph d) esub).val + (1 + k.val * n),
                show (edgeV (ternaryTreeGraph d) esub).val + (1 + k.val * n) < 1 + 3 * n from by
                  have hk2 : k.val ≤ 2 := by dsimp [k]; omega
                  have hkn : k.val * n ≤ 2 * n := Nat.mul_le_mul_right n hk2
                  omega⟩ := Fin.ext hv_val
          change w (ternaryChildEdgeIdx d k i)
              (equV (r, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) e))
              (equV (r, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) e)) = _
          erw [hu_fin, hv_fin]
          dsimp only [equV, Equiv.coe_fn_mk, k, esub]
          congr 1 <;>
            (dsimp; split_ifs <;> first | (exfalso; dsimp [esub] at hu_lt hv_lt; omega) |
              (congr 1; apply Fin.ext; dsimp [esub]; omega))
      let term : Fin V → (Fin n → Fin V) → Fin V → Fin 3 → S := fun r φ c₀ k =>
        w (ternaryRootEdgeIdx d k) r (φ ⟨0, hn_pos⟩) *
          ∏ i : Fin m, w (ternaryChildEdgeIdx d k i)
            (φ (edgeU (ternaryTreeGraph d) ⟨i.val, by
              change i.val < (ternaryTreeEdges d).length; rw [ternaryTreeEdges_len]; exact i.isLt⟩))
            (φ (edgeV (ternaryTreeGraph d) ⟨i.val, by
              change i.val < (ternaryTreeEdges d).length; rw [ternaryTreeEdges_len]; exact i.isLt⟩))
      have ih_root : ∀ (k : Fin 3) (c : Fin V),
          treeDPGen d V (fun i => w (ternaryChildEdgeIdx d k i)) c =
            ∑ φ : Fin n → Fin V,
              if φ ⟨0, hn_pos⟩ = c then
                ∏ i : Fin m, w (ternaryChildEdgeIdx d k i)
                  (φ (edgeU (ternaryTreeGraph d) ⟨i.val, by
                    change i.val < (ternaryTreeEdges d).length
                    rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                  (φ (edgeV (ternaryTreeGraph d) ⟨i.val, by
                    change i.val < (ternaryTreeEdges d).length
                    rw [ternaryTreeEdges_len]; exact i.isLt⟩))
              else 0 :=
        fun k c => treeDPGen_eq_root_sum d V (fun i => w (ternaryChildEdgeIdx d k i)) c
      have hk_sum : ∀ k : Fin 3,
          (∑ c : Fin V, w (ternaryRootEdgeIdx d k) c₀ c *
            treeDPGen d V (fun i => w (ternaryChildEdgeIdx d k i)) c) =
          ∑ φ : Fin n → Fin V,
            w (ternaryRootEdgeIdx d k) c₀ (φ ⟨0, hn_pos⟩) *
              ∏ i : Fin m, w (ternaryChildEdgeIdx d k i)
                (φ (edgeU (ternaryTreeGraph d) ⟨i.val, by
                  change i.val < (ternaryTreeEdges d).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                (φ (edgeV (ternaryTreeGraph d) ⟨i.val, by
                  change i.val < (ternaryTreeEdges d).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩)) := by
        intro k
        simp_rw [ih_root k]
        have hmul : ∀ c : Fin V,
            w (ternaryRootEdgeIdx d k) c₀ c *
              (∑ φ : Fin n → Fin V,
                if φ ⟨0, hn_pos⟩ = c then
                  ∏ i : Fin m, w (ternaryChildEdgeIdx d k i)
                    (φ (edgeU (ternaryTreeGraph d) ⟨i.val, by
                      change i.val < (ternaryTreeEdges d).length
                      rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                    (φ (edgeV (ternaryTreeGraph d) ⟨i.val, by
                      change i.val < (ternaryTreeEdges d).length
                      rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                else 0) =
              ∑ φ : Fin n → Fin V,
                if φ ⟨0, hn_pos⟩ = c then
                  w (ternaryRootEdgeIdx d k) c₀ (φ ⟨0, hn_pos⟩) *
                    ∏ i : Fin m, w (ternaryChildEdgeIdx d k i)
                      (φ (edgeU (ternaryTreeGraph d) ⟨i.val, by
                        change i.val < (ternaryTreeEdges d).length
                        rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                      (φ (edgeV (ternaryTreeGraph d) ⟨i.val, by
                        change i.val < (ternaryTreeEdges d).length
                        rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                else 0 := by
          intro c
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun φ _ => ?_
          split_ifs with hφc
          · rw [hφc]
          · rw [mul_zero]
        rw [Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => hmul c), Finset.sum_comm]
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [Finset.sum_eq_single (φ ⟨0, hn_pos⟩)]
        · simp
        · intro c _ hne; simp [hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      -- Now assemble LHS via `Fin.prod_univ_three` and RHS via `Fintype.sum_equiv equV`.
      symm
      rw [← Fintype.sum_equiv equV _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c₀]
      · simp_rw [Fintype.sum_prod_type]
        have hbody : ∀ φ0 φ1 φ2 : Fin n → Fin V,
            (if equV (c₀, φ0, φ1, φ2) ⟨0, by rw [← ternaryEdgeCount_add_one]; exact Nat.succ_pos _⟩ = c₀ then
              ∏ i : Fin (ternaryEdgeCount (d + 1)),
                w i
                  (equV (c₀, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) ⟨i.val, by
                    change i.val < (ternaryTreeEdges (d + 1)).length
                    rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                  (equV (c₀, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) ⟨i.val, by
                    change i.val < (ternaryTreeEdges (d + 1)).length
                    rw [ternaryTreeEdges_len]; exact i.isLt⟩))
            else 0) =
            (w (ternaryRootEdgeIdx d ⟨0, by decide⟩) c₀ (φ0 ⟨0, hn_pos⟩) *
              ∏ i : Fin m, w (ternaryChildEdgeIdx d ⟨0, by decide⟩ i)
                (φ0 (edgeU (ternaryTreeGraph d) ⟨i.val, by
                  change i.val < (ternaryTreeEdges d).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                (φ0 (edgeV (ternaryTreeGraph d) ⟨i.val, by
                  change i.val < (ternaryTreeEdges d).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩))) *
            ((w (ternaryRootEdgeIdx d ⟨1, by decide⟩) c₀ (φ1 ⟨0, hn_pos⟩) *
              ∏ i : Fin m, w (ternaryChildEdgeIdx d ⟨1, by decide⟩ i)
                (φ1 (edgeU (ternaryTreeGraph d) ⟨i.val, by
                  change i.val < (ternaryTreeEdges d).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                (φ1 (edgeV (ternaryTreeGraph d) ⟨i.val, by
                  change i.val < (ternaryTreeEdges d).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩))) *
            (w (ternaryRootEdgeIdx d ⟨2, by decide⟩) c₀ (φ2 ⟨0, hn_pos⟩) *
              ∏ i : Fin m, w (ternaryChildEdgeIdx d ⟨2, by decide⟩ i)
                (φ2 (edgeU (ternaryTreeGraph d) ⟨i.val, by
                  change i.val < (ternaryTreeEdges d).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                (φ2 (edgeV (ternaryTreeGraph d) ⟨i.val, by
                  change i.val < (ternaryTreeEdges d).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩)))) := by
          intro φ0 φ1 φ2
          have hroot0 : equV (c₀, φ0, φ1, φ2)
              ⟨0, by rw [← ternaryEdgeCount_add_one]; exact Nat.succ_pos _⟩ = c₀ := rfl
          rw [ite_eq_left hroot0]
          let fE : (Fin 3 ⊕ (Fin 3 × Fin m)) → S := fun s =>
            match s with
            | Sum.inl k =>
                let e : Fin (ternaryTreeGraph (d + 1)).edges.length :=
                  ⟨k.val, by
                    change k.val < (ternaryTreeEdges (d + 1)).length
                    rw [ternaryTreeEdges_len]; dsimp [ternaryEdgeCount]; omega⟩
                w (ternaryRootEdgeIdx d k)
                  (equV (c₀, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) e))
                  (equV (c₀, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) e))
            | Sum.inr (k, i) =>
                let e : Fin (ternaryTreeGraph (d + 1)).edges.length :=
                  ⟨3 + k.val * m + i.val, by
                    change 3 + k.val * m + i.val < (ternaryTreeEdges (d + 1)).length
                    rw [ternaryTreeEdges_len]; exact (ternaryChildEdgeIdx d k i).isLt⟩
                w (ternaryChildEdgeIdx d k i)
                  (equV (c₀, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) e))
                  (equV (c₀, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) e))
          have hpe : (∏ i : Fin (ternaryEdgeCount (d + 1)),
              w i
                (equV (c₀, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) ⟨i.val, by
                  change i.val < (ternaryTreeEdges (d + 1)).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                (equV (c₀, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) ⟨i.val, by
                  change i.val < (ternaryTreeEdges (d + 1)).length
                  rw [ternaryTreeEdges_len]; exact i.isLt⟩))) =
              ∏ s : (Fin 3 ⊕ (Fin 3 × Fin m)), fE s := by
            symm
            exact Fintype.prod_equiv equE fE _ (fun s => by cases s <;> rfl)
          rw [hpe, Fintype.prod_sum_type, Fintype.prod_prod_type,
            Fin.prod_univ_three, Fin.prod_univ_three]
          dsimp only [fE]
          have hr0 := hroot_eval c₀ φ0 φ1 φ2 0
          have hr1 := hroot_eval c₀ φ0 φ1 φ2 1
          have hr2 := hroot_eval c₀ φ0 φ1 φ2 2
          dsimp only at hr0 hr1 hr2
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hr0 hr1 hr2
          have hc0 : (∏ i : Fin m, w (ternaryChildEdgeIdx d 0 i)
              (equV (c₀, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) _))
              (equV (c₀, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) _))) =
              ∏ i : Fin m, w (ternaryChildEdgeIdx d 0 i)
                (φ0 (edgeU (ternaryTreeGraph d) _)) (φ0 (edgeV (ternaryTreeGraph d) _)) :=
            Finset.prod_congr rfl fun i _ => hchild_eval c₀ φ0 φ1 φ2 0 i
          have hc1 : (∏ i : Fin m, w (ternaryChildEdgeIdx d 1 i)
              (equV (c₀, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) _))
              (equV (c₀, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) _))) =
              ∏ i : Fin m, w (ternaryChildEdgeIdx d 1 i)
                (φ1 (edgeU (ternaryTreeGraph d) _)) (φ1 (edgeV (ternaryTreeGraph d) _)) :=
            Finset.prod_congr rfl fun i _ => hchild_eval c₀ φ0 φ1 φ2 1 i
          have hc2 : (∏ i : Fin m, w (ternaryChildEdgeIdx d 2 i)
              (equV (c₀, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) _))
              (equV (c₀, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) _))) =
              ∏ i : Fin m, w (ternaryChildEdgeIdx d 2 i)
                (φ2 (edgeU (ternaryTreeGraph d) _)) (φ2 (edgeV (ternaryTreeGraph d) _)) :=
            Finset.prod_congr rfl fun i _ => hchild_eval c₀ φ0 φ1 φ2 2 i
          erw [hr0, hr1, hr2, hc0, hc1, hc2]
          have hfin0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
          have hfin1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
          have hfin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
          simp_rw [hfin0, hfin1, hfin2]
          ring
        let bTerm : Fin 3 → (Fin n → Fin V) → S := fun k φ =>
          w (ternaryRootEdgeIdx d k) c₀ (φ ⟨0, hn_pos⟩) *
            ∏ i : Fin m, w (ternaryChildEdgeIdx d k i)
              (φ (edgeU (ternaryTreeGraph d) ⟨i.val, by
                change i.val < (ternaryTreeEdges d).length
                rw [ternaryTreeEdges_len]; exact i.isLt⟩))
              (φ (edgeV (ternaryTreeGraph d) ⟨i.val, by
                change i.val < (ternaryTreeEdges d).length
                rw [ternaryTreeEdges_len]; exact i.isLt⟩))
        have hsum_step : (∑ φ0 : Fin n → Fin V, ∑ φ1 : Fin n → Fin V, ∑ φ2 : Fin n → Fin V,
            (if equV (c₀, φ0, φ1, φ2) ⟨0, by rw [← ternaryEdgeCount_add_one]; exact Nat.succ_pos _⟩ = c₀ then
              ∏ i : Fin (ternaryEdgeCount (d + 1)),
                w i
                  (equV (c₀, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) ⟨i.val, by
                    change i.val < (ternaryTreeEdges (d + 1)).length
                    rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                  (equV (c₀, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) ⟨i.val, by
                    change i.val < (ternaryTreeEdges (d + 1)).length
                    rw [ternaryTreeEdges_len]; exact i.isLt⟩))
            else 0)) =
            (∑ φ0 : Fin n → Fin V, bTerm ⟨0, by decide⟩ φ0) *
            ((∑ φ1 : Fin n → Fin V, bTerm ⟨1, by decide⟩ φ1) *
            (∑ φ2 : Fin n → Fin V, bTerm ⟨2, by decide⟩ φ2)) := by
          have h1 : (∑ φ0 : Fin n → Fin V, ∑ φ1 : Fin n → Fin V, ∑ φ2 : Fin n → Fin V,
              (if equV (c₀, φ0, φ1, φ2)
                  ⟨0, by rw [← ternaryEdgeCount_add_one]; exact Nat.succ_pos _⟩ = c₀ then
                ∏ i : Fin (ternaryEdgeCount (d + 1)),
                  w i
                    (equV (c₀, φ0, φ1, φ2) (edgeU (ternaryTreeGraph (d + 1)) ⟨i.val, by
                      change i.val < (ternaryTreeEdges (d + 1)).length
                      rw [ternaryTreeEdges_len]; exact i.isLt⟩))
                    (equV (c₀, φ0, φ1, φ2) (edgeV (ternaryTreeGraph (d + 1)) ⟨i.val, by
                      change i.val < (ternaryTreeEdges (d + 1)).length
                      rw [ternaryTreeEdges_len]; exact i.isLt⟩))
              else 0)) =
              ∑ φ0 : Fin n → Fin V, ∑ φ1 : Fin n → Fin V, ∑ φ2 : Fin n → Fin V,
                bTerm ⟨0, by decide⟩ φ0 * (bTerm ⟨1, by decide⟩ φ1 * bTerm ⟨2, by decide⟩ φ2) :=
            Finset.sum_congr rfl fun φ0 _ => Finset.sum_congr rfl fun φ1 _ =>
              Finset.sum_congr rfl fun φ2 _ => hbody φ0 φ1 φ2
          rw [h1]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [hsum_step]
        dsimp only [treeDPGen, bTerm]
        rw [Fin.prod_univ_three, hk_sum 0, hk_sum 1, hk_sum 2]
        have hfin0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
        have hfin1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
        have hfin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
        simp_rw [hfin0, hfin1, hfin2]
        ring
      · intro r _ hne
        simp only [Fintype.sum_prod_type]
        apply Finset.sum_eq_zero; intro φ0 _
        apply Finset.sum_eq_zero; intro φ1 _
        apply Finset.sum_eq_zero; intro φ2 _
        have hroot_r : equV (r, φ0, φ1, φ2)
            ⟨0, by rw [← ternaryEdgeCount_add_one]; exact Nat.succ_pos _⟩ = r := rfl
        rw [hroot_r, ite_eq_right hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Upper Bound (`mVBP ⊊ mVP` Witness):** `lhomTernaryTreeFamily ∈ mVP`. -/
theorem lhomTernaryTreeFamily_inMVP : InMVP lhomTernaryTreeFamily := by
  refine ⟨⟨36, 4, fun n => ?_⟩, ⟨9, 2, fun n => ?_⟩,
    fun n => emitTreeDP (ternaryHeight n) (n + 2),
    fun n => (emitTreeDP_wf_size (ternaryHeight n) (n + 2)).1,
    ⟨700, 4, fun n => ?_⟩,
    fun n x => ?_⟩
  · dsimp [lhomTernaryTreeFamily, lhomPolyFamily, lhomNumVars]
    have hv := ternaryVertCount_ternaryHeight_le n
    have he : (ternaryTreeGraph (ternaryHeight n)).edges.length ≤ 9 * (n + 1) ^ 2 := by
      change (ternaryTreeEdges (ternaryHeight n)).length ≤ 9 * (n + 1) ^ 2
      rw [ternaryTreeEdges_len]
      have := ternaryEdgeCount_add_one (ternaryHeight n)
      omega
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    calc (ternaryTreeGraph (ternaryHeight n)).edges.length * ((n + 2) * (n + 2))
        ≤ 9 * (n + 1) ^ 2 * ((2 * (n + 1)) * (2 * (n + 1))) :=
          Nat.mul_le_mul he (Nat.mul_le_mul h2 h2)
      _ = 36 * (n + 1) ^ 4 := by ring
  · have hv := ternaryVertCount_ternaryHeight_le n
    have he : (ternaryTreeGraph (ternaryHeight n)).edges.length ≤ 9 * (n + 1) ^ 2 := by
      change (ternaryTreeEdges (ternaryHeight n)).length ≤ 9 * (n + 1) ^ 2
      rw [ternaryTreeEdges_len]
      have := ternaryEdgeCount_add_one (ternaryHeight n)
      omega
    exact Nat.le_trans (lhomPolyFamily_degree_le _ _ n) he
  · have hsz := (emitTreeDP_wf_size (ternaryHeight n) (n + 2)).2
    have hv := ternaryVertCount_ternaryHeight_le n
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    have hbox : (n + 2) * (6 * (n + 2) + 2) ≤ 30 * (n + 1) ^ 2 := by
      nlinarith
    have h1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    calc (emitTreeDP (ternaryHeight n) (n + 2)).size
        ≤ ternaryVertCount (ternaryHeight n) * ((n + 2) * (6 * (n + 2) + 2)) + (n + 2) := hsz
      _ ≤ 9 * (n + 1) ^ 2 * (30 * (n + 1) ^ 2) + 2 * (n + 1) :=
          Nat.add_le_add (Nat.mul_le_mul hv hbox) h2
      _ ≤ 700 * (n + 1) ^ 4 := by nlinarith
  · let x' : Fin (lhomNumVars (ternaryTreeGraph (ternaryHeight n)) (n + 2)) → Int := x
    change evalMonotone (emitTreeDP (ternaryHeight n) (n + 2)) x' =
      (lhomPolyFamily (fun k => ternaryTreeGraph (ternaryHeight k)) (fun k => k + 2)).eval n x'
    rw [lhomPolyFamily_eval
        (fun k => ternaryTreeGraph (ternaryHeight k)) (fun k => k + 2) n x',
      lhomFormalPoly_eval (ternaryTree_noIsolated (ternaryHeight n) (by simp [ternaryHeight]))
        (by omega : 0 < n + 2),
      emitTreeDP_eval]
    simp_rw [treeDPGen_eq_root_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.sum_eq_single (φ ⟨0, by rw [← ternaryEdgeCount_add_one]; exact Nat.succ_pos _⟩)]
    · rw [ite_eq_left rfl]
      let equ : Fin (ternaryEdgeCount (ternaryHeight n)) ≃
          Fin (ternaryTreeGraph (ternaryHeight n)).edges.length :=
        { toFun := fun i => ⟨i.val, by
            change i.val < (ternaryTreeEdges (ternaryHeight n)).length
            rw [ternaryTreeEdges_len]; exact i.isLt⟩
          invFun := fun e => ⟨e.val, by
            rw [← ternaryTreeEdges_len]; exact e.isLt⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Fintype.prod_equiv equ _ _ (fun _ => rfl)
    · intro c₀ _ hne; simp [hne.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-! ## Section 3: `mVBP ⊊ mVP` Lower Bound via Prefix/Suffix ABP Decomposition -/

private theorem eval_zeroPoly {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) :
    (MonoFormalPoly.zeroPoly N).eval x = 0 :=
  Finset.sum_empty

private theorem supp_addPoly {N : Nat} (P Q : MonoFormalPoly N) :
    (MonoFormalPoly.addPoly P Q).supp = P.supp ∪ Q.supp := rfl

private theorem supp_mulPoly {N : Nat} (P Q : MonoFormalPoly N) :
    (MonoFormalPoly.mulPoly P Q).supp = minkowskiSum P.supp Q.supp := rfl

private theorem monoABPLabel_formalPoly_valid {N : Nat} (lbl : MonoABPLabel N) :
    lbl.formalPoly.Valid := by
  cases lbl with
  | constNat c => exact MonoFormalPoly.valid_const c
  | var i => exact MonoFormalPoly.valid_var i
  | scaleVar c i =>
      exact MonoFormalPoly.valid_mul (MonoFormalPoly.valid_const c) (MonoFormalPoly.valid_var i)

private theorem monoABPLabel_formalPoly_eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (lbl : MonoABPLabel N) :
    lbl.formalPoly.eval x = lbl.eval x := by
  cases lbl with
  | constNat c => exact MonoFormalPoly.eval_const c x
  | var i => exact MonoFormalPoly.eval_var i x
  | scaleVar c i =>
      dsimp only [MonoABPLabel.formalPoly, MonoABPLabel.eval]
      rw [MonoFormalPoly.eval_mul, MonoFormalPoly.eval_const, MonoFormalPoly.eval_var]

/-- Sum of `List (MonoFormalPoly N)` in the formal semiring. -/
private def sumFormalPolys {N : Nat} : List (MonoFormalPoly N) → MonoFormalPoly N
  | [] => MonoFormalPoly.zeroPoly N
  | P :: Ps => MonoFormalPoly.addPoly P (sumFormalPolys Ps)

private theorem sumFormalPolys_valid {N : Nat} :
    ∀ Ps : List (MonoFormalPoly N), (∀ P ∈ Ps, P.Valid) → (sumFormalPolys Ps).Valid
  | [], _ => MonoFormalPoly.valid_zero N
  | P :: Ps, h =>
      MonoFormalPoly.valid_add (h P List.mem_cons_self)
        (sumFormalPolys_valid Ps fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

private theorem sumFormalPolys_eval {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) :
    ∀ Ps : List (MonoFormalPoly N), (∀ P ∈ Ps, P.Valid) →
      (sumFormalPolys Ps).eval x = (Ps.map fun P => P.eval x).sum
  | [], _ => eval_zeroPoly x
  | P :: Ps, h => by
      have hP := h P List.mem_cons_self
      have hPs := sumFormalPolys_valid Ps fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
      dsimp only [sumFormalPolys]
      rw [MonoFormalPoly.eval_add hP hPs, List.map_cons, List.sum_cons,
        sumFormalPolys_eval x Ps fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)]

private theorem mem_sumFormalPolys_supp_iff {N : Nat} (Ps : List (MonoFormalPoly N))
    (_hPs : ∀ P ∈ Ps, P.Valid) (m : Monomial N) :
    m ∈ (sumFormalPolys Ps).supp ↔ ∃ P ∈ Ps, m ∈ P.supp := by
  induction Ps with
  | nil => simp [sumFormalPolys, MonoFormalPoly.zeroPoly]
  | cons P Ps ih =>
      dsimp only [sumFormalPolys]
      rw [supp_addPoly P (sumFormalPolys Ps), Finset.mem_union,
        ih (fun Q hQ => _hPs Q (List.mem_cons_of_mem _ hQ))]
      constructor
      · rintro (hm | ⟨Q, hQ, hm⟩)
        · exact ⟨P, List.mem_cons_self, hm⟩
        · exact ⟨Q, List.mem_cons_of_mem _ hQ, hm⟩
      · rintro ⟨Q, hQ, hm⟩
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact Or.inl hm
        · exact Or.inr ⟨Q, hQ', hm⟩

/-- Forward formal polynomial from source `0` to ABP vertex `v` in `A : MonoABP N`. -/
private def monoABPPrefixPoly {N : Nat} (A : MonoABP N) : Nat → MonoFormalPoly N
  | 0 => MonoFormalPoly.constPoly 1
  | v + 1 =>
      sumFormalPolys (A.edges.map fun e =>
        if _he : e.v = v + 1 ∧ e.u < v + 1 then
          MonoFormalPoly.mulPoly (monoABPPrefixPoly A e.u) e.label.formalPoly
        else MonoFormalPoly.zeroPoly N)
termination_by v => v
decreasing_by exact _he.2

private theorem monoABPPrefixPoly_valid {N : Nat} (A : MonoABP N) :
    ∀ v : Nat, (monoABPPrefixPoly A v).Valid
  | 0 => by
      rw [monoABPPrefixPoly]
      exact MonoFormalPoly.valid_const 1
  | v + 1 => by
      rw [monoABPPrefixPoly]
      refine sumFormalPolys_valid _ fun P hP => ?_
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hP
      split_ifs
      · exact MonoFormalPoly.valid_mul (monoABPPrefixPoly_valid A e.u)
          (monoABPLabel_formalPoly_valid e.label)
      · exact MonoFormalPoly.valid_zero N
termination_by v => v
decreasing_by omega

private theorem monoABPPrefixPoly_eval {N : Nat} (A : MonoABP N)
    {S : Type*} [CommSemiring S] (x : Fin N → S) :
    ∀ v : Nat, (monoABPPrefixPoly A v).eval x = monoABPEvalVert A.edges x v
  | 0 => by
      rw [monoABPPrefixPoly, monoABPEvalVert, MonoFormalPoly.eval_const 1 x]
      simp
  | v + 1 => by
      rw [monoABPPrefixPoly, monoABPEvalVert, sumFormalPolys_eval, List.map_map]
      · congr 1
        refine List.map_congr_left fun e _ => ?_
        dsimp only [Function.comp_def]
        split_ifs with hc
        · rw [MonoFormalPoly.eval_mul, monoABPPrefixPoly_eval A x e.u,
            monoABPLabel_formalPoly_eval]
        · exact eval_zeroPoly x
      · intro P hP
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hP
        split_ifs
        · exact MonoFormalPoly.valid_mul (monoABPPrefixPoly_valid A e.u)
            (monoABPLabel_formalPoly_valid e.label)
        · exact MonoFormalPoly.valid_zero N
termination_by v => v
decreasing_by exact hc.2

/-- Backward formal polynomial from vertex `u` to sink `A.numVerts - 1` by distance-to-sink recursion. -/
private def monoABPSuffixPoly {N : Nat} (A : MonoABP N) (u : Nat) : MonoFormalPoly N :=
  if _ : u + 1 < A.numVerts then
    sumFormalPolys (A.edges.map fun e =>
      if _he : e.u = u ∧ u < e.v ∧ e.v < A.numVerts then
        MonoFormalPoly.mulPoly e.label.formalPoly (monoABPSuffixPoly A e.v)
      else MonoFormalPoly.zeroPoly N)
  else if u = A.numVerts - 1 then MonoFormalPoly.constPoly 1
  else MonoFormalPoly.zeroPoly N
termination_by A.numVerts - 1 - u
decreasing_by
  exact Nat.sub_lt_sub_left (by omega : u < A.numVerts - 1) _he.2.1

private theorem monoABPSuffixPoly_valid {N : Nat} (A : MonoABP N) :
    ∀ u : Nat, (monoABPSuffixPoly A u).Valid
  | u => by
      rw [monoABPSuffixPoly]
      split_ifs
      · refine sumFormalPolys_valid _ fun P hP => ?_
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hP
        split_ifs
        · exact MonoFormalPoly.valid_mul (monoABPLabel_formalPoly_valid e.label)
            (monoABPSuffixPoly_valid A e.v)
        · exact MonoFormalPoly.valid_zero N
      · exact MonoFormalPoly.valid_const 1
      · exact MonoFormalPoly.valid_zero N
termination_by u => A.numVerts - 1 - u
decreasing_by
  omega

private theorem mem_prefix_step_of_edge {N : Nat} (A : MonoABP N) (e : MonoABPEdge N)
    (he_mem : e ∈ A.edges) (hlt : e.u < e.v)
    {m₁ m_e : Monomial N}
    (hm1 : m₁ ∈ (monoABPPrefixPoly A e.u).supp)
    (hme : m_e ∈ e.label.formalPoly.supp) :
    m₁ + m_e ∈ (monoABPPrefixPoly A e.v).supp := by
  have hpos_v : ∃ v', e.v = v' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  obtain ⟨v', hv'⟩ := hpos_v
  rw [hv', monoABPPrefixPoly, mem_sumFormalPolys_supp_iff]
  · refine ⟨MonoFormalPoly.mulPoly (monoABPPrefixPoly A e.u) e.label.formalPoly, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨e, he_mem, ?_⟩
      rw [dite_eq_left ⟨hv', by omega⟩]
    · rw [supp_mulPoly, mem_minkowskiSum]
      exact ⟨m₁, hm1, m_e, hme, rfl⟩
  · intro P hP
    obtain ⟨ed, _, rfl⟩ := List.mem_map.mp hP
    split_ifs
    · exact MonoFormalPoly.valid_mul (monoABPPrefixPoly_valid A ed.u)
        (monoABPLabel_formalPoly_valid ed.label)
    · exact MonoFormalPoly.valid_zero N

private theorem monoABPPrefix_add_suffix_mem_sink {N : Nat} (A : MonoABP N) :
    ∀ (u : Nat), u < A.numVerts →
      ∀ {m₁ m₂ : Monomial N},
        m₁ ∈ (monoABPPrefixPoly A u).supp →
        m₂ ∈ (monoABPSuffixPoly A u).supp →
        m₁ + m₂ ∈ (monoABPPrefixPoly A (A.numVerts - 1)).supp
  | u, hu, m₁, m₂, hm1, hm2 => by
      rw [monoABPSuffixPoly] at hm2
      by_cases hlt : u + 1 < A.numVerts
      · rw [dite_eq_left hlt, mem_sumFormalPolys_supp_iff] at hm2
        · obtain ⟨P, hP_mem, hm2_P⟩ := hm2
          obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hP_mem
          by_cases he : e.u = u ∧ u < e.v ∧ e.v < A.numVerts
          · rw [dite_eq_left he] at hm2_P
            rw [supp_mulPoly, mem_minkowskiSum] at hm2_P
            obtain ⟨m_e, hme, m₂', hm2', rfl⟩ := hm2_P
            have hm_next := mem_prefix_step_of_edge A e he_mem (by rw [he.1]; exact he.2.1)
              (he.1 ▸ hm1) hme
            have ih := monoABPPrefix_add_suffix_mem_sink A e.v he.2.2 hm_next hm2'
            rwa [add_assoc] at ih
          · rw [dite_eq_right he] at hm2_P
            simp [MonoFormalPoly.zeroPoly] at hm2_P
        · intro P hP
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp hP
          split_ifs
          · exact MonoFormalPoly.valid_mul (monoABPLabel_formalPoly_valid e.label)
              (monoABPSuffixPoly_valid A e.v)
          · exact MonoFormalPoly.valid_zero N
      · have hus : u = A.numVerts - 1 := by omega
        rw [dite_eq_right hlt, ite_eq_left hus] at hm2
        simp only [MonoFormalPoly.constPoly, Nat.one_ne_zero, ↓reduceIte,
          Finset.mem_singleton] at hm2
        subst hm2
        rw [add_zero, ← hus]
        exact hm1
termination_by u => A.numVerts - 1 - u
decreasing_by
  omega

private theorem mem_suffix_step_of_edge {N : Nat} (A : MonoABP N) (e : MonoABPEdge N)
    (he_mem : e ∈ A.edges) (hlt : e.u < e.v) (hv_lt : e.v < A.numVerts)
    {m_e m₂ : Monomial N}
    (hme : m_e ∈ e.label.formalPoly.supp)
    (hm2 : m₂ ∈ (monoABPSuffixPoly A e.v).supp) :
    m_e + m₂ ∈ (monoABPSuffixPoly A e.u).supp := by
  have hu_lt : e.u + 1 < A.numVerts := by omega
  rw [monoABPSuffixPoly, dite_eq_left hu_lt, mem_sumFormalPolys_supp_iff]
  · refine ⟨MonoFormalPoly.mulPoly e.label.formalPoly (monoABPSuffixPoly A e.v), ?_, ?_⟩
    · refine List.mem_map.mpr ⟨e, he_mem, ?_⟩
      rw [dite_eq_left ⟨rfl, hlt, hv_lt⟩]
    · rw [supp_mulPoly, mem_minkowskiSum]
      exact ⟨m_e, hme, m₂, hm2, rfl⟩
  · intro P hP
    obtain ⟨ed, _, rfl⟩ := List.mem_map.mp hP
    split_ifs
    · exact MonoFormalPoly.valid_mul (monoABPLabel_formalPoly_valid ed.label)
        (monoABPSuffixPoly_valid A ed.v)
    · exact MonoFormalPoly.valid_zero N

private theorem monoABPLabel_blockExp_supp {G : PatternGraph} {V : Nat} (hV : 0 < V)
    (lbl : MonoABPLabel (lhomNumVars G V)) {m : Monomial (lhomNumVars G V)}
    (hm : m ∈ lbl.formalPoly.supp) :
    (∀ ep, lhomBlockExp G V m ep = 0) ∨
      ∃ idx : Fin (lhomNumVars G V),
        ∀ ep, lhomBlockExp G V m ep = if ep = lhomEdgeOfIdx G V idx then 1 else 0 := by
  cases lbl with
  | constNat c =>
      dsimp only [MonoABPLabel.formalPoly, MonoFormalPoly.constPoly] at hm
      split_ifs at hm
      · exact absurd hm (Finset.notMem_empty m)
      · rw [Finset.mem_singleton] at hm
        subst hm
        exact Or.inl fun ep => lhomBlockExp_zero G V ep
  | var idx =>
      dsimp only [MonoABPLabel.formalPoly, MonoFormalPoly.varPoly] at hm
      rw [Finset.mem_singleton] at hm
      subst hm
      right
      refine ⟨idx, fun ep => ?_⟩
      have hsing := lhomBlockExp_single (lhomEdgeOfIdx G V idx)
        (lhomColorLOfIdx G V hV idx) (lhomColorROfIdx G V hV idx) ep
      rw [lhomVarIdx_eta G V hV idx] at hsing
      exact hsing
  | scaleVar c idx =>
      dsimp only [MonoABPLabel.formalPoly] at hm
      rw [supp_mulPoly, mem_minkowskiSum] at hm
      obtain ⟨m1, hm1, m2, hm2, rfl⟩ := hm
      dsimp only [MonoFormalPoly.constPoly] at hm1
      split_ifs at hm1
      · exact absurd hm1 (Finset.notMem_empty m1)
      · rw [Finset.mem_singleton] at hm1
        dsimp only [MonoFormalPoly.varPoly] at hm2
        rw [Finset.mem_singleton] at hm2
        subst hm1; subst hm2
        rw [zero_add]
        right
        refine ⟨idx, fun ep => ?_⟩
        have hsing := lhomBlockExp_single (lhomEdgeOfIdx G V idx)
          (lhomColorLOfIdx G V hV idx) (lhomColorROfIdx G V hV idx) ep
        rw [lhomVarIdx_eta G V hV idx] at hsing
        exact hsing

private theorem monoABP_backward_chain {G : PatternGraph} {V : Nat} (hV : 0 < V)
    (A : MonoABP (lhomNumVars G V))
    (hsink_eq : (monoABPPrefixPoly A (A.numVerts - 1)).supp ⊆ (lhomFormalPoly G V).supp)
    (m : Monomial (lhomNumVars G V)) :
    ∀ (v : Nat), v < A.numVerts →
      ∀ (mL mR : Monomial (lhomNumVars G V)),
        mL ∈ (monoABPPrefixPoly A v).supp →
        mR ∈ (monoABPSuffixPoly A v).supp →
        mL + mR = m →
        ∃ (r : Nat) (u : Nat → Nat) (mL_fn mR_fn : Nat → Monomial (lhomNumVars G V)),
          (∀ t ≤ r, u t < A.numVerts ∧
            mL_fn t ∈ (monoABPPrefixPoly A (u t)).supp ∧
            mR_fn t ∈ (monoABPSuffixPoly A (u t)).supp ∧
            mL_fn t + mR_fn t = m) ∧
          u 0 = 0 ∧ u r = v ∧
          ∀ t < r,
            factorEdgeSet G V (monoABPPrefixPoly A (u t)).supp ⊆
              factorEdgeSet G V (monoABPPrefixPoly A (u (t + 1))).supp ∧
            (factorEdgeSet G V (monoABPPrefixPoly A (u (t + 1))).supp \
              factorEdgeSet G V (monoABPPrefixPoly A (u t)).supp).card ≤ 1
  | 0, hv, mL, mR, hmL, hmR, hsum => by
      rw [monoABPPrefixPoly] at hmL
      simp only [MonoFormalPoly.constPoly, Nat.one_ne_zero, ↓reduceIte,
        Finset.mem_singleton] at hmL
      refine ⟨0, fun _ => 0, fun _ => 0, fun _ => m, fun t ht => ?_, rfl, rfl,
        fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      have h0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst h0
      refine ⟨hv, ?_, ?_, zero_add m⟩
      · rw [monoABPPrefixPoly]; simp [MonoFormalPoly.constPoly]
      · subst hmL; rw [zero_add] at hsum; rwa [← hsum]
  | v' + 1, hv, mL, mR, hmL, hmR, hsum => by
      classical
      have hmL' := hmL
      rw [monoABPPrefixPoly, mem_sumFormalPolys_supp_iff] at hmL'
      · obtain ⟨P, hP_mem, hmL_P⟩ := hmL'
        obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp hP_mem
        by_cases hc : e.v = v' + 1 ∧ e.u < v' + 1
        · rw [dite_eq_left hc] at hmL_P
          rw [supp_mulPoly, mem_minkowskiSum] at hmL_P
          obtain ⟨mL', hmL', m_e, hme, hm_eq⟩ := hmL_P
          have h_eu_lt : e.u < A.numVerts := by omega
          have hmR_next : m_e + mR ∈ (monoABPSuffixPoly A e.u).supp :=
            mem_suffix_step_of_edge A e he_mem (by omega) (by rw [hc.1]; exact hv)
              hme (hc.1 ▸ hmR)
          have hsum_next : mL' + (m_e + mR) = m := by
            rw [← add_assoc, hm_eq, hsum]
          obtain ⟨r, u, mL_fn, mR_fn, hinv, hu0, hur, hstep⟩ :=
            monoABP_backward_chain hV A hsink_eq m e.u h_eu_lt mL' (m_e + mR)
              hmL' hmR_next hsum_next
          refine ⟨r + 1, fun t => if t ≤ r then u t else v' + 1,
            fun t => if t ≤ r then mL_fn t else mL,
            fun t => if t ≤ r then mR_fn t else mR,
            fun t ht => ?_, by simp [hu0], by simp, fun t ht => ?_⟩
          · by_cases htr : t ≤ r
            · simp only [htr, ↓reduceIte]; exact hinv t htr
            · have hteq : t = r + 1 := by omega
              dsimp only
              rw [hteq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              exact ⟨hv, hmL, hmR, hsum⟩
          · by_cases htr : t < r
            · have htr1 : t ≤ r := Nat.le_of_lt htr
              have htr2 : t + 1 ≤ r := htr
              simp only [htr1, htr2, ↓reduceIte]
              exact hstep t htr
            · have hteq : t = r := by omega
              dsimp only
              rw [hteq, ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self r), hur]
              let P₁ := (monoABPPrefixPoly A e.u).supp
              let Q₁ := (monoABPSuffixPoly A e.u).supp
              let P₂ := (monoABPPrefixPoly A (v' + 1)).supp
              let Q₂ := (monoABPSuffixPoly A (v' + 1)).supp
              have hsub1 : minkowskiSum P₁ Q₁ ⊆ (lhomFormalPoly G V).supp := by
                intro z hz
                obtain ⟨a, ha, b, hb, rfl⟩ := mem_minkowskiSum.mp hz
                exact hsink_eq (monoABPPrefix_add_suffix_mem_sink A e.u h_eu_lt ha hb)
              have hsub2 : minkowskiSum P₂ Q₂ ⊆ (lhomFormalPoly G V).supp := by
                intro z hz
                obtain ⟨a, ha, b, hb, rfl⟩ := mem_minkowskiSum.mp hz
                exact hsink_eq (monoABPPrefix_add_suffix_mem_sink A (v' + 1) hv ha hb)
              have hp1 := factorEdgeSet_pair_partition hV ⟨mL', hmL'⟩ ⟨m_e + mR, hmR_next⟩ hsub1
              have hp2 := factorEdgeSet_pair_partition hV ⟨mL, hmL⟩ ⟨mR, hmR⟩ hsub2
              have hmono : factorEdgeSet G V P₁ ⊆ factorEdgeSet G V P₂ := by
                intro ep hep
                have h1 := hp1.1 mL' hmL' ep
                have h2 := hp2.1 mL hmL ep
                rw [ite_eq_left hep] at h1
                have hle : lhomBlockExp G V mL' ep ≤ lhomBlockExp G V mL ep := by
                  rw [← hm_eq, lhomBlockExp_add]; omega
                by_contra hn2
                rw [ite_eq_right hn2] at h2
                omega
              refine ⟨hmono, ?_⟩
              rcases monoABPLabel_blockExp_supp hV e.label hme with h0 | ⟨idx, hidx⟩
              · have h_emp : factorEdgeSet G V P₂ \ factorEdgeSet G V P₁ = ∅ := by
                  ext ep
                  simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
                  intro hep2 hep1
                  have h1 := hp1.1 mL' hmL' ep
                  have h2 := hp2.1 mL hmL ep
                  rw [ite_eq_left hep2] at h2
                  rw [ite_eq_right hep1] at h1
                  have hadd : lhomBlockExp G V mL ep =
                      lhomBlockExp G V mL' ep + lhomBlockExp G V m_e ep := by
                    rw [← hm_eq, lhomBlockExp_add]
                  rw [h2, h1, h0 ep] at hadd
                  omega
                rw [h_emp, Finset.card_empty]; exact Nat.zero_le 1
              · have hsub_sg : factorEdgeSet G V P₂ \ factorEdgeSet G V P₁ ⊆
                    {lhomEdgeOfIdx G V idx} := by
                  intro ep hep
                  rw [Finset.mem_sdiff] at hep
                  have h1 := hp1.1 mL' hmL' ep
                  have h2 := hp2.1 mL hmL ep
                  rw [ite_eq_left hep.1] at h2
                  rw [ite_eq_right hep.2] at h1
                  have hadd : lhomBlockExp G V mL ep =
                      lhomBlockExp G V mL' ep + lhomBlockExp G V m_e ep := by
                    rw [← hm_eq, lhomBlockExp_add]
                  rw [h2, h1, hidx ep] at hadd
                  rw [Finset.mem_singleton]
                  by_contra hne
                  rw [ite_eq_right hne] at hadd
                  omega
                exact Nat.le_trans (Finset.card_le_card hsub_sg) (Finset.card_singleton _).le
        · rw [dite_eq_right hc] at hmL_P
          simp [MonoFormalPoly.zeroPoly] at hmL_P
      · intro P hP
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hP
        split_ifs
        · exact MonoFormalPoly.valid_mul (monoABPPrefixPoly_valid A e.u)
            (monoABPLabel_formalPoly_valid e.label)
        · exact MonoFormalPoly.valid_zero _
termination_by v => v
decreasing_by omega

/-- **Constructive KPR ABP Lower Bound (`monoABP_lhom_lower_bound`):**
every monotone ABP computing `LHom_{T_3(h), V}` (`h ≥ 1`, `V ≥ 1`) has size at least `V ^ h`. -/
theorem monoABP_lhom_lower_bound (h : Nat) (hh : 1 ≤ h) (V : Nat) (hV : 0 < V)
    (A : MonoABP (lhomNumVars (ternaryTreeGraph h) V))
    (heval : ∀ x : Fin (lhomNumVars (ternaryTreeGraph h) V) → Int,
      A.eval x = (lhomFormalPoly (ternaryTreeGraph h) V).eval x) :
    V ^ h ≤ A.size := by
  classical
  let G := ternaryTreeGraph h
  have hsink_valid : (monoABPPrefixPoly A (A.numVerts - 1)).Valid :=
    monoABPPrefixPoly_valid A (A.numVerts - 1)
  have hsupp_eq : (monoABPPrefixPoly A (A.numVerts - 1)).supp = (lhomFormalPoly G V).supp := by
    refine (formalPoly_ext_of_eval_nat hsink_valid (lhomFormalPoly_valid G V) ?_).2
    intro x
    have hint := heval (fun i => (x i : Int))
    dsimp only [MonoABP.eval] at hint
    rw [← monoABPPrefixPoly_eval A (fun i => (x i : Int)) (A.numVerts - 1)] at hint
    have hl : (((monoABPPrefixPoly A (A.numVerts - 1)).eval x : Nat) : Int) =
        (monoABPPrefixPoly A (A.numVerts - 1)).eval (fun i => (x i : Int)) := by
      unfold MonoFormalPoly.eval
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.cast_mul]
      exact congrArg (fun t => (((monoABPPrefixPoly A (A.numVerts - 1)).coeff m : Nat) : Int) * t)
        (Monomial.map_eval (Nat.castRingHom Int) m x)
    have hr : (((lhomFormalPoly G V).eval x : Nat) : Int) =
        (lhomFormalPoly G V).eval (fun i => (x i : Int)) := by
      unfold MonoFormalPoly.eval
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.cast_mul]
      exact congrArg (fun t => (((lhomFormalPoly G V).coeff m : Nat) : Int) * t)
        (Monomial.map_eval (Nat.castRingHom Int) m x)
    exact Int.ofNat.inj (hl.trans (hint.trans hr.symm))
  let BVerts : Finset Nat :=
    (Finset.range A.numVerts).filter fun v =>
      (monoABPPrefixPoly A v).supp.Nonempty ∧
      (monoABPSuffixPoly A v).supp.Nonempty ∧
      h ≤ (patternBoundaryVerts G (factorEdgeSet G V (monoABPPrefixPoly A v).supp)).card
  have hBVerts_card : BVerts.card ≤ A.numVerts := by
    exact Nat.le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  have hcov : (lhomFormalPoly G V).supp ⊆
      BVerts.biUnion fun v =>
        minkowskiSum (monoABPPrefixPoly A v).supp (monoABPSuffixPoly A v).supp := by
    intro m hm
    have hm_sink : m ∈ (monoABPPrefixPoly A (A.numVerts - 1)).supp := hsupp_eq ▸ hm
    have hsuf_sink : (0 : Monomial (lhomNumVars G V)) ∈
        (monoABPSuffixPoly A (A.numVerts - 1)).supp := by
      rw [monoABPSuffixPoly, dite_eq_right (by omega), ite_eq_left rfl]
      simp [MonoFormalPoly.constPoly]
    have hV_pos : A.numVerts - 1 < A.numVerts := by have := A.hV; omega
    obtain ⟨r, u, mL_fn, mR_fn, hinv, hu0, hur, hstep⟩ :=
      monoABP_backward_chain hV A (fun _ hz => hsupp_eq ▸ hz) m
        (A.numVerts - 1) hV_pos m 0 hm_sink hsuf_sink (add_zero m)
    let S : Nat → Finset (Fin G.edges.length) :=
      fun t => factorEdgeSet G V (monoABPPrefixPoly A (u t)).supp
    have hS0 : S 0 = ∅ := by
      dsimp only [S]
      rw [hu0, monoABPPrefixPoly]
      ext ep
      simp only [mem_factorEdgeSet_iff, MonoFormalPoly.constPoly, Nat.one_ne_zero, ↓reduceIte,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro a ha
      subst ha
      rw [lhomBlockExp_zero G V ep]
      exact Nat.lt_irrefl 0
    have hSr : S r = Finset.univ := by
      dsimp only [S]
      rw [hur, hsupp_eq]
      ext ep
      simp only [mem_factorEdgeSet_iff, Finset.mem_univ, iff_true]
      refine ⟨m, hm, ?_⟩
      simp only [lhomFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm
      obtain ⟨φ, rfl⟩ := hm
      rw [lhomBlockExp_lhomMonomial hV φ ep]
      exact Nat.zero_lt_one
    obtain ⟨t, ht_le, ht_bd⟩ :=
      ternaryTree_edgeSweep_bottleneck h r S hS0 hSr
        (fun t ht => (hstep t ht).1) (fun t ht => (hstep t ht).2)
    obtain ⟨hut_lt, hmLt, hmRt, hsumt⟩ := hinv t ht_le
    refine Finset.mem_biUnion.mpr ⟨u t, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hut_lt, ⟨mL_fn t, hmLt⟩, ⟨mR_fn t, hmRt⟩, ht_bd⟩,
      mem_minkowskiSum.mpr ⟨mL_fn t, hmLt, mR_fn t, hmRt, hsumt⟩⟩
  have hpiece : ∀ v ∈ BVerts,
      (minkowskiSum (monoABPPrefixPoly A v).supp (monoABPSuffixPoly A v).supp).card ≤
        V ^ (G.numV - h) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨hv_rng, hP_ne, hQ_ne, hbd_ge⟩ := hv
    have hv_lt : v < A.numVerts := Finset.mem_range.mp hv_rng
    have hsub_v : minkowskiSum (monoABPPrefixPoly A v).supp (monoABPSuffixPoly A v).supp ⊆
        (lhomFormalPoly G V).supp := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_minkowskiSum.mp hz
      exact hsupp_eq ▸ monoABPPrefix_add_suffix_mem_sink A v hv_lt ha hb
    have h2f := lhom_twoFactor_card_le hV hP_ne hQ_ne hsub_v
    have hbd_le : G.numV - h ≥ G.numV - (patternBoundaryVerts G
        (factorEdgeSet G V (monoABPPrefixPoly A v).supp)).card := by
      have hsub : h ≤ (patternBoundaryVerts G (factorEdgeSet G V (monoABPPrefixPoly A v).supp)).card :=
        hbd_ge
      omega
    exact Nat.le_trans h2f (Nat.pow_le_pow_right hV hbd_le)
  have hcard_tot : (lhomFormalPoly G V).supp.card ≤ BVerts.card * V ^ (G.numV - h) := by
    calc (lhomFormalPoly G V).supp.card
        ≤ (BVerts.biUnion fun v =>
            minkowskiSum (monoABPPrefixPoly A v).supp (monoABPSuffixPoly A v).supp).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ v ∈ BVerts,
            (minkowskiSum (monoABPPrefixPoly A v).supp (monoABPSuffixPoly A v).supp).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ BVerts, V ^ (G.numV - h) :=
          Finset.sum_le_sum fun v hv => hpiece v hv
      _ = BVerts.card * V ^ (G.numV - h) := by simp
  have hcard_lhom : (lhomFormalPoly G V).supp.card = V ^ G.numV :=
    lhomFormalPoly_card (ternaryTree_noIsolated h hh) hV
  rw [hcard_lhom] at hcard_tot
  have hh_le_V : h ≤ G.numV := height_le_ternaryVertCount h
  have hsplit : V ^ G.numV = V ^ h * V ^ (G.numV - h) := by
    rw [← pow_add, show h + (G.numV - h) = G.numV from by omega]
  rw [hsplit] at hcard_tot
  have hpos_r : 0 < V ^ (G.numV - h) := Nat.pow_pos hV
  have hle_B : V ^ h ≤ BVerts.card := Nat.le_of_mul_le_mul_right hcard_tot hpos_r
  have hsz_ge : A.numVerts ≤ A.size := by dsimp [MonoABP.size]; omega
  exact Nat.le_trans hle_B (Nat.le_trans hBVerts_card hsz_ge)

/-- **Separation `mVBP ⊊ mVP` (`lhomTernaryTreeFamily_not_inMVBP`):** `lhomTernaryTreeFamily ∉ mVBP`. -/
theorem lhomTernaryTreeFamily_not_inMVBP : ¬ InMVBP lhomTernaryTreeFamily := by
  rintro ⟨_, _, A, ⟨c, k, hsz⟩, heval⟩
  let m := k + c + 2
  let n := 2 ^ m - 1
  have hm_pow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hn1 : n + 1 = 2 ^ m := by dsimp [n]; omega
  have hlog : Nat.log2 (n + 1) = m := by
    rw [hn1]
    have go : ∀ t : Nat, Nat.log2 (2 ^ t) = t := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
          rw [Nat.log2_def, ite_eq_left (by
            calc 2 ≤ 2 ^ 1 := le_rfl
              _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))]
          rw [Nat.pow_succ, Nat.mul_div_left _ (by decide : 0 < 2), ih, Nat.add_comm]
    exact go m
  have hth : ternaryHeight n = m + 1 := by
    dsimp [ternaryHeight]; rw [hlog]
  have heval' : ∀ x : Fin (lhomNumVars (ternaryTreeGraph (ternaryHeight n)) (n + 2)) → Int,
      (A n).eval x = (lhomFormalPoly (ternaryTreeGraph (ternaryHeight n)) (n + 2)).eval x := by
    intro x
    exact (heval n x).trans
      (lhomPolyFamily_eval (fun k => ternaryTreeGraph (ternaryHeight k)) (fun k => k + 2) n x)
  have hlb := monoABP_lhom_lower_bound (ternaryHeight n) (by simp [ternaryHeight])
    (n + 2) (by omega) (A n) heval'
  have hub := hsz n
  have hlb' : (n + 2) ^ (m + 1) ≤ (A n).size := hth ▸ hlb
  have hub' : (A n).size ≤ c * (2 ^ m) ^ k := hn1 ▸ hub
  have hbase : 2 ^ m ≤ n + 2 := by omega
  have hlow : 2 ^ (m * (m + 1)) ≤ (n + 2) ^ (m + 1) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hbase (m + 1)
  have hc_lt : c < 2 ^ m := lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2))
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
  have hhigh : c * (2 ^ m) ^ k < 2 ^ (m * (m + 1)) := by
    calc c * (2 ^ m) ^ k < 2 ^ m * 2 ^ (m * k) := by
          rw [← pow_mul]; exact Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (by decide : 0 < 2))
      _ = 2 ^ ((k + 1) * m) := by rw [← pow_add, show m + m * k = (k + 1) * m from by ring]
      _ ≤ 2 ^ (m * (m + 1)) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2)
            (Nat.le_trans (Nat.mul_le_mul_right m (by omega : k + 1 ≤ m))
              (Nat.mul_le_mul_left m (Nat.le_succ m)))
  omega

/-! ## Section 4: Complete KPR Monotone Hierarchy Theorem -/

/-- **KPR Strictly Increasing Monotone Hierarchy (`mVF ⊊ mVBP ⊊ mVP ⊆ VP`):**
1. Inclusion chain `mVF ⊆ mVBP ⊆ mVP ⊆ VP` for every `PolyFamily`;
2. `lhomPathFamily ∈ mVBP \ mVF`, witnessing `mVF ⊊ mVBP`;
3. `lhomTernaryTreeFamily ∈ mVP \ mVBP`, witnessing `mVBP ⊊ mVP`. -/
theorem kpr_monotone_hierarchy_separations :
    (∀ F, InMVF F → InMVBP F) ∧
    (∀ F, InMVBP F → InMVP F) ∧
    (∀ F, InMVP F → InVP F) ∧
    (InMVBP lhomPathFamily ∧ ¬ InMVF lhomPathFamily) ∧
    (InMVP lhomTernaryTreeFamily ∧ ¬ InMVBP lhomTernaryTreeFamily) :=
  ⟨fun _ h => imvf_subset_imvbp h, fun _ h => imvbp_subset_imvp h, fun _ h => mvp_subset_vp h,
    ⟨lhomPathFamily_inMVBP, lhomPathFamily_not_inMVF⟩,
    ⟨lhomTernaryTreeFamily_inMVP, lhomTernaryTreeFamily_not_inMVBP⟩⟩

end PNP.KPRTernaryTreeSeparationCore
