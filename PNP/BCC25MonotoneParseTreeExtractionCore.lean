/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCC25BoundedTreewidthAndPathwidthCore
import PNP.BCC25MonotoneBoundedDepthHomCore
import PNP.KPRHomomorphismSeparationsCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BCC '25 DP Compilers, Monotone Parse-Tree Extraction, & Exact `Θ(n^{ptw_Δ+1})` / `Θ(n^{ppw_Δ+1})`

This module completes Sections 4–5 (`Lemma 19`, `Remark 20`, `Claim 22`, `Theorems 23 & 24`, and
`Theorems 1 & 2`) of C. S. Bhargav, Shiteng Chen, Radu Curticapean, and Prateek Dwivedi,
*Monotone Bounded-Depth Complexity of Homomorphism Polynomials*, *MFCS 2025*, LIPIcs Vol. 345,
Art. 19 (`https://doi.org/10.4230/LIPIcs.MFCS.2025.19`; full version
`https://doi.org/10.48550/arXiv.2505.22894`):

1. **Bottom-Up Dynamic Programming Upper Bounds (`Section 1` & `Section 2`):**
   - `bcc25_lemma19_coreTreeDecomp_ub`: compiles any `IsValidCoreTreeDecomp H T` of max bag size
     `≤ w` into an explicit `BDMonoCirc` computing `ColSub_{H, n}` with `prodDepth ≤ T.height`,
     `T.IsPath → IsSkewProd`, `mulGateCount ≤ T.numNodes * n ^ w`, and
     `totalSize ≤ (4 * T.numNodes + 4 * |E(H)| + 3) * n ^ w` (`2 ≤ w`), with zero extra height
     factor so `w = 2` directly yields `O(n^2 |H'_Δ|)` in `[BCC25-E1]` Repaired Theorem 25.
   - `bcc25_theorem1_upper_bound` & `bcc25_skewCirc_upper_bound`: instantiate Lemma 19 on trimmed
     optimal pruned decompositions of `H^†` (`pruneDegLeOne H`, `[BCC25-E2]`) for both
     `ColSub_{H, n}` and `Hom_{H, n}` (via Lemma 21 `mapVars`).
   - `bcc25_theorem2_abp_upper_bound`: compiles any length-`≤ Δ` path decomposition of `H^†` when
     `|E(H)| ≤ Δ` into an exact-length-`Δ` `LinearMonoABP` of `numEdges ≤ Δ * n ^ (ppw_Δ(H) + 1)`
     and `size ≤ (2 * Δ + 1) * n ^ (ppw_Δ(H) + 1)` for both `ColSub_{H, n}` and `Hom_{H, n}`.

2. **Closed-Form Reduced Parse-Tree Extraction (`Claim 22`, `Section 3`):**
   - Formalizes reduced parse trees `ReducedParseTree C` of any well-formed `BDMonoCirc` computing
     `ColSub_{H, n}` and extracts `toCoreBagTree τ : RootedBagTree (Fin H.numV)` via the closed-form
     boundary-core bag formula `X(ν) = boundaryCore H (E(ν)) ∪ ⋃_{ch} boundaryCore H (E(ch))`,
     proving `IsValidCoreTreeDecomp H (toCoreBagTree τ)`, `(toCoreBagTree τ).height ≤ C.prodDepth`,
     and `C.IsSkewProd → (toCoreBagTree τ).IsPath`.

3. **Bridge to `Q_max` Lower Bounds & Two-Sided Characterizations:**
   - Exports `circMulGate_supp_eq`, `mem_parseNodeBag_iff`, and `lhomBlockExp_listMonomSum` so
     `PNP.BCC25MonotoneDepthHierarchyTheorem` derives **Theorems 23 & 24**, the full two-sided
     `Θ(n^{ptw_Δ(H)+1})` & `Θ(n^{ppw_Δ(H)+1})` characterizations (**Theorems 1 & 2**), and
     **Repaired Theorems 3 & 25** (`[BCC25-E1]`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCC25MonotoneParseTreeExtractionCore

open scoped BigOperators
open PNP.MonotoneAlgebraicCore
open PNP.MonotoneHomomorphismHierarchyCore
open PNP.KPRHomomorphismSeparationsCore
open PNP.BCC25BoundedTreewidthAndPathwidthCore
open PNP.BCC25MonotoneBoundedDepthHomCore

/-! ## Section 1: Lemma 19 Bottom-Up `BDMonoCirc` DP Compiler & Theorem 1 Upper Bound -/

section TreeDPCompiler

private def emitOneEdgeTable (H : PatternGraph) {n : Nat} (hn : 0 < n)
    (e : Fin H.edges.length) :
    List (Fin H.numV → Fin n) → List (BDMonoGate (lhomNumVars H n)) →
      List (BDMonoGate (lhomNumVars H n)) × ((Fin H.numV → Fin n) → BDMonoWire (lhomNumVars H n))
  | [], gs => (gs, fun _ => .constNat 0)
  | ψ :: ψs, gs =>
      let g := linearFormGate (edgeLinearForm H hn 1 e ψ)
      let gs1 := gs ++ [g]
      let w0 : BDMonoWire (lhomNumVars H n) := .gate gs.length
      let rest := emitOneEdgeTable H hn e ψs gs1
      (rest.1, fun φ => if φ = ψ then w0 else rest.2 φ)

private theorem emitOneEdgeTable_spec (H : PatternGraph) {n : Nat} (hn : 0 < n)
    {S : Type*} [CommSemiring S] (e : Fin H.edges.length) :
    ∀ (ψs : List (Fin H.numV → Fin n)) (gs : List (BDMonoGate (lhomNumVars H n))),
      wfGateList gs →
      gatesAreSkew gs [] = true →
      let res := emitOneEdgeTable H hn e ψs gs
      IsGatePrefix gs res.1 ∧
      wfGateList res.1 ∧
      gatesAreSkew res.1 [] = true ∧
      (res.1.filter BDMonoGate.isMul).length = (gs.filter BDMonoGate.isMul).length ∧
      res.1.length = gs.length + ψs.length ∧
      (res.1.map BDMonoGate.fanIn).sum =
        (gs.map BDMonoGate.fanIn).sum + ψs.length * (1 + n ^ (deg1VertsOfEdge H e).card) ∧
      (∀ φ, (res.2 φ).valid res.1.length = true) ∧
      (∀ φ, (res.2 φ).prodDepth (gateProdDepths res.1 []) = 0) ∧
      ∀ (x : Fin (lhomNumVars H n) → S) (φ : Fin H.numV → Fin n),
        φ ∈ ψs → (res.2 φ).eval x (evalBDMonoGates x res.1 []) =
          (edgeLinearForm H hn 1 e φ).eval x
  | [], gs, hwf, hsk =>
      ⟨IsGatePrefix.refl gs, hwf, hsk, rfl, by simp [emitOneEdgeTable],
       by simp [emitOneEdgeTable], fun _ => rfl, fun _ => rfl,
       fun _ _ h => nomatch h⟩
  | ψ :: ψs, gs, hwf, hsk => by
      let g := linearFormGate (edgeLinearForm H hn 1 e ψ)
      let gs1 := gs ++ [g]
      let w0 : BDMonoWire (lhomNumVars H n) := .gate gs.length
      have hp01 : IsGatePrefix gs gs1 := IsGatePrefix.snoc gs g
      have hlp := linearFormGate_props (edgeLinearForm H hn 1 e ψ) gs.length
        (gateProdDepths gs []) (fun _ => (0 : Nat)) []
      have hwf1 : wfGateList gs1 := wfGateList_snoc hwf hlp.1
      have hsk1 : gatesAreSkew gs1 [] = true := by
        dsimp only [gs1]; rw [gatesAreSkew_snoc, hsk, Bool.true_and]; exact hlp.2.2.1
      obtain ⟨hp1f, hwff, hskf, hmulf, hlenf, hfanf, hvalf, hpdf, hevf⟩ :=
        emitOneEdgeTable_spec (S := S) H hn e ψs gs1 hwf1 hsk1
      have hw0_v1 : w0.valid gs1.length = true := by
        dsimp only [w0, gs1, BDMonoWire.valid]
        rw [List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _)
      have hw0_pd1 : w0.prodDepth (gateProdDepths gs1 []) = 0 := by
        dsimp only [w0, gs1]
        rw [bdWire_prodDepth_snoc_new]
        exact hlp.2.2.2.1
      have hfan_g : g.fanIn = 1 + n ^ (deg1VertsOfEdge H e).card := by
        dsimp only [g, linearFormGate, BDMonoGate.fanIn, edgeLinearForm]
        rw [List.length_cons, List.length_map, List.length_map, bagColorings_length hn]
        omega
      refine ⟨hp01.trans hp1f, hwff, hskf, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [emitOneEdgeTable]
        rw [hmulf]
        dsimp only [gs1]
        rw [List.filter_append]
        have hf : [g].filter BDMonoGate.isMul = [] := rfl
        rw [hf, List.append_nil]
      · dsimp only [emitOneEdgeTable]
        rw [hlenf]
        dsimp only [gs1]
        rw [List.length_append, List.length_singleton, List.length_cons]
        omega
      · dsimp only [emitOneEdgeTable]
        rw [hfanf]
        dsimp only [gs1]
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hfan_g,
          List.length_cons]
        ring
      · intro φ
        dsimp only [emitOneEdgeTable]
        by_cases hφ : φ = ψ
        · rw [ite_eq_left hφ]; exact hp1f.wire_valid hw0_v1
        · rw [ite_eq_right hφ]; exact hvalf φ
      · intro φ
        dsimp only [emitOneEdgeTable]
        by_cases hφ : φ = ψ
        · rw [ite_eq_left hφ]; rw [hp1f.wire_prodDepth hw0_v1, hw0_pd1]
        · rw [ite_eq_right hφ]; exact hpdf φ
      · intro x φ hmem
        dsimp only [emitOneEdgeTable]
        by_cases hφ : φ = ψ
        · subst hφ
          rw [ite_eq_left rfl, hp1f.wire_eval x hw0_v1]
          dsimp only [w0, gs1]
          rw [bdWire_eval_snoc_new]
          exact (linearFormGate_props (edgeLinearForm H hn 1 e φ) gs.length
            (gateProdDepths gs []) x (evalBDMonoGates x gs [])).2.2.2.2
        · rw [ite_eq_right hφ]
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd rfl hφ
          · exact hevf x φ htl

private def emitEdgeTablesAux (H : PatternGraph) {n : Nat} (hn : 0 < n) :
    List (Fin H.edges.length) → List (BDMonoGate (lhomNumVars H n)) →
      List (BDMonoGate (lhomNumVars H n)) ×
        (Fin H.edges.length → (Fin H.numV → Fin n) → BDMonoWire (lhomNumVars H n))
  | [], gs => (gs, fun _ _ => .constNat 0)
  | e :: es, gs =>
      let cur := emitOneEdgeTable H hn e (bagColorings hn (edgeCoreEndpts H e)) gs
      let rest := emitEdgeTablesAux H hn es cur.1
      (rest.1, fun e' φ =>
        if e' = e then cur.2 (restrictColoring hn (edgeCoreEndpts H e) φ)
        else rest.2 e' φ)

private theorem emitEdgeTablesAux_spec (H : PatternGraph) {n : Nat} (hn : 0 < n)
    {S : Type*} [CommSemiring S] :
    ∀ (es : List (Fin H.edges.length)) (gs : List (BDMonoGate (lhomNumVars H n))),
      wfGateList gs →
      gatesAreSkew gs [] = true →
      let res := emitEdgeTablesAux H hn es gs
      IsGatePrefix gs res.1 ∧
      wfGateList res.1 ∧
      gatesAreSkew res.1 [] = true ∧
      (res.1.filter BDMonoGate.isMul).length = (gs.filter BDMonoGate.isMul).length ∧
      res.1.length ≤ gs.length + es.length * n ^ 2 ∧
      (res.1.map BDMonoGate.fanIn).sum ≤ (gs.map BDMonoGate.fanIn).sum + 2 * es.length * n ^ 2 ∧
      (∀ e' φ, (res.2 e' φ).valid res.1.length = true) ∧
      (∀ e' φ, (res.2 e' φ).prodDepth (gateProdDepths res.1 []) = 0) ∧
      ∀ (x : Fin (lhomNumVars H n) → S) (e' : Fin H.edges.length) (φ : Fin H.numV → Fin n),
        e' ∈ es →
        (res.2 e' φ).eval x (evalBDMonoGates x res.1 []) =
          (edgeLinearForm H hn 1 e' φ).eval x
  | [], gs, hwf, hsk =>
      ⟨IsGatePrefix.refl gs, hwf, hsk, rfl, by simp [emitEdgeTablesAux],
       by simp [emitEdgeTablesAux], fun _ _ => rfl, fun _ _ => rfl,
       fun _ _ _ h => nomatch h⟩
  | e :: es, gs, hwf, hsk => by
      let ψs := bagColorings hn (edgeCoreEndpts H e)
      obtain ⟨hp01, hwf1, hsk1, hmul1, hlen1, hfan1, hval1, hpd1, hev1⟩ :=
        emitOneEdgeTable_spec (S := S) H hn e ψs gs hwf hsk
      let cur := emitOneEdgeTable H hn e ψs gs
      obtain ⟨hp1f, hwff, hskf, hmulf, hlenf, hfanf, hvalf, hpdf, hevf⟩ :=
        emitEdgeTablesAux_spec (S := S) H hn es cur.1 hwf1 hsk1
      have hψs_len : ψs.length = n ^ (edgeCoreEndpts H e).card := bagColorings_length hn _
      have hcard_sum : (edgeCoreEndpts H e).card + (deg1VertsOfEdge H e).card ≤ 2 :=
        edgeCoreEndpts_add_deg1_card H e
      have hcard_le2 : (edgeCoreEndpts H e).card ≤ 2 := by omega
      have hpow1 : n ^ (edgeCoreEndpts H e).card ≤ n ^ 2 := Nat.pow_le_pow_right hn hcard_le2
      have hpow2 : n ^ (edgeCoreEndpts H e).card * (1 + n ^ (deg1VertsOfEdge H e).card) ≤
          2 * n ^ 2 := by
        calc n ^ (edgeCoreEndpts H e).card * (1 + n ^ (deg1VertsOfEdge H e).card)
            = n ^ (edgeCoreEndpts H e).card +
                n ^ ((edgeCoreEndpts H e).card + (deg1VertsOfEdge H e).card) := by
              rw [Nat.mul_add, Nat.mul_one, ← Nat.pow_add]
          _ ≤ n ^ 2 + n ^ 2 := Nat.add_le_add hpow1 (Nat.pow_le_pow_right hn hcard_sum)
          _ = 2 * n ^ 2 := by ring
      refine ⟨hp01.trans hp1f, hwff, hskf, hmulf.trans hmul1, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [emitEdgeTablesAux]
        calc (emitEdgeTablesAux H hn es cur.1).1.length
            ≤ cur.1.length + es.length * n ^ 2 := hlenf
          _ = gs.length + ψs.length + es.length * n ^ 2 := by rw [hlen1]
          _ ≤ gs.length + n ^ 2 + es.length * n ^ 2 := by rw [hψs_len]; omega
          _ = gs.length + (e :: es).length * n ^ 2 := by rw [List.length_cons]; ring
      · dsimp only [emitEdgeTablesAux]
        calc ((emitEdgeTablesAux H hn es cur.1).1.map BDMonoGate.fanIn).sum
            ≤ (cur.1.map BDMonoGate.fanIn).sum + 2 * es.length * n ^ 2 := hfanf
          _ = (gs.map BDMonoGate.fanIn).sum +
                ψs.length * (1 + n ^ (deg1VertsOfEdge H e).card) + 2 * es.length * n ^ 2 := by
              rw [hfan1]
          _ ≤ (gs.map BDMonoGate.fanIn).sum + 2 * n ^ 2 + 2 * es.length * n ^ 2 := by
              rw [hψs_len]; omega
          _ = (gs.map BDMonoGate.fanIn).sum + 2 * (e :: es).length * n ^ 2 := by
              rw [List.length_cons]; ring
      · intro e' φ
        dsimp only [emitEdgeTablesAux]
        by_cases he' : e' = e
        · rw [ite_eq_left he']; exact hp1f.wire_valid (hval1 _)
        · rw [ite_eq_right he']; exact hvalf e' φ
      · intro e' φ
        dsimp only [emitEdgeTablesAux]
        by_cases he' : e' = e
        · rw [ite_eq_left he', hp1f.wire_prodDepth (hval1 _), hpd1]
        · rw [ite_eq_right he']; exact hpdf e' φ
      · intro x e' φ hmem
        dsimp only [emitEdgeTablesAux]
        by_cases he' : e' = e
        · subst he'
          rw [ite_eq_left rfl, hp1f.wire_eval x (hval1 _)]
          have hmem_rc : restrictColoring hn (edgeCoreEndpts H e') φ ∈ ψs :=
            restrictColoring_mem_bagColorings hn _ φ
          rw [hev1 x _ hmem_rc]
          refine congrArg (fun L => L.eval x) (edgeLinearForm_congr hn 1 e' fun u hu => ?_)
          dsimp only [restrictColoring]
          rw [ite_eq_left hu]
        · rw [ite_eq_right he']
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd rfl he'
          · exact hevf x e' φ htl

private def edgeFinsetToList (H : PatternGraph) (S : Finset (Fin H.edges.length)) :
    List (Fin H.edges.length) :=
  (List.finRange H.edges.length).filter fun e => decide (e ∈ S)

private theorem edgeFinsetToList_length (H : PatternGraph) (S : Finset (Fin H.edges.length)) :
    (edgeFinsetToList H S).length = S.card := by
  have hnd : (edgeFinsetToList H S).Nodup := (List.nodup_finRange _).filter _
  have htf : (edgeFinsetToList H S).toFinset = S := by ext e; simp [edgeFinsetToList]
  conv_rhs => rw [← htf]
  exact (List.toFinset_card_of_nodup hnd).symm

private theorem prod_edgeFinsetToList (H : PatternGraph) (S : Finset (Fin H.edges.length))
    {R : Type*} [CommMonoid R] (f : Fin H.edges.length → R) :
    ((edgeFinsetToList H S).map f).prod = ∏ e ∈ S, f e := by
  have hnd : (edgeFinsetToList H S).Nodup := (List.nodup_finRange _).filter _
  have htf : (edgeFinsetToList H S).toFinset = S := by ext e; simp [edgeFinsetToList]
  rw [← List.prod_toFinset f hnd, htf]

private def emitBagMulGates {N M n : Nat}
    (factorsOf : (Fin M → Fin n) → List (BDMonoWire N)) :
    List (Fin M → Fin n) → List (BDMonoGate N) →
      List (BDMonoGate N) × ((Fin M → Fin n) → BDMonoWire N)
  | [], gs => (gs, fun _ => .constNat 0)
  | φ :: φs, gs =>
      let g : BDMonoGate N := .mul (factorsOf φ)
      let gs1 := gs ++ [g]
      let w0 : BDMonoWire N := .gate gs.length
      let rest := emitBagMulGates factorsOf φs gs1
      (rest.1, fun ψ => if ψ = φ then w0 else rest.2 ψ)

private theorem foldr_max_le_of_forall {α : Type} (l : List α) (f : α → Nat) (D : Nat)
    (h : ∀ a ∈ l, f a ≤ D) : (l.map f).foldr max 0 ≤ D := by
  induction l with
  | nil => exact Nat.zero_le D
  | cons a tl ih =>
      dsimp only [List.map, List.foldr]
      exact Nat.max_le.mpr ⟨h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)⟩

private theorem emitBagMulGates_spec {N M n : Nat} {S : Type*} [CommSemiring S]
    (factorsOf : (Fin M → Fin n) → List (BDMonoWire N)) (K D : Nat) :
    ∀ (φs : List (Fin M → Fin n)) (gs : List (BDMonoGate N)),
      wfGateList gs →
      (∀ φ ∈ φs, ∀ w ∈ factorsOf φ, w.valid gs.length = true) →
      (∀ φ ∈ φs, (factorsOf φ).length = K) →
      (∀ φ ∈ φs, ∀ w ∈ factorsOf φ, w.prodDepth (gateProdDepths gs []) ≤ D) →
      let res := emitBagMulGates factorsOf φs gs
      IsGatePrefix gs res.1 ∧
      wfGateList res.1 ∧
      ((∀ φ ∈ φs, ((factorsOf φ).filter fun w =>
          decide (0 < w.prodDepth (gateProdDepths gs []))).length ≤ 1) →
        gatesAreSkew gs [] = true → gatesAreSkew res.1 [] = true) ∧
      (res.1.filter BDMonoGate.isMul).length = (gs.filter BDMonoGate.isMul).length + φs.length ∧
      res.1.length = gs.length + φs.length ∧
      (res.1.map BDMonoGate.fanIn).sum = (gs.map BDMonoGate.fanIn).sum + φs.length * K ∧
      (∀ ψ, (res.2 ψ).valid res.1.length = true) ∧
      (∀ ψ, (res.2 ψ).prodDepth (gateProdDepths res.1 []) ≤ 1 + D) ∧
      ∀ (x : Fin N → S) (ψ : Fin M → Fin n), ψ ∈ φs →
        (res.2 ψ).eval x (evalBDMonoGates x res.1 []) =
          ((factorsOf ψ).map fun w => w.eval x (evalBDMonoGates x gs [])).prod
  | [], gs, hwf, _, _, _ =>
      ⟨IsGatePrefix.refl gs, hwf, fun _ hsk => hsk, by simp [emitBagMulGates],
       by simp [emitBagMulGates], by simp [emitBagMulGates], fun _ => rfl,
       fun _ => Nat.zero_le _, fun _ _ h => nomatch h⟩
  | φ :: φs, gs, hwf, hval_in, hlen_in, hpd_in => by
      let g : BDMonoGate N := .mul (factorsOf φ)
      let gs1 := gs ++ [g]
      let w0 : BDMonoWire N := .gate gs.length
      have hp01 : IsGatePrefix gs gs1 := IsGatePrefix.snoc gs g
      have hg_val : g.valid gs.length = true :=
        List.all_eq_true.mpr fun w hw => hval_in φ List.mem_cons_self w hw
      have hwf1 : wfGateList gs1 := wfGateList_snoc hwf hg_val
      have hval1 : ∀ φ' ∈ φs, ∀ w ∈ factorsOf φ', w.valid gs1.length = true :=
        fun φ' hφ' w hw => hp01.wire_valid (hval_in φ' (List.mem_cons_of_mem φ hφ') w hw)
      have hlen1 : ∀ φ' ∈ φs, (factorsOf φ').length = K :=
        fun φ' hφ' => hlen_in φ' (List.mem_cons_of_mem φ hφ')
      have hpd1 : ∀ φ' ∈ φs, ∀ w ∈ factorsOf φ', w.prodDepth (gateProdDepths gs1 []) ≤ D := by
        intro φ' hφ' w hw
        rw [hp01.wire_prodDepth (hval_in φ' (List.mem_cons_of_mem φ hφ') w hw)]
        exact hpd_in φ' (List.mem_cons_of_mem φ hφ') w hw
      obtain ⟨hp1f, hwff, hskf, hmulf, hlenf, hfanf, hvalf, hpdf, hevf⟩ :=
        emitBagMulGates_spec (S := S) factorsOf K D φs gs1 hwf1 hval1 hlen1 hpd1
      have hw0_v1 : w0.valid gs1.length = true := by
        dsimp only [w0, gs1, BDMonoWire.valid]
        rw [List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _)
      have hw0_pd1 : w0.prodDepth (gateProdDepths gs1 []) ≤ 1 + D := by
        dsimp only [w0, gs1]
        rw [bdWire_prodDepth_snoc_new]
        dsimp only [g, BDMonoGate.prodDepth]
        exact Nat.add_le_add_left
          (foldr_max_le_of_forall _ _ D (hpd_in φ List.mem_cons_self)) 1
      refine ⟨hp01.trans hp1f, hwff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hflt hsk0
        have hsk1 : gatesAreSkew gs1 [] = true := by
          dsimp only [gs1]
          rw [gatesAreSkew_snoc, hsk0, Bool.true_and]
          dsimp only [g, BDMonoGate.isSkewAt]
          exact decide_eq_true (hflt φ List.mem_cons_self)
        refine hskf (fun φ' hφ' => ?_) hsk1
        have hfeq : ((factorsOf φ').filter fun w =>
            decide (0 < w.prodDepth (gateProdDepths gs1 []))) =
            ((factorsOf φ').filter fun w =>
              decide (0 < w.prodDepth (gateProdDepths gs []))) :=
          List.filter_congr fun w hw => by
            rw [hp01.wire_prodDepth (hval_in φ' (List.mem_cons_of_mem φ hφ') w hw)]
        rw [hfeq]
        exact hflt φ' (List.mem_cons_of_mem φ hφ')
      · dsimp only [emitBagMulGates]
        rw [hmulf]
        dsimp only [gs1]
        rw [List.filter_append]
        have hf : [g].filter BDMonoGate.isMul = [g] := rfl
        rw [hf, List.length_append, List.length_singleton, List.length_cons]
        omega
      · dsimp only [emitBagMulGates]
        rw [hlenf]
        dsimp only [gs1]
        rw [List.length_append, List.length_singleton, List.length_cons]
        omega
      · dsimp only [emitBagMulGates]
        rw [hfanf]
        dsimp only [gs1]
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hfg : g.fanIn = K := hlen_in φ List.mem_cons_self
        rw [hfg, List.length_cons]
        ring
      · intro ψ
        dsimp only [emitBagMulGates]
        by_cases hψ : ψ = φ
        · rw [ite_eq_left hψ]; exact hp1f.wire_valid hw0_v1
        · rw [ite_eq_right hψ]; exact hvalf ψ
      · intro ψ
        dsimp only [emitBagMulGates]
        by_cases hψ : ψ = φ
        · rw [ite_eq_left hψ, hp1f.wire_prodDepth hw0_v1]; exact hw0_pd1
        · rw [ite_eq_right hψ]; exact hpdf ψ
      · intro x ψ hmem
        dsimp only [emitBagMulGates]
        by_cases hψ : ψ = φ
        · subst hψ
          rw [ite_eq_left rfl, hp1f.wire_eval x hw0_v1]
          dsimp only [w0, gs1]
          rw [bdWire_eval_snoc_new]
          rfl
        · rw [ite_eq_right hψ]
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd rfl hψ
          · rw [hevf x ψ htl]
            refine congrArg List.prod (List.map_congr_left fun w hw => ?_)
            exact hp01.wire_eval x (hval_in ψ (List.mem_cons_of_mem φ htl) w hw)

private def emitBagAddGates {N M n : Nat}
    (termsOf : (Fin M → Fin n) → List (BDMonoWire N)) :
    List (Fin M → Fin n) → List (BDMonoGate N) →
      List (BDMonoGate N) × ((Fin M → Fin n) → BDMonoWire N)
  | [], gs => (gs, fun _ => .constNat 0)
  | θ :: θs, gs =>
      let g : BDMonoGate N := .add ((termsOf θ).map fun w => (1, w))
      let gs1 := gs ++ [g]
      let w0 : BDMonoWire N := .gate gs.length
      let rest := emitBagAddGates termsOf θs gs1
      (rest.1, fun ξ => if ξ = θ then w0 else rest.2 ξ)

private theorem emitBagAddGates_spec {N M n : Nat} {S : Type*} [CommSemiring S]
    (termsOf : (Fin M → Fin n) → List (BDMonoWire N)) (L B : Nat) :
    ∀ (θs : List (Fin M → Fin n)) (gs : List (BDMonoGate N)),
      wfGateList gs →
      (∀ θ ∈ θs, ∀ w ∈ termsOf θ, w.valid gs.length = true) →
      (∀ θ ∈ θs, (termsOf θ).length = L) →
      (∀ θ ∈ θs, ∀ w ∈ termsOf θ, w.prodDepth (gateProdDepths gs []) ≤ B) →
      let res := emitBagAddGates termsOf θs gs
      IsGatePrefix gs res.1 ∧
      wfGateList res.1 ∧
      (gatesAreSkew gs [] = true → gatesAreSkew res.1 [] = true) ∧
      (res.1.filter BDMonoGate.isMul).length = (gs.filter BDMonoGate.isMul).length ∧
      res.1.length = gs.length + θs.length ∧
      (res.1.map BDMonoGate.fanIn).sum = (gs.map BDMonoGate.fanIn).sum + θs.length * L ∧
      (∀ ξ, (res.2 ξ).valid res.1.length = true) ∧
      (∀ ξ, (res.2 ξ).prodDepth (gateProdDepths res.1 []) ≤ B) ∧
      ∀ (x : Fin N → S) (ξ : Fin M → Fin n), ξ ∈ θs →
        (res.2 ξ).eval x (evalBDMonoGates x res.1 []) =
          ((termsOf ξ).map fun w => w.eval x (evalBDMonoGates x gs [])).sum
  | [], gs, hwf, _, _, _ =>
      ⟨IsGatePrefix.refl gs, hwf, fun hsk => hsk, rfl,
       by simp [emitBagAddGates], by simp [emitBagAddGates], fun _ => rfl,
       fun _ => Nat.zero_le _, fun _ _ h => nomatch h⟩
  | θ :: θs, gs, hwf, hval_in, hlen_in, hpd_in => by
      let g : BDMonoGate N := .add ((termsOf θ).map fun w => (1, w))
      let gs1 := gs ++ [g]
      let w0 : BDMonoWire N := .gate gs.length
      have hp01 : IsGatePrefix gs gs1 := IsGatePrefix.snoc gs g
      have hg_val : g.valid gs.length = true := by
        simp only [g, BDMonoGate.valid, List.all_map, List.all_eq_true, Function.comp_def]
        exact hval_in θ List.mem_cons_self
      have hwf1 : wfGateList gs1 := wfGateList_snoc hwf hg_val
      have hval1 : ∀ θ' ∈ θs, ∀ w ∈ termsOf θ', w.valid gs1.length = true :=
        fun θ' hθ' w hw => hp01.wire_valid (hval_in θ' (List.mem_cons_of_mem θ hθ') w hw)
      have hlen1 : ∀ θ' ∈ θs, (termsOf θ').length = L :=
        fun θ' hθ' => hlen_in θ' (List.mem_cons_of_mem θ hθ')
      have hpd1 : ∀ θ' ∈ θs, ∀ w ∈ termsOf θ', w.prodDepth (gateProdDepths gs1 []) ≤ B := by
        intro θ' hθ' w hw
        rw [hp01.wire_prodDepth (hval_in θ' (List.mem_cons_of_mem θ hθ') w hw)]
        exact hpd_in θ' (List.mem_cons_of_mem θ hθ') w hw
      obtain ⟨hp1f, hwff, hskf, hmulf, hlenf, hfanf, hvalf, hpdf, hevf⟩ :=
        emitBagAddGates_spec (S := S) termsOf L B θs gs1 hwf1 hval1 hlen1 hpd1
      have hw0_v1 : w0.valid gs1.length = true := by
        dsimp only [w0, gs1, BDMonoWire.valid]
        rw [List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _)
      have hw0_pd1 : w0.prodDepth (gateProdDepths gs1 []) ≤ B := by
        dsimp only [w0, gs1]
        rw [bdWire_prodDepth_snoc_new]
        dsimp only [g, BDMonoGate.prodDepth]
        rw [List.map_map]
        exact foldr_max_le_of_forall _ _ B (hpd_in θ List.mem_cons_self)
      refine ⟨hp01.trans hp1f, hwff, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hsk0
        refine hskf ?_
        dsimp only [gs1]
        rw [gatesAreSkew_snoc, hsk0, Bool.true_and]; rfl
      · dsimp only [emitBagAddGates]
        rw [hmulf]
        dsimp only [gs1]
        rw [List.filter_append]
        have hf : [g].filter BDMonoGate.isMul = [] := rfl
        rw [hf, List.append_nil]
      · dsimp only [emitBagAddGates]
        rw [hlenf]
        dsimp only [gs1]
        rw [List.length_append, List.length_singleton, List.length_cons]
        omega
      · dsimp only [emitBagAddGates]
        rw [hfanf]
        dsimp only [gs1]
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hfg : g.fanIn = L := by
          dsimp only [g, BDMonoGate.fanIn]
          rw [List.length_map, hlen_in θ List.mem_cons_self]
        rw [hfg, List.length_cons]
        ring
      · intro ξ
        dsimp only [emitBagAddGates]
        by_cases hξ : ξ = θ
        · rw [ite_eq_left hξ]; exact hp1f.wire_valid hw0_v1
        · rw [ite_eq_right hξ]; exact hvalf ξ
      · intro ξ
        dsimp only [emitBagAddGates]
        by_cases hξ : ξ = θ
        · rw [ite_eq_left hξ, hp1f.wire_prodDepth hw0_v1]; exact hw0_pd1
        · rw [ite_eq_right hξ]; exact hpdf ξ
      · intro x ξ hmem
        dsimp only [emitBagAddGates]
        by_cases hξ : ξ = θ
        · subst hξ
          rw [ite_eq_left rfl, hp1f.wire_eval x hw0_v1]
          dsimp only [w0, gs1]
          rw [bdWire_eval_snoc_new]
          dsimp only [g, BDMonoGate.eval]
          rw [List.map_map]
          refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
          dsimp only [Function.comp_def]
          rw [Nat.cast_one, one_mul]
        · rw [ite_eq_right hξ]
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd rfl hξ
          · rw [hevf x ξ htl]
            refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
            exact hp01.wire_eval x (hval_in ξ (List.mem_cons_of_mem θ htl) w hw)


private theorem numNodes_pos {α : Type} (T : RootedBagTree α) : 1 ≤ T.numNodes := by
  cases T
  simp [RootedBagTree.numNodes]

private theorem list_sum_mul_const {R : Type*} [CommSemiring R] {α : Type*}
    (l : List α) (f : α → R) (c : R) :
    (l.map f).sum * c = (l.map fun a => f a * c).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => rw [List.map_cons, List.sum_cons, add_mul, ih, List.map_cons, List.sum_cons]

mutual
  private def compileNodeDP (H : PatternGraph) {n : Nat} (hn : 0 < n)
      (edgeWire : Fin H.edges.length → (Fin H.numV → Fin n) → BDMonoWire (lhomNumVars H n)) :
      RootedBagTree (Fin H.numV) → Finset (Fin H.edges.length) → Finset (Fin H.numV) →
        List (BDMonoGate (lhomNumVars H n)) →
          List (BDMonoGate (lhomNumVars H n)) ×
            ((Fin H.numV → Fin n) → BDMonoWire (lhomNumVars H n))
    | .node b cs, avail, P, gs =>
        let here := avail.filter fun e => decide (edgeCoreEndpts H e ⊆ b)
        let rem := avail \ here
        let chRes := compileChildrenDP H hn edgeWire cs rem b gs
        let hereList := edgeFinsetToList H here
        let factorsOf (φ : Fin H.numV → Fin n) : List (BDMonoWire (lhomNumVars H n)) :=
          (chRes.2.map fun f => f φ) ++ (hereList.map fun e => edgeWire e φ)
        let mulRes := emitBagMulGates factorsOf (bagColorings hn b) chRes.1
        let termsOf (θ : Fin H.numV → Fin n) : List (BDMonoWire (lhomNumVars H n)) :=
          (bagColorings hn (b \ P)).map fun α => mulRes.2 (mergeColoring (b ∩ P) θ α)
        let addRes := emitBagAddGates termsOf (bagColorings hn (b ∩ P)) mulRes.1
        (addRes.1, fun θ => addRes.2 (restrictColoring hn (b ∩ P) θ))

  private def compileChildrenDP (H : PatternGraph) {n : Nat} (hn : 0 < n)
      (edgeWire : Fin H.edges.length → (Fin H.numV → Fin n) → BDMonoWire (lhomNumVars H n)) :
      List (RootedBagTree (Fin H.numV)) → Finset (Fin H.edges.length) → Finset (Fin H.numV) →
        List (BDMonoGate (lhomNumVars H n)) →
          List (BDMonoGate (lhomNumVars H n)) ×
            List ((Fin H.numV → Fin n) → BDMonoWire (lhomNumVars H n))
    | [], _, _, gs => (gs, [])
    | c :: cs, rem, b, gs =>
        let c_avail := rem.filter fun e => coversBagSet (edgeCoreEndpts H e) c
        let cRes := compileNodeDP H hn edgeWire c c_avail b gs
        let csRes := compileChildrenDP H hn edgeWire cs (rem \ c_avail) b cRes.1
        (csRes.1, cRes.2 :: csRes.2)
end

private theorem compileChildrenDP_length (H : PatternGraph) {n : Nat} (hn : 0 < n)
    (edgeWire : Fin H.edges.length → (Fin H.numV → Fin n) → BDMonoWire (lhomNumVars H n)) :
    ∀ (cs : List (RootedBagTree (Fin H.numV))) (rem : Finset (Fin H.edges.length))
      (b : Finset (Fin H.numV)) (gs : List (BDMonoGate (lhomNumVars H n))),
      (compileChildrenDP H hn edgeWire cs rem b gs).2.length = cs.length
  | [], _, _, _ => rfl
  | c :: cs, rem, b, gs => by
      dsimp only [compileChildrenDP, List.length_cons]
      rw [compileChildrenDP_length H hn edgeWire cs _ b _]

mutual
  private theorem compileNodeDP_spec (H : PatternGraph) {n w : Nat} (hn : 0 < n)
      {S : Type*} [CommSemiring S]
      (gs₀ : List (BDMonoGate (lhomNumVars H n)))
      (edgeWire : Fin H.edges.length → (Fin H.numV → Fin n) → BDMonoWire (lhomNumVars H n))
      (hew_val : ∀ e φ, (edgeWire e φ).valid gs₀.length = true)
      (hew_pd : ∀ e φ, (edgeWire e φ).prodDepth (gateProdDepths gs₀ []) = 0)
      (hew_ev : ∀ (x : Fin (lhomNumVars H n) → S) e φ,
        (edgeWire e φ).eval x (evalBDMonoGates x gs₀ []) =
          (edgeLinearForm H hn 1 e φ).eval x) :
      ∀ (T : RootedBagTree (Fin H.numV)) (avail : Finset (Fin H.edges.length))
        (P : Finset (Fin H.numV)) (gs : List (BDMonoGate (lhomNumVars H n))),
        IsGatePrefix gs₀ gs →
        wfGateList gs →
        (∀ e ∈ avail, coversBagSet (edgeCoreEndpts H e) T = true) →
        (∀ v : Fin H.numV, T.IsConnectedFor v) →
        (∀ v ∈ T.cone, v ∈ P → v ∈ T.rootBag) →
        T.maxBagSize ≤ w →
        let res := compileNodeDP H hn edgeWire T avail P gs
        IsGatePrefix gs res.1 ∧
        wfGateList res.1 ∧
        (T.IsPath → gatesAreSkew gs [] = true → gatesAreSkew res.1 [] = true) ∧
        (res.1.filter BDMonoGate.isMul).length ≤
          (gs.filter BDMonoGate.isMul).length + T.numNodes * n ^ w ∧
        res.1.length ≤ gs.length + 2 * T.numNodes * n ^ w ∧
        (res.1.map BDMonoGate.fanIn).sum ≤
          (gs.map BDMonoGate.fanIn).sum + (2 * T.numNodes - 1 + avail.card) * n ^ w ∧
        (∀ θ, (res.2 θ).valid res.1.length = true) ∧
        (∀ θ, (res.2 θ).prodDepth (gateProdDepths res.1 []) ≤ T.height) ∧
        ∀ (x : Fin (lhomNumVars H n) → S) (θ : Fin H.numV → Fin n),
          (res.2 θ).eval x (evalBDMonoGates x res.1 []) =
            ((bagColorings hn (T.cone \ P)).map fun ψ =>
              ∏ e ∈ avail, (edgeLinearForm H hn 1 e (mergeColoring P θ ψ)).eval x).sum
    | .node b cs, avail, P, gs, hpre0, hwf, hcov, hconn, hP, hbag => by
        let here := avail.filter fun e => decide (edgeCoreEndpts H e ⊆ b)
        let rem := avail \ here
        have hbag_b : b.card ≤ w := Nat.le_trans (Nat.le_max_left _ _) hbag
        have hbag_cs : RootedBagTree.listMaxBagSize cs ≤ w :=
          Nat.le_trans (Nat.le_max_right _ _) hbag
        have hcov_cs : ∀ e ∈ rem, listCoversBagSet (edgeCoreEndpts H e) cs = true := by
          intro e he
          obtain ⟨he_av, he_nh⟩ := Finset.mem_sdiff.mp he
          have hcb := hcov e he_av
          dsimp only [coversBagSet] at hcb
          rcases Bool.or_eq_true_iff.mp hcb with hb_t | hcs_t
          · exact absurd (Finset.mem_filter.mpr ⟨he_av, hb_t⟩) he_nh
          · exact hcs_t
        have hconn_cs : ∀ v : Fin H.numV, RootedBagTree.ListIsConnectedFor v cs :=
          fun v => (hconn v).1
        have hroot_cs : ∀ c ∈ cs, ∀ v : Fin H.numV, v ∈ b → v ∈ c.cone → v ∈ c.rootBag :=
          fun c hc v hvb hvc => (hconn v).2.1 c hc hvb hvc
        have hdisj_cs : ∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length),
            i ≠ j → ∀ v, v ∈ (cs[i]'hi).cone → v ∈ (cs[j]'hj).cone → v ∈ b :=
          fun i j hi hj hij v => (hconn v).2.2 i j hi hj hij
        obtain ⟨hp_ch, hwf_ch, hsk_ch, hmul_ch, hlen_ch, hfan_ch, hval_ch, hpd_ch, hev_ch⟩ :=
          compileChildrenDP_spec (S := S) H (w := w) hn gs₀ edgeWire hew_val hew_pd hew_ev
            cs rem b gs hpre0 hwf hcov_cs hconn_cs hroot_cs hdisj_cs hbag_cs
        let chRes := compileChildrenDP H hn edgeWire cs rem b gs
        have hpre0_ch : IsGatePrefix gs₀ chRes.1 := hpre0.trans hp_ch
        let hereList := edgeFinsetToList H here
        let factorsOf (φ : Fin H.numV → Fin n) : List (BDMonoWire (lhomNumVars H n)) :=
          (chRes.2.map fun f => f φ) ++ (hereList.map fun e => edgeWire e φ)
        have hfac_val : ∀ φ ∈ bagColorings hn b, ∀ w' ∈ factorsOf φ,
            w'.valid chRes.1.length = true := by
          intro φ _ w' hw'
          rcases List.mem_append.mp hw' with h1 | h2
          · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h1
            exact hval_ch f hf φ
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h2
            exact hpre0_ch.wire_valid (hew_val e φ)
        have hfac_len : ∀ φ ∈ bagColorings hn b,
            (factorsOf φ).length = cs.length + here.card := by
          intro φ _
          dsimp only [factorsOf, hereList]
          rw [List.length_append, List.length_map, List.length_map,
            compileChildrenDP_length H hn edgeWire cs rem b gs, edgeFinsetToList_length]
        have hfac_pd : ∀ φ ∈ bagColorings hn b, ∀ w' ∈ factorsOf φ,
            w'.prodDepth (gateProdDepths chRes.1 []) ≤ RootedBagTree.listMaxHeight cs := by
          intro φ _ w' hw'
          rcases List.mem_append.mp hw' with h1 | h2
          · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h1
            exact hpd_ch f hf φ
          · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h2
            rw [hpre0_ch.wire_prodDepth (hew_val e φ), hew_pd e φ]
            exact Nat.zero_le _
        obtain ⟨hp_mul, hwf_mul, hsk_mul, hmul_mul, hlen_mul, hfan_mul,
            hval_mul, hpd_mul, hev_mul⟩ :=
          emitBagMulGates_spec (S := S) factorsOf (cs.length + here.card)
            (RootedBagTree.listMaxHeight cs) (bagColorings hn b) chRes.1
            hwf_ch hfac_val hfac_len hfac_pd
        let mulRes := emitBagMulGates factorsOf (bagColorings hn b) chRes.1
        let termsOf (θ : Fin H.numV → Fin n) : List (BDMonoWire (lhomNumVars H n)) :=
          (bagColorings hn (b \ P)).map fun α => mulRes.2 (mergeColoring (b ∩ P) θ α)
        have htm_val : ∀ θ ∈ bagColorings hn (b ∩ P), ∀ w' ∈ termsOf θ,
            w'.valid mulRes.1.length = true := by
          intro θ _ w' hw'
          obtain ⟨α, _, rfl⟩ := List.mem_map.mp hw'
          exact hval_mul _
        have htm_len : ∀ θ ∈ bagColorings hn (b ∩ P),
            (termsOf θ).length = n ^ (b \ P).card := by
          intro θ _
          dsimp only [termsOf]
          rw [List.length_map, bagColorings_length hn]
        have htm_pd : ∀ θ ∈ bagColorings hn (b ∩ P), ∀ w' ∈ termsOf θ,
            w'.prodDepth (gateProdDepths mulRes.1 []) ≤ 1 + RootedBagTree.listMaxHeight cs := by
          intro θ _ w' hw'
          obtain ⟨α, _, rfl⟩ := List.mem_map.mp hw'
          exact hpd_mul _
        obtain ⟨hp_add, hwf_add, hsk_add, hmul_add, hlen_add, hfan_add,
            hval_add, hpd_add, hev_add⟩ :=
          emitBagAddGates_spec (S := S) termsOf (n ^ (b \ P).card)
            (1 + RootedBagTree.listMaxHeight cs) (bagColorings hn (b ∩ P)) mulRes.1
            hwf_mul htm_val htm_len htm_pd
        let addRes := emitBagAddGates termsOf (bagColorings hn (b ∩ P)) mulRes.1
        have hpow_b : n ^ b.card ≤ n ^ w := Nat.pow_le_pow_right hn hbag_b
        have hpow_bP : n ^ (b ∩ P).card ≤ n ^ w :=
          Nat.pow_le_pow_right hn (Nat.le_trans (Finset.card_le_card Finset.inter_subset_left) hbag_b)
        have hb_split_card : (b ∩ P).card + (b \ P).card = b.card :=
          Finset.card_inter_add_card_sdiff b P
        have havail_card : here.card + rem.card = avail.card := by
          dsimp only [rem]
          rw [Nat.add_comm]
          exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        refine ⟨(hp_ch.trans hp_mul).trans hp_add, hwf_add, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro ⟨hcs_le1, hcs_path⟩ hsk0
          refine hsk_add (hsk_mul (fun φ _ => ?_) (hsk_ch hcs_path hsk0))
          dsimp only [factorsOf]
          rw [List.filter_append, List.length_append]
          have hright0 : ((hereList.map fun e => edgeWire e φ).filter fun w' =>
              decide (0 < w'.prodDepth (gateProdDepths chRes.1 []))) = [] := by
            refine List.filter_eq_nil_iff.mpr fun w' hw' => ?_
            obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw'
            rw [hpre0_ch.wire_prodDepth (hew_val e φ), hew_pd e φ]
            decide
          rw [hright0, List.length_nil, Nat.add_zero]
          exact Nat.le_trans (List.length_filter_le _ _)
            (by rw [List.length_map, compileChildrenDP_length H hn edgeWire cs rem b gs]; exact hcs_le1)
        · change (addRes.1.filter BDMonoGate.isMul).length ≤ _
          rw [hmul_add, hmul_mul, bagColorings_length hn b]
          dsimp only [chRes, RootedBagTree.numNodes] at hmul_ch ⊢
          nlinarith
        · change addRes.1.length ≤ _
          rw [hlen_add, hlen_mul, bagColorings_length hn b, bagColorings_length hn (b ∩ P)]
          dsimp only [chRes, RootedBagTree.numNodes] at hlen_ch ⊢
          nlinarith
        · change (addRes.1.map BDMonoGate.fanIn).sum ≤ _
          rw [hfan_add, hfan_mul, bagColorings_length hn b, bagColorings_length hn (b ∩ P),
            ← Nat.pow_add, hb_split_card]
          have h1 : n ^ b.card * (cs.length + here.card) + n ^ b.card ≤
              cs.length * n ^ w + (1 + here.card) * n ^ w := by
            calc n ^ b.card * (cs.length + here.card) + n ^ b.card
                = (cs.length + (1 + here.card)) * n ^ b.card := by ring
              _ ≤ (cs.length + (1 + here.card)) * n ^ w := Nat.mul_le_mul_left _ hpow_b
              _ = cs.length * n ^ w + (1 + here.card) * n ^ w := by ring
          have hnn : 1 ≤ 1 + RootedBagTree.listNumNodes cs := by omega
          dsimp only [RootedBagTree.numNodes]
          calc (chRes.1.map BDMonoGate.fanIn).sum +
                n ^ b.card * (cs.length + here.card) + n ^ b.card
              ≤ ((chRes.1.map BDMonoGate.fanIn).sum + cs.length * n ^ w) +
                  (1 + here.card) * n ^ w := by omega
            _ ≤ ((gs.map BDMonoGate.fanIn).sum +
                  (2 * RootedBagTree.listNumNodes cs + rem.card) * n ^ w) +
                  (1 + here.card) * n ^ w := Nat.add_le_add_right hfan_ch _
            _ = (gs.map BDMonoGate.fanIn).sum +
                  (2 * (1 + RootedBagTree.listNumNodes cs) - 1 + (here.card + rem.card)) * n ^ w := by
                have h2 : 2 * RootedBagTree.listNumNodes cs + rem.card + (1 + here.card) =
                    2 * (1 + RootedBagTree.listNumNodes cs) - 1 + (here.card + rem.card) := by omega
                rw [Nat.add_assoc, ← Nat.add_mul, h2]
            _ = (gs.map BDMonoGate.fanIn).sum +
                  (2 * (1 + RootedBagTree.listNumNodes cs) - 1 + avail.card) * n ^ w := by
                rw [havail_card]
        · intro θ; exact hval_add _
        · intro θ; exact hpd_add _
        · intro x θ
          let θ' := restrictColoring hn (b ∩ P) θ
          have hθ'_mem : θ' ∈ bagColorings hn (b ∩ P) :=
            restrictColoring_mem_bagColorings hn (b ∩ P) θ
          change (addRes.2 θ').eval x (evalBDMonoGates x addRes.1 []) = _
          rw [hev_add x θ' hθ'_mem]
          dsimp only [termsOf]
          rw [List.map_map]
          have hcone_split : (RootedBagTree.node b cs).cone \ P =
              (b \ P) ∪ ((RootedBagTree.listCone cs) \ b) := by
            ext v
            simp only [RootedBagTree.cone, Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hvb | hvcs, hnvP⟩
              · exact Or.inl ⟨hvb, hnvP⟩
              · by_cases hvb : v ∈ b
                · exact Or.inl ⟨hvb, hnvP⟩
                · exact Or.inr ⟨hvcs, hvb⟩
            · rintro (⟨hvb, hnvP⟩ | ⟨hvcs, hnvb⟩)
              · exact ⟨Or.inl hvb, hnvP⟩
              · refine ⟨Or.inr hvcs, fun hvP => hnvb ?_⟩
                exact hP v (Finset.mem_union_right _ hvcs) hvP
          have hcone_disj : Disjoint (b \ P) ((RootedBagTree.listCone cs) \ b) := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
          rw [hcone_split, sum_bagColorings_union_disjoint hn hcone_disj]
          refine congrArg List.sum (List.map_congr_left fun α hα => ?_)
          dsimp only [Function.comp_def]
          let φ := mergeColoring (b ∩ P) θ' α
          have hφ_mem : φ ∈ bagColorings hn b := by
            rw [(bagColorings_nodup_and_mem hn b).2]
            intro u hub
            have hu1 : u ∉ b ∩ P := fun h => hub (Finset.inter_subset_left h)
            have hu2 : u ∉ b \ P := fun h => hub (Finset.sdiff_subset h)
            dsimp only [φ, mergeColoring]
            rw [ite_eq_right hu1]
            exact ((bagColorings_nodup_and_mem hn (b \ P)).2 α).mp hα u hu2
          change (mulRes.2 φ).eval x (evalBDMonoGates x mulRes.1 []) = _
          rw [hev_mul x φ hφ_mem]
          dsimp only [factorsOf]
          rw [List.map_append, List.prod_append, List.map_map, List.map_map]
          have hch_prod : (chRes.2.map ((fun w' => w'.eval x (evalBDMonoGates x chRes.1 [])) ∘
                fun f => f φ)).prod =
              ((bagColorings hn ((RootedBagTree.listCone cs) \ b)).map fun γ =>
                ∏ e ∈ rem, (edgeLinearForm H hn 1 e (mergeColoring b φ γ)).eval x).sum :=
            hev_ch x φ
          have hhere_prod : (hereList.map ((fun w' => w'.eval x (evalBDMonoGates x chRes.1 [])) ∘
                fun e => edgeWire e φ)).prod =
              ∏ e ∈ here, (edgeLinearForm H hn 1 e φ).eval x := by
            have hmap_eq : hereList.map ((fun w' => w'.eval x (evalBDMonoGates x chRes.1 [])) ∘
                  fun e => edgeWire e φ) =
                hereList.map (fun e => (edgeLinearForm H hn 1 e φ).eval x) :=
              List.map_congr_left fun e _ => by
                dsimp only [Function.comp_def]
                rw [hpre0_ch.wire_eval x (hew_val e φ), hew_ev x e φ]
            rw [hmap_eq]
            exact prod_edgeFinsetToList H here _
          rw [hch_prod, hhere_prod, list_sum_mul_const]
          refine congrArg List.sum (List.map_congr_left fun γ _ => ?_)
          have hhere_congr : (∏ e ∈ here, (edgeLinearForm H hn 1 e φ).eval x) =
              ∏ e ∈ here, (edgeLinearForm H hn 1 e (mergeColoring b φ γ)).eval x := by
            refine Finset.prod_congr rfl fun e he => ?_
            have hsub_b : edgeCoreEndpts H e ⊆ b := of_decide_eq_true (Finset.mem_filter.mp he).2
            refine congrArg (fun L => L.eval x) (edgeLinearForm_congr hn 1 e fun u hu => ?_)
            dsimp only [mergeColoring]
            rw [ite_eq_left (hsub_b hu)]
          rw [hhere_congr]
          have hpart_disj : Disjoint rem here := Finset.sdiff_disjoint
          have hpart_union : rem ∪ here = avail := Finset.sdiff_union_of_subset (Finset.filter_subset _ _)
          rw [← Finset.prod_union hpart_disj, hpart_union]
          refine Finset.prod_congr rfl fun e he => ?_
          have he_cone : edgeCoreEndpts H e ⊆ (RootedBagTree.node b cs).cone :=
            coversBagSet_subset_cone (hcov e he)
          refine congrArg (fun L => L.eval x) (edgeLinearForm_congr hn 1 e fun u hu => ?_)
          have hu_cone : u ∈ (RootedBagTree.node b cs).cone := he_cone hu
          dsimp only [mergeColoring, φ, θ', restrictColoring]
          by_cases huP : u ∈ P
          · have hub : u ∈ b := hP u hu_cone huP
            have hubP : u ∈ b ∩ P := Finset.mem_inter.mpr ⟨hub, huP⟩
            simp [hub, huP, hubP]
          · by_cases hub : u ∈ b
            · have hnubP : u ∉ b ∩ P := fun h => huP (Finset.mem_inter.mp h).2
              have hub_s : u ∈ b \ P := Finset.mem_sdiff.mpr ⟨hub, huP⟩
              simp [hub, huP, hnubP, hub_s]
            · have hnub_s : u ∉ b \ P := fun h => hub (Finset.mem_sdiff.mp h).1
              simp [hub, huP, hnub_s]

  private theorem compileChildrenDP_spec (H : PatternGraph) {n w : Nat} (hn : 0 < n)
      {S : Type*} [CommSemiring S]
      (gs₀ : List (BDMonoGate (lhomNumVars H n)))
      (edgeWire : Fin H.edges.length → (Fin H.numV → Fin n) → BDMonoWire (lhomNumVars H n))
      (hew_val : ∀ e φ, (edgeWire e φ).valid gs₀.length = true)
      (hew_pd : ∀ e φ, (edgeWire e φ).prodDepth (gateProdDepths gs₀ []) = 0)
      (hew_ev : ∀ (x : Fin (lhomNumVars H n) → S) e φ,
        (edgeWire e φ).eval x (evalBDMonoGates x gs₀ []) =
          (edgeLinearForm H hn 1 e φ).eval x) :
      ∀ (cs : List (RootedBagTree (Fin H.numV))) (rem : Finset (Fin H.edges.length))
        (b : Finset (Fin H.numV)) (gs : List (BDMonoGate (lhomNumVars H n))),
        IsGatePrefix gs₀ gs →
        wfGateList gs →
        (∀ e ∈ rem, listCoversBagSet (edgeCoreEndpts H e) cs = true) →
        (∀ v : Fin H.numV, RootedBagTree.ListIsConnectedFor v cs) →
        (∀ c ∈ cs, ∀ v : Fin H.numV, v ∈ b → v ∈ c.cone → v ∈ c.rootBag) →
        (∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length),
          i ≠ j → ∀ v, v ∈ (cs[i]'hi).cone → v ∈ (cs[j]'hj).cone → v ∈ b) →
        RootedBagTree.listMaxBagSize cs ≤ w →
        let res := compileChildrenDP H hn edgeWire cs rem b gs
        IsGatePrefix gs res.1 ∧
        wfGateList res.1 ∧
        (RootedBagTree.ListIsPath cs → gatesAreSkew gs [] = true → gatesAreSkew res.1 [] = true) ∧
        (res.1.filter BDMonoGate.isMul).length ≤
          (gs.filter BDMonoGate.isMul).length + RootedBagTree.listNumNodes cs * n ^ w ∧
        res.1.length ≤ gs.length + 2 * RootedBagTree.listNumNodes cs * n ^ w ∧
        (res.1.map BDMonoGate.fanIn).sum + cs.length * n ^ w ≤
          (gs.map BDMonoGate.fanIn).sum + (2 * RootedBagTree.listNumNodes cs + rem.card) * n ^ w ∧
        (∀ f ∈ res.2, ∀ φ, (f φ).valid res.1.length = true) ∧
        (∀ f ∈ res.2, ∀ φ, (f φ).prodDepth (gateProdDepths res.1 []) ≤
          RootedBagTree.listMaxHeight cs) ∧
        ∀ (x : Fin (lhomNumVars H n) → S) (φ : Fin H.numV → Fin n),
          ((res.2.map fun f => (f φ).eval x (evalBDMonoGates x res.1 [])).prod) =
            ((bagColorings hn ((RootedBagTree.listCone cs) \ b)).map fun γ =>
              ∏ e ∈ rem, (edgeLinearForm H hn 1 e (mergeColoring b φ γ)).eval x).sum
    | [], rem, b, gs, _, hwf, hcov_cs, _, _, _, _ => by
        have hrem_emp : rem = ∅ := by
          ext e
          simp only [Finset.notMem_empty, iff_false]
          intro he
          have := hcov_cs e he
          nomatch this
        refine ⟨IsGatePrefix.refl gs, hwf, fun _ hsk => hsk,
          by simp [compileChildrenDP, RootedBagTree.listNumNodes],
          by simp [compileChildrenDP, RootedBagTree.listNumNodes],
          by simp [compileChildrenDP, RootedBagTree.listNumNodes],
          (fun _ h => nomatch h),
          (fun _ h => nomatch h), ?_⟩
        intro x φ
        subst hrem_emp
        dsimp only [compileChildrenDP, RootedBagTree.listCone]
        have hemp : (∅ : Finset (Fin H.numV)) \ b = ∅ := by simp
        rw [hemp]
        have hlen1 : (bagColorings hn (∅ : Finset (Fin H.numV))).length = 1 := by
          rw [bagColorings_length hn]; simp
        cases hbc : bagColorings hn (∅ : Finset (Fin H.numV)) with
        | nil => rw [hbc] at hlen1; simp at hlen1
        | cons ψ₀ tl =>
            rw [hbc] at hlen1
            have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
            subst htl
            simp
    | c :: cs, rem, b, gs, hpre0, hwf, hcov_cs, hconn_cs, hroot_cs, hdisj_cs, hbag_cs => by
        let c_avail := rem.filter fun e => coversBagSet (edgeCoreEndpts H e) c
        let rest_avail := rem \ c_avail
        have hc_cov : ∀ e ∈ c_avail, coversBagSet (edgeCoreEndpts H e) c = true :=
          fun _ he => (Finset.mem_filter.mp he).2
        have hrest_cov : ∀ e ∈ rest_avail, listCoversBagSet (edgeCoreEndpts H e) cs = true := by
          intro e he
          obtain ⟨he_r, he_nc⟩ := Finset.mem_sdiff.mp he
          have hcb := hcov_cs e he_r
          dsimp only [listCoversBagSet] at hcb
          rcases Bool.or_eq_true_iff.mp hcb with hc_t | hcs_t
          · exact absurd (Finset.mem_filter.mpr ⟨he_r, hc_t⟩) he_nc
          · exact hcs_t
        have hc_conn : ∀ v : Fin H.numV, c.IsConnectedFor v := fun v => (hconn_cs v).1
        have hcs_conn : ∀ v : Fin H.numV, RootedBagTree.ListIsConnectedFor v cs :=
          fun v => (hconn_cs v).2
        have hc_P : ∀ v ∈ c.cone, v ∈ b → v ∈ c.rootBag :=
          fun v hvc hvb => hroot_cs c List.mem_cons_self v hvb hvc
        have hc_bag : c.maxBagSize ≤ w := Nat.le_trans (Nat.le_max_left _ _) hbag_cs
        have hcs_bag : RootedBagTree.listMaxBagSize cs ≤ w :=
          Nat.le_trans (Nat.le_max_right _ _) hbag_cs
        obtain ⟨hp1, hwf1, hsk1, hmul1, hlen1, hfan1, hval1, hpd1, hev1⟩ :=
          compileNodeDP_spec (S := S) H (w := w) hn gs₀ edgeWire hew_val hew_pd hew_ev
            c c_avail b gs hpre0 hwf hc_cov hc_conn hc_P hc_bag
        let cRes := compileNodeDP H hn edgeWire c c_avail b gs
        have hroot_rest : ∀ c' ∈ cs, ∀ v : Fin H.numV, v ∈ b → v ∈ c'.cone → v ∈ c'.rootBag :=
          fun c' hc' => hroot_cs c' (List.mem_cons_of_mem c hc')
        have hdisj_rest : ∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length),
            i ≠ j → ∀ v, v ∈ (cs[i]'hi).cone → v ∈ (cs[j]'hj).cone → v ∈ b :=
          fun i j hi hj hij v hvi hvj =>
            hdisj_cs (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
              (fun h => hij (Nat.succ.inj h)) v hvi hvj
        obtain ⟨hp2, hwf2, hsk2, hmul2, hlen2, hfan2, hval2, hpd2, hev2⟩ :=
          compileChildrenDP_spec (S := S) H (w := w) hn gs₀ edgeWire hew_val hew_pd hew_ev
            cs rest_avail b cRes.1 (hpre0.trans hp1) hwf1 hrest_cov hcs_conn
            hroot_rest hdisj_rest hcs_bag
        let csRes := compileChildrenDP H hn edgeWire cs rest_avail b cRes.1
        have hrem_card : c_avail.card + rest_avail.card = rem.card := by
          dsimp only [rest_avail]
          rw [Nat.add_comm]
          exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hc_nn : 1 ≤ c.numNodes := numNodes_pos c
        refine ⟨hp1.trans hp2, hwf2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro ⟨hc_p, hcs_p⟩ hsk0
          exact hsk2 hcs_p (hsk1 hc_p hsk0)
        · dsimp only [compileChildrenDP, RootedBagTree.listNumNodes]
          calc (csRes.1.filter BDMonoGate.isMul).length
              ≤ (cRes.1.filter BDMonoGate.isMul).length +
                  RootedBagTree.listNumNodes cs * n ^ w := hmul2
            _ ≤ (gs.filter BDMonoGate.isMul).length + c.numNodes * n ^ w +
                  RootedBagTree.listNumNodes cs * n ^ w := Nat.add_le_add_right hmul1 _
            _ = (gs.filter BDMonoGate.isMul).length +
                  (c.numNodes + RootedBagTree.listNumNodes cs) * n ^ w := by ring
        · dsimp only [compileChildrenDP, RootedBagTree.listNumNodes]
          calc csRes.1.length
              ≤ cRes.1.length + 2 * RootedBagTree.listNumNodes cs * n ^ w := hlen2
            _ ≤ gs.length + 2 * c.numNodes * n ^ w +
                  2 * RootedBagTree.listNumNodes cs * n ^ w := Nat.add_le_add_right hlen1 _
            _ = gs.length + 2 * (c.numNodes + RootedBagTree.listNumNodes cs) * n ^ w := by ring
        · dsimp only [compileChildrenDP, RootedBagTree.listNumNodes, List.length_cons]
          calc (csRes.1.map BDMonoGate.fanIn).sum + (cs.length + 1) * n ^ w
              = ((csRes.1.map BDMonoGate.fanIn).sum + cs.length * n ^ w) + n ^ w := by ring
            _ ≤ ((cRes.1.map BDMonoGate.fanIn).sum +
                  (2 * RootedBagTree.listNumNodes cs + rest_avail.card) * n ^ w) + n ^ w :=
                Nat.add_le_add_right hfan2 _
            _ ≤ ((gs.map BDMonoGate.fanIn).sum + (2 * c.numNodes - 1 + c_avail.card) * n ^ w +
                  (2 * RootedBagTree.listNumNodes cs + rest_avail.card) * n ^ w) + n ^ w :=
                Nat.add_le_add_right (Nat.add_le_add_right hfan1 _) _
            _ = (gs.map BDMonoGate.fanIn).sum +
                  ((2 * c.numNodes - 1 + 1) + 2 * RootedBagTree.listNumNodes cs +
                    (c_avail.card + rest_avail.card)) * n ^ w := by ring
            _ = (gs.map BDMonoGate.fanIn).sum +
                  (2 * (c.numNodes + RootedBagTree.listNumNodes cs) + rem.card) * n ^ w := by
                have h2c : 2 * c.numNodes - 1 + 1 = 2 * c.numNodes := by omega
                rw [h2c, hrem_card]; ring
        · intro f hf φ
          rcases List.mem_cons.mp hf with rfl | htl
          · exact hp2.wire_valid (hval1 φ)
          · exact hval2 f htl φ
        · intro f hf φ
          dsimp only [RootedBagTree.listMaxHeight]
          rcases List.mem_cons.mp hf with rfl | htl
          · change (cRes.2 φ).prodDepth (gateProdDepths csRes.1 []) ≤ _
            rw [hp2.wire_prodDepth (hval1 φ)]
            exact Nat.le_trans (hpd1 φ) (Nat.le_max_left _ _)
          · exact Nat.le_trans (hpd2 f htl φ) (Nat.le_max_right _ _)
        · intro x φ
          change (cRes.2 φ).eval x (evalBDMonoGates x csRes.1 []) *
              ((csRes.2.map fun f => (f φ).eval x (evalBDMonoGates x csRes.1 [])).prod) = _
          rw [hp2.wire_eval x (hval1 φ), hev1 x φ, hev2 x φ, list_sum_mul_list_sum]
          have hcone_eq : (RootedBagTree.listCone (c :: cs)) \ b =
              (c.cone \ b) ∪ ((RootedBagTree.listCone cs) \ b) := by
            dsimp only [RootedBagTree.listCone]
            exact Finset.union_sdiff_distrib _ _ _
          have hcone_disj : Disjoint (c.cone \ b) ((RootedBagTree.listCone cs) \ b) := by
            rw [Finset.disjoint_left]
            intro v hvc hvcs
            obtain ⟨hvc_in, hnvb⟩ := Finset.mem_sdiff.mp hvc
            obtain ⟨hvcs_in, _⟩ := Finset.mem_sdiff.mp hvcs
            obtain ⟨c', hc'_mem, hvc'⟩ := RootedBagTree.mem_listCone_iff.mp hvcs_in
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc'_mem
            exact hnvb (hdisj_cs 0 (k + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hk)
              (Nat.zero_ne_add_one k) v hvc_in hvc')
          rw [hcone_eq, sum_bagColorings_union_disjoint hn hcone_disj]
          refine congrArg List.sum (List.map_congr_left fun γ₁ _ => ?_)
          refine congrArg List.sum (List.map_congr_left fun γ₂ _ => ?_)
          have hpart_disj : Disjoint c_avail rest_avail := Finset.disjoint_sdiff
          have hpart_union : c_avail ∪ rest_avail = rem :=
            Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
          rw [← hpart_union, Finset.prod_union hpart_disj]
          refine congrArg₂ (· * ·) ?_ ?_
          · refine Finset.prod_congr rfl fun e he => ?_
            have he_c : edgeCoreEndpts H e ⊆ c.cone := coversBagSet_subset_cone (hc_cov e he)
            refine congrArg (fun L => L.eval x) (edgeLinearForm_congr hn 1 e fun u hu => ?_)
            have hu_c : u ∈ c.cone := he_c hu
            dsimp only [mergeColoring]
            by_cases hub : u ∈ b
            · simp [hub]
            · have hucb : u ∈ c.cone \ b := Finset.mem_sdiff.mpr ⟨hu_c, hub⟩
              simp [hub, hucb]
          · refine Finset.prod_congr rfl fun e he => ?_
            have he_cs : edgeCoreEndpts H e ⊆ RootedBagTree.listCone cs :=
              listCoversBagSet_subset_cone (hrest_cov e he)
            refine congrArg (fun L => L.eval x) (edgeLinearForm_congr hn 1 e fun u hu => ?_)
            have hu_cs : u ∈ RootedBagTree.listCone cs := he_cs hu
            dsimp only [mergeColoring]
            by_cases hub : u ∈ b
            · simp [hub]
            · have hucsb : u ∈ (RootedBagTree.listCone cs) \ b :=
                Finset.mem_sdiff.mpr ⟨hu_cs, hub⟩
              have hnucb : u ∉ c.cone \ b := Finset.disjoint_right.mp hcone_disj hucsb
              simp [hub, hnucb]
end

end TreeDPCompiler

/-- Explicit bottom-up `BDMonoCirc` dynamic-programming circuit for `ColSub_{H, n}` compiled from
any `T : RootedBagTree (Fin H.numV)` (BCC '25 Lemma 19). -/
def compileCoreTreeDecompCirc (H : PatternGraph) {n : Nat} (hn : 0 < n)
    (T : RootedBagTree (Fin H.numV)) : BDMonoCirc (lhomNumVars H n) :=
  let edgeTbl := emitEdgeTablesAux H hn (List.finRange H.edges.length) []
  let dpRes := compileNodeDP H hn edgeTbl.2 T Finset.univ ∅ edgeTbl.1
  let θ₀ : Fin H.numV → Fin n := fun _ => ⟨0, hn⟩
  let isoScale := n ^ (H.numV - (nonIsoVertSet H).card)
  let rootGate : BDMonoGate (lhomNumVars H n) := .add [(isoScale, dpRes.2 θ₀)]
  { gates := dpRes.1 ++ [rootGate]
    output := .gate dpRes.1.length }

/-- **BCC '25 Lemma 19 Bottom-Up DP Compiler over `IsValidCoreTreeDecomp`
(`bcc25_lemma19_coreTreeDecomp_ub`):**
given any core tree decomposition `T` of `H` (`IsValidCoreTreeDecomp H T`) of maximum bag size
`T.maxBagSize ≤ w` and `0 < n`, `C := compileCoreTreeDecompCirc H hn T` satisfies:
1. `C.WellFormed` and `C.prodDepth ≤ T.height`;
2. `T.IsPath → C.IsSkewProd`;
3. `C.mulGateCount ≤ T.numNodes * n ^ w`;
4. `C.gateCount ≤ (2 * T.numNodes + 1) * n ^ w + H.edges.length * n ^ 2`;
5. `C.totalSize ≤ (4 * T.numNodes + H.edges.length + 3) * n ^ w + 3 * H.edges.length * n ^ 2`
   (so `2 ≤ w → C.totalSize ≤ (4 * T.numNodes + 4 * H.edges.length + 3) * n ^ w`, with zero extra
   `T.height` factor!);
6. `∀ {S : Type*} [CommSemiring S] (x : Fin (lhomNumVars H n) → S), C.eval x = colSubEval H n x`. -/
theorem bcc25_lemma19_coreTreeDecomp_ub {S : Type*} [CommSemiring S]
    (H : PatternGraph) {n w : Nat} (hn : 0 < n)
    {T : RootedBagTree (Fin H.numV)} (hT : IsValidCoreTreeDecomp H T) (hbag : T.maxBagSize ≤ w) :
    let C := compileCoreTreeDecompCirc H hn T
    C.WellFormed ∧
    C.prodDepth ≤ T.height ∧
    (T.IsPath → C.IsSkewProd) ∧
    C.mulGateCount ≤ T.numNodes * n ^ w ∧
    C.gateCount ≤ (2 * T.numNodes + 1) * n ^ w + H.edges.length * n ^ 2 ∧
    C.totalSize ≤ (4 * T.numNodes + H.edges.length + 3) * n ^ w + 3 * H.edges.length * n ^ 2 ∧
    (2 ≤ w → C.totalSize ≤ (4 * T.numNodes + 4 * H.edges.length + 3) * n ^ w) ∧
    ∀ (x : Fin (lhomNumVars H n) → S), C.eval x = colSubEval H n x := by
  let edgeTbl := emitEdgeTablesAux H hn (List.finRange H.edges.length) []
  have hwf_nil : wfGateList ([] : List (BDMonoGate (lhomNumVars H n))) :=
    fun _ hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨_, hwf0, hsk0, hmul0, hlen0, hfan0, hval0, hpd0, _⟩ :=
    emitEdgeTablesAux_spec (S := Nat) H hn (List.finRange H.edges.length) [] hwf_nil rfl
  have hcov_all : ∀ e ∈ (Finset.univ : Finset (Fin H.edges.length)),
      coversBagSet (edgeCoreEndpts H e) T = true :=
    fun e _ => validCoreTreeDecomp_covers_edgeCoreEndpts hT e
  have hP_emp : ∀ v ∈ T.cone, v ∈ (∅ : Finset (Fin H.numV)) → v ∈ T.rootBag :=
    fun _ _ hv => nomatch hv
  obtain ⟨_, hwf1, hsk1, hmul1, hlen1, hfan1, hval1, hpd1, _⟩ :=
    compileNodeDP_spec (S := Nat) H (w := w) hn edgeTbl.1 edgeTbl.2 hval0 hpd0
      (fun x e φ => (emitEdgeTablesAux_spec (S := Nat) H hn (List.finRange H.edges.length) []
        hwf_nil rfl).2.2.2.2.2.2.2.2 x e φ (List.mem_finRange e))
      T Finset.univ ∅ edgeTbl.1 (IsGatePrefix.refl _) hwf0 hcov_all hT.2.2 hP_emp hbag
  let dpRes := compileNodeDP H hn edgeTbl.2 T Finset.univ ∅ edgeTbl.1
  let θ₀ : Fin H.numV → Fin n := fun _ => ⟨0, hn⟩
  let isoScale := n ^ (H.numV - (nonIsoVertSet H).card)
  let rootGate : BDMonoGate (lhomNumVars H n) := .add [(isoScale, dpRes.2 θ₀)]
  let C := compileCoreTreeDecompCirc H hn T
  have hrg_val : rootGate.valid dpRes.1.length = true := by
    dsimp only [rootGate, BDMonoGate.valid, List.all_cons, List.all_nil]
    rw [Bool.and_true]
    exact hval1 θ₀
  have hwfC : C.WellFormed := by
    refine ⟨?_, wfGateList_snoc hwf1 hrg_val⟩
    dsimp only [C, compileCoreTreeDecompCirc, BDMonoWire.valid]
    rw [List.length_append, List.length_singleton]
    exact decide_eq_true (Nat.lt_succ_self _)
  have hpdC : C.prodDepth ≤ T.height := by
    unfold BDMonoCirc.prodDepth
    dsimp only [C, compileCoreTreeDecompCirc]
    rw [bdWire_prodDepth_snoc_new]
    dsimp only [rootGate, BDMonoGate.prodDepth, List.map, List.foldr]
    rw [Nat.max_zero]
    exact hpd1 θ₀
  have hskC : T.IsPath → C.IsSkewProd := by
    intro hp
    unfold BDMonoCirc.IsSkewProd
    dsimp only [C, compileCoreTreeDecompCirc]
    rw [gatesAreSkew_snoc, hsk1 hp hsk0]; rfl
  have hmulC : C.mulGateCount ≤ T.numNodes * n ^ w := by
    unfold BDMonoCirc.mulGateCount
    dsimp only [C, compileCoreTreeDecompCirc]
    rw [List.filter_append]
    have hf : [rootGate].filter BDMonoGate.isMul = [] := rfl
    rw [hf, List.append_nil]
    have hm0 : (edgeTbl.1.filter BDMonoGate.isMul).length = 0 := hmul0
    calc (dpRes.1.filter BDMonoGate.isMul).length
        ≤ (edgeTbl.1.filter BDMonoGate.isMul).length + T.numNodes * n ^ w := hmul1
      _ = T.numNodes * n ^ w := by rw [hm0, Nat.zero_add]
  have hpow_pos : 1 ≤ n ^ w := Nat.one_le_pow w n hn
  have hnn_pos : 1 ≤ T.numNodes := numNodes_pos T
  have hgateC : C.gateCount ≤ (2 * T.numNodes + 1) * n ^ w + H.edges.length * n ^ 2 := by
    unfold BDMonoCirc.gateCount
    dsimp only [C, compileCoreTreeDecompCirc]
    rw [List.length_append, List.length_singleton]
    have hl0 : edgeTbl.1.length ≤ H.edges.length * n ^ 2 := by
      simpa [List.length_finRange] using hlen0
    calc dpRes.1.length + 1
        ≤ (edgeTbl.1.length + 2 * T.numNodes * n ^ w) + 1 := Nat.add_le_add_right hlen1 1
      _ ≤ (H.edges.length * n ^ 2 + 2 * T.numNodes * n ^ w) + n ^ w :=
          Nat.add_le_add (Nat.add_le_add_right hl0 _) hpow_pos
      _ = (2 * T.numNodes + 1) * n ^ w + H.edges.length * n ^ 2 := by ring
  have htotC : C.totalSize ≤
      (4 * T.numNodes + H.edges.length + 3) * n ^ w + 3 * H.edges.length * n ^ 2 := by
    unfold BDMonoCirc.totalSize BDMonoCirc.wireCount
    have hwireC : (C.gates.map BDMonoGate.fanIn).sum ≤
        (2 * T.numNodes - 1 + H.edges.length) * n ^ w + 2 * H.edges.length * n ^ 2 + 1 := by
      dsimp only [C, compileCoreTreeDecompCirc]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hrg_fan : rootGate.fanIn = 1 := rfl
      rw [hrg_fan]
      have hf0 : (edgeTbl.1.map BDMonoGate.fanIn).sum ≤ 2 * H.edges.length * n ^ 2 := by
        simpa [List.length_finRange] using hfan0
      have hcard_u : (Finset.univ : Finset (Fin H.edges.length)).card = H.edges.length := by simp
      have hf1 : (dpRes.1.map BDMonoGate.fanIn).sum ≤
          (edgeTbl.1.map BDMonoGate.fanIn).sum +
            (2 * T.numNodes - 1 + H.edges.length) * n ^ w := by
        simpa [hcard_u] using hfan1
      have hsum_le : (dpRes.1.map BDMonoGate.fanIn).sum ≤
          (2 * T.numNodes - 1 + H.edges.length) * n ^ w + 2 * H.edges.length * n ^ 2 := by
        rw [Nat.add_comm]
        exact Nat.le_trans hf1 (Nat.add_le_add_right hf0 _)
      exact Nat.add_le_add_right hsum_le 1
    have hsub : (2 * T.numNodes - 1 + H.edges.length) * n ^ w + 2 ≤
        (2 * T.numNodes + H.edges.length + 2) * n ^ w := by
      have h3 : 2 ≤ 3 * n ^ w := by omega
      have h4 : (2 * T.numNodes - 1 + H.edges.length) + 3 =
          2 * T.numNodes + H.edges.length + 2 := by omega
      calc (2 * T.numNodes - 1 + H.edges.length) * n ^ w + 2
          ≤ (2 * T.numNodes - 1 + H.edges.length) * n ^ w + 3 * n ^ w := Nat.add_le_add_left h3 _
        _ = (2 * T.numNodes + H.edges.length + 2) * n ^ w := by rw [← Nat.add_mul, h4]
    calc 1 + C.gateCount + (C.gates.map BDMonoGate.fanIn).sum
        ≤ 1 + ((2 * T.numNodes + 1) * n ^ w + H.edges.length * n ^ 2) +
            ((2 * T.numNodes - 1 + H.edges.length) * n ^ w + 2 * H.edges.length * n ^ 2 + 1) :=
          Nat.add_le_add (Nat.add_le_add_left hgateC 1) hwireC
      _ = (2 * T.numNodes + 1) * n ^ w +
            ((2 * T.numNodes - 1 + H.edges.length) * n ^ w + 2) +
            3 * H.edges.length * n ^ 2 := by ring
      _ ≤ (2 * T.numNodes + 1) * n ^ w +
            (2 * T.numNodes + H.edges.length + 2) * n ^ w +
            3 * H.edges.length * n ^ 2 :=
          Nat.add_le_add_right (Nat.add_le_add_left hsub _) _
      _ = (4 * T.numNodes + H.edges.length + 3) * n ^ w + 3 * H.edges.length * n ^ 2 := by ring
  have htot2 : 2 ≤ w → C.totalSize ≤ (4 * T.numNodes + 4 * H.edges.length + 3) * n ^ w := by
    intro hw2
    have hn2 : n ^ 2 ≤ n ^ w := Nat.pow_le_pow_right hn hw2
    calc C.totalSize
        ≤ (4 * T.numNodes + H.edges.length + 3) * n ^ w + 3 * H.edges.length * n ^ 2 := htotC
      _ ≤ (4 * T.numNodes + H.edges.length + 3) * n ^ w + 3 * H.edges.length * n ^ w :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hn2) _
      _ = (4 * T.numNodes + 4 * H.edges.length + 3) * n ^ w := by ring
  refine ⟨hwfC, hpdC, hskC, hmulC, hgateC, htotC, htot2, ?_⟩
  intro x
  obtain ⟨_, hwf0S, _, _, _, _, hval0S, hpd0S, hev0S⟩ :=
    emitEdgeTablesAux_spec (S := S) H hn (List.finRange H.edges.length) [] hwf_nil rfl
  obtain ⟨_, _, _, _, _, _, _, _, hev1S⟩ :=
    compileNodeDP_spec (S := S) H (w := w) hn edgeTbl.1 edgeTbl.2 hval0S hpd0S
      (fun x' e φ => hev0S x' e φ (List.mem_finRange e))
      T Finset.univ ∅ edgeTbl.1 (IsGatePrefix.refl _) hwf0S hcov_all hT.2.2 hP_emp hbag
  unfold BDMonoCirc.eval
  dsimp only [C, compileCoreTreeDecompCirc]
  rw [bdWire_eval_snoc_new]
  dsimp only [rootGate, BDMonoGate.eval, List.map, List.sum_cons, List.sum_nil]
  rw [add_zero, hev1S x θ₀, colSubEval_eq_core_marginal_sum H hn x, Nat.cast_pow]
  congr 1
  have hcone_eq : T.cone \ ∅ = coreVertSet H := by rw [Finset.sdiff_empty, hT.1]
  rw [hcone_eq]
  refine congrArg List.sum (List.map_congr_left fun ψ _ => Finset.prod_congr rfl fun e _ => ?_)
  have hm_eq : mergeColoring (∅ : Finset (Fin H.numV)) θ₀ ψ = ψ := by
    funext u; simp [mergeColoring]
  rw [hm_eq]

/-- **BCC '25 Theorem 1 Product-Depth-`Δ` Monotone Circuit Upper Bound
(`bcc25_theorem1_upper_bound`):**
for every `H : PatternGraph`, `1 ≤ Δ`, and `0 < n`, both `ColSub_{H, n}` and `Hom_{H, n}` admit
well-formed `BDMonoCirc`s of `prodDepth ≤ Δ`, `mulGateCount ≤ (1 + (Δ - 1) * H.numV) *
n ^ (ptwDelta H Δ + 1)`, and (when `1 ≤ ptwDelta H Δ`, matching BCC '25 Theorem 1)
`totalSize ≤ (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1)`. -/
theorem bcc25_theorem1_upper_bound {S : Type*} [CommSemiring S]
    (H : PatternGraph) {Δ n : Nat} (hΔ : 1 ≤ Δ) (hn : 0 < n) :
    (∃ C : BDMonoCirc (lhomNumVars H n),
      C.WellFormed ∧
      C.prodDepth ≤ Δ ∧
      C.mulGateCount ≤ (1 + (Δ - 1) * H.numV) * n ^ (ptwDelta H Δ + 1) ∧
      (1 ≤ ptwDelta H Δ →
        C.totalSize ≤
          (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1)) ∧
      ∀ (x : Fin (lhomNumVars H n) → S), C.eval x = colSubEval H n x) ∧
    (∃ C_hom : BDMonoCirc (homNumVars n),
      C_hom.WellFormed ∧
      C_hom.prodDepth ≤ Δ ∧
      C_hom.mulGateCount ≤ (1 + (Δ - 1) * H.numV) * n ^ (ptwDelta H Δ + 1) ∧
      (1 ≤ ptwDelta H Δ →
        C_hom.totalSize ≤
          (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1)) ∧
      ∀ (y : Fin (homNumVars n) → S), C_hom.eval y = homEval H n y) := by
  obtain ⟨T₀, hT₀, hh₀, hw₀, hnodes₀⟩ :=
    exists_trimmed_optimal_treeDecomp (pruneDegLeOne H) hΔ
  obtain ⟨hcore, hh_eq, hnn_eq, hbag_le, _⟩ := pushPrunedTreeDecomp_spec H hT₀
  have hbag_w : (pushPrunedTreeDecomp H T₀).maxBagSize ≤ ptwDelta H Δ + 1 := by
    have h0 : T₀.maxBagSize ≤ T₀.width + 1 := by unfold RootedBagTree.width; omega
    have h1 : T₀.width = ptwDelta H Δ := hw₀
    omega
  have hp_numV : (pruneDegLeOne H).numV ≤ H.numV := by
    rw [pruneDegLeOne_numV_eq_coreVertSet_card]
    exact Nat.le_trans (Finset.card_filter_le _ _) (by simp)
  have hnn_le : (pushPrunedTreeDecomp H T₀).numNodes ≤ 1 + (Δ - 1) * H.numV := by
    rw [hnn_eq]
    exact Nat.le_trans hnodes₀ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp_numV) 1)
  obtain ⟨hwf, hpd, _, hmul, _, _, htot2, heval⟩ :=
    bcc25_lemma19_coreTreeDecomp_ub (S := S) H (w := ptwDelta H Δ + 1) hn hcore hbag_w
  let C := compileCoreTreeDecompCirc H hn (pushPrunedTreeDecomp H T₀)
  have hpdΔ : C.prodDepth ≤ Δ := Nat.le_trans hpd (hh_eq.trans_le hh₀)
  have hmul_b : C.mulGateCount ≤ (1 + (Δ - 1) * H.numV) * n ^ (ptwDelta H Δ + 1) :=
    Nat.le_trans hmul (Nat.mul_le_mul_right _ hnn_le)
  have htot_b : 1 ≤ ptwDelta H Δ →
      C.totalSize ≤
        (4 * (1 + (Δ - 1) * H.numV) + 4 * H.edges.length + 3) * n ^ (ptwDelta H Δ + 1) := by
    intro hptw1
    refine Nat.le_trans (htot2 (by omega)) (Nat.mul_le_mul_right _ ?_)
    omega
  refine ⟨⟨C, hwf, hpdΔ, hmul_b, htot_b, heval⟩, ?_⟩
  let C_hom := C.mapVars (colToHomVarMap H hn)
  obtain ⟨hm_wf, hm_pd, _, hm_mul, _, hm_tot, hm_ev⟩ :=
    BDMonoCirc.mapVars_spec (colToHomVarMap H hn) C
  refine ⟨C_hom, hm_wf hwf, hm_pd.trans_le hpdΔ, hm_mul.trans_le hmul_b,
    fun h1 => hm_tot.trans_le (htot_b h1), fun y => ?_⟩
  rw [hm_ev y]
  exact (heval (fun i => y (colToHomVarMap H hn i))).trans (colSubEval_proj_eq_homEval H hn y)

/-- **BCC '25 Remark 20 / Theorem 2 Skew-Circuit Upper Bound (`bcc25_skewCirc_upper_bound`):**
for every `H : PatternGraph`, `1 ≤ Δ`, and `0 < n`, `ColSub_{H, n}` and `Hom_{H, n}` admit
well-formed **`IsSkewProd`** `BDMonoCirc`s of `prodDepth ≤ Δ`, `mulGateCount ≤ Δ *
n ^ (ppwDelta H Δ + 1)`, and (when `1 ≤ ppwDelta H Δ`)
`totalSize ≤ (4 * Δ + 4 * H.edges.length + 3) * n ^ (ppwDelta H Δ + 1)`. -/
theorem bcc25_skewCirc_upper_bound {S : Type*} [CommSemiring S]
    (H : PatternGraph) {Δ n : Nat} (hΔ : 1 ≤ Δ) (hn : 0 < n) :
    ∃ C : BDMonoCirc (lhomNumVars H n),
      C.WellFormed ∧
      C.IsSkewProd ∧
      C.prodDepth ≤ Δ ∧
      C.mulGateCount ≤ Δ * n ^ (ppwDelta H Δ + 1) ∧
      (1 ≤ ppwDelta H Δ →
        C.totalSize ≤ (4 * Δ + 4 * H.edges.length + 3) * n ^ (ppwDelta H Δ + 1)) ∧
      ∀ (x : Fin (lhomNumVars H n) → S), C.eval x = colSubEval H n x := by
  obtain ⟨T₀, ⟨hT₀_val, hT₀_path⟩, hh₀, hw₀⟩ :=
    exists_optimal_pathDecomp (pruneDegLeOne H) hΔ
  obtain ⟨hcore, hh_eq, hnn_eq, hbag_le, hpath_imp⟩ := pushPrunedTreeDecomp_spec H hT₀_val
  have hT_path : (pushPrunedTreeDecomp H T₀).IsPath := hpath_imp hT₀_path
  have hnn_le : (pushPrunedTreeDecomp H T₀).numNodes ≤ Δ := by
    rw [hnn_eq, RootedBagTree.numNodes_eq_height_of_isPath hT₀_path]
    exact hh₀
  have hbag_w : (pushPrunedTreeDecomp H T₀).maxBagSize ≤ ppwDelta H Δ + 1 := by
    have h0 : T₀.maxBagSize ≤ T₀.width + 1 := by unfold RootedBagTree.width; omega
    have h1 : T₀.width = ppwDelta H Δ := hw₀
    omega
  obtain ⟨hwf, hpd, hsk, hmul, _, _, htot2, heval⟩ :=
    bcc25_lemma19_coreTreeDecomp_ub (S := S) H (w := ppwDelta H Δ + 1) hn hcore hbag_w
  exact ⟨compileCoreTreeDecompCirc H hn (pushPrunedTreeDecomp H T₀), hwf, hsk hT_path,
    Nat.le_trans hpd (hh_eq.trans_le hh₀),
    Nat.le_trans hmul (Nat.mul_le_mul_right _ hnn_le),
    fun h1 => Nat.le_trans (htot2 (by omega)) (Nat.mul_le_mul_right _ (by omega)),
    heval⟩

/-! ## Section 2: Layered Length-`Δ` `LinearMonoABP` DP Compiler (`|E(H)| ≤ Δ`, Theorem 2 UB) -/

/-- Re-index variables of a `MonoLinearForm N` along `σ : Fin N → Fin M`. -/
def mapLinearFormVars {N M : Nat} (σ : Fin N → Fin M) (L : MonoLinearForm N) :
    MonoLinearForm M where
  constTerm := L.constTerm
  varTerms := L.varTerms.map fun p => (p.1, σ p.2)

/-- Evaluation of `mapLinearFormVars σ L` equals `L.eval (y ∘ σ)`. -/
theorem mapLinearFormVars_eval {N M : Nat} {S : Type*} [CommSemiring S]
    (σ : Fin N → Fin M) (L : MonoLinearForm N) (y : Fin M → S) :
    (mapLinearFormVars σ L).eval y = L.eval (fun i => y (σ i)) := by
  unfold mapLinearFormVars MonoLinearForm.eval
  dsimp only
  rw [List.map_map]
  rfl

/-- Re-index variables of a `LinearMonoABP N` along `σ : Fin N → Fin M` (BCC '25 Lemma 21). -/
def mapLinearABPVars {N M : Nat} (σ : Fin N → Fin M) (A : LinearMonoABP N) :
    LinearMonoABP M where
  len := A.len
  layerSize := A.layerSize
  hSourceSink := A.hSourceSink
  layerEdges t := (A.layerEdges t).map fun e => ⟨e.u, e.v, mapLinearFormVars σ e.label⟩
  wf t e' he' := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    exact A.wf t e he

/-- `mapLinearABPVars` preserves `len`, `numVerts`, `numEdges`, and `size` identically while
evaluating `(mapLinearABPVars σ A).eval y = A.eval (y ∘ σ)`. -/
theorem mapLinearABPVars_spec {N M : Nat} {S : Type*} [CommSemiring S]
    (σ : Fin N → Fin M) (A : LinearMonoABP N) :
    (mapLinearABPVars σ A).len = A.len ∧
    (mapLinearABPVars σ A).numVerts = A.numVerts ∧
    (mapLinearABPVars σ A).numEdges = A.numEdges ∧
    (mapLinearABPVars σ A).size = A.size ∧
    ∀ (y : Fin M → S), (mapLinearABPVars σ A).eval y = A.eval (fun i => y (σ i)) := by
  have hne : (mapLinearABPVars σ A).numEdges = A.numEdges := by
    unfold LinearMonoABP.numEdges mapLinearABPVars
    dsimp only
    exact Finset.sum_congr rfl fun t _ => List.length_map _
  have hnv : (mapLinearABPVars σ A).numVerts = A.numVerts := rfl
  refine ⟨rfl, hnv, hne, by unfold LinearMonoABP.size; rw [hnv, hne], ?_⟩
  intro y
  have hlayer : ∀ (k : Nat) (hk : k ≤ A.len) (v : Nat),
      (mapLinearABPVars σ A).evalLayer y k hk v = A.evalLayer (fun i => y (σ i)) k hk v := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro hk v
        change (((mapLinearABPVars σ A).layerEdges ⟨k, hk⟩).map fun e =>
          if e.v = v then
            (mapLinearABPVars σ A).evalLayer y k (Nat.le_of_lt hk) e.u * e.label.eval y
          else 0).sum = _
        have hle_eq : (mapLinearABPVars σ A).layerEdges ⟨k, hk⟩ =
            (A.layerEdges ⟨k, hk⟩).map fun e => ⟨e.u, e.v, mapLinearFormVars σ e.label⟩ := rfl
        rw [hle_eq, List.map_map]
        dsimp only [LinearMonoABP.evalLayer]
        refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
        dsimp only [Function.comp_def]
        by_cases hev : e.v = v
        · rw [ite_eq_left hev, ite_eq_left hev, ih (Nat.le_of_lt hk) e.u,
            mapLinearFormVars_eval]
        · rw [ite_eq_right hev, ite_eq_right hev]
  exact hlayer A.len le_rfl 0

section PathABPCompiler

private def listIdxOf {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, a => if a = x then 0 else 1 + listIdxOf xs a

private theorem listIdxOf_lt_of_mem {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → listIdxOf l a < l.length
  | [], h => nomatch h
  | x :: xs, h => by
      dsimp only [listIdxOf, List.length_cons]
      by_cases hax : a = x
      · rw [ite_eq_left hax]; exact Nat.zero_lt_succ _
      · rw [ite_eq_right hax]
        rcases List.mem_cons.mp h with h1 | htl
        · exact absurd h1 hax
        · have := listIdxOf_lt_of_mem htl; omega

private theorem listIdxOf_inj_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {a b : α}, a ∈ l → b ∈ l →
      listIdxOf l a = listIdxOf l b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: xs, hnd, a, b, ha, hb, heq => by
      obtain ⟨_, hxs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [listIdxOf] at heq
      by_cases hax : a = x
      · by_cases hbx : b = x
        · exact hax.trans hbx.symm
        · rw [ite_eq_left hax, ite_eq_right hbx] at heq; omega
      · by_cases hbx : b = x
        · rw [ite_eq_right hax, ite_eq_left hbx] at heq; omega
        · rw [ite_eq_right hax, ite_eq_right hbx] at heq
          have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left hax
          have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left hbx
          exact listIdxOf_inj_of_nodup hxs_nd ha' hb' (by omega)

private theorem getElem_listIdxOf {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α} (hm : a ∈ l), l[listIdxOf l a]'(listIdxOf_lt_of_mem hm) = a
  | [], hm => nomatch hm
  | y :: ys, hm => by
      by_cases hay : a = y
      · subst hay
        have h0 : listIdxOf (a :: ys) a = 0 := by simp [listIdxOf]
        simp [h0]
      · have htl : a ∈ ys := (List.mem_cons.mp hm).resolve_left hay
        have hs : listIdxOf (y :: ys) a = listIdxOf ys a + 1 := by
          dsimp [listIdxOf]; rw [ite_eq_right hay]; omega
        have ih := getElem_listIdxOf htl
        simp [hs, ih]

private theorem list_swap_sum {α β S : Type*} [AddCommMonoid S]
    (l₁ : List α) (l₂ : List β) (F : α → β → S) :
    (l₁.map fun a => (l₂.map fun b => F a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => F a b).sum).sum := by
  induction l₁ with
  | nil =>
      symm
      refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
      rfl
  | cons a tl ihtl =>
      rw [List.map_cons, List.sum_cons, ihtl]
      clear ihtl
      induction l₂ with
      | nil => simp
      | cons b tl₂ ih2 =>
          simp only [List.map_cons, List.sum_cons] at ih2 ⊢
          rw [← ih2]; ac_nf

private def pathBags {α : Type} : RootedBagTree α → List (Finset α)
  | .node b [] => [b]
  | .node b (c :: _) => b :: pathBags c

private theorem pathBags_spec {α : Type} [DecidableEq α] :
    ∀ {T : RootedBagTree α}, T.IsPath →
      1 ≤ (pathBags T).length ∧
      (pathBags T).length = T.height ∧
      (∀ B ∈ pathBags T, B.card ≤ T.maxBagSize ∧ B ⊆ T.cone) ∧
      (∀ S : Finset α, coversBagSet S T = true →
        ∃ p : Fin (pathBags T).length, S ⊆ GetElem.getElem (pathBags T) p.val p.isLt) ∧
      ((∀ v : α, T.IsConnectedFor v) →
        ∀ (i j k : Nat) (hi : i < (pathBags T).length) (hj : j < (pathBags T).length)
          (hk : k < (pathBags T).length),
          i ≤ j → j ≤ k → ∀ v : α,
            v ∈ GetElem.getElem (pathBags T) i hi →
            v ∈ GetElem.getElem (pathBags T) k hk →
            v ∈ GetElem.getElem (pathBags T) j hj)
  | .node b [], _ => by
      refine ⟨le_rfl, rfl, ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_singleton.mp hB with rfl
        exact ⟨Nat.le_max_left _ _, Finset.subset_union_left⟩
      · intro S hcov
        dsimp only [coversBagSet, listCoversBagSet] at hcov
        rw [Bool.or_false] at hcov
        exact ⟨⟨0, Nat.zero_lt_one⟩, of_decide_eq_true hcov⟩
      · intro _ i j k hi hj hk _ _ v hvi _
        have hi0 : i = 0 := by dsimp [pathBags] at hi; omega
        have hj0 : j = 0 := by dsimp [pathBags] at hj; omega
        subst hi0; subst hj0; exact hvi
  | .node b (c :: rest), ⟨hlen, hc_path, _⟩ => by
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons] at hlen; omega
      subst hrest_nil
      obtain ⟨h1, hh, hB, hcov_c, hri_c⟩ := pathBags_spec hc_path
      refine ⟨by dsimp [pathBags]; omega, ?_, ?_, ?_, ?_⟩
      · dsimp only [pathBags, List.length_cons, RootedBagTree.height,
          RootedBagTree.listMaxHeight, Nat.max_zero]
        omega
      · intro B hBm
        rcases List.mem_cons.mp hBm with rfl | htl
        · exact ⟨Nat.le_max_left _ _, Finset.subset_union_left⟩
        · obtain ⟨hcard, hsub⟩ := hB B htl
          refine ⟨Nat.le_trans hcard (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
            Finset.Subset.trans hsub (Finset.Subset.trans ?_ Finset.subset_union_right)⟩
          dsimp only [RootedBagTree.listCone]; exact Finset.subset_union_left
      · intro S hcov
        dsimp only [coversBagSet, listCoversBagSet] at hcov
        rw [Bool.or_false] at hcov
        rcases Bool.or_eq_true_iff.mp hcov with hb_t | hc_t
        · exact ⟨⟨0, by dsimp [pathBags]; omega⟩, of_decide_eq_true hb_t⟩
        · obtain ⟨p, hp⟩ := hcov_c S hc_t
          exact ⟨⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩, hp⟩
      · intro hconn i j k hi hj hk hij hjk v hvi hvk
        have hc_conn : ∀ u : α, c.IsConnectedFor u := fun u => (hconn u).1.1
        cases i with
        | zero =>
            cases j with
            | zero => exact hvi
            | succ j' =>
                cases k with
                | zero => omega
                | succ k' =>
                    have hj' : j' < (pathBags c).length := Nat.lt_of_succ_lt_succ hj
                    have hk' : k' < (pathBags c).length := Nat.lt_of_succ_lt_succ hk
                    have hvk_c : v ∈ c.cone :=
                      (hB _ (List.getElem_mem hk')).2 hvk
                    have hv_rb : v ∈ c.rootBag :=
                      (hconn v).2.1 c List.mem_cons_self hvi hvk_c
                    have hv0 : v ∈ GetElem.getElem (pathBags c) 0 h1 := by
                      cases c with
                      | node cb ccs =>
                          cases ccs <;> exact hv_rb
                    exact hri_c hc_conn 0 j' k' h1 hj' hk' (Nat.zero_le _) (by omega) v hv0 hvk
        | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
                cases k with
                | zero => omega
                | succ k' =>
                    exact hri_c hc_conn i' j' k'
                      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                      (Nat.lt_of_succ_lt_succ hk) (by omega) (by omega) v hvi hvk

private def findBagIdx {α : Type} [DecidableEq α] : List (Finset α) → Finset α → Nat
  | [], _ => 0
  | b :: bs, S => if S ⊆ b then 0 else findBagIdx bs S + 1

private theorem findBagIdx_spec {α : Type} [DecidableEq α] (S : Finset α) :
    ∀ {Bs : List (Finset α)}, (∃ p : Fin Bs.length, S ⊆ Bs[p]) →
      ∃ hlt : findBagIdx Bs S < Bs.length, S ⊆ Bs[findBagIdx Bs S]'hlt
  | [], ⟨p, _⟩ => Fin.elim0 p
  | b :: bs, ⟨p, hp⟩ => by
      dsimp only [findBagIdx]
      by_cases hsb : S ⊆ b
      · rw [ite_eq_left hsb]
        exact ⟨Nat.zero_lt_succ _, hsb⟩
      · rw [ite_eq_right hsb]
        have hex : ∃ q : Fin bs.length, S ⊆ bs[q] := by
          cases p using Fin.cases with
          | zero => exact absurd hp hsb
          | succ q => exact ⟨q, hp⟩
        obtain ⟨hlt, hsub⟩ := findBagIdx_spec S hex
        exact ⟨Nat.succ_lt_succ hlt, hsub⟩

private def scheduledSteps (H : PatternGraph) (Bs : List (Finset (Fin H.numV))) :
    List (Nat × Fin H.edges.length) :=
  (List.range Bs.length).flatMap fun p =>
    ((List.finRange H.edges.length).filter fun e =>
      decide (findBagIdx Bs (edgeCoreEndpts H e) = p)).map fun e => (p, e)

private theorem scheduledSteps_spec (H : PatternGraph) (Bs : List (Finset (Fin H.numV)))
    (hcov : ∀ e : Fin H.edges.length, ∃ p : Fin Bs.length, edgeCoreEndpts H e ⊆ Bs[p]) :
    let st := scheduledSteps H Bs
    st.length = H.edges.length ∧
    (st.map Prod.snd).Nodup ∧
    (∀ e : Fin H.edges.length, e ∈ st.map Prod.snd) ∧
    (∀ q ∈ st, ∃ hlt : q.1 < Bs.length, edgeCoreEndpts H q.2 ⊆ Bs[q.1]'hlt) ∧
    (∀ (i j : Nat) (hi : i < st.length) (hj : j < st.length),
      i ≤ j → (st[i]'hi).1 ≤ (st[j]'hj).1) := by
  let bucket (p : Nat) : List (Nat × Fin H.edges.length) :=
    ((List.finRange H.edges.length).filter fun e =>
      decide (findBagIdx Bs (edgeCoreEndpts H e) = p)).map fun e => (p, e)
  have hmem_st : ∀ (p : Nat) (e : Fin H.edges.length),
      (p, e) ∈ scheduledSteps H Bs ↔
        p < Bs.length ∧ findBagIdx Bs (edgeCoreEndpts H e) = p := by
    intro p e
    dsimp only [scheduledSteps]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨p', hp', hm⟩
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨List.mem_range.mp hp', of_decide_eq_true (List.mem_filter.mp he').2⟩
    · rintro ⟨hp, hf⟩
      refine ⟨p, List.mem_range.mpr hp, List.mem_map.mpr ⟨e, ?_, rfl⟩⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true hf⟩
  have hmem_snd : ∀ e : Fin H.edges.length, e ∈ (scheduledSteps H Bs).map Prod.snd := by
    intro e
    obtain ⟨hlt, _⟩ := findBagIdx_spec (edgeCoreEndpts H e) (hcov e)
    exact List.mem_map.mpr ⟨(findBagIdx Bs (edgeCoreEndpts H e), e),
      (hmem_st _ e).mpr ⟨hlt, rfl⟩, rfl⟩
  have hnd_snd : ((scheduledSteps H Bs).map Prod.snd).Nodup := by
    have hnd_p : ∀ l : List Nat, l.Nodup →
        ((l.flatMap bucket).map Prod.snd).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons p ps ih =>
          obtain ⟨hp_nin, hps_nd⟩ := List.nodup_cons.mp hl
          rw [List.flatMap_cons, List.map_append, List.nodup_append]
          have hb_eq : (bucket p).map Prod.snd =
              (List.finRange H.edges.length).filter fun e =>
                decide (findBagIdx Bs (edgeCoreEndpts H e) = p) := by
            dsimp only [bucket]; rw [List.map_map]; exact List.map_id' _
          refine ⟨hb_eq ▸ (List.nodup_finRange _).filter _, ih hps_nd, ?_⟩
          intro e₁ h1 e₂ h2 heq
          subst heq
          rw [hb_eq, List.mem_filter] at h1
          have hfp : findBagIdx Bs (edgeCoreEndpts H e₁) = p := of_decide_eq_true h1.2
          obtain ⟨q, hq_mem, rfl⟩ := List.mem_map.mp h2
          rw [List.mem_flatMap] at hq_mem
          obtain ⟨p', hp'_mem, hqp'⟩ := hq_mem
          obtain ⟨e', he', hqe'⟩ := List.mem_map.mp hqp'
          have hq1 : q.1 = p' := (Prod.mk.inj hqe').1.symm
          have hq2 : q.2 = e' := (Prod.mk.inj hqe').2.symm
          have hfp' : findBagIdx Bs (edgeCoreEndpts H q.2) = p' := by
            rw [hq2]
            exact of_decide_eq_true (List.mem_filter.mp he').2
          rw [hfp] at hfp'
          exact hp_nin (hfp' ▸ hp'_mem)
    exact hnd_p (List.range Bs.length) List.nodup_range
  have hlen : (scheduledSteps H Bs).length = H.edges.length := by
    have htf : ((scheduledSteps H Bs).map Prod.snd).toFinset = Finset.univ := by
      ext e; simp [hmem_snd e]
    have hcard := List.toFinset_card_of_nodup hnd_snd
    rw [htf, Finset.card_univ, Fintype.card_fin, List.length_map] at hcard
    exact hcard.symm
  have hvalid_q : ∀ q ∈ scheduledSteps H Bs,
      ∃ hlt : q.1 < Bs.length, edgeCoreEndpts H q.2 ⊆ Bs[q.1]'hlt := by
    rintro ⟨p, e⟩ hq
    obtain ⟨hp, hfp⟩ := (hmem_st p e).mp hq
    obtain ⟨hlt, hsub⟩ := findBagIdx_spec (edgeCoreEndpts H e) (hcov e)
    subst hfp
    exact ⟨hlt, hsub⟩
  have hpw_le : (scheduledSteps H Bs).Pairwise (fun a b => a.1 ≤ b.1) := by
    have hrange_pw : ∀ (l : List Nat), l.Pairwise (· < ·) →
        (l.flatMap bucket).Pairwise (fun a b => a.1 ≤ b.1) := by
      intro l hl
      induction l with
      | nil => exact List.Pairwise.nil
      | cons p ps ih =>
          obtain ⟨hp_lt, hps_pw⟩ := List.pairwise_cons.mp hl
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨?_, ih hps_pw, ?_⟩
          · have hb_pw : ∀ xs : List (Fin H.edges.length),
                (xs.map fun e => (p, e)).Pairwise (fun a b => a.1 ≤ b.1) := by
              intro xs; induction xs with
              | nil => exact List.Pairwise.nil
              | cons _ tl ihtl =>
                  refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ihtl⟩
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
                  exact le_rfl
            exact hb_pw _
          · intro a ha b hb
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
            rw [List.mem_flatMap] at hb
            obtain ⟨p', hp', hbp'⟩ := hb
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hbp'
            exact Nat.le_of_lt (hp_lt p' hp')
    have hrp : ∀ m : Nat, (List.range m).Pairwise (· < ·) := by
      intro m; induction m with
      | zero => exact List.Pairwise.nil
      | succ m ihm =>
          rw [List.range_succ, List.pairwise_append]
          refine ⟨ihm, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]; exact List.mem_range.mp ha
    exact hrange_pw (List.range Bs.length) (hrp Bs.length)
  have hget_mono : ∀ {l : List (Nat × Fin H.edges.length)},
      l.Pairwise (fun a b => a.1 ≤ b.1) →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
        i ≤ j → (l[i]'hi).1 ≤ (l[j]'hj).1 := by
    intro l hpw
    induction l with
    | nil => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
        intro i j hi hj hij
        cases i with
        | zero =>
            cases j with
            | zero => exact le_rfl
            | succ j' =>
                exact hx (xs[j']'(Nat.lt_of_succ_lt_succ hj))
                  (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
        | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
                exact ih hxs i' j' (Nat.lt_of_succ_lt_succ hi)
                  (Nat.lt_of_succ_lt_succ hj) (by omega)
  exact ⟨hlen, hnd_snd, hmem_snd, hvalid_q, hget_mono hpw_le⟩

private def abpStepBag (H : PatternGraph) (Bs : List (Finset (Fin H.numV))) (t : Nat) :
    Finset (Fin H.numV) :=
  let st := scheduledSteps H Bs
  if ht : t < st.length then Bs.getD (st[t]'ht).1 ∅ else ∅

private def abpStepEdge? (H : PatternGraph) (Bs : List (Finset (Fin H.numV))) (t : Nat) :
    Option (Fin H.edges.length) :=
  let st := scheduledSteps H Bs
  if ht : t < st.length then some (st[t]'ht).2 else none

private def abpIface (H : PatternGraph) (Bs : List (Finset (Fin H.numV))) (Δ k : Nat) :
    Finset (Fin H.numV) :=
  if k = 0 then ∅
  else if k < Δ then abpStepBag H Bs (k - 1) ∩ abpStepBag H Bs k
  else ∅

private def abpPrefCone (H : PatternGraph) (Bs : List (Finset (Fin H.numV))) : Nat → Finset (Fin H.numV)
  | 0 => ∅
  | k + 1 => abpPrefCone H Bs k ∪ abpStepBag H Bs k

private def abpStepLinearForm (H : PatternGraph) {n : Nat} (hn : 0 < n)
    (Bs : List (Finset (Fin H.numV))) (t : Nat) (h : Fin H.numV → Fin n) :
    MonoLinearForm (lhomNumVars H n) :=
  let scale := if t = 0 then n ^ (H.numV - (nonIsoVertSet H).card) else 1
  match abpStepEdge? H Bs t with
  | some e => edgeLinearForm H hn scale e h
  | none => { constTerm := scale, varTerms := [] }

/-- Explicit exact-length-`Δ` `LinearMonoABP` compiled from a path decomposition `T` of `H^†`
when `1 ≤ Δ` and `H.edges.length ≤ Δ` (BCC '25 Theorem 2 Upper Bound). -/
def compileCorePathDecompABP (H : PatternGraph) {Δ n : Nat} (hΔ : 1 ≤ Δ) (hn : 0 < n)
    (T : RootedBagTree (Fin H.numV)) : LinearMonoABP (lhomNumVars H n) :=
  let Bs := pathBags T
  let iface := abpIface H Bs Δ
  let stateIdx (k : Nat) (φ : Fin H.numV → Fin n) : Nat :=
    listIdxOf (bagColorings hn (iface k)) (restrictColoring hn (iface k) φ)
  { len := Δ
    layerSize := fun k => (bagColorings hn (iface k.val)).length
    hSourceSink := by
      refine ⟨?_, ?_⟩
      · dsimp only [iface, abpIface]; simp [bagColorings_length hn]
      · dsimp only [iface, abpIface]
        have hnz : Δ ≠ 0 := by omega
        have hnlt : ¬ (Δ < Δ) := Nat.lt_irrefl Δ
        rw [ite_eq_right hnz, ite_eq_right hnlt, bagColorings_length hn]; simp
    layerEdges := fun t =>
      (bagColorings hn (abpStepBag H Bs t.val)).map fun h =>
        { u := stateIdx t.val h
          v := stateIdx (t.val + 1) h
          label := abpStepLinearForm H hn Bs t.val h }
    wf := by
      intro t ed hed
      obtain ⟨h, _, rfl⟩ := List.mem_map.mp hed
      exact ⟨listIdxOf_lt_of_mem (restrictColoring_mem_bagColorings hn _ h),
        listIdxOf_lt_of_mem (restrictColoring_mem_bagColorings hn _ h)⟩ }

private theorem mem_abpPrefCone_iff (H : PatternGraph) (Bs : List (Finset (Fin H.numV)))
    (v : Fin H.numV) :
    ∀ k : Nat, v ∈ abpPrefCone H Bs k ↔ ∃ s < k, v ∈ abpStepBag H Bs s
  | 0 => by simp [abpPrefCone]
  | k + 1 => by
      dsimp only [abpPrefCone]
      rw [Finset.mem_union, mem_abpPrefCone_iff H Bs v k]
      constructor
      · rintro (⟨s, hs, hv⟩ | hvk)
        · exact ⟨s, Nat.lt_succ_of_lt hs, hv⟩
        · exact ⟨k, Nat.lt_succ_self k, hvk⟩
      · rintro ⟨s, hs, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact Or.inl ⟨s, hlt, hv⟩
        · exact Or.inr hv

/-- **BCC '25 Theorem 2 Layered Length-`Δ` Monotone ABP Upper Bound
(`bcc25_theorem2_abp_upper_bound`):**
for every `H : PatternGraph`, `1 ≤ Δ`, `H.edges.length ≤ Δ`, and `0 < n`, both `ColSub_{H, n}` and
`Hom_{H, n}` admit exact-length-`Δ` `LinearMonoABP`s with `numEdges ≤ Δ * n ^ (ppwDelta H Δ + 1)`
and `size ≤ (2 * Δ + 1) * n ^ (ppwDelta H Δ + 1)`. -/
theorem bcc25_theorem2_abp_upper_bound {S : Type*} [CommSemiring S]
    (H : PatternGraph) {Δ n : Nat} (hΔ : 1 ≤ Δ) (hE : H.edges.length ≤ Δ) (hn : 0 < n) :
    (∃ A : LinearMonoABP (lhomNumVars H n),
      A.len = Δ ∧
      A.numEdges ≤ Δ * n ^ (ppwDelta H Δ + 1) ∧
      A.size ≤ (2 * Δ + 1) * n ^ (ppwDelta H Δ + 1) ∧
      ∀ (x : Fin (lhomNumVars H n) → S), A.eval x = colSubEval H n x) ∧
    (∃ A_hom : LinearMonoABP (homNumVars n),
      A_hom.len = Δ ∧
      A_hom.numEdges ≤ Δ * n ^ (ppwDelta H Δ + 1) ∧
      A_hom.size ≤ (2 * Δ + 1) * n ^ (ppwDelta H Δ + 1) ∧
      ∀ (y : Fin (homNumVars n) → S), A_hom.eval y = homEval H n y) := by
  obtain ⟨T₀, ⟨hT₀_val, hT₀_path⟩, hh₀, hw₀⟩ :=
    exists_optimal_pathDecomp (pruneDegLeOne H) hΔ
  obtain ⟨hcore, hh_eq, _, hbag_le, hpath_imp⟩ := pushPrunedTreeDecomp_spec H hT₀_val
  let T := pushPrunedTreeDecomp H T₀
  have hT_path : T.IsPath := hpath_imp hT₀_path
  let w := ppwDelta H Δ + 1
  have hbag_w : T.maxBagSize ≤ w := by
    dsimp only [T, w]
    have h0 : T₀.maxBagSize ≤ T₀.width + 1 := by unfold RootedBagTree.width; omega
    have h1 : T₀.width = ppwDelta H Δ := hw₀
    omega
  let Bs := pathBags T
  obtain ⟨_, _, hBs_card, hBs_cov, hBs_ri⟩ := pathBags_spec hT_path
  have hcov_edges : ∀ e : Fin H.edges.length, ∃ p : Fin Bs.length, edgeCoreEndpts H e ⊆ Bs[p] :=
    fun e => hBs_cov _ (validCoreTreeDecomp_covers_edgeCoreEndpts hcore e)
  obtain ⟨hst_len, hst_nd, hst_mem, hst_valid, hst_mono⟩ :=
    scheduledSteps_spec H Bs hcov_edges
  let st := scheduledSteps H Bs
  have hstep_bag_info : ∀ t : Nat,
      (abpStepBag H Bs t).card ≤ w ∧ abpStepBag H Bs t ⊆ coreVertSet H := by
    intro t
    unfold abpStepBag
    dsimp only
    by_cases ht : t < st.length
    · rw [dite_eq_left ht]
      obtain ⟨hlt, _⟩ := hst_valid (st[t]'ht) (List.getElem_mem ht)
      have hget : Bs.getD (st[t]'ht).1 ∅ = Bs[(st[t]'ht).1]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [hget]
      obtain ⟨hc, hsub⟩ := hBs_card _ (List.getElem_mem hlt)
      exact ⟨Nat.le_trans hc hbag_w, hcore.1 ▸ hsub⟩
    · rw [dite_eq_right ht]
      exact ⟨Nat.zero_le w, Finset.empty_subset _⟩
  have hstep_ri : ∀ (i j k : Nat), i ≤ j → j ≤ k →
      ∀ v : Fin H.numV, v ∈ abpStepBag H Bs i → v ∈ abpStepBag H Bs k →
        v ∈ abpStepBag H Bs j := by
    intro i j k hij hjk v hvi hvk
    unfold abpStepBag at hvi hvk ⊢
    dsimp only at hvi hvk ⊢
    by_cases hk : k < st.length
    · have hi : i < st.length := Nat.lt_of_le_of_lt (Nat.le_trans hij hjk) hk
      have hj : j < st.length := Nat.lt_of_le_of_lt hjk hk
      rw [dite_eq_left hi] at hvi
      rw [dite_eq_left hk] at hvk
      rw [dite_eq_left hj]
      obtain ⟨hlt_i, _⟩ := hst_valid (st[i]'hi) (List.getElem_mem hi)
      obtain ⟨hlt_j, _⟩ := hst_valid (st[j]'hj) (List.getElem_mem hj)
      obtain ⟨hlt_k, _⟩ := hst_valid (st[k]'hk) (List.getElem_mem hk)
      have hgi : Bs.getD (st[i]'hi).1 ∅ = Bs[(st[i]'hi).1]'hlt_i := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_i, Option.getD_some]
      have hgj : Bs.getD (st[j]'hj).1 ∅ = Bs[(st[j]'hj).1]'hlt_j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_j, Option.getD_some]
      have hgk : Bs.getD (st[k]'hk).1 ∅ = Bs[(st[k]'hk).1]'hlt_k := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_k, Option.getD_some]
      rw [hgi] at hvi; rw [hgk] at hvk; rw [hgj]
      exact hBs_ri hcore.2.2 _ _ _ hlt_i hlt_j hlt_k
        (hst_mono i j hi hj hij) (hst_mono j k hj hk hjk) v hvi hvk
    · rw [dite_eq_right hk] at hvk; exact absurd hvk (Finset.notMem_empty v)
  let A := compileCorePathDecompABP H hΔ hn T
  have hA_edges : A.numEdges ≤ Δ * n ^ w := by
    unfold LinearMonoABP.numEdges
    calc (∑ t : Fin Δ, (A.layerEdges t).length)
        ≤ ∑ _t : Fin Δ, n ^ w := by
          refine Finset.sum_le_sum fun t _ => ?_
          dsimp only [A, compileCorePathDecompABP]
          rw [List.length_map, bagColorings_length hn]
          exact Nat.pow_le_pow_right hn (hstep_bag_info t.val).1
      _ = Δ * n ^ w := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hA_verts : A.numVerts ≤ (Δ + 1) * n ^ w := by
    unfold LinearMonoABP.numVerts
    calc (∑ k : Fin (Δ + 1), A.layerSize k)
        ≤ ∑ _k : Fin (Δ + 1), n ^ w := by
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp only [A, compileCorePathDecompABP]
          rw [bagColorings_length hn]
          refine Nat.pow_le_pow_right hn ?_
          unfold abpIface
          split_ifs with h0 hlt
          · exact Nat.zero_le w
          · exact Nat.le_trans (Finset.card_le_card Finset.inter_subset_right)
              (hstep_bag_info k.val).1
          · exact Nat.zero_le w
      _ = (Δ + 1) * n ^ w := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hA_size : A.size ≤ (2 * Δ + 1) * n ^ w := by
    unfold LinearMonoABP.size
    calc A.numVerts + A.numEdges
        ≤ (Δ + 1) * n ^ w + Δ * n ^ w := Nat.add_le_add hA_verts hA_edges
      _ = (2 * Δ + 1) * n ^ w := by ring
  have hA_eval : ∀ x : Fin (lhomNumVars H n) → S, A.eval x = colSubEval H n x := by
    intro x
    let iface := abpIface H Bs Δ
    let stateIdx (k : Nat) (φ : Fin H.numV → Fin n) : Nat :=
      listIdxOf (bagColorings hn (iface k)) (restrictColoring hn (iface k) φ)
    let isoScale := n ^ (H.numV - (nonIsoVertSet H).card)
    let rawStepVal (s : Nat) (φ : Fin H.numV → Fin n) : S :=
      match abpStepEdge? H Bs s with
      | some e => (edgeLinearForm H hn 1 e φ).eval x
      | none => 1
    have hstepForm_eval : ∀ (t : Nat) (h : Fin H.numV → Fin n),
        (abpStepLinearForm H hn Bs t h).eval x =
          (if t = 0 then (isoScale : S) else 1) * rawStepVal t h := by
      intro t h
      dsimp only [abpStepLinearForm, rawStepVal]
      cases he : abpStepEdge? H Bs t with
      | none =>
          dsimp only [MonoLinearForm.eval, List.map, List.sum_nil]
          rw [add_zero, mul_one]
          split_ifs <;> simp [isoScale]
      | some e =>
          dsimp only
          rw [edgeLinearForm_eval, edgeLinearForm_eval,
            mul_comm (if t = 0 then (isoScale : S) else 1), list_sum_mul_const]
          refine congrArg List.sum (List.map_congr_left fun ψ _ => ?_)
          by_cases ht0 : t = 0
          · subst ht0
            rw [ite_eq_left rfl, ite_eq_left rfl, Nat.cast_one, one_mul, mul_comm]
          · rw [ite_eq_right ht0, ite_eq_right ht0, mul_one]
    have hraw_congr : ∀ (s : Nat) {φ₁ φ₂ : Fin H.numV → Fin n},
        (∀ u ∈ abpStepBag H Bs s, φ₁ u = φ₂ u) → rawStepVal s φ₁ = rawStepVal s φ₂ := by
      intro s φ₁ φ₂ hag
      dsimp only [rawStepVal, abpStepEdge?, abpStepBag] at hag ⊢
      by_cases hs : s < st.length
      · rw [dite_eq_left hs] at hag ⊢
        obtain ⟨hlt, hsub⟩ := hst_valid (st[s]'hs) (List.getElem_mem hs)
        refine congrArg (fun L => L.eval x) (edgeLinearForm_congr hn 1 _ fun u hu => ?_)
        apply hag u
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hsub hu
      · rw [dite_eq_right hs]
    have hiface_inter : ∀ k < Δ, abpPrefCone H Bs k ∩ abpStepBag H Bs k = iface k := by
      intro k hk
      cases k with
      | zero => simp [abpPrefCone, iface, abpIface]
      | succ k' =>
          dsimp only [iface, abpIface]
          rw [ite_eq_right (Nat.succ_ne_zero k'), ite_eq_left hk]
          ext v
          simp only [Finset.mem_inter, mem_abpPrefCone_iff]
          constructor
          · rintro ⟨⟨s, hs, hvs⟩, hvk⟩
            exact ⟨hstep_ri s k' (k' + 1) (by omega) (by omega) v hvs hvk, hvk⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨k', Nat.lt_succ_self k', h1⟩, h2⟩
    have hlayer_inv : ∀ (k : Nat) (hk : k ≤ Δ) (v : Nat),
        A.evalLayer x k hk v =
          ((bagColorings hn (abpPrefCone H Bs k)).map fun φ =>
            if v = stateIdx k φ then
              (if 0 < k then (isoScale : S) else 1) *
                ∏ s ∈ Finset.range k, rawStepVal s φ
            else 0).sum := by
      intro k
      induction k with
      | zero =>
          intro hk v
          dsimp only [LinearMonoABP.evalLayer, abpPrefCone]
          have hlen1 : (bagColorings hn (∅ : Finset (Fin H.numV))).length = 1 := by
            rw [bagColorings_length hn]; simp
          cases hbc0 : bagColorings hn (∅ : Finset (Fin H.numV)) with
          | nil => rw [hbc0] at hlen1; simp at hlen1
          | cons θ₀ tl =>
              rw [hbc0] at hlen1
              have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
              subst htl
              have hmem0 : restrictColoring hn (iface 0) θ₀ ∈ bagColorings hn (iface 0) :=
                restrictColoring_mem_bagColorings hn _ θ₀
              have hlt1 := listIdxOf_lt_of_mem hmem0
              rw [bagColorings_length hn] at hlt1
              have hst0 : stateIdx 0 θ₀ = 0 := by
                dsimp only [iface, abpIface] at hlt1; simp at hlt1; exact hlt1
              rw [List.map_singleton, List.sum_singleton, hst0]
              by_cases hv0 : v = 0 <;> simp [hv0]
      | succ k ih =>
          intro hk v
          have hlt : k < Δ := hk
          have hk_le : k ≤ Δ := Nat.le_of_lt hlt
          let Bk := abpStepBag H Bs k
          let Ik := iface k
          let Pk := abpPrefCone H Bs k
          have hIk_sub_Bk : Ik ⊆ Bk := by
            dsimp only [Ik, iface, abpIface, Bk]
            split_ifs
            · exact Finset.empty_subset _
            · exact Finset.inter_subset_right
          have hIk1_sub_Bk : iface (k + 1) ⊆ Bk := by
            dsimp only [iface, abpIface, Bk]
            rw [ite_eq_right (Nat.succ_ne_zero k)]
            split_ifs
            · exact Finset.inter_subset_left
            · exact Finset.empty_subset _
          have hPk_inter : Pk ∩ Bk = Ik := hiface_inter k hlt
          have hBk_split : Bk = Ik ∪ (Bk \ Ik) := (Finset.union_sdiff_of_subset hIk_sub_Bk).symm
          have hBk_disj : Disjoint Ik (Bk \ Ik) := Finset.disjoint_sdiff
          have hPk1_split : abpPrefCone H Bs (k + 1) = Pk ∪ (Bk \ Ik) := by
            dsimp only [abpPrefCone, Pk, Bk]
            ext u
            simp only [Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (huP | huB)
              · exact Or.inl huP
              · by_cases huP : u ∈ Pk
                · exact Or.inl huP
                · refine Or.inr ⟨huB, fun huI => huP ?_⟩
                  rw [← hPk_inter] at huI
                  exact (Finset.mem_inter.mp huI).1
            · rintro (huP | ⟨huB, _⟩)
              · exact Or.inl huP
              · exact Or.inr huB
          have hPk1_disj : Disjoint Pk (Bk \ Ik) := by
            rw [Finset.disjoint_left]
            intro u huP huB
            obtain ⟨huBk, hnuIk⟩ := Finset.mem_sdiff.mp huB
            exact hnuIk (hPk_inter ▸ Finset.mem_inter.mpr ⟨huP, huBk⟩)
          have hle_def : A.layerEdges ⟨k, hk⟩ =
              (bagColorings hn Bk).map fun h =>
                { u := stateIdx k h
                  v := stateIdx (k + 1) h
                  label := abpStepLinearForm H hn Bs k h } := rfl
          change ((A.layerEdges ⟨k, hk⟩).map fun e =>
              if e.v = v then
                A.evalLayer x k hk_le e.u * e.label.eval x
              else 0).sum = _
          rw [hle_def, List.map_map]
          dsimp only [Function.comp_def]
          conv_lhs => rw [hBk_split, sum_bagColorings_union_disjoint hn hBk_disj]
          rw [hPk1_split, sum_bagColorings_union_disjoint hn hPk1_disj]
          have hlhs_swap : ∀ (ξ : Fin H.numV → Fin n), ξ ∈ bagColorings hn Ik →
              ((bagColorings hn (Bk \ Ik)).map fun α =>
                if stateIdx (k + 1) (mergeColoring Ik ξ α) = v then
                  A.evalLayer x k hk_le (stateIdx k (mergeColoring Ik ξ α)) *
                    (abpStepLinearForm H hn Bs k (mergeColoring Ik ξ α)).eval x
                else 0).sum =
              ((bagColorings hn Pk).map fun φ =>
                if restrictColoring hn Ik φ = ξ then
                  ((bagColorings hn (Bk \ Ik)).map fun α =>
                    if v = stateIdx (k + 1) (mergeColoring Pk φ α) then
                      (if 0 < k + 1 then (isoScale : S) else 1) *
                        ∏ s ∈ Finset.range (k + 1), rawStepVal s (mergeColoring Pk φ α)
                    else 0).sum
                else 0).sum := by
            intro ξ hξ
            have hrc_merge : ∀ α ∈ bagColorings hn (Bk \ Ik),
                restrictColoring hn Ik (mergeColoring Ik ξ α) = ξ := by
              intro α _
              funext u
              dsimp only [restrictColoring, mergeColoring]
              by_cases huI : u ∈ Ik
              · simp [huI]
              · rw [ite_eq_right huI]; exact (((bagColorings_nodup_and_mem hn Ik).2 ξ).mp hξ u huI).symm
            have hidx_eq : ∀ α ∈ bagColorings hn (Bk \ Ik), ∀ φ : Fin H.numV → Fin n,
                (stateIdx k (mergeColoring Ik ξ α) = stateIdx k φ) ↔
                  restrictColoring hn Ik φ = ξ := by
              intro α hα φ
              dsimp only [stateIdx]
              rw [hrc_merge α hα]
              constructor
              · intro heq
                exact (listIdxOf_inj_of_nodup (bagColorings_nodup_and_mem hn Ik).1 hξ
                  (restrictColoring_mem_bagColorings hn Ik φ) heq).symm
              · intro heq; rw [heq]
            have hterm_eq : ∀ α ∈ bagColorings hn (Bk \ Ik),
                (if stateIdx (k + 1) (mergeColoring Ik ξ α) = v then
                  A.evalLayer x k hk_le (stateIdx k (mergeColoring Ik ξ α)) *
                    (abpStepLinearForm H hn Bs k (mergeColoring Ik ξ α)).eval x
                else 0) =
                ((bagColorings hn Pk).map fun φ =>
                  if restrictColoring hn Ik φ = ξ then
                    if v = stateIdx (k + 1) (mergeColoring Pk φ α) then
                      (if 0 < k + 1 then (isoScale : S) else 1) *
                        ∏ s ∈ Finset.range (k + 1), rawStepVal s (mergeColoring Pk φ α)
                    else 0
                  else 0).sum := by
              intro α hα
              rw [ih hk_le (stateIdx k (mergeColoring Ik ξ α)), list_sum_mul_const]
              by_cases hv_eq : stateIdx (k + 1) (mergeColoring Ik ξ α) = v
              · rw [ite_eq_left hv_eq]
                refine congrArg List.sum (List.map_congr_left fun φ _ => ?_)
                by_cases hφξ : restrictColoring hn Ik φ = ξ
                · rw [ite_eq_left ((hidx_eq α hα φ).mpr hφξ), ite_eq_left hφξ]
                  have hag_Bk : ∀ u ∈ Bk, mergeColoring Ik ξ α u = mergeColoring Pk φ α u := by
                    intro u huB
                    dsimp only [mergeColoring]
                    by_cases huP : u ∈ Pk
                    · have huI : u ∈ Ik := hPk_inter ▸ Finset.mem_inter.mpr ⟨huP, huB⟩
                      rw [ite_eq_left huI, ite_eq_left huP, ← hφξ]
                      dsimp only [restrictColoring]; rw [ite_eq_left huI]
                    · have hnuI : u ∉ Ik := fun h =>
                        huP (Finset.mem_inter.mp (hPk_inter.symm ▸ h)).1
                      rw [ite_eq_right hnuI, ite_eq_right huP]
                  have hst1_eq : stateIdx (k + 1) (mergeColoring Ik ξ α) =
                      stateIdx (k + 1) (mergeColoring Pk φ α) := by
                    dsimp only [stateIdx]
                    congr 1
                    funext u
                    dsimp only [restrictColoring]
                    by_cases hu1 : u ∈ iface (k + 1)
                    · rw [ite_eq_left hu1, ite_eq_left hu1, hag_Bk u (hIk1_sub_Bk hu1)]
                    · rw [ite_eq_right hu1, ite_eq_right hu1]
                  have hv_sym : v = stateIdx (k + 1) (mergeColoring Pk φ α) :=
                    hv_eq.symm.trans hst1_eq
                  rw [ite_eq_left hv_sym, hstepForm_eval, Finset.prod_range_succ,
                    hraw_congr k hag_Bk]
                  have hprev_prod : (∏ s ∈ Finset.range k, rawStepVal s φ) =
                      ∏ s ∈ Finset.range k, rawStepVal s (mergeColoring Pk φ α) := by
                    refine Finset.prod_congr rfl fun s hs => ?_
                    refine hraw_congr s fun u hu_s => ?_
                    have huP : u ∈ Pk := (mem_abpPrefCone_iff H Bs u k).mpr
                      ⟨s, Finset.mem_range.mp hs, hu_s⟩
                    dsimp only [mergeColoring]; rw [ite_eq_left huP]
                  rw [hprev_prod]
                  by_cases hk0 : k = 0
                  · subst hk0; simp
                  · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
                    have hpos1 : 0 < k + 1 := Nat.succ_pos k
                    rw [ite_eq_left hpos, ite_eq_right hk0, ite_eq_left hpos1]; ring
                · rw [ite_eq_right (mt (hidx_eq α hα φ).mp hφξ), ite_eq_right hφξ, zero_mul]
              · rw [ite_eq_right hv_eq]
                symm
                refine List.sum_eq_zero fun y hy => ?_
                obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hy
                by_cases hφξ : restrictColoring hn Ik φ = ξ
                · rw [ite_eq_left hφξ]
                  have hag_Bk : ∀ u ∈ Bk, mergeColoring Ik ξ α u = mergeColoring Pk φ α u := by
                    intro u huB
                    dsimp only [mergeColoring]
                    by_cases huP : u ∈ Pk
                    · have huI : u ∈ Ik := hPk_inter ▸ Finset.mem_inter.mpr ⟨huP, huB⟩
                      rw [ite_eq_left huI, ite_eq_left huP, ← hφξ]
                      dsimp only [restrictColoring]; rw [ite_eq_left huI]
                    · have hnuI : u ∉ Ik := fun h =>
                        huP (Finset.mem_inter.mp (hPk_inter.symm ▸ h)).1
                      rw [ite_eq_right hnuI, ite_eq_right huP]
                  have hst1_eq : stateIdx (k + 1) (mergeColoring Ik ξ α) =
                      stateIdx (k + 1) (mergeColoring Pk φ α) := by
                    dsimp only [stateIdx]
                    congr 1
                    funext u
                    dsimp only [restrictColoring]
                    by_cases hu1 : u ∈ iface (k + 1)
                    · rw [ite_eq_left hu1, ite_eq_left hu1, hag_Bk u (hIk1_sub_Bk hu1)]
                    · rw [ite_eq_right hu1, ite_eq_right hu1]
                  have hne_v : v ≠ stateIdx (k + 1) (mergeColoring Pk φ α) :=
                    fun h => hv_eq (hst1_eq.trans h.symm)
                  rw [ite_eq_right hne_v]
                · rw [ite_eq_right hφξ]
            rw [List.map_congr_left hterm_eq, list_swap_sum]
            refine congrArg List.sum (List.map_congr_left fun φ _ => ?_)
            by_cases hφξ : restrictColoring hn Ik φ = ξ
            · simp [hφξ]
            · simp [hφξ]
          rw [List.map_congr_left hlhs_swap, list_swap_sum]
          refine congrArg List.sum (List.map_congr_left fun φ _ => ?_)
          obtain ⟨hnd_Ik, _⟩ := bagColorings_nodup_and_mem hn Ik
          rw [← List.sum_toFinset _ hnd_Ik,
              Finset.sum_eq_single (restrictColoring hn Ik φ)]
          · rw [ite_eq_left rfl]
          · intro ξ _ hne
            exact ite_eq_right hne.symm
          · intro hm
            exact absurd (List.mem_toFinset.mpr (restrictColoring_mem_bagColorings hn Ik φ)) hm
    unfold LinearMonoABP.eval
    dsimp only [A, compileCorePathDecompABP]
    change A.evalLayer x Δ le_rfl 0 = colSubEval H n x
    rw [hlayer_inv Δ le_rfl 0, colSubEval_eq_core_marginal_sum H hn x]
    have hcone_Δ : abpPrefCone H Bs Δ = coreVertSet H := by
      ext v
      rw [mem_abpPrefCone_iff]
      constructor
      · rintro ⟨s, _, hvs⟩
        exact (hstep_bag_info s).2 hvs
      · intro hv_core
        have h1 : 1 ≤ patternDegree H v.val :=
          Nat.le_trans (by decide : 1 ≤ 2) (Finset.mem_filter.mp hv_core).2
        obtain ⟨e, hinc⟩ := (one_le_degree_iff H v).mp h1
        have hv_end : v ∈ edgeCoreEndpts H e := by
          refine Finset.mem_filter.mpr ⟨?_, hv_core⟩
          rcases hinc with hu | hw
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hu))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext hw)))
        obtain ⟨q, hq_mem, hq2⟩ := List.mem_map.mp (hst_mem e)
        obtain ⟨s, hs_lt, rfl⟩ := List.getElem_of_mem hq_mem
        subst hq2
        refine ⟨s, Nat.lt_of_lt_of_le hs_lt (hst_len.symm ▸ hE), ?_⟩
        unfold abpStepBag
        dsimp only
        rw [dite_eq_left hs_lt]
        obtain ⟨hlt, hsub⟩ := hst_valid (st[s]'hs_lt) (List.getElem_mem hs_lt)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hsub hv_end
    rw [hcone_Δ]
    have hpos_Δ : 0 < Δ := hΔ
    have hst_Δ : ∀ φ : Fin H.numV → Fin n, stateIdx Δ φ = 0 := by
      intro φ
      dsimp only [stateIdx, iface, abpIface]
      have hnz : Δ ≠ 0 := by omega
      have hnlt : ¬ (Δ < Δ) := Nat.lt_irrefl Δ
      rw [ite_eq_right hnz, ite_eq_right hnlt]
      have hmem := restrictColoring_mem_bagColorings hn (∅ : Finset (Fin H.numV)) φ
      have hlt1 := listIdxOf_lt_of_mem hmem
      rw [bagColorings_length hn] at hlt1
      simp at hlt1
      exact hlt1
    have hprod_Δ : ∀ φ : Fin H.numV → Fin n,
        (∏ s ∈ Finset.range Δ, rawStepVal s φ) =
          ∏ e : Fin H.edges.length, (edgeLinearForm H hn 1 e φ).eval x := by
      intro φ
      have hst_le : st.length ≤ Δ := hst_len.symm ▸ hE
      obtain ⟨pad, hpad⟩ := Nat.exists_eq_add_of_le hst_le
      rw [hpad, Finset.prod_range_add]
      have htail1 : (∏ i ∈ Finset.range pad, rawStepVal (st.length + i) φ) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        dsimp only [rawStepVal, abpStepEdge?]
        have hnot : ¬ (st.length + i < st.length) := by omega
        rw [dite_eq_right hnot]
      rw [htail1, mul_one]
      let stSnd := st.map Prod.snd
      let fIdx (s : Fin st.length) : Fin H.edges.length := (st[s.val]'s.isLt).2
      have hf_inj : Function.Injective fIdx := by
        intro s₁ s₂ heq
        have hget : (stSnd[s₁.val]'(by dsimp [stSnd]; rw [List.length_map]; exact s₁.isLt)) =
            (stSnd[s₂.val]'(by dsimp [stSnd]; rw [List.length_map]; exact s₂.isLt)) := by
          simpa [stSnd, List.getElem_map] using heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hst_nd).mp hget)
      rw [← Fin.prod_univ_eq_prod_range (fun s => rawStepVal s φ) st.length]
      symm
      refine Finset.prod_nbij'
        (fun e => ⟨listIdxOf stSnd e, by
          have := listIdxOf_lt_of_mem (hst_mem e)
          rwa [List.length_map] at this⟩)
        fIdx
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ => Finset.mem_univ _)
        ?_ ?_ ?_
      · intro e _
        have hg := getElem_listIdxOf (hst_mem e)
        simpa [fIdx, stSnd, List.getElem_map] using hg
      · intro s _
        apply hf_inj
        have hg := getElem_listIdxOf (hst_mem (fIdx s))
        simpa [fIdx, stSnd, List.getElem_map] using hg
      · intro e _
        have hidx_lt : listIdxOf stSnd e < st.length := by
          have := listIdxOf_lt_of_mem (hst_mem e); rwa [List.length_map] at this
        dsimp only [rawStepVal, abpStepEdge?]
        rw [dite_eq_left hidx_lt]
        have hg : (st[listIdxOf stSnd e]'hidx_lt).2 = e := by
          simpa [stSnd, List.getElem_map] using getElem_listIdxOf (hst_mem e)
        rw [hg]
    have hpull : ((bagColorings hn (coreVertSet H)).map fun φ =>
          if 0 = stateIdx Δ φ then
            (if 0 < Δ then (isoScale : S) else 1) * ∏ s ∈ Finset.range Δ, rawStepVal s φ
          else 0).sum =
        (n ^ (H.numV - (nonIsoVertSet H).card) : S) *
          ((bagColorings hn (coreVertSet H)).map fun φ =>
            ∏ e : Fin H.edges.length, (edgeLinearForm H hn 1 e φ).eval x).sum := by
      have hmul_sum : ∀ (c : S) (l : List (Fin H.numV → Fin n)) (g : (Fin H.numV → Fin n) → S),
          c * (l.map g).sum = (l.map fun a => c * g a).sum := by
        intro c l g; induction l with
        | nil => simp
        | cons a tl ih => rw [List.map_cons, List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons]
      rw [hmul_sum]
      refine congrArg List.sum (List.map_congr_left fun φ _ => ?_)
      rw [hst_Δ φ, ite_eq_left rfl, ite_eq_left hpos_Δ, hprod_Δ φ]
      dsimp only [isoScale]; rw [Nat.cast_pow]
    exact hpull
  refine ⟨⟨A, rfl, hA_edges, hA_size, hA_eval⟩, ?_⟩
  let A_hom := mapLinearABPVars (colToHomVarMap H hn) A
  obtain ⟨hl, _, hne, hsz, hev⟩ := mapLinearABPVars_spec (S := S) (colToHomVarMap H hn) A
  refine ⟨A_hom, hl, hne.trans_le hA_edges, hsz.trans_le hA_size, fun y => ?_⟩
  rw [hev y, hA_eval, colSubEval_proj_eq_homEval H hn y]

end PathABPCompiler

/-! ## Section 3: BCC '25 Claim 22 Reduced Parse-Tree Extraction -/

/-- Formal polynomial table `formalPolyBDMonoGates C.gates []` across all gates of `C`. -/
def circGatePolys {N : Nat} (C : BDMonoCirc N) : List (MonoFormalPoly N) :=
  formalPolyBDMonoGates C.gates []

/-- Formal non-negative polynomial `MonoFormalPoly N` computed at wire `w` of `C`. -/
def circWirePoly {N : Nat} (C : BDMonoCirc N) (w : BDMonoWire N) : MonoFormalPoly N :=
  w.formalPoly (circGatePolys C)

/-- Product-depth table `gateProdDepths C.gates []` across all gates of `C`. -/
def circGateDepths {N : Nat} (C : BDMonoCirc N) : List Nat :=
  gateProdDepths C.gates []

/-- Product-depth of wire `w` in `C`. -/
def circWireDepth {N : Nat} (C : BDMonoCirc N) (w : BDMonoWire N) : Nat :=
  w.prodDepth (circGateDepths C)

section ParseTreeHelpers

private theorem sumFormalPolys_mem_supp {N : Nat} {m : Monomial N} :
    ∀ {ts : List (Nat × MonoFormalPoly N)},
      m ∈ (BDMonoGate.sumFormalPolys ts).supp ↔
        ∃ p ∈ ts, 0 < p.1 ∧ m ∈ p.2.supp
  | [] => by simp [BDMonoGate.sumFormalPolys, MonoFormalPoly.zeroPoly]
  | (c, P) :: rest => by
      dsimp only [BDMonoGate.sumFormalPolys, MonoFormalPoly.addPoly]
      rw [Finset.mem_union, sumFormalPolys_mem_supp]
      constructor
      · rintro (h1 | ⟨q, hq, hqc, hqm⟩)
        · unfold BDMonoGate.scaleFormalPoly at h1
          by_cases hc : c = 0
          · rw [ite_eq_left hc] at h1; simp [MonoFormalPoly.zeroPoly] at h1
          · rw [ite_eq_right hc] at h1
            exact ⟨(c, P), List.mem_cons_self, Nat.pos_of_ne_zero hc, h1⟩
        · exact ⟨q, List.mem_cons_of_mem _ hq, hqc, hqm⟩
      · rintro ⟨q, hq, hqc, hqm⟩
        rcases List.mem_cons.mp hq with rfl | htl
        · left
          unfold BDMonoGate.scaleFormalPoly
          have hc : c ≠ 0 := Nat.ne_of_gt hqc
          rw [ite_eq_right hc]
          exact hqm
        · exact Or.inr ⟨q, htl, hqc, hqm⟩

private theorem prodFormalPolys_supp {N : Nat} :
    ∀ (fs : List (MonoFormalPoly N)),
      (BDMonoGate.prodFormalPolys fs).supp = factorListSupp (fs.map MonoFormalPoly.supp)
  | [] => rfl
  | P :: rest => by
      dsimp only [BDMonoGate.prodFormalPolys, MonoFormalPoly.mulPoly, List.map, factorListSupp]
      rw [prodFormalPolys_supp rest]

private theorem formalPolyBDMonoGates_length {N : Nat} :
    ∀ (gs : List (BDMonoGate N)) (acc : List (MonoFormalPoly N)),
      (formalPolyBDMonoGates gs acc).length = acc.length + gs.length
  | [], acc => by simp [formalPolyBDMonoGates]
  | g :: gs, acc => by
      change (formalPolyBDMonoGates gs (acc ++ [g.formalPoly acc])).length =
        acc.length + (gs.length + 1)
      rw [formalPolyBDMonoGates_length gs (acc ++ [g.formalPoly acc]),
        List.length_append, List.length_singleton]
      omega

private theorem formalPolyBDMonoGates_prefix {N : Nat} :
    ∀ (gs : List (BDMonoGate N)) (acc : List (MonoFormalPoly N)),
      ∃ tail, formalPolyBDMonoGates gs acc = acc ++ tail
  | [], acc => ⟨[], (List.append_nil acc).symm⟩
  | g :: gs, acc => by
      obtain ⟨t, ht⟩ := formalPolyBDMonoGates_prefix gs (acc ++ [g.formalPoly acc])
      exact ⟨g.formalPoly acc :: t, by
        change formalPolyBDMonoGates gs (acc ++ [g.formalPoly acc]) = _
        rw [ht, List.append_assoc]; rfl⟩

private theorem bdWire_formalPoly_append_of_valid {N : Nat}
    (ps₁ ps₂ : List (MonoFormalPoly N)) :
    ∀ {w : BDMonoWire N}, w.valid ps₁.length = true →
      w.formalPoly (ps₁ ++ ps₂) = w.formalPoly ps₁
  | .constNat _, _ => rfl
  | .var _, _ => rfl
  | .gate idx, h => by
      simp only [BDMonoWire.valid, decide_eq_true_eq] at h
      dsimp only [BDMonoWire.formalPoly]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem circGate_formalPoly_at {N : Nat} {C : BDMonoCirc N} (hwf : C.WellFormed)
    {idx : Nat} (hidx : idx < C.gates.length) :
    circWirePoly C (.gate idx) = (C.gates[idx]'hidx).formalPoly (circGatePolys C) := by
  have hsplit : C.gates = C.gates.take idx ++ (C.gates[idx]'hidx :: C.gates.drop (idx + 1)) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  unfold circWirePoly circGatePolys
  have hfold : formalPolyBDMonoGates C.gates [] =
      formalPolyBDMonoGates (C.gates[idx]'hidx :: C.gates.drop (idx + 1))
        (formalPolyBDMonoGates (C.gates.take idx) []) := by
    conv_lhs => rw [hsplit]
    unfold formalPolyBDMonoGates
    rw [List.foldl_append]
  let pre := formalPolyBDMonoGates (C.gates.take idx) []
  have hpre_len : pre.length = idx := by
    dsimp only [pre]
    rw [formalPolyBDMonoGates_length, List.length_nil, Nat.zero_add,
      List.length_take_of_le (Nat.le_of_lt hidx)]
  obtain ⟨tail, htail⟩ :=
    formalPolyBDMonoGates_prefix (C.gates.drop (idx + 1)) (pre ++ [(C.gates[idx]'hidx).formalPoly pre])
  have hall : formalPolyBDMonoGates C.gates [] =
      pre ++ ((C.gates[idx]'hidx).formalPoly pre :: tail) := by
    rw [hfold]
    change formalPolyBDMonoGates (C.gates.drop (idx + 1))
      (pre ++ [(C.gates[idx]'hidx).formalPoly pre]) = _
    rw [htail, List.append_assoc]; rfl
  rw [hall]
  dsimp only [BDMonoWire.formalPoly]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpre_len]),
    hpre_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hg_val : (C.gates[idx]'hidx).valid idx = true := hwf.2 idx hidx
  cases hg : C.gates[idx]'hidx with
  | add terms =>
      rw [hg] at hg_val
      dsimp only [BDMonoGate.formalPoly]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have hpv : p.2.valid pre.length = true := by
        rw [hpre_len]
        simp only [BDMonoGate.valid, List.all_eq_true] at hg_val
        exact hg_val p hp
      rw [bdWire_formalPoly_append_of_valid pre _ hpv]
  | mul ws =>
      rw [hg] at hg_val
      dsimp only [BDMonoGate.formalPoly]
      congr 1
      refine List.map_congr_left fun w' hw' => ?_
      have hwv : w'.valid pre.length = true := by
        rw [hpre_len]
        simp only [BDMonoGate.valid, List.all_eq_true] at hg_val
        exact hg_val w' hw'
      rw [bdWire_formalPoly_append_of_valid pre _ hwv]

private theorem circGate_prodDepth_at {N : Nat} {C : BDMonoCirc N} (hwf : C.WellFormed)
    {idx : Nat} (hidx : idx < C.gates.length) :
    circWireDepth C (.gate idx) = (C.gates[idx]'hidx).prodDepth (circGateDepths C) ∧
    (C.IsSkewProd → (C.gates[idx]'hidx).isSkewAt (circGateDepths C) = true) := by
  have hsplit : C.gates = C.gates.take idx ++ (C.gates[idx]'hidx :: C.gates.drop (idx + 1)) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  let pre := gateProdDepths (C.gates.take idx) []
  have hpre_p : IsGatePrefix (C.gates.take idx) C.gates :=
    ⟨C.gates[idx]'hidx :: C.gates.drop (idx + 1), hsplit⟩
  have hpre_len : (C.gates.take idx).length = idx :=
    List.length_take_of_le (Nat.le_of_lt hidx)
  have hg_val : (C.gates[idx]'hidx).valid idx = true := hwf.2 idx hidx
  have hfold_d : circGateDepths C =
      gateProdDepths (C.gates.drop (idx + 1)) (pre ++ [(C.gates[idx]'hidx).prodDepth pre]) := by
    unfold circGateDepths
    conv_lhs => rw [hsplit]
    unfold gateProdDepths
    rw [List.foldl_append]
    rfl
  have hpre_dlen : pre.length = idx := by
    have hlen_g : ∀ (gs : List (BDMonoGate N)) (acc : List Nat),
        (gateProdDepths gs acc).length = acc.length + gs.length := by
      intro gs; induction gs with
      | nil => intro acc; simp [gateProdDepths]
      | cons g tl ih =>
          intro acc
          change (gateProdDepths tl (acc ++ [g.prodDepth acc])).length = _
          rw [ih]; simp; omega
    dsimp only [pre]; rw [hlen_g, List.length_nil, Nat.zero_add, hpre_len]
  have htail_d : ∃ tail, gateProdDepths (C.gates.drop (idx + 1))
      (pre ++ [(C.gates[idx]'hidx).prodDepth pre]) =
      pre ++ ((C.gates[idx]'hidx).prodDepth pre :: tail) := by
    have go : ∀ (gs : List (BDMonoGate N)) (acc : List Nat),
        ∃ t, gateProdDepths gs acc = acc ++ t := by
      intro gs; induction gs with
      | nil => intro acc; exact ⟨[], (List.append_nil acc).symm⟩
      | cons g tl ih =>
          intro acc
          obtain ⟨t, ht⟩ := ih (acc ++ [g.prodDepth acc])
          exact ⟨g.prodDepth acc :: t, by
            change gateProdDepths tl (acc ++ [g.prodDepth acc]) = _
            rw [ht, List.append_assoc]; rfl⟩
    obtain ⟨t, ht⟩ := go (C.gates.drop (idx + 1)) (pre ++ [(C.gates[idx]'hidx).prodDepth pre])
    exact ⟨t, by rw [ht, List.append_assoc]; rfl⟩
  obtain ⟨tail, htail⟩ := htail_d
  have hwire_eq : ∀ w' : BDMonoWire N, w'.valid idx = true →
      w'.prodDepth (circGateDepths C) = w'.prodDepth pre := by
    intro w' hw'
    exact hpre_p.wire_prodDepth (hpre_len.symm ▸ hw')
  refine ⟨?_, ?_⟩
  · unfold circWireDepth
    conv_lhs => rw [hfold_d, htail]
    dsimp only [BDMonoWire.prodDepth]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hpre_dlen]),
      hpre_dlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    cases hg : C.gates[idx]'hidx with
    | add terms =>
        rw [hg] at hg_val
        dsimp only [BDMonoGate.prodDepth]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        simp only [BDMonoGate.valid, List.all_eq_true] at hg_val
        exact (hwire_eq p.2 (hg_val p hp)).symm
    | mul ws =>
        rw [hg] at hg_val
        dsimp only [BDMonoGate.prodDepth]
        congr 2
        refine List.map_congr_left fun w' hw' => ?_
        simp only [BDMonoGate.valid, List.all_eq_true] at hg_val
        exact (hwire_eq w' (hg_val w' hw')).symm
  · intro hskew
    unfold BDMonoCirc.IsSkewProd at hskew
    have hsk_app : ∀ (gs₁ gs₂ : List (BDMonoGate N)) (ds : List Nat),
        gatesAreSkew (gs₁ ++ gs₂) ds =
          (gatesAreSkew gs₁ ds && gatesAreSkew gs₂ (gateProdDepths gs₁ ds)) := by
      intro gs₁; induction gs₁ with
      | nil => intro gs₂ ds; simp [gatesAreSkew, gateProdDepths]
      | cons g tl ih =>
          intro gs₂ ds
          dsimp only [List.cons_append, gatesAreSkew]
          rw [ih gs₂ (ds ++ [g.prodDepth ds]), Bool.and_assoc]
          rfl
    conv at hskew => rw [hsplit, hsk_app]
    have hmid : (C.gates[idx]'hidx).isSkewAt pre = true := by
      have h2 := (Bool.and_eq_true_iff.mp hskew).2
      dsimp only [gatesAreSkew] at h2
      exact (Bool.and_eq_true_iff.mp h2).1
    cases hg : C.gates[idx]'hidx with
    | add _ => rfl
    | mul ws =>
        rw [hg] at hg_val hmid
        dsimp only [BDMonoGate.isSkewAt] at hmid ⊢
        have hfeq : (ws.filter fun w' => decide (0 < w'.prodDepth (circGateDepths C))) =
            (ws.filter fun w' => decide (0 < w'.prodDepth pre)) := by
          refine List.filter_congr fun w' hw' => ?_
          simp only [BDMonoGate.valid, List.all_eq_true] at hg_val
          rw [hwire_eq w' (hg_val w' hw')]
        rwa [hfeq]

end ParseTreeHelpers

/-- Reduced monotone parse tree of `BDMonoCirc N` (BCC '25 Definition 9: `+` gates elided,
internal nodes correspond to `.mul` gates `idx`, leaves correspond to degree-`≤ 1` inputs). -/
inductive ReducedParseTree (N : Nat) where
  -- Input leaf carrying degree-`≤ 1` monomial `m` (`0` or `Monomial.single i`).
  | leaf (m : Monomial N)
  -- Multiplication gate `idx` multiplying reduced parse subtrees `children`.
  | mul (idx : Nat) (children : List (ReducedParseTree N))

namespace ReducedParseTree

/-- True iff the root of a `ReducedParseTree` is a `.mul` gate node. -/
def isMul {N : Nat} : ReducedParseTree N → Bool
  | .leaf _ => false
  | .mul _ _ => true

mutual
  /-- Monomial `Monomial N` computed by a `ReducedParseTree N`. -/
  def monom {N : Nat} : ReducedParseTree N → Monomial N
    | .leaf m => m
    | .mul _ cs => listMonomSum cs

  /-- Sum of `monom` across a list of child `ReducedParseTree N`s. -/
  def listMonomSum {N : Nat} : List (ReducedParseTree N) → Monomial N
    | [] => 0
    | c :: cs => c.monom + listMonomSum cs
end

mutual
  /-- Structural validity of a `ReducedParseTree N` inside `C : BDMonoCirc N` under an enclosing
  wire support `outerSupp` and product-depth budget `maxD`. -/
  def ValidIn {N : Nat} (C : BDMonoCirc N) (outerSupp : Finset (Monomial N))
      (maxD : Nat) : ReducedParseTree N → Prop
    | .leaf m => m ∈ outerSupp ∧ (m = 0 ∨ ∃ i : Fin N, m = Monomial.single i)
    | .mul idx cs =>
        ∃ (hlt : idx < C.gates.length) (ws : List (BDMonoWire N)),
          C.gates[idx]'hlt = .mul ws ∧
          (circWirePoly C (.gate idx)).supp ⊆ outerSupp ∧
          circWireDepth C (.gate idx) ≤ maxD ∧
          ListValidChildren C ws cs

  /-- Pairwise alignment between `.mul` factor wires `ws` and child parse trees `cs`. -/
  def ListValidChildren {N : Nat} (C : BDMonoCirc N) :
      List (BDMonoWire N) → List (ReducedParseTree N) → Prop
    | [], [] => True
    | w :: ws, c :: cs =>
        c.monom ∈ (circWirePoly C w).supp ∧
        (c.isMul = true → 0 < circWireDepth C w) ∧
        ValidIn C (circWirePoly C w).supp (circWireDepth C w) c ∧
        ListValidChildren C ws cs
    | _, _ => False
end

/-- Monotonicity of `ValidIn` under widening `outerSupp` and `maxD`. -/
theorem ValidIn.mono {N : Nat} {C : BDMonoCirc N} {S₁ S₂ : Finset (Monomial N)}
    {d₁ d₂ : Nat} (hS : S₁ ⊆ S₂) (hd : d₁ ≤ d₂) :
    ∀ {τ : ReducedParseTree N}, ValidIn C S₁ d₁ τ → ValidIn C S₂ d₂ τ
  | .leaf _, ⟨hm, hkind⟩ => ⟨hS hm, hkind⟩
  | .mul _ _, ⟨hlt, ws, hg, hsub, hpd, hch⟩ =>
      ⟨hlt, ws, hg, Finset.Subset.trans hsub hS, Nat.le_trans hpd hd, hch⟩

end ReducedParseTree

section ParseTreeExtraction

private theorem extract_wire_parseTree {N : Nat} {C : BDMonoCirc N} (hwf : C.WellFormed) :
    ∀ (bound : Nat), bound ≤ C.gates.length →
      ∀ (w : BDMonoWire N), w.valid bound = true →
        ∀ m ∈ (circWirePoly C w).supp,
          ∃ τ : ReducedParseTree N,
            τ.monom = m ∧
            (τ.isMul = true → 0 < circWireDepth C w) ∧
            τ.ValidIn C (circWirePoly C w).supp (circWireDepth C w) := by
  intro bound
  induction bound using Nat.strong_induction_on with
  | h bound ih =>
      intro hbound w hw m hm
      cases w with
      | constNat c =>
          have hm' : m ∈ (if c = 0 then (∅ : Finset (Monomial N)) else {0}) := hm
          by_cases hc : c = 0
          · rw [ite_eq_left hc] at hm'; simp at hm'
          · rw [ite_eq_right hc] at hm'
            have hm0 : m = 0 := Finset.mem_singleton.mp hm'
            subst hm0
            exact ⟨.leaf 0, rfl, (fun h => nomatch h), ⟨hm, Or.inl rfl⟩⟩
      | var i =>
          have hm' : m ∈ ({Monomial.single i} : Finset (Monomial N)) := hm
          have hmi : m = Monomial.single i := Finset.mem_singleton.mp hm'
          subst hmi
          exact ⟨.leaf (Monomial.single i), rfl, (fun h => nomatch h), ⟨hm, Or.inr ⟨i, rfl⟩⟩⟩
      | gate idx =>
          have hidx_b : idx < bound := of_decide_eq_true hw
          have hidx_lt : idx < C.gates.length := Nat.lt_of_lt_of_le hidx_b hbound
          have hfp_eq := circGate_formalPoly_at hwf hidx_lt
          have hpd_eq := (circGate_prodDepth_at hwf hidx_lt).1
          have hg_val : (C.gates[idx]'hidx_lt).valid idx = true := hwf.2 idx hidx_lt
          rw [hfp_eq] at hm
          cases hg : C.gates[idx]'hidx_lt with
          | add terms =>
              rw [hg] at hm hg_val
              dsimp only [BDMonoGate.formalPoly] at hm
              obtain ⟨q, hq, hqc, hqm⟩ := sumFormalPolys_mem_supp.mp hm
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
              have hp_val : p.2.valid idx = true := by
                simp only [BDMonoGate.valid, List.all_eq_true] at hg_val
                exact hg_val p hp
              obtain ⟨τ, hτ_m, hτ_pos, hτ_val⟩ :=
                ih idx hidx_b (Nat.le_of_lt hidx_lt) p.2 hp_val m hqm
              have hsub_supp : (circWirePoly C p.2).supp ⊆ (circWirePoly C (.gate idx)).supp := by
                intro m' hm'
                rw [hfp_eq, hg]
                dsimp only [BDMonoGate.formalPoly]
                exact sumFormalPolys_mem_supp.mpr
                  ⟨(p.1, circWirePoly C p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, hqc, hm'⟩
              have hle_pd : circWireDepth C p.2 ≤ circWireDepth C (.gate idx) := by
                rw [hpd_eq, hg]
                dsimp only [BDMonoGate.prodDepth]
                have hmem_d : circWireDepth C p.2 ∈
                    terms.map (fun r => r.2.prodDepth (circGateDepths C)) :=
                  List.mem_map.mpr ⟨p, hp, rfl⟩
                have go : ∀ (l : List Nat), circWireDepth C p.2 ∈ l →
                    circWireDepth C p.2 ≤ l.foldr max 0 := by
                  intro l; induction l with
                  | nil => intro h; nomatch h
                  | cons x xs ih_l =>
                      intro h
                      rcases List.mem_cons.mp h with rfl | htl
                      · exact Nat.le_max_left _ _
                      · exact Nat.le_trans (ih_l htl) (Nat.le_max_right _ _)
                exact go _ hmem_d
              exact ⟨τ, hτ_m, fun h => Nat.lt_of_lt_of_le (hτ_pos h) hle_pd,
                hτ_val.mono hsub_supp hle_pd⟩
          | mul ws =>
              rw [hg] at hm hg_val
              dsimp only [BDMonoGate.formalPoly] at hm
              rw [prodFormalPolys_supp, List.map_map] at hm
              have hws_val : ∀ w' ∈ ws, w'.valid idx = true := by
                simp only [BDMonoGate.valid, List.all_eq_true] at hg_val
                exact hg_val
              have hbuild : ∀ (fs : List (BDMonoWire N)),
                  (∀ w' ∈ fs, w'.valid idx = true) →
                  ∀ m_f ∈ factorListSupp (fs.map fun w' => (circWirePoly C w').supp),
                    ∃ cs : List (ReducedParseTree N),
                      ReducedParseTree.listMonomSum cs = m_f ∧
                      ReducedParseTree.ListValidChildren C fs cs := by
                intro fs
                induction fs with
                | nil =>
                    intro _ m_f hm_f
                    have hm0 : m_f = 0 := Finset.mem_singleton.mp hm_f
                    subst hm0
                    exact ⟨[], rfl, trivial⟩
                | cons w' rest ihfs =>
                    intro hfs_v m_f hm_f
                    dsimp only [List.map, factorListSupp] at hm_f
                    obtain ⟨a, ha, b, hb, rfl⟩ := mem_minkowskiSum.mp hm_f
                    obtain ⟨τ₁, h1_m, h1_pos, h1_val⟩ :=
                      ih idx hidx_b (Nat.le_of_lt hidx_lt) w'
                        (hfs_v w' List.mem_cons_self) a ha
                    obtain ⟨cs_r, hr_m, hr_val⟩ :=
                      ihfs (fun w'' hw'' => hfs_v w'' (List.mem_cons_of_mem w' hw'')) b hb
                    refine ⟨τ₁ :: cs_r, ?_, ⟨h1_m.symm ▸ ha, h1_pos, h1_val, hr_val⟩⟩
                    dsimp only [ReducedParseTree.listMonomSum]
                    rw [h1_m, hr_m]
              obtain ⟨cs, hcs_m, hcs_val⟩ := hbuild ws hws_val m hm
              have hpos_mul : 0 < circWireDepth C (.gate idx) := by
                rw [hpd_eq, hg]
                dsimp only [BDMonoGate.prodDepth]
                omega
              exact ⟨.mul idx cs, hcs_m, fun _ => hpos_mul,
                ⟨hidx_lt, ws, hg, Finset.Subset.refl _, le_rfl, hcs_val⟩⟩

/-- Active pattern-edge set `E(τ) = {e ∈ E(H) | 0 < lhomBlockExp H n τ.monom e}` of a parse subtree. -/
def parseActiveEdges (H : PatternGraph) (n : Nat)
    (τ : ReducedParseTree (lhomNumVars H n)) : Finset (Fin H.edges.length) :=
  Finset.univ.filter fun e => 0 < lhomBlockExp H n τ.monom e

/-- Core (`deg ≥ 2`) boundary `coreVertSet H ∩ patternBoundaryVerts H A` of an edge subset `A`. -/
def boundaryCore (H : PatternGraph) (A : Finset (Fin H.edges.length)) : Finset (Fin H.numV) :=
  coreVertSet H ∩ patternBoundaryVerts H A

/-- Closed-form Claim 22 bag `X(ν) = boundaryCore H (E(ν)) ∪ ⋃_{ch ∈ cs} boundaryCore H (E(ch))`
at a `.mul idx cs` node `ν`. -/
def parseNodeBag (H : PatternGraph) (n : Nat) (idx : Nat)
    (cs : List (ReducedParseTree (lhomNumVars H n))) : Finset (Fin H.numV) :=
  cs.foldr (fun ch acc => boundaryCore H (parseActiveEdges H n ch) ∪ acc)
    (boundaryCore H (parseActiveEdges H n (.mul idx cs)))

mutual
  /-- Extract the Claim 22 `RootedBagTree (Fin H.numV)` from a `ReducedParseTree`, keeping `.mul`
  nodes with bag `parseNodeBag` and dropping degree-`≤ 1` input leaves (Claim 22 Step 3). -/
  def toCoreBagTree (H : PatternGraph) (n : Nat) :
      ReducedParseTree (lhomNumVars H n) → RootedBagTree (Fin H.numV)
    | .leaf _ => .node ∅ []
    | .mul idx cs => .node (parseNodeBag H n idx cs) (listToCoreBagTrees H n cs)

  /-- Filter-map child `ReducedParseTree`s keeping strictly `.mul` subtrees. -/
  def listToCoreBagTrees (H : PatternGraph) (n : Nat) :
      List (ReducedParseTree (lhomNumVars H n)) → List (RootedBagTree (Fin H.numV))
    | [] => []
    | .leaf _ :: cs => listToCoreBagTrees H n cs
    | .mul idx gcs :: cs =>
        toCoreBagTree H n (.mul idx gcs) :: listToCoreBagTrees H n cs
end

/-- Membership characterization for `parseNodeBag H n idx cs`. -/
theorem mem_parseNodeBag_iff (H : PatternGraph) (n : Nat) (idx : Nat)
    (cs : List (ReducedParseTree (lhomNumVars H n))) (v : Fin H.numV) :
    v ∈ parseNodeBag H n idx cs ↔
      v ∈ boundaryCore H (parseActiveEdges H n (.mul idx cs)) ∨
      ∃ ch ∈ cs, v ∈ boundaryCore H (parseActiveEdges H n ch) := by
  unfold parseNodeBag
  have hfold : ∀ (ys : List (ReducedParseTree (lhomNumVars H n)))
      (init : Finset (Fin H.numV)),
      v ∈ ys.foldr (fun ch acc => boundaryCore H (parseActiveEdges H n ch) ∪ acc) init ↔
        v ∈ init ∨ ∃ ch ∈ ys, v ∈ boundaryCore H (parseActiveEdges H n ch) := by
    intro ys init
    induction ys with
    | nil => simp
    | cons ch tl ih =>
        dsimp only [List.foldr]
        rw [Finset.mem_union, ih]
        simp only [List.mem_cons, exists_eq_or_imp]
        tauto
  exact hfold cs _

/-- `lhomBlockExp` of `ReducedParseTree.listMonomSum cs` equals the sum of child block exponents. -/
theorem lhomBlockExp_listMonomSum (H : PatternGraph) (n : Nat)
    (e : Fin H.edges.length) :
    ∀ cs : List (ReducedParseTree (lhomNumVars H n)),
      lhomBlockExp H n (ReducedParseTree.listMonomSum cs) e =
        (cs.map fun ch => lhomBlockExp H n ch.monom e).sum
  | [] => lhomBlockExp_zero H n e
  | ch :: cs => by
      dsimp only [ReducedParseTree.listMonomSum, List.map, List.sum_cons]
      rw [lhomBlockExp_add, lhomBlockExp_listMonomSum H n e cs]

private theorem list_sum_le_one_disjoint {α : Type} :
    ∀ {l : List α} {f : α → Nat}, (l.map f).sum ≤ 1 →
      (∀ a ∈ l, f a ≤ 1) ∧
      (∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length),
        i ≠ j → 0 < f (l[i]'hi) → f (l[j]'hj) = 0)
  | [], _, _ => ⟨(fun _ h => nomatch h), fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | x :: xs, f, hsum => by
      dsimp only [List.map, List.sum_cons] at hsum
      obtain ⟨hle_tl, hdisj_tl⟩ := list_sum_le_one_disjoint (f := f) (l := xs) (by omega)
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | htl
        · omega
        · exact hle_tl a htl
      · intro i j hi hj hij hfi
        have hpos_sum : ∀ {ys : List α} (k : Nat) (hk : k < ys.length),
            f (ys[k]'hk) ≤ (ys.map f).sum := by
          intro ys; induction ys with
          | nil => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
          | cons y ytl ihy =>
              intro k hk
              cases k with
              | zero => dsimp [List.map, List.sum_cons]; omega
              | succ k' =>
                  have := ihy k' (Nat.lt_of_succ_lt_succ hk)
                  dsimp [List.map, List.sum_cons]; omega
        cases i with
        | zero =>
            cases j with
            | zero => exact absurd rfl hij
            | succ j' =>
                have hj' := hpos_sum j' (Nat.lt_of_succ_lt_succ hj)
                dsimp at hfi ⊢; omega
        | succ i' =>
            cases j with
            | zero =>
                have hi' := hpos_sum i' (Nat.lt_of_succ_lt_succ hi)
                dsimp at hfi ⊢; omega
            | succ j' =>
                exact hdisj_tl i' j' (Nat.lt_of_succ_lt_succ hi)
                  (Nat.lt_of_succ_lt_succ hj) (fun h => hij (congrArg Nat.succ h)) hfi

private theorem leaf_activeEdges_card_le_one (H : PatternGraph) (n : Nat)
    {m : Monomial (lhomNumVars H n)}
    (hleaf : m = 0 ∨ ∃ i : Fin (lhomNumVars H n), m = Monomial.single i) :
    (parseActiveEdges H n (.leaf m)).card ≤ 1 := by
  rcases hleaf with rfl | ⟨i, rfl⟩
  · have hemp : parseActiveEdges H n (.leaf 0) = ∅ := by
      ext e; simp [parseActiveEdges, ReducedParseTree.monom, lhomBlockExp_zero]
    rw [hemp]; simp
  · by_cases hn : 0 < n
    · have hsub : parseActiveEdges H n (.leaf (Monomial.single i)) ⊆ {lhomEdgeOfIdx H n i} := by
        intro e he
        have he_pos : 0 < lhomBlockExp H n (Monomial.single i) e :=
          (Finset.mem_filter.mp he).2
        rw [← lhomVarIdx_eta H n hn i, lhomBlockExp_single] at he_pos
        by_cases hee : e = lhomEdgeOfIdx H n i
        · exact Finset.mem_singleton.mpr hee
        · rw [ite_eq_right hee] at he_pos; omega
      exact Nat.le_trans (Finset.card_le_card hsub) (by simp)
    · have hn0 : n = 0 := by omega
      subst hn0
      exact Fin.elim0 (⟨i.val, by simpa [lhomNumVars] using i.isLt⟩ : Fin 0)

private theorem mem_boundaryCore_singleton (H : PatternGraph) (e : Fin H.edges.length)
    {v : Fin H.numV} (hv_core : v ∈ coreVertSet H) (hinc : patternIncEdge H e v) :
    v ∈ boundaryCore H ({e} : Finset (Fin H.edges.length)) := by
  have hdeg2 : 2 ≤ patternDegree H v.val := (Finset.mem_filter.mp hv_core).2
  obtain ⟨e₁, e₂, hne, hinc1, hinc2⟩ := (two_le_degree_iff H v).mp hdeg2
  refine Finset.mem_inter.mpr ⟨hv_core, ?_⟩
  simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  by_cases he1 : e₁ = e
  · exact ⟨⟨e, rfl, hinc⟩, ⟨e₂, fun h2 => hne (he1.trans h2.symm), hinc2⟩⟩
  · exact ⟨⟨e, rfl, hinc⟩, ⟨e₁, he1, hinc1⟩⟩

mutual
  private theorem toCoreBagTree_height_isPath {N : Nat} (H : PatternGraph) (n : Nat)
      (hN : N = lhomNumVars H n) {C : BDMonoCirc (lhomNumVars H n)} (hwf : C.WellFormed) :
      ∀ {τ : ReducedParseTree (lhomNumVars H n)} {S : Finset (Monomial (lhomNumVars H n))}
        {maxD : Nat},
        τ.isMul = true →
        τ.ValidIn C S maxD →
        (toCoreBagTree H n τ).height ≤ maxD ∧
        (C.IsSkewProd → (toCoreBagTree H n τ).IsPath)
    | .leaf _, _, _, hmul, _ => nomatch hmul
    | .mul idx cs, _, maxD, _, ⟨hlt, ws, hg, _, hpd, hch⟩ => by
        obtain ⟨hpd_at, hsk_at⟩ := circGate_prodDepth_at hwf hlt
        rw [hg] at hpd_at hsk_at
        dsimp only [BDMonoGate.prodDepth] at hpd_at
        obtain ⟨hh_cs, hlen_cs, hpath_cs⟩ :=
          listToCoreBagTrees_height_isPath H n hN hwf ws cs hch
        refine ⟨?_, ?_⟩
        · dsimp only [toCoreBagTree, RootedBagTree.height]
          exact Nat.le_trans (Nat.add_le_add_left hh_cs 1) (hpd_at ▸ hpd)
        · intro hskew
          have hflt_le1 : ((ws.filter fun w' => decide (0 < circWireDepth C w')).length) ≤ 1 :=
            of_decide_eq_true (hsk_at hskew)
          exact ⟨Nat.le_trans hlen_cs hflt_le1, hpath_cs hskew⟩

  private theorem listToCoreBagTrees_height_isPath {N : Nat} (H : PatternGraph) (n : Nat)
      (hN : N = lhomNumVars H n) {C : BDMonoCirc (lhomNumVars H n)} (hwf : C.WellFormed) :
      ∀ (ws : List (BDMonoWire (lhomNumVars H n)))
        (cs : List (ReducedParseTree (lhomNumVars H n))),
        ReducedParseTree.ListValidChildren C ws cs →
        RootedBagTree.listMaxHeight (listToCoreBagTrees H n cs) ≤
          (ws.map (circWireDepth C)).foldr max 0 ∧
        (listToCoreBagTrees H n cs).length ≤
          (ws.filter fun w' => decide (0 < circWireDepth C w')).length ∧
        (C.IsSkewProd → RootedBagTree.ListIsPath (listToCoreBagTrees H n cs))
    | [], [], _ => ⟨le_rfl, le_rfl, fun _ => trivial⟩
    | [], _ :: _, h => nomatch h
    | _ :: _, [], h => nomatch h
    | w :: ws, .leaf _ :: cs, ⟨_, _, _, hrest⟩ => by
        obtain ⟨hh, hlen, hp⟩ := listToCoreBagTrees_height_isPath H n hN hwf ws cs hrest
        dsimp only [listToCoreBagTrees, List.map, List.foldr]
        rw [List.filter_cons]
        refine ⟨Nat.le_trans hh (Nat.le_max_right _ _), ?_, hp⟩
        split_ifs
        · exact Nat.le_succ_of_le hlen
        · exact hlen
    | w :: ws, .mul idx gcs :: cs, ⟨_, hpos_imp, hval_c, hrest⟩ => by
        obtain ⟨hh_c, hp_c⟩ :=
          toCoreBagTree_height_isPath H n hN hwf (τ := .mul idx gcs) rfl hval_c
        obtain ⟨hh_r, hlen_r, hp_r⟩ := listToCoreBagTrees_height_isPath H n hN hwf ws cs hrest
        have hpos_w : decide (0 < circWireDepth C w) = true := decide_eq_true (hpos_imp rfl)
        dsimp only [listToCoreBagTrees, RootedBagTree.listMaxHeight, List.map, List.foldr]
        rw [List.filter_cons, ite_eq_left hpos_w, List.length_cons, List.length_cons]
        exact ⟨max_le_max hh_c hh_r, Nat.succ_le_succ hlen_r,
          fun hsk => ⟨hp_c hsk, hp_r hsk⟩⟩
end

mutual
  private theorem toCoreBagTree_cone_inc (H : PatternGraph) (n : Nat) :
      ∀ {τ : ReducedParseTree (lhomNumVars H n)} {v : Fin H.numV},
        v ∈ (toCoreBagTree H n τ).cone →
          v ∈ coreVertSet H ∧ ∃ e ∈ parseActiveEdges H n τ, patternIncEdge H e v
    | .leaf _, _, hv => by simp [toCoreBagTree, RootedBagTree.cone, RootedBagTree.listCone] at hv
    | .mul idx cs, v, hv => by
        dsimp only [toCoreBagTree, RootedBagTree.cone] at hv
        rcases Finset.mem_union.mp hv with hbag | hcs
        · rw [mem_parseNodeBag_iff] at hbag
          rcases hbag with hself | ⟨ch, hch_mem, hch_b⟩
          · obtain ⟨hvc, hpb⟩ := Finset.mem_inter.mp hself
            simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hpb
            exact ⟨hvc, hpb.1⟩
          · obtain ⟨hvc, hpb⟩ := Finset.mem_inter.mp hch_b
            simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hpb
            obtain ⟨e, he_ch, hinc⟩ := hpb.1
            have he_parent : e ∈ parseActiveEdges H n (.mul idx cs) := by
              simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_ch ⊢
              dsimp only [ReducedParseTree.monom]
              rw [lhomBlockExp_listMonomSum]
              have hle : lhomBlockExp H n ch.monom e ≤
                  (cs.map fun c => lhomBlockExp H n c.monom e).sum := by
                clear * - hch_mem
                induction cs with
                | nil => nomatch hch_mem
                | cons hd tl ih =>
                    dsimp only [List.map, List.sum_cons]
                    rcases List.mem_cons.mp hch_mem with rfl | htl
                    · omega
                    · have := ih htl; omega
              omega
            exact ⟨hvc, e, he_parent, hinc⟩
        · obtain ⟨hvc, ch, hch_mem, e, he_ch, hinc⟩ := listToCoreBagTrees_cone_inc H n hcs
          have he_parent : e ∈ parseActiveEdges H n (.mul idx cs) := by
            simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_ch ⊢
            dsimp only [ReducedParseTree.monom]
            rw [lhomBlockExp_listMonomSum]
            have hle : lhomBlockExp H n ch.monom e ≤
                (cs.map fun c => lhomBlockExp H n c.monom e).sum := by
              clear * - hch_mem
              induction cs with
              | nil => nomatch hch_mem
              | cons hd tl ih =>
                  dsimp only [List.map, List.sum_cons]
                  rcases List.mem_cons.mp hch_mem with rfl | htl
                  · omega
                  · have := ih htl; omega
            omega
          exact ⟨hvc, e, he_parent, hinc⟩

  private theorem listToCoreBagTrees_cone_inc (H : PatternGraph) (n : Nat) :
      ∀ {cs : List (ReducedParseTree (lhomNumVars H n))} {v : Fin H.numV},
        v ∈ RootedBagTree.listCone (listToCoreBagTrees H n cs) →
          v ∈ coreVertSet H ∧
          ∃ ch ∈ cs, ∃ e ∈ parseActiveEdges H n ch, patternIncEdge H e v
    | [], _, hv => by simp [listToCoreBagTrees, RootedBagTree.listCone] at hv
    | .leaf _ :: cs, v, hv => by
        dsimp only [listToCoreBagTrees] at hv
        obtain ⟨hvc, ch, hch, e, he, hinc⟩ := listToCoreBagTrees_cone_inc H n hv
        exact ⟨hvc, ch, List.mem_cons_of_mem _ hch, e, he, hinc⟩
    | .mul idx gcs :: cs, v, hv => by
        dsimp only [listToCoreBagTrees, RootedBagTree.listCone] at hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · obtain ⟨hvc, e, he, hinc⟩ := toCoreBagTree_cone_inc H n h1
          exact ⟨hvc, .mul idx gcs, List.mem_cons_self, e, he, hinc⟩
        · obtain ⟨hvc, ch, hch, e, he, hinc⟩ := listToCoreBagTrees_cone_inc H n h2
          exact ⟨hvc, ch, List.mem_cons_of_mem _ hch, e, he, hinc⟩
end

mutual
  private theorem toCoreBagTree_covers_activeEdge (H : PatternGraph) (n : Nat)
      {C : BDMonoCirc (lhomNumVars H n)} :
      ∀ {τ : ReducedParseTree (lhomNumVars H n)} {S : Finset (Monomial (lhomNumVars H n))}
        {maxD : Nat},
        τ.isMul = true →
        τ.ValidIn C S maxD →
        (∀ e : Fin H.edges.length, lhomBlockExp H n τ.monom e ≤ 1) →
        ∀ e ∈ parseActiveEdges H n τ,
          (∀ v ∈ coreVertSet H, patternIncEdge H e v → v ∈ (toCoreBagTree H n τ).cone) ∧
          (e ∈ coreEdgeSet H → (toCoreBagTree H n τ).CoversPair (edgeU H e) (edgeV H e))
    | .leaf _, _, _, hmul, _, _, _, _ => nomatch hmul
    | .mul idx cs, _, _, _, ⟨_, ws, _, _, _, hch⟩, hle1, e, he_act => by
        have hsum_le1 : ∀ e' : Fin H.edges.length,
            (cs.map fun ch => lhomBlockExp H n ch.monom e').sum ≤ 1 := by
          intro e'
          rw [← lhomBlockExp_listMonomSum]; exact hle1 e'
        have hex_ch : ∃ ch ∈ cs, e ∈ parseActiveEdges H n ch := by
          simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he_act ⊢
          dsimp only [ReducedParseTree.monom] at he_act
          rw [lhomBlockExp_listMonomSum] at he_act
          by_contra hall
          simp only [not_exists, not_and] at hall
          have h0 : (cs.map fun ch => lhomBlockExp H n ch.monom e).sum = 0 := by
            refine List.sum_eq_zero fun x hx => ?_
            obtain ⟨ch, hch_m, rfl⟩ := List.mem_map.mp hx
            have := hall ch hch_m
            omega
          omega
        obtain ⟨hcone_res, hcov_res⟩ :=
          listToCoreBagTrees_covers_activeEdge H n idx cs ws cs hch hsum_le1
            (fun _ h => h) e hex_ch
        exact ⟨fun v hvc hinc => Finset.mem_union.mpr (hcone_res v hvc hinc), hcov_res⟩

  private theorem listToCoreBagTrees_covers_activeEdge (H : PatternGraph) (n : Nat)
      {C : BDMonoCirc (lhomNumVars H n)} (pIdx : Nat)
      (allCs : List (ReducedParseTree (lhomNumVars H n))) :
      ∀ (ws : List (BDMonoWire (lhomNumVars H n)))
        (cs : List (ReducedParseTree (lhomNumVars H n))),
        ReducedParseTree.ListValidChildren C ws cs →
        (∀ e' : Fin H.edges.length,
          (cs.map fun ch => lhomBlockExp H n ch.monom e').sum ≤ 1) →
        (∀ ch ∈ cs, ch ∈ allCs) →
        ∀ e : Fin H.edges.length,
          (∃ ch ∈ cs, e ∈ parseActiveEdges H n ch) →
          (∀ v ∈ coreVertSet H, patternIncEdge H e v →
            v ∈ parseNodeBag H n pIdx allCs ∨
            v ∈ RootedBagTree.listCone (listToCoreBagTrees H n cs)) ∧
          (e ∈ coreEdgeSet H →
            (edgeU H e ∈ parseNodeBag H n pIdx allCs ∧ edgeV H e ∈ parseNodeBag H n pIdx allCs) ∨
            RootedBagTree.ListCoversPair (edgeU H e) (edgeV H e) (listToCoreBagTrees H n cs))
    | [], [], _, _, _, _, ⟨_, hmem, _⟩ => nomatch hmem
    | [], _ :: _, h, _, _, _, _ => nomatch h
    | _ :: _, [], h, _, _, _, _ => nomatch h
    | w :: ws, .leaf m :: cs, ⟨_, _, hval_l, hrest⟩, hsum, hsub_all, e, hex => by
        by_cases he_hd : e ∈ parseActiveEdges H n (.leaf m)
        · have hcard1 : (parseActiveEdges H n (.leaf m)).card ≤ 1 :=
            leaf_activeEdges_card_le_one H n hval_l.2
          have hsing : parseActiveEdges H n (.leaf m) = {e} := by
            refine Finset.eq_singleton_iff_unique_mem.mpr ⟨he_hd, fun e' he' => ?_⟩
            by_contra hne
            have h2 : ({e, e'} : Finset (Fin H.edges.length)) ⊆
                parseActiveEdges H n (.leaf m) := by
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact he_hd
              · exact (Finset.mem_singleton.mp hz') ▸ he'
            have hc2 := Finset.card_le_card h2
            rw [Finset.card_pair (Ne.symm hne)] at hc2
            omega
          have hin_bag : ∀ v ∈ coreVertSet H, patternIncEdge H e v →
              v ∈ parseNodeBag H n pIdx allCs := by
            intro v hvc hinc
            rw [mem_parseNodeBag_iff]
            refine Or.inr ⟨.leaf m, hsub_all (.leaf m) List.mem_cons_self, ?_⟩
            rw [hsing]
            exact mem_boundaryCore_singleton H e hvc hinc
          refine ⟨fun v hvc hinc => Or.inl (hin_bag v hvc hinc), fun he_core => Or.inl ?_⟩
          simp only [coreEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he_core
          exact ⟨hin_bag (edgeU H e)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_core.1⟩) (Or.inl rfl),
            hin_bag (edgeV H e)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_core.2⟩) (Or.inr rfl)⟩
        · have hex_tl : ∃ ch ∈ cs, e ∈ parseActiveEdges H n ch := by
            obtain ⟨ch, hch_m, he_ch⟩ := hex
            rcases List.mem_cons.mp hch_m with rfl | htl
            · exact absurd he_ch he_hd
            · exact ⟨ch, htl, he_ch⟩
          have hsum_tl : ∀ e' : Fin H.edges.length,
              (cs.map fun ch => lhomBlockExp H n ch.monom e').sum ≤ 1 := by
            intro e'; have := hsum e'; dsimp [List.map, List.sum_cons] at this; omega
          exact listToCoreBagTrees_covers_activeEdge H n pIdx allCs ws cs hrest hsum_tl
            (fun ch hch => hsub_all ch (List.mem_cons_of_mem _ hch)) e hex_tl
    | w :: ws, .mul idx gcs :: cs, ⟨_, _, hval_c, hrest⟩, hsum, hsub_all, e, hex => by
        by_cases he_hd : e ∈ parseActiveEdges H n (.mul idx gcs)
        · have hle1_c : ∀ e' : Fin H.edges.length,
              lhomBlockExp H n (.mul idx gcs : ReducedParseTree (lhomNumVars H n)).monom e' ≤ 1 := by
            intro e'; have := hsum e'; dsimp [List.map, List.sum_cons] at this; omega
          obtain ⟨hcone_c, hcov_c⟩ :=
            toCoreBagTree_covers_activeEdge H n rfl hval_c hle1_c e he_hd
          refine ⟨fun v hvc hinc => Or.inr ?_, fun he_core => Or.inr (Or.inl (hcov_c he_core))⟩
          dsimp only [listToCoreBagTrees, RootedBagTree.listCone]
          exact Finset.mem_union_left _ (hcone_c v hvc hinc)
        · have hex_tl : ∃ ch ∈ cs, e ∈ parseActiveEdges H n ch := by
            obtain ⟨ch, hch_m, he_ch⟩ := hex
            rcases List.mem_cons.mp hch_m with rfl | htl
            · exact absurd he_ch he_hd
            · exact ⟨ch, htl, he_ch⟩
          have hsum_tl : ∀ e' : Fin H.edges.length,
              (cs.map fun ch => lhomBlockExp H n ch.monom e').sum ≤ 1 := by
            intro e'; have := hsum e'; dsimp [List.map, List.sum_cons] at this; omega
          obtain ⟨hcone_tl, hcov_tl⟩ :=
            listToCoreBagTrees_covers_activeEdge H n pIdx allCs ws cs hrest hsum_tl
              (fun ch hch => hsub_all ch (List.mem_cons_of_mem _ hch)) e hex_tl
          refine ⟨fun v hvc hinc => ?_, fun he_core => ?_⟩
          · rcases hcone_tl v hvc hinc with hb | hrc
            · exact Or.inl hb
            · dsimp only [listToCoreBagTrees, RootedBagTree.listCone]
              exact Or.inr (Finset.mem_union_right _ hrc)
          · rcases hcov_tl he_core with hb | hrc
            · exact Or.inl hb
            · dsimp only [listToCoreBagTrees, RootedBagTree.ListCoversPair]
              exact Or.inr (Or.inr hrc)
end

private theorem listToCoreBagTrees_sublist (H : PatternGraph) (n : Nat) :
    ∀ (cs : List (ReducedParseTree (lhomNumVars H n))),
      ∃ f : (i : Nat) → i < (listToCoreBagTrees H n cs).length → Fin cs.length,
        (∀ (i j : Nat) (hi : i < (listToCoreBagTrees H n cs).length)
          (hj : j < (listToCoreBagTrees H n cs).length),
          f i hi = f j hj → i = j) ∧
        ∀ (i : Nat) (hi : i < (listToCoreBagTrees H n cs).length),
          (cs[(f i hi).val]'(f i hi).isLt).isMul = true ∧
          GetElem.getElem (listToCoreBagTrees H n cs) i hi =
            toCoreBagTree H n (cs[(f i hi).val]'(f i hi).isLt)
  | [] =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
       fun _ _ hi => absurd hi (Nat.not_lt_zero _),
       fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | .leaf _ :: cs => by
      obtain ⟨f, hfinj, hfget⟩ := listToCoreBagTrees_sublist H n cs
      exact ⟨fun i hi => (f i hi).succ,
        fun i j hi hj h => hfinj i j hi hj (Fin.succ_inj.mp h),
        fun i hi => hfget i hi⟩
  | .mul idx gcs :: cs => by
      obtain ⟨f, hfinj, hfget⟩ := listToCoreBagTrees_sublist H n cs
      let g : (i : Nat) →
          i < (toCoreBagTree H n (.mul idx gcs) :: listToCoreBagTrees H n cs).length →
          Fin ((.mul idx gcs :: cs).length)
        | 0, _ => ⟨0, Nat.zero_lt_succ _⟩
        | i + 1, hi => (f i (Nat.lt_of_succ_lt_succ hi)).succ
      refine ⟨g, ?_, ?_⟩
      · intro i j hi hj hij
        cases i with
        | zero =>
            cases j with
            | zero => rfl
            | succ j' => exact absurd hij.symm (Fin.succ_ne_zero _)
        | succ i' =>
            cases j with
            | zero => exact absurd hij (Fin.succ_ne_zero _)
            | succ j' =>
                exact congrArg (· + 1) (hfinj i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Fin.succ_inj.mp hij))
      · intro i hi
        cases i with
        | zero => exact ⟨rfl, rfl⟩
        | succ i' => exact hfget i' (Nat.lt_of_succ_lt_succ hi)

mutual
  private theorem toCoreBagTree_isConnectedFor (H : PatternGraph) (n : Nat) (v : Fin H.numV) :
      ∀ {τ : ReducedParseTree (lhomNumVars H n)},
        τ.isMul = true →
        (∀ e : Fin H.edges.length, lhomBlockExp H n τ.monom e ≤ 1) →
        (toCoreBagTree H n τ).IsConnectedFor v
    | .leaf _, hmul, _ => nomatch hmul
    | .mul idx cs, _, hle1 => by
        have hsum_le1 : ∀ e : Fin H.edges.length,
            (cs.map fun ch => lhomBlockExp H n ch.monom e).sum ≤ 1 := by
          intro e; rw [← lhomBlockExp_listMonomSum]; exact hle1 e
        obtain ⟨f, hfinj, hfget⟩ := listToCoreBagTrees_sublist H n cs
        dsimp only [toCoreBagTree, RootedBagTree.IsConnectedFor]
        refine ⟨listToCoreBagTrees_isConnectedFor H n v cs hsum_le1, ?_, ?_⟩
        · intro t ht hvb hvt
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
          obtain ⟨hk_mul, hk_eq⟩ := hfget k hk
          let fk := f k hk
          rw [hk_eq] at hvt ⊢
          obtain ⟨hvc, e₁, he₁, hinc1⟩ := toCoreBagTree_cone_inc H n hvt
          have hv_bc : v ∈ boundaryCore H (parseActiveEdges H n (cs[fk.val]'fk.isLt)) := by
            rw [mem_parseNodeBag_iff] at hvb
            rcases hvb with hself | ⟨ch', hch'_mem, hch'_b⟩
            · obtain ⟨_, hpb⟩ := Finset.mem_inter.mp hself
              simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ,
                true_and] at hpb
              obtain ⟨e₂, he₂_out, hinc2⟩ := hpb.2
              have he₂_nfk : e₂ ∉ parseActiveEdges H n (cs[fk.val]'fk.isLt) := by
                intro he₂_in
                apply he₂_out
                simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ,
                  true_and] at he₂_in ⊢
                dsimp only [ReducedParseTree.monom]
                rw [lhomBlockExp_listMonomSum]
                have hpos : ∀ {ys : List (ReducedParseTree (lhomNumVars H n))}
                    (r : Nat) (hr : r < ys.length),
                    lhomBlockExp H n (ys[r]'hr).monom e₂ ≤
                      (ys.map fun c => lhomBlockExp H n c.monom e₂).sum := by
                  intro ys; induction ys with
                  | nil => intro _ hr; exact absurd hr (Nat.not_lt_zero _)
                  | cons y ytl ihy =>
                      intro r hr
                      cases r with
                      | zero => dsimp [List.map, List.sum_cons]; omega
                      | succ r' =>
                          have := ihy r' (Nat.lt_of_succ_lt_succ hr)
                          dsimp [List.map, List.sum_cons]; omega
                have := hpos fk.val fk.isLt; omega
              refine Finset.mem_inter.mpr ⟨hvc, ?_⟩
              simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨e₁, he₁, hinc1⟩, ⟨e₂, he₂_nfk, hinc2⟩⟩
            · obtain ⟨r, hr_lt, rfl⟩ := List.getElem_of_mem hch'_mem
              by_cases hrfk : r = fk.val
              · subst hrfk; exact hch'_b
              · obtain ⟨_, hpb⟩ := Finset.mem_inter.mp hch'_b
                simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hpb
                obtain ⟨e₂, he₂_r, hinc2⟩ := hpb.1
                simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ,
                  true_and] at he₂_r
                have h0_fk := (list_sum_le_one_disjoint (hsum_le1 e₂)).2
                  r fk.val hr_lt fk.isLt hrfk he₂_r
                have he₂_nfk : e₂ ∉ parseActiveEdges H n (cs[fk.val]'fk.isLt) := by
                  simp [parseActiveEdges, h0_fk]
                refine Finset.mem_inter.mpr ⟨hvc, ?_⟩
                simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨⟨e₁, he₁, hinc1⟩, ⟨e₂, he₂_nfk, hinc2⟩⟩
          cases hfk_c : cs[fk.val]'fk.isLt with
          | leaf _ => rw [hfk_c] at hk_mul; nomatch hk_mul
          | mul cIdx gcs =>
              rw [hfk_c] at hv_bc
              dsimp only [toCoreBagTree, RootedBagTree.rootBag]
              exact (mem_parseNodeBag_iff H n cIdx gcs v).mpr (Or.inl hv_bc)
        · intro i j hi hj hij hvi hvj
          obtain ⟨_, hi_eq⟩ := hfget i hi
          obtain ⟨_, hj_eq⟩ := hfget j hj
          let fi := f i hi
          let fj := f j hj
          have hne_f : fi.val ≠ fj.val := fun heq => hij (hfinj i j hi hj (Fin.ext heq))
          have hvi' : v ∈ (toCoreBagTree H n (cs[fi.val]'fi.isLt)).cone := hi_eq ▸ hvi
          have hvj' : v ∈ (toCoreBagTree H n (cs[fj.val]'fj.isLt)).cone := hj_eq ▸ hvj
          obtain ⟨hvc, e₁, he₁, hinc1⟩ := toCoreBagTree_cone_inc H n hvi'
          obtain ⟨_, e₂, he₂, hinc2⟩ := toCoreBagTree_cone_inc H n hvj'
          simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₂
          have h0_fi := (list_sum_le_one_disjoint (hsum_le1 e₂)).2
            fj.val fi.val fj.isLt fi.isLt hne_f.symm he₂
          have he₂_nfi : e₂ ∉ parseActiveEdges H n (cs[fi.val]'fi.isLt) := by
            simp [parseActiveEdges, h0_fi]
          rw [mem_parseNodeBag_iff]
          refine Or.inr ⟨cs[fi.val]'fi.isLt, List.getElem_mem fi.isLt,
            Finset.mem_inter.mpr ⟨hvc, ?_⟩⟩
          simp only [patternBoundaryVerts, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨e₁, he₁, hinc1⟩, ⟨e₂, he₂_nfi, hinc2⟩⟩

  private theorem listToCoreBagTrees_isConnectedFor (H : PatternGraph) (n : Nat)
      (v : Fin H.numV) :
      ∀ (cs : List (ReducedParseTree (lhomNumVars H n))),
        (∀ e : Fin H.edges.length, (cs.map fun ch => lhomBlockExp H n ch.monom e).sum ≤ 1) →
        RootedBagTree.ListIsConnectedFor v (listToCoreBagTrees H n cs)
    | [], _ => trivial
    | .leaf _ :: cs, hsum => by
        dsimp only [listToCoreBagTrees]
        refine listToCoreBagTrees_isConnectedFor H n v cs fun e => ?_
        have := hsum e; dsimp [List.map, List.sum_cons] at this; omega
    | .mul idx gcs :: cs, hsum => by
        dsimp only [listToCoreBagTrees, RootedBagTree.ListIsConnectedFor]
        refine ⟨toCoreBagTree_isConnectedFor H n v rfl fun e => ?_,
          listToCoreBagTrees_isConnectedFor H n v cs fun e => ?_⟩
        · have := hsum e; dsimp [List.map, List.sum_cons] at this; omega
        · have := hsum e; dsimp [List.map, List.sum_cons] at this; omega
end

/-- Whenever `(coreVertSet H).Nonempty`, `H` has at least `2` edges (`2 ≤ H.edges.length`). -/
theorem two_le_edges_of_coreVertSet_nonempty {H : PatternGraph}
    (hne : (coreVertSet H).Nonempty) : 2 ≤ H.edges.length := by
  obtain ⟨v, hv⟩ := hne
  have hdeg2 : 2 ≤ patternDegree H v.val := (Finset.mem_filter.mp hv).2
  obtain ⟨e₁, e₂, hne_e, _, _⟩ := (two_le_degree_iff H v).mp hdeg2
  have h2 : ({e₁, e₂} : Finset (Fin H.edges.length)).card = 2 := Finset.card_pair hne_e
  have hle := Finset.card_le_univ ({e₁, e₂} : Finset (Fin H.edges.length))
  rw [h2, Fintype.card_fin] at hle
  exact hle

/-- **BCC '25 Claim 22 Reduced Parse-Tree Extraction (`bcc25_claim22_parseTree_extraction`):**
for any `H : PatternGraph` with `(coreVertSet H).Nonempty`, `0 < n`, well-formed
`C : BDMonoCirc (lhomNumVars H n)` whose formal polynomial support contains
`m ∈ (colSubFormalPoly H n).supp`, `C` admits a valid `ReducedParseTree` `τ` (`τ.isMul = true`,
`τ.monom = m`) whose extracted `T^† := toCoreBagTree H n τ` satisfies:
1. `IsValidCoreTreeDecomp H T^†`;
2. `T^†.height ≤ C.prodDepth`;
3. `C.IsSkewProd → T^†.IsPath`. -/
theorem bcc25_claim22_parseTree_extraction (H : PatternGraph) {n : Nat} (hn : 0 < n)
    (hcore_ne : (coreVertSet H).Nonempty)
    {C : BDMonoCirc (lhomNumVars H n)} (hwf : C.WellFormed)
    {m : Monomial (lhomNumVars H n)}
    (hm_circ : m ∈ C.formalPoly.supp) (hm_col : m ∈ (colSubFormalPoly H n).supp) :
    ∃ τ : ReducedParseTree (lhomNumVars H n),
      τ.isMul = true ∧
      τ.monom = m ∧
      τ.ValidIn C C.formalPoly.supp C.prodDepth ∧
      IsValidCoreTreeDecomp H (toCoreBagTree H n τ) ∧
      (toCoreBagTree H n τ).height ≤ C.prodDepth ∧
      (C.IsSkewProd → (toCoreBagTree H n τ).IsPath) := by
  obtain ⟨τ, hτ_m, _, hτ_val⟩ :=
    extract_wire_parseTree hwf C.gates.length le_rfl C.output hwf.1 m hm_circ
  simp only [colSubFormalPoly, Finset.mem_image, Finset.mem_univ, true_and] at hm_col
  obtain ⟨φ, rfl⟩ := hm_col
  have hblock1 : ∀ e : Fin H.edges.length, lhomBlockExp H n τ.monom e = 1 := by
    intro e; rw [hτ_m]; exact lhomBlockExp_lhomMonomial hn φ e
  have hτ_mul : τ.isMul = true := by
    cases hτ : τ with
    | mul _ _ => rfl
    | leaf ml =>
        rw [hτ] at hτ_val hblock1
        have hc_le1 := leaf_activeEdges_card_le_one H n hτ_val.2
        have hall_act : parseActiveEdges H n (.leaf ml) = Finset.univ := by
          ext e
          simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [hblock1 e]; exact Nat.zero_lt_one
        rw [hall_act, Finset.card_univ, Fintype.card_fin] at hc_le1
        have h2 := two_le_edges_of_coreVertSet_nonempty hcore_ne
        omega
  obtain ⟨hh_le, hpath_imp⟩ := toCoreBagTree_height_isPath H n rfl hwf hτ_mul hτ_val
  have hle1 : ∀ e : Fin H.edges.length, lhomBlockExp H n τ.monom e ≤ 1 :=
    fun e => (hblock1 e).le
  have hact_all : ∀ e : Fin H.edges.length, e ∈ parseActiveEdges H n τ := by
    intro e
    simp only [parseActiveEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hblock1 e]; exact Nat.zero_lt_one
  have hcone_eq : (toCoreBagTree H n τ).cone = coreVertSet H := by
    ext v
    constructor
    · intro hv; exact (toCoreBagTree_cone_inc H n hv).1
    · intro hvc
      have hdeg1 : 1 ≤ patternDegree H v.val :=
        Nat.le_trans (by decide : 1 ≤ 2) (Finset.mem_filter.mp hvc).2
      obtain ⟨e, hinc⟩ := (one_le_degree_iff H v).mp hdeg1
      exact (toCoreBagTree_covers_activeEdge H n hτ_mul hτ_val hle1 e (hact_all e)).1 v hvc hinc
  have hcov_core : ∀ e ∈ coreEdgeSet H,
      (toCoreBagTree H n τ).CoversPair (edgeU H e) (edgeV H e) :=
    fun e he => (toCoreBagTree_covers_activeEdge H n hτ_mul hτ_val hle1 e (hact_all e)).2 he
  have hconn_all : ∀ v : Fin H.numV, (toCoreBagTree H n τ).IsConnectedFor v :=
    fun v => toCoreBagTree_isConnectedFor H n v hτ_mul hle1
  exact ⟨τ, hτ_mul, hτ_m, hτ_val, ⟨hcone_eq, hcov_core, hconn_all⟩, hh_le, hpath_imp⟩

/-- Monomial support of any `.mul ws` gate `idx` in a well-formed `BDMonoCirc` equals
`factorListSupp (ws.map fun w' => (circWirePoly C w').supp)`. -/
theorem circMulGate_supp_eq {N : Nat} {C : BDMonoCirc N} (hwf : C.WellFormed)
    {idx : Nat} (hidx : idx < C.gates.length) {ws : List (BDMonoWire N)}
    (hg : C.gates[idx]'hidx = .mul ws) :
    (circWirePoly C (.gate idx)).supp =
      factorListSupp (ws.map fun w' => (circWirePoly C w').supp) := by
  rw [circGate_formalPoly_at hwf hidx, hg]
  dsimp only [BDMonoGate.formalPoly]
  rw [prodFormalPolys_supp, List.map_map]
  rfl

end ParseTreeExtraction

end PNP.BCC25MonotoneParseTreeExtractionCore
