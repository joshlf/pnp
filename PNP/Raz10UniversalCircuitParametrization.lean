/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Raz10CutObstructionAndNormalForms
import Mathlib.Data.Nat.Choose.Sum

/-!
# Universal Arithmetic Circuit Graphs and Parametrization Mappings

Formalization of Ran Raz (*Theory of Computing* 6(7):135–177, 2010,
`doi:10.4086/toc.2010.v006a007`), Sections 2.2, 2.3, 3.1–3.2, and 5.1–5.2.
-/

namespace PNP.Raz10UniversalCircuitParametrization

open MvPolynomial
open scoped BigOperators
open PNP.ElusivePolynomialMapsCore
open PNP.Raz10CutObstructionAndNormalForms

/-- Folding a `Fin n`-indexed sum over `List.finRange n` equals the `Finset.univ` sum. -/
theorem list_sum_finRange_eq {M : Type} [AddCommMonoid M] :
    ∀ (n : ℕ) (f : Fin n → M), ((List.finRange n).map f).sum = ∑ i : Fin n, f i
  | 0, _ => by simp
  | n + 1, f => by
      simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def, List.sum_cons, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (list_sum_finRange_eq n fun i => f i.succ)

/-- Unique-witness characterization of `List.find?`. -/
theorem list_find?_eq_some_of_unique {α : Type} (xs : List α) (P : α → Bool) (a : α)
    (ha : a ∈ xs) (hPa : P a = true) (huniq : ∀ b ∈ xs, P b = true → b = a) :
    xs.find? P = some a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      rw [List.find?_cons]
      cases hx : P x
      · exact ih ((List.mem_cons.mp ha).resolve_left fun h => by rw [← h, hPa] at hx; cases hx)
          fun b hb hbP => huniq b (List.mem_cons_of_mem x hb) hbP
      · exact congrArg some (huniq x List.mem_cons_self hx)

/-- Extracting a monomial coefficient distributes over `List.sum`. -/
theorem list_sum_coeff {σ R : Type} [CommSemiring R] (m : σ →₀ ℕ) :
    ∀ xs : List (MvPolynomial σ R), xs.sum.coeff m = (xs.map fun p => p.coeff m).sum
  | [] => by simp
  | p :: ps => by simp [List.sum_cons, AddMonoidAlgebra.coeff_add, list_sum_coeff m ps]

section SumEdgeNormalization
/-! ### Part 4A: Pushing `.prod` Edge Weights onto `.sum` Edges (`normalizeProdWeights`) -/

/-- Extract the flat list of incoming edge weights on all `.sum` gates of `C`, in `sumEdgeOffset`
order. -/
def UArithCircuit.sumEdgeWeights {R : Type} {n m : ℕ} (C : UArithCircuit R n m) : List R :=
  (C.nodes.map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten

private theorem mapIdx_assignSumEdges_eq {R : Type} [One R] [Zero R] {n : ℕ}
    (w0 : List R) :
    ∀ (pref suff : List (UCircNode R n)) (baseOff : ℕ),
      baseOff = (pref.map fun nd => if nd.kind = .sum then nd.edges.length else 0).sum →
      w0 = (suff.map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten →
      (∀ nd ∈ suff, (nd.kind = .constOne ∨ (∃ i, nd.kind = .var i) → nd.edges = []) ∧
        (nd.kind = .prod → ∀ p ∈ nd.edges, p.2 = 1)) →
      suff.mapIdx (fun k nd =>
        ({ kind := nd.kind
           edges := match nd.kind with
             | .sum => nd.edges.mapIdx fun j p =>
                 (p.1, (((pref ++ suff).map fun x =>
                   if x.kind = .sum then x.edges.map Prod.snd else []).flatten).getD
                   (((pref.map fun x => if x.kind = .sum then x.edges.length else 0).sum +
                     ((suff.take k).map fun x =>
                       if x.kind = .sum then x.edges.length else 0).sum) + j) 0)
             | _ => nd.edges.map fun p => (p.1, (1 : R)) } : UCircNode R n)) = suff
  | _, [], _, _, _, _ => by simp
  | pref, nd :: suff, baseOff, hbase, hw0, hnd => by
      have hself := hnd nd List.mem_cons_self
      have hrest : ∀ nd' ∈ suff,
          (nd'.kind = .constOne ∨ (∃ i, nd'.kind = .var i) → nd'.edges = []) ∧
          (nd'.kind = .prod → ∀ p ∈ nd'.edges, p.2 = 1) :=
        fun nd' h => hnd nd' (List.mem_cons_of_mem nd h)
      have hhead :
          ({ kind := nd.kind
             edges := match nd.kind with
               | .sum => nd.edges.mapIdx fun j p =>
                   (p.1, (((pref ++ nd :: suff).map fun x =>
                     if x.kind = .sum then x.edges.map Prod.snd else []).flatten).getD
                     (((pref.map fun x => if x.kind = .sum then x.edges.length else 0).sum + 0) + j)
                     0)
               | _ => nd.edges.map fun p => (p.1, (1 : R)) } : UCircNode R n) = nd := by
        rcases nd with ⟨k, es⟩
        cases k with
        | constOne =>
            have hed : es = [] := hself.1 (Or.inl rfl); simp [hed]
        | var i =>
            have hed : es = [] := hself.1 (Or.inr ⟨i, rfl⟩)
            subst hed; rfl
        | prod =>
            have hones := hself.2 rfl; simp only [UCircNode.mk.injEq, true_and]
            refine List.ext_getElem (by simp) fun j hj hj' => ?_
            simp only [List.getElem_map]; exact Prod.ext rfl (hones (es[j]'hj') (List.getElem_mem hj')).symm
        | sum =>
            simp only [UCircNode.mk.injEq, true_and]
            have hpref_len :
                ((pref.map fun x => if x.kind = .sum then x.edges.map Prod.snd else []).flatten).length =
                  (pref.map fun x => if x.kind = .sum then x.edges.length else 0).sum := by
              clear hbase hw0 hnd hself hrest
              induction pref with
              | nil => simp
              | cons x xs ih =>
                  simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, ih]
                  cases x.kind <;> simp
            rw [← hpref_len]
            apply List.ext_getElem
            · simp
            · intro j hj1 _
              simp only [List.length_mapIdx] at hj1
              simp only [List.getElem_mapIdx, Nat.add_zero, List.map_append, List.flatten_append,
                List.map_cons, List.flatten_cons, ↓reduceIte]
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                List.getElem?_append_left (by simp [hj1]), List.getElem?_eq_getElem (by simp [hj1])]
              simp
      simp only [List.mapIdx_cons, List.take_zero, List.map_nil, List.sum_nil]
      refine congrArg₂ List.cons hhead ?_
      have ih := mapIdx_assignSumEdges_eq
        (suff.map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten
        (pref ++ [nd]) suff
        ((pref ++ [nd]).map fun x => if x.kind = .sum then x.edges.length else 0).sum
        rfl rfl hrest
      simpa [List.append_assoc, Nat.add_assoc] using ih

/-- If `C` is well-formed and all edges entering `.prod` gates carry weight `1`, then `C` equals
`C.toGraph.assignSumEdges (fun k => (UArithCircuit.sumEdgeWeights C).getD k 0)`. -/
theorem UArithCircuit.eq_assignSumEdges_of_prod_one {R : Type} [CommRing R] {n m : ℕ}
    (C : UArithCircuit R n m) (hWF : C.WellFormed = true)
    (hprod : ∀ nd ∈ C.nodes, nd.kind = .prod → ∀ p ∈ nd.edges, p.2 = 1) :
    C.toGraph.assignSumEdges (fun k => (UArithCircuit.sumEdgeWeights C).getD k 0) = C := by
  rcases C with ⟨nodes, outputs⟩; have hWF' := hWF
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, Bool.and_eq_true, UArithCircuit.toGraph] at hWF'
  have hleaves : ∀ (k : ℕ) (ns : List (UCircNode R n)),
      uGraphNodesValidFrom k (ns.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) = true →
      ∀ nd ∈ ns, (nd.kind = .constOne ∨ (∃ i, nd.kind = .var i) → nd.edges = []) := by
    intro k ns hval nd hnd hk
    induction ns generalizing k with
    | nil => simp at hnd
    | cons x xs ih =>
        simp only [List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true] at hval
        rcases List.mem_cons.mp hnd with rfl | hmem
        · have hv := hval.1
          simp only [UGraphNode.valid, Bool.and_eq_true] at hv
          rcases hk with hk1 | ⟨i, hki⟩
          · rw [hk1] at hv; simpa using hv.1
          · rw [hki] at hv; simpa using hv.1
        · exact ih (k + 1) hval.2 hmem
  have hcond : ∀ nd ∈ nodes,
      (nd.kind = .constOne ∨ (∃ i, nd.kind = .var i) → nd.edges = []) ∧
      (nd.kind = .prod → ∀ p ∈ nd.edges, p.2 = 1) :=
    fun nd hnd => ⟨hleaves 0 nodes hWF'.1 nd hnd, hprod nd hnd⟩
  simp only [UArithGraph.assignSumEdges, UArithCircuit.toGraph]
  congr 1
  have hm := mapIdx_assignSumEdges_eq
    (nodes.map fun nd => if nd.kind = .sum then nd.edges.map Prod.snd else []).flatten
    [] nodes 0 rfl rfl hcond
  have hsum_off : ∀ (v : ℕ),
      ({ nodes := nodes.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩,
         outputs := outputs } : UArithGraph n m).sumEdgeOffset v =
        ((nodes.take v).map fun x => if x.kind = .sum then x.edges.length else 0).sum := by
    intro v; simp only [UArithGraph.sumEdgeOffset]
    have hmap_fn : ∀ (xs : List (UCircNode R n)),
        ((xs.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)).map fun nd =>
          if nd.kind = .sum then nd.children.length else 0) =
          xs.map fun x => if x.kind = .sum then x.edges.length else 0 := by
      intro xs; rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      cases hx : x.kind <;> simp [hx]
    rw [← List.map_take]; exact congrArg List.sum (hmap_fn (nodes.take v))
  simp only [List.nil_append, List.map_nil, List.sum_nil, Nat.zero_add] at hm
  refine Eq.trans ?_ hm
  clear hm hWF hWF' hleaves hcond hprod
  apply List.ext_getElem
  · simp
  · intro v hv1 _
    simp only [List.length_mapIdx, List.length_map] at hv1; simp only [List.getElem_mapIdx, List.getElem_map]
    cases hkv : nodes[v].kind with
    | constOne | var _ => simp
    | prod => simp [List.map_map, Function.comp_def]
    | sum =>
        simp only [UCircNode.mk.injEq, true_and]
        refine List.ext_getElem (by simp) fun j hj1 _ => ?_
        simp only [List.length_mapIdx, List.length_map] at hj1
        simp only [List.getElem_mapIdx, List.getElem_map, Prod.mk.injEq, true_and]; rw [hsum_off v]
        simp [UArithCircuit.sumEdgeWeights]

private def normProdStep {R : Type} [CommRing R] {n : ℕ}
    (st : List (UCircNode R n) × List R) (nd : UCircNode R n) :
    List (UCircNode R n) × List R :=
  match nd.kind with
  | .constOne => (st.1 ++ [⟨.constOne, []⟩], st.2 ++ [1])
  | .var i => (st.1 ++ [⟨.var i, []⟩], st.2 ++ [1])
  | .sum =>
      let es' := nd.edges.map fun p => (p.1, p.2 * st.2.getD p.1 1)
      (st.1 ++ [⟨.sum, es'⟩], st.2 ++ [1])
  | .prod =>
      let es' := nd.edges.map fun p => (p.1, (1 : R)); let sc := (nd.edges.map fun p => p.2 * st.2.getD p.1 1).prod
      (st.1 ++ [⟨.prod, es'⟩], st.2 ++ [sc])

private theorem normProdStep_len {R : Type} [CommRing R] {n : ℕ}
    (acc : List (UCircNode R n) × List R) (nd : UCircNode R n) :
    (normProdStep acc nd).1.length = acc.1.length + 1 ∧
    (normProdStep acc nd).2.length = acc.2.length + 1 := by
  rcases nd with ⟨k, es⟩
  cases k <;> simp [normProdStep]

private theorem normProdStep_fst {R : Type} [CommRing R] {n : ℕ}
    (acc : List (UCircNode R n) × List R) (nd : UCircNode R n) :
    ∃ nd' : UCircNode R n,
      (normProdStep acc nd).1 = acc.1 ++ [nd'] ∧
      nd'.kind = nd.kind ∧
      (∀ s, (acc.2 ++ [s]).getD acc.2.length 1 = s) := by
  rcases nd with ⟨k, es⟩
  cases k
  · exact ⟨⟨.constOne, []⟩, by simp [normProdStep], rfl, fun s => by simp⟩
  · exact ⟨⟨.var _, []⟩, by simp [normProdStep], rfl, fun s => by simp⟩
  · exact ⟨⟨.sum, es.map fun p => (p.1, p.2 * acc.2.getD p.1 1)⟩, by simp [normProdStep], rfl,
      fun s => by simp⟩
  · exact ⟨⟨.prod, es.map fun p => (p.1, (1 : R))⟩, by simp [normProdStep], rfl, fun s => by simp⟩

/-- Push all non-unit weights from edges entering `.prod` gates forward onto `.sum`-incoming edges
(preserving underlying graph `Φ.toGraph` and all `.sum`-gate outputs, Raz §3.2 / §5.2). -/
def normalizeProdWeights {R : Type} [CommRing R] {n m : ℕ} (Φ : UArithCircuit R n m) :
    UArithCircuit R n m where
  nodes := (Φ.nodes.foldl normProdStep ([], [])).1
  outputs := Φ.outputs

private theorem normProd_foldl_len {R : Type} [CommRing R] {n : ℕ} :
    ∀ (ns : List (UCircNode R n)) (acc : List (UCircNode R n) × List R),
      acc.1.length = acc.2.length →
      (ns.foldl normProdStep acc).1.length = acc.1.length + ns.length ∧
      (ns.foldl normProdStep acc).2.length = acc.2.length + ns.length
  | [], acc, h => by simp [h]
  | nd :: ns, acc, h => by
      have h1 := normProdStep_len acc nd; have ih := normProd_foldl_len ns (normProdStep acc nd) (by omega)
      simp only [List.foldl_cons, List.length_cons]; omega

@[simp] private theorem normalizeProdWeights_nodes_length {R : Type} [CommRing R] {n m : ℕ}
    (Φ : UArithCircuit R n m) : (normalizeProdWeights Φ).nodes.length = Φ.nodes.length := by
  simpa [normalizeProdWeights] using (normProd_foldl_len Φ.nodes ([], []) rfl).1

private theorem normProd_eval_snoc {R : Type} [CommRing R] {n : ℕ}
    (xs : List (UCircNode R n)) (x : UCircNode R n) (u : ℕ) (hu : u < xs.length) :
    (uEvalList (xs ++ [x])).getD u 0 = (uEvalList xs).getD u 0 :=
  uCircEvalWires_append_eq xs [x] hu

private theorem normProd_eval_self {R : Type} [CommRing R] {n : ℕ}
    (xs : List (UCircNode R n)) (x : UCircNode R n) :
    (uEvalList (xs ++ [x])).getD xs.length 0 =
      x.evalStep MvPolynomial.C MvPolynomial.X (uEvalList xs) :=
  uEvalList_snoc_self xs x

private theorem normProd_zip_prod {R : Type} [CommRing R] {n : ℕ}
    (st1 st0 : List (UCircNode R n)) (scs : List R)
    (heq : ∀ u < st1.length,
      (uEvalList st0).getD u 0 * MvPolynomial.C (scs.getD u 1) = (uEvalList st1).getD u 0)
    (es : List (ℕ × R)) (hes : ∀ p ∈ es, p.1 < st1.length) :
    (es.map fun p => (uEvalList st0).getD p.1 0).prod *
    (es.map fun p => MvPolynomial.C p.2 * MvPolynomial.C (scs.getD p.1 1)).prod =
    (es.map fun p => MvPolynomial.C p.2 * (uEvalList st1).getD p.1 0).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
      have he := hes e List.mem_cons_self; simp only [List.map_cons, List.prod_cons]
      have h1 : (uEvalList st0).getD e.1 0 * (MvPolynomial.C e.2 * MvPolynomial.C (scs.getD e.1 1)) =
          MvPolynomial.C e.2 * (uEvalList st1).getD e.1 0 := by
        rw [mul_left_comm _ (MvPolynomial.C e.2), heq e.1 he]
      have hrest := ih fun q hq => hes q (List.mem_cons_of_mem e hq)
      let a : MvPolynomial (Fin n) R := (uEvalList st0).getD e.1 0
      let b : MvPolynomial (Fin n) R := (es.map fun p => (uEvalList st0).getD p.1 0).prod
      let c : MvPolynomial (Fin n) R := MvPolynomial.C e.2 * MvPolynomial.C (scs.getD e.1 1)
      let d : MvPolynomial (Fin n) R :=
        (es.map fun p => MvPolynomial.C p.2 * MvPolynomial.C (scs.getD p.1 1)).prod
      change (a * b) * (c * d) = (MvPolynomial.C e.2 * (uEvalList st1).getD e.1 0) * _
      rw [show (a * b) * (c * d) = (a * c) * (b * d) by ring, h1, hrest]

/-- `normalizeProdWeights Φ` preserves `Φ.toGraph`, sets every edge entering `.prod` to `1`, and
computes the exact same polynomial map whenever `Φ` is well-formed and all outputs are `.sum`. -/
theorem normalizeProdWeights_spec {R : Type} [CommRing R] {n m : ℕ}
    (Φ : UArithCircuit R n m) (hWF : Φ.WellFormed = true)
    (hsumOut : ∀ j : Fin m, ∃ nd, Φ.nodes[Φ.outputs j]? = some nd ∧ nd.kind = .sum) :
    let Ψ := normalizeProdWeights Φ
    Ψ.toGraph = Φ.toGraph ∧
    (∀ nd ∈ Ψ.nodes, nd.kind = .prod → ∀ p ∈ nd.edges, p.2 = 1) ∧
    (∀ j : Fin m, Ψ.toMvPolyVec j = Φ.toMvPolyVec j) ∧
    (∃ y : ℕ → R, ∀ j : Fin m, (Φ.toGraph.assignSumEdges y).toMvPolyVec j = Φ.toMvPolyVec j) := by
  have hWF' := hWF
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, Bool.and_eq_true, UArithCircuit.toGraph] at hWF'
  have hmain : ∀ (pref : List (UCircNode R n)),
      uGraphNodesValidFrom 0 (pref.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) = true →
      let st := pref.foldl normProdStep ([], [])
      (st.1.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)) =
        pref.map (fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) ∧
      st.2.length = pref.length ∧
      (∀ nd ∈ st.1, nd.kind = .prod → ∀ p ∈ nd.edges, p.2 = 1) ∧
      (∀ v (hv : v < pref.length),
        (pref[v]'hv).kind = .sum → st.2.getD v 1 = 1) ∧
      (∀ v (hv : v < pref.length),
        (uEvalList st.1).getD v 0 * MvPolynomial.C (st.2.getD v 1) = (uEvalList pref).getD v 0) := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil =>
        intro _
        simp
    | append_singleton pref nd ih =>
        intro hval; rw [List.map_append, List.map_singleton, uGraphNodesValidFrom_append] at hval
        simp only [Bool.and_eq_true] at hval
        obtain ⟨hgr, hslen, hpr, hsum1, hev⟩ := ih hval.1
        set st0 := pref.foldl normProdStep ([], [])
        have hst0_len1 : st0.1.length = pref.length := by
          simpa [st0] using (normProd_foldl_len pref ([], []) rfl).1
        have hst0_len2 : st0.2.length = pref.length := hslen; have hloc := hval.2
        simp only [uGraphNodesValidFrom, Bool.and_eq_true, UGraphNode.valid, List.length_map,
          List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂] at hloc
        have hch : ∀ p ∈ nd.edges, p.1 < pref.length := fun p hp => by
          simpa using hloc.1.2 p hp
        have hfold_st : (pref ++ [nd]).foldl normProdStep ([], []) = normProdStep st0 nd := by
          simp [st0, List.foldl_append]
        have hgr1 : ((pref ++ [nd]).foldl normProdStep ([], [])).1.map
            (fun x => (⟨x.kind, x.edges.map Prod.fst⟩ : UGraphNode n)) =
            (pref ++ [nd]).map fun x => ⟨x.kind, x.edges.map Prod.fst⟩ := by
          rw [hfold_st]
          rcases nd with ⟨k, es⟩
          cases k
          · have hed : es = [] := by
              have := hloc.1.1; simp [List.isEmpty_iff] at this; exact this
            simp [normProdStep, hgr, hed]
          · have hed : es = [] := by
              have := hloc.1.1; simp [List.isEmpty_iff] at this; exact this
            simp [normProdStep, hgr, hed]
          · simp [normProdStep, hgr, List.map_map, Function.comp_def]
          · simp [normProdStep, hgr, List.map_map, Function.comp_def]
        refine ⟨hgr1, ?_, ?_, ?_, ?_⟩
        · simpa using (normProd_foldl_len (pref ++ [nd]) ([], []) rfl).2
        · rw [hfold_st]
          intro x hx hxp p hp
          rcases nd with ⟨k, es⟩
          cases k
          · simp only [normProdStep, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl <;> [exact hpr x hx hxp p hp; simp at hxp]
          · simp only [normProdStep, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl <;> [exact hpr x hx hxp p hp; simp at hxp]
          · simp only [normProdStep, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl <;> [exact hpr x hx hxp p hp; simp at hxp]
          · simp only [normProdStep, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hpr x hx hxp p hp
            · simp only [List.mem_map] at hp
              rcases hp with ⟨q, _, rfl⟩; rfl
        · intro v hv hvs
          rw [hfold_st]; rw [List.length_append, List.length_singleton] at hv
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · have hpres : (normProdStep st0 nd).2.getD v 1 = st0.2.getD v 1 := by
              rcases nd with ⟨k, es⟩
              cases k <;>
                simp [normProdStep, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : v < st0.2.length)]
            rw [hpres]; exact hsum1 v hlt (by simpa [List.getElem_append_left hlt] using hvs)
          · have hnd_sum : nd.kind = .sum := by simpa using hvs
            rcases nd with ⟨k, es⟩
            simp only at hnd_sum; subst hnd_sum; simp [normProdStep, List.getD_eq_getElem?_getD, hst0_len2]
        · intro v hv
          rw [hfold_st]; rw [List.length_append, List.length_singleton] at hv
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · obtain ⟨nd', hnd1, _⟩ := normProdStep_fst st0 nd
            have hlhs : (uEvalList (normProdStep st0 nd).1).getD v 0 = (uEvalList st0.1).getD v 0 := by
              rw [hnd1]; exact uCircEvalWires_append_eq st0.1 [nd'] (by omega)
            have hsc : (normProdStep st0 nd).2.getD v 1 = st0.2.getD v 1 := by
              rcases nd with ⟨k, es⟩
              cases k <;>
                simp [normProdStep, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by omega : v < st0.2.length)]
            rw [hlhs, hsc, uCircEvalWires_append_eq pref [nd] hlt]; exact hev v hlt
          · rw [uEvalList_snoc_self pref nd]
            rcases nd with ⟨k, es⟩
            cases k
            · rw [normProdStep, ← hst0_len1, uEvalList_snoc_self, hst0_len1, ← hst0_len2]
              simp [UCircNode.evalStep]
            · rw [normProdStep, ← hst0_len1, uEvalList_snoc_self, hst0_len1, ← hst0_len2]
              simp [UCircNode.evalStep]
            · have hnd_step : (normProdStep st0 ⟨.sum, es⟩).1 = st0.1 ++
                  [⟨.sum, es.map fun p => (p.1, p.2 * st0.2.getD p.1 1)⟩] ∧
                  (normProdStep st0 ⟨.sum, es⟩).2 = st0.2 ++ [1] := by
                simp [normProdStep]
              rw [hnd_step.1, hnd_step.2, ← hst0_len1, uEvalList_snoc_self, hst0_len1, ← hst0_len2,
                List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, map_one, mul_one]
              simp only [UCircNode.evalStep, List.map_map]
              congr 1
              refine List.map_congr_left fun p hp => ?_
              simp only [Function.comp_def, map_mul]
              rw [mul_assoc, mul_comm (MvPolynomial.C (st0.2.getD p.1 1)), hev p.1 (hch p hp)]
            · have hnd_step : (normProdStep st0 ⟨.prod, es⟩).1 = st0.1 ++
                  [⟨.prod, es.map fun p => (p.1, (1 : R))⟩] ∧
                  (normProdStep st0 ⟨.prod, es⟩).2 =
                    st0.2 ++ [(es.map fun p => p.2 * st0.2.getD p.1 1).prod] := by
                simp [normProdStep]
              rw [hnd_step.1, hnd_step.2, ← hst0_len1, uEvalList_snoc_self, hst0_len1, ← hst0_len2,
                List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, map_list_prod]
              simp only [UCircNode.evalStep, List.map_map, Function.comp_def, map_one, one_mul]
              rw [show (es.map fun x => C (x.2 * st0.2.getD x.1 1)) =
                  es.map fun p => C p.2 * C (st0.2.getD p.1 1) from
                List.map_congr_left fun p _ => map_mul _ _ _]
              exact normProd_zip_prod pref st0.1 st0.2 hev es hch
  obtain ⟨hgr, -, hprod, hsum1, hev⟩ := hmain Φ.nodes hWF'.1
  have hΨ_gr : (normalizeProdWeights Φ).toGraph = Φ.toGraph := by
    rcases Φ with ⟨nodes, outputs⟩; simp only [UArithCircuit.toGraph, normalizeProdWeights] at hgr ⊢
    exact congrArg (fun ns => UArithGraph.mk ns outputs) hgr
  have hΨ_eval : ∀ j : Fin m, (normalizeProdWeights Φ).toMvPolyVec j = Φ.toMvPolyVec j := by
    intro j
    obtain ⟨nd, hnd, hks⟩ := hsumOut j
    have hj_lt : Φ.outputs j < Φ.nodes.length := by
      simp only [List.all_eq_true, List.mem_finRange, true_implies, List.length_map] at hWF'
      exact decide_eq_true_eq.mp (hWF'.2 j)
    have hnd_eq : Φ.nodes[Φ.outputs j]'hj_lt = nd := by
      rw [List.getElem?_eq_getElem hj_lt] at hnd; exact Option.some.inj hnd
    have hs1 := hsum1 (Φ.outputs j) hj_lt (by rw [hnd_eq]; exact hks); have he := hev (Φ.outputs j) hj_lt
    rw [hs1, map_one, mul_one] at he; exact he
  have hΨ_WF : (normalizeProdWeights Φ).WellFormed = true := by
    simpa [UArithCircuit.WellFormed, hΨ_gr] using hWF
  refine ⟨hΨ_gr, hprod, hΨ_eval, fun j => (UArithCircuit.sumEdgeWeights (normalizeProdWeights Φ)).getD j 0, fun j => ?_⟩
  have heq := UArithCircuit.eq_assignSumEdges_of_prod_one (normalizeProdWeights Φ) hΨ_WF hprod
  rw [hΨ_gr] at heq; rw [heq]; exact hΨ_eval j

/-- Every edge index `(G.sumEdgeOffset v) + j` of a `.sum` node `v` is strictly less than
`G.sumEdges`. -/
theorem UArithGraph.sumEdgeOffset_add_lt {n m : ℕ} (G : UArithGraph n m) {v j : ℕ}
    (hv : v < G.nodes.length) (hks : (G.nodes[v]'hv).kind = .sum)
    (hj : j < (G.nodes[v]'hv).children.length) :
    G.sumEdgeOffset v + j < G.sumEdges := by
  have hsplit : G.nodes = (G.nodes.take v ++ [G.nodes[v]'hv]) ++ G.nodes.drop (v + 1) := by
    have ht := List.take_succ_eq_append_getElem hv
    conv_lhs => rw [← List.take_append_drop (v + 1) G.nodes, ht]
  have hsum_eq : G.sumEdges = G.sumEdgeOffset v + (G.nodes[v]'hv).children.length +
      ((G.nodes.drop (v + 1)).map fun nd => if nd.kind = .sum then nd.children.length else 0).sum := by
    unfold UArithGraph.sumEdges UArithGraph.sumEdgeOffset
    conv_lhs => rw [hsplit, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp [hks]
  omega

/-- Congruence for `UArithGraph.assignSumEdges` on edge weights agreed below `G.sumEdges`. -/
theorem UArithGraph.assignSumEdges_congr_lt {R : Type} [One R] {n m : ℕ}
    (G : UArithGraph n m) (y₁ y₂ : ℕ → R) (h : ∀ k < G.sumEdges, y₁ k = y₂ k) :
    G.assignSumEdges y₁ = G.assignSumEdges y₂ := by
  rcases G with ⟨nodes, outputs⟩; simp only [UArithGraph.assignSumEdges]
  congr 1
  apply List.ext_getElem
  · simp
  · intro v hv1 _
    simp only [List.length_mapIdx] at hv1; simp only [List.getElem_mapIdx]
    cases hvk : nodes[v].kind with
    | constOne => simp
    | var i => simp
    | prod => simp
    | sum =>
        simp only
        congr 1
        apply List.ext_getElem
        · simp
        · intro j hj1 _
          simp only [List.length_mapIdx] at hj1; simp only [List.getElem_mapIdx, Prod.mk.injEq, true_and]
          exact h _ (UArithGraph.sumEdgeOffset_add_lt
            ({ nodes := nodes, outputs := outputs } : UArithGraph n m) hv1 hvk hj1)

end SumEdgeNormalization

section NormalLinearForm
/-! ### Part 4C: Normal-Linear-Form (Definition 2.4 & Proposition 2.5) -/

/-- `G` is in **Normal-Linear-Form** (Definition 2.4 of Raz 2010): well-formed with only `.var`
leaves and `.sum` gates (no `.prod` gates and no `.constOne` leaves). -/
def InNormalLinearForm {n m : ℕ} (G : UArithGraph n m) : Prop :=
  G.WellFormed = true ∧ ∀ nd ∈ G.nodes, nd.kind ≠ .prod ∧ nd.kind ≠ .constOne

/-- In a graph in `InNormalLinearForm`, every node has syntactic degree at most `1`. -/
theorem syntacticDeg_le_one_of_inNormalLinearForm {n m : ℕ} {G : UArithGraph n m}
    (hlin : InNormalLinearForm G) :
    ∀ v : ℕ, v < G.nodes.length → G.syntacticDeg v ≤ 1 := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      have hWF := hlin.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hWF
      have hloc := uGraphNodesValidFrom_take_elem G.nodes 0 v hWF.1 hv
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      rw [uGraphSyntacticDeg_step_prefix G v hv]
      have hnd := hlin.2 (G.nodes[v]'hv) (List.getElem_mem hv)
      cases hk : (G.nodes[v]'hv).kind with
      | constOne => exact absurd hk hnd.2
      | prod => exact absurd hk hnd.1
      | var i => simp [UGraphNode.syntacticDegStep, hk]
      | sum =>
          rw [uGraphSyntacticDegStep_sum _ _ hk]
          have hle_fold : ∀ (us : List ℕ) (acc : ℕ), acc ≤ 1 →
              (∀ u ∈ us, u < v) →
              us.foldl (fun (a : ℕ) (x : ℕ) => Nat.max a
                (((G.nodes.take v).foldl (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD x 0))
                acc ≤ 1 := by
            intro us acc ha hus
            induction us generalizing acc with
            | nil => exact ha
            | cons u us iha =>
                have huv := hus u List.mem_cons_self; simp only [List.foldl_cons]
                refine iha _ (max_le ha ?_) (fun w hw => hus w (List.mem_cons_of_mem u hw))
                rw [uGraphSyntacticDeg_take G hv huv]; exact ih u huv (huv.trans hv)
          exact hle_fold _ 0 (Nat.zero_le 1) hloc.2

private def circConstStep {R : Type} [CommRing R] {n : ℕ} (cs : List R) (nd : UCircNode R n) : R :=
  match nd.kind with
  | .constOne => 1
  | .var _ => 0
  | .sum => (nd.edges.map fun p => p.2 * cs.getD p.1 0).sum
  | .prod => (nd.edges.map fun p => p.2 * cs.getD p.1 0).prod

private def circConstWires {R : Type} [CommRing R] {n : ℕ} (ns : List (UCircNode R n)) : List R :=
  ns.foldl (fun cs nd => cs ++ [circConstStep cs nd]) []

private theorem circConstWires_eq_coeff_zero {R : Type} [CommRing R] {n : ℕ}
    (ns : List (UCircNode R n)) :
    ∀ v < ns.length,
      (circConstWires ns).getD v 0 = ((uEvalList ns).getD v 0).coeff 0 := by
  induction ns using List.reverseRecOn with
  | nil => intro v hv; cases hv
  | append_singleton ns nd ih =>
      intro v hv; rw [List.length_append, List.length_singleton] at hv
      have hc_snoc : circConstWires (ns ++ [nd]) =
          circConstWires ns ++ [circConstStep (circConstWires ns) nd] := by
        simp [circConstWires, List.foldl_append]
      have hclen : (circConstWires ns).length = ns.length := by
        simpa [circConstWires] using uGraphFoldl_len circConstStep ns []
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
      · unfold circConstWires
        rw [uGraphFoldl_take_nil circConstStep 0 ns [nd] v hlt, uCircEvalWires_append_eq ns [nd] hlt]
        exact ih v hlt
      · rw [hc_snoc, List.getD_eq_getElem?_getD, List.getElem?_append_right hclen.le,
          hclen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
          uEvalList_snoc_self]
        have hget : ∀ u, (circConstWires ns).getD u 0 = ((uEvalList ns).getD u 0).coeff 0 := by
          intro u
          by_cases hu : u < ns.length
          · exact ih u hu
          · have hge : ns.length ≤ u := Nat.le_of_not_lt hu
            have hu2 : (uEvalList ns).length ≤ u := by rw [uEvalList_len]; exact hge
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none hu2]
            simp
        cases hk : nd.kind with
        | constOne => simp [circConstStep, UCircNode.evalStep, hk]
        | var i => simp [circConstStep, UCircNode.evalStep, hk]
        | sum =>
            simp only [circConstStep, UCircNode.evalStep, hk, ← MvPolynomial.constantCoeff_eq,
              map_list_sum, List.map_map]
            congr 1
            refine List.map_congr_left fun p _ => ?_
            simp only [Function.comp_def, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_C_mul]; rw [hget p.1]
        | prod =>
            simp only [circConstStep, UCircNode.evalStep, hk, ← MvPolynomial.constantCoeff_eq,
              map_list_prod, List.map_map]
            congr 1
            refine List.map_congr_left fun p _ => ?_
            simp only [Function.comp_def, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_C_mul]; rw [hget p.1]

private def prodExceptAux {R : Type} [CommRing R] : R → List R → List R
  | _, [] => []
  | pref, x :: xs => (pref * xs.prod) :: prodExceptAux (pref * x) xs

private theorem prodExceptAux_len {R : Type} [CommRing R] :
    ∀ (p : R) (xs : List R), (prodExceptAux p xs).length = xs.length
  | _, [] => rfl
  | p, x :: xs => by simp [prodExceptAux, prodExceptAux_len (p * x) xs]

private theorem homogeneousComponent_one_list_prod {R : Type} [CommRing R] {n : ℕ} :
    ∀ (c : MvPolynomial (Fin n) R) (ps : List (MvPolynomial (Fin n) R)),
      MvPolynomial.homogeneousComponent 1 (c * ps.prod) =
        MvPolynomial.C (ps.prod.coeff 0) * MvPolynomial.homogeneousComponent 1 c +
          (List.zipWith (fun k q => MvPolynomial.C k * MvPolynomial.homogeneousComponent 1 q)
            (prodExceptAux (c.coeff 0) (ps.map fun q => q.coeff 0)) ps).sum
  | c, [] => by simp [prodExceptAux]
  | c, q :: qs => by
      have hmul2 : ∀ (A B : MvPolynomial (Fin n) R),
          MvPolynomial.homogeneousComponent 1 (A * B) =
            MvPolynomial.C (A.coeff 0) * MvPolynomial.homogeneousComponent 1 B +
              MvPolynomial.C (B.coeff 0) * MvPolynomial.homogeneousComponent 1 A := by
        intro A B
        rw [nh_homogeneousComponent_mul A B 1, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add, MvPolynomial.homogeneousComponent_zero,
          MvPolynomial.homogeneousComponent_zero]
        simp only [Nat.sub_zero, mul_comm (MvPolynomial.homogeneousComponent 1 A)]
      have hcoeff_prod : ∀ (xs : List (MvPolynomial (Fin n) R)),
          xs.prod.coeff 0 = (xs.map fun q => q.coeff 0).prod := by
        intro xs; simp only [← MvPolynomial.constantCoeff_eq, map_list_prod]
      have ih := homogeneousComponent_one_list_prod (c * q) qs
      simp only [List.prod_cons, ← mul_assoc] at ih ⊢; rw [ih, hmul2 c q, mul_add]
      have hcq_coeff : (c * q).coeff 0 = c.coeff 0 * q.coeff 0 := by
        simp only [← MvPolynomial.constantCoeff_eq, map_mul]
      have hq_prod : (q * qs.prod).coeff 0 = q.coeff 0 * (qs.map fun r => r.coeff 0).prod := by
        simp only [← MvPolynomial.constantCoeff_eq, map_mul, map_list_prod]
      rw [hcq_coeff, List.map_cons, prodExceptAux, List.zipWith_cons_cons, List.sum_cons,
        hcoeff_prod qs, hq_prod, map_mul, map_mul]
      ring

private def linNode {R : Type} [CommRing R] {n : ℕ} (cs : List R) (nd : UCircNode R n) :
    UCircNode R n :=
  match nd.kind with
  | .constOne => ⟨.sum, []⟩
  | .var i => ⟨.var i, []⟩
  | .sum => ⟨.sum, nd.edges⟩
  | .prod =>
      let factors := prodExceptAux 1 (nd.edges.map fun p => p.2 * cs.getD p.1 0)
      ⟨.sum, List.zipWith (fun fac p => (p.1, p.2 * fac)) factors nd.edges⟩

/-- **Raz Proposition 2.5 (`linearizeCircuit`):**
Division-free transformation over any commutative ring `R` turning any circuit `Φ` into an
equivalent `InNormalLinearForm` circuit computing `homogeneousComponent 1` of every wire, with
`size ≤ Φ.size` and `depth ≤ Φ.depth`. -/
def linearizeCircuit {R : Type} [CommRing R] {n m : ℕ} (Φ : UArithCircuit R n m) :
    UArithCircuit R n m :=
  let cs := circConstWires Φ.nodes
  { nodes := Φ.nodes.map (linNode cs)
    outputs := Φ.outputs }

/-- `linearizeCircuit Φ` is in `InNormalLinearForm`, has `size = Φ.size` and `depth ≤ Φ.depth`,
computes `homogeneousComponent 1` of every wire, and preserves every linear output polynomial over
any `[CommRing R]` (needed division-free in Raz Proposition 3.11 over `F[X]`). -/
theorem linearizeCircuit_spec {R : Type} [CommRing R] {n m : ℕ}
    (Φ : UArithCircuit R n m) (hWF : Φ.WellFormed = true) :
    let Ψ := linearizeCircuit Φ
    InNormalLinearForm Ψ.toGraph ∧
    Ψ.size = Φ.size ∧
    Ψ.depth ≤ Φ.depth ∧
    (∀ v < Φ.nodes.length,
      Ψ.toMvPolyWire v = MvPolynomial.homogeneousComponent 1 (Φ.toMvPolyWire v)) ∧
    ((∀ j : Fin m, MvPolynomial.IsHomogeneous (Φ.toMvPolyVec j) 1) →
      ∀ j : Fin m, Ψ.toMvPolyVec j = Φ.toMvPolyVec j) := by
  have hWF' := hWF
  simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, Bool.and_eq_true, UArithCircuit.toGraph] at hWF'
  let cs := circConstWires Φ.nodes; let fNode : UCircNode R n → UCircNode R n := linNode cs
  have hleaves : ∀ (k : ℕ) (ns : List (UCircNode R n)),
      uGraphNodesValidFrom k (ns.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) = true →
      ∀ nd ∈ ns, (nd.kind = .constOne ∨ (∃ i, nd.kind = .var i) → nd.edges = []) := by
    intro k ns
    induction ns generalizing k with
    | nil => intro _ _ hnd; simp at hnd
    | cons x xs ih =>
        intro hval nd hnd hk; simp only [List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true] at hval
        rcases List.mem_cons.mp hnd with rfl | hmem
        · have hv := hval.1
          simp only [UGraphNode.valid, Bool.and_eq_true] at hv
          rcases hk with hk1 | ⟨i, hki⟩
          · simp [hk1] at hv; exact hv.1
          · simp [hki] at hv; exact hv.1
        · exact ih (k + 1) hval.2 nd hmem hk
  have hleaf_Φ := hleaves 0 Φ.nodes hWF'.1
  have hf_ch : ∀ nd ∈ Φ.nodes,
      (fNode nd).edges.map Prod.fst = nd.edges.map Prod.fst := by
    intro nd hnd
    cases hk : nd.kind with
    | constOne => simp [fNode, linNode, hk, hleaf_Φ nd hnd (Or.inl hk)]
    | var i => simp [fNode, linNode, hk, hleaf_Φ nd hnd (Or.inr ⟨i, hk⟩)]
    | sum => simp [fNode, linNode, hk]
    | prod =>
        simp only [fNode, linNode, hk]
        have hlen : (prodExceptAux 1 (nd.edges.map fun p => p.2 * cs.getD p.1 0)).length =
            nd.edges.length := by rw [prodExceptAux_len, List.length_map]
        apply List.ext_getElem
        · rw [List.length_map, List.length_zipWith, hlen, min_self, List.length_map]
        · intro j hj1 hj2; simp [List.getElem_zipWith]
  have hvalid_lin : ∀ (k : ℕ) (ns : List (UCircNode R n)),
      (∀ nd ∈ ns, (nd.kind = .constOne ∨ ∃ i, nd.kind = .var i) → nd.edges = []) →
      uGraphNodesValidFrom k (ns.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) = true →
      uGraphNodesValidFrom k ((ns.map fNode).map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) =
        true := by
    intro k ns hl hval
    induction ns generalizing k with
    | nil => rfl
    | cons nd ns ih =>
        simp only [List.map_cons, uGraphNodesValidFrom, Bool.and_eq_true] at hval ⊢
        have hch_eq : (fNode nd).edges.map Prod.fst = nd.edges.map Prod.fst := by
          cases hk : nd.kind with
          | constOne => simp [fNode, linNode, hk, hl nd List.mem_cons_self (Or.inl hk)]
          | var i => simp [fNode, linNode, hk, hl nd List.mem_cons_self (Or.inr ⟨i, hk⟩)]
          | sum => simp [fNode, linNode, hk]
          | prod =>
              simp only [fNode, linNode, hk]
              have hlen : (prodExceptAux 1 (nd.edges.map fun p => p.2 * cs.getD p.1 0)).length =
                  nd.edges.length := by rw [prodExceptAux_len 1, List.length_map]
              apply List.ext_getElem
              · rw [List.length_map, List.length_zipWith, hlen, min_self, List.length_map]
              · intro j hj1 hj2; simp [List.getElem_zipWith]
        have hloc := hval.1; simp only [UGraphNode.valid, Bool.and_eq_true] at hloc ⊢
        refine ⟨⟨?_, ?_⟩, ih (k + 1) (fun x hx => hl x (List.mem_cons_of_mem nd hx)) hval.2⟩
        · cases hk : nd.kind <;> simp [fNode, linNode, hk]
        · simpa [hch_eq] using hloc.2
  have hinLin : InNormalLinearForm (linearizeCircuit Φ).toGraph := by
    refine ⟨?_, ?_⟩
    · simp only [UArithGraph.WellFormed, Bool.and_eq_true, linearizeCircuit, UArithCircuit.toGraph]
      exact ⟨hvalid_lin 0 Φ.nodes hleaf_Φ hWF'.1, by simpa using hWF'.2⟩
    · intro nd hnd
      simp only [linearizeCircuit, UArithCircuit.toGraph] at hnd
      rcases List.mem_map.mp hnd with ⟨nd0, hnd0, rfl⟩; rcases List.mem_map.mp hnd0 with ⟨nd1, _, rfl⟩
      cases hk : nd1.kind <;> simp [linNode, hk]
  have hsize_eq : (linearizeCircuit Φ).size = Φ.size := by
    simp only [UArithCircuit.size, UArithGraph.size, linearizeCircuit, UArithCircuit.toGraph,
      List.map_map, Function.comp_def, List.length_map]
    congr 1
    refine List.map_congr_left fun nd hnd => ?_
    simpa [fNode, List.length_map] using congrArg List.length (hf_ch nd hnd)
  have hdepth_le : (linearizeCircuit Φ).depth ≤ Φ.depth := by
    have hnd_eq : (linearizeCircuit Φ).toGraph.nodeDepths = Φ.toGraph.nodeDepths := by
      have hgen : ∀ (ns : List (UCircNode R n)),
          (∀ nd ∈ ns, (nd.kind = .constOne ∨ ∃ i, nd.kind = .var i) → nd.edges = []) →
          ∀ acc : List ℕ,
            ((ns.map fNode).map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)).foldl
              (fun ds nd => ds ++ [nd.depthStep ds]) acc =
            (ns.map fun nd => (⟨nd.kind, nd.edges.map Prod.fst⟩ : UGraphNode n)).foldl
              (fun ds nd => ds ++ [nd.depthStep ds]) acc := by
        intro ns hl
        induction ns with
        | nil => intro acc; rfl
        | cons nd ns ih =>
            intro acc
            have hstep : UGraphNode.depthStep acc ⟨(fNode nd).kind, (fNode nd).edges.map Prod.fst⟩ =
                UGraphNode.depthStep acc ⟨nd.kind, nd.edges.map Prod.fst⟩ := by
              cases hk : nd.kind with
              | constOne => simp [fNode, linNode, hk, UGraphNode.depthStep]
              | var i =>
                  simp [fNode, linNode, hk, UGraphNode.depthStep, hl nd List.mem_cons_self (Or.inr ⟨i, hk⟩)]
              | sum => simp [fNode, linNode, hk, UGraphNode.depthStep]
              | prod =>
                  have hlen : (prodExceptAux 1 (nd.edges.map fun p => p.2 * cs.getD p.1 0)).length =
                      nd.edges.length := by rw [prodExceptAux_len, List.length_map]
                  have hch_eq : (List.zipWith (fun fac p => (p.1, p.2 * fac))
                      (prodExceptAux 1 (nd.edges.map fun p => p.2 * cs.getD p.1 0))
                      nd.edges).map Prod.fst = nd.edges.map Prod.fst := by
                    apply List.ext_getElem
                    · rw [List.length_map, List.length_zipWith, hlen, min_self, List.length_map]
                    · intro j hj1 hj2; simp [List.getElem_zipWith]
                  have hch_emp : ((List.zipWith (fun fac p => (p.1, p.2 * fac))
                      (prodExceptAux 1 (nd.edges.map fun p => p.2 * cs.getD p.1 0))
                      nd.edges).map Prod.fst).isEmpty = (nd.edges.map Prod.fst).isEmpty := by
                    cases nd.edges <;> simp [prodExceptAux]
                  simp only [fNode, linNode, hk, UGraphNode.depthStep]; rw [hch_emp, hch_eq]
            simp only [List.map_cons, List.foldl_cons, hstep]
            exact ih (fun x hx => hl x (List.mem_cons_of_mem nd hx)) _
      exact hgen Φ.nodes hleaf_Φ []
    simp [UArithCircuit.depth, UArithGraph.depth, hnd_eq]
  have hwire : ∀ v < Φ.nodes.length,
      (linearizeCircuit Φ).toMvPolyWire v =
        MvPolynomial.homogeneousComponent 1 (Φ.toMvPolyWire v) := by
    have hgen : ∀ (pref : List (UCircNode R n)),
        (∃ rest : List (UCircNode R n), Φ.nodes = pref ++ rest) →
        uGraphNodesValidFrom 0 (pref.map fun nd => ⟨nd.kind, nd.edges.map Prod.fst⟩) = true →
        ∀ v < pref.length,
          (uEvalList (pref.map fNode)).getD v 0 =
            MvPolynomial.homogeneousComponent 1 ((uEvalList pref).getD v 0) := by
      intro pref
      induction pref using List.reverseRecOn with
      | nil => intro _ _ v hv; cases hv
      | append_singleton pref nd ih =>
          intro ⟨rest, hsplit⟩ hval v hv
          have hpref_split : ∃ rest', Φ.nodes = pref ++ rest' :=
            ⟨nd :: rest, by simpa [List.append_assoc] using hsplit⟩
          rw [List.map_append, List.map_singleton, uGraphNodesValidFrom_append, Bool.and_eq_true]
            at hval
          have ih' := ih hpref_split hval.1; rw [List.length_append, List.length_singleton] at hv
          have hloc := hval.2
          simp only [uGraphNodesValidFrom, Bool.and_eq_true, UGraphNode.valid, List.length_map,
            List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂] at hloc
          have hch : ∀ p ∈ nd.edges, p.1 < pref.length := by simpa using hloc.1.2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
          · have hlt' : v < (pref.map fNode).length := by simpa using hlt
            rw [List.map_append, List.map_singleton, uCircEvalWires_append_eq (pref.map fNode) _ hlt',
              uCircEvalWires_append_eq pref _ hlt]
            exact ih' v hlt
          · have hlen1 : (pref.map fNode).length = pref.length := by simp
            rw [List.map_append, List.map_singleton, ← hlen1, uEvalList_snoc_self, hlen1, uEvalList_snoc_self]
            cases hk : nd.kind with
            | constOne =>
                simp [fNode, linNode, hk, UCircNode.evalStep,
                  MvPolynomial.homogeneousComponent_eq_zero (1 : ℕ) (1 : MvPolynomial (Fin n) R)
                    (by simp)]
            | var i =>
                have hX1 : MvPolynomial.homogeneousComponent 1 (MvPolynomial.X i :
                    MvPolynomial (Fin n) R) = MvPolynomial.X i :=
                  MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X R i)
                simp [fNode, linNode, hk, UCircNode.evalStep, hX1]
            | sum =>
                have hk1 : (fNode nd).kind = .sum := by simp [fNode, linNode, hk]
                have hed1 : (fNode nd).edges = nd.edges := by simp [fNode, linNode, hk]
                rw [uCircEvalStep_sum _ _ _ _ hk1, uCircEvalStep_sum _ _ _ _ hk, hed1, map_list_sum, List.map_map]
                congr 1
                refine List.map_congr_left fun p hp => ?_
                simp only [Function.comp_def]; rw [MvPolynomial.homogeneousComponent_C_mul, ih' p.1 (hch p hp)]
            | prod =>
                have hcs_p : ∀ p ∈ nd.edges, cs.getD p.1 0 =
                    ((uEvalList pref).getD p.1 0).coeff 0 := by
                  intro p hp
                  have hpu := hch p hp
                  have hlt_tot : p.1 < Φ.nodes.length := by
                    rw [hsplit, List.length_append, List.length_append, List.length_singleton]; omega
                  have hc := circConstWires_eq_coeff_zero Φ.nodes p.1 hlt_tot; dsimp only [cs]
                  rw [hc, hsplit, show (pref ++ [nd]) ++ rest = pref ++ ([nd] ++ rest) by simp [List.append_assoc]]
                  rw [uCircEvalWires_append_eq pref ([nd] ++ rest) hpu]
                simp only [fNode, linNode, hk, UCircNode.evalStep]
                have hps_prod := homogeneousComponent_one_list_prod (1 : MvPolynomial (Fin n) R)
                  (nd.edges.map fun p => MvPolynomial.C p.2 * (uEvalList pref).getD p.1 0)
                have h10 : (1 : MvPolynomial (Fin n) R).coeff 0 = 1 := by simp
                have h1h : MvPolynomial.homogeneousComponent 1 (1 : MvPolynomial (Fin n) R) = 0 :=
                  MvPolynomial.homogeneousComponent_eq_zero (1 : ℕ) (1 : MvPolynomial (Fin n) R)
                    (by simp)
                rw [one_mul, h1h, mul_zero, zero_add, h10, List.map_map] at hps_prod
                have hcoeff_map :
                    (nd.edges.map ((fun q : MvPolynomial (Fin n) R => q.coeff 0) ∘
                      (fun p => MvPolynomial.C p.2 * (uEvalList pref).getD p.1 0))) =
                      nd.edges.map fun p => p.2 * cs.getD p.1 0 := by
                  refine List.map_congr_left fun p hp => ?_
                  simp only [Function.comp_def, MvPolynomial.coeff_C_mul, hcs_p p hp]
                rw [hcoeff_map] at hps_prod; rw [hps_prod]
                have hzip_eq : ∀ (facs : List R) (es : List (ℕ × R)),
                    facs.length = es.length → (∀ p ∈ es, p.1 < pref.length) →
                    ((List.zipWith (fun fac p => (p.1, p.2 * fac)) facs es).map fun q =>
                      MvPolynomial.C q.2 * (uEvalList (pref.map fNode)).getD q.1 0).sum =
                    (List.zipWith (fun k q => MvPolynomial.C k * MvPolynomial.homogeneousComponent 1 q)
                      facs (es.map fun p => MvPolynomial.C p.2 * (uEvalList pref).getD p.1 0)).sum := by
                  intro facs es hlen hes
                  induction es generalizing facs with
                  | nil =>
                      cases facs with
                      | nil => simp
                      | cons _ _ => simp at hlen
                  | cons e es ihe =>
                      cases facs with
                      | nil => simp at hlen
                      | cons fac facs =>
                          simp only [List.length_cons] at hlen
                          have he := hes e List.mem_cons_self
                          simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons]
                          have hhead : MvPolynomial.C (e.2 * fac) *
                              (uEvalList (pref.map fNode)).getD e.1 0 =
                              MvPolynomial.C fac * MvPolynomial.homogeneousComponent 1
                                (MvPolynomial.C e.2 * (uEvalList pref).getD e.1 0) := by
                            rw [ih' e.1 he, MvPolynomial.homogeneousComponent_C_mul, map_mul]; ring
                          rw [hhead, ihe facs (by omega) fun q hq => hes q (List.mem_cons_of_mem e hq)]
                exact hzip_eq _ _ (by rw [prodExceptAux_len 1, List.length_map]) hch
    exact hgen Φ.nodes ⟨[], by simp⟩ hWF'.1
  refine ⟨hinLin, hsize_eq, hdepth_le, hwire, fun hhom j => ?_⟩
  have hj_lt : Φ.outputs j < Φ.nodes.length := by
    simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies, List.length_map] at hWF'
    exact hWF'.2 j
  change (linearizeCircuit Φ).toMvPolyWire (Φ.outputs j) = Φ.toMvPolyVec j; rw [hwire (Φ.outputs j) hj_lt]
  exact MvPolynomial.homogeneousComponent_eq_self (hhom j)

end NormalLinearForm
/-! ## Section 3: Computable Homogeneous Monomial Basis and Coefficient Isomorphism `H` (Raz §3.1) -/

section CoefficientIsomorphism

private theorem hockeyStickChoose (k : ℕ) :
    ∀ r : ℕ, ∑ j ∈ Finset.range (r + 1), Nat.choose (k + j) j = Nat.choose (k + 1 + r) r
  | 0 => by simp
  | r + 1 => by
      rw [Finset.sum_range_succ, hockeyStickChoose k r,
        show k + 1 + (r + 1) = (k + 1 + r).succ by omega, show r + 1 = r.succ by rfl,
        Nat.choose_succ_succ, show k + (r + 1) = k + 1 + r by omega]

/-- Convert a finite exponent tuple `f : Fin n → ℕ` into a `Fin n →₀ ℕ` monomial. -/
noncomputable def expToMonom {n : ℕ} (f : Fin n → ℕ) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single i (f i)

/-- Coordinate lookup in `expToMonom f` equals `f i`. -/
@[simp] theorem expToMonom_apply {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    expToMonom f i = f i := by
  simp [expToMonom, Finsupp.single_apply]

/-- `expToMonom` is injective on `Fin n → ℕ`. -/
theorem expToMonom_inj {n : ℕ} : Function.Injective (expToMonom (n := n)) := fun _ _ h =>
  funext fun i => by simpa [expToMonom_apply] using congrFun (congrArg DFunLike.coe h) i

/-- Total degree of `expToMonom f` equals `∑ i, f i`. -/
theorem expToMonom_weight {n : ℕ} (f : Fin n → ℕ) :
    (Finsupp.weight (fun _ => (1 : ℕ)) (expToMonom f) : ℕ) = ∑ i : Fin n, f i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, expToMonom_apply]

/-- Prepend exponent `c` to an exponent tuple `g : Fin n → ℕ`. -/
def consNat {n : ℕ} (c : ℕ) (g : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons c g

private theorem consNat_inj {n : ℕ} (c : ℕ) :
    Function.Injective (consNat (n := n) c) := fun _ _ h =>
  funext fun i => by simpa [consNat] using congrFun h i.succ

/-- Computable lexicographic enumeration of all degree-`r` exponent tuples in `n` variables. -/
def homogExps : (n r : ℕ) → List (Fin n → ℕ)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | n + 1, r => (List.range (r + 1)).flatMap fun c => (homogExps n (r - c)).map (consNat c)

/-- Membership in `homogExps n r` characterizes tuples summing to `r`. -/
theorem mem_homogExps_iff : ∀ {n r : ℕ} (f : Fin n → ℕ), f ∈ homogExps n r ↔ (∑ i : Fin n, f i) = r
  | 0, 0, f => by simp [homogExps, Subsingleton.elim f Fin.elim0]
  | 0, _ + 1, _ => by simp [homogExps]
  | n + 1, r, f => by
      simp only [homogExps, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨c, hc, g, hg, rfl⟩
        rw [Fin.sum_univ_succ]
        have hsum := (mem_homogExps_iff g).mp hg; simp only [consNat, Fin.cons_zero, Fin.cons_succ]
        have hc' := Nat.lt_succ_iff.mp hc; omega
      · intro hsum
        have h0le : f 0 ≤ r :=
          (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans
            hsum.le
        refine ⟨f 0, Nat.lt_succ_of_le h0le, fun i => f i.succ, (mem_homogExps_iff _).mpr ?_, ?_⟩
        · rw [Fin.sum_univ_succ] at hsum; omega
        · ext j; refine Fin.cases rfl (fun _ => rfl) j

/-- `homogExps n r` contains no duplicate exponent tuples. -/
theorem homogExps_nodup : ∀ (n r : ℕ), (homogExps n r).Nodup
  | 0, 0 => by simp [homogExps]
  | 0, _ + 1 => by simp [homogExps]
  | n + 1, r => by
      dsimp only [homogExps]; rw [List.nodup_flatMap]
      refine ⟨fun c _ => (homogExps_nodup n (r - c)).map (consNat_inj c), ?_⟩
      exact (List.nodup_range (n := r + 1)).imp fun hne f hf1 hf2 => by
        rcases List.mem_map.mp hf1 with ⟨g₁, _, rfl⟩; rcases List.mem_map.mp hf2 with ⟨g₂, _, hcons⟩
        have h0 := congrFun hcons 0; simp only [consNat, Fin.cons_zero] at h0; exact hne h0.symm

private theorem list_sum_map_range (f : ℕ → ℕ) :
    ∀ m : ℕ, ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i
  | 0 => by simp
  | m + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        list_sum_map_range f m, Finset.sum_range_succ]

/-- For `1 ≤ n`, `homogExps n r` has exact length `Nat.choose (n + r - 1) r`. -/
theorem homogExps_length : ∀ {n : ℕ} (_hn : 1 ≤ n) (r : ℕ),
    (homogExps n r).length = Nat.choose (n + r - 1) r
  | 0, hn, _ => by omega
  | 1, _, r => by
      dsimp only [homogExps]; rw [List.length_flatMap]
      have hmap : (List.range (r + 1)).map (fun c => ((homogExps 0 (r - c)).map (consNat c)).length) =
          (List.range (r + 1)).map (fun c => (homogExps 0 (r - c)).length) :=
        List.map_congr_left fun c _ => by simp
      rw [hmap, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have h0 : ((List.range r).map fun c => (homogExps 0 (r - c)).length).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          obtain ⟨k, hk⟩ : ∃ k, r - c = k + 1 := ⟨r - c - 1, by have := List.mem_range.mp hc; omega⟩
          simp [hk, homogExps]
      rw [h0, zero_add, Nat.sub_self]; simp [homogExps]
  | n + 2, _, r => by
      rw [homogExps, List.length_flatMap, list_sum_map_range]
      have hmap : ∑ c ∈ Finset.range (r + 1),
          ((homogExps (n + 1) (r - c)).map (consNat c)).length =
          ∑ c ∈ Finset.range (r + 1), Nat.choose (n + (r - c)) (r - c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [List.length_map, homogExps_length (by omega) (r - c), show n + 1 + (r - c) - 1 = n + (r - c) by omega]
      rw [hmap]
      have hrefl := Finset.sum_range_reflect (fun c => Nat.choose (n + c) c) (r + 1)
      have hcon : ∑ j ∈ Finset.range (r + 1), Nat.choose (n + (r + 1 - 1 - j)) (r + 1 - 1 - j) =
          ∑ j ∈ Finset.range (r + 1), Nat.choose (n + (r - j)) (r - j) :=
        Finset.sum_congr rfl fun j _ => by simp
      rw [← hcon, hrefl, show n + 2 + r - 1 = n + 1 + r by omega]; exact hockeyStickChoose n r

/-- Canonical `k`-th homogeneous degree-`r` monomial over `n ≥ 1` variables (`k < C(n + r - 1, r)`). -/
noncomputable def homogMonomAt {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (k : Fin (Nat.choose (n + r - 1) r)) : Fin n →₀ ℕ :=
  expToMonom ((homogExps n r).get ⟨k.val, by rw [homogExps_length hn r]; exact k.isLt⟩)

/-- Every canonical monomial `homogMonomAt hn r k` has total degree `r`. -/
theorem homogMonomAt_sum {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (k : Fin (Nat.choose (n + r - 1) r)) :
    (∑ i : Fin n, homogMonomAt hn r k i) = r := by
  have hk : k.val < (homogExps n r).length := by rw [homogExps_length hn r]; exact k.isLt
  have hmem := List.getElem_mem hk
  simpa [homogMonomAt, expToMonom_apply, List.get_eq_getElem] using (mem_homogExps_iff _).mp hmem

/-- Distinct indices map to distinct monomials under `homogMonomAt hn r`. -/
theorem homogMonomAt_inj {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    Function.Injective (homogMonomAt hn r) := fun a b hab => by
  have h1 := expToMonom_inj hab
  have hltA : a.val < (homogExps n r).length := by rw [homogExps_length hn r]; exact a.isLt
  have hltB : b.val < (homogExps n r).length := by rw [homogExps_length hn r]; exact b.isLt
  simp only [List.get_eq_getElem] at h1; exact Fin.ext (((homogExps_nodup n r).getElem_inj_iff).mp h1)

/-- Every degree-`r` monomial `m : Fin n →₀ ℕ` equals `homogMonomAt hn r k` for some index `k`. -/
theorem homogMonomAt_surj {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (m : Fin n →₀ ℕ)
    (hm : (∑ i : Fin n, m i) = r) :
    ∃ k : Fin (Nat.choose (n + r - 1) r), homogMonomAt hn r k = m := by
  have hmem : (fun i => m i) ∈ homogExps n r := (mem_homogExps_iff _).mpr hm
  obtain ⟨k, hlt, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨k, by rw [← homogExps_length hn r]; exact hlt⟩, ?_⟩
  ext i
  simp [homogMonomAt, expToMonom_apply, List.get_eq_getElem, hget]

/-- Single-polynomial coefficient isomorphism `H : M → R^{C(n + r - 1, r)}` (Raz §3.1 / §5.1). -/
noncomputable def coeffIsoSingle {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (g : MvPolynomial (Fin n) R) (k : Fin (Nat.choose (n + r - 1) r)) : R :=
  g.coeff (homogMonomAt hn r k)

/-- Reconstruct a homogeneous degree-`r` polynomial from its coefficient vector `v`. -/
noncomputable def polyFromCoeffs {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (v : Fin (Nat.choose (n + r - 1) r) → R) : MvPolynomial (Fin n) R :=
  ∑ k : Fin (Nat.choose (n + r - 1) r),
    MvPolynomial.C (v k) * MvPolynomial.monomial (homogMonomAt hn r k) 1

/-- `polyFromCoeffs hn r v` is always homogeneous of degree `r`. -/
theorem polyFromCoeffs_isHomogeneous {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (v : Fin (Nat.choose (n + r - 1) r) → R) :
    (polyFromCoeffs hn r v).IsHomogeneous r := by
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ r fun k _ => ?_
  have hm : MvPolynomial.IsHomogeneous (MvPolynomial.monomial (homogMonomAt hn r k) (1 : R)) r := by
    intro m hm'; rw [MvPolynomial.coeff_monomial] at hm'
    split_ifs at hm' with h
    · rw [← h]
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using homogMonomAt_sum hn r k
    · exact absurd rfl hm'
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) (v k)).mul hm

/-- Right-inverse property: `coeffIsoSingle` extracts the exact vector `v` from `polyFromCoeffs`. -/
@[simp] theorem coeffIsoSingle_polyFromCoeffs {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (v : Fin (Nat.choose (n + r - 1) r) → R) :
    coeffIsoSingle hn r (polyFromCoeffs hn r v) = v := by
  funext k
  simp only [coeffIsoSingle, polyFromCoeffs, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hne
    have hneq : homogMonomAt hn r j ≠ homogMonomAt hn r k := fun h => hne (homogMonomAt_inj hn r h); simp [hneq]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- Left-inverse property on degree-`r` homogeneous polynomials. -/
theorem polyFromCoeffs_coeffIsoSingle {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) {r : ℕ}
    {g : MvPolynomial (Fin n) R} (hg : g.IsHomogeneous r) :
    polyFromCoeffs hn r (coeffIsoSingle hn r g) = g := by
  ext m
  simp only [polyFromCoeffs, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  by_cases hm : (∑ i : Fin n, m i) = r
  · obtain ⟨k₀, hk₀⟩ := homogMonomAt_surj hn m hm
    rw [Finset.sum_eq_single k₀]
    · simp [coeffIsoSingle, hk₀]
    · intro j _ hne
      have hneq : homogMonomAt hn r j ≠ m := fun h => hne (homogMonomAt_inj hn r (h.trans hk₀.symm)); simp [hneq]
    · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
  · have hzero : (∑ k : Fin (Nat.choose (n + r - 1) r),
        coeffIsoSingle hn r g k * (if homogMonomAt hn r k = m then (1 : R) else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hneq : homogMonomAt hn r k ≠ m := fun h => hm (by rw [← h]; exact homogMonomAt_sum hn r k); simp [hneq]
    rw [hzero]
    by_contra hne
    have hdeg := hg (Ne.symm hne); rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg; exact hm hdeg

/-- Injectivity of `coeffIsoSingle` on degree-`r` homogeneous polynomials. -/
theorem coeffIsoSingle_inj {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) {r : ℕ}
    {g₁ g₂ : MvPolynomial (Fin n) R} (h₁ : g₁.IsHomogeneous r) (h₂ : g₂.IsHomogeneous r)
    (heq : coeffIsoSingle hn r g₁ = coeffIsoSingle hn r g₂) : g₁ = g₂ := by
  rw [← polyFromCoeffs_coeffIsoSingle hn h₁, ← polyFromCoeffs_coeffIsoSingle hn h₂, heq]

/-- Ring-homomorphism naturality of `coeffIsoSingle`. -/
theorem coeffIsoSingle_map {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (φ : A →+* B) (g : MvPolynomial (Fin n) A) (k : Fin (Nat.choose (n + r - 1) r)) :
    coeffIsoSingle hn r (MvPolynomial.map φ g) k = φ (coeffIsoSingle hn r g k) := by
  simp [coeffIsoSingle, MvPolynomial.coeff_map]

/-- Linear-combination naturality of `coeffIsoSingle` on sums. -/
@[simp] theorem coeffIsoSingle_sum {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin n) R)
    (k : Fin (Nat.choose (n + r - 1) r)) :
    coeffIsoSingle hn r (∑ i ∈ s, f i) k = ∑ i ∈ s, coeffIsoSingle hn r (f i) k := by
  simp [coeffIsoSingle]

/-- Tuple coefficient isomorphism `H : M^n → R^{n · C(n + r - 1, r)}` (Raz §3.1). -/
noncomputable def coeffIsoVec {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (g : Fin n → MvPolynomial (Fin n) R)
    (idx : Fin (n * Nat.choose (n + r - 1) r)) : R :=
  let pr := finProdFinEquiv.symm idx
  coeffIsoSingle hn r (g pr.1) pr.2

/-- Reconstruct an `n`-tuple of degree-`r` homogeneous polynomials from a flat coefficient vector. -/
noncomputable def vecFromCoeffs {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (v : Fin (n * Nat.choose (n + r - 1) r) → R) (i : Fin n) : MvPolynomial (Fin n) R :=
  polyFromCoeffs hn r fun k => v (finProdFinEquiv (i, k))

/-- Every component of `vecFromCoeffs` is homogeneous of degree `r`. -/
theorem vecFromCoeffs_isHomogeneous {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (v : Fin (n * Nat.choose (n + r - 1) r) → R) (i : Fin n) :
    (vecFromCoeffs hn r v i).IsHomogeneous r :=
  polyFromCoeffs_isHomogeneous hn r _

/-- Right-inverse property for `coeffIsoVec`. -/
@[simp] theorem coeffIsoVec_vecFromCoeffs {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (v : Fin (n * Nat.choose (n + r - 1) r) → R) :
    coeffIsoVec hn r (vecFromCoeffs hn r v) = v := by
  funext idx
  simp only [coeffIsoVec, vecFromCoeffs, coeffIsoSingle_polyFromCoeffs, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Left-inverse property for `coeffIsoVec` on tuples of degree-`r` homogeneous polynomials. -/
theorem vecFromCoeffs_coeffIsoVec {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) {r : ℕ}
    {g : Fin n → MvPolynomial (Fin n) R} (hg : ∀ i, (g i).IsHomogeneous r) :
    vecFromCoeffs hn r (coeffIsoVec hn r g) = g := by
  funext i
  have hsub : (fun k => coeffIsoVec hn r g (finProdFinEquiv (i, k))) = coeffIsoSingle hn r (g i) := by
    funext k; simp [coeffIsoVec]
  simp only [vecFromCoeffs, hsub]; exact polyFromCoeffs_coeffIsoSingle hn (hg i)

/-- Injectivity of `coeffIsoVec` on tuples of degree-`r` homogeneous polynomials. -/
theorem coeffIsoVec_inj {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) {r : ℕ}
    {g₁ g₂ : Fin n → MvPolynomial (Fin n) R}
    (h₁ : ∀ i, (g₁ i).IsHomogeneous r) (h₂ : ∀ i, (g₂ i).IsHomogeneous r)
    (heq : coeffIsoVec hn r g₁ = coeffIsoVec hn r g₂) : g₁ = g₂ := by
  rw [← vecFromCoeffs_coeffIsoVec hn h₁, ← vecFromCoeffs_coeffIsoVec hn h₂, heq]

/-- Ring-homomorphism naturality of `coeffIsoVec`. -/
theorem coeffIsoVec_map {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (φ : A →+* B) (g : Fin n → MvPolynomial (Fin n) A)
    (idx : Fin (n * Nat.choose (n + r - 1) r)) :
    coeffIsoVec hn r (fun i => MvPolynomial.map φ (g i)) idx = φ (coeffIsoVec hn r g idx) := by
  simp [coeffIsoVec, coeffIsoSingle_map]

end CoefficientIsomorphism

section TupleIso

/-- Generalized `m`-output tuple coefficient isomorphism
`H_m : M^m → R^{m · C(n + r - 1, r)}`. -/
noncomputable def coeffIsoTuple {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (m r : ℕ)
    (g : Fin m → MvPolynomial (Fin n) R) (idx : Fin (m * Nat.choose (n + r - 1) r)) : R :=
  let pr := finProdFinEquiv.symm idx
  coeffIsoSingle hn r (g pr.1) pr.2

/-- Reconstruct an `m`-tuple of degree-`r` homogeneous polynomials over `Fin n` from its vector. -/
noncomputable def tupleFromCoeffs {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (m r : ℕ)
    (v : Fin (m * Nat.choose (n + r - 1) r) → R) (i : Fin m) : MvPolynomial (Fin n) R :=
  polyFromCoeffs hn r fun k => v (finProdFinEquiv (i, k))

/-- Every component of `tupleFromCoeffs` is homogeneous of degree `r`. -/
theorem tupleFromCoeffs_isHomogeneous {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (m r : ℕ)
    (v : Fin (m * Nat.choose (n + r - 1) r) → R) (i : Fin m) :
    (tupleFromCoeffs hn m r v i).IsHomogeneous r :=
  polyFromCoeffs_isHomogeneous hn r _

/-- Right-inverse property for `coeffIsoTuple`. -/
@[simp] theorem coeffIsoTuple_tupleFromCoeffs {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (m r : ℕ) (v : Fin (m * Nat.choose (n + r - 1) r) → R) :
    coeffIsoTuple hn m r (tupleFromCoeffs hn m r v) = v := by
  funext idx
  simp only [coeffIsoTuple, tupleFromCoeffs, coeffIsoSingle_polyFromCoeffs, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Left-inverse property for `coeffIsoTuple` on tuples of degree-`r` homogeneous polynomials. -/
theorem tupleFromCoeffs_coeffIsoTuple {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) {m r : ℕ}
    {g : Fin m → MvPolynomial (Fin n) R} (hg : ∀ i, (g i).IsHomogeneous r) :
    tupleFromCoeffs hn m r (coeffIsoTuple hn m r g) = g := by
  funext i
  have hsub : (fun k => coeffIsoTuple hn m r g (finProdFinEquiv (i, k))) =
      coeffIsoSingle hn r (g i) := by
    funext k; simp [coeffIsoTuple]
  simp only [tupleFromCoeffs, hsub]; exact polyFromCoeffs_coeffIsoSingle hn (hg i)

/-- Injectivity of `coeffIsoTuple` on tuples of degree-`r` homogeneous polynomials. -/
theorem coeffIsoTuple_inj {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) {m r : ℕ}
    {g₁ g₂ : Fin m → MvPolynomial (Fin n) R}
    (h₁ : ∀ i, (g₁ i).IsHomogeneous r) (h₂ : ∀ i, (g₂ i).IsHomogeneous r)
    (heq : coeffIsoTuple hn m r g₁ = coeffIsoTuple hn m r g₂) : g₁ = g₂ := by
  rw [← tupleFromCoeffs_coeffIsoTuple hn h₁, ← tupleFromCoeffs_coeffIsoTuple hn h₂, heq]

/-- Ring-homomorphism naturality of `coeffIsoTuple`. -/
theorem coeffIsoTuple_map {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (hn : 1 ≤ n) (m r : ℕ)
    (φ : A →+* B) (g : Fin m → MvPolynomial (Fin n) A)
    (idx : Fin (m * Nat.choose (n + r - 1) r)) :
    coeffIsoTuple hn m r (fun i => MvPolynomial.map φ (g i)) idx = φ (coeffIsoTuple hn m r g idx) := by
  simp [coeffIsoTuple, coeffIsoSingle_map]

/-- Specialization: `coeffIsoVec` equals `coeffIsoTuple hn n r`. -/
theorem coeffIsoVec_eq_coeffIsoTuple {R : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (g : Fin n → MvPolynomial (Fin n) R) :
    coeffIsoVec hn r g = coeffIsoTuple hn n r g := rfl

end TupleIso

/-! ## Section 4: Universal Homogeneous Graph `univHomogGraph` and `Γ_G` (Raz §§2.2, 3.1–3.2) -/

section GammaGraphAndProp3

private theorem uEvalWires_mapWeights {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
    (φ : A →+* B) :
    ∀ (ns : List (UCircNode A n)) (acc : List (MvPolynomial (Fin n) A)),
      (ns.map fun nd => ({ kind := nd.kind, edges := nd.edges.map fun p => (p.1, φ p.2) } :
          UCircNode B n)).foldl
          (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals])
          (acc.map (MvPolynomial.map φ)) =
        (ns.foldl (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals])
          acc).map (MvPolynomial.map φ)
  | [], _ => rfl
  | nd :: ns, acc => by
      let ψ : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) B := MvPolynomial.map φ
      have hgd : ∀ k, (acc.map ψ).getD k 0 = ψ (acc.getD k 0) := fun k => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
        cases acc[k]? <;> simp [map_zero]
      have hstep :
          ({ kind := nd.kind, edges := nd.edges.map fun p => (p.1, φ p.2) } :
            UCircNode B n).evalStep MvPolynomial.C MvPolynomial.X (acc.map ψ) =
            ψ (nd.evalStep MvPolynomial.C MvPolynomial.X acc) := by
        cases hkind : nd.kind with
        | constOne => simp [UCircNode.evalStep, hkind]
        | var i => simp [UCircNode.evalStep, hkind, ψ]
        | sum =>
            simp only [UCircNode.evalStep, hkind, hgd, map_list_sum, List.map_map,
              Function.comp_def, map_mul, ψ, MvPolynomial.map_C]
        | prod =>
            simp only [UCircNode.evalStep, hkind, hgd, map_list_prod, List.map_map,
              Function.comp_def, map_mul, ψ, MvPolynomial.map_C]
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep, ← List.map_singleton, ← List.map_append]
      exact uEvalWires_mapWeights φ ns (acc ++ [nd.evalStep MvPolynomial.C MvPolynomial.X acc])

/-- Mapping edge weights through `φ : A →+* B` commutes with `UArithGraph.assignSumEdges` on
wire and output evaluation in `MvPolynomial (Fin n)`. -/
theorem map_toMvPolyWire_assignSumEdges {A B : Type} [CommRing A] [CommRing B]
    {n m : ℕ} (G : UArithGraph n m) (φ : A →+* B) (y : ℕ → A) (v : ℕ) :
    MvPolynomial.map φ ((G.assignSumEdges y).toMvPolyWire v) =
      (G.assignSumEdges fun k => φ (y k)).toMvPolyWire v := by
  have hnodes :
      ((G.assignSumEdges y).nodes.map fun nd =>
        ({ kind := nd.kind, edges := nd.edges.map fun p => (p.1, φ p.2) } : UCircNode B n)) =
        (G.assignSumEdges fun k => φ (y k)).nodes := by
    simp only [UArithGraph.assignSumEdges]
    apply List.ext_getElem
    · simp
    · intro k hk _
      simp only [List.length_map, List.length_mapIdx] at hk; simp only [List.getElem_map, List.getElem_mapIdx]
      cases G.nodes[k].kind with
      | constOne | var _ | prod => simp [List.map_map, Function.comp_def]
      | sum =>
          simp only [UCircNode.mk.injEq, true_and]
          refine List.ext_getElem (by simp) fun j hj _ => by
            simp only [List.length_map, List.length_mapIdx] at hj; simp [List.getElem_map, List.getElem_mapIdx]
  have hw := uEvalWires_mapWeights φ (G.assignSumEdges y).nodes []; rw [List.map_nil, hnodes] at hw
  let ψ : MvPolynomial (Fin n) A →+* MvPolynomial (Fin n) B := MvPolynomial.map φ
  have hgd : ∀ xs : List (MvPolynomial (Fin n) A), (xs.map ψ).getD v 0 = ψ (xs.getD v 0) :=
    fun xs => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
      cases xs[v]? <;> simp [map_zero]
  dsimp only [UArithCircuit.toMvPolyWire, UArithCircuit.evalWires]
  change ψ (((G.assignSumEdges y).evalWires MvPolynomial.C MvPolynomial.X).getD v 0) = _; rw [← hgd]
  exact congrArg (fun l => l.getD v 0) hw.symm

/-- Mapping edge weights through `φ : A →+* B` commutes with `UArithGraph.assignSumEdges` on all
output vectors. -/
theorem map_toMvPolyVec_assignSumEdges {A B : Type} [CommRing A] [CommRing B]
    {n m : ℕ} (G : UArithGraph n m) (φ : A →+* B) (y : ℕ → A) (j : Fin m) :
    MvPolynomial.map φ ((G.assignSumEdges y).toMvPolyVec j) =
      (G.assignSumEdges fun k => φ (y k)).toMvPolyVec j :=
  map_toMvPolyWire_assignSumEdges G φ y (G.outputs j)

/-- **Raz (2010) `Γ_G` Polynomial Map (`gammaGraph`):** for any circuit-graph `G : UArithGraph n m`
with `s = G.sumEdges` edges reaching `.sum` gates, `(gammaGraph hn r G)` maps each assignment
`(y₀, …, y_{s-1})` of `.sum` edge weights (with `.prod`/leaf edges set to `1`) to `H(g₁, …, g_m)`,
where `g` is computed by `G.assignSumEdges y`. -/
noncomputable def gammaGraph {F : Type} [CommRing F] {n m : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (G : UArithGraph n m) : Fin (m * Nat.choose (n + r - 1) r) → MvPolynomial (Fin G.sumEdges) F :=
  let s := G.sumEdges
  let ΦY : UArithCircuit (MvPolynomial (Fin s) F) n m :=
    G.assignSumEdges fun idx => if h : idx < s then MvPolynomial.X ⟨idx, h⟩ else 0
  coeffIsoTuple hn m r ΦY.toMvPolyVec

/-- Evaluating `gammaGraph hn r G` at `y : Fin G.sumEdges → F` equals applying `coeffIsoTuple` to
the circuit `G.assignSumEdges` instantiated with weights `y`. -/
theorem gammaGraph_evalAt {F : Type} [Field F] {n m : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (G : UArithGraph n m) (y : Fin G.sumEdges → F) :
    PolyMap.evalAt (gammaGraph (F := F) hn r G) y =
      coeffIsoTuple hn m r
        (G.assignSumEdges fun idx => if h : idx < G.sumEdges then y ⟨idx, h⟩ else 0).toMvPolyVec := by
  funext k
  let φ : MvPolynomial (Fin G.sumEdges) F →+* F := MvPolynomial.eval y
  have hfn : (fun idx => φ (if h : idx < G.sumEdges then
      (MvPolynomial.X ⟨idx, h⟩ : MvPolynomial (Fin G.sumEdges) F) else 0)) =
      (fun idx => if h : idx < G.sumEdges then y ⟨idx, h⟩ else 0) := by
    funext idx; split_ifs <;> simp [φ]
  dsimp only [PolyMap.evalAt, gammaGraph]; rw [← coeffIsoTuple_map hn m r φ]
  refine congrArg (fun g => coeffIsoTuple hn m r g k) (funext fun i => ?_)
  rw [map_toMvPolyVec_assignSumEdges G φ, hfn]

/-- Mapping coefficients through any ring homomorphism `ι : F →+* E` preserves `gammaGraph`. -/
theorem gammaGraph_map {F E : Type} [CommRing F] [CommRing E] {n m : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (G : UArithGraph n m) (ι : F →+* E) (k : Fin (m * Nat.choose (n + r - 1) r)) :
    MvPolynomial.map ι (gammaGraph (F := F) hn r G k) = gammaGraph (F := E) hn r G k := by
  let φ : MvPolynomial (Fin G.sumEdges) F →+* MvPolynomial (Fin G.sumEdges) E :=
    MvPolynomial.map ι
  have hfn : (fun idx => φ (if h : idx < G.sumEdges then
      (MvPolynomial.X ⟨idx, h⟩ : MvPolynomial (Fin G.sumEdges) F) else 0)) =
      (fun idx => if h : idx < G.sumEdges then
        (MvPolynomial.X ⟨idx, h⟩ : MvPolynomial (Fin G.sumEdges) E) else 0) := by
    funext idx; split_ifs <;> simp [φ]
  dsimp only [gammaGraph]; rw [← coeffIsoTuple_map hn m r φ]
  refine congrArg (fun g => coeffIsoTuple hn m r g k) (funext fun i => ?_)
  rw [map_toMvPolyVec_assignSumEdges G φ, hfn]

/-- Over any `[CommRing F]`, every `gammaGraph` coordinate is the `Int.castRingHom F` pushforward of
the canonical integer `gammaGraph`. -/
theorem gammaGraph_eq_map_int {F : Type} [CommRing F] {n m : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (G : UArithGraph n m) (k : Fin (m * Nat.choose (n + r - 1) r)) :
    gammaGraph (F := F) hn r G k =
      MvPolynomial.map (Int.castRingHom F) (gammaGraph (F := ℤ) hn r G k) :=
  (gammaGraph_map hn r G (Int.castRingHom F) k).symm

/-- **Raz Proposition 3.1 (`gammaGraph_mem_image_iff`):** for any well-formed homogeneous circuit-graph
`G : UArithGraph n m` of degree `r` whose output gates are `.sum` gates, a tuple `g` of degree-`r`
homogeneous polynomials satisfies `coeffIsoTuple hn m r g ∈ Set.range (gammaGraph hn r G).evalAt` iff
there exists an arithmetic circuit `Φ` with underlying graph `Φ.toGraph = G` computing `g`. -/
theorem gammaGraph_mem_image_iff {F : Type} [Field F] {n m r : ℕ} (hn : 1 ≤ n)
    (G : UArithGraph n m) (hWF : G.WellFormed = true) (hGhom : G.IsHomogOfDeg r)
    (hsumOut : ∀ j : Fin m, ∃ nd, G.nodes[G.outputs j]? = some nd ∧ nd.kind = .sum)
    {g : Fin m → MvPolynomial (Fin n) F} (hg : ∀ j : Fin m, (g j).IsHomogeneous r) :
    coeffIsoTuple hn m r g ∈ Set.range (PolyMap.evalAt (gammaGraph (F := F) hn r G)) ↔
      ∃ Φ : UArithCircuit F n m, Φ.toGraph = G ∧ Φ.toMvPolyVec = g := by
  constructor
  · rintro ⟨y, hy⟩
    let Φ : UArithCircuit F n m :=
      G.assignSumEdges fun idx => if h : idx < G.sumEdges then y ⟨idx, h⟩ else 0
    have hΦ_gr : Φ.toGraph = G := G.assignSumEdges_toGraph _
    have hΦ_hom : ∀ j : Fin m, (Φ.toMvPolyVec j).IsHomogeneous r := fun j => by
      have hWFΦ : Φ.WellFormed = true := by simpa [UArithCircuit.WellFormed, hΦ_gr] using hWF
      have hhomΦ : Φ.toGraph.IsHomogeneous := by simpa [hΦ_gr] using hGhom.1
      have hj_lt : Φ.outputs j < Φ.nodes.length := by
        have h := hWF; simp only [UArithGraph.WellFormed, Bool.and_eq_true, List.all_eq_true,
          List.mem_finRange, decide_eq_true_eq, true_implies] at h
        simpa [Φ, UArithGraph.assignSumEdges] using h.2 j
      have hw := Φ.toMvPolyWire_isHomogeneous hWFΦ hhomΦ (Φ.outputs j) hj_lt
      have hd : Φ.toGraph.syntacticDeg (Φ.outputs j) = r := by
        rw [hΦ_gr]; exact hGhom.2 j
      rwa [hd] at hw
    have hcoeff : coeffIsoTuple hn m r Φ.toMvPolyVec = coeffIsoTuple hn m r g := by
      rw [← gammaGraph_evalAt hn r G y]; exact hy
    exact ⟨Φ, hΦ_gr, coeffIsoTuple_inj hn hΦ_hom hg hcoeff⟩
  · rintro ⟨Φ, rfl, rfl⟩
    have hWF' : Φ.WellFormed = true := by simpa [UArithCircuit.WellFormed] using hWF
    have hsum' : ∀ j : Fin m, ∃ nd, Φ.nodes[Φ.outputs j]? = some nd ∧ nd.kind = .sum := by
      intro j
      obtain ⟨ndG, hndG, hks⟩ := hsumOut j
      simp only [UArithCircuit.toGraph, List.getElem?_map, Option.map_eq_some_iff] at hndG
      rcases hndG with ⟨nd, hnd, rfl⟩; exact ⟨nd, hnd, hks⟩
    obtain ⟨_, _, _, y, hy⟩ := normalizeProdWeights_spec Φ hWF' hsum'
    let yFin : Fin Φ.toGraph.sumEdges → F := fun k => y k.val
    refine ⟨yFin, ?_⟩
    rw [gammaGraph_evalAt hn r Φ.toGraph yFin]
    have hcong : Φ.toGraph.assignSumEdges
        (fun idx => if h : idx < Φ.toGraph.sumEdges then yFin ⟨idx, h⟩ else 0) =
        Φ.toGraph.assignSumEdges y := by
      refine UArithGraph.assignSumEdges_congr_lt Φ.toGraph _ _ fun k hk => by simp [yFin, hk]
    rw [hcong]
    funext i
    have hyi := funext hy; rw [hyi]

end GammaGraphAndProp3

section GammaGraphProp32And34

private theorem getD_le_foldl_max :
    ∀ (xs : List ℕ) (acc k : ℕ),
      acc ≤ xs.foldl max acc ∧ (k < xs.length → xs.getD k 0 ≤ xs.foldl max acc)
  | [], acc, k => ⟨le_rfl, fun hk => by cases hk⟩
  | x :: xs, acc, 0 => by
      have ih := getD_le_foldl_max xs (max acc x) 0
      exact ⟨(le_max_left _ _).trans ih.1, fun _ => by simpa using (le_max_right acc x).trans ih.1⟩
  | x :: xs, acc, k + 1 => by
      have ih := getD_le_foldl_max xs (max acc x) k
      exact ⟨(le_max_left _ _).trans ih.1, fun hk => by
        simpa [List.getD_eq_getElem?_getD] using ih.2 (Nat.lt_of_succ_lt_succ hk)⟩

private theorem nodeDepths_getD_le_depth {n m : ℕ} (G : UArithGraph n m) (v : ℕ)
    (hv : v < G.nodes.length) : G.nodeDepths.getD v 0 ≤ G.depth := by
  have hlen : v < G.nodeDepths.length := by simpa using hv
  exact (getD_le_foldl_max G.nodeDepths 0 v).2 hlen

private theorem list_foldl_max_ge_mem :
    ∀ (us : List ℕ) (f : ℕ → ℕ) (acc u : ℕ), u ∈ us →
      f u ≤ us.foldl (fun a x => max a (f x)) acc
  | [], _, _, _, hu => by cases hu
  | x :: xs, f, acc, u, hu => by
      rcases List.mem_cons.mp hu with rfl | hmem
      · have h1 := (getD_le_foldl_max (xs.map f) (max acc (f u)) 0).1
        have hfold : (xs.map f).foldl max (max acc (f u)) =
            xs.foldl (fun a y => max a (f y)) (max acc (f u)) := by
          rw [List.foldl_map]
        rw [hfold] at h1; exact (le_max_right acc (f u)).trans h1
      · exact list_foldl_max_ge_mem xs f (max acc (f x)) u hmem

private theorem nodeDepths_take {n m : ℕ} (G : UArithGraph n m) {v u : ℕ}
    (hv : v < G.nodes.length) (hu : u < v) :
    ((G.nodes.take v).foldl (fun ds nd => ds ++ [nd.depthStep ds]) []).getD u 0 =
      G.nodeDepths.getD u 0 := by
  have hlen : (G.nodes.take v).length = v := List.length_take_of_le hv.le
  have hu' : u < (G.nodes.take v).length := by omega
  have h := (uGraphFoldl_take_nil UGraphNode.depthStep 0 (G.nodes.take v) (G.nodes.drop v) u hu').symm
  rwa [List.take_append_drop] at h

private theorem nodeDepths_step_prefix {n m : ℕ} (G : UArithGraph n m) (v : ℕ)
    (hv : v < G.nodes.length) :
    G.nodeDepths.getD v 0 = (G.nodes[v]'hv).depthStep
      ((G.nodes.take v).foldl (fun ds nd => ds ++ [nd.depthStep ds]) []) := by
  have htake : G.nodes = (G.nodes.take v ++ [G.nodes[v]'hv]) ++ G.nodes.drop (v + 1) := by
    have ht := List.take_succ_eq_append_getElem hv
    conv_lhs => rw [← List.take_append_drop (v + 1) G.nodes, ht]
  have hlen : (G.nodes.take v).length = v := List.length_take_of_le hv.le
  have hv_snoc : v < (G.nodes.take v ++ [G.nodes[v]'hv]).length := by
    rw [List.length_append, hlen, List.length_singleton]; exact Nat.lt_succ_self v
  have hsnoc := uGraphFoldl_snoc_val_nil UGraphNode.depthStep 0 (G.nodes.take v) (G.nodes[v]'hv)
  rw [hlen] at hsnoc; unfold UArithGraph.nodeDepths
  conv_lhs => rw [htake]
  rw [uGraphFoldl_take_nil UGraphNode.depthStep 0 (G.nodes.take v ++ [G.nodes[v]'hv])
      (G.nodes.drop (v + 1)) v hv_snoc]
  exact hsnoc

private theorem totalDegree_sum_le {σ R : Type} [CommSemiring R] {α : Type}
    (xs : List α) (f : α → MvPolynomial σ R) (D : ℕ)
    (h : ∀ x ∈ xs, (f x).totalDegree ≤ D) : (xs.map f).sum.totalDegree ≤ D := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]; exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem list_mapIdx_eq_finRange {α β : Type} (xs : List α) (f : ℕ → α → β) :
    xs.mapIdx f = (List.finRange xs.length).map fun j => f j.val (xs[j.val]'j.isLt) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 _
    simp at hj1 ⊢

private theorem list_map_mapIdx {α β γ : Type} (f : ℕ → α → β) (g : β → γ) (xs : List α) :
    (xs.mapIdx f).map g = xs.mapIdx fun j u => g (f j u) := by
  apply List.ext_getElem
  · simp
  · intro j hj1 _
    simp at hj1 ⊢

/-- **Raz Proposition 3.4 (`gammaGraph_inNormalLinearForm_deg_le`):**
For any circuit-graph `G : UArithGraph n m` in `InNormalLinearForm G`, every polynomial coordinate
`(gammaGraph hn 1 G k)` has total degree at most `G.depth`. -/
theorem gammaGraph_inNormalLinearForm_deg_le {F : Type} [CommRing F] {n m : ℕ} (hn : 1 ≤ n)
    (G : UArithGraph n m) (hlin : InNormalLinearForm G)
    (k : Fin (m * Nat.choose (n + 1 - 1) 1)) :
    (gammaGraph (F := F) hn 1 G k).totalDegree ≤ G.depth := by
  by_cases hnt : Nontrivial F
  · let s := G.sumEdges
    let ΦY : UArithCircuit (MvPolynomial (Fin s) F) n m :=
      G.assignSumEdges fun idx => if h : idx < s then MvPolynomial.X ⟨idx, h⟩ else 0
    have hΦlen : ΦY.nodes.length = G.nodes.length := by simp [ΦY, UArithGraph.assignSumEdges]
    have hwire : ∀ v < G.nodes.length, ∀ mz : Fin n →₀ ℕ,
        ((ΦY.toMvPolyWire v).coeff mz).totalDegree ≤ G.nodeDepths.getD v 0 := by
      intro v
      induction v using Nat.strong_induction_on with
      | h v ih =>
          intro hv mz
          have hWF := hlin.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hWF
          have hloc := uGraphNodesValidFrom_take_elem G.nodes 0 v hWF.1 hv
          simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
          have hnd := hlin.2 (G.nodes[v]'hv) (List.getElem_mem hv)
          have hΦv : v < ΦY.nodes.length := by omega
          rw [uCircEvalWires_step_prefix ΦY v hΦv]
          have hnode : ΦY.nodes[v]'hΦv =
              { kind := (G.nodes[v]'hv).kind
                edges := match (G.nodes[v]'hv).kind with
                  | .sum => (G.nodes[v]'hv).children.mapIdx fun j u =>
                      (u, if h : G.sumEdgeOffset v + j < s then
                        MvPolynomial.X ⟨G.sumEdgeOffset v + j, h⟩ else 0)
                  | _ => (G.nodes[v]'hv).children.map fun u => (u, (1 : MvPolynomial (Fin s) F)) } := by
            simp only [ΦY, UArithGraph.assignSumEdges, List.getElem_mapIdx]
            cases (G.nodes[v]'hv).kind <;> rfl
          rw [hnode]
          cases hk : (G.nodes[v]'hv).kind with
          | constOne => exact absurd hk hnd.2
          | prod => exact absurd hk hnd.1
          | var i =>
              simp only [UCircNode.evalStep, MvPolynomial.coeff_X]
              split_ifs <;> simp
          | sum =>
              have hne_or : (G.nodes[v]'hv).children = [] ∨ (G.nodes[v]'hv).children ≠ [] := em _
              rcases hne_or with hemp | hne
              · rw [uCircEvalStep_sum _ _ _ _ rfl, hemp]; simp
              · rw [uCircEvalStep_sum _ _ _ _ rfl]
                rw [list_map_mapIdx, list_mapIdx_eq_finRange, list_sum_coeff, List.map_map]
                have hstep := nodeDepths_step_prefix G v hv; rw [UGraphNode.depthStep] at hstep
                simp only [hk, List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte] at hstep
                refine totalDegree_sum_le (List.finRange (G.nodes[v]'hv).children.length)
                  (fun j : Fin (G.nodes[v]'hv).children.length => _) _ fun j _ => ?_
                dsimp only [Function.comp_def]
                have huj : (G.nodes[v]'hv).children[j.val] ∈ (G.nodes[v]'hv).children :=
                  List.getElem_mem j.isLt
                have hltv : (G.nodes[v]'hv).children[j.val] < v := hloc.2 _ huj; have htake_w :
                    ((ΦY.nodes.take v).foldl
                      (fun vals nd => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals])
                      []).getD ((G.nodes[v]'hv).children[j.val]) 0 =
                      ΦY.toMvPolyWire ((G.nodes[v]'hv).children[j.val]) :=
                  uCircEvalWires_take ΦY hΦv hltv
                rw [htake_w, MvPolynomial.coeff_C_mul]
                have hdeg_ch := ih _ hltv (hltv.trans hv) mz
                have hmax_le := list_foldl_max_ge_mem (G.nodes[v]'hv).children
                  (fun u => ((G.nodes.take v).foldl (fun ds nd => ds ++ [nd.depthStep ds])
                    []).getD u 0) 0 _ huj
                rw [nodeDepths_take G hv hltv] at hmax_le
                have hwdeg : (if h : G.sumEdgeOffset v + j.val < s then
                    (MvPolynomial.X ⟨G.sumEdgeOffset v + j.val, h⟩ : MvPolynomial (Fin s) F)
                    else 0).totalDegree ≤ 1 := by
                  split_ifs
                  · exact (MvPolynomial.totalDegree_X _).le
                  · simp
                have hm_le := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hwdeg hdeg_ch)
                exact hm_le.trans (by omega)
    have hWF := hlin.1
    simp only [UArithGraph.WellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hWF
    let pr := finProdFinEquiv.symm k; have hout_lt := decide_eq_true_eq.mp (hWF.2 pr.1)
    exact (hwire (G.outputs pr.1) hout_lt _).trans (nodeDepths_getD_le_depth G _ hout_lt)
  · have : Subsingleton F := not_nontrivial_iff_subsingleton.mp hnt
    simp [Subsingleton.elim (gammaGraph (F := F) hn 1 G k) 0]

end GammaGraphProp32And34

section HomogProp32

private theorem uGraphSyntacticDeg_sum_children_eq {n m : ℕ} (G : UArithGraph n m)
    {v d : ℕ} (hv : v < G.nodes.length) (hk : (G.nodes[v]'hv).kind = .sum)
    (hloc : ∀ w ∈ (G.nodes[v]'hv).children, w < v)
    (hne : (G.nodes[v]'hv).children ≠ [])
    (hd : ∀ w ∈ (G.nodes[v]'hv).children, G.syntacticDeg w = d) :
    G.syntacticDeg v = d := by
  have hconst : ∀ w ∈ (G.nodes[v]'hv).children,
      ((G.nodes.take v).foldl (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD w 0 = d :=
    fun w hw => by rw [uGraphSyntacticDeg_take G hv (hloc w hw)]; exact hd w hw
  have hgen : ∀ (ys : List ℕ) (acc : ℕ), acc = d →
      (∀ y ∈ ys, ((G.nodes.take v).foldl
        (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD y 0 = d) →
      ys.foldl (fun a w => max a (((G.nodes.take v).foldl
        (fun sd nd => sd ++ [nd.syntacticDegStep sd]) []).getD w 0)) acc = d := by
    intro ys; induction ys with
    | nil => intro acc ha _; exact ha
    | cons y ys ihy =>
        intro acc ha hy; simp only [List.foldl_cons]
        refine ihy _ ?_ fun z hzm => hy z (List.mem_cons_of_mem y hzm)
        rw [ha, hy y List.mem_cons_self, max_self]
  cases hc : (G.nodes[v]'hv).children with
  | nil => exact absurd hc hne
  | cons u0 us =>
      rw [uGraphSyntacticDeg_step_prefix G v hv, uGraphSyntacticDegStep_sum _ _ hk, hc,
        List.foldl_cons, hconst u0 (hc ▸ List.mem_cons_self), Nat.zero_max]
      exact hgen us d rfl fun y hy => hconst y (hc ▸ List.mem_cons_of_mem u0 hy)

private theorem uGraphSyntacticDeg_zero_of_homog {n m r : ℕ} (G : UArithGraph n m)
    (hinh : InNormalHomogForm G r) {v : ℕ} (hv : v < G.nodes.length) (hz : G.syntacticDeg v = 0) :
    ∀ u ∈ (G.nodes[v]'hv).children, G.syntacticDeg u = 0 := by
  have hWF := hinh.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hWF
  have hloc := uGraphNodesValidFrom_take_elem G.nodes 0 v hWF.1 hv
  simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
  cases hk : (G.nodes[v]'hv).kind with
  | constOne => exact absurd hk (hinh.2.2.2.1 (G.nodes[v]'hv) (List.getElem_mem hv))
  | var _ => rw [uGraphSyntacticDeg_step_prefix G v hv] at hz; simp [UGraphNode.syntacticDegStep, hk] at hz
  | prod =>
      rw [uGraphSyntacticDeg_step_prefix G v hv, uGraphSyntacticDegStep_prod _ _ hk] at hz
      have h0 := List.sum_eq_zero_iff.mp hz
      intro u hu; have huv := hloc.2 u hu
      have hu0 := h0 _ (List.mem_map.mpr ⟨u, hu, rfl⟩)
      rwa [uGraphSyntacticDeg_take G hv huv] at hu0
  | sum =>
      obtain ⟨d, hd⟩ := hinh.2.2.1.1 (G.nodes[v]'hv) (List.getElem_mem hv) hk
      intro u hu
      have hdv := uGraphSyntacticDeg_sum_children_eq G hv hk hloc.2 (List.ne_nil_of_mem hu) hd
      rw [hd u hu, ← hdv, hz]

/-- In any circuit whose graph `G` is in `InNormalHomogForm G r`, every node `v` with
`G.syntacticDeg v = 0` computes the zero polynomial `0`. -/
theorem UArithCircuit.toMvPolyWire_eq_zero_of_syntacticDeg_zero {R : Type} [CommRing R]
    {n m r : ℕ} (Φ : UArithCircuit R n m) (hinh : InNormalHomogForm Φ.toGraph r) :
    ∀ v < Φ.nodes.length, Φ.toGraph.syntacticDeg v = 0 → Φ.toMvPolyWire v = 0 := by
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv hz
      have hWF := hinh.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hWF
      have hvG : v < Φ.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
      have hloc := uGraphNodesValidFrom_take_elem Φ.toGraph.nodes 0 v hWF.1 hvG
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      have hch_lt : ∀ p ∈ (Φ.nodes[v]'hv).edges, p.1 < v := fun p hp =>
        hloc.2 p.1 (by simp [UArithCircuit.toGraph]; exact ⟨p.2, hp⟩)
      have hz_ch := uGraphSyntacticDeg_zero_of_homog Φ.toGraph hinh hvG hz; rw [uCircEvalWires_step_prefix Φ v hv]
      cases hk : (Φ.nodes[v]'hv).kind with
      | constOne =>
          exact absurd hk (by
            have hno := hinh.2.2.2.1 (Φ.toGraph.nodes[v]'hvG) (List.getElem_mem hvG)
            simpa [UArithCircuit.toGraph] using hno)
      | var _ =>
          have h1 : Φ.toGraph.syntacticDeg v = 1 := by
            rw [uGraphSyntacticDeg_step_prefix Φ.toGraph v hvG]
            simp [UArithCircuit.toGraph, UGraphNode.syntacticDegStep, hk]
          omega
      | sum =>
          rw [uCircEvalStep_sum _ _ _ _ hk]
          refine List.sum_eq_zero fun x hx => ?_
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; have hpv := hch_lt p hp
          rw [uCircEvalWires_take Φ hv hpv, ih p.1 hpv (hpv.trans hv)
            (hz_ch p.1 (by simp [UArithCircuit.toGraph]; exact ⟨p.2, hp⟩)), mul_zero]
      | prod =>
          rw [uCircEvalStep_prod _ _ _ _ hk]
          have hlen2 := (hinh.2.2.2.2.1 (Φ.toGraph.nodes[v]'hvG) (List.getElem_mem hvG)
            (by simp [UArithCircuit.toGraph, hk])).1
          simp only [UArithCircuit.toGraph, List.getElem_map, List.length_map] at hlen2
          cases he : (Φ.nodes[v]'hv).edges with
          | nil => simp [he] at hlen2
          | cons p ps =>
              have hpv := hch_lt p (he ▸ List.mem_cons_self); simp only [List.map_cons, List.prod_cons]
              rw [uCircEvalWires_take Φ hv hpv, ih p.1 hpv (hpv.trans hv)
                (hz_ch p.1 (by simp [UArithCircuit.toGraph, he])), mul_zero, zero_mul]

private theorem sumEdgeOffset_mono {n m : ℕ} (G : UArithGraph n m) {a b : ℕ} (hab : a ≤ b) :
    G.sumEdgeOffset a ≤ G.sumEdgeOffset b := by
  unfold UArithGraph.sumEdgeOffset
  rw [show b = a + (b - a) by omega, List.take_add, List.map_append, List.sum_append]; omega

private theorem sumEdgeOffset_succ {n m : ℕ} (G : UArithGraph n m) {v : ℕ} (hv : v < G.nodes.length) :
    G.sumEdgeOffset (v + 1) = G.sumEdgeOffset v +
      (if (G.nodes[v]'hv).kind = .sum then (G.nodes[v]'hv).children.length else 0) := by
  unfold UArithGraph.sumEdgeOffset
  rw [List.take_succ_eq_append_getElem hv, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private theorem sumEdgeOffset_le_sumEdges {n m : ℕ} (G : UArithGraph n m) {v : ℕ}
    (hv : v ≤ G.nodes.length) : G.sumEdgeOffset v ≤ G.sumEdges := by
  have h1 := sumEdgeOffset_mono G hv
  have h2 : G.sumEdgeOffset G.nodes.length = G.sumEdges := by simp [UArithGraph.sumEdgeOffset, UArithGraph.sumEdges]
  omega

private noncomputable def finsuppBoxes {ι : Type} [DecidableEq ι] (w : ι →₀ ℕ) :
    List ι → Finset (ι →₀ ℕ)
  | [] => {0}
  | i :: ls => (Finset.range (w i + 1)).biUnion fun c =>
      (finsuppBoxes w ls).image fun u => Finsupp.single i c + u

private theorem finsuppBoxes_eq_zero_of_notMem {ι : Type} [DecidableEq ι] (w : ι →₀ ℕ) :
    ∀ (ls : List ι) (u : ι →₀ ℕ), u ∈ finsuppBoxes w ls → ∀ j ∉ ls, u j = 0
  | [], u, hu, _, _ => by simp only [finsuppBoxes, Finset.mem_singleton] at hu; simp [hu]
  | i :: ls, x, hx, j, hj => by
      simp only [finsuppBoxes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx
      rcases hx with ⟨c, _, u, hu, rfl⟩
      simp [show i ≠ j from fun h => hj (h ▸ List.mem_cons_self),
        finsuppBoxes_eq_zero_of_notMem w ls u hu j fun h => hj (List.mem_cons_of_mem i h)]

private theorem mem_finsuppBoxes_of_le {ι : Type} [DecidableEq ι] (w : ι →₀ ℕ) :
    ∀ (ls : List ι) (x : ι →₀ ℕ),
      (∀ i, x i ≤ w i) → (∀ i, x i ≠ 0 → i ∈ ls) → x ∈ finsuppBoxes w ls
  | [], x, _, hsupp => by
      have hx0 : x = 0 := Finsupp.ext fun i => Classical.byContradiction fun hne => List.not_mem_nil (hsupp i hne)
      simp [finsuppBoxes, hx0]
  | i :: ls, x, hle, hsupp => by
      let u := x.erase i; have ih := mem_finsuppBoxes_of_le w ls u
        (fun j => by
          by_cases hji : j = i
          · subst hji; simp [u]
          · simpa [u, Finsupp.erase_ne hji] using hle j)
        fun j hj => by
          by_cases hji : j = i
          · subst hji; simp [u] at hj
          · rw [Finsupp.erase_ne hji] at hj
            exact (List.mem_cons.mp (hsupp j hj)).resolve_left hji
      simp only [finsuppBoxes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      refine ⟨x i, Nat.lt_succ_of_le (hle i), u, ih, Finsupp.ext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [u]
      · simp [u, Ne.symm hji, Finsupp.erase_ne hji]

private theorem finsuppBoxes_filter_card_le {ι : Type} [DecidableEq ι] (w : ι →₀ ℕ) :
    ∀ (ls : List ι), ls.Nodup → ∀ a : ℕ,
      ((finsuppBoxes w ls).filter fun x : ι →₀ ℕ => (ls.map fun i => x i).sum = a).card ≤
        Nat.choose (ls.map fun i => w i).sum a
  | [], _, a => by classical simp only [List.map_nil, List.sum_nil]; cases a <;> simp [finsuppBoxes]
  | i :: ls, hnod, a => by
      classical
      rcases List.nodup_cons.mp hnod with ⟨hi, hnod'⟩
      have hsub : (finsuppBoxes w (i :: ls)).filter (fun x : ι →₀ ℕ => ((i :: ls).map fun j => x j).sum = a) ⊆
          (Finset.range (w i + 1)).biUnion fun c =>
            if c ≤ a then ((finsuppBoxes w ls).filter fun u : ι →₀ ℕ => (ls.map fun j => u j).sum = a - c).image
              (fun u => Finsupp.single i c + u) else ∅ := by
        intro x hx
        simp only [Finset.mem_filter, finsuppBoxes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx ⊢
        rcases hx with ⟨⟨c, hcr, u, hu, rfl⟩, hsum⟩; have hui := finsuppBoxes_eq_zero_of_notMem w ls u hu i hi
        have hmap_u : ls.map (fun j => (Finsupp.single i c) j + u j) = ls.map (fun j => u j) :=
          List.map_congr_left fun j hj => by simp [show i ≠ j from fun h => hi (h ▸ hj)]
        simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply,
          Finsupp.single_eq_same, hui, add_zero, hmap_u] at hsum
        refine ⟨c, hcr, ?_⟩
        simp only [show c ≤ a by omega, ↓reduceIte, Finset.mem_image, Finset.mem_filter]
        exact ⟨u, ⟨hu, by omega⟩, rfl⟩
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      have hterm : ∀ c ∈ Finset.range (w i + 1),
          (if c ≤ a then ((finsuppBoxes w ls).filter fun u : ι →₀ ℕ =>
            (ls.map fun j => u j).sum = a - c).image (fun u => Finsupp.single i c + u) else ∅).card ≤
            if c ≤ a then Nat.choose (ls.map fun j => w j).sum (a - c) else 0 := fun c _ => by
        split_ifs
        · exact (Finset.card_image_le).trans (finsuppBoxes_filter_card_le w ls hnod' (a - c))
        · simp
      refine (Finset.sum_le_sum hterm).trans ?_
      have hfilt_eq :
          ∑ c ∈ Finset.range (w i + 1),
            (if c ≤ a then Nat.choose (ls.map fun j => w j).sum (a - c) else 0) =
            ∑ c ∈ (Finset.range (w i + 1)).filter (· ≤ a),
              Nat.choose (ls.map fun j => w j).sum (a - c) := by
        rw [Finset.sum_filter]
      rw [hfilt_eq]
      have hmul_le :
          ∑ c ∈ (Finset.range (w i + 1)).filter (· ≤ a), Nat.choose (ls.map fun j => w j).sum (a - c) ≤
            ∑ c ∈ (Finset.range (w i + 1)).filter (· ≤ a),
              Nat.choose (w i) c * Nat.choose (ls.map fun j => w j).sum (a - c) :=
        Finset.sum_le_sum fun c hc => Nat.le_mul_of_pos_left _ (Nat.choose_pos (by
          simp only [Finset.mem_filter, Finset.mem_range] at hc; omega))
      refine hmul_le.trans ?_
      have hvand := Nat.add_choose_eq (w i) (ls.map fun j => w j).sum a
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvand
      simp only [List.map_cons, List.sum_cons]; rw [hvand]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢; omega) (fun _ _ _ => Nat.zero_le _)

private noncomputable def finAppendFinsupp {n s : ℕ}
    (p : (Fin n →₀ ℕ) × (Fin s →₀ ℕ)) : Fin (n + s) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.append p.1 p.2)

private theorem finAppendFinsupp_inj {n s : ℕ} :
    Function.Injective (finAppendFinsupp (n := n) (s := s)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hf := congrArg (fun f : Fin (n + s) →₀ ℕ => (f : Fin (n + s) → ℕ)) h
  simp only [finAppendFinsupp, Finsupp.coe_equivFunOnFinite_symm] at hf
  ext i <;> [simpa [Fin.append_left] using congrFun hf (Fin.castAdd s i);
    simpa [Fin.append_right] using congrFun hf (Fin.natAdd n i)]

private theorem pair_antidiagonal_card_le {n s : ℕ}
    (mz : Fin n →₀ ℕ) (my : Fin s →₀ ℕ) (d₁ d₂ : ℕ)
    (hmz : (∑ i : Fin n, mz i) + (∑ k : Fin s, my k) = d₁ + d₂)
    (T : Finset ((Fin n →₀ ℕ) × (Fin s →₀ ℕ)))
    (hT : ∀ p ∈ T, p.1 ≤ mz ∧ p.2 ≤ my ∧ (∑ i : Fin n, p.1 i) + (∑ k : Fin s, p.2 k) = d₁) :
    T.card ≤ Nat.choose (d₁ + d₂) d₁ := by
  let W := finAppendFinsupp (n := n) (s := s) (mz, my)
  have hW_sum : ((List.finRange (n + s)).map fun i => W i).sum = d₁ + d₂ := by
    rw [list_sum_finRange_eq, Fin.sum_univ_add]; simpa [W, finAppendFinsupp] using hmz
  have hsub : T.image (finAppendFinsupp (n := n) (s := s)) ⊆
      (finsuppBoxes W (List.finRange (n + s))).filter
        (fun x : Fin (n + s) →₀ ℕ => ((List.finRange (n + s)).map fun i => x i).sum = d₁) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨⟨m₁, p₁⟩, hmp, rfl⟩
    obtain ⟨hm1, hp1, hsum⟩ := hT (m₁, p₁) hmp
    refine Finset.mem_filter.mpr ⟨mem_finsuppBoxes_of_le W (List.finRange (n + s)) _
      (Fin.addCases (fun i => by simpa [W, finAppendFinsupp] using hm1 i)
        fun k => by simpa [W, finAppendFinsupp] using hp1 k) fun j _ => List.mem_finRange j, ?_⟩
    rw [list_sum_finRange_eq, Fin.sum_univ_add]; simpa [finAppendFinsupp] using hsum
  rw [← Finset.card_image_of_injective T finAppendFinsupp_inj]; exact (Finset.card_le_card hsub).trans <| by
    simpa [hW_sum] using finsuppBoxes_filter_card_le W (List.finRange (n + s)) (List.nodup_finRange _) d₁

private theorem coeff_finsupp_sum_eq_antidiag {R : Type} [CommRing R] {σ₁ σ₂ : Type}
    [DecidableEq σ₁] [DecidableEq σ₂]
    (g₁ g₂ : MvPolynomial σ₁ (MvPolynomial σ₂ R)) (mz : σ₁ →₀ ℕ) (my : σ₂ →₀ ℕ) :
    ((g₁ * g₂).coeff mz).coeff my =
      ∑ m ∈ Finset.antidiagonal mz, ∑ p ∈ Finset.antidiagonal my,
        (g₁.coeff m.1).coeff p.1 * (g₂.coeff m.2).coeff p.2 := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun _ _ => MvPolynomial.coeff_mul _ _ _

private theorem coeff_X_mul_eq {σ R : Type} [CommSemiring R] [DecidableEq σ]
    (k : σ) (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (MvPolynomial.X k * p).coeff m = if 1 ≤ m k then p.coeff (m - Finsupp.single k 1) else 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  by_cases hk : 1 ≤ m k
  · simp only [hk, ↓reduceIte]
    have hmem : (Finsupp.single k 1, m - Finsupp.single k 1) ∈ Finset.antidiagonal m := by
      rw [Finset.mem_antidiagonal]; ext x
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
      split_ifs with h <;> [subst h; skip] <;> omega
    rw [Finset.sum_eq_single (Finsupp.single k 1, m - Finsupp.single k 1)]
    · rw [MvPolynomial.coeff_X]; simp
    · rintro ⟨a, b⟩ hab hne
      have ha : a ≠ Finsupp.single k 1 := fun h => hne (Prod.ext h (Finsupp.ext fun x => by
        rw [Finset.mem_antidiagonal] at hab
        have h1 := congrFun (congrArg DFunLike.coe hab) x; have h2 := congrFun (congrArg DFunLike.coe h) x
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply] at h1 ⊢; omega))
      rw [MvPolynomial.coeff_X]; simp [ha.symm]
    · exact fun hn => absurd hmem hn
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
    have ha : a ≠ Finsupp.single k 1 := fun h => hk (by
      rw [Finset.mem_antidiagonal] at hab
      have h1 := congrFun (congrArg DFunLike.coe hab) k
      simp only [Finsupp.coe_add, Pi.add_apply, h, Finsupp.single_eq_same] at h1; omega)
    rw [MvPolynomial.coeff_X]; simp [ha.symm]

private noncomputable def gammaPhiZ {n m : ℕ} (G : UArithGraph n m) :
    UArithCircuit (MvPolynomial (Fin G.sumEdges) ℤ) n m :=
  G.assignSumEdges fun idx => if h : idx < G.sumEdges then MvPolynomial.X ⟨idx, h⟩ else 0

private theorem gammaGraph_normalHomog_wire {n m r : ℕ} (G : UArithGraph n m)
    (hinh : InNormalHomogForm G r) :
    ∀ (v : ℕ) (hv : v < G.nodes.length),
      (G.syntacticDeg v = 0 → (gammaPhiZ G).toMvPolyWire v = 0) ∧
      (1 ≤ G.syntacticDeg v → ∀ (mz : Fin n →₀ ℕ) (my : Fin G.sumEdges →₀ ℕ),
        let rv := G.syntacticDeg v; let isS := (G.nodes[v]'hv).kind = .sum
        let dy := if isS then 2 * rv - 1 else 2 * rv - 2; let dyz := if isS then 3 * rv - 1 else 3 * rv - 2
        0 ≤ (((gammaPhiZ G).toMvPolyWire v).coeff mz).coeff my ∧
        (((gammaPhiZ G).toMvPolyWire v).coeff mz).coeff my ≤ (dyz.factorial : ℤ) ∧
        ((((gammaPhiZ G).toMvPolyWire v).coeff mz).coeff my ≠ 0 →
          (∑ i : Fin n, mz i) = rv ∧ (∑ k : Fin G.sumEdges, my k) = dy ∧
          ∀ a ∈ my.support, a.val < G.sumEdgeOffset (v + 1))) := by
  intro v; induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv
      have hΦgr : (gammaPhiZ G).toGraph = G := G.assignSumEdges_toGraph _
      have hinhΦ : InNormalHomogForm (gammaPhiZ G).toGraph r := by rw [hΦgr]; exact hinh
      have hΦlen : (gammaPhiZ G).nodes.length = G.nodes.length := by simp [gammaPhiZ, UArithGraph.assignSumEdges]
      refine ⟨fun hz => UArithCircuit.toMvPolyWire_eq_zero_of_syntacticDeg_zero (gammaPhiZ G) hinhΦ v
        (by omega) (by simpa [hΦgr] using hz), fun hpos mz my => ?_⟩
      have hWF := hinh.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hWF
      have hloc := uGraphNodesValidFrom_take_elem G.nodes 0 v hWF.1 hv
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      have hΦv : v < (gammaPhiZ G).nodes.length := by omega
      have hnode : (gammaPhiZ G).nodes[v]'hΦv =
          { kind := (G.nodes[v]'hv).kind
            edges := match (G.nodes[v]'hv).kind with
              | .sum => (G.nodes[v]'hv).children.mapIdx fun j u => (u, if h : G.sumEdgeOffset v + j < G.sumEdges
                  then MvPolynomial.X ⟨G.sumEdgeOffset v + j, h⟩ else 0)
              | _ => (G.nodes[v]'hv).children.map fun u => (u, (1 : MvPolynomial (Fin G.sumEdges) ℤ)) } := by
        simp only [gammaPhiZ, UArithGraph.assignSumEdges, List.getElem_mapIdx]; cases (G.nodes[v]'hv).kind <;> rfl
      rw [uCircEvalWires_step_prefix (gammaPhiZ G) v hΦv, hnode]
      cases hk : (G.nodes[v]'hv).kind with
      | constOne => exact absurd hk (hinh.2.2.2.1 (G.nodes[v]'hv) (List.getElem_mem hv))
      | var i =>
          have hdeg1 : G.syntacticDeg v = 1 := by
            rw [uGraphSyntacticDeg_step_prefix G v hv]; simp [UGraphNode.syntacticDegStep, hk]
          simp only [UCircNode.evalStep, hdeg1]
          by_cases hmz : mz = Finsupp.single i 1
          · subst hmz
            by_cases hmy : my = 0
            · subst hmy; simp [MvPolynomial.coeff_X]
            · simp [MvPolynomial.coeff_X, MvPolynomial.coeff_one, Ne.symm hmy]
          · have hcz : (MvPolynomial.X i : MvPolynomial (Fin n) (MvPolynomial (Fin G.sumEdges) ℤ)).coeff mz = 0 := by
              rw [MvPolynomial.coeff_X]; split_ifs with h <;> [exact absurd h.symm hmz; rfl]
            simp [hcz]
      | prod =>
          have hpr_spec := hinh.2.2.2.2.1 (G.nodes[v]'hv) (List.getElem_mem hv) hk
          match h_ch : (G.nodes[v]'hv).children with
          | [] => have hl := hpr_spec.1; simp [h_ch] at hl
          | [_] => have hl := hpr_spec.1; simp [h_ch] at hl
          | _ :: _ :: _ :: _ => have hl := hpr_spec.1; simp [h_ch] at hl
          | [u₁, u₂] =>
            have hu1_mem : u₁ ∈ (G.nodes[v]'hv).children := by simp [h_ch]
            have hu2_mem : u₂ ∈ (G.nodes[v]'hv).children := by simp [h_ch]
            have hu1_lt := hloc.2 u₁ hu1_mem; have hu2_lt := hloc.2 u₂ hu2_mem
            obtain ⟨nd1, hnd1, hk1⟩ := hpr_spec.2 u₁ hu1_mem; obtain ⟨nd2, hnd2, hk2⟩ := hpr_spec.2 u₂ hu2_mem
            have hdeg_v : G.syntacticDeg v = G.syntacticDeg u₁ + G.syntacticDeg u₂ := by
              rw [uGraphSyntacticDeg_step_prefix G v hv, uGraphSyntacticDegStep_prod _ _ hk, h_ch]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              rw [uGraphSyntacticDeg_take G hv hu1_lt, uGraphSyntacticDeg_take G hv hu2_lt]
            have hr1_lt := hu1_lt.trans hv; have hr2_lt := hu2_lt.trans hv
            have ih1 := ih u₁ hu1_lt hr1_lt; have ih2 := ih u₂ hu2_lt hr2_lt; rw [uCircEvalStep_prod _ _ _ _ rfl]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_one, one_mul,
              uCircEvalWires_take (gammaPhiZ G) hΦv hu1_lt, uCircEvalWires_take (gammaPhiZ G) hΦv hu2_lt]
            by_cases hz12 : G.syntacticDeg u₁ = 0 ∨ G.syntacticDeg u₂ = 0
            · rcases hz12 with h0 | h0 <;> [rw [ih1.1 h0, zero_mul]; rw [ih2.1 h0, mul_zero]] <;> simp
            · have hp1 : 1 ≤ G.syntacticDeg u₁ := by omega
              have hp2 : 1 ≤ G.syntacticDeg u₂ := by omega
              have hnd1' : (G.nodes[u₁]'hr1_lt).kind = .sum := by
                rw [List.getElem?_eq_getElem hr1_lt] at hnd1; exact Option.some.inj hnd1 ▸ hk1
              have hnd2' : (G.nodes[u₂]'hr2_lt).kind = .sum := by
                rw [List.getElem?_eq_getElem hr2_lt] at hnd2; exact Option.some.inj hnd2 ▸ hk2
              have h1p := ih1.2 hp1; have h2p := ih2.2 hp2
              simp only [hnd1', ↓reduceIte] at h1p; simp only [hnd2', ↓reduceIte] at h2p
              rw [coeff_finsupp_sum_eq_antidiag]
              have hzero_term : ∀ m1 m2 p1 p2,
                  (((gammaPhiZ G).toMvPolyWire u₁).coeff m1).coeff p1 *
                    (((gammaPhiZ G).toMvPolyWire u₂).coeff m2).coeff p2 ≠ 0 →
                  (∑ i : Fin n, m1 i) = G.syntacticDeg u₁ ∧
                  (∑ k : Fin G.sumEdges, p1 k) = 2 * G.syntacticDeg u₁ - 1 ∧
                  (∀ a ∈ p1.support, a.val < G.sumEdgeOffset (u₁ + 1)) ∧
                  (∑ i : Fin n, m2 i) = G.syntacticDeg u₂ ∧
                  (∑ k : Fin G.sumEdges, p2 k) = 2 * G.syntacticDeg u₂ - 1 ∧
                  (∀ a ∈ p2.support, a.val < G.sumEdgeOffset (u₂ + 1)) := fun m1 m2 p1 p2 hne => by
                have hc1 : (((gammaPhiZ G).toMvPolyWire u₁).coeff m1).coeff p1 ≠ 0 := fun h => hne (by simp [h])
                have hc2 : (((gammaPhiZ G).toMvPolyWire u₂).coeff m2).coeff p2 ≠ 0 := fun h => hne (by simp [h])
                exact ⟨(h1p m1 p1).2.2 hc1 |>.1, (h1p m1 p1).2.2 hc1 |>.2.1, (h1p m1 p1).2.2 hc1 |>.2.2,
                  (h2p m2 p2).2.2 hc2 |>.1, (h2p m2 p2).2.2 hc2 |>.2.1, (h2p m2 p2).2.2 hc2 |>.2.2⟩
              have hnonneg : 0 ≤ ∑ m ∈ Finset.antidiagonal mz, ∑ p ∈ Finset.antidiagonal my,
                  (((gammaPhiZ G).toMvPolyWire u₁).coeff m.1).coeff p.1 *
                    (((gammaPhiZ G).toMvPolyWire u₂).coeff m.2).coeff p.2 :=
                Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun p _ =>
                  mul_nonneg (h1p m.1 p.1).1 (h2p m.2 p.2).1
              have hsupp_imp : (∑ m ∈ Finset.antidiagonal mz, ∑ p ∈ Finset.antidiagonal my,
                  (((gammaPhiZ G).toMvPolyWire u₁).coeff m.1).coeff p.1 *
                    (((gammaPhiZ G).toMvPolyWire u₂).coeff m.2).coeff p.2 ≠ 0) →
                  (∑ i : Fin n, mz i) = G.syntacticDeg v ∧
                  (∑ k : Fin G.sumEdges, my k) = 2 * G.syntacticDeg v - 2 ∧
                  ∀ a ∈ my.support, a.val < G.sumEdgeOffset (v + 1) := by
                intro hne; by_contra hbad; apply hne
                refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun p hp => ?_; by_contra htm
                obtain ⟨hm1, hp1, ha1, hm2, hp2, ha2⟩ := hzero_term m.1 m.2 p.1 p.2 htm
                have hmz_eq : mz = m.1 + m.2 := (Finset.mem_antidiagonal.mp hm).symm
                have hmy_eq : my = p.1 + p.2 := (Finset.mem_antidiagonal.mp hp).symm
                apply hbad; refine ⟨?_, ?_, fun a ha => ?_⟩
                · rw [hmz_eq]; simp [Finset.sum_add_distrib, hm1, hm2, hdeg_v]
                · rw [hmy_eq]; simp [Finset.sum_add_distrib, hp1, hp2, hdeg_v]; omega
                · rw [hmy_eq, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply] at ha
                  have ho1 := sumEdgeOffset_mono G (by omega : u₁ + 1 ≤ v + 1)
                  have ho2 := sumEdgeOffset_mono G (by omega : u₂ + 1 ≤ v + 1)
                  by_cases hpa : p.1 a ≠ 0
                  · exact lt_of_lt_of_le (ha1 a (Finsupp.mem_support_iff.mpr hpa)) ho1
                  · exact lt_of_lt_of_le (ha2 a (Finsupp.mem_support_iff.mpr (by omega))) ho2
              have hfac : (∑ m ∈ Finset.antidiagonal mz, ∑ p ∈ Finset.antidiagonal my,
                  (((gammaPhiZ G).toMvPolyWire u₁).coeff m.1).coeff p.1 *
                    (((gammaPhiZ G).toMvPolyWire u₂).coeff m.2).coeff p.2) ≤
                  ((if (G.nodes[v]'hv).kind = .sum then 3 * G.syntacticDeg v - 1
                    else 3 * G.syntacticDeg v - 2).factorial : ℤ) := by
                simp only [hk]
                by_cases hsum_z : (∑ i : Fin n, mz i) = G.syntacticDeg v ∧
                    (∑ k : Fin G.sumEdges, my k) = 2 * G.syntacticDeg v - 2
                · classical
                  let d₁ := 3 * G.syntacticDeg u₁ - 1; let d₂ := 3 * G.syntacticDeg u₂ - 1
                  have hd12 : d₁ + d₂ = 3 * G.syntacticDeg v - 2 := by omega
                  let Fset := (Finset.antidiagonal mz ×ˢ Finset.antidiagonal my).filter
                    (fun x => (∑ i : Fin n, x.1.1 i) + (∑ k : Fin G.sumEdges, x.2.1 k) = d₁ ∧
                      (((gammaPhiZ G).toMvPolyWire u₁).coeff x.1.1).coeff x.2.1 *
                        (((gammaPhiZ G).toMvPolyWire u₂).coeff x.1.2).coeff x.2.2 ≠ 0)
                  let T := Fset.image fun x => (x.1.1, x.2.1)
                  have hsum_filt : (∑ m ∈ Finset.antidiagonal mz, ∑ p ∈ Finset.antidiagonal my,
                      (((gammaPhiZ G).toMvPolyWire u₁).coeff m.1).coeff p.1 *
                        (((gammaPhiZ G).toMvPolyWire u₂).coeff m.2).coeff p.2) =
                      ∑ x ∈ Fset, (((gammaPhiZ G).toMvPolyWire u₁).coeff x.1.1).coeff x.2.1 *
                        (((gammaPhiZ G).toMvPolyWire u₂).coeff x.1.2).coeff x.2.2 := by
                    rw [← Finset.sum_product']; symm; refine Finset.sum_filter_of_ne fun x hx hne => ?_
                    obtain ⟨hm1, hp1, _⟩ := hzero_term x.1.1 x.1.2 x.2.1 x.2.2 hne; exact ⟨by omega, hne⟩
                  rw [hsum_filt]
                  have hcard : T.card ≤ Nat.choose (d₁ + d₂) d₁ :=
                    pair_antidiagonal_card_le mz my d₁ d₂ (by omega) T fun p hp => by
                      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
                      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal,
                        Finset.mem_antidiagonal] at hx
                      exact ⟨fun i => by rw [← hx.1.1]; simp, fun k => by rw [← hx.1.2]; simp, hx.2.1⟩
                  have hfilt_card : Fset.card = T.card := (Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => by
                    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                      Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx₁ hx₂
                    have he1 : x₁.1.1 = x₂.1.1 := (Prod.mk.inj heq).1
                    have he2 : x₁.2.1 = x₂.2.1 := (Prod.mk.inj heq).2
                    have h11 : x₁.1.1 + x₁.1.2 = x₁.1.1 + x₂.1.2 := by rw [hx₁.1.1, ← hx₂.1.1, he1]
                    have h21 : x₁.2.1 + x₁.2.2 = x₁.2.1 + x₂.2.2 := by rw [hx₁.1.2, ← hx₂.1.2, he2]
                    exact Prod.ext (Prod.ext he1 (add_left_cancel h11)) (Prod.ext he2 (add_left_cancel h21))).symm
                  have hterm_le : ∀ x ∈ Fset, (((gammaPhiZ G).toMvPolyWire u₁).coeff x.1.1).coeff x.2.1 *
                      (((gammaPhiZ G).toMvPolyWire u₂).coeff x.1.2).coeff x.2.2 ≤
                      (d₁.factorial : ℤ) * (d₂.factorial : ℤ) := fun x _ =>
                    mul_le_mul (h1p x.1.1 x.2.1).2.1 (h2p x.1.2 x.2.2).2.1 (h2p x.1.2 x.2.2).1 (Int.natCast_nonneg _)
                  refine (Finset.sum_le_card_nsmul _ _ _ hterm_le).trans ?_; rw [hfilt_card, nsmul_eq_mul]
                  refine (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcard) (mul_nonneg (Int.natCast_nonneg _)
                    (Int.natCast_nonneg _))).trans ?_
                  have hif : (if (UNodeKind.prod : UNodeKind n) = .sum then 3 * G.syntacticDeg v - 1
                      else 3 * G.syntacticDeg v - 2) = d₁ + d₂ := by simp [← hd12]
                  rw [hif]; exact_mod_cast (by
                    rw [← Nat.mul_assoc]; simpa [Nat.add_sub_cancel_left] using
                      (Nat.choose_mul_factorial_mul_factorial (by omega : d₁ ≤ d₁ + d₂)).le)
                · have h0' : (∑ m ∈ Finset.antidiagonal mz, ∑ p ∈ Finset.antidiagonal my,
                      (((gammaPhiZ G).toMvPolyWire u₁).coeff m.1).coeff p.1 *
                        (((gammaPhiZ G).toMvPolyWire u₂).coeff m.2).coeff p.2) = 0 := by
                    by_contra hne; have := hsupp_imp hne; exact hsum_z ⟨this.1, this.2.1⟩
                  rw [h0']; positivity
              exact ⟨hnonneg, by simpa [hk] using hfac, hsupp_imp⟩
      | sum =>
          have hsum_sp := hinh.2.2.2.2.2.1 (G.nodes[v]'hv) (List.getElem_mem hv) hk
          obtain ⟨d, hd⟩ := hinh.2.2.1.1 (G.nodes[v]'hv) (List.getElem_mem hv) hk
          rcases em ((G.nodes[v]'hv).children = []) with hemp | hne
          · have : G.syntacticDeg v = 0 := by
              rw [uGraphSyntacticDeg_step_prefix G v hv, uGraphSyntacticDegStep_sum _ _ hk, hemp]; rfl
            omega
          · have hd_eq := (uGraphSyntacticDeg_sum_children_eq G hv hk hloc.2 hne hd).symm
            rw [uCircEvalStep_sum _ _ _ _ rfl, list_map_mapIdx, list_sum_coeff, list_sum_coeff, List.map_map]
            have hmap_idx :
                ((G.nodes[v]'hv).children.mapIdx fun j u =>
                    ((MvPolynomial.C (if h : G.sumEdgeOffset v + j < G.sumEdges then
                      (MvPolynomial.X ⟨G.sumEdgeOffset v + j, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                      (((gammaPhiZ G).nodes.take v).foldl (fun vals (nd : UCircNode _ n) =>
                        vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD u 0).coeff mz).coeff
                      my).sum =
                  ∑ j : Fin (G.nodes[v]'hv).children.length,
                    ((if h : G.sumEdgeOffset v + j.val < G.sumEdges then
                      (MvPolynomial.X ⟨G.sumEdgeOffset v + j.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                      (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val])).coeff mz)).coeff my := by
              have h1 : ((G.nodes[v]'hv).children.mapIdx fun j u =>
                  ((MvPolynomial.C (if h : G.sumEdgeOffset v + j < G.sumEdges then
                    (MvPolynomial.X ⟨G.sumEdgeOffset v + j, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                    (((gammaPhiZ G).nodes.take v).foldl (fun vals (nd : UCircNode _ n) =>
                      vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD u 0).coeff mz).coeff my) =
                  (List.finRange (G.nodes[v]'hv).children.length).map fun j =>
                    ((if h : G.sumEdgeOffset v + j.val < G.sumEdges then
                      (MvPolynomial.X ⟨G.sumEdgeOffset v + j.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                      (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val])).coeff mz)).coeff my := by
                apply List.ext_getElem (by simp)
                intro j hj1 _; simp only [List.length_mapIdx] at hj1
                simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_finRange, Fin.val_cast,
                  MvPolynomial.coeff_C_mul]
                rw [uCircEvalWires_take (gammaPhiZ G) hΦv (hloc.2 _ (List.getElem_mem hj1))]
              rw [h1, list_sum_finRange_eq]
            dsimp only [Function.comp_def]; rw [list_map_mapIdx, hmap_idx]
            have hterm : ∀ j : Fin (G.nodes[v]'hv).children.length,
                let hj_lt := UArithGraph.sumEdgeOffset_add_lt G hv hk j.isLt
                let t := ((if h : G.sumEdgeOffset v + j.val < G.sumEdges then
                  (MvPolynomial.X ⟨G.sumEdgeOffset v + j.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val])).coeff mz)).coeff my
                0 ≤ t ∧ t ≤ ((3 * G.syntacticDeg v - 2).factorial : ℤ) ∧
                (t ≠ 0 → (∑ i : Fin n, mz i) = G.syntacticDeg v ∧
                  (∑ k : Fin G.sumEdges, my k) = 2 * G.syntacticDeg v - 1 ∧
                  ∀ a ∈ my.support, a.val < G.sumEdgeOffset (v + 1)) ∧
                (t ≠ 0 → 1 ≤ my ⟨G.sumEdgeOffset v + j.val, hj_lt⟩) := by
              intro j
              have hj_lt := UArithGraph.sumEdgeOffset_add_lt G hv hk j.isLt
              have huc := hloc.2 _ (List.getElem_mem j.isLt); have hur := huc.trans hv
              obtain ⟨ndu, hndu, hku⟩ := hsum_sp _ (List.getElem_mem j.isLt)
              have hdu_eq : G.syntacticDeg ((G.nodes[v]'hv).children[j.val]) = G.syntacticDeg v := by
                rw [hd _ (List.getElem_mem j.isLt), hd_eq]
              have hndu_not_sum : (G.nodes[(G.nodes[v]'hv).children[j.val]]'hur).kind ≠ .sum := by
                rw [List.getElem?_eq_getElem hur] at hndu; rw [Option.some.inj hndu]
                rcases hku with hp | ⟨_, hv'⟩
                · simp [hp]
                · simp [hv']
              have ihu := (ih _ huc hur).2 (by omega) mz (my - Finsupp.single ⟨G.sumEdgeOffset v + j.val, hj_lt⟩ 1)
              simp only [hndu_not_sum, ↓reduceIte, hdu_eq] at ihu
              have hteq : ((if h : G.sumEdgeOffset v + j.val < G.sumEdges then
                  (MvPolynomial.X ⟨G.sumEdgeOffset v + j.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val])).coeff mz)).coeff my =
                  if 1 ≤ my ⟨G.sumEdgeOffset v + j.val, hj_lt⟩ then
                    (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val])).coeff mz).coeff
                      (my - Finsupp.single ⟨G.sumEdgeOffset v + j.val, hj_lt⟩ 1)
                  else 0 := by
                simp only [hj_lt, ↓reduceDIte]
                exact @coeff_X_mul_eq (Fin G.sumEdges) ℤ _ _ ⟨G.sumEdgeOffset v + j.val, hj_lt⟩
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val])).coeff mz) my
              rw [hteq]; split_ifs with hmy_pos
              · refine ⟨ihu.1, ihu.2.1, fun hne => ?_, fun _ => hmy_pos⟩
                obtain ⟨hmz_eq, hmy_sub, hsupp_sub⟩ := ihu.2.2 hne
                have hmy_sum : (∑ k : Fin G.sumEdges, my k) = 2 * G.syntacticDeg v - 1 := by
                  have hsplit : my = Finsupp.single ⟨G.sumEdgeOffset v + j.val, hj_lt⟩ 1 +
                      (my - Finsupp.single ⟨G.sumEdgeOffset v + j.val, hj_lt⟩ 1) := by
                    ext a
                    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                    split_ifs with h <;> [subst h; skip] <;> omega
                  have h1s : (∑ k : Fin G.sumEdges,
                      (Finsupp.single ⟨G.sumEdgeOffset v + j.val, hj_lt⟩ 1 : Fin G.sumEdges →₀ ℕ) k) = 1 := by simp
                  conv_lhs => rw [hsplit]
                  simp only [Finsupp.add_apply, Finset.sum_add_distrib, h1s, hmy_sub]; omega
                refine ⟨hmz_eq, hmy_sum, fun a ha => ?_⟩
                by_cases hae : a = ⟨G.sumEdgeOffset v + j.val, hj_lt⟩
                · rw [hae, sumEdgeOffset_succ G hv]; simp [hk]
                · refine lt_of_lt_of_le (hsupp_sub a (Finsupp.mem_support_iff.mpr ?_))
                    (sumEdgeOffset_mono G (by omega : (G.nodes[v]'hv).children[j.val] + 1 ≤ v + 1))
                  rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
                  simp only [Ne.symm hae, ↓reduceIte, Nat.sub_zero]; exact Finsupp.mem_support_iff.mp ha
              · exact ⟨le_rfl, Int.natCast_nonneg _, fun h => absurd rfl h, fun h => absurd rfl h⟩
            have hdisj : ∀ j₁ j₂ : Fin (G.nodes[v]'hv).children.length, j₁ ≠ j₂ →
                ((if h : G.sumEdgeOffset v + j₁.val < G.sumEdges then
                  (MvPolynomial.X ⟨G.sumEdgeOffset v + j₁.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j₁.val])).coeff mz)).coeff my ≠ 0 →
                ((if h : G.sumEdgeOffset v + j₂.val < G.sumEdges then
                  (MvPolynomial.X ⟨G.sumEdgeOffset v + j₂.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j₂.val])).coeff mz)).coeff my = 0 := by
              intro j₁ j₂ hne hnz1; by_contra hnz2
              have hj1_lt := UArithGraph.sumEdgeOffset_add_lt G hv hk j₁.isLt
              have hj2_lt := UArithGraph.sumEdgeOffset_add_lt G hv hk j₂.isLt
              have hm1 := (hterm j₁).2.2.2 hnz1; have hm2 := (hterm j₂).2.2.2 hnz2
              have huc2 := hloc.2 _ (List.getElem_mem j₂.isLt); have hur2 := huc2.trans hv
              obtain ⟨ndu2, hndu2, hku2⟩ := hsum_sp _ (List.getElem_mem j₂.isLt)
              have hndu2' : (G.nodes[(G.nodes[v]'hv).children[j₂.val]]'hur2).kind ≠ .sum := by
                rw [List.getElem?_eq_getElem hur2] at hndu2; rw [Option.some.inj hndu2]
                rcases hku2 with hp | ⟨_, hv'⟩
                · simp [hp]
                · simp [hv']
              have hdu2 : G.syntacticDeg ((G.nodes[v]'hv).children[j₂.val]) = G.syntacticDeg v := by
                rw [hd _ (List.getElem_mem j₂.isLt), hd_eq]
              have ihu2 := (ih _ huc2 hur2).2 (by omega) mz (my - Finsupp.single ⟨G.sumEdgeOffset v + j₂.val, hj2_lt⟩ 1)
              simp only [hndu2', ↓reduceIte, hdu2] at ihu2
              have hteq2 : ((if h : G.sumEdgeOffset v + j₂.val < G.sumEdges then
                  (MvPolynomial.X ⟨G.sumEdgeOffset v + j₂.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j₂.val])).coeff mz)).coeff my =
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j₂.val])).coeff mz).coeff
                    (my - Finsupp.single ⟨G.sumEdgeOffset v + j₂.val, hj2_lt⟩ 1) := by
                simp only [hj2_lt, ↓reduceDIte]
                rw [@coeff_X_mul_eq (Fin G.sumEdges) ℤ _ _ ⟨G.sumEdgeOffset v + j₂.val, hj2_lt⟩
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j₂.val])).coeff mz) my]
                simp only [hm2, ↓reduceIte]
              have hnz2' : (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j₂.val])).coeff mz).coeff
                  (my - Finsupp.single ⟨G.sumEdgeOffset v + j₂.val, hj2_lt⟩ 1) ≠ 0 := by rwa [← hteq2]
              have ha1 := (ihu2.2.2 hnz2').2.2 ⟨G.sumEdgeOffset v + j₁.val, hj1_lt⟩ (by
                rw [Finsupp.mem_support_iff, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
                have hne_idx : ¬ (⟨G.sumEdgeOffset v + j₂.val, hj2_lt⟩ : Fin G.sumEdges) =
                    ⟨G.sumEdgeOffset v + j₁.val, hj1_lt⟩ := fun h => hne (Fin.ext (by
                  have := congrArg Fin.val h; dsimp at this; omega))
                simp only [hne_idx, ↓reduceIte, Nat.sub_zero]; omega)
              have hmo := sumEdgeOffset_mono G (by omega : (G.nodes[v]'hv).children[j₂.val] + 1 ≤ v)
              dsimp at ha1; omega
            have hnonneg : (0 : ℤ) ≤ ∑ j : Fin (G.nodes[v]'hv).children.length,
                ((if h : G.sumEdgeOffset v + j.val < G.sumEdges then
                  (MvPolynomial.X ⟨G.sumEdgeOffset v + j.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val])).coeff mz)).coeff my :=
              Finset.sum_nonneg fun j _ => (hterm j).1
            have hle_fac : (∑ j : Fin (G.nodes[v]'hv).children.length,
                ((if h : G.sumEdgeOffset v + j.val < G.sumEdges then
                  (MvPolynomial.X ⟨G.sumEdgeOffset v + j.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val])).coeff mz)).coeff my) ≤
                ((if (G.nodes[v]'hv).kind = .sum then 3 * G.syntacticDeg v - 1
                  else 3 * G.syntacticDeg v - 2).factorial : ℤ) := by
              simp only [hk, ↓reduceIte]
              by_cases hex : ∃ j₀ : Fin (G.nodes[v]'hv).children.length,
                  ((if h : G.sumEdgeOffset v + j₀.val < G.sumEdges then
                    (MvPolynomial.X ⟨G.sumEdgeOffset v + j₀.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                    (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j₀.val])).coeff mz)).coeff my ≠ 0
              · obtain ⟨j₀, hj₀⟩ := hex
                rw [Finset.sum_eq_single j₀ (fun j _ hne => hdisj j₀ j hne.symm hj₀)
                  (fun h => absurd (Finset.mem_univ j₀) h)]
                exact (hterm j₀).2.1.trans (Int.ofNat_le.mpr (Nat.factorial_le (by omega)))
              · push Not at hex; rw [Finset.sum_eq_zero fun j _ => hex j]; exact Int.natCast_nonneg _
            have hsupp_sum : (∑ j : Fin (G.nodes[v]'hv).children.length,
                ((if h : G.sumEdgeOffset v + j.val < G.sumEdges then
                  (MvPolynomial.X ⟨G.sumEdgeOffset v + j.val, h⟩ : MvPolynomial (Fin G.sumEdges) ℤ) else 0) *
                  (((gammaPhiZ G).toMvPolyWire ((G.nodes[v]'hv).children[j.val])).coeff mz)).coeff my) ≠ 0 →
                (∑ i : Fin n, mz i) = G.syntacticDeg v ∧
                (∑ k : Fin G.sumEdges, my k) = 2 * G.syntacticDeg v - 1 ∧
                ∀ a ∈ my.support, a.val < G.sumEdgeOffset (v + 1) := fun hne_sum =>
              Classical.byContradiction fun hbad => hne_sum <|
                Finset.sum_eq_zero fun j _ => Classical.byContradiction fun hnz => hbad ((hterm j).2.2.1 hnz)
            exact ⟨hnonneg, by simpa [hk] using hle_fac, hsupp_sum⟩

/-- **Raz Proposition 3.2 (`gammaGraph_normalHomog_spec`):**
If `G : UArithGraph n m` is in `InNormalHomogForm G r`, then:
1. Every coordinate polynomial of `gammaGraph (F := F) hn r G` is homogeneous of degree `2 * r - 1`
   over every commutative ring `F`;
2. Over `ℤ`, every monomial coefficient of every coordinate of `gammaGraph (F := ℤ) hn r G` lies in
   `{0, …, (3 * r)!}` (and `gammaGraph (F := F) hn r G` is its canonical integer pushforward). -/
theorem gammaGraph_normalHomog_spec {F : Type} [CommRing F] {n m r : ℕ} (hn : 1 ≤ n)
    (G : UArithGraph n m) (hinh : InNormalHomogForm G r) :
    (∀ k, (gammaGraph (F := F) hn r G k).IsHomogeneous (2 * r - 1)) ∧
    (∀ k (my : Fin G.sumEdges →₀ ℕ),
      0 ≤ (gammaGraph (F := ℤ) hn r G k).coeff my ∧
      (gammaGraph (F := ℤ) hn r G k).coeff my ≤ ((3 * r).factorial : ℤ)) := by
  have hWF := hinh.1
  simp only [UArithGraph.WellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hWF
  have hz_bound : ∀ k (my : Fin G.sumEdges →₀ ℕ),
      0 ≤ (gammaGraph (F := ℤ) hn r G k).coeff my ∧
      (gammaGraph (F := ℤ) hn r G k).coeff my ≤ ((3 * r).factorial : ℤ) ∧
      ((gammaGraph (F := ℤ) hn r G k).coeff my ≠ 0 → (∑ a : Fin G.sumEdges, my a) = 2 * r - 1) := by
    intro k my; have ⟨_, hr1, hGhom, _, _, _, houtSum, _⟩ := hinh
    let pr := finProdFinEquiv.symm k; have hout_lt := decide_eq_true_eq.mp (hWF.2 pr.1)
    obtain ⟨nd, hnd, hks⟩ := houtSum pr.1
    have hnd' : (G.nodes[G.outputs pr.1]'hout_lt).kind = .sum := by
      rw [List.getElem?_eq_getElem hout_lt] at hnd; exact Option.some.inj hnd ▸ hks
    have hdeg_out : G.syntacticDeg (G.outputs pr.1) = r := hGhom.2 pr.1
    have hspec := (gammaGraph_normalHomog_wire G hinh (G.outputs pr.1) hout_lt).2
      (by rw [hdeg_out]; exact hr1) (homogMonomAt hn r pr.2) my
    simp only [hnd', ↓reduceIte, hdeg_out] at hspec
    have hcoeff_eq : (gammaGraph (F := ℤ) hn r G k).coeff my =
        (((gammaPhiZ G).toMvPolyWire (G.outputs pr.1)).coeff (homogMonomAt hn r pr.2)).coeff my := rfl
    rw [hcoeff_eq]
    exact ⟨hspec.1, hspec.2.1.trans (Int.ofNat_le.mpr (Nat.factorial_le (by omega))),
      fun hne => (hspec.2.2 hne).2.1⟩
  refine ⟨fun k => ?_, fun k my => ⟨(hz_bound k my).1, (hz_bound k my).2.1⟩⟩
  have hZ_hom : (gammaGraph (F := ℤ) hn r G k).IsHomogeneous (2 * r - 1) := fun my hne => by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [smul_eq_mul, Pi.one_apply, mul_one]; exact (hz_bound k my).2.2 hne
  rw [gammaGraph_eq_map_int hn r G k]; exact hZ_hom.map (Int.castRingHom F)

end HomogProp32

section UnivHomogGraphProp28And33

private structure UHState (n : ℕ) where
  nodes : List (UGraphNode n)
  prods : ℕ → List ℕ
  slots : ℕ → ℕ → ℕ → ℕ

private def uhAddTriad {n : ℕ} (d j u : ℕ) (st : UHState n) : UHState n :=
  let s1 := st.nodes.length; let n1 : UGraphNode n := ⟨.sum, st.prods j⟩
  let n2 : UGraphNode n := ⟨.sum, st.prods (d - j)⟩; let np : UGraphNode n := ⟨.prod, [s1, s1 + 1]⟩
  { nodes := st.nodes ++ [n1, n2, np]
    prods := fun m => if m = d then st.prods d ++ [s1 + 2] else st.prods m
    slots := fun d' u' j' => if d' = d ∧ u' = u ∧ j' = j then s1 + 2 else st.slots d' u' j' }

private def uhAddForSlot {n : ℕ} (d u : ℕ) : ℕ → UHState n → UHState n
  | 0, st => st
  | rem + 1, st =>
      let j := d - 1 - rem
      uhAddForSlot d u rem (if 1 ≤ j ∧ j < d then uhAddTriad d j u st else st)

private def uhAddForDeg {n : ℕ} (d K : ℕ) : ℕ → UHState n → UHState n
  | 0, st => st
  | k + 1, st => uhAddForDeg d K k (uhAddForSlot d (K - 1 - k) (d - 1) st)

private def uhBuildDegs {n : ℕ} (K : ℕ) : ℕ → UHState n → UHState n
  | 0, st => st
  | 1, st => st
  | d + 2, st => uhAddForDeg (d + 2) K K (uhBuildDegs K (d + 1) st)

private def uhInitState (n : ℕ) : UHState n where
  nodes := (List.finRange n).map fun i => ⟨.var i, []⟩
  prods := fun d => if d = 1 then List.range n else []
  slots := fun _ _ _ => 0

private def uhOutNodes (n r : ℕ) (st : UHState n) : List (UGraphNode n) :=
  List.replicate n ⟨.sum, st.prods r⟩

/-- **Raz Proposition 2.8 Universal Homogeneous Circuit-Graph (`univHomogGraph`):**
Constructs a fixed circuit-graph `G : UArithGraph n n` in `InNormalHomogForm G r` with
`O((s₀ + n) · r⁴)` nodes and `S(G) ≤ Size(G) ≤ O((s₀ + n)² · r⁸)` edges that simulates every
well-formed `n`-input `n`-output circuit of size `≤ s₀` computing degree-`r` homogeneous
polynomials. -/
def univHomogGraph (n s₀ r : ℕ) : UArithGraph n n :=
  let K := 2 * n + 3 * r + 3 * s₀ * r ^ 2 + 1; let st := uhBuildDegs K r (uhInitState n)
  { nodes := st.nodes ++ uhOutNodes n r st
    outputs := fun i => st.nodes.length + i.val }

private def uhDeg {n : ℕ} (ns : List (UGraphNode n)) (v : ℕ) : ℕ :=
  (⟨ns, fun _ : Fin 1 => 0⟩ : UArithGraph n 1).syntacticDeg v

private theorem uhDeg_append_eq {n : ℕ} (ns₁ ns₂ : List (UGraphNode n)) {v : ℕ}
    (hv : v < ns₁.length) : uhDeg (ns₁ ++ ns₂) v = uhDeg ns₁ v :=
  uGraphFoldl_take_nil UGraphNode.syntacticDegStep 0 ns₁ ns₂ v hv

private theorem uhDeg_snoc {n : ℕ} (ns : List (UGraphNode n)) (nd : UGraphNode n) :
    uhDeg (ns ++ [nd]) ns.length =
      nd.syntacticDegStep (ns.foldl (fun sd x => sd ++ [x.syntacticDegStep sd]) []) :=
  uGraphFoldl_snoc_val_nil UGraphNode.syntacticDegStep 0 ns nd

private def uhSumCount {n : ℕ} (ns : List (UGraphNode n)) : ℕ :=
  ns.countP fun nd => decide (nd.kind = .sum)

private def uhProdCount {n : ℕ} (ns : List (UGraphNode n)) : ℕ :=
  ns.countP fun nd => decide (nd.kind = .prod)

private theorem uhSumDegAux {n : ℕ} (ns : List (UGraphNode n)) (ps : List ℕ) (m : ℕ)
    (hpne : ps ≠ []) (hpc : ∀ c ∈ ps, uhDeg ns c = m) :
    ps.foldl (fun a w => max a ((ns.foldl (fun sd x =>
      sd ++ [x.syntacticDegStep sd]) []).getD w 0)) 0 = m := by
  cases hce : ps with
  | nil => exact absurd hce hpne
  | cons c0 cs =>
      have hgen : ∀ (ys : List ℕ) (acc : ℕ), acc = m → (∀ y ∈ ys, uhDeg ns y = m) →
          ys.foldl (fun a w => max a ((ns.foldl (fun sd x =>
            sd ++ [x.syntacticDegStep sd]) []).getD w 0)) acc = m := by
        intro ys; induction ys with
        | nil => intro acc ha _; exact ha
        | cons y ys ihy =>
            intro acc ha hy; simp only [List.foldl_cons]
            refine ihy _ ?_ fun z hzm => hy z (List.mem_cons_of_mem y hzm)
            change max acc (uhDeg ns y) = m; rw [ha, hy y List.mem_cons_self, max_self]
      rw [List.foldl_cons]
      change cs.foldl (fun a w => max a ((ns.foldl (fun sd x =>
        sd ++ [x.syntacticDegStep sd]) []).getD w 0)) (max 0 (uhDeg ns c0)) = m
      rw [hpc c0 (hce ▸ List.mem_cons_self), Nat.zero_max]
      exact hgen cs m rfl fun y hy => hpc y (hce ▸ List.mem_cons_of_mem c0 hy)

private structure UHSafe (n K dcur : ℕ) (st : UHState n) : Prop where
  nodes_ge : n ≤ st.nodes.length
  vars_init : ∀ i : Fin n, st.nodes[i.val]? = some ⟨.var i, []⟩
  prods_one : st.prods 1 = List.range n
  valid : uGraphNodesValidFrom 0 st.nodes = true
  no_constOne : ∀ nd ∈ st.nodes, nd.kind ≠ .constOne
  prod_spec : ∀ nd ∈ st.nodes, nd.kind = .prod → nd.children.length = 2 ∧
    ∀ c ∈ nd.children, ∃ ndc, st.nodes[c]? = some ndc ∧ ndc.kind = .sum
  sum_spec : ∀ nd ∈ st.nodes, nd.kind = .sum → ∀ c ∈ nd.children, ∃ ndc,
    st.nodes[c]? = some ndc ∧ (ndc.kind = .prod ∨ ∃ i, ndc.kind = .var i)
  sum_hom : ∀ nd ∈ st.nodes, nd.kind = .sum → ∃ d, ∀ c ∈ nd.children, uhDeg st.nodes c = d
  sum_out : ∀ v < st.nodes.length, ∀ nd, st.nodes[v]? = some nd → nd.kind = .sum →
    (st.nodes.map fun x => x.children.count v).sum ≤ 1
  sum_fanin : ∀ nd ∈ st.nodes, nd.kind = .sum → nd.children.length ≤ K * dcur
  prods_prev : ∀ m, 1 ≤ m → m < dcur → st.prods m ≠ [] ∧ (st.prods m).Nodup ∧
    (st.prods m).length ≤ K * m ∧
    ∀ c ∈ st.prods m, c < st.nodes.length ∧ uhDeg st.nodes c = m ∧
      ∃ ndc, st.nodes[c]? = some ndc ∧ (ndc.kind = .prod ∨ ∃ i, ndc.kind = .var i)
  prods_cur : (st.prods dcur).Nodup ∧
    ∀ c ∈ st.prods dcur, c < st.nodes.length ∧ uhDeg st.nodes c = dcur ∧
      ∃ ndc, st.nodes[c]? = some ndc ∧ (ndc.kind = .prod ∨ ∃ i, ndc.kind = .var i)
  prods_high : ∀ m, dcur < m → st.prods m = []
  slots_ok : ∀ d u j, st.slots d u j ≠ 0 →
    2 ≤ d ∧ d ≤ dcur ∧ u < K ∧ 1 ≤ j ∧ j < d ∧
    let s := st.slots d u j
    n + 2 ≤ s ∧ s < st.nodes.length ∧ s ∈ st.prods d ∧
    st.nodes[s]? = some ⟨.prod, [s - 2, s - 1]⟩ ∧
    st.nodes[s - 2]? = some ⟨.sum, st.prods j⟩ ∧
    st.nodes[s - 1]? = some ⟨.sum, st.prods (d - j)⟩ ∧
    (∀ c ∈ st.prods j, c < s - 2) ∧ (∀ c ∈ st.prods (d - j), c < s - 1) ∧ uhDeg st.nodes s = d
  slots_disj : ∀ d₁ u₁ j₁ d₂ u₂ j₂,
    st.slots d₁ u₁ j₁ ≠ 0 → st.slots d₂ u₂ j₂ ≠ 0 → (d₁, u₁, j₁) ≠ (d₂, u₂, j₂) →
    st.slots d₁ u₁ j₁ + 3 ≤ st.slots d₂ u₂ j₂ ∨ st.slots d₂ u₂ j₂ + 3 ≤ st.slots d₁ u₁ j₁

private theorem uhInitState_safe {n K : ℕ} : UHSafe n K 1 (uhInitState n) := by
  have hlen : (uhInitState n).nodes.length = n := by simp [uhInitState]
  have hget : ∀ v (hv : v < n), (uhInitState n).nodes[v]'(by omega) = ⟨.var ⟨v, hv⟩, []⟩ :=
    fun v hv => by simp [uhInitState]
  refine ⟨hlen.ge, fun i => by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some (hget i.val i.isLt),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hval : ∀ (k : ℕ) (is : List (Fin n)),
        uGraphNodesValidFrom k (is.map fun i => (⟨.var i, []⟩ : UGraphNode n)) = true := fun k is => by
      induction is generalizing k with
      | nil => rfl
      | cons _ _ ih => simp [uGraphNodesValidFrom, UGraphNode.valid, ih]
    exact hval 0 (List.finRange n)
  · intro nd hnd; dsimp only [uhInitState] at hnd; rcases List.mem_map.mp hnd with ⟨i, _, rfl⟩; simp
  · intro nd hnd hk; dsimp only [uhInitState] at hnd; rcases List.mem_map.mp hnd with ⟨i, _, rfl⟩; simp at hk
  · intro nd hnd hk; dsimp only [uhInitState] at hnd; rcases List.mem_map.mp hnd with ⟨i, _, rfl⟩; simp at hk
  · intro nd hnd hk; dsimp only [uhInitState] at hnd; rcases List.mem_map.mp hnd with ⟨i, _, rfl⟩; simp at hk
  · intro v hv nd hnd hk; rw [List.getElem?_eq_getElem hv, hget v (by omega)] at hnd
    have := Option.some.inj hnd; subst this; simp at hk
  · intro nd hnd hk; dsimp only [uhInitState] at hnd; rcases List.mem_map.mp hnd with ⟨i, _, rfl⟩; simp at hk
  · intro m _ hmd; omega
  · refine ⟨by simp [uhInitState, List.nodup_range], fun c hc => ?_⟩
    simp only [uhInitState, ↓reduceIte, List.mem_range] at hc
    refine ⟨by omega, ?_, ⟨.var ⟨c, hc⟩, []⟩,
      by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some (hget c hc), Or.inr ⟨⟨c, hc⟩, rfl⟩⟩
    have h1 : (uhInitState n).nodes = ((uhInitState n).nodes.take c ++ [⟨.var ⟨c, hc⟩, []⟩]) ++
        (uhInitState n).nodes.drop (c + 1) := by
      have ht := List.take_succ_eq_append_getElem (by omega : c < (uhInitState n).nodes.length)
      rw [hget c hc] at ht; conv_lhs => rw [← List.take_append_drop (c + 1) (uhInitState n).nodes, ht]
    have hlen_t : ((uhInitState n).nodes.take c).length = c := List.length_take_of_le (by omega)
    have htmp : uhDeg ((uhInitState n).nodes.take c ++ [⟨.var ⟨c, hc⟩, []⟩])
        ((uhInitState n).nodes.take c).length = 1 := by
      rw [uhDeg_snoc]; simp [UGraphNode.syntacticDegStep]
    rw [hlen_t] at htmp
    conv_lhs => rw [h1]
    rw [uhDeg_append_eq _ _ (by simp [hlen_t])]; exact htmp
  · intro m hm; simp [uhInitState, show m ≠ 1 by omega]
  · intro d u j hne; simp [uhInitState] at hne
  · intro d₁ u₁ j₁ _ _ _ hne; simp [uhInitState] at hne

private theorem uhAddTriad_safe {n K d j u : ℕ} (hd : 2 ≤ d) (hj1 : 1 ≤ j) (hjd : j < d)
    (hu : u < K) {st : UHState n} (hsafe : UHSafe n K d st) (hzero : st.slots d u j = 0) :
    UHSafe n K d (uhAddTriad d j u st) := by
  let n1 : UGraphNode n := ⟨.sum, st.prods j⟩; let n2 : UGraphNode n := ⟨.sum, st.prods (d - j)⟩
  let np : UGraphNode n := ⟨.prod, [st.nodes.length, st.nodes.length + 1]⟩
  have hst'_eq : (uhAddTriad d j u st).nodes = st.nodes ++ [n1, n2, np] := rfl; have hpj := hsafe.prods_prev j hj1 hjd
  have hpdj := hsafe.prods_prev (d - j) (by omega) (by omega)
  have hlen_ext : (uhAddTriad d j u st).nodes.length = st.nodes.length + 3 := by simp [hst'_eq]
  have hval_ext : uGraphNodesValidFrom 0 (uhAddTriad d j u st).nodes = true := by
    rw [hst'_eq, uGraphNodesValidFrom_append, Bool.and_eq_true]; refine ⟨hsafe.valid, ?_⟩
    simp only [Nat.zero_add, uGraphNodesValidFrom, UGraphNode.valid, n1, n2, np, List.all_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, Bool.true_and, Bool.and_true, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun c hc => (hpj.2.2.2 c hc).1, fun c hc => Nat.lt_succ_of_lt (hpdj.2.2.2 c hc).1,
      fun c hc => by rcases hc with rfl | rfl <;> omega⟩
  have hn1_deg : uhDeg (uhAddTriad d j u st).nodes st.nodes.length = j := by
    rw [hst'_eq, show st.nodes ++ [n1, n2, np] = (st.nodes ++ [n1]) ++ [n2, np] by simp,
      uhDeg_append_eq _ _ (by simp), uhDeg_snoc, uGraphSyntacticDegStep_sum _ _ rfl]
    exact uhSumDegAux st.nodes (st.prods j) j hpj.1 fun c hc => (hpj.2.2.2 c hc).2.1
  have hn2_deg : uhDeg (uhAddTriad d j u st).nodes (st.nodes.length + 1) = d - j := by
    rw [hst'_eq, show st.nodes ++ [n1, n2, np] = ((st.nodes ++ [n1]) ++ [n2]) ++ [np] by simp,
      uhDeg_append_eq _ _ (by simp), show st.nodes.length + 1 = (st.nodes ++ [n1]).length by simp,
      uhDeg_snoc, uGraphSyntacticDegStep_sum _ _ rfl]
    exact uhSumDegAux (st.nodes ++ [n1]) (st.prods (d - j)) (d - j) hpdj.1 fun c hc => by
      rw [uhDeg_append_eq st.nodes [n1] (hpdj.2.2.2 c hc).1]; exact (hpdj.2.2.2 c hc).2.1
  have hnp_deg : uhDeg (uhAddTriad d j u st).nodes (st.nodes.length + 2) = d := by
    change uhDeg (st.nodes ++ [n1, n2, np]) (st.nodes.length + 2) = d
    rw [show st.nodes ++ [n1, n2, np] = (st.nodes ++ [n1, n2]) ++ [np] by simp,
      show st.nodes.length + 2 = (st.nodes ++ [n1, n2]).length by simp,
      uhDeg_snoc, uGraphSyntacticDegStep_prod _ _ rfl]
    simp only [np, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change uhDeg (st.nodes ++ [n1, n2]) st.nodes.length + uhDeg (st.nodes ++ [n1, n2]) (st.nodes.length + 1) = d
    rw [← uhDeg_append_eq (st.nodes ++ [n1, n2]) [np] (by simp),
      ← uhDeg_append_eq (st.nodes ++ [n1, n2]) [np] (by simp),
      show (st.nodes ++ [n1, n2]) ++ [np] = (uhAddTriad d j u st).nodes by simp [uhAddTriad, n1, n2, np],
      hn1_deg, hn2_deg]; omega
  refine ⟨by have := hsafe.nodes_ge; omega,
    fun i => by rw [hst'_eq, List.getElem?_append_left (by have := hsafe.nodes_ge; omega)]; exact hsafe.vars_init i,
    by simp [uhAddTriad, show 1 ≠ d by omega, hsafe.prods_one], hval_ext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nd hnd; rw [hst'_eq, List.mem_append] at hnd; rcases hnd with h | h
    · exact hsafe.no_constOne nd h
    · rcases (by simpa using h : nd = n1 ∨ nd = n2 ∨ nd = np) with rfl | rfl | rfl <;> simp [n1, n2, np]
  · intro nd hnd hk; rw [hst'_eq, List.mem_append] at hnd; rcases hnd with h | h
    · obtain ⟨hl, hc⟩ := hsafe.prod_spec nd h hk; refine ⟨hl, fun c hcm => ?_⟩
      obtain ⟨ndc, hndc, hkc⟩ := hc c hcm
      exact ⟨ndc, by rw [hst'_eq, List.getElem?_append_left (list_lt_of_getElem?_some hndc)]; exact hndc, hkc⟩
    · rcases (by simpa using h : nd = n1 ∨ nd = n2 ∨ nd = np) with rfl | rfl | rfl
      · simp [n1] at hk
      · simp [n2] at hk
      · refine ⟨rfl, fun c hc => ?_⟩; rcases (by simpa [np] using hc :
            c = st.nodes.length ∨ c = st.nodes.length + 1) with rfl | rfl
        · exact ⟨n1, by rw [hst'_eq, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl, rfl⟩
        · exact ⟨n2, by rw [hst'_eq, List.getElem?_append_right (Nat.le_succ _),
            show st.nodes.length + 1 - st.nodes.length = 1 by omega]; rfl, rfl⟩
  · intro nd hnd hk; rw [hst'_eq, List.mem_append] at hnd; rcases hnd with h | h
    · intro c hc; obtain ⟨ndc, hndc, hkc⟩ := hsafe.sum_spec nd h hk c hc
      exact ⟨ndc, by rw [hst'_eq, List.getElem?_append_left (list_lt_of_getElem?_some hndc)]; exact hndc, hkc⟩
    · rcases (by simpa using h : nd = n1 ∨ nd = n2 ∨ nd = np) with rfl | rfl | rfl
      · intro c hc; obtain ⟨hlt, _, ndc, hndc, hkc⟩ := hpj.2.2.2 c hc
        exact ⟨ndc, by rw [hst'_eq, List.getElem?_append_left hlt]; exact hndc, hkc⟩
      · intro c hc; obtain ⟨hlt, _, ndc, hndc, hkc⟩ := hpdj.2.2.2 c hc
        exact ⟨ndc, by rw [hst'_eq, List.getElem?_append_left hlt]; exact hndc, hkc⟩
      · simp [np] at hk
  · intro nd hnd hk; rw [hst'_eq, List.mem_append] at hnd; rcases hnd with h | h
    · obtain ⟨d0, hd0⟩ := hsafe.sum_hom nd h hk; refine ⟨d0, fun c hc => ?_⟩
      obtain ⟨ndc, hndc, _⟩ := hsafe.sum_spec nd h hk c hc
      rw [hst'_eq, uhDeg_append_eq _ _ (list_lt_of_getElem?_some hndc)]; exact hd0 c hc
    · rcases (by simpa using h : nd = n1 ∨ nd = n2 ∨ nd = np) with rfl | rfl | rfl
      · exact ⟨j, fun c hc => by rw [hst'_eq, uhDeg_append_eq _ _ (hpj.2.2.2 c hc).1]; exact (hpj.2.2.2 c hc).2.1⟩
      · exact ⟨d - j, fun c hc => by
          rw [hst'_eq, uhDeg_append_eq _ _ (hpdj.2.2.2 c hc).1]; exact (hpdj.2.2.2 c hc).2.1⟩
      · simp [np] at hk
  · intro v hv nd hnd hk; rw [hst'_eq, List.map_append, List.sum_append]
    have hrest : ([n1, n2, np].map fun x => x.children.count v).sum =
        n1.children.count v + n2.children.count v + np.children.count v := by simp; omega
    have hnp_cnt : ∀ w, np.children.count w =
        (if w = st.nodes.length then 1 else 0) + (if w = st.nodes.length + 1 then 1 else 0) := fun w => by
      rw [show np.children = [st.nodes.length, st.nodes.length + 1] from rfl,
        List.count_cons, List.count_cons, List.count_nil]
      simp only [beq_iff_eq]; split_ifs <;> omega
    by_cases hvlt : v < st.nodes.length
    · have hnd' : st.nodes[v]? = some nd := by rwa [hst'_eq, List.getElem?_append_left hvlt] at hnd
      have hn1_0 : n1.children.count v = 0 := List.count_eq_zero.mpr fun hm => by
        obtain ⟨_, _, ndc, hndc, hkc⟩ := hpj.2.2.2 v hm; rw [hnd'] at hndc; rw [← Option.some.inj hndc] at hkc
        rcases hkc with hp | ⟨_, hv'⟩
        · rw [hk] at hp; cases hp
        · rw [hk] at hv'; cases hv'
      have hn2_0 : n2.children.count v = 0 := List.count_eq_zero.mpr fun hm => by
        obtain ⟨_, _, ndc, hndc, hkc⟩ := hpdj.2.2.2 v hm; rw [hnd'] at hndc; rw [← Option.some.inj hndc] at hkc
        rcases hkc with hp | ⟨_, hv'⟩
        · rw [hk] at hp; cases hp
        · rw [hk] at hv'; cases hv'
      have hcnt0 : np.children.count v = 0 := by rw [hnp_cnt]; simp [show v ≠ st.nodes.length by omega,
        show v ≠ st.nodes.length + 1 by omega]
      have hold := hsafe.sum_out v hvlt nd hnd' hk; omega
    · have hst_0 : (st.nodes.map fun x => x.children.count v).sum = 0 :=
        List.sum_eq_zero fun z hz => by
          rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
          rw [List.count_eq_zero]; intro hmem; rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
          have hloc := uGraphNodesValidFrom_take_elem st.nodes 0 idx hsafe.valid hidx
          simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
          have := hloc.2 v hmem; omega
      have hn1_0 : n1.children.count v = 0 := List.count_eq_zero.mpr fun hm => by have := (hpj.2.2.2 v hm).1; omega
      have hn2_0 : n2.children.count v = 0 := List.count_eq_zero.mpr fun hm => by have := (hpdj.2.2.2 v hm).1; omega
      rcases (by omega : v = st.nodes.length ∨ v = st.nodes.length + 1 ∨ v = st.nodes.length + 2) with
          rfl | rfl | rfl
      · have hnp1 : np.children.count st.nodes.length = 1 := by rw [hnp_cnt]; simp
        omega
      · have hnp2 : np.children.count (st.nodes.length + 1) = 1 := by rw [hnp_cnt]; simp
        omega
      · rw [hst'_eq, List.getElem?_append_right (by omega : st.nodes.length ≤ st.nodes.length + 2),
          show st.nodes.length + 2 - st.nodes.length = 2 by omega] at hnd
        simp [np] at hnd; subst hnd; simp at hk
  · intro nd hnd hk; rw [hst'_eq, List.mem_append] at hnd; rcases hnd with h | h
    · exact hsafe.sum_fanin nd h hk
    · rcases (by simpa using h : nd = n1 ∨ nd = n2 ∨ nd = np) with rfl | rfl | rfl
      · exact hpj.2.2.1.trans (Nat.mul_le_mul_left K hjd.le)
      · exact hpdj.2.2.1.trans (Nat.mul_le_mul_left K (by omega))
      · simp [np] at hk
  · intro m hm1 hmd; obtain ⟨hne, hndp, hlen, hc⟩ := hsafe.prods_prev m hm1 hmd
    have hmne : m ≠ d := by omega
    refine ⟨by simpa [uhAddTriad, hmne] using hne, by simpa [uhAddTriad, hmne] using hndp,
      by simpa [uhAddTriad, hmne] using hlen, fun c hcm => ?_⟩
    simp only [uhAddTriad, hmne, ↓reduceIte] at hcm; obtain ⟨hlt, hdc, ndc, hndc, hkc⟩ := hc c hcm
    exact ⟨by omega, by rw [hst'_eq, uhDeg_append_eq _ _ hlt]; exact hdc, ndc,
      by rw [hst'_eq, List.getElem?_append_left hlt]; exact hndc, hkc⟩
  · refine ⟨?_, fun c hc => ?_⟩
    · simp only [uhAddTriad, ↓reduceIte, List.nodup_append, hsafe.prods_cur.1, true_and,
        List.nodup_singleton, List.mem_singleton]
      intro a ha b hb; subst hb; have := (hsafe.prods_cur.2 a ha).1; omega
    · simp only [uhAddTriad, ↓reduceIte, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · obtain ⟨hlt, hdc, ndc, hndc, hkc⟩ := hsafe.prods_cur.2 c hc
        exact ⟨by omega, by rw [hst'_eq, uhDeg_append_eq _ _ hlt]; exact hdc, ndc,
          by rw [hst'_eq, List.getElem?_append_left hlt]; exact hndc, hkc⟩
      · refine ⟨by omega, hnp_deg, np, ?_, Or.inl rfl⟩
        rw [hst'_eq, List.getElem?_append_right (by omega : st.nodes.length ≤ st.nodes.length + 2),
          show st.nodes.length + 2 - st.nodes.length = 2 by omega]; rfl
  · intro m hm; simp only [uhAddTriad, show m ≠ d by omega, ↓reduceIte]; exact hsafe.prods_high m hm
  · intro d' u' j' hne; dsimp only [uhAddTriad] at hne ⊢
    by_cases hmatch : d' = d ∧ u' = u ∧ j' = j
    · obtain ⟨hd', hu', hj'⟩ := hmatch; rw [hd', hu', hj'] at hne ⊢
      simp only [and_self, ↓reduceIte] at hne ⊢
      have hnp' : (uhAddTriad d j u st).nodes[st.nodes.length + 2]? =
          some ⟨.prod, [st.nodes.length, st.nodes.length + 1]⟩ := by
        rw [hst'_eq, List.getElem?_append_right (by omega : st.nodes.length ≤ st.nodes.length + 2),
          show st.nodes.length + 2 - st.nodes.length = 2 by omega]; rfl
      have hn1' : (uhAddTriad d j u st).nodes[st.nodes.length]? = some ⟨.sum, (uhAddTriad d j u st).prods j⟩ := by
        rw [hst'_eq, List.getElem?_append_right le_rfl, Nat.sub_self]; simp [uhAddTriad, show j ≠ d by omega, n1]
      have hn2' : (uhAddTriad d j u st).nodes[st.nodes.length + 1]? =
          some ⟨.sum, (uhAddTriad d j u st).prods (d - j)⟩ := by
        rw [hst'_eq, List.getElem?_append_right (Nat.le_succ _),
          show st.nodes.length + 1 - st.nodes.length = 1 by omega]
        simp [uhAddTriad, show d - j ≠ d by omega, n2]
      refine ⟨hd, le_rfl, hu, hj1, hjd, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, fun c hc => ?_, ?_⟩
      · have := hsafe.nodes_ge; omega
      · simp
      · simp
      · exact hnp'
      · exact hn1'
      · exact hn2'
      · simp only [show j ≠ d by omega, ↓reduceIte] at hc
        exact Nat.lt_of_lt_of_le (hpj.2.2.2 c hc).1 (by simp)
      · simp only [show d - j ≠ d by omega, ↓reduceIte] at hc
        exact Nat.lt_of_lt_of_le (hpdj.2.2.2 c hc).1 (by simp)
      · simpa [uhAddTriad, n1, n2, np] using hnp_deg
    · simp only [hmatch, ↓reduceIte] at hne ⊢
      obtain ⟨hd1, hdd, hu1, hj1', hj'd, h2s, hlt, hm_d, hnp', hn1', hn2', hc1, hc2, hdeg_s⟩ :=
        hsafe.slots_ok d' u' j' hne
      have hm_d' : st.slots d' u' j' ∈ (uhAddTriad d j u st).prods d' := by
        dsimp only [uhAddTriad]
        by_cases hdm : d' = d
        · simp [hdm]; left; simpa [hdm] using hm_d
        · simp [hdm, hm_d]
      refine ⟨hd1, hdd, hu1, hj1', hj'd, h2s, ?_, hm_d', ?_, ?_, ?_, fun c hc => ?_, fun c hc => ?_, ?_⟩
      · simp; omega
      · change (uhAddTriad d j u st).nodes[st.slots d' u' j']? = _
        rw [hst'_eq, List.getElem?_append_left hlt]; exact hnp'
      · change (uhAddTriad d j u st).nodes[st.slots d' u' j' - 2]? = _
        rw [hst'_eq, List.getElem?_append_left (by omega)]
        simpa [uhAddTriad, show j' ≠ d by omega] using hn1'
      · change (uhAddTriad d j u st).nodes[st.slots d' u' j' - 1]? = _
        rw [hst'_eq, List.getElem?_append_left (by omega)]
        simpa [uhAddTriad, show d' - j' ≠ d by omega] using hn2'
      · simp only [show ¬ (j' = d) by omega, ↓reduceIte] at hc; exact hc1 c hc
      · simp only [show ¬ (d' - j' = d) by omega, ↓reduceIte] at hc; exact hc2 c hc
      · change uhDeg (uhAddTriad d j u st).nodes (st.slots d' u' j') = d'
        rw [hst'_eq, uhDeg_append_eq _ _ hlt]; exact hdeg_s
  · intro d₁ u₁ j₁ d₂ u₂ j₂ h1 h2 hne; dsimp only [uhAddTriad] at h1 h2 ⊢
    by_cases m1 : d₁ = d ∧ u₁ = u ∧ j₁ = j <;> by_cases m2 : d₂ = d ∧ u₂ = u ∧ j₂ = j
    · obtain ⟨rfl, rfl, rfl⟩ := m1; obtain ⟨rfl, rfl, rfl⟩ := m2; exact absurd rfl hne
    · simp only [m1, m2, and_self, ↓reduceIte] at h1 h2 ⊢
      exact Or.inr (by have := (hsafe.slots_ok d₂ u₂ j₂ h2).2.2.2.2.2.2.1; omega)
    · simp only [m1, m2, and_self, ↓reduceIte] at h1 h2 ⊢
      exact Or.inl (by have := (hsafe.slots_ok d₁ u₁ j₁ h1).2.2.2.2.2.2.1; omega)
    · simp only [m1, m2, ↓reduceIte] at h1 h2 ⊢
      exact hsafe.slots_disj d₁ u₁ j₁ d₂ u₂ j₂ h1 h2 hne

private theorem uhSafe_succ {n K d : ℕ} {st : UHState n} (hsafe : UHSafe n K d st)
    (hne : st.prods d ≠ []) (hlen : (st.prods d).length ≤ K * d) : UHSafe n K (d + 1) st where
  nodes_ge := hsafe.nodes_ge; vars_init := hsafe.vars_init; prods_one := hsafe.prods_one
  valid := hsafe.valid; no_constOne := hsafe.no_constOne; prod_spec := hsafe.prod_spec
  sum_spec := hsafe.sum_spec; sum_hom := hsafe.sum_hom; sum_out := hsafe.sum_out
  sum_fanin := fun nd hnd hk => (hsafe.sum_fanin nd hnd hk).trans (Nat.mul_le_mul_left K (Nat.le_succ d))
  prods_prev := fun m hm1 hmd => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmd with hlt | rfl
    · exact hsafe.prods_prev m hm1 hlt
    · exact ⟨hne, hsafe.prods_cur.1, hlen, hsafe.prods_cur.2⟩
  prods_cur := by rw [hsafe.prods_high _ (Nat.lt_succ_self d)]; exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  prods_high := fun m hm => hsafe.prods_high m (by omega)
  slots_ok := fun d' u' j' h => have ⟨a, b, c⟩ := hsafe.slots_ok d' u' j' h; ⟨a, Nat.le_succ_of_le b, c⟩
  slots_disj := hsafe.slots_disj

private theorem uhAddForSlot_spec {n K d u : ℕ} (hd : 2 ≤ d) (hu : u < K) :
    ∀ (rem : ℕ) (_hrem : rem ≤ d - 1) (st : UHState n),
      UHSafe n K d st → (∀ j', d - rem ≤ j' → st.slots d u j' = 0) →
      let st' := uhAddForSlot d u rem st
      UHSafe n K d st' ∧ st'.nodes.length ≤ st.nodes.length + 3 * rem ∧
      uhSumCount st'.nodes ≤ uhSumCount st.nodes + 2 * rem ∧
      uhProdCount st'.nodes ≤ uhProdCount st.nodes + rem ∧
      (st'.prods d).length ≤ (st.prods d).length + rem ∧
      (st.prods d ≠ [] ∨ 1 ≤ rem → st'.prods d ≠ []) ∧
      (∀ d' u' j', (d' ≠ d ∨ u' ≠ u ∨ j' < d - rem) → st'.slots d' u' j' = st.slots d' u' j') ∧
      (∀ j', d - rem ≤ j' → j' < d → st'.slots d u j' ≠ 0)
  | 0, _, st, hsafe, _ => ⟨hsafe, by simp [uhAddForSlot], by simp [uhAddForSlot], by simp [uhAddForSlot],
      by simp [uhAddForSlot], fun hor => hor.resolve_right (by omega), fun _ _ _ _ => rfl, fun _ h1 h2 => by omega⟩
  | rem + 1, hrem, st, hsafe, hzero => by
      dsimp only [uhAddForSlot]; have hj_lo : 1 ≤ d - 1 - rem := by omega
      have hj_hi : d - 1 - rem < d := by omega
      let st1 := uhAddTriad d (d - 1 - rem) u st; have hcond : 1 ≤ d - 1 - rem ∧ d - 1 - rem < d := ⟨hj_lo, hj_hi⟩
      simp only [hcond]
      have hs1 : UHSafe n K d st1 := uhAddTriad_safe hd hj_lo hj_hi hu hsafe (hzero _ (by omega))
      have hz1 : ∀ j', d - rem ≤ j' → st1.slots d u j' = 0 := fun j' hj' => by
        dsimp only [st1, uhAddTriad]
        have hnc0 : j' ≠ d - 1 - rem := by omega
        simp only [hnc0, and_false, ↓reduceIte]; exact hzero j' (by omega)
      obtain ⟨h2, hl2, hsc2, hpc2, hp2, hne2, hoth, hset⟩ := uhAddForSlot_spec hd hu rem (by omega) st1 hs1 hz1
      refine ⟨h2, hl2.trans (by simp [st1, uhAddTriad]; omega), ?_, ?_,
        hp2.trans (by simp [st1, uhAddTriad]; omega), fun _ => hne2 (Or.inl (by simp [st1, uhAddTriad])),
        fun d' u' j' hne => ?_, fun j' h1 h2 => ?_⟩
      · have hsc1 : uhSumCount st1.nodes = uhSumCount st.nodes + 2 := by
          simp [uhSumCount, st1, uhAddTriad, List.countP_append]
        exact hsc2.trans (by omega)
      · have hpc1 : uhProdCount st1.nodes = uhProdCount st.nodes + 1 := by
          simp [uhProdCount, st1, uhAddTriad, List.countP_append]
        exact hpc2.trans (by omega)
      · have hne1 : d' ≠ d ∨ u' ≠ u ∨ j' < d - rem := by
          rcases hne with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by omega))
        change (uhAddForSlot d u rem st1).slots d' u' j' = st.slots d' u' j'; rw [hoth d' u' j' hne1]
        dsimp only [st1, uhAddTriad]
        have hnc : ¬ (d' = d ∧ u' = u ∧ j' = d - 1 - rem) := by rcases hne with h' | h' | h' <;> omega
        simp only [hnc, ↓reduceIte]
      · change (uhAddForSlot d u rem st1).slots d u j' ≠ 0
        rcases Nat.lt_or_eq_of_le h1 with hgt | rfl
        · exact hset j' (by omega) h2
        · rw [hoth d u (d - (rem + 1)) (Or.inr (Or.inr (by omega)))]
          have hjeq : d - (rem + 1) = d - 1 - rem := by omega
          simp [st1, uhAddTriad, hjeq]

private theorem uhAddForDeg_spec {n K d : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) :
    ∀ (k : ℕ) (_hk : k ≤ K) (st : UHState n),
      UHSafe n K d st → (∀ u' j', K - k ≤ u' → st.slots d u' j' = 0) →
      let st' := uhAddForDeg d K k st
      UHSafe n K d st' ∧ st'.nodes.length ≤ st.nodes.length + 3 * k * (d - 1) ∧
      uhSumCount st'.nodes ≤ uhSumCount st.nodes + 2 * k * (d - 1) ∧
      uhProdCount st'.nodes ≤ uhProdCount st.nodes + k * (d - 1) ∧
      (st'.prods d).length ≤ (st.prods d).length + k * (d - 1) ∧
      (st.prods d ≠ [] ∨ 1 ≤ k → st'.prods d ≠ []) ∧
      (∀ d' u' j', (d' ≠ d ∨ u' < K - k) → st'.slots d' u' j' = st.slots d' u' j') ∧
      (∀ u' j', K - k ≤ u' → u' < K → 1 ≤ j' → j' < d → st'.slots d u' j' ≠ 0)
  | 0, _, st, hsafe, _ => ⟨hsafe, by simp [uhAddForDeg], by simp [uhAddForDeg], by simp [uhAddForDeg],
      by simp [uhAddForDeg], fun hor => hor.resolve_right (by omega), fun _ _ _ _ => rfl,
      fun _ _ h1 h2 _ _ => by omega⟩
  | k + 1, hk, st, hsafe, hzero => by
      dsimp only [uhAddForDeg]; have hu : K - 1 - k < K := by omega
      obtain ⟨hs1, hl1, hsc1, hpc1, hp1, hne1, hoth1, hset1⟩ :=
        uhAddForSlot_spec hd hu (d - 1) le_rfl st hsafe (fun j' _ => hzero (K - 1 - k) j' (by omega))
      have hz2 : ∀ u' j', K - k ≤ u' → (uhAddForSlot d (K - 1 - k) (d - 1) st).slots d u' j' = 0 :=
        fun u' j' hu' => by rw [hoth1 d u' j' (Or.inr (Or.inl (by omega)))]; exact hzero u' j' (by omega)
      obtain ⟨h2, hl2, hsc2, hpc2, hp2, hne2, hoth2, hset2⟩ := uhAddForDeg_spec hd hK k (by omega) _ hs1 hz2
      refine ⟨h2, hl2.trans (by nlinarith), hsc2.trans (by nlinarith), hpc2.trans (by nlinarith),
        hp2.trans (by nlinarith), fun _ => hne2 (Or.inl (hne1 (Or.inr (by omega)))), fun d' u' j' hor => ?_,
        fun u' j' hlo hhi hj1 hjd => ?_⟩
      · have hor2 : d' ≠ d ∨ u' < K - k := by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega)
        have hor1 : d' ≠ d ∨ u' ≠ K - 1 - k ∨ j' < d - (d - 1) := by
          rcases hor with h | h; exact Or.inl h; exact Or.inr (Or.inl (by omega))
        rw [hoth2 d' u' j' hor2, hoth1 d' u' j' hor1]
      · rcases Nat.lt_or_eq_of_le hlo with hgt | rfl
        · exact hset2 u' j' (by omega) hhi hj1 hjd
        · rw [show K - (k + 1) = K - 1 - k by omega, hoth2 d (K - 1 - k) j' (Or.inr (by omega))]
          exact hset1 j' (by omega) hjd

private theorem uhBuildDegs_spec {n K : ℕ} (hn : 1 ≤ n) (hnK : n ≤ K) :
    ∀ (r : ℕ) (_hr : 1 ≤ r),
      let st := uhBuildDegs K r (uhInitState n)
      UHSafe n K r st ∧ st.prods r ≠ [] ∧ (st.prods r).length ≤ K * r ∧
      st.nodes.length ≤ n + 3 * K * r * (r - 1) ∧ uhSumCount st.nodes ≤ 2 * K * r * (r - 1) ∧
      uhProdCount st.nodes ≤ K * r * (r - 1) ∧
      (∀ d u j, 2 ≤ d → d ≤ r → u < K → 1 ≤ j → j < d → st.slots d u j ≠ 0)
  | 0, hr => by omega
  | 1, _ => ⟨uhInitState_safe, by simp [uhBuildDegs, uhInitState]; omega, by simp [uhBuildDegs, uhInitState, hnK],
      by simp [uhBuildDegs, uhInitState], by simp [uhBuildDegs, uhSumCount, uhInitState],
      by simp [uhBuildDegs, uhProdCount, uhInitState], fun _ _ _ h1 h2 => by omega⟩
  | d + 2, _ => by
      obtain ⟨hs_prev, hne_prev, hlen_prev, hnd_prev, hsc_prev, hpc_prev, hslots_prev⟩ :=
        uhBuildDegs_spec hn hnK (d + 1) (by omega)
      have hs_succ := uhSafe_succ hs_prev hne_prev hlen_prev
      have hz : ∀ u' j', K - K ≤ u' → (uhBuildDegs K (d + 1) (uhInitState n)).slots (d + 2) u' j' = 0 :=
        fun u' j' _ => by by_contra hnz; have := (hs_prev.slots_ok (d + 2) u' j' hnz).2.1; omega
      obtain ⟨h2, hl2, hsc2, hpc2, hp2, hne2, hoth, hset⟩ :=
        uhAddForDeg_spec (by omega : 2 ≤ d + 2) (by omega : 1 ≤ K) K le_rfl _ hs_succ hz
      dsimp only [uhBuildDegs] at h2 hl2 hsc2 hpc2 hp2 hne2 hoth hset ⊢
      have hd1 : d + 2 - 1 = d + 1 := rfl; have hd0 : d + 1 - 1 = d := rfl
      simp only [hd1, hd0] at hnd_prev hsc_prev hpc_prev hl2 hsc2 hpc2 hp2 ⊢
      have hpr_len : ((uhAddForDeg (d + 2) K K
          (uhBuildDegs K (d + 1) (uhInitState n))).prods (d + 2)).length ≤ K * (d + 2) := by
        rw [hs_prev.prods_high (d + 2) (by omega), List.length_nil, zero_add] at hp2; exact hp2.trans (by nlinarith)
      refine ⟨h2, hne2 (Or.inr (by omega)), hpr_len, by nlinarith, by nlinarith, by nlinarith,
        fun d' u' j' hd2 hdr hu hj1 hjd' => ?_⟩
      rcases Nat.lt_or_eq_of_le hdr with hlt | rfl
      · rw [hoth d' u' j' (Or.inl (by omega))]; exact hslots_prev d' u' j' hd2 (by omega) hu hj1 hjd'
      · exact hset u' j' (by simp) hu hj1 hjd'

private theorem univHomogGraph_inNormalHomogForm {n s₀ r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    InNormalHomogForm (univHomogGraph n s₀ r) r ∧
    (univHomogGraph n s₀ r).nodes.length ≤ 26 * (s₀ + n + 1) * r ^ 4 ∧
    (univHomogGraph n s₀ r).sumEdges ≤ 192 * (s₀ + n + 1) ^ 2 * r ^ 7 ∧
    (univHomogGraph n s₀ r).size ≤ 194 * (s₀ + n + 1) ^ 2 * r ^ 8 := by
  let K := 2 * n + 3 * r + 3 * s₀ * r ^ 2 + 1
  obtain ⟨hsafe, hne_r, hlen_r, hnd_len, hsc_len, hpc_len, _⟩ := uhBuildDegs_spec hn (by omega : n ≤ K) r hr
  set st := uhBuildDegs K r (uhInitState n); let G := univHomogGraph n s₀ r
  have hr_spec : st.prods r ≠ [] ∧ (st.prods r).Nodup ∧ (st.prods r).length ≤ K * r ∧
      ∀ c ∈ st.prods r, c < st.nodes.length ∧ uhDeg st.nodes c = r ∧
        ∃ ndc, st.nodes[c]? = some ndc ∧ (ndc.kind = .prod ∨ ∃ i, ndc.kind = .var i) :=
    ⟨hne_r, hsafe.prods_cur.1, hlen_r, hsafe.prods_cur.2⟩
  have hG_nodes : G.nodes = st.nodes ++ uhOutNodes n r st := rfl
  have hout_len : (uhOutNodes n r st).length = n := List.length_replicate
  have hval_G : uGraphNodesValidFrom 0 G.nodes = true := by
    rw [hG_nodes, uGraphNodesValidFrom_append, Bool.and_eq_true]; refine ⟨hsafe.valid, ?_⟩
    have hrep : ∀ (k len : ℕ), st.nodes.length ≤ k →
        uGraphNodesValidFrom k (List.replicate len (⟨.sum, st.prods r⟩ : UGraphNode n)) =
        true := fun k len hk => by
      induction len generalizing k with
      | zero => rfl
      | succ _ ih =>
          simp only [List.replicate_succ, uGraphNodesValidFrom, Bool.and_eq_true, Bool.true_and,
            UGraphNode.valid, List.all_eq_true, decide_eq_true_eq]
          exact ⟨fun c hc => Nat.lt_of_lt_of_le (hr_spec.2.2.2 c hc).1 hk, ih (k + 1) (by omega)⟩
    simp only [Nat.zero_add]; exact hrep st.nodes.length n le_rfl
  have hWF : G.WellFormed = true := by
    simp only [UArithGraph.WellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      decide_eq_true_eq, true_implies]
    refine ⟨hval_G, fun i => ?_⟩
    change st.nodes.length + i.val < G.nodes.length; rw [hG_nodes, List.length_append, hout_len]; omega
  have hdeg_out : ∀ i : Fin n, G.syntacticDeg (G.outputs i) = r := fun i => by
    have hi_lt : st.nodes.length + i.val < G.nodes.length := by rw [hG_nodes, List.length_append, hout_len]; omega
    change uhDeg G.nodes (st.nodes.length + i.val) = r
    have hsplit : G.nodes = (G.nodes.take (st.nodes.length + i.val) ++
        [⟨.sum, st.prods r⟩]) ++ G.nodes.drop (st.nodes.length + i.val + 1) := by
      have hget : G.nodes[st.nodes.length + i.val]'hi_lt = ⟨.sum, st.prods r⟩ := Option.some.inj <| by
        rw [← List.getElem?_eq_getElem hi_lt, hG_nodes, List.getElem?_append_right (Nat.le_add_right _ _)]
        simp [uhOutNodes, i.isLt]
      conv_lhs => rw [← List.take_append_drop (st.nodes.length + i.val + 1) G.nodes,
        List.take_succ_eq_append_getElem hi_lt, hget]
    have hlen_t : (G.nodes.take (st.nodes.length + i.val)).length = st.nodes.length + i.val :=
      List.length_take_of_le hi_lt.le
    have htmp : uhDeg (G.nodes.take (st.nodes.length + i.val) ++ [⟨.sum, st.prods r⟩])
        (G.nodes.take (st.nodes.length + i.val)).length = r := by
      rw [uhDeg_snoc, uGraphSyntacticDegStep_sum _ _ rfl]
      refine uhSumDegAux _ (st.prods r) r hr_spec.1 fun c hc => ?_
      rw [show G.nodes.take (st.nodes.length + i.val) = st.nodes ++ (uhOutNodes n r st).take i.val by
        rw [hG_nodes, List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]]
      rw [uhDeg_append_eq _ _ (hr_spec.2.2.2 c hc).1]; exact (hr_spec.2.2.2 c hc).2.1
    rw [hlen_t] at htmp
    conv_lhs => rw [hsplit]
    rw [uhDeg_append_eq _ _ (by simp [hlen_t])]; exact htmp
  have hinh : InNormalHomogForm G r := by
    refine ⟨hWF, hr, ⟨fun nd hnd hk => ?_, hdeg_out⟩, fun nd hnd => ?_, fun nd hnd hk => ?_,
      fun nd hnd hk => ?_, fun j => ?_, fun v hv nd hnd hk => ?_⟩
    · rw [hG_nodes, List.mem_append] at hnd; rcases hnd with h | h
      · obtain ⟨d0, hd0⟩ := hsafe.sum_hom nd h hk; refine ⟨d0, fun c hc => ?_⟩
        obtain ⟨ndc, hndc, _⟩ := hsafe.sum_spec nd h hk c hc
        change uhDeg G.nodes c = d0; rw [hG_nodes, uhDeg_append_eq _ _ (list_lt_of_getElem?_some hndc)]; exact hd0 c hc
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp (by simpa [uhOutNodes] using h)
        refine ⟨r, fun c hc => ?_⟩
        change uhDeg G.nodes c = r
        rw [hG_nodes, uhDeg_append_eq _ _ (hr_spec.2.2.2 c hc).1]; exact (hr_spec.2.2.2 c hc).2.1
    · rw [hG_nodes, List.mem_append] at hnd; rcases hnd with h | h
      · exact hsafe.no_constOne nd h
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp (by simpa [uhOutNodes] using h); simp
    · rw [hG_nodes, List.mem_append] at hnd; rcases hnd with h | h
      · obtain ⟨hl, hc⟩ := hsafe.prod_spec nd h hk; refine ⟨hl, fun c hcm => ?_⟩
        obtain ⟨ndc, hndc, hkc⟩ := hc c hcm
        exact ⟨ndc, by rw [hG_nodes, List.getElem?_append_left (list_lt_of_getElem?_some hndc)]; exact hndc, hkc⟩
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp (by simpa [uhOutNodes] using h); simp at hk
    · rw [hG_nodes, List.mem_append] at hnd; rcases hnd with h | h
      · intro c hc; obtain ⟨ndc, hndc, hkc⟩ := hsafe.sum_spec nd h hk c hc
        exact ⟨ndc, by rw [hG_nodes, List.getElem?_append_left (list_lt_of_getElem?_some hndc)]; exact hndc, hkc⟩
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp (by simpa [uhOutNodes] using h)
        intro c hc; obtain ⟨hlt, _, ndc, hndc, hkc⟩ := hr_spec.2.2.2 c hc
        exact ⟨ndc, by rw [hG_nodes, List.getElem?_append_left hlt]; exact hndc, hkc⟩
    · refine ⟨⟨.sum, st.prods r⟩, ?_, rfl⟩
      change G.nodes[st.nodes.length + j.val]? = _; rw [hG_nodes, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp [uhOutNodes, j.isLt]
    · dsimp only [UArithGraph.sumOutCount]
      have hout_sum : ((uhOutNodes n r st).map fun x => x.children.count v).sum =
          if v ∈ st.prods r then n else 0 := by
        simp only [uhOutNodes, List.map_replicate, List.sum_replicate, smul_eq_mul]
        split_ifs with hm
        · have hc1 : (st.prods r).count v = 1 :=
            Nat.le_antisymm (List.nodup_iff_count_le_one.mp hr_spec.2.1 v) (List.count_pos_iff.mpr hm)
          rw [hc1, mul_one]
        · rw [List.count_eq_zero.mpr hm, mul_zero]
      by_cases hvlt : v < st.nodes.length
      · have hnd' : st.nodes[v]? = some nd := by rwa [hG_nodes, List.getElem?_append_left hvlt] at hnd
        have hnot_out : ((List.finRange n).filter fun j : Fin n => G.outputs j = v) = [] :=
          List.filter_eq_nil_iff.mpr fun j _ => by
            simp only [decide_eq_true_eq]; change ¬ (st.nodes.length + j.val = v); omega
        have hnot_p : v ∉ st.prods r := fun hm => by
          obtain ⟨_, _, ndc, hndc, hkc⟩ := hr_spec.2.2.2 v hm; rw [hnd'] at hndc; rw [← Option.some.inj hndc] at hkc
          rcases hkc with hp | ⟨_, hv'⟩
          · rw [hk] at hp; cases hp
          · rw [hk] at hv'; cases hv'
        rw [hG_nodes, List.map_append, List.sum_append, hout_sum]
        simp only [hnot_p, ↓reduceIte, add_zero, hnot_out, List.length_nil]; exact hsafe.sum_out v hvlt nd hnd' hk
      · have hnot_st : (st.nodes.map fun x => x.children.count v).sum = 0 :=
          List.sum_eq_zero fun z hz => by
            rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; rw [List.count_eq_zero]; intro hmem
            rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
            have hloc := uGraphNodesValidFrom_take_elem st.nodes 0 idx hsafe.valid hidx
            simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
            have := hloc.2 v hmem; omega
        have hnot_p : v ∉ st.prods r := fun hm => by have := (hr_spec.2.2.2 v hm).1; omega
        have hfilt_card : ((List.finRange n).filter fun j : Fin n => G.outputs j = v).length ≤ 1 := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
          exact Finset.card_le_one.mpr fun a ha b hb => by
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
            change st.nodes.length + a.val = v at ha; change st.nodes.length + b.val = v at hb
            exact Fin.ext (by omega)
        rw [hG_nodes, List.map_append, List.sum_append, hnot_st, hout_sum]; simp only [hnot_p, ↓reduceIte]; omega
  have hr_sq : r ≤ r ^ 2 := by
    calc r = r * 1 := by ring
      _ ≤ r * r := Nat.mul_le_mul_left r hr
      _ = r ^ 2 := by ring
  have hr1_sq : 1 ≤ r ^ 2 := Nat.one_le_pow 2 r hr; have hr1_r4 : 1 ≤ r ^ 4 := Nat.one_le_pow 4 r hr
  have hr_sub : r * (r - 1) ≤ r ^ 2 := by
    calc r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
      _ = r ^ 2 := by ring
  have hK_le : K ≤ 8 * (s₀ + n + 1) * r ^ 2 := by
    have hn_sq : n ≤ n * r ^ 2 := Nat.le_mul_of_pos_right n hr1_sq
    calc K = 2 * n + 3 * r + 3 * s₀ * r ^ 2 + 1 := rfl
      _ ≤ 2 * (n * r ^ 2) + 3 * r ^ 2 + 3 * s₀ * r ^ 2 + r ^ 2 := by omega
      _ = (3 * s₀ + 2 * n + 4) * r ^ 2 := by ring
      _ ≤ (8 * (s₀ + n + 1)) * r ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = 8 * (s₀ + n + 1) * r ^ 2 := by ring
  have hG_nodes_le : G.nodes.length ≤ 26 * (s₀ + n + 1) * r ^ 4 := by
    rw [hG_nodes, List.length_append, hout_len]
    have hK4 : 3 * K * r * (r - 1) ≤ 24 * (s₀ + n + 1) * r ^ 4 := by
      calc 3 * K * r * (r - 1) = 3 * K * (r * (r - 1)) := by ring
        _ ≤ 3 * K * r ^ 2 := Nat.mul_le_mul_left _ hr_sub
        _ ≤ 3 * (8 * (s₀ + n + 1) * r ^ 2) * r ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hK_le)
        _ = 24 * (s₀ + n + 1) * r ^ 4 := by ring
    have h2n4 : 2 * n ≤ 2 * (s₀ + n + 1) * r ^ 4 := by
      calc 2 * n ≤ 2 * (s₀ + n + 1) * 1 := by omega
        _ ≤ 2 * (s₀ + n + 1) * r ^ 4 := Nat.mul_le_mul_left _ hr1_r4
    calc st.nodes.length + n ≤ (n + 3 * K * r * (r - 1)) + n := Nat.add_le_add_right hnd_len n
      _ = 2 * n + 3 * K * r * (r - 1) := by ring
      _ ≤ 2 * (s₀ + n + 1) * r ^ 4 + 24 * (s₀ + n + 1) * r ^ 4 := Nat.add_le_add h2n4 hK4
      _ = 26 * (s₀ + n + 1) * r ^ 4 := by ring
  have hG_sum_fanin : ∀ nd ∈ G.nodes, nd.kind = .sum → nd.children.length ≤ K * r := fun nd hnd hk => by
    rw [hG_nodes, List.mem_append] at hnd; rcases hnd with h | h
    · exact hsafe.sum_fanin nd h hk
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp (by simpa [uhOutNodes] using h); exact hr_spec.2.2.1
  have hsumEdges_aux : ∀ (ns : List (UGraphNode n)), (∀ nd ∈ ns, nd.kind = .sum → nd.children.length ≤ K * r) →
      (ns.map fun nd => if nd.kind = .sum then nd.children.length else 0).sum ≤ uhSumCount ns * (K * r) := by
    intro ns hns; induction ns with
    | nil => simp [uhSumCount]
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, uhSumCount, List.countP_cons]
        have hx := ih fun y hy => hns y (List.mem_cons_of_mem x hy); dsimp only [uhSumCount] at hx
        cases hxk : x.kind
        case sum =>
          have hxl := hns x List.mem_cons_self hxk; simp only [↓reduceIte, decide_true, Nat.add_one_mul]; omega
        case constOne => simp; exact hx
        case var _ => simp; exact hx
        case prod => simp; exact hx
  have hsumEdges_le : G.sumEdges ≤ 192 * (s₀ + n + 1) ^ 2 * r ^ 7 := by
    have hse1 := hsumEdges_aux G.nodes hG_sum_fanin
    have hscG : uhSumCount G.nodes = uhSumCount st.nodes + n := by
      simp [uhSumCount, hG_nodes, uhOutNodes, List.countP_append, List.countP_replicate]
    have hnK : n ≤ K := by dsimp only [K]; omega
    have hsc_st : uhSumCount st.nodes ≤ 2 * K * r ^ 2 := by
      calc uhSumCount st.nodes ≤ 2 * K * (r * (r - 1)) := by simpa [mul_assoc] using hsc_len
        _ ≤ 2 * K * r ^ 2 := Nat.mul_le_mul_left _ hr_sub
    have hn_r2 : n ≤ K * r ^ 2 := hnK.trans (Nat.le_mul_of_pos_right K hr1_sq)
    have hcnt_le : uhSumCount G.nodes ≤ 3 * K * r ^ 2 := by
      calc uhSumCount G.nodes = uhSumCount st.nodes + n := hscG
        _ ≤ 2 * K * r ^ 2 + K * r ^ 2 := Nat.add_le_add hsc_st hn_r2
        _ = 3 * K * r ^ 2 := by ring
    have hse2 : G.sumEdges ≤ 3 * K ^ 2 * r ^ 3 :=
      hse1.trans ((Nat.mul_le_mul_right _ hcnt_le).trans (by ring_nf; exact le_rfl))
    have hK_sq : K ^ 2 ≤ 64 * (s₀ + n + 1) ^ 2 * r ^ 4 := by
      calc K ^ 2 ≤ (8 * (s₀ + n + 1) * r ^ 2) ^ 2 := Nat.pow_le_pow_left hK_le 2
        _ = 64 * (s₀ + n + 1) ^ 2 * r ^ 4 := by ring
    calc G.sumEdges ≤ 3 * K ^ 2 * r ^ 3 := hse2
      _ ≤ 3 * (64 * (s₀ + n + 1) ^ 2 * r ^ 4) * r ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hK_sq)
      _ = 192 * (s₀ + n + 1) ^ 2 * r ^ 7 := by ring
  have hG_size_le : G.size ≤ 194 * (s₀ + n + 1) ^ 2 * r ^ 8 := by
    have haux : ∀ (k : ℕ) (ns : List (UGraphNode n)), uGraphNodesValidFrom k ns = true →
        (∀ nd ∈ ns, nd.kind ≠ .constOne ∧ (nd.kind = .prod → nd.children.length = 2)) →
        (ns.map fun nd => nd.children.length).sum ≤
          (ns.map fun nd => if nd.kind = .sum then nd.children.length else 0).sum + 2 * uhProdCount ns := by
      intro k ns; induction ns generalizing k with
      | nil => intro _ _; simp [uhProdCount]
      | cons x xs ih =>
          intro hval hnd; simp only [uGraphNodesValidFrom, Bool.and_eq_true, UGraphNode.valid] at hval
          have hxr := hnd x List.mem_cons_self
          have ih' := ih (k + 1) hval.2 fun y hy => hnd y (List.mem_cons_of_mem x hy)
          simp only [List.map_cons, List.sum_cons, uhProdCount, List.countP_cons]; dsimp only [uhProdCount] at ih'
          cases hxk : x.kind with
          | constOne => exact absurd hxk hxr.1
          | var i => have hemp := List.isEmpty_iff.mp (by simpa [hxk] using hval.1.1); simp [hemp]; exact ih'
          | sum => simp; omega
          | prod => simp only [↓reduceIte, decide_true, Nat.add_one_mul, hxr.2 hxk]; omega
    have hsz2 := haux 0 G.nodes hval_G fun nd hnd => ⟨hinh.2.2.2.1 nd hnd, fun hk => (hinh.2.2.2.2.1 nd hnd hk).1⟩
    have hpcG : uhProdCount G.nodes = uhProdCount st.nodes := by
      simp [uhProdCount, hG_nodes, uhOutNodes, List.countP_append, List.countP_replicate]
    change G.size ≤ G.sumEdges + 2 * uhProdCount G.nodes at hsz2; rw [hpcG] at hsz2
    have hse8 : G.sumEdges ≤ 192 * (s₀ + n + 1) ^ 2 * r ^ 8 :=
      hsumEdges_le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega)))
    have hpc2 : 2 * uhProdCount st.nodes ≤ 2 * (s₀ + n + 1) ^ 2 * r ^ 8 := by
      rcases Nat.eq_or_lt_of_le hr with rfl | hr2
      · simp only [Nat.sub_self, mul_zero] at hpc_len; omega
      · have hpc4 : uhProdCount st.nodes ≤ 8 * (s₀ + n + 1) * r ^ 4 := by
          calc uhProdCount st.nodes ≤ K * (r * (r - 1)) := by simpa [mul_assoc] using hpc_len
            _ ≤ K * r ^ 2 := Nat.mul_le_mul_left K hr_sub
            _ ≤ 8 * (s₀ + n + 1) * r ^ 4 := by
                calc K * r ^ 2 ≤ (8 * (s₀ + n + 1) * r ^ 2) * r ^ 2 := Nat.mul_le_mul_right _ hK_le
                  _ = 8 * (s₀ + n + 1) * r ^ 4 := by ring
        have hr4 : 16 ≤ r ^ 4 := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ r ^ 4 := Nat.pow_le_pow_left hr2 4
        have hsn1 : s₀ + n + 1 ≤ (s₀ + n + 1) ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) (s₀ + n + 1)
        calc 2 * uhProdCount st.nodes ≤ 2 * (8 * (s₀ + n + 1) * r ^ 4) := Nat.mul_le_mul_left 2 hpc4
          _ = (s₀ + n + 1) * (16 * r ^ 4) := by ring
          _ ≤ (s₀ + n + 1) ^ 2 * (r ^ 4 * r ^ 4) :=
              Nat.mul_le_mul hsn1 (Nat.mul_le_mul_right (r ^ 4) hr4)
          _ = (s₀ + n + 1) ^ 2 * r ^ 8 := by rw [show r ^ 4 * r ^ 4 = r ^ 8 by ring]
          _ ≤ 2 * ((s₀ + n + 1) ^ 2 * r ^ 8) := Nat.le_mul_of_pos_left _ (by decide)
          _ = 2 * (s₀ + n + 1) ^ 2 * r ^ 8 := by ring
    calc G.size ≤ G.sumEdges + 2 * uhProdCount st.nodes := hsz2
      _ ≤ 192 * (s₀ + n + 1) ^ 2 * r ^ 8 + 2 * (s₀ + n + 1) ^ 2 * r ^ 8 := Nat.add_le_add hse8 hpc2
      _ = 194 * (s₀ + n + 1) ^ 2 * r ^ 8 := by ring
  exact ⟨hinh, hG_nodes_le, hsumEdges_le, hG_size_le⟩

private def gSumWeights {F : Type} [Zero F] {n : ℕ} (ns : List (UGraphNode n))
    (off : ℕ) (w : ℕ → ℕ → F) (idx : ℕ) : F :=
  match ns with
  | [] => 0
  | nd :: rest =>
      if nd.kind = .sum then
        if idx < nd.children.length then w off (nd.children.getD idx 0)
        else gSumWeights rest (off + 1) w (idx - nd.children.length)
      else gSumWeights rest (off + 1) w idx

private theorem gSumWeights_spec {F : Type} [Zero F] {n : ℕ} (w : ℕ → ℕ → F) :
    ∀ (pref suff : List (UGraphNode n)) (off0 : ℕ) (nd : UGraphNode n) (j : ℕ),
      nd.kind = .sum → (hj : j < nd.children.length) →
      gSumWeights (pref ++ nd :: suff) off0 w
        ((pref.map fun x => if x.kind = .sum then x.children.length else 0).sum + j) =
        w (off0 + pref.length) (nd.children[j]'hj)
  | [], _, off0, nd, j, hks, hj => by
      simp [gSumWeights, hks, hj, List.getD_eq_getElem?_getD]
  | x :: xs, suff, off0, nd, j, hks, hj => by
      have ih := gSumWeights_spec w xs suff (off0 + 1) nd j hks hj
      simp only [List.cons_append, gSumWeights, List.map_cons, List.sum_cons, List.length_cons]
      by_cases hxk : x.kind = .sum
      · have hnot : ¬ (x.children.length +
            (xs.map fun y => if y.kind = .sum then y.children.length else 0).sum + j < x.children.length) := by
          omega
        simp only [hxk, ↓reduceIte, hnot]
        rw [show x.children.length + (xs.map fun y => if y.kind = .sum then y.children.length else 0).sum +
            j - x.children.length =
            (xs.map fun y => if y.kind = .sum then y.children.length else 0).sum + j by omega, ih]
        congr 1; omega
      · simp only [hxk, ↓reduceIte]; rw [zero_add, ih]; congr 1; omega

private theorem assignSumEdges_gSumWeights_wire {F : Type} [CommRing F] {n m : ℕ}
    (G : UArithGraph n m) (w : ℕ → ℕ → F) (v : ℕ) (hv : v < G.nodes.length) :
    ((G.assignSumEdges (gSumWeights G.nodes 0 w)).nodes[v]'(by simpa [UArithGraph.assignSumEdges] using hv)).edges =
      match (G.nodes[v]'hv).kind with
      | .sum => (G.nodes[v]'hv).children.map fun c => (c, w v c)
      | _ => (G.nodes[v]'hv).children.map fun c => (c, (1 : F)) := by
  simp only [UArithGraph.assignSumEdges, List.getElem_mapIdx]
  cases hk : (G.nodes[v]'hv).kind with
  | constOne | var _ | prod => rfl
  | sum =>
      simp only; refine List.ext_getElem (by simp) fun j hj _ => ?_; simp only [List.length_mapIdx] at hj
      simp only [List.getElem_mapIdx, List.getElem_map, Prod.mk.injEq, true_and]
      have hsplit : G.nodes = G.nodes.take v ++ (G.nodes[v]'hv) :: G.nodes.drop (v + 1) := by
        have hdrop := List.take_append_drop (v + 1) G.nodes
        rw [List.take_succ_eq_append_getElem hv, List.append_assoc, List.singleton_append] at hdrop; exact hdrop.symm
      have hlen_t : (G.nodes.take v).length = v := List.length_take_of_le hv.le
      conv_lhs => rw [hsplit]; unfold UArithGraph.sumEdgeOffset
      simpa [hlen_t] using gSumWeights_spec w (G.nodes.take v) (G.nodes.drop (v + 1)) 0 (G.nodes[v]'hv) j hk hj

private theorem list_sum_filter_inactive {R α : Type} [CommRing R] {n : ℕ}
    (es : List (α × R)) (act : α → Bool) (val : α → MvPolynomial (Fin n) R)
    (hinact : ∀ p ∈ es, act p.1 = false → val p.1 = 0) :
    ((es.filter fun p => act p.1).map fun p => MvPolynomial.C p.2 * val p.1).sum =
      (es.map fun p => MvPolynomial.C p.2 * val p.1).sum := by
  induction es with
  | nil => simp
  | cons p es ih =>
      have ih' := ih fun q hq => hinact q (List.mem_cons_of_mem p hq)
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases ha : act p.1 with
      | true => simp [ih']
      | false => simp [hinact p List.mem_cons_self ha, ih']

private theorem list_sum_fiberwise_step {R α : Type} [CommRing R] {n : ℕ}
    (p : α × R) (es : List (α × R)) (act : α → Bool) (f : α → ℕ) (val : ℕ → MvPolynomial (Fin n) R)
    (ha : act p.1 = true) :
    ∀ (cs : List ℕ), cs.Nodup → f p.1 ∈ cs →
      (cs.map fun c => MvPolynomial.C ((((p :: es).filter fun q =>
          act q.1 && decide (f q.1 = c)).map Prod.snd).sum) * val c).sum =
        MvPolynomial.C p.2 * val (f p.1) +
        (cs.map fun c => MvPolynomial.C (((es.filter fun q =>
          act q.1 && decide (f q.1 = c)).map Prod.snd).sum) * val c).sum
  | [], _, h => by cases h
  | c :: cs, hnd, hfc => by
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have hhead : (p :: es).filter (fun q => act q.1 && decide (f q.1 = c)) =
          if f p.1 = c then p :: es.filter (fun q => act q.1 && decide (f q.1 = c))
          else es.filter (fun q => act q.1 && decide (f q.1 = c)) := by
        rw [List.filter_cons, ha, Bool.true_and]; simp
      rw [hhead]
      rcases List.nodup_cons.mp hnd with ⟨hcn, hnd'⟩; rcases List.mem_cons.mp hfc with rfl | hc'
      · have hcs_eq : (cs.map fun c' => MvPolynomial.C ((((p :: es).filter fun q =>
            act q.1 && decide (f q.1 = c')).map Prod.snd).sum) * val c') =
            cs.map fun c' => MvPolynomial.C (((es.filter fun q =>
              act q.1 && decide (f q.1 = c')).map Prod.snd).sum) * val c' :=
          List.map_congr_left fun c' hc' => by
            simp [ha, show f p.1 ≠ c' from fun h => hcn (h ▸ hc')]
        simp only [↓reduceIte, List.map_cons, List.sum_cons, map_add, add_mul]; rw [hcs_eq]; ring
      · have hne : f p.1 ≠ c := fun h => hcn (h ▸ hc')
        simp only [hne, ↓reduceIte]; rw [list_sum_fiberwise_step p es act f val ha cs hnd' hc']; ring

private theorem list_sum_fiberwise {R α : Type} [CommRing R] {n : ℕ} (cs : List ℕ) (hnd : cs.Nodup)
    (es : List (α × R)) (act : α → Bool) (f : α → ℕ) (val : ℕ → MvPolynomial (Fin n) R)
    (hmem : ∀ p ∈ es, act p.1 = true → f p.1 ∈ cs) :
    (cs.map fun c => MvPolynomial.C (((es.filter fun p => act p.1 && decide (f p.1 = c)).map
        Prod.snd).sum) * val c).sum =
      ((es.filter fun p => act p.1).map fun p => MvPolynomial.C p.2 * val (f p.1)).sum := by
  induction es with
  | nil => simp [List.map_const', List.sum_replicate]
  | cons p es ih =>
      have ih' := ih fun q hq => hmem q (List.mem_cons_of_mem p hq)
      by_cases ha : act p.1 = true
      · rw [list_sum_fiberwise_step p es act f val ha cs hnd (hmem p List.mem_cons_self ha), ih']
        simp [ha]
      · simp only [Bool.not_eq_true] at ha; simp only [ha, Bool.false_and, List.filter_cons]; exact ih'

private def uhActive {R : Type} [Zero R] {n m : ℕ} (Ψ : UArithCircuit R n m) (r v : ℕ) : Bool :=
  match Ψ.nodes[v]? with
  | none => false
  | some nd => decide (1 ≤ Ψ.toGraph.syntacticDeg v ∧ Ψ.toGraph.syntacticDeg v ≤ r) &&
      match nd.kind with
      | .var _ => true
      | .prod => decide (1 ≤ Ψ.toGraph.syntacticDeg (nd.edges.getD 0 (0, 0)).1 ∧
          1 ≤ Ψ.toGraph.syntacticDeg (nd.edges.getD 1 (0, 0)).1)
      | _ => false

private def uhMapNode {R : Type} [Zero R] {n m : ℕ} (st : UHState n) (Ψ : UArithCircuit R n m) (v : ℕ) : ℕ :=
  match Ψ.nodes[v]? with
  | none => 0
  | some nd => match nd.kind with
      | .var i => i.val
      | .prod => st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg (nd.edges.getD 0 (0, 0)).1)
      | _ => 0

private def uhWeightEdges {R : Type} [CommRing R] {n m : ℕ} (st : UHState n)
    (Ψ : UArithCircuit R n m) (r : ℕ) (es : List (ℕ × R)) (c : ℕ) : R :=
  ((es.filter fun p => uhActive Ψ r p.1 && decide (uhMapNode st Ψ p.1 = c)).map Prod.snd).sum

private def uhNodeWeight {R : Type} [CommRing R] {n : ℕ} (st : UHState n)
    (Ψ : UArithCircuit R n n) (r : ℕ) (sv c : ℕ) : R :=
  if h : st.nodes.length ≤ sv ∧ sv < st.nodes.length + n then
    let i : Fin n := ⟨sv - st.nodes.length, by omega⟩
    match Ψ.nodes[Ψ.outputs i]? with
    | some nd => uhWeightEdges st Ψ r nd.edges c
    | none => 0
  else
    match (List.range Ψ.nodes.length).find? fun v => uhActive Ψ r v && match Ψ.nodes[v]? with
        | some nd => decide (nd.kind = .prod) &&
            let s := st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg (nd.edges.getD 0 (0, 0)).1)
            decide (s - 2 = sv ∨ s - 1 = sv)
        | none => false with
    | none => 0
    | some v => match Ψ.nodes[v]? with
        | none => 0
        | some nd =>
            let s := st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg (nd.edges.getD 0 (0, 0)).1)
            let u := if s - 2 = sv then (nd.edges.getD 0 (0, 0)).1 else (nd.edges.getD 1 (0, 0)).1
            match Ψ.nodes[u]? with
            | some ndu => uhWeightEdges st Ψ r ndu.edges c
            | none => 0

/-- **Raz Propositions 2.8 and 3.3 (`univHomogGraph_spec`):**
For all `1 ≤ n`, `1 ≤ r`, and `s₀ : ℕ`:
1. `univHomogGraph n s₀ r` is in `InNormalHomogForm` of degree `r` with `≤ 26 * (s₀ + n + 1) * r⁴`
   nodes and `S(G) ≤ Size(G) ≤ O((s₀ + n)² · r⁸)` edges;
2. `gammaGraph hn r (univHomogGraph n s₀ r)` is homogeneous of degree `2 * r - 1` with
   integer coefficients in `{0, …, (3 * r)!}`;
3. Every `n`-tuple `Φ.toMvPolyVec` of degree-`r` homogeneous polynomials computed by a well-formed
   circuit `Φ` of size `≤ s₀` satisfies
   `coeffIsoVec hn r Φ.toMvPolyVec ∈ Set.range (gammaGraph hn r (univHomogGraph n s₀ r)).evalAt`;
4. Conversely, every `g` with `coeffIsoVec hn r g ∈ Set.range (gammaGraph hn r (univHomogGraph n s₀ r)).evalAt`
   is computed by an arithmetic circuit over `univHomogGraph n s₀ r`. -/
theorem univHomogGraph_spec {F : Type} [Field F] {n s₀ r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    let G := univHomogGraph n s₀ r
    InNormalHomogForm G r ∧ G.nodes.length ≤ 26 * (s₀ + n + 1) * r ^ 4 ∧
    G.sumEdges ≤ 192 * (s₀ + n + 1) ^ 2 * r ^ 7 ∧ G.size ≤ 194 * (s₀ + n + 1) ^ 2 * r ^ 8 ∧
    ((∀ k, (gammaGraph (F := F) hn r G k).IsHomogeneous (2 * r - 1)) ∧
     (∀ k (my : Fin G.sumEdges →₀ ℕ),
       0 ≤ (gammaGraph (F := ℤ) hn r G k).coeff my ∧
       (gammaGraph (F := ℤ) hn r G k).coeff my ≤ ((3 * r).factorial : ℤ))) ∧
    (∀ Φ : UArithCircuit F n n, Φ.WellFormed = true → Φ.size ≤ s₀ →
      (∀ j : Fin n, (Φ.toMvPolyVec j).IsHomogeneous r) →
      coeffIsoVec hn r Φ.toMvPolyVec ∈ Set.range (PolyMap.evalAt (gammaGraph (F := F) hn r G))) ∧
    (∀ g : Fin n → MvPolynomial (Fin n) F, (∀ j, (g j).IsHomogeneous r) →
      coeffIsoVec hn r g ∈ Set.range (PolyMap.evalAt (gammaGraph (F := F) hn r G)) →
      ∃ Ψ : UArithCircuit F n n, Ψ.toGraph = G ∧ Ψ.toMvPolyVec = g) := by
  obtain ⟨hinh, hnd, hse, hsz⟩ := univHomogGraph_inNormalHomogForm (n := n) (s₀ := s₀) (r := r) hn hr
  refine ⟨hinh, hnd, hse, hsz, gammaGraph_normalHomog_spec (F := F) hn _ hinh, ?_, fun g hg hm => ?_⟩
  · intro Φ hWF hΦ_sz hhom
    obtain ⟨Ψ₀, hinh₀, hlen₀, _, hΨ₀⟩ := raz_prop_2_3_normalHomogForm_nonvar hr hn Φ hWF hhom
    have hWF₀ : Ψ₀.WellFormed = true := by simpa [UArithCircuit.WellFormed] using hinh₀.1
    have hsumOut₀ : ∀ j : Fin n, ∃ nd : UCircNode F n, Ψ₀.nodes[Ψ₀.outputs j]? = some nd ∧ nd.kind = .sum := by
      intro j; obtain ⟨nd, hnd, hk⟩ := hinh₀.2.2.2.2.2.2.1 j
      have hj : Ψ₀.outputs j < Ψ₀.nodes.length := by
        have hW := hWF₀; simp only [UArithCircuit.WellFormed, UArithGraph.WellFormed, Bool.and_eq_true,
          List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies] at hW
        simpa [UArithCircuit.toGraph] using hW.2 j
      refine ⟨Ψ₀.nodes[Ψ₀.outputs j]'hj, List.getElem?_eq_getElem hj, ?_⟩
      simp only [UArithCircuit.toGraph, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.some.injEq] at hnd
      exact (congrArg UGraphNode.kind hnd).trans hk
    obtain ⟨hgr₁, hprod₁, hΨ₁, _, _⟩ := normalizeProdWeights_spec Ψ₀ hWF₀ hsumOut₀; let Ψ := normalizeProdWeights Ψ₀
    have hinhΨ : InNormalHomogForm Ψ.toGraph r := by rw [hgr₁]; exact hinh₀
    let K := 2 * n + 3 * r + 3 * s₀ * r ^ 2 + 1
    have hΨ_len : Ψ.nodes.length < K := by
      have h1 : Ψ.nodes.length = Ψ₀.nodes.length := normalizeProdWeights_nodes_length Ψ₀
      have h3 : 3 * Φ.size * r ^ 2 ≤ 3 * s₀ * r ^ 2 := by nlinarith
      omega
    obtain ⟨hsafe, _, _, _, _, _, hslots_nz⟩ := uhBuildDegs_spec hn (by omega : n ≤ K) r hr
    set st := uhBuildDegs K r (uhInitState n); let G := univHomogGraph n s₀ r
    let y := gSumWeights G.nodes 0 (uhNodeWeight st Ψ r); let ΓΨ := G.assignSumEdges y
    have hΓΨ_gr : ΓΨ.toGraph = G := G.assignSumEdges_toGraph y
    have hG_len : ΓΨ.nodes.length = G.nodes.length := by simp [ΓΨ, UArithGraph.assignSumEdges]
    have hWFΨ := hinhΨ.1; simp only [UArithGraph.WellFormed, Bool.and_eq_true] at hWFΨ
    have hprod_unpack : ∀ (v : ℕ) (hv : v < Ψ.nodes.length), (Ψ.nodes[v]'hv).kind = .prod →
        ∃ u₁ u₂, (Ψ.nodes[v]'hv).edges = [(u₁, 1), (u₂, 1)] ∧ u₁ < v ∧ u₂ < v ∧
          Ψ.toGraph.syntacticDeg v = Ψ.toGraph.syntacticDeg u₁ + Ψ.toGraph.syntacticDeg u₂ := by
      intro v hv hk
      have hvG : v < Ψ.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
      have hpr := hinhΨ.2.2.2.2.1 (Ψ.toGraph.nodes[v]'hvG) (List.getElem_mem hvG) (by simp [UArithCircuit.toGraph, hk])
      have hloc := uGraphNodesValidFrom_take_elem Ψ.toGraph.nodes 0 v hWFΨ.1 hvG
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      cases he : (Ψ.nodes[v]'hv).edges with
      | nil => have := hpr.1; simp [UArithCircuit.toGraph, he] at this
      | cons e1 r1 =>
          rcases r1 with _ | ⟨e2, r2⟩
          · have := hpr.1; simp [UArithCircuit.toGraph, he] at this
          · rcases r2 with _ | ⟨_, _⟩
            · have hp1 := hprod₁ _ (List.getElem_mem hv) hk e1 (he ▸ List.mem_cons_self)
              have hp2 := hprod₁ _ (List.getElem_mem hv) hk e2 (he ▸ List.mem_cons_of_mem _ List.mem_cons_self)
              have he1_eq : e1 = (e1.1, 1) := Prod.ext rfl hp1; have he2_eq : e2 = (e2.1, 1) := Prod.ext rfl hp2
              have h1lt := hloc.2 e1.1 (by simp [UArithCircuit.toGraph, he])
              have h2lt := hloc.2 e2.1 (by simp [UArithCircuit.toGraph, he])
              have hdeg : Ψ.toGraph.syntacticDeg v = Ψ.toGraph.syntacticDeg e1.1 + Ψ.toGraph.syntacticDeg e2.1 := by
                have hch : (Ψ.toGraph.nodes[v]'hvG).children = [e1.1, e2.1] := by
                  simp [UArithCircuit.toGraph, he]
                rw [uGraphSyntacticDeg_step_prefix Ψ.toGraph v hvG,
                  uGraphSyntacticDegStep_prod _ _ (by simp [UArithCircuit.toGraph, hk]), hch]
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [uGraphSyntacticDeg_take Ψ.toGraph hvG h1lt, uGraphSyntacticDeg_take Ψ.toGraph hvG h2lt]
              exact ⟨e1.1, e2.1, by rw [← he1_eq, ← he2_eq], h1lt, h2lt, hdeg⟩
            · have := hpr.1; simp [UArithCircuit.toGraph, he] at this
    have hsum_child : ∀ (w : ℕ) (hw : w < Ψ.nodes.length), (Ψ.nodes[w]'hw).kind = .sum →
        Ψ.toGraph.syntacticDeg w ≤ r → ∀ p ∈ (Ψ.nodes[w]'hw).edges,
          (uhActive Ψ r p.1 = true → uhMapNode st Ψ p.1 ∈ st.prods (Ψ.toGraph.syntacticDeg w)) ∧
          (uhActive Ψ r p.1 = false → Ψ.toMvPolyWire p.1 = 0) := by
      intro w hw hwk hwdeg p hp
      have hwG : w < Ψ.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hw
      have hloc := uGraphNodesValidFrom_take_elem Ψ.toGraph.nodes 0 w hWFΨ.1 hwG
      simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
      have hpmem : p.1 ∈ (Ψ.toGraph.nodes[w]'hwG).children := by simp [UArithCircuit.toGraph]; exact ⟨p.2, hp⟩
      have hpr_lt : p.1 < Ψ.nodes.length := (hloc.2 p.1 hpmem).trans hw
      have hpr_ltG : p.1 < Ψ.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hpr_lt
      obtain ⟨ndp, hndp, hkp⟩ := hinhΨ.2.2.2.2.2.1 (Ψ.toGraph.nodes[w]'hwG) (List.getElem_mem hwG)
        (by simp [UArithCircuit.toGraph, hwk]) p.1 hpmem
      obtain ⟨d0, hd0⟩ := hinhΨ.2.2.1.1 (Ψ.toGraph.nodes[w]'hwG) (List.getElem_mem hwG)
        (by simp [UArithCircuit.toGraph, hwk])
      have hd0_eq := uGraphSyntacticDeg_sum_children_eq Ψ.toGraph hwG (by simp [UArithCircuit.toGraph, hwk])
        hloc.2 (List.ne_nil_of_mem hpmem) hd0
      have hp_deg : Ψ.toGraph.syntacticDeg p.1 = Ψ.toGraph.syntacticDeg w := by rw [hd0_eq]; exact hd0 p.1 hpmem
      have hpk_get : (Ψ.nodes[p.1]'hpr_lt).kind = ndp.kind := by
        simp only [UArithCircuit.toGraph, List.getElem?_map, List.getElem?_eq_getElem hpr_lt,
          Option.map_some, Option.some.injEq] at hndp
        exact congrArg UGraphNode.kind hndp
      constructor
      · intro ha; simp only [uhActive, List.getElem?_eq_getElem hpr_lt, Bool.and_eq_true, decide_eq_true_eq] at ha
        rcases hkp with hpr | ⟨i, hvi⟩
        · have hpk : (Ψ.nodes[p.1]'hpr_lt).kind = .prod := by rw [hpk_get, hpr]
          obtain ⟨e1, e2, hpe, _, _, hdeg_p⟩ := hprod_unpack p.1 hpr_lt hpk
          simp only [hpk, hpe, List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq] at ha
          have hnz := hslots_nz (Ψ.toGraph.syntacticDeg w) p.1 (Ψ.toGraph.syntacticDeg e1)
            (by omega) hwdeg (by omega) ha.2.1 (by omega)
          have hslot_mem :=
            (hsafe.slots_ok (Ψ.toGraph.syntacticDeg w) p.1 (Ψ.toGraph.syntacticDeg e1) hnz).2.2.2.2.2.2.2.1
          simpa [uhMapNode, List.getElem?_eq_getElem hpr_lt, hpk, hpe, hp_deg] using hslot_mem
        · have hpk : (Ψ.nodes[p.1]'hpr_lt).kind = .var i := by rw [hpk_get, hvi]
          have hd1 : Ψ.toGraph.syntacticDeg p.1 = 1 := by
            rw [uGraphSyntacticDeg_step_prefix Ψ.toGraph p.1 hpr_ltG]
            simp [UArithCircuit.toGraph, UGraphNode.syntacticDegStep, hpk]
          rw [← hp_deg, hd1, hsafe.prods_one]; simp [uhMapNode, List.getElem?_eq_getElem hpr_lt, hpk, i.isLt]
      · intro ha; rcases hkp with hpr | ⟨i, hvi⟩
        · have hpk : (Ψ.nodes[p.1]'hpr_lt).kind = .prod := by rw [hpk_get, hpr]
          by_cases hz : Ψ.toGraph.syntacticDeg p.1 = 0
          · exact UArithCircuit.toMvPolyWire_eq_zero_of_syntacticDeg_zero Ψ hinhΨ p.1 hpr_lt hz
          · have hpos : 1 ≤ Ψ.toGraph.syntacticDeg p.1 := by omega
            have hle : Ψ.toGraph.syntacticDeg p.1 ≤ r := by omega
            obtain ⟨e1, e2, hpe, h1lt, h2lt, _⟩ := hprod_unpack p.1 hpr_lt hpk
            simp only [uhActive, List.getElem?_eq_getElem hpr_lt, hpos, hle, hpk, hpe,
              List.getD_cons_zero, List.getD_cons_succ, true_and, decide_true, Bool.true_and,
              decide_eq_false_iff_not, not_and, not_le] at ha
            have hzero12 : Ψ.toGraph.syntacticDeg e1 = 0 ∨ Ψ.toGraph.syntacticDeg e2 = 0 := by
              by_cases h1 : 1 ≤ Ψ.toGraph.syntacticDeg e1
              · exact Or.inr (by have := ha h1; omega)
              · exact Or.inl (by omega)
            rw [uCircEvalWires_step_prefix Ψ p.1 hpr_lt, uCircEvalStep_prod _ _ _ _ hpk, hpe]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              uCircEvalWires_take Ψ hpr_lt h1lt, uCircEvalWires_take Ψ hpr_lt h2lt]
            rcases hzero12 with h0 | h0
            · rw [UArithCircuit.toMvPolyWire_eq_zero_of_syntacticDeg_zero Ψ hinhΨ e1
                (h1lt.trans hpr_lt) h0, mul_zero, zero_mul]
            · rw [UArithCircuit.toMvPolyWire_eq_zero_of_syntacticDeg_zero Ψ hinhΨ e2
                (h2lt.trans hpr_lt) h0, mul_zero, mul_zero]
        · have hpk : (Ψ.nodes[p.1]'hpr_lt).kind = .var i := by rw [hpk_get, hvi]
          have hd1 : Ψ.toGraph.syntacticDeg p.1 = 1 := by
            rw [uGraphSyntacticDeg_step_prefix Ψ.toGraph p.1 hpr_ltG]
            simp [UArithCircuit.toGraph, UGraphNode.syntacticDegStep, hpk]
          simp [uhActive, List.getElem?_eq_getElem hpr_lt, hpk, hd1, hr] at ha
    have hnw_triad : ∀ (v : ℕ) (hv : v < Ψ.nodes.length) (hv_act : uhActive Ψ r v = true)
        (hpk : (Ψ.nodes[v]'hv).kind = .prod),
        let d := Ψ.toGraph.syntacticDeg v; let u₁ := ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1
        let u₂ := ((Ψ.nodes[v]'hv).edges.getD 1 (0, 0)).1; let j := Ψ.toGraph.syntacticDeg u₁
        let s := st.slots d v j
        u₁ < v ∧ u₂ < v ∧ (Ψ.nodes[v]'hv).edges = [(u₁, 1), (u₂, 1)] ∧
        2 ≤ d ∧ d ≤ r ∧ 1 ≤ j ∧ j < d ∧ 1 ≤ Ψ.toGraph.syntacticDeg u₂ ∧
        s ≠ 0 ∧ n + 2 ≤ s ∧ s < st.nodes.length ∧
        (∀ c, uhNodeWeight st Ψ r (s - 2) c = uhWeightEdges st Ψ r (Ψ.nodes[u₁]'(by
          obtain ⟨w₁, _, hed, hlt1, _, _⟩ := hprod_unpack v hv hpk; simp [u₁, hed]; omega)).edges c) ∧
        (∀ c, uhNodeWeight st Ψ r (s - 1) c = uhWeightEdges st Ψ r (Ψ.nodes[u₂]'(by
          obtain ⟨_, w₂, hed, _, hlt2, _⟩ := hprod_unpack v hv hpk; simp [u₂, hed]; omega)).edges c) := by
      intro v hv hv_act hpk; obtain ⟨u₁, u₂, hed, h1lt, h2lt, hdeg⟩ := hprod_unpack v hv hpk
      have hact' := hv_act
      simp only [uhActive, List.getElem?_eq_getElem hv, hpk, hed, List.getD_cons_zero,
        List.getD_cons_succ, Bool.and_eq_true, decide_eq_true_eq] at hact'
      have hu1_eq : ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1 = u₁ := by simp [hed]
      have hu2_eq : ((Ψ.nodes[v]'hv).edges.getD 1 (0, 0)).1 = u₂ := by simp [hed]
      have hd2 : 2 ≤ Ψ.toGraph.syntacticDeg v := by omega
      have hj1 : 1 ≤ Ψ.toGraph.syntacticDeg u₁ := hact'.2.1; have hj2 : 1 ≤ Ψ.toGraph.syntacticDeg u₂ := hact'.2.2
      have hjd : Ψ.toGraph.syntacticDeg u₁ < Ψ.toGraph.syntacticDeg v := by omega
      have hnz := hslots_nz (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg u₁)
        hd2 hact'.1.2 (by omega) hj1 hjd
      have hsok := hsafe.slots_ok _ _ _ hnz; have hs2_lt := hsok.2.2.2.2.2.2.1
      have hfind : ∀ sv, (sv = st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg u₁) - 2 ∨
          sv = st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg u₁) - 1) →
          (List.range Ψ.nodes.length).find? (fun v' => uhActive Ψ r v' && match Ψ.nodes[v']? with
            | some nd => decide (nd.kind = .prod) &&
                let s' := st.slots (Ψ.toGraph.syntacticDeg v') v' (Ψ.toGraph.syntacticDeg (nd.edges.getD 0 (0, 0)).1)
                decide (s' - 2 = sv ∨ s' - 1 = sv)
            | none => false) = some v := by
        intro sv hsv; refine list_find?_eq_some_of_unique _ _ v (List.mem_range.mpr hv) ?_ ?_
        · simp only [hv_act, Bool.true_and, List.getElem?_eq_getElem hv, hpk, decide_true, hu1_eq,
            decide_eq_true_eq]
          rcases hsv with rfl | rfl <;> simp
        · intro v' hv' hP'; rw [List.mem_range] at hv'
          simp only [Bool.and_eq_true, List.getElem?_eq_getElem hv', decide_eq_true_eq] at hP'
          rcases hP' with ⟨ha', hkp', hdisj'⟩; obtain ⟨u₁', _, hed', _, _, hdeg'⟩ := hprod_unpack v' hv' hkp'
          have ha'' := ha'
          simp only [uhActive, List.getElem?_eq_getElem hv', hkp', hed', List.getD_cons_zero,
            List.getD_cons_succ, Bool.and_eq_true, decide_eq_true_eq] at ha''
          have hnz' := hslots_nz (Ψ.toGraph.syntacticDeg v') v' (Ψ.toGraph.syntacticDeg u₁')
            (by omega) ha''.1.2 (by omega) ha''.2.1 (by omega)
          by_contra hne
          have hdisj := hsafe.slots_disj _ _ _ _ _ _ hnz' hnz fun h => hne (congrArg Prod.fst (congrArg Prod.snd h))
          have h2s' := (hsafe.slots_ok _ _ _ hnz').2.2.2.2.2.1; have h2s := hsok.2.2.2.2.2.1
          simp only [hed', List.getD_cons_zero] at hdisj'
          rcases hsv with rfl | rfl <;> rcases hdisj' with h' | h' <;> omega
      dsimp only
      refine ⟨by rw [hu1_eq]; exact h1lt, by rw [hu2_eq]; exact h2lt,
        by rw [hu1_eq, hu2_eq]; exact hed, hd2, hact'.1.2, by rw [hu1_eq]; exact hj1,
        by rw [hu1_eq]; exact hjd, by rw [hu2_eq]; exact hj2, by rw [hu1_eq]; exact hnz,
        by rw [hu1_eq]; exact hsok.2.2.2.2.2.1, by rw [hu1_eq]; exact hs2_lt,
        fun c => ?_, fun c => ?_⟩
      · dsimp only [uhNodeWeight]
        have hno : ¬ (st.nodes.length ≤
            st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg u₁) - 2 ∧
            st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg u₁) - 2 <
              st.nodes.length + n) := by omega
        simp only [hno, ↓reduceDIte, hu1_eq]; rw [hfind _ (Or.inl rfl)]
        simp only [List.getElem?_eq_getElem hv, ↓reduceIte, hu1_eq, List.getElem?_eq_getElem (h1lt.trans hv)]
      · dsimp only [uhNodeWeight]
        have hno : ¬ (st.nodes.length ≤
            st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg u₁) - 1 ∧
            st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg u₁) - 1 <
              st.nodes.length + n) := by omega
        simp only [hno, ↓reduceDIte, hu1_eq]; rw [hfind _ (Or.inr rfl)]
        simp only [List.getElem?_eq_getElem hv, hu1_eq, show ¬ (st.slots (Ψ.toGraph.syntacticDeg v) v
            (Ψ.toGraph.syntacticDeg u₁) - 2 =
            st.slots (Ψ.toGraph.syntacticDeg v) v (Ψ.toGraph.syntacticDeg u₁) - 1) by omega,
          ↓reduceIte, hu2_eq, List.getElem?_eq_getElem (h2lt.trans hv)]
    have hnw_out : ∀ i : Fin n, ∀ hi : Ψ.outputs i < Ψ.nodes.length, ∀ c,
        uhNodeWeight st Ψ r (st.nodes.length + i.val) c =
          uhWeightEdges st Ψ r (Ψ.nodes[Ψ.outputs i]'hi).edges c := fun i hi c => by
      dsimp only [uhNodeWeight]
      have hok : st.nodes.length ≤ st.nodes.length + i.val ∧
          st.nodes.length + i.val < st.nodes.length + n := ⟨Nat.le_add_right _ _, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hok)]; simp [List.getElem?_eq_getElem hi]
    have hevalSum : ∀ (w sv : ℕ) (hw : w < Ψ.nodes.length) (hsv : sv < G.nodes.length),
        (Ψ.nodes[w]'hw).kind = .sum → 1 ≤ Ψ.toGraph.syntacticDeg w → Ψ.toGraph.syntacticDeg w ≤ r →
        G.nodes[sv]? = some ⟨.sum, st.prods (Ψ.toGraph.syntacticDeg w)⟩ →
        (∀ c ∈ st.prods (Ψ.toGraph.syntacticDeg w), c < sv) →
        (∀ c, uhNodeWeight st Ψ r sv c = uhWeightEdges st Ψ r (Ψ.nodes[w]'hw).edges c) →
        (∀ p ∈ (Ψ.nodes[w]'hw).edges, uhActive Ψ r p.1 = true →
          ΓΨ.toMvPolyWire (uhMapNode st Ψ p.1) = Ψ.toMvPolyWire p.1) →
        ΓΨ.toMvPolyWire sv = Ψ.toMvPolyWire w := by
      intro w sv hw hsv hwk hw1 hwle hGsv hlt_sv hnw hsim_ch
      have hsvΓ : sv < ΓΨ.nodes.length := by omega
      have hGsv' : G.nodes[sv]'hsv = ⟨.sum, st.prods (Ψ.toGraph.syntacticDeg w)⟩ := by
        rw [List.getElem?_eq_getElem hsv] at hGsv; exact Option.some.inj hGsv
      have hΓsv_k : (ΓΨ.nodes[sv]'hsvΓ).kind = .sum := by simp [ΓΨ, UArithGraph.assignSumEdges, hGsv']
      have hΓsv_e : (ΓΨ.nodes[sv]'hsvΓ).edges =
          (st.prods (Ψ.toGraph.syntacticDeg w)).map fun c => (c, uhNodeWeight st Ψ r sv c) := by
        simpa [ΓΨ, hGsv'] using assignSumEdges_gSumWeights_wire G (uhNodeWeight st Ψ r) sv hsv
      have hnod_p : (st.prods (Ψ.toGraph.syntacticDeg w)).Nodup := by
        rcases Nat.lt_or_eq_of_le hwle with hlt | heq
        · exact (hsafe.prods_prev _ hw1 hlt).2.1
        · rw [heq]; exact hsafe.prods_cur.1
      rw [uCircEvalWires_step_prefix ΓΨ sv hsvΓ, uCircEvalStep_sum _ _ _ _ hΓsv_k, hΓsv_e, List.map_map,
        uCircEvalWires_step_prefix Ψ w hw, uCircEvalStep_sum _ _ _ _ hwk]
      dsimp only [Function.comp_def]
      have hΨ_filt : (((Ψ.nodes[w]'hw).edges.filter fun p => uhActive Ψ r p.1).map fun p =>
          MvPolynomial.C p.2 * Ψ.toMvPolyWire p.1).sum =
          ((Ψ.nodes[w]'hw).edges.map fun p => MvPolynomial.C p.2 * Ψ.toMvPolyWire p.1).sum :=
        list_sum_filter_inactive _ _ _ fun p hp ha => (hsum_child w hw hwk hwle p hp).2 ha
      have hΨ_eq : ((Ψ.nodes[w]'hw).edges.map fun p => MvPolynomial.C p.2 *
          ((Ψ.nodes.take w).foldl (fun vals (nd : UCircNode F n) =>
            vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals]) []).getD p.1 0).sum =
          ((Ψ.nodes[w]'hw).edges.map fun p => MvPolynomial.C p.2 * Ψ.toMvPolyWire p.1).sum := by
        congr 1; refine List.map_congr_left fun p hp => ?_
        have hloc := uGraphNodesValidFrom_take_elem Ψ.toGraph.nodes 0 w hWFΨ.1
          (by simpa [UArithCircuit.toGraph] using hw)
        simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc
        have hplt := hloc.2 p.1 (by simp [UArithCircuit.toGraph]; exact ⟨p.2, hp⟩); rw [uCircEvalWires_take Ψ hw hplt]
      have hΓ_eq : ((st.prods (Ψ.toGraph.syntacticDeg w)).map (fun x =>
          MvPolynomial.C (uhNodeWeight st Ψ r sv x) * ((ΓΨ.nodes.take sv).foldl
            (fun vals (nd : UCircNode F n) => vals ++ [nd.evalStep MvPolynomial.C MvPolynomial.X vals])
            []).getD x 0)).sum =
          ((st.prods (Ψ.toGraph.syntacticDeg w)).map fun c =>
            MvPolynomial.C (uhWeightEdges st Ψ r (Ψ.nodes[w]'hw).edges c) * ΓΨ.toMvPolyWire c).sum := by
        congr 1; refine List.map_congr_left fun c hc => ?_
        rw [hnw c, uCircEvalWires_take ΓΨ hsvΓ (hlt_sv c hc)]
      have hact_eq : (((Ψ.nodes[w]'hw).edges.filter fun p => uhActive Ψ r p.1).map fun p =>
          MvPolynomial.C p.2 * ΓΨ.toMvPolyWire (uhMapNode st Ψ p.1)).sum =
          (((Ψ.nodes[w]'hw).edges.filter fun p => uhActive Ψ r p.1).map fun p =>
            MvPolynomial.C p.2 * Ψ.toMvPolyWire p.1).sum := by
        congr 1; refine List.map_congr_left fun p hp => ?_
        rw [List.mem_filter] at hp; rw [hsim_ch p hp.1 hp.2]
      rw [hΨ_eq, ← hΨ_filt, ← hact_eq, hΓ_eq]
      exact list_sum_fiberwise _ hnod_p _ (uhActive Ψ r) (uhMapNode st Ψ) ΓΨ.toMvPolyWire
        fun p hp ha => (hsum_child w hw hwk hwle p hp).1 ha
    have hsim_wire : ∀ v < Ψ.nodes.length, uhActive Ψ r v = true →
        ΓΨ.toMvPolyWire (uhMapNode st Ψ v) = Ψ.toMvPolyWire v := by
      intro v; induction v using Nat.strong_induction_on with
      | h v ih =>
          intro hv ha; have hvG : v < Ψ.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hv
          have ha' := ha; simp only [uhActive, List.getElem?_eq_getElem hv, Bool.and_eq_true, decide_eq_true_eq] at ha'
          cases hk : (Ψ.nodes[v]'hv).kind with
          | constOne => exact absurd hk (by
              simpa [UArithCircuit.toGraph] using hinhΨ.2.2.2.1 (Ψ.toGraph.nodes[v]'hvG) (List.getElem_mem hvG))
          | sum => simp [hk] at ha'
          | var i =>
              have hGn : G.nodes.length = st.nodes.length + n := by
                rw [show G.nodes = st.nodes ++ uhOutNodes n r st from rfl, List.length_append]; simp [uhOutNodes]
              have hi_g : i.val < G.nodes.length := by have := hsafe.nodes_ge; omega
              have hiG : i.val < ΓΨ.nodes.length := by rw [hG_len]; exact hi_g
              have hGi : G.nodes[i.val]? = some ⟨.var i, []⟩ := by
                rw [show G.nodes = st.nodes ++ uhOutNodes n r st from rfl,
                  List.getElem?_append_left (by have := hsafe.nodes_ge; omega)]
                exact hsafe.vars_init i
              have hGi' : G.nodes[i.val]'hi_g = ⟨.var i, []⟩ := Option.some.inj <| by
                rw [← List.getElem?_eq_getElem hi_g]; exact hGi
              have hΓi : ΓΨ.nodes[i.val]'hiG = ⟨.var i, []⟩ := by
                have hw := assignSumEdges_gSumWeights_wire G (uhNodeWeight st Ψ r) i.val hi_g
                rcases hndΓ : ΓΨ.nodes[i.val]'hiG with ⟨knd, eds⟩
                have hknd : knd = .var i := by
                  have hk' := congrArg UCircNode.kind hndΓ
                  simpa [ΓΨ, UArithGraph.assignSumEdges, hGi'] using hk'.symm
                have heds : eds = [] := by rw [hndΓ] at hw; simpa [hGi'] using hw
                simp [hknd, heds]
              simp only [uhMapNode, List.getElem?_eq_getElem hv, hk]
              rw [uCircEvalWires_step_prefix ΓΨ i.val hiG, uCircEvalWires_step_prefix Ψ v hv, hΓi]
              simp [UCircNode.evalStep, hk]
          | prod =>
              obtain ⟨h1lt, h2lt, _, _, hdr, hj1, _, hj2, hnz, _, hs_lt, hw1, hw2⟩ := hnw_triad v hv ha hk
              obtain ⟨w₁, w₂, hed_w, h1w, h2w, _⟩ := hprod_unpack v hv hk
              have hw1_eq : ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1 = w₁ := by simp [hed_w]
              have hw2_eq : ((Ψ.nodes[v]'hv).edges.getD 1 (0, 0)).1 = w₂ := by simp [hed_w]
              have hsok := hsafe.slots_ok _ _ _ hnz
              have hu1_lt : ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1 < Ψ.nodes.length := h1lt.trans hv
              have hu2_lt : ((Ψ.nodes[v]'hv).edges.getD 1 (0, 0)).1 < Ψ.nodes.length := h2lt.trans hv
              have hu1_k : (Ψ.nodes[((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1]'hu1_lt).kind = .sum := by
                have hvG' := hinhΨ.2.2.2.2.1 (Ψ.toGraph.nodes[v]'hvG) (List.getElem_mem hvG)
                  (by simp [UArithCircuit.toGraph, hk])
                obtain ⟨nd1, hnd1, hk1⟩ := hvG'.2 w₁ (by simp [UArithCircuit.toGraph, hed_w]); rw [← hw1_eq] at hnd1
                simp only [UArithCircuit.toGraph, List.getElem?_map, List.getElem?_eq_getElem hu1_lt,
                  Option.map_some, Option.some.injEq] at hnd1
                exact (congrArg UGraphNode.kind hnd1).trans hk1
              have hu2_k : (Ψ.nodes[((Ψ.nodes[v]'hv).edges.getD 1 (0, 0)).1]'hu2_lt).kind = .sum := by
                have hvG' := hinhΨ.2.2.2.2.1 (Ψ.toGraph.nodes[v]'hvG) (List.getElem_mem hvG)
                  (by simp [UArithCircuit.toGraph, hk])
                obtain ⟨nd2, hnd2, hk2⟩ := hvG'.2 w₂ (by simp [UArithCircuit.toGraph, hed_w]); rw [← hw2_eq] at hnd2
                simp only [UArithCircuit.toGraph, List.getElem?_map, List.getElem?_eq_getElem hu2_lt,
                  Option.map_some, Option.some.injEq] at hnd2
                exact (congrArg UGraphNode.kind hnd2).trans hk2
              have hdj : Ψ.toGraph.syntacticDeg v - Ψ.toGraph.syntacticDeg
                  ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1 =
                  Ψ.toGraph.syntacticDeg ((Ψ.nodes[v]'hv).edges.getD 1 (0, 0)).1 := by
                rw [hw1_eq, hw2_eq]; omega
              have hG_s2 : G.nodes[st.slots (Ψ.toGraph.syntacticDeg v) v
                  (Ψ.toGraph.syntacticDeg ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1) - 2]? =
                  some ⟨.sum, st.prods (Ψ.toGraph.syntacticDeg ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1)⟩ := by
                rw [show G.nodes = st.nodes ++ uhOutNodes n r st from rfl, List.getElem?_append_left (by omega)]
                exact hsok.2.2.2.2.2.2.2.2.2.1
              have hG_s1 : G.nodes[st.slots (Ψ.toGraph.syntacticDeg v) v
                  (Ψ.toGraph.syntacticDeg ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1) - 1]? =
                  some ⟨.sum, st.prods (Ψ.toGraph.syntacticDeg ((Ψ.nodes[v]'hv).edges.getD 1 (0, 0)).1)⟩ := by
                rw [show G.nodes = st.nodes ++ uhOutNodes n r st from rfl, List.getElem?_append_left (by omega), ← hdj]
                exact hsok.2.2.2.2.2.2.2.2.2.2.1
              have hG_nodes_eq : G.nodes = st.nodes ++ uhOutNodes n r st := rfl
              have hsim1 : ΓΨ.toMvPolyWire _ = Ψ.toMvPolyWire ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1 :=
                hevalSum _ _ hu1_lt (by rw [hG_nodes_eq, List.length_append]; omega) hu1_k hj1 (by omega) hG_s2
                  hsok.2.2.2.2.2.2.2.2.2.2.2.1 hw1 fun p hp ha_p => by
                    have hloc1 := uGraphNodesValidFrom_take_elem Ψ.toGraph.nodes 0 _ hWFΨ.1
                      (by simpa [UArithCircuit.toGraph] using hu1_lt)
                    simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true,
                      decide_eq_true_eq] at hloc1
                    have hplt := hloc1.2 p.1 (by simp [UArithCircuit.toGraph]; exact ⟨p.2, hp⟩)
                    exact ih p.1 (hplt.trans h1lt) ((hplt.trans h1lt).trans hv) ha_p
              have hsim2 : ΓΨ.toMvPolyWire _ = Ψ.toMvPolyWire ((Ψ.nodes[v]'hv).edges.getD 1 (0, 0)).1 :=
                hevalSum _ _ hu2_lt (by rw [hG_nodes_eq, List.length_append]; omega) hu2_k hj2 (by omega) hG_s1
                  (fun c hc => by rw [← hdj] at hc; exact hsok.2.2.2.2.2.2.2.2.2.2.2.2.1 c hc)
                  hw2 fun p hp ha_p => by
                    have hloc2 := uGraphNodesValidFrom_take_elem Ψ.toGraph.nodes 0 _ hWFΨ.1
                      (by simpa [UArithCircuit.toGraph] using hu2_lt)
                    simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true,
                      decide_eq_true_eq] at hloc2
                    have hplt := hloc2.2 p.1 (by simp [UArithCircuit.toGraph]; exact ⟨p.2, hp⟩)
                    exact ih p.1 (hplt.trans h2lt) ((hplt.trans h2lt).trans hv) ha_p
              let s := st.slots (Ψ.toGraph.syntacticDeg v) v
                (Ψ.toGraph.syntacticDeg ((Ψ.nodes[v]'hv).edges.getD 0 (0, 0)).1)
              have hsG : s < G.nodes.length := by
                rw [show G.nodes = st.nodes ++ uhOutNodes n r st from rfl, List.length_append]; omega
              have hsΓ : s < ΓΨ.nodes.length := by rw [hG_len]; exact hsG
              have hGs : G.nodes[s]'hsG = ⟨.prod, [s - 2, s - 1]⟩ := Option.some.inj <| by
                rw [← List.getElem?_eq_getElem hsG, show G.nodes = st.nodes ++ uhOutNodes n r st from rfl,
                  List.getElem?_append_left hs_lt]
                exact hsok.2.2.2.2.2.2.2.2.1
              have hΓs : ΓΨ.nodes[s]'hsΓ = ⟨.prod, [(s - 2, 1), (s - 1, 1)]⟩ := by
                have hw := assignSumEdges_gSumWeights_wire G (uhNodeWeight st Ψ r) s hsG
                rcases hndΓ : ΓΨ.nodes[s]'hsΓ with ⟨knd, eds⟩
                have hknd : knd = .prod := by
                  have hk' := congrArg UCircNode.kind hndΓ; simpa [ΓΨ, UArithGraph.assignSumEdges, hGs] using hk'.symm
                have heds : eds = [(s - 2, 1), (s - 1, 1)] := by rw [hndΓ] at hw; simpa [hGs] using hw
                simp [hknd, heds]
              simp only [uhMapNode, List.getElem?_eq_getElem hv, hk]; change ΓΨ.toMvPolyWire s = Ψ.toMvPolyWire v
              have hsim1' : ΓΨ.toMvPolyWire (s - 2) = Ψ.toMvPolyWire w₁ := by rw [← hw1_eq]; exact hsim1
              have hsim2' : ΓΨ.toMvPolyWire (s - 1) = Ψ.toMvPolyWire w₂ := by rw [← hw2_eq]; exact hsim2
              rw [uCircEvalWires_step_prefix ΓΨ s hsΓ, uCircEvalStep_prod _ _ _ _ (by simp [hΓs]),
                hΓs, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
                List.prod_nil, mul_one, map_one, one_mul, one_mul,
                uCircEvalWires_take ΓΨ hsΓ (by omega), uCircEvalWires_take ΓΨ hsΓ (by omega),
                hsim1', hsim2', uCircEvalWires_step_prefix Ψ v hv, uCircEvalStep_prod _ _ _ _ hk, hed_w]
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_one, one_mul]
              rw [uCircEvalWires_take Ψ hv h1w, uCircEvalWires_take Ψ hv h2w]
    have hΓΨ_vec : ΓΨ.toMvPolyVec = Φ.toMvPolyVec := by
      funext i
      have hi_lt : Ψ.outputs i < Ψ.nodes.length := decide_eq_true_eq.mp (by
        simpa [UArithCircuit.toGraph] using (List.all_eq_true.mp hWFΨ.2) i (List.mem_finRange i))
      have hiG : Ψ.outputs i < Ψ.toGraph.nodes.length := by simpa [UArithCircuit.toGraph] using hi_lt
      obtain ⟨nd_o, hnd_o, hk_o⟩ := hinhΨ.2.2.2.2.2.2.1 i
      have hko' : (Ψ.nodes[Ψ.outputs i]'hi_lt).kind = .sum := by
        simp only [UArithCircuit.toGraph, List.getElem?_map, List.getElem?_eq_getElem hi_lt,
          Option.map_some, Option.some.injEq] at hnd_o
        exact (congrArg UGraphNode.kind hnd_o).trans hk_o
      have hdeg_o : Ψ.toGraph.syntacticDeg (Ψ.outputs i) = r := hinhΨ.2.2.1.2 i
      have hsv_lt : st.nodes.length + i.val < G.nodes.length := by
        rw [show G.nodes = st.nodes ++ uhOutNodes n r st from rfl, List.length_append,
          show (uhOutNodes n r st).length = n from List.length_replicate]; omega
      have hGsv : G.nodes[st.nodes.length + i.val]? = some ⟨.sum, st.prods r⟩ := by
        rw [show G.nodes = st.nodes ++ uhOutNodes n r st from rfl, List.getElem?_append_right (Nat.le_add_right _ _)]
        simp [uhOutNodes, i.isLt]
      have hsim_o := hevalSum (Ψ.outputs i) (st.nodes.length + i.val) hi_lt hsv_lt hko'
        (by rw [hdeg_o]; exact hr) (by rw [hdeg_o]) (by rw [hdeg_o]; exact hGsv)
        (fun c hc => by rw [hdeg_o] at hc; exact Nat.lt_of_lt_of_le (hsafe.prods_cur.2 c hc).1 (by omega))
        (hnw_out i hi_lt) fun p hp ha_p => by
          have hloc_o := uGraphNodesValidFrom_take_elem Ψ.toGraph.nodes 0 _ hWFΨ.1 hiG
          simp only [UGraphNode.valid, Nat.zero_add, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hloc_o
          have hplt := hloc_o.2 p.1 (by simp [UArithCircuit.toGraph]; exact ⟨p.2, hp⟩)
          exact hsim_wire p.1 (hplt.trans hi_lt) ha_p
      change ΓΨ.toMvPolyWire (G.outputs i) = Φ.toMvPolyVec i
      rw [show G.outputs i = st.nodes.length + i.val from rfl, hsim_o]; exact (hΨ₁ i).trans (hΨ₀ i)
    let yFin : Fin G.sumEdges → F := fun k => y k.val
    refine ⟨yFin, ?_⟩; rw [gammaGraph_evalAt hn r G yFin]
    have hcong : G.assignSumEdges (fun idx => if h : idx < G.sumEdges then yFin ⟨idx, h⟩ else 0) = ΓΨ :=
      UArithGraph.assignSumEdges_congr_lt G _ _ fun k hk => by simp [yFin, hk]
    rw [hcong, coeffIsoVec_eq_coeffIsoTuple, hΓΨ_vec]
  · obtain ⟨Φ, hΦg, hΦv⟩ := (gammaGraph_mem_image_iff (F := F) hn (univHomogGraph n s₀ r)
        hinh.1 hinh.2.2.1 hinh.2.2.2.2.2.2.1 hg).mp hm
    exact ⟨Φ, hΦg, hΦv⟩

end UnivHomogGraphProp28And33

end PNP.Raz10UniversalCircuitParametrization
