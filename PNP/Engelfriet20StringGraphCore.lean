/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20MSOFormulaCore

/-!
# Constructive Isomorphism Formula and Example 2.1 String Graphs (`Engelfriet20StringGraphCore`)

Self-contained zero-Mathlib formalization of Section 2 (`isoFormula`) and Example 2.1 of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **Constructive Isomorphism Formula (`isoFormula`):**
   - Exact MSO definability of finite graph isomorphism classes (`evalClosed_isoFormula_iff`).
2. **Example 2.1 — String Graphs (`stringFormula`):**
   - First/last/successor/predecessor/exclusivity formulas and full characterization of finite
     string graphs (`evalClosed_stringFormula_iff`, `evalClosed_stringFormula_edGr_iff`).
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

/-! ## Section 1: Constructive Graph Isomorphism Formula (`isoFormula`) -/

/-- Bind `n` existential node variables `0, 1, ..., n - 1` around `body`. -/
def bindExNodes {Sigma Gamma : Type} : Nat -> MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma
  | 0, body => body
  | k + 1, body => .exNode k (bindExNodes k body)

private theorem eval_bindExNodes {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    (body : MSOFormula Sigma Gamma) :
    forall (k : Nat) (rho : Valuation g),
      eval g rho (bindExNodes k body) <->
        exists f : Fin k -> g.V,
          eval g { rho with fn := fun z => if h : z < k then f ⟨z, h⟩ else rho.fn z } body
  | 0, rho => by
      simp only [bindExNodes]
      constructor
      · intro h
        refine Exists.intro (fun i => nomatch i) ?_
        refine (eval_congr_free body ?_ (fun _ _ _ => Iff.rfl)).mp h
        intro z _; simp
      · rintro ⟨_, h⟩
        refine (eval_congr_free body ?_ (fun _ _ _ => Iff.rfl)).mp h
        intro z _; simp
  | k + 1, rho => by
      simp only [bindExNodes, eval]
      constructor
      · rintro ⟨u, hu⟩
        rcases (eval_bindExNodes body k (rho.updN k u)).mp hu with ⟨f, hf⟩
        refine Exists.intro (fun i => if h : i.val < k then f ⟨i.val, h⟩ else u) ?_
        have heqFn : forall z,
            (if h : z < k then f ⟨z, h⟩ else (rho.updN k u).fn z) =
            (if h : z < k + 1 then (if h' : z < k then f ⟨z, h'⟩ else u) else rho.fn z) := by
          intro z
          simp only [Valuation.updN]
          by_cases hzk : z < k
          · have hzk1 : z < k + 1 := Nat.lt_succ_of_lt hzk
            simp only [hzk, hzk1, dite_true]
          · by_cases hzeq : z = k
            · subst hzeq
              have hlt : z < z + 1 := Nat.lt_succ_self z
              simp only [hzk, hlt, dite_false, dite_true, ite_true]
            · have hnk1 : Not (z < k + 1) := Nat.not_lt_of_le (Nat.succ_le_of_lt
                (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hzk) (Ne.symm hzeq)))
              simp only [hzk, hnk1, dite_false, hzeq, ite_false]
        have hfg := eval_congr_free body (g := g)
          (rho1 := { rho with fn := fun z => if h : z < k then f ⟨z, h⟩ else (rho.updN k u).fn z,
                              fs := (rho.updN k u).fs })
          (rho2 := { rho with fn := fun z =>
              if h : z < k + 1 then (if h' : z < k then f ⟨z, h'⟩ else u) else rho.fn z })
          (fun z _ => heqFn z) (fun _ _ _ => Iff.rfl)
        exact hfg.mp hf
      · rintro ⟨f, hf⟩
        refine Exists.intro (f ⟨k, Nat.lt_succ_self k⟩) ?_
        refine (eval_bindExNodes body k (rho.updN k (f ⟨k, Nat.lt_succ_self k⟩))).mpr ?_
        refine Exists.intro (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ?_
        have heqFn : forall z,
            (if h : z < k + 1 then f ⟨z, h⟩ else rho.fn z) =
            (if h : z < k then f ⟨z, Nat.lt_succ_of_lt h⟩ else (rho.updN k (f ⟨k, Nat.lt_succ_self k⟩)).fn z) := by
          intro z
          simp only [Valuation.updN]
          by_cases hzk : z < k
          · have hzk1 : z < k + 1 := Nat.lt_succ_of_lt hzk
            simp only [hzk1, hzk, dite_true]
          · by_cases hzeq : z = k
            · subst hzeq
              have hlt : z < z + 1 := Nat.lt_succ_self z
              simp only [hlt, hzk, dite_false, dite_true, ite_true]
            · have hnk1 : Not (z < k + 1) := Nat.not_lt_of_le (Nat.succ_le_of_lt
                (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hzk) (Ne.symm hzeq)))
              simp only [hnk1, hzk, dite_false, hzeq, ite_false]
        have hfg := eval_congr_free body (g := g)
          (rho1 := { rho with fn := fun z => if h : z < k + 1 then f ⟨z, h⟩ else rho.fn z })
          (rho2 := { rho with
              fn := fun z => if h : z < k then f ⟨z, Nat.lt_succ_of_lt h⟩ else
                (rho.updN k (f ⟨k, Nat.lt_succ_self k⟩)).fn z,
              fs := (rho.updN k (f ⟨k, Nat.lt_succ_self k⟩)).fs })
          (fun z _ => heqFn z) (fun _ _ _ => Iff.rfl)
        exact hfg.mp hf

/-- Constructive closed MSO formula characterizing the isomorphism class of `g`. -/
noncomputable def isoFormula {Sigma Gamma : Type} [FinAlpha Gamma]
    (g : FinGraph Sigma Gamma) : MSOFormula Sigma Gamma :=
  let vs := g.finV.elems
  let n := vs.length
  let pairs := (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i, j)))
  let distinctBody := bigAnd pairs (fun (i, j) =>
    if i = j then msoTrue else .neg (eqNode i.val j.val))
  let surjBody := allNode n (bigOr (List.finRange n) (fun i => eqNode n i.val))
  let labelBody := bigAnd (List.finRange n) (fun i =>
    .lab (g.label (vs[i.val]'i.isLt)) i.val)
  let edgeTriples := pairs.flatMap (fun (i, j) =>
    (FinAlpha.univ : List Gamma).map (fun c => (i, j, c)))
  let edgeBody := bigAnd edgeTriples (fun (i, j, c) =>
    open Classical in
    if g.edge (vs[i.val]'i.isLt) c (vs[j.val]'j.isLt)
    then .edge c i.val j.val
    else .neg (.edge c i.val j.val))
  bindExNodes n (conj distinctBody (conj surjBody (conj labelBody edgeBody)))

private theorem freeF_bindExNodes_subset {Sigma Gamma : Type} (body : MSOFormula Sigma Gamma) :
    forall k z, Membership.mem (FreeF (bindExNodes k body)) z ->
      Membership.mem (FreeF body) z /\ k <= z
  | 0, z, h => ⟨h, Nat.zero_le z⟩
  | k + 1, z, h => by
      simp only [bindExNodes, FreeF, List.mem_filter] at h
      have hne : z != k := h.2
      have hrec := freeF_bindExNodes_subset body k z h.1
      have hneq : Not (z = k) := by simpa using hne
      exact ⟨hrec.1, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hrec.2 (Ne.symm hneq))⟩

private theorem freeS_bindExNodes {Sigma Gamma : Type} (body : MSOFormula Sigma Gamma) :
    forall k, FreeS (bindExNodes k body) = FreeS body
  | 0 => rfl
  | k + 1 => freeS_bindExNodes body k

/-- Free second-order variables of `bigOr` are empty when each disjunct has none. -/
theorem freeS_bigOr_empty {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} (hf : forall a, FreeS (f a) = []) :
    FreeS (bigOr xs f) = [] := by
  induction xs with
  | nil => simp [bigOr, msoFalse, msoTrue, FreeS]
  | cons a rest ih => simp [bigOr, FreeS, hf a, ih]

/-- Free second-order variables of `bigAnd` are empty when each conjunct has none. -/
theorem freeS_bigAnd_empty {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} (hf : forall a, FreeS (f a) = []) :
    FreeS (bigAnd xs f) = [] := by
  induction xs with
  | nil => simp [bigAnd, msoTrue, FreeS]
  | cons a rest ih => simp [bigAnd, conj, FreeS, hf a, ih]

private theorem freeF_bigOr_lt {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} {k : Nat}
    (hf : forall a z, Membership.mem (FreeF (f a)) z -> z < k) :
    forall z, Membership.mem (FreeF (bigOr xs f)) z -> z < k := by
  induction xs with
  | nil =>
      intro z hz
      simp [bigOr, msoFalse, msoTrue, FreeF] at hz
  | cons a rest ih =>
      intro z hz
      simp only [bigOr, FreeF, List.mem_append] at hz
      cases hz with
      | inl h1 => exact hf a z h1
      | inr h2 => exact ih z h2

private theorem freeF_bigAnd_lt {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} {k : Nat}
    (hf : forall a z, Membership.mem (FreeF (f a)) z -> z < k) :
    forall z, Membership.mem (FreeF (bigAnd xs f)) z -> z < k := by
  induction xs with
  | nil =>
      intro z hz
      simp [bigAnd, msoTrue, FreeF] at hz
  | cons a rest ih =>
      intro z hz
      simp only [bigAnd, conj, FreeF, List.mem_append] at hz
      cases hz with
      | inl h1 => exact hf a z h1
      | inr h2 => exact ih z h2

/-- `isoFormula g` is closed. -/
theorem isoFormula_closed {Sigma Gamma : Type} [FinAlpha Gamma]
    (g : FinGraph Sigma Gamma) : Closed (isoFormula g) := by
  unfold isoFormula
  let vs := g.finV.elems
  let n := vs.length
  dsimp only at *
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    rcases freeF_bindExNodes_subset _ n z hz with ⟨hzb, hle⟩
    simp only [conj, FreeF, List.mem_append] at hzb
    have hlt : z < n := by
      rcases hzb with h1 | (h2 | (h3 | h4))
      · refine freeF_bigAnd_lt ?_ z h1
        intro ⟨i, j⟩ z0 hz0
        split at hz0
        · simp [msoTrue, FreeF] at hz0
        · simp only [eqNode, allSet, imp, FreeF, List.mem_append, List.mem_singleton] at hz0
          rcases hz0 with rfl | rfl
          · exact i.isLt
          · exact j.isLt
      · simp only [allNode, FreeF, List.mem_filter] at h2
        have hlt0 := freeF_bigOr_lt (fun (i : Fin n) z0 hz0 => by
          simp only [eqNode, allSet, imp, FreeF, List.mem_append, List.mem_singleton] at hz0
          rcases hz0 with rfl | rfl
          · exact Nat.lt_succ_self n
          · exact Nat.lt_succ_of_lt i.isLt) z h2.1
        have hne : Not (z = n) := by simpa using h2.2
        exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt0) hne
      · refine freeF_bigAnd_lt ?_ z h3
        intro i z0 hz0
        simp only [FreeF, List.mem_singleton] at hz0; subst hz0; exact i.isLt
      · refine freeF_bigAnd_lt ?_ z h4
        intro ⟨i, j, c⟩ z0 hz0
        split at hz0
        · simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz0
          rcases hz0 with rfl | rfl
          · exact i.isLt
          · exact j.isLt
        · simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz0
          rcases hz0 with rfl | rfl
          · exact i.isLt
          · exact j.isLt
    have hlt0 := Nat.lt_of_le_of_lt hle hlt
    exact Nat.lt_irrefl _ hlt0
  · rw [freeS_bindExNodes]
    simp only [conj, FreeS, List.append_eq_nil_iff]
    refine ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩
    · refine freeS_bigAnd_empty (fun ⟨i, j⟩ => by
        split <;> simp [msoTrue, eqNode, allSet, imp, FreeS])
    · simp only [allNode, FreeS]
      exact freeS_bigOr_empty (fun _ => by simp [eqNode, allSet, imp, FreeS])
    · exact freeS_bigAnd_empty (fun _ => rfl)
    · refine freeS_bigAnd_empty (fun _ => by split <;> rfl)

/-- `isoFormula g` holds on `g'` if and only if `g'` is isomorphic to `g`. -/
theorem evalClosed_isoFormula_iff {Sigma Gamma : Type} [FinAlpha Gamma]
    (g g' : FinGraph Sigma Gamma) :
    evalClosed (isoFormula g) g' <-> Nonempty (GraphIso g' g) := by
  classical
  unfold isoFormula evalClosed
  dsimp only
  rw [eval_bindExNodes]
  constructor
  · rintro ⟨f, hf⟩
    simp only [eval_conj, eval_bigAnd, eval_allNode, eval_bigOr, eval_eqNode, eval] at hf
    rcases hf with ⟨hdist, hsurj, hlab, hedge⟩
    have hbij : forall u' : g'.V, exists i : Fin g.finV.elems.length, f i = u' := by
      intro u'
      have hs := hsurj u'
      simp only [Valuation.updN, ite_true] at hs
      rcases hs with ⟨i, _, hi⟩
      have hlt : i.val < g.finV.elems.length := i.isLt
      have hne : Not (i.val = g.finV.elems.length) := Nat.ne_of_lt hlt
      simp only [hne, ite_false, hlt, dite_true] at hi
      exact ⟨i, hi.symm⟩
    have hinj : forall i j : Fin g.finV.elems.length, f i = f j -> i = j := by
      intro i j heq
      by_cases hij : i = j
      · exact hij
      · have hp : Membership.mem
            ((List.finRange g.finV.elems.length).flatMap (fun i =>
              (List.finRange g.finV.elems.length).map (fun j => (i, j))))
            (i, j) :=
          List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
        have hd := hdist (i, j) hp
        simp only [hij, ite_false, eval, eval_eqNode, i.isLt, j.isLt, dite_true] at hd
        exact False.elim (hd heq)
    let toIdx : g'.V -> Fin g.finV.elems.length := fun u' => Classical.choose (hbij u')
    have htoIdx : forall u', f (toIdx u') = u' := fun u' => Classical.choose_spec (hbij u')
    have hinv_idx : forall v : g.V, exists i : Fin g.finV.elems.length, g.finV.elems[i.val]'i.isLt = v := by
      intro v
      rcases List.getElem_of_mem (g.finV.complete v) with ⟨k, hk, hkv⟩
      exact ⟨⟨k, hk⟩, hkv⟩
    let ofNode : g.V -> Fin g.finV.elems.length := fun v => Classical.choose (hinv_idx v)
    have hofNode : forall v, g.finV.elems[(ofNode v).val]'(ofNode v).isLt = v :=
      fun v => Classical.choose_spec (hinv_idx v)
    refine ⟨{
      toFun := fun u' => g.finV.elems[(toIdx u').val]'(toIdx u').isLt
      invFun := fun v => f (ofNode v)
      left_inv := fun u' => by
        have h1 : g.finV.elems[(ofNode (g.finV.elems[(toIdx u').val]'(toIdx u').isLt)).val]'(ofNode _).isLt =
            g.finV.elems[(toIdx u').val]'(toIdx u').isLt := hofNode _
        have h2 := nodup_getElem_inj g.finV.nodup _ _ h1
        rw [h2, htoIdx u']
      right_inv := fun v => by
        have h1 := hinj (toIdx (f (ofNode v))) (ofNode v) (htoIdx (f (ofNode v)))
        rw [h1, hofNode v]
      map_edge := fun u' c v' => by
        have hp : Membership.mem
            (((List.finRange g.finV.elems.length).flatMap (fun i =>
                (List.finRange g.finV.elems.length).map (fun j => (i, j)))).flatMap
              (fun (i, j) => (FinAlpha.univ : List Gamma).map (fun c => (i, j, c))))
            (toIdx u', toIdx v', c) := by
          refine List.mem_flatMap.mpr ⟨(toIdx u', toIdx v'), ?_,
            List.mem_map.mpr ⟨c, FinAlpha.mem_univ c, rfl⟩⟩
          exact List.mem_flatMap.mpr ⟨toIdx u', List.mem_finRange _,
            List.mem_map.mpr ⟨toIdx v', List.mem_finRange _, rfl⟩⟩
        have he := hedge (toIdx u', toIdx v', c) hp
        simp only at he
        split at he
        next hge =>
          simp only [eval, (toIdx u').isLt, (toIdx v').isLt, dite_true,
            htoIdx u', htoIdx v'] at he
          exact ⟨fun _ => hge, fun _ => he⟩
        next hge =>
          simp only [eval, (toIdx u').isLt, (toIdx v').isLt, dite_true,
            htoIdx u', htoIdx v'] at he
          exact ⟨fun h => False.elim (he h), fun h => False.elim (hge h)⟩
      map_label := fun u' => by
        have hl := hlab (toIdx u') (List.mem_finRange _)
        simp only [(toIdx u').isLt, dite_true, htoIdx u'] at hl
        exact hl.symm
    }⟩
  · rintro ⟨iso⟩
    have hidx : forall v : g.V, exists i : Fin g.finV.elems.length, g.finV.elems[i.val]'i.isLt = v := by
      intro v
      rcases List.getElem_of_mem (g.finV.complete v) with ⟨k, hk, hkv⟩
      exact ⟨⟨k, hk⟩, hkv⟩
    refine ⟨fun i => iso.invFun (g.finV.elems[i.val]'i.isLt), ?_⟩
    simp only [eval_conj, eval_bigAnd, eval_allNode, eval_bigOr, eval_eqNode, eval]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨i, j⟩ _
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ite_false, eval, eval_eqNode, i.isLt, j.isLt, dite_true]
        intro heq
        have h1 := congrArg iso.toFun heq
        rw [iso.right_inv, iso.right_inv] at h1
        exact hij (nodup_getElem_inj g.finV.nodup i j h1)
    · intro u'
      rcases hidx (iso.toFun u') with ⟨i, hi⟩
      refine ⟨i, List.mem_finRange i, ?_⟩
      have hne : Not (i.val = g.finV.elems.length) := Nat.ne_of_lt i.isLt
      simp only [Valuation.updN, ite_true, hne, ite_false, i.isLt, dite_true]
      have h1 : iso.invFun (g.finV.elems[i.val]'i.isLt) = u' := by
        rw [hi]; exact iso.left_inv u'
      exact h1.symm
    · intro i _
      simp only [i.isLt, dite_true]
      have hl := iso.map_label (iso.invFun (g.finV.elems[i.val]'i.isLt))
      rw [iso.right_inv] at hl
      exact hl.symm
    · intro ⟨i, j, c⟩ _
      split
      next hge =>
        simp only [eval, i.isLt, j.isLt, dite_true]
        have he := (iso.map_edge (iso.invFun (g.finV.elems[i.val]'i.isLt)) c
          (iso.invFun (g.finV.elems[j.val]'j.isLt))).mpr
        rw [iso.right_inv, iso.right_inv] at he
        exact he hge
      next hge =>
        simp only [eval, i.isLt, j.isLt, dite_true]
        intro hg'
        have he := (iso.map_edge (iso.invFun (g.finV.elems[i.val]'i.isLt)) c
          (iso.invFun (g.finV.elems[j.val]'j.isLt))).mp hg'
        rw [iso.right_inv, iso.right_inv] at he
        exact hge he

/-! ## Section 2: Example 2.1 — String Graphs (`stringFormula`) -/

/-- Formula `first(x)` asserting `x` is the unique node with no incoming `P`-edge. -/
def firstNode {Sigma Gamma : Type} (P : List Gamma) (x : FVar) : MSOFormula Sigma Gamma :=
  let y := x + 1
  let z := x + 2
  let w := x + 3
  conj (.neg (.exNode y (edgeList P y x)))
       (allNode z (imp (.neg (.exNode w (edgeList P w z))) (eqNode z x)))

/-- Formula `last(x)` asserting `x` is the unique node with no outgoing `P`-edge. -/
def lastNode {Sigma Gamma : Type} (P : List Gamma) (x : FVar) : MSOFormula Sigma Gamma :=
  let y := x + 1
  let z := x + 2
  let w := x + 3
  conj (.neg (.exNode y (edgeList P x y)))
       (allNode z (imp (.neg (.exNode w (edgeList P z w))) (eqNode z x)))

/-- Formula `succ_<=1(x)` asserting `x` has at most one outgoing `P`-neighbor. -/
def succLe1 {Sigma Gamma : Type} (P : List Gamma) (x : FVar) : MSOFormula Sigma Gamma :=
  let y := x + 1
  let z := x + 2
  allNode y (allNode z (imp (conj (edgeList P x y) (edgeList P x z)) (eqNode y z)))

/-- Formula `pred_<=1(x)` asserting `x` has at most one incoming `P`-neighbor. -/
def predLe1 {Sigma Gamma : Type} (P : List Gamma) (x : FVar) : MSOFormula Sigma Gamma :=
  let y := x + 1
  let z := x + 2
  allNode y (allNode z (imp (conj (edgeList P y x) (edgeList P z x)) (eqNode y z)))

/-- Formula `exclusive(x, y)` asserting at most one `Gamma`-label connects `x` to `y`. -/
def exclusiveEdge {Sigma Gamma : Type} [FinAlpha Gamma] [DecidableEq Gamma]
    (x y : FVar) : MSOFormula Sigma Gamma :=
  bigAnd (FinAlpha.univ : List Gamma) (fun c =>
    imp (.edge c x y)
        (.neg (bigOr ((FinAlpha.univ : List Gamma).filter (fun d => d != c))
          (fun d => .edge d x y))))

/-- Example 2.1 closed formula `string_Gamma` characterizing finite string graphs. -/
def stringFormula {Sigma Gamma : Type} [FinAlpha Gamma] [DecidableEq Gamma] :
    MSOFormula Sigma Gamma :=
  let G := (FinAlpha.univ : List Gamma)
  conj (.exNode 0 (firstNode G 0))
    (conj (.exNode 0 (lastNode G 0))
      (conj (allNode 0 (conj (succLe1 G 0) (predLe1 G 0)))
        (conj (allNode 0 (allNode 1 (exclusiveEdge 0 1)))
          (allNode 0 (allNode 1 (allNode 2
            (imp (conj (firstNode G 0) (lastNode G 2))
                 (conj (pathList G 0 1) (pathList G 1 2)))))))))

/-- Free node variables of `edgeList P x y` are contained in `{x, y}`. -/
theorem freeF_edgeList {Sigma Gamma : Type} (P : List Gamma) (x y : FVar) :
    forall z, Membership.mem (FreeF (edgeList P x y : MSOFormula Sigma Gamma)) z ->
      z = x \/ z = y := by
  induction P with
  | nil => intro z hz; simp [edgeList, bigOr, msoFalse, msoTrue, FreeF] at hz
  | cons a rest ih =>
      intro z hz
      simp only [edgeList, bigOr, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with (rfl | rfl) | hr
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact ih z hr

/-- Free set variables of `edgeList P x y` are empty. -/
theorem freeS_edgeList {Sigma Gamma : Type} (P : List Gamma) (x y : FVar) :
    FreeS (edgeList P x y : MSOFormula Sigma Gamma) = [] := by
  exact freeS_bigOr_empty (fun _ => rfl)

/-- Free set variables of `pathList P x y` are empty. -/
theorem freeS_pathList {Sigma Gamma : Type} (P : List Gamma) (x y : FVar) :
    FreeS (pathList P x y : MSOFormula Sigma Gamma) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro Z hZ
  simp only [pathList, allSet, imp, conj, allNode, FreeS, List.mem_filter,
    List.mem_append, freeS_edgeList, List.mem_cons, List.not_mem_nil, or_false,
    false_or, or_self] at hZ
  rcases hZ with ⟨rfl, hne⟩
  exact absurd hne (by decide)

/-- Free node variables of `pathList P x y` are contained in `{x, y}`. -/
theorem freeF_pathList {Sigma Gamma : Type} (P : List Gamma) (x y : FVar) :
    forall z, Membership.mem (FreeF (pathList P x y : MSOFormula Sigma Gamma)) z ->
      z = x \/ z = y := by
  intro z hz
  simp only [pathList, allSet, imp, conj, allNode, FreeF, List.mem_append,
    List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with (⟨⟨(huv | rfl) | rfl, hne2⟩, hne1⟩ | rfl) | rfl
  · rcases freeF_edgeList P (max x y + 1) (max x y + 2) z huv with rfl | rfl
    · simp at hne1
    · simp at hne2
  · simp at hne1
  · simp at hne2
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem freeS_firstNode {Sigma Gamma : Type} (P : List Gamma) (x : FVar) :
    FreeS (firstNode P x : MSOFormula Sigma Gamma) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro Z hZ
  simp only [firstNode, conj, allNode, imp, eqNode, allSet, FreeS,
    freeS_edgeList, List.mem_append, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, false_or, or_self] at hZ
  rcases hZ with ⟨rfl, hne⟩
  exact absurd hne (by decide)

private theorem freeF_firstNode {Sigma Gamma : Type} (P : List Gamma) (x : FVar) :
    forall z, Membership.mem (FreeF (firstNode P x : MSOFormula Sigma Gamma)) z -> z = x := by
  intro z hz
  simp only [firstNode, conj, allNode, imp, eqNode, allSet, FreeF, List.mem_append,
    List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with ⟨h1, hne1⟩ | ⟨(⟨h2, hne2⟩ | hz'), hnez⟩
  · rcases freeF_edgeList P (x + 1) x z h1 with rfl | rfl
    · simp at hne1
    · rfl
  · rcases freeF_edgeList P (x + 3) (x + 2) z h2 with rfl | rfl
    · simp at hne2
    · simp at hnez
  · rcases hz' with rfl | rfl
    · simp at hnez
    · rfl

private theorem freeS_lastNode {Sigma Gamma : Type} (P : List Gamma) (x : FVar) :
    FreeS (lastNode P x : MSOFormula Sigma Gamma) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro Z hZ
  simp only [lastNode, conj, allNode, imp, eqNode, allSet, FreeS,
    freeS_edgeList, List.mem_append, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, false_or, or_self] at hZ
  rcases hZ with ⟨rfl, hne⟩
  exact absurd hne (by decide)

private theorem freeF_lastNode {Sigma Gamma : Type} (P : List Gamma) (x : FVar) :
    forall z, Membership.mem (FreeF (lastNode P x : MSOFormula Sigma Gamma)) z -> z = x := by
  intro z hz
  simp only [lastNode, conj, allNode, imp, eqNode, allSet, FreeF, List.mem_append,
    List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with ⟨h1, hne1⟩ | ⟨(⟨h2, hne2⟩ | hz'), hnez⟩
  · rcases freeF_edgeList P x (x + 1) z h1 with rfl | rfl
    · rfl
    · simp at hne1
  · rcases freeF_edgeList P (x + 2) (x + 3) z h2 with rfl | rfl
    · simp at hnez
    · simp at hne2
  · rcases hz' with rfl | rfl
    · simp at hnez
    · rfl

private theorem freeS_succLe1 {Sigma Gamma : Type} (P : List Gamma) (x : FVar) :
    FreeS (succLe1 P x : MSOFormula Sigma Gamma) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro Z hZ
  simp only [succLe1, allNode, imp, conj, eqNode, allSet, FreeS,
    freeS_edgeList, List.mem_append, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, false_or, or_self] at hZ
  rcases hZ with ⟨rfl, hne⟩
  exact absurd hne (by decide)

private theorem freeF_succLe1 {Sigma Gamma : Type} (P : List Gamma) (x : FVar) :
    forall z, Membership.mem (FreeF (succLe1 P x : MSOFormula Sigma Gamma)) z -> z = x := by
  intro z hz
  simp only [succLe1, allNode, imp, conj, eqNode, allSet, FreeF, List.mem_filter,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with ⟨⟨(h1 | h2) | heq, hne2⟩, hne1⟩
  · rcases freeF_edgeList P x (x + 1) z h1 with rfl | rfl
    · rfl
    · simp at hne1
  · rcases freeF_edgeList P x (x + 2) z h2 with rfl | rfl
    · rfl
    · simp at hne2
  · rcases heq with rfl | rfl
    · simp at hne1
    · simp at hne2

private theorem freeS_predLe1 {Sigma Gamma : Type} (P : List Gamma) (x : FVar) :
    FreeS (predLe1 P x : MSOFormula Sigma Gamma) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro Z hZ
  simp only [predLe1, allNode, imp, conj, eqNode, allSet, FreeS,
    freeS_edgeList, List.mem_append, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, false_or, or_self] at hZ
  rcases hZ with ⟨rfl, hne⟩
  exact absurd hne (by decide)

private theorem freeF_predLe1 {Sigma Gamma : Type} (P : List Gamma) (x : FVar) :
    forall z, Membership.mem (FreeF (predLe1 P x : MSOFormula Sigma Gamma)) z -> z = x := by
  intro z hz
  simp only [predLe1, allNode, imp, conj, eqNode, allSet, FreeF, List.mem_filter,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with ⟨⟨(h1 | h2) | heq, hne2⟩, hne1⟩
  · rcases freeF_edgeList P (x + 1) x z h1 with rfl | rfl
    · simp at hne1
    · rfl
  · rcases freeF_edgeList P (x + 2) x z h2 with rfl | rfl
    · simp at hne2
    · rfl
  · rcases heq with rfl | rfl
    · simp at hne1
    · simp at hne2

private theorem freeS_exclusiveEdge {Sigma Gamma : Type} [FinAlpha Gamma] [DecidableEq Gamma]
    (x y : FVar) : FreeS (exclusiveEdge x y : MSOFormula Sigma Gamma) = [] := by
  unfold exclusiveEdge
  exact freeS_bigAnd_empty (fun _ => by
    simp only [imp, FreeS]
    rw [freeS_bigOr_empty (fun _ => rfl)]
    rfl)

private theorem freeF_exclusiveEdge {Sigma Gamma : Type} [FinAlpha Gamma] [DecidableEq Gamma]
    (x y : FVar) :
    forall z, Membership.mem (FreeF (exclusiveEdge x y : MSOFormula Sigma Gamma)) z ->
      z = x \/ z = y := by
  unfold exclusiveEdge
  intro z hz
  have hgen : forall (xs : List Gamma) (z0 : FVar),
      Membership.mem (FreeF (bigAnd (Sigma := Sigma) xs (fun c => imp (.edge c x y)
        (.neg (bigOr ((FinAlpha.univ : List Gamma).filter (fun d => d != c))
          (fun d => .edge d x y)))))) z0 -> z0 = x \/ z0 = y := by
    intro xs z0
    induction xs with
    | nil => intro h; simp [bigAnd, msoTrue, FreeF] at h
    | cons a rest ih =>
        intro h
        simp only [bigAnd, conj, imp, FreeF, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at h
        rcases h with ((rfl | rfl) | hbo) | hr
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have hsub : forall ds : List Gamma, Membership.mem
              (FreeF (bigOr ds (fun d => .edge d x y) : MSOFormula Sigma Gamma)) z0 ->
              z0 = x \/ z0 = y := by
            intro ds
            induction ds with
            | nil => intro h0; simp [bigOr, msoFalse, msoTrue, FreeF] at h0
            | cons d ds' ihd =>
                intro h0
                simp only [bigOr, FreeF, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false] at h0
                rcases h0 with (rfl | rfl) | hr'
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact ihd hr'
          exact hsub _ hbo
        · exact ih hr
  exact hgen FinAlpha.univ z hz

/-- `stringFormula` is closed. -/
theorem stringFormula_closed {Sigma Gamma : Type} [FinAlpha Gamma] [DecidableEq Gamma] :
    Closed (stringFormula : MSOFormula Sigma Gamma) := by
  unfold stringFormula
  refine closed_conj ?_ (closed_conj ?_ (closed_conj ?_ (closed_conj ?_ ?_)))
  · constructor
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      simp only [FreeF, List.mem_filter] at hz
      have h0 := freeF_firstNode FinAlpha.univ 0 z hz.1
      subst h0; simp at hz
    · exact freeS_firstNode FinAlpha.univ 0
  · constructor
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      simp only [FreeF, List.mem_filter] at hz
      have h0 := freeF_lastNode FinAlpha.univ 0 z hz.1
      subst h0; simp at hz
    · exact freeS_lastNode FinAlpha.univ 0
  · refine closed_allNode (fun z hz => ?_) ?_
    · simp only [conj, FreeF, List.mem_append] at hz
      cases hz with
      | inl h1 => exact freeF_succLe1 FinAlpha.univ 0 z h1
      | inr h2 => exact freeF_predLe1 FinAlpha.univ 0 z h2
    · simp [conj, FreeS, freeS_succLe1, freeS_predLe1]
  · refine closed_allNode (fun z hz => ?_) ?_
    · simp only [allNode, FreeF, List.mem_filter] at hz
      rcases freeF_exclusiveEdge 0 1 z hz.1 with rfl | rfl
      · rfl
      · simp at hz
    · simp [allNode, FreeS, freeS_exclusiveEdge]
  · refine closed_allNode (fun z hz => ?_) ?_
    · simp only [allNode, imp, conj, FreeF, List.mem_filter, List.mem_append] at hz
      rcases hz with ⟨⟨((h1 | h2) | (h3 | h4)), hne2⟩, hne1⟩
      · exact freeF_firstNode FinAlpha.univ 0 z h1
      · have := freeF_lastNode FinAlpha.univ 2 z h2; subst this; simp at hne2
      · rcases freeF_pathList FinAlpha.univ 0 1 z h3 with rfl | rfl
        · rfl
        · simp at hne1
      · rcases freeF_pathList FinAlpha.univ 1 2 z h4 with rfl | rfl
        · simp at hne1
        · simp at hne2
    · simp [allNode, imp, conj, FreeS, freeS_firstNode, freeS_lastNode, freeS_pathList]

/-- Semantics of `firstNode P x` on a graph `g`. -/
theorem eval_firstNode {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    (rho : Valuation g) (P : List Gamma) (x : FVar) :
    eval g rho (firstNode P x) <->
      (forall y c, Membership.mem P c -> Not (g.edge y c (rho.fn x))) /\
      (forall z, (forall y c, Membership.mem P c -> Not (g.edge y c z)) -> z = rho.fn x) := by
  unfold firstNode
  have h1 : Not (x = x + 1) := by dsimp [FVar]; omega
  have h2 : Not (x = x + 2) := by dsimp [FVar]; omega
  have h23 : Not (x + 2 = x + 3) := by dsimp [FVar]; omega
  simp only [eval_conj, eval, eval_edgeList, eval_allNode, eval_imp, eval_eqNode,
    Valuation.updN, ite_true, h1, h2, h23, ite_false]
  constructor
  · rintro ⟨hno, huniq⟩
    refine ⟨fun y c hc he => hno ⟨y, c, hc, he⟩,
      fun z hz => huniq z (fun ⟨w, c, hc, he⟩ => hz w c hc he)⟩
  · rintro ⟨hno, huniq⟩
    refine ⟨fun ⟨y, c, hc, he⟩ => hno y c hc he,
      fun z hz => huniq z (fun w c hc he => hz ⟨w, c, hc, he⟩)⟩

/-- Semantics of `lastNode P x` on a graph `g`. -/
theorem eval_lastNode {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    (rho : Valuation g) (P : List Gamma) (x : FVar) :
    eval g rho (lastNode P x) <->
      (forall y c, Membership.mem P c -> Not (g.edge (rho.fn x) c y)) /\
      (forall z, (forall y c, Membership.mem P c -> Not (g.edge z c y)) -> z = rho.fn x) := by
  unfold lastNode
  have h1 : Not (x = x + 1) := by dsimp [FVar]; omega
  have h2 : Not (x = x + 2) := by dsimp [FVar]; omega
  have h23 : Not (x + 2 = x + 3) := by dsimp [FVar]; omega
  simp only [eval_conj, eval, eval_edgeList, eval_allNode, eval_imp, eval_eqNode,
    Valuation.updN, ite_true, h1, h2, h23, ite_false]
  constructor
  · rintro ⟨hno, huniq⟩
    refine ⟨fun y c hc he => hno ⟨y, c, hc, he⟩,
      fun z hz => huniq z (fun ⟨w, c, hc, he⟩ => hz w c hc he)⟩
  · rintro ⟨hno, huniq⟩
    refine ⟨fun ⟨y, c, hc, he⟩ => hno y c hc he,
      fun z hz => huniq z (fun w c hc he => hz ⟨w, c, hc, he⟩)⟩

/-- Semantics of `succLe1 P x` on a graph `g`. -/
theorem eval_succLe1 {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    (rho : Valuation g) (P : List Gamma) (x : FVar) :
    eval g rho (succLe1 P x) <->
      forall y z c1 c2, Membership.mem P c1 -> Membership.mem P c2 ->
        g.edge (rho.fn x) c1 y -> g.edge (rho.fn x) c2 z -> y = z := by
  unfold succLe1
  have h1 : Not (x = x + 1) := by dsimp [FVar]; omega
  have h2 : Not (x = x + 2) := by dsimp [FVar]; omega
  have h21 : Not (x + 1 = x + 2) := by dsimp [FVar]; omega
  simp only [eval_allNode, eval_imp, eval_conj, eval_edgeList, eval_eqNode, Valuation.updN,
    ite_true, h1, h2, h21, ite_false]
  constructor
  · intro h y z c1 c2 hc1 hc2 he1 he2
    exact h y z ⟨⟨c1, hc1, he1⟩, ⟨c2, hc2, he2⟩⟩
  · rintro h y z ⟨⟨c1, hc1, he1⟩, ⟨c2, hc2, he2⟩⟩
    exact h y z c1 c2 hc1 hc2 he1 he2

/-- Semantics of `predLe1 P x` on a graph `g`. -/
theorem eval_predLe1 {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    (rho : Valuation g) (P : List Gamma) (x : FVar) :
    eval g rho (predLe1 P x) <->
      forall y z c1 c2, Membership.mem P c1 -> Membership.mem P c2 ->
        g.edge y c1 (rho.fn x) -> g.edge z c2 (rho.fn x) -> y = z := by
  unfold predLe1
  have h1 : Not (x = x + 1) := by dsimp [FVar]; omega
  have h2 : Not (x = x + 2) := by dsimp [FVar]; omega
  have h21 : Not (x + 1 = x + 2) := by dsimp [FVar]; omega
  simp only [eval_allNode, eval_imp, eval_conj, eval_edgeList, eval_eqNode, Valuation.updN,
    ite_true, h1, h2, h21, ite_false]
  constructor
  · intro h y z c1 c2 hc1 hc2 he1 he2
    exact h y z ⟨⟨c1, hc1, he1⟩, ⟨c2, hc2, he2⟩⟩
  · rintro h y z ⟨⟨c1, hc1, he1⟩, ⟨c2, hc2, he2⟩⟩
    exact h y z c1 c2 hc1 hc2 he1 he2

/-- Semantics of `exclusiveEdge x y` on a graph `g`. -/
theorem eval_exclusiveEdge {Sigma Gamma : Type} [FinAlpha Gamma] [DecidableEq Gamma]
    {g : FinGraph Sigma Gamma} (rho : Valuation g) (x y : FVar) :
    eval g rho (exclusiveEdge x y) <->
      forall c1 c2, g.edge (rho.fn x) c1 (rho.fn y) -> g.edge (rho.fn x) c2 (rho.fn y) -> c1 = c2 := by
  unfold exclusiveEdge
  simp only [eval_bigAnd, eval_imp, eval, eval_bigOr, List.mem_filter, bne_iff_ne]
  constructor
  · intro h c1 c2 he1 he2
    exact Classical.byContradiction (fun hne =>
      (h c1 (FinAlpha.mem_univ c1) he1) ⟨c2, ⟨FinAlpha.mem_univ c2, Ne.symm hne⟩, he2⟩)
  · intro h c1 _ he1 ⟨c2, ⟨_, hne⟩, he2⟩
    exact hne (h c1 c2 he1 he2).symm

private noncomputable def buildChainFrom {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) :
    Nat -> g.V -> Prod (List Gamma) (List g.V)
  | 0, u => ([], [u])
  | k + 1, u =>
      open Classical in
      if h : exists p : Prod Gamma g.V, g.edge u p.1 p.2 then
        let p := Classical.choose h
        let recRes := buildChainFrom g k p.2
        (p.1 :: recRes.1, u :: recRes.2)
      else ([], [u])

private theorem buildChainFrom_len {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) :
    forall k u, (buildChainFrom g k u).2.length = (buildChainFrom g k u).1.length + 1
  | 0, _ => rfl
  | k + 1, u => by
      simp only [buildChainFrom]
      split
      · simp [buildChainFrom_len g k _]
      · rfl

private theorem buildChainFrom_head {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) :
    forall k u, (buildChainFrom g k u).2.head? = some u
  | 0, _ => rfl
  | k + 1, u => by
      simp only [buildChainFrom]
      split <;> rfl

private theorem list_getElem_zero_of_head? {alpha : Type} :
    forall (xs : List alpha) (u : alpha), xs.head? = some u -> forall (h0 : 0 < xs.length), xs[0]'h0 = u
  | [], _, _, h0 => nomatch h0
  | _ :: _, _, h, _ => Option.some.inj h

private theorem buildChainFrom_edges {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) :
    forall k u i (hi : i < (buildChainFrom g k u).1.length),
      g.edge ((buildChainFrom g k u).2[i]'(by rw [buildChainFrom_len]; omega))
             ((buildChainFrom g k u).1[i]'hi)
             ((buildChainFrom g k u).2[i + 1]'(by rw [buildChainFrom_len]; omega))
  | 0, _, _, hi => nomatch hi
  | k + 1, u, i, hi => by
      simp only [buildChainFrom] at hi ⊢
      split at hi
      · rename_i h
        simp only [h, dite_true]
        cases i with
        | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h0 := list_getElem_zero_of_head? _ _ (buildChainFrom_head g k (Classical.choose h).2)
              (by rw [buildChainFrom_len]; exact Nat.zero_lt_succ _)
            rw [h0]
            exact Classical.choose_spec h
        | succ j =>
            simp only [List.getElem_cons_succ]
            exact buildChainFrom_edges g k (Classical.choose h).2 j (Nat.lt_of_succ_lt_succ hi)
      · simp only [List.length_nil] at hi; exact nomatch hi

private theorem buildChainFrom_nodup {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    {f0 : g.V}
    (hfno : forall y c, Not (g.edge y c f0))
    (hpred : forall x y z c1 c2, g.edge y c1 x -> g.edge z c2 x -> y = z) :
    forall k, (buildChainFrom g k f0).2.Nodup := by
  intro k
  suffices hgen : forall (m : Nat) (vs : List g.V) (hlen : vs.length = m + 1),
      vs[0]'(by omega) = f0 ->
      (forall i (hi : i + 1 < vs.length), exists c, g.edge (vs[i]'(by omega)) c (vs[i + 1]'hi)) ->
      vs.Nodup by
    refine hgen (buildChainFrom g k f0).1.length (buildChainFrom g k f0).2
      (buildChainFrom_len g k f0) ?_ ?_
    · exact list_getElem_zero_of_head? _ _ (buildChainFrom_head g k f0) _
    · intro i hi
      have hlen := buildChainFrom_len g k f0
      have hi1 : i < (buildChainFrom g k f0).1.length := by omega
      exact ⟨(buildChainFrom g k f0).1[i]'hi1, buildChainFrom_edges g k f0 i hi1⟩
  intro m vs hlen h0 hedges
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  induction i generalizing j with
  | zero =>
      intro heq
      have hjpos : 0 < j := hij
      have hjlen : j - 1 + 1 < vs.length := by omega
      rcases hedges (j - 1) hjlen with ⟨c, hc⟩
      have hget : vs[j - 1 + 1]'hjlen = vs[j]'hj := by simp [Nat.sub_add_cancel hjpos]
      rw [hget, ← heq, h0] at hc
      exact hfno _ c hc
  | succ i' ih =>
      intro heq
      have hi1 : i' + 1 < vs.length := hi
      have hjpos : i' + 1 < j := hij
      have hjlen : j - 1 + 1 < vs.length := by omega
      rcases hedges i' hi1 with ⟨c1, hc1⟩
      rcases hedges (j - 1) hjlen with ⟨c2, hc2⟩
      have hget : vs[j - 1 + 1]'hjlen = vs[j]'hj := by simp [Nat.sub_add_cancel (by omega : 0 < j)]
      rw [hget] at hc2
      rw [heq] at hc1
      have hprev := hpred (vs[j]'hj) (vs[i']'(by omega)) (vs[j - 1]'(by omega)) c1 c2 hc1 hc2
      exact ih (j - 1) (by omega) (by omega) (by omega) hprev

private theorem buildChainFrom_last_no_out {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    {f0 : g.V}
    (hfno : forall y c, Not (g.edge y c f0))
    (hpred : forall x y z c1 c2, g.edge y c1 x -> g.edge z c2 x -> y = z) :
    forall (last : g.V),
      last = (buildChainFrom g g.finV.elems.length f0).2[
        (buildChainFrom g g.finV.elems.length f0).2.length - 1]'(by
          rw [buildChainFrom_len]; omega) ->
      forall y c, Not (g.edge last c y) := by
  suffices hlen_or_sink : forall m u,
      ((buildChainFrom g m u).1.length < m /\
        forall y c, Not (g.edge ((buildChainFrom g m u).2[(buildChainFrom g m u).2.length - 1]'(by
          rw [buildChainFrom_len]; omega)) c y)) \/
      (buildChainFrom g m u).1.length = m by
    intro last hlast y c he
    have hnd := buildChainFrom_nodup hfno hpred g.finV.elems.length
    have hle := nodup_length_le_of_subset (buildChainFrom g g.finV.elems.length f0).2 g.finV.elems
      hnd (fun v _ => g.finV.complete v)
    rw [buildChainFrom_len] at hle
    rcases hlen_or_sink g.finV.elems.length f0 with ⟨_, hsink⟩ | hfull
    · rw [← hlast] at hsink
      exact hsink y c he
    · omega
  intro m
  induction m with
  | zero => intro u; right; rfl
  | succ m ih =>
      intro u
      simp only [buildChainFrom]
      split
      · rename_i h
        rcases ih (Classical.choose h).2 with ⟨hlt, hsink⟩ | hfull
        · left
          refine ⟨Nat.succ_lt_succ hlt, ?_⟩
          have hl : (buildChainFrom g m (Classical.choose h).2).2.length =
              (buildChainFrom g m (Classical.choose h).2).1.length + 1 :=
            buildChainFrom_len g m _
          simpa [hl] using hsink
        · right
          simp [hfull]
      · rename_i hno
        left
        refine ⟨Nat.zero_lt_succ m, ?_⟩
        intro y c he
        exact hno ⟨(c, y), he⟩

/-- Characterization of `stringFormula` (Example 2.1): a finite graph `g` satisfies
`string_Gamma` if and only if it is isomorphic to a concrete `stringGraph w l`. -/
theorem evalClosed_stringFormula_iff {Sigma Gamma : Type} [FinAlpha Gamma] [DecidableEq Gamma]
    (g : FinGraph Sigma Gamma) :
    evalClosed (stringFormula : MSOFormula Sigma Gamma) g <->
      exists (w : List Gamma) (l : Fin (w.length + 1) -> Sigma),
        Nonempty (GraphIso g (FinGraph.stringGraph w l)) := by
  constructor
  · unfold stringFormula evalClosed
    simp only [eval_conj, eval, eval_allNode, eval_imp]
    rintro ⟨⟨f0, hf0⟩, ⟨l0, hl0⟩, hdeg, hexcl, hconn⟩
    have hf0' := (eval_firstNode (g := g) ((defaultValuation g).updN 0 f0)
      FinAlpha.univ 0).mp hf0
    have hl0' := (eval_lastNode (g := g) ((defaultValuation g).updN 0 l0)
      FinAlpha.univ 0).mp hl0
    simp only [Valuation.updN, ite_true] at hf0' hl0'
    have hsucc : forall x y z c1 c2, g.edge x c1 y -> g.edge x c2 z -> y = z := by
      intro x y z c1 c2 h1 h2
      have hdx := (eval_succLe1 (g := g) ((defaultValuation g).updN 0 x)
        FinAlpha.univ 0).mp (hdeg x).1
      simp only [Valuation.updN, ite_true] at hdx
      exact hdx y z c1 c2 (FinAlpha.mem_univ c1) (FinAlpha.mem_univ c2) h1 h2
    have hpred : forall x y z c1 c2, g.edge y c1 x -> g.edge z c2 x -> y = z := by
      intro x y z c1 c2 h1 h2
      have hdx := (eval_predLe1 (g := g) ((defaultValuation g).updN 0 x)
        FinAlpha.univ 0).mp (hdeg x).2
      simp only [Valuation.updN, ite_true] at hdx
      exact hdx y z c1 c2 (FinAlpha.mem_univ c1) (FinAlpha.mem_univ c2) h1 h2
    have hex : forall x y c1 c2, g.edge x c1 y -> g.edge x c2 y -> c1 = c2 := by
      intro x y c1 c2 h1 h2
      have hxy := (eval_exclusiveEdge (g := g) (((defaultValuation g).updN 0 x).updN 1 y)
        0 1).mp (hexcl x y)
      simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hxy
      exact hxy c1 c2 h1 h2
    have hfno : forall y c, Not (g.edge y c f0) :=
      fun y c he => hf0'.1 y c (FinAlpha.mem_univ c) he
    let hchain := buildChainFrom g g.finV.elems.length f0
    let w := hchain.1
    let vs := hchain.2
    have hlen : vs.length = w.length + 1 := buildChainFrom_len g g.finV.elems.length f0
    have hnd : vs.Nodup :=
      buildChainFrom_nodup hfno hpred g.finV.elems.length
    have hvs0 : vs[0]'(by rw [hlen]; exact Nat.zero_lt_succ _) = f0 :=
      list_getElem_zero_of_head? _ _ (buildChainFrom_head g g.finV.elems.length f0) _
    have hvsLast_sink : forall y c, Not (g.edge (vs[vs.length - 1]'(by omega)) c y) :=
      buildChainFrom_last_no_out hfno hpred _ rfl
    have hedges : forall i (hi : i < w.length),
        g.edge (vs[i]'(by omega)) (w[i]'hi) (vs[i + 1]'(by omega)) :=
      buildChainFrom_edges g g.finV.elems.length f0
    have hcover : forall u : g.V, Membership.mem vs u := by
      intro u
      have hfu := hconn f0 u l0
      have hf0v : eval g ((((defaultValuation g).updN 0 f0).updN 1 u).updN 2 l0)
          (firstNode FinAlpha.univ 0) := by
        refine (eval_firstNode _ FinAlpha.univ 0).mpr ?_
        simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
          (by decide : Not ((0 : FVar) = 2)), ite_false]
        exact hf0'
      have hl0v : eval g ((((defaultValuation g).updN 0 f0).updN 1 u).updN 2 l0)
          (lastNode FinAlpha.univ 2) := by
        refine (eval_lastNode _ FinAlpha.univ 2).mpr ?_
        simp only [Valuation.updN, ite_true]
        exact hl0'
      have hreach := (hfu ⟨hf0v, hl0v⟩).1
      rw [eval_pathList] at hreach
      simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
        (by decide : Not ((0 : FVar) = 2)), ite_false] at hreach
      refine hreach (fun v => Membership.mem vs v) ?_ ?_
      · rintro a b ⟨c, _, hab⟩ ha
        rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
        by_cases hil : i < w.length
        · have he1 := hedges i hil
          have hbeq : b = vs[i + 1]'(by omega) := hsucc _ _ _ _ _ hab he1
          rw [hbeq]
          exact List.getElem_mem (by omega)
        · have hieq : i = vs.length - 1 := by omega
          subst hieq
          exact False.elim (hvsLast_sink b c hab)
      · rw [← hvs0]
        exact List.getElem_mem (by omega)
    let l : Fin (w.length + 1) -> Sigma := fun i => g.label (vs[i.val]'(by omega))
    let invIdx : g.V -> Fin (w.length + 1) :=
      fun u =>
        let idx := Classical.choose (List.getElem_of_mem (hcover u))
        ⟨idx, Nat.lt_of_lt_of_eq
          (Classical.choose_spec (List.getElem_of_mem (hcover u))).1 hlen⟩
    have hinvIdx : forall u, vs[(invIdx u).val]'(by omega) = u :=
      fun u => (Classical.choose_spec (List.getElem_of_mem (hcover u))).2
    refine ⟨w, l, ⟨{
      toFun := invIdx
      invFun := fun i => vs[i.val]'(by omega)
      left_inv := fun u => hinvIdx u
      right_inv := fun i => by
        have h1 : vs[(invIdx (vs[i.val]'(by omega))).val]'(by omega) = vs[i.val]'(by omega) :=
          hinvIdx _
        have h2 := nodup_getElem_inj hnd
          ⟨(invIdx (vs[i.val]'(by omega))).val,
            Nat.lt_of_lt_of_eq (invIdx (vs[i.val]'(by omega))).isLt hlen.symm⟩
          ⟨i.val, by omega⟩ h1
        exact Fin.ext (congrArg (Fin.val (n := vs.length)) h2)
      map_edge := fun u c v => by
        constructor
        · intro huv
          let i := invIdx u
          let j := invIdx v
          have huv' : g.edge (vs[i.val]'(by omega)) c (vs[j.val]'(by omega)) := by
            rw [hinvIdx u, hinvIdx v]; exact huv
          by_cases hil : i.val < w.length
          · have he1 := hedges i.val hil
            have hveq := hsucc _ _ _ _ _ huv' he1
            have hjeq := nodup_getElem_inj hnd ⟨j.val, by omega⟩ ⟨i.val + 1, by omega⟩ hveq
            have hjval : j.val = i.val + 1 := congrArg Fin.val hjeq
            have hceq := hex _ _ _ _ (by simpa [hjval] using huv') he1
            exact ⟨hil, hjval, hceq.symm⟩
          · have hieq : i.val = vs.length - 1 := by omega
            have hno := hvsLast_sink (vs[j.val]'(by omega)) c
            have hidx : vs[i.val]'(by omega) = vs[vs.length - 1]'(by omega) := by
              simp only [hieq]
            rw [hidx] at huv'
            exact False.elim (hno huv')
        · rintro ⟨hi, hj, hc⟩
          rw [← hinvIdx u, ← hinvIdx v]
          have he := hedges (invIdx u).val hi
          have hveq : vs[(invIdx v).val]'(by omega) = vs[(invIdx u).val + 1]'(by omega) := by
            simp only [hj]
          rw [hveq, ← hc]
          exact he
      map_label := fun u => by
        simp only [FinGraph.stringGraph, l]
        rw [hinvIdx u]
    }⟩⟩
  · rintro ⟨w, l, ⟨iso⟩⟩
    refine (graphIso_evalClosed_iff iso stringFormula_closed).mpr ?_
    let sg := FinGraph.stringGraph w l
    unfold stringFormula evalClosed
    simp only [eval_conj, eval, eval_allNode, eval_imp]
    have hsg_first : forall (rho : Valuation sg) (x : FVar),
        rho.fn x = ⟨0, Nat.zero_lt_succ w.length⟩ ->
        eval sg rho (firstNode FinAlpha.univ x) := by
      intro rho x hx
      refine (eval_firstNode rho FinAlpha.univ x).mpr ⟨?_, ?_⟩
      · intro y c _ ⟨_, h1, _⟩; rw [hx] at h1; simp at h1
      · intro z hz
        rw [hx]
        apply Fin.ext
        by_cases hnz : z.val = 0
        · exact hnz
        · have hlt : z.val - 1 < w.length := by have := z.isLt; omega
          exact False.elim (hz ⟨z.val - 1, by omega⟩ (w[z.val - 1]'hlt) (FinAlpha.mem_univ _)
            ⟨hlt, by simp; omega, rfl⟩)
    have hsg_last : forall (rho : Valuation sg) (x : FVar),
        rho.fn x = ⟨w.length, Nat.lt_succ_self w.length⟩ ->
        eval sg rho (lastNode FinAlpha.univ x) := by
      intro rho x hx
      refine (eval_lastNode rho FinAlpha.univ x).mpr ⟨?_, ?_⟩
      · intro y c _ ⟨hlt, _, _⟩; rw [hx] at hlt; simp at hlt
      · intro z hz
        rw [hx]
        apply Fin.ext
        by_cases hnz : z.val = w.length
        · exact hnz
        · have hlt : z.val < w.length := by have := z.isLt; omega
          exact False.elim (hz ⟨z.val + 1, by omega⟩ (w[z.val]'hlt) (FinAlpha.mem_univ _)
            ⟨hlt, rfl, rfl⟩)
    refine ⟨⟨⟨0, Nat.zero_lt_succ _⟩,
        hsg_first ((defaultValuation sg).updN 0 ⟨0, Nat.zero_lt_succ w.length⟩) 0 rfl⟩,
      ⟨⟨w.length, Nat.lt_succ_self _⟩,
        hsg_last ((defaultValuation sg).updN 0 ⟨w.length, Nat.lt_succ_self w.length⟩) 0 rfl⟩,
      ?_, ?_, ?_⟩
    · intro x
      constructor
      · refine (eval_succLe1 _ FinAlpha.univ 0).mpr ?_
        intro y z c1 c2 _ _ ⟨_, hy, _⟩ ⟨_, hz, _⟩
        apply Fin.ext; simp only [Valuation.updN, ite_true] at hy hz; omega
      · refine (eval_predLe1 _ FinAlpha.univ 0).mpr ?_
        intro y z c1 c2 _ _ ⟨_, hy, _⟩ ⟨_, hz, _⟩
        apply Fin.ext; simp only [Valuation.updN, ite_true] at hy hz; omega
    · intro x y
      refine (eval_exclusiveEdge _ 0 1).mpr ?_
      intro c1 c2 ⟨_, _, hc1⟩ ⟨_, _, hc2⟩
      rw [← hc1, ← hc2]
    · intro x y z ⟨hx, hz⟩
      have hx0 : x = ⟨0, Nat.zero_lt_succ _⟩ := by
        have hx' := (eval_firstNode _ FinAlpha.univ 0).mp hx
        have := hx'.2 ⟨0, Nat.zero_lt_succ _⟩ (fun _ _ _ ⟨_, h1, _⟩ => by simp at h1)
        simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
          (by decide : Not ((0 : FVar) = 2)), ite_false] at this
        exact this.symm
      have hz0 : z = ⟨w.length, Nat.lt_succ_self _⟩ := by
        have hz' := (eval_lastNode _ FinAlpha.univ 2).mp hz
        have := hz'.2 ⟨w.length, Nat.lt_succ_self _⟩ (fun _ _ _ ⟨hlt, _, _⟩ => by simp at hlt)
        simp only [Valuation.updN, ite_true] at this
        exact this.symm
      rw [eval_pathList, eval_pathList]
      simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
        (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((1 : FVar) = 2)), ite_false]
      rw [hx0, hz0]
      constructor
      · intro S hcl hS0
        suffices hall : forall k (hk : k <= w.length), S ⟨k, Nat.lt_succ_of_le hk⟩ from
          hall y.val (Nat.le_of_lt_succ y.isLt)
        intro k
        induction k with
        | zero => intro _; exact hS0
        | succ k ih =>
            intro hk
            have hk' : k < w.length := hk
            exact hcl ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk')⟩ ⟨k + 1, Nat.lt_succ_of_le hk⟩
              ⟨w[k]'hk', FinAlpha.mem_univ _, ⟨hk', rfl, rfl⟩⟩ (ih (Nat.le_of_lt hk'))
      · intro S hcl hSy
        suffices hdown : forall d (i : Nat) (hi : i <= w.length), w.length - i = d ->
            S ⟨i, Nat.lt_succ_of_le hi⟩ -> S ⟨w.length, Nat.lt_succ_self _⟩ from
          hdown (w.length - y.val) y.val (Nat.le_of_lt_succ y.isLt) rfl hSy
        intro d
        induction d with
        | zero =>
            intro i hi hdiff hSi
            have hieq : i = w.length := by omega
            subst hieq; exact hSi
        | succ d ih =>
            intro i hi hdiff hSi
            have hlt : i < w.length := by omega
            have hnext : S ⟨i + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hlt)⟩ :=
              hcl ⟨i, Nat.lt_succ_of_le hi⟩ ⟨i + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hlt)⟩
                ⟨w[i]'hlt, FinAlpha.mem_univ _, ⟨hlt, rfl, rfl⟩⟩ hSi
            exact ih (i + 1) (Nat.succ_le_of_lt hlt) (by omega) hnext

/-- Corollary of Example 2.1 for node-unlabeled `edGr` string graphs over `({*}, Gamma)`. -/
theorem evalClosed_stringFormula_edGr_iff {Gamma : Type} [FinAlpha Gamma] [DecidableEq Gamma]
    (g : FinGraph Unit Gamma) :
    evalClosed (stringFormula : MSOFormula Unit Gamma) g <->
      exists w : List Gamma, Nonempty (GraphIso g (edGr w)) := by
  rw [evalClosed_stringFormula_iff]
  constructor
  · rintro ⟨w, _, ⟨iso⟩⟩
    exact ⟨w, ⟨{
      toFun := iso.toFun
      invFun := iso.invFun
      left_inv := iso.left_inv
      right_inv := iso.right_inv
      map_edge := iso.map_edge
      map_label := fun _ => rfl
    }⟩⟩
  · rintro ⟨w, ⟨iso⟩⟩
    exact ⟨w, fun _ => (), ⟨iso⟩⟩

end PNP.Engelfriet20
