/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Finite Graphs and Monadic Second-Order Logic Core (`Engelfriet20MSOFormulaCore`)

Self-contained zero-Mathlib foundations for finite nonempty loopless multigraphs and monadic
second-order logic `MSOL(Sigma, Gamma)` following Section 2.1 and Section 2.2 of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **Finite Alphabets and Vertex Lists (`FinAlpha`, `FinList`):**
   - List-enumerable finite types and nonempty finite vertex lists without Mathlib `Fintype`.
2. **Finite Loopless Graphs (`FinGraph`, `GraphIso`, `AbstractGraph`, `EdgeEquiv`):**
   - Nonempty finite loopless labeled multigraphs, induced subgraphs `g[S]`, edge relabeling,
     canonical string graphs `edGr` and `ndGr`, isomorphism quotients, and `Delta`-equivalence.
3. **Monadic Second-Order Logic (`MSOFormula`, `relativize`, `mapEdge`):**
   - Syntax, valuations, free/all-variable tracking, coincidence, `GraphIso` invariance,
     Boolean/quantifier/reachability macros, relativization `phi|_Y`, and edge relabeling.
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

/-! ## Section 1: Finite Alphabets, Lists, and Finite Enumerations -/

/-- Finite list-enumerable type without Mathlib `Fintype`. -/
class FinAlpha (alpha : Type) where
  -- Exhaustive list of all elements of `alpha`.
  univ : List alpha
  -- Duplicate-freedom of `univ`.
  nodup_univ : univ.Nodup
  -- Exhaustiveness of `univ`.
  mem_univ : forall a : alpha, Membership.mem univ a

/-- Helper for `List.Nodup` under `List.map` by an injective function. -/
private theorem nodup_map_inj {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall a1 a2, f a1 = f a2 -> a1 = a2) :
    forall {xs : List alpha}, xs.Nodup -> (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hc := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, nodup_map_inj hinj hc.2⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨y, hy, hyEq⟩
      exact hc.1 (hinj y x hyEq ▸ hy)

/-- Helper for `List.Nodup` under `List.flatMap` with pairwise disjoint mapped lists. -/
private theorem nodup_flatMap_disjoint {alpha beta : Type} (f : alpha -> List beta)
    (hndf : forall a, (f a).Nodup)
    (hdisj : forall a1 a2 b, Membership.mem (f a1) b -> Membership.mem (f a2) b -> a1 = a2) :
    forall {xs : List alpha}, xs.Nodup -> (xs.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hc := List.nodup_cons.mp hnd
      have ih := nodup_flatMap_disjoint f hndf hdisj hc.2
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨hndf x, ih, ?_⟩
      intro b hb1 c hc2 heq
      subst heq
      rcases List.mem_flatMap.mp hc2 with ⟨y, hy, hyb⟩
      have hxy := hdisj x y b hb1 hyb
      subst hxy
      exact hc.1 hy

/-- `FinAlpha` instance for `Unit`. -/
instance instFinAlphaUnit : FinAlpha Unit where
  univ := [()]
  nodup_univ := by decide
  mem_univ a := by cases a; exact List.mem_singleton.mpr rfl

/-- `FinAlpha` instance for `Empty`. -/
instance instFinAlphaEmpty : FinAlpha Empty where
  univ := []
  nodup_univ := List.nodup_nil
  mem_univ a := nomatch a

/-- `FinAlpha` instance for `Bool`. -/
instance instFinAlphaBool : FinAlpha Bool where
  univ := [false, true]
  nodup_univ := by decide
  mem_univ a := by cases a <;> decide

/-- `FinAlpha` instance for `Fin n`. -/
instance instFinAlphaFin (n : Nat) : FinAlpha (Fin n) where
  univ := List.finRange n
  nodup_univ := List.nodup_finRange n
  mem_univ a := List.mem_finRange a

/-- `FinAlpha` instance for `Option alpha`. -/
instance instFinAlphaOption {alpha : Type} [FinAlpha alpha] : FinAlpha (Option alpha) where
  univ := none :: (FinAlpha.univ : List alpha).map some
  nodup_univ := by
    refine List.nodup_cons.mpr ⟨?_, nodup_map_inj (fun _ _ h => Option.some.inj h) FinAlpha.nodup_univ⟩
    intro h
    rcases List.mem_map.mp h with ⟨_, _, hne⟩
    cases hne
  mem_univ a := by
    cases a with
    | none => exact List.mem_cons_self
    | some x => exact List.mem_cons_of_mem none (List.mem_map.mpr ⟨x, FinAlpha.mem_univ x, rfl⟩)

/-- `FinAlpha` instance for `Sum alpha beta`. -/
instance instFinAlphaSum {alpha beta : Type} [FinAlpha alpha] [FinAlpha beta] :
    FinAlpha (Sum alpha beta) where
  univ := (FinAlpha.univ : List alpha).map Sum.inl ++ (FinAlpha.univ : List beta).map Sum.inr
  nodup_univ := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact nodup_map_inj (fun _ _ h => Sum.inl.inj h) FinAlpha.nodup_univ
    · exact nodup_map_inj (fun _ _ h => Sum.inr.inj h) FinAlpha.nodup_univ
    · intro x hx y hy heq
      subst heq
      rcases List.mem_map.mp hx with ⟨_, _, hx⟩
      rcases List.mem_map.mp hy with ⟨_, _, hy⟩
      rw [← hx] at hy
      cases hy
  mem_univ x := by
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, FinAlpha.mem_univ a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, FinAlpha.mem_univ b, rfl⟩)

/-- `FinAlpha` instance for `Prod alpha beta`. -/
instance instFinAlphaProd {alpha beta : Type} [FinAlpha alpha] [FinAlpha beta] :
    FinAlpha (Prod alpha beta) where
  univ := (FinAlpha.univ : List alpha).flatMap
    (fun a => (FinAlpha.univ : List beta).map (fun b => (a, b)))
  nodup_univ := by
    refine nodup_flatMap_disjoint _ ?_ ?_ FinAlpha.nodup_univ
    · intro a
      exact nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) FinAlpha.nodup_univ
    · intro a1 a2 p h1 h2
      rcases List.mem_map.mp h1 with ⟨b1, _, h1⟩
      rcases List.mem_map.mp h2 with ⟨b2, _, h2⟩
      rw [← h1] at h2
      exact (Prod.mk.inj h2).1.symm
  mem_univ p := by
    refine List.mem_flatMap.mpr ⟨p.1, FinAlpha.mem_univ p.1, ?_⟩
    exact List.mem_map.mpr ⟨p.2, FinAlpha.mem_univ p.2, by cases p; rfl⟩

/-- `FinAlpha` instance for dependent pair `(a : alpha) x beta a`. -/
instance instFinAlphaSigma {alpha : Type} {beta : alpha -> Type}
    [FinAlpha alpha] [forall a, FinAlpha (beta a)] :
    FinAlpha (Sigma beta) where
  univ := (FinAlpha.univ : List alpha).flatMap
    (fun a => (FinAlpha.univ : List (beta a)).map (fun b => Sigma.mk a b))
  nodup_univ := by
    refine nodup_flatMap_disjoint _ ?_ ?_ FinAlpha.nodup_univ
    · intro a
      refine nodup_map_inj ?_ (FinAlpha.nodup_univ (alpha := beta a))
      intro b1 b2 h
      cases h
      rfl
    · intro a1 a2 p h1 h2
      rcases List.mem_map.mp h1 with ⟨b1, _, h1⟩
      rcases List.mem_map.mp h2 with ⟨b2, _, h2⟩
      rw [← h1] at h2
      cases h2
      rfl
  mem_univ p := by
    refine List.mem_flatMap.mpr ⟨p.1, FinAlpha.mem_univ p.1, ?_⟩
    exact List.mem_map.mpr ⟨p.2, FinAlpha.mem_univ p.2, by cases p; rfl⟩

/-- Nonempty finite list enumeration of a node type `V`. -/
structure FinList (V : Type) where
  -- List of all elements of `V`.
  elems : List V
  -- Duplicate-freedom of `elems`.
  nodup : elems.Nodup
  -- Exhaustiveness of `elems`.
  complete : forall v : V, Membership.mem elems v
  -- Nonemptiness witness.
  nonempty_witness : V

/-- A `FinList V` guarantees `Nonempty V`. -/
theorem FinList.nonempty {V : Type} (fv : FinList V) : Nonempty V :=
  ⟨fv.nonempty_witness⟩

/-- Canonical `FinList (Fin (n + 1))`. -/
def finListFinSucc (n : Nat) : FinList (Fin (n + 1)) where
  elems := List.finRange (n + 1)
  nodup := List.nodup_finRange (n + 1)
  complete a := List.mem_finRange a
  nonempty_witness := ⟨0, Nat.zero_lt_succ n⟩

-- Subtype list-filtering helper preserving `Nodup` and membership.
private noncomputable def filterSubtypeList {V : Type} (P : V -> Prop) :
    List V -> List { v : V // P v }
  | [] => []
  | v :: vs =>
      let rest := filterSubtypeList P vs
      open Classical in
      if hv : P v then ⟨v, hv⟩ :: rest else rest

private theorem mem_filterSubtypeList {V : Type} (P : V -> Prop) :
    forall (xs : List V) (u : { v : V // P v }),
      Membership.mem (filterSubtypeList P xs) u <-> Membership.mem xs u.1
  | [], u => by simp [filterSubtypeList]
  | v :: vs, u => by
      simp only [filterSubtypeList]
      by_cases hv : P v
      · simp only [hv, dite_true, List.mem_cons]
        constructor
        · intro h
          cases h with
          | inl heq => subst heq; exact Or.inl rfl
          | inr hm => exact Or.inr ((mem_filterSubtypeList P vs u).mp hm)
        · intro h
          cases h with
          | inl heq =>
              left
              cases u
              simp only at heq
              subst heq
              rfl
          | inr hm => exact Or.inr ((mem_filterSubtypeList P vs u).mpr hm)
      · simp only [hv, dite_false, List.mem_cons]
        constructor
        · intro hm
          exact Or.inr ((mem_filterSubtypeList P vs u).mp hm)
        · intro h
          cases h with
          | inl heq => exact False.elim (hv (heq ▸ u.2))
          | inr hm => exact (mem_filterSubtypeList P vs u).mpr hm

private theorem nodup_filterSubtypeList {V : Type} (P : V -> Prop) :
    forall {xs : List V}, xs.Nodup -> (filterSubtypeList P xs).Nodup
  | [], _ => List.nodup_nil
  | v :: vs, hnd => by
      have hc := List.nodup_cons.mp hnd
      have ih := nodup_filterSubtypeList P hc.2
      simp only [filterSubtypeList]
      by_cases hv : P v
      · simp only [hv, dite_true]
        refine List.nodup_cons.mpr ⟨?_, ih⟩
        intro hm
        exact hc.1 ((mem_filterSubtypeList P vs ⟨v, hv⟩).mp hm)
      · simp only [hv, dite_false]
        exact ih

/-- Restricted `FinList` on a nonempty subset `{ v : V // P v }`. -/
noncomputable def FinList.subtype {V : Type} (fv : FinList V) (P : V -> Prop)
    (hne : exists v : V, P v) : FinList { v : V // P v } where
  elems := filterSubtypeList P fv.elems
  nodup := nodup_filterSubtypeList P fv.nodup
  complete u := (mem_filterSubtypeList P fv.elems u).mpr (fv.complete u.1)
  nonempty_witness :=
    let w := Classical.choose hne
    ⟨w, Classical.choose_spec hne⟩

/-- Disjoint-union `FinList` over `(i : Fin (n + 1)) x V_i`. -/
def FinList.sigmaFinSucc {n : Nat} {V : Fin (n + 1) -> Type}
    (fv : forall i, FinList (V i)) : FinList (Sigma V) where
  elems := (List.finRange (n + 1)).flatMap (fun i => (fv i).elems.map (fun v => Sigma.mk i v))
  nodup := by
    refine nodup_flatMap_disjoint _ ?_ ?_ (List.nodup_finRange (n + 1))
    · intro i
      refine nodup_map_inj ?_ (fv i).nodup
      intro v1 v2 h
      cases h
      rfl
    · intro i1 i2 p h1 h2
      rcases List.mem_map.mp h1 with ⟨v1, _, h1⟩
      rcases List.mem_map.mp h2 with ⟨v2, _, h2⟩
      rw [← h1] at h2
      cases h2
      rfl
  complete p := by
    refine List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1, ?_⟩
    exact List.mem_map.mpr ⟨p.2, (fv p.1).complete p.2, by cases p; rfl⟩
  nonempty_witness := ⟨⟨0, Nat.zero_lt_succ n⟩, (fv ⟨0, Nat.zero_lt_succ n⟩).nonempty_witness⟩

/-- Disjoint-union `FinList` over `Sum V1 V2`. -/
def FinList.sum {V1 V2 : Type} (f1 : FinList V1) (f2 : FinList V2) : FinList (Sum V1 V2) where
  elems := f1.elems.map Sum.inl ++ f2.elems.map Sum.inr
  nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact nodup_map_inj (fun _ _ h => Sum.inl.inj h) f1.nodup
    · exact nodup_map_inj (fun _ _ h => Sum.inr.inj h) f2.nodup
    · intro x hx y hy heq
      subst heq
      rcases List.mem_map.mp hx with ⟨_, _, hx⟩
      rcases List.mem_map.mp hy with ⟨_, _, hy⟩
      rw [← hx] at hy
      cases hy
  complete x := by
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, f1.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, f2.complete b, rfl⟩)
  nonempty_witness := Sum.inl f1.nonempty_witness

/-- Pigeonhole length bound for duplicate-free sublists. -/
theorem nodup_length_le_of_subset {alpha : Type} :
    forall (xs ys : List alpha), xs.Nodup ->
      (forall a, Membership.mem xs a -> Membership.mem ys a) -> xs.length <= ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      have hc := List.nodup_cons.mp hnd
      have hxy : Membership.mem ys x := hsub x List.mem_cons_self
      classical
      have hle := nodup_length_le_of_subset xs (ys.erase x) hc.2 (fun a ha => by
        have hne : Not (a = x) := fun heq => hc.1 (heq ▸ ha)
        exact (List.mem_erase_of_ne hne).mpr (hsub a (List.mem_cons_of_mem x ha)))
      have hlen : (ys.erase x).length + 1 = ys.length := by
        have h1 : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hxy
        have hpos : 0 < ys.length := List.length_pos_of_mem hxy
        omega
      simp only [List.length_cons]
      omega

/-- Injection property for `getElem` on `Nodup` lists. -/
theorem nodup_getElem_inj {alpha : Type} :
    forall {xs : List alpha}, xs.Nodup ->
      forall (i j : Fin xs.length), xs[i.val]'i.isLt = xs[j.val]'j.isLt -> i = j
  | [], _, i, _, _ => nomatch i
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | _ :: _, hnd, ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hc.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)))
  | _ :: _, hnd, ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      exact False.elim (hc.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)))
  | _ :: _, hnd, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
      have hc := List.nodup_cons.mp hnd
      simp only [List.getElem_cons_succ] at heq
      have hsub := nodup_getElem_inj hc.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩ heq
      exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hsub))

/-! ## Section 2: Finite Loopless Graphs, Isomorphisms, and `AbstractGraph` -/

/-- Finite nonempty loopless edge-labeled multigraph over node alphabet `Sigma` and
edge alphabet `Gamma` (Section 2.2). Multiple edges between the same pair of nodes are
permitted provided they carry distinct edge labels. -/
structure FinGraph (Sigma Gamma : Type) where
  -- Underlying carrier type of graph vertices.
  V : Type
  -- Witness that `V` is finite and nonempty.
  finV : FinList V
  -- Directed edge relation `(u, gamma, v)`.
  edge : V -> Gamma -> V -> Prop
  -- Absence of self-loops (`u != v` for every edge `(u, gamma, v)`).
  loopless : forall u g, Not (edge u g u)
  -- Node-labeling function `l : V -> Sigma`.
  label : V -> Sigma

/-- Every `FinGraph` has a nonempty vertex set. -/
theorem FinGraph.nonempty {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) : Nonempty g.V :=
  g.finV.nonempty

/-- Induced subgraph `g[S]` on a nonempty subset `S : g.V -> Prop`. -/
noncomputable def FinGraph.inducedSubgraph {Sigma Gamma : Type} (g : FinGraph Sigma Gamma)
    (S : g.V -> Prop) (hne : exists v : g.V, S v) : FinGraph Sigma Gamma where
  V := { v : g.V // S v }
  finV := g.finV.subtype S hne
  edge u c v := g.edge u.1 c v.1
  loopless u c := g.loopless u.1 c
  label u := g.label u.1

/-- Edge-label renaming `lambda_f(g)` mapping every `gamma`-edge to `f gamma`. -/
def FinGraph.relabelEdge {Sigma Gamma Gamma' : Type} (f : Gamma -> Gamma')
    (g : FinGraph Sigma Gamma) : FinGraph Sigma Gamma' where
  V := g.V
  finV := g.finV
  edge u c' v := exists c, g.edge u c v /\ f c = c'
  loopless u _ h := by
    rcases h with ⟨c, he, _⟩
    exact g.loopless u c he
  label := g.label

/-- Concrete string graph for `w : List Gamma` with node labeling `l : Fin (w.length + 1) -> Sigma`. -/
def FinGraph.stringGraph {Sigma Gamma : Type} (w : List Gamma)
    (l : Fin (w.length + 1) -> Sigma) : FinGraph Sigma Gamma where
  V := Fin (w.length + 1)
  finV := finListFinSucc w.length
  edge u c v := exists h : u.val < w.length, v.val = u.val + 1 /\ w[u.val]'h = c
  loopless u c h := by
    rcases h with ⟨_, hv, _⟩
    omega
  label := l

/-- Canonical edge-labeled string graph `ed-gr(w)` over `({*}, Gamma)` (Section 2.3). -/
def edGr {Gamma : Type} (w : List Gamma) : FinGraph Unit Gamma :=
  FinGraph.stringGraph w (fun _ => ())

/-- Canonical node-labeled string graph `nd-gr(w)` over `(Sigma, {*})` for nonempty `w` (Section 2.3). -/
def ndGr {Sigma : Type} (w : List Sigma) (hne : 0 < w.length) : FinGraph Sigma Unit where
  V := Fin w.length
  finV := {
    elems := List.finRange w.length
    nodup := List.nodup_finRange w.length
    complete := List.mem_finRange
    nonempty_witness := ⟨0, hne⟩
  }
  edge u _ v := v.val = u.val + 1
  loopless u _ h := by omega
  label u := w[u.val]'u.isLt

/-- Explicit isomorphism between two concrete graphs `g1` and `g2`. -/
structure GraphIso {Sigma Gamma : Type} (g1 g2 : FinGraph Sigma Gamma) where
  -- Forward vertex bijection.
  toFun : g1.V -> g2.V
  -- Inverse vertex bijection.
  invFun : g2.V -> g1.V
  -- Left inverse identity.
  left_inv : forall u : g1.V, invFun (toFun u) = u
  -- Right inverse identity.
  right_inv : forall v : g2.V, toFun (invFun v) = v
  -- Preservation and reflection of edges.
  map_edge : forall u c v, g1.edge u c v <-> g2.edge (toFun u) c (toFun v)
  -- Preservation of node labels.
  map_label : forall u, g2.label (toFun u) = g1.label u

/-- Reflexivity of `GraphIso`. -/
def GraphIso.refl {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) : GraphIso g g where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_edge _ _ _ := Iff.rfl
  map_label _ := rfl

/-- Symmetry of `GraphIso`. -/
def GraphIso.symm {Sigma Gamma : Type} {g1 g2 : FinGraph Sigma Gamma}
    (iso : GraphIso g1 g2) : GraphIso g2 g1 where
  toFun := iso.invFun
  invFun := iso.toFun
  left_inv := iso.right_inv
  right_inv := iso.left_inv
  map_edge u c v := by
    constructor
    · intro h
      have h' := (iso.map_edge (iso.invFun u) c (iso.invFun v)).mpr
      rw [iso.right_inv u, iso.right_inv v] at h'
      exact h' h
    · intro h
      have h' := (iso.map_edge (iso.invFun u) c (iso.invFun v)).mp h
      rw [iso.right_inv u, iso.right_inv v] at h'
      exact h'
  map_label v := by
    have h := iso.map_label (iso.invFun v)
    rw [iso.right_inv v] at h
    exact h.symm

/-- Transitivity of `GraphIso`. -/
def GraphIso.trans {Sigma Gamma : Type} {g1 g2 g3 : FinGraph Sigma Gamma}
    (iso1 : GraphIso g1 g2) (iso2 : GraphIso g2 g3) : GraphIso g1 g3 where
  toFun u := iso2.toFun (iso1.toFun u)
  invFun w := iso1.invFun (iso2.invFun w)
  left_inv u := by simp [iso2.left_inv, iso1.left_inv]
  right_inv w := by simp [iso1.right_inv, iso2.right_inv]
  map_edge u c v := (iso1.map_edge u c v).trans (iso2.map_edge (iso1.toFun u) c (iso1.toFun v))
  map_label u := (iso2.map_label (iso1.toFun u)).trans (iso1.map_label u)

/-- `GraphIso` lifts across `FinGraph.relabelEdge`. -/
def GraphIso.relabelEdge {Sigma Gamma Gamma' : Type} {g1 g2 : FinGraph Sigma Gamma}
    (f : Gamma -> Gamma') (iso : GraphIso g1 g2) :
    GraphIso (g1.relabelEdge f) (g2.relabelEdge f) where
  toFun := iso.toFun
  invFun := iso.invFun
  left_inv := iso.left_inv
  right_inv := iso.right_inv
  map_edge u c' v := by
    simp only [FinGraph.relabelEdge]
    constructor
    · rintro ⟨c, hc, hfc⟩; exact ⟨c, (iso.map_edge u c v).mp hc, hfc⟩
    · rintro ⟨c, hc, hfc⟩; exact ⟨c, (iso.map_edge u c v).mpr hc, hfc⟩
  map_label := iso.map_label

/-- `Setoid` on `FinGraph Sigma Gamma` induced by existence of a `GraphIso`. -/
def graphIsoSetoid (Sigma Gamma : Type) : Setoid (FinGraph Sigma Gamma) where
  r g1 g2 := Nonempty (GraphIso g1 g2)
  iseqv := {
    refl := fun g => ⟨GraphIso.refl g⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩
  }

/-- Abstract graph over `(Sigma, Gamma)`: isomorphism class of `FinGraph Sigma Gamma`. -/
abbrev AbstractGraph (Sigma Gamma : Type) : Type 1 :=
  Quotient (graphIsoSetoid Sigma Gamma)

/-- `Delta`-equivalence `u ===_Delta v` (Section 2.2): `u` and `v` have identical incoming
and outgoing neighbors for every edge label `d` satisfying `Delta d`. -/
def EdgeEquiv {Sigma Gamma : Type} (Delta : Gamma -> Prop) (g : FinGraph Sigma Gamma)
    (u v : g.V) : Prop :=
  forall d, Delta d ->
    (forall w, g.edge w d u <-> g.edge w d v) /\
    (forall w, g.edge u d w <-> g.edge v d w)

/-- Reflexivity of `EdgeEquiv`. -/
theorem edgeEquiv_refl {Sigma Gamma : Type} {Delta : Gamma -> Prop}
    {g : FinGraph Sigma Gamma} (u : g.V) : EdgeEquiv Delta g u u :=
  fun _ _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Symmetry of `EdgeEquiv`. -/
theorem edgeEquiv_symm {Sigma Gamma : Type} {Delta : Gamma -> Prop}
    {g : FinGraph Sigma Gamma} {u v : g.V} (h : EdgeEquiv Delta g u v) :
    EdgeEquiv Delta g v u :=
  fun d hd => ⟨fun w => (h d hd).1 w |>.symm, fun w => (h d hd).2 w |>.symm⟩

/-- Transitivity of `EdgeEquiv`. -/
theorem edgeEquiv_trans {Sigma Gamma : Type} {Delta : Gamma -> Prop}
    {g : FinGraph Sigma Gamma} {u v w : g.V}
    (h1 : EdgeEquiv Delta g u v) (h2 : EdgeEquiv Delta g v w) :
    EdgeEquiv Delta g u w :=
  fun d hd => ⟨fun z => ((h1 d hd).1 z).trans ((h2 d hd).1 z),
               fun z => ((h1 d hd).2 z).trans ((h2 d hd).2 z)⟩

/-- No `Delta`-edges can run between `Delta`-equivalent nodes (by looplessness). -/
theorem edgeEquiv_no_edge {Sigma Gamma : Type} {Delta : Gamma -> Prop}
    {g : FinGraph Sigma Gamma} {u v : g.V} {d : Gamma}
    (heq : EdgeEquiv Delta g u v) (hd : Delta d) : Not (g.edge u d v) := by
  intro hedge
  have hvv := ((heq d hd).2 v).mp hedge
  exact g.loopless v d hvv

/-- `EdgeEquiv` is a congruence with respect to `Delta`-edges. -/
theorem edgeEquiv_congr {Sigma Gamma : Type} {Delta : Gamma -> Prop}
    {g : FinGraph Sigma Gamma} {u u' v v' : g.V} {d : Gamma}
    (hd : Delta d) (hedge : g.edge u d v)
    (hu : EdgeEquiv Delta g u u') (hv : EdgeEquiv Delta g v v') :
    g.edge u' d v' := by
  have h1 := ((hu d hd).2 v).mp hedge
  exact ((hv d hd).1 u').mp h1

/-! ## Section 3: Monadic Second-Order Logic `MSOL(Sigma, Gamma)` -/

/-- First-order node variable identifier. -/
abbrev FVar : Type := Nat

/-- Second-order node-set variable identifier. -/
abbrev SVar : Type := Nat

/-- Monadic second-order logic formulas `MSOL(Sigma, Gamma)` (Section 2.2). -/
inductive MSOFormula (Sigma Gamma : Type) : Type where
  -- Node label test `lab_sigma(x)`.
  | lab : Sigma -> FVar -> MSOFormula Sigma Gamma
  -- Directed labeled edge test `edge_gamma(x, y)`.
  | edge : Gamma -> FVar -> FVar -> MSOFormula Sigma Gamma
  -- Membership test `x in X`.
  | mem : FVar -> SVar -> MSOFormula Sigma Gamma
  -- Boolean negation `not phi`.
  | neg : MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma
  -- Boolean disjunction `phi or psi`.
  | disj : MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma
  -- First-order existential node quantifier `exists x. phi`.
  | exNode : FVar -> MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma
  -- Second-order existential node-set quantifier `exists X. phi`.
  | exSet : SVar -> MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma

/-- Valuation assigning nodes to `FVar` and node subsets to `SVar` on `g`. -/
structure Valuation {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) where
  -- Node variable assignment.
  fn : FVar -> g.V
  -- Node-set variable assignment.
  fs : SVar -> g.V -> Prop

/-- Update node variable `x` in valuation `rho`. -/
def Valuation.updN {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    (rho : Valuation g) (x : FVar) (u : g.V) : Valuation g :=
  { rho with fn := fun y => if y = x then u else rho.fn y }

/-- Update node-set variable `X` in valuation `rho`. -/
def Valuation.updS {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    (rho : Valuation g) (X : SVar) (S : g.V -> Prop) : Valuation g :=
  { rho with fs := fun Y => if Y = X then S else rho.fs Y }

/-- Default dummy valuation on `g` (used for closed formulas). -/
def defaultValuation {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) : Valuation g where
  fn _ := g.finV.nonempty_witness
  fs _ _ := False

/-- Satisfaction relation `(g, rho) |= phi` for `MSOL(Sigma, Gamma)`. -/
def eval {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) :
    Valuation g -> MSOFormula Sigma Gamma -> Prop
  | rho, .lab s x => g.label (rho.fn x) = s
  | rho, .edge c x y => g.edge (rho.fn x) c (rho.fn y)
  | rho, .mem x X => rho.fs X (rho.fn x)
  | rho, .neg phi => Not (eval g rho phi)
  | rho, .disj phi psi => eval g rho phi \/ eval g rho psi
  | rho, .exNode x phi => exists u : g.V, eval g (rho.updN x u) phi
  | rho, .exSet X phi => exists S : g.V -> Prop, eval g (rho.updS X S) phi

/-- Satisfaction `g |= phi` for a closed formula `phi` (evaluated under `defaultValuation`). -/
def evalClosed {Sigma Gamma : Type} (phi : MSOFormula Sigma Gamma)
    (g : FinGraph Sigma Gamma) : Prop :=
  eval g (defaultValuation g) phi

/-- List of free first-order variables in `phi`. -/
def FreeF {Sigma Gamma : Type} : MSOFormula Sigma Gamma -> List FVar
  | .lab _ x => [x]
  | .edge _ x y => [x, y]
  | .mem x _ => [x]
  | .neg phi => FreeF phi
  | .disj phi psi => FreeF phi ++ FreeF psi
  | .exNode x phi => (FreeF phi).filter (fun z => z != x)
  | .exSet _ phi => FreeF phi

/-- List of free second-order variables in `phi`. -/
def FreeS {Sigma Gamma : Type} : MSOFormula Sigma Gamma -> List SVar
  | .lab _ _ => []
  | .edge _ _ _ => []
  | .mem _ X => [X]
  | .neg phi => FreeS phi
  | .disj phi psi => FreeS phi ++ FreeS psi
  | .exNode _ phi => FreeS phi
  | .exSet X phi => (FreeS phi).filter (fun Z => Z != X)

/-- List of all (free or bound) first-order variables appearing in `phi`. -/
def AllF {Sigma Gamma : Type} : MSOFormula Sigma Gamma -> List FVar
  | .lab _ x => [x]
  | .edge _ x y => [x, y]
  | .mem x _ => [x]
  | .neg phi => AllF phi
  | .disj phi psi => AllF phi ++ AllF psi
  | .exNode x phi => x :: AllF phi
  | .exSet _ phi => AllF phi

/-- List of all (free or bound) second-order variables appearing in `phi`. -/
def AllS {Sigma Gamma : Type} : MSOFormula Sigma Gamma -> List SVar
  | .lab _ _ => []
  | .edge _ _ _ => []
  | .mem _ X => [X]
  | .neg phi => AllS phi
  | .disj phi psi => AllS phi ++ AllS psi
  | .exNode _ phi => AllS phi
  | .exSet X phi => X :: AllS phi

/-- A formula is closed if both `FreeF` and `FreeS` are empty. -/
def Closed {Sigma Gamma : Type} (phi : MSOFormula Sigma Gamma) : Prop :=
  FreeF phi = [] /\ FreeS phi = []

/-- Maximum first-order variable index appearing in `phi` (`0` if none). -/
def maxAllF {Sigma Gamma : Type} : MSOFormula Sigma Gamma -> Nat
  | .lab _ x => x
  | .edge _ x y => max x y
  | .mem x _ => x
  | .neg phi => maxAllF phi
  | .disj phi psi => max (maxAllF phi) (maxAllF psi)
  | .exNode x phi => max x (maxAllF phi)
  | .exSet _ phi => maxAllF phi

/-- Maximum second-order variable index appearing in `phi` (`0` if none). -/
def maxAllS {Sigma Gamma : Type} : MSOFormula Sigma Gamma -> Nat
  | .lab _ _ => 0
  | .edge _ _ _ => 0
  | .mem _ X => X
  | .neg phi => maxAllS phi
  | .disj phi psi => max (maxAllS phi) (maxAllS psi)
  | .exNode _ phi => maxAllS phi
  | .exSet X phi => max X (maxAllS phi)

/-- If `z` is in `FreeF phi`, then `z` is in `AllF phi`. -/
theorem mem_freeF_allF {Sigma Gamma : Type} :
    forall (phi : MSOFormula Sigma Gamma) (z : FVar),
      Membership.mem (FreeF phi) z -> Membership.mem (AllF phi) z
  | .lab _ _, _, h => h
  | .edge _ _ _, _, h => h
  | .mem _ _, _, h => h
  | .neg phi, z, h => mem_freeF_allF phi z h
  | .disj phi psi, z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (mem_freeF_allF phi z h1)
      | inr h2 => exact List.mem_append_right _ (mem_freeF_allF psi z h2)
  | .exNode x phi, z, h => by
      have hm := (List.mem_filter.mp h).1
      exact List.mem_cons_of_mem x (mem_freeF_allF phi z hm)
  | .exSet _ phi, z, h => mem_freeF_allF phi z h

/-- If `Z` is in `FreeS phi`, then `Z` is in `AllS phi`. -/
theorem mem_freeS_allS {Sigma Gamma : Type} :
    forall (phi : MSOFormula Sigma Gamma) (Z : SVar),
      Membership.mem (FreeS phi) Z -> Membership.mem (AllS phi) Z
  | .lab _ _, _, h => nomatch h
  | .edge _ _ _, _, h => nomatch h
  | .mem _ _, _, h => h
  | .neg phi, Z, h => mem_freeS_allS phi Z h
  | .disj phi psi, Z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (mem_freeS_allS phi Z h1)
      | inr h2 => exact List.mem_append_right _ (mem_freeS_allS psi Z h2)
  | .exNode _ phi, Z, h => mem_freeS_allS phi Z h
  | .exSet X phi, Z, h => by
      have hm := (List.mem_filter.mp h).1
      exact List.mem_cons_of_mem X (mem_freeS_allS phi Z hm)

/-- Every node variable in `AllF phi` is at most `maxAllF phi`. -/
theorem le_maxAllF {Sigma Gamma : Type} :
    forall (phi : MSOFormula Sigma Gamma) (z : FVar),
      Membership.mem (AllF phi) z -> z <= maxAllF phi
  | .lab _ _, _, h => by rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | .edge _ _ _, _, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_max_left _ _
      · rw [List.mem_singleton.mp h']; exact Nat.le_max_right _ _
  | .mem _ _, _, h => by rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | .neg phi, z, h => le_maxAllF phi z h
  | .disj phi psi, z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact Nat.le_trans (le_maxAllF phi z h1) (Nat.le_max_left _ _)
      | inr h2 => exact Nat.le_trans (le_maxAllF psi z h2) (Nat.le_max_right _ _)
  | .exNode x phi, z, h => by
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxAllF phi z hm) (Nat.le_max_right _ _)
  | .exSet _ phi, z, h => le_maxAllF phi z h

/-- Every set variable in `AllS phi` is at most `maxAllS phi`. -/
theorem le_maxAllS {Sigma Gamma : Type} :
    forall (phi : MSOFormula Sigma Gamma) (Z : SVar),
      Membership.mem (AllS phi) Z -> Z <= maxAllS phi
  | .lab _ _, _, h => nomatch h
  | .edge _ _ _, _, h => nomatch h
  | .mem _ _, _, h => by rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | .neg phi, Z, h => le_maxAllS phi Z h
  | .disj phi psi, Z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact Nat.le_trans (le_maxAllS phi Z h1) (Nat.le_max_left _ _)
      | inr h2 => exact Nat.le_trans (le_maxAllS psi Z h2) (Nat.le_max_right _ _)
  | .exNode _ phi, Z, h => le_maxAllS phi Z h
  | .exSet X phi, Z, h => by
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxAllS phi Z hm) (Nat.le_max_right _ _)

/-- Coincidence lemma: `eval` depends only on the valuation at free variables. -/
theorem eval_congr_free {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} :
    forall (phi : MSOFormula Sigma Gamma) {rho1 rho2 : Valuation g},
      (forall x, Membership.mem (FreeF phi) x -> rho1.fn x = rho2.fn x) ->
      (forall X, Membership.mem (FreeS phi) X -> forall u, rho1.fs X u <-> rho2.fs X u) ->
      (eval g rho1 phi <-> eval g rho2 phi)
  | .lab s x, rho1, rho2, hf, _ => by
      have hx := hf x List.mem_cons_self
      simp only [eval, hx]
  | .edge c x y, rho1, rho2, hf, _ => by
      have hx := hf x List.mem_cons_self
      have hy := hf y (List.mem_cons_of_mem x List.mem_cons_self)
      simp only [eval, hx, hy]
  | .mem x X, rho1, rho2, hf, hs => by
      have hx := hf x List.mem_cons_self
      have hX := hs X List.mem_cons_self (rho2.fn x)
      simp only [eval, hx]
      exact hX
  | .neg phi, rho1, rho2, hf, hs => by
      simp only [eval]
      exact not_congr (eval_congr_free phi hf hs)
  | .disj phi psi, rho1, rho2, hf, hs => by
      have h1 := eval_congr_free phi
        (fun x hx => hf x (List.mem_append_left _ hx))
        (fun X hX => hs X (List.mem_append_left _ hX))
      have h2 := eval_congr_free psi
        (fun x hx => hf x (List.mem_append_right _ hx))
        (fun X hX => hs X (List.mem_append_right _ hX))
      exact or_congr h1 h2
  | .exNode x phi, rho1, rho2, hf, hs => by
      simp only [eval]
      refine exists_congr (fun u => eval_congr_free phi ?_ hs)
      intro z hz
      simp only [Valuation.updN]
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [hzx, ite_false]
        exact hf z (List.mem_filter.mpr ⟨hz, by simp [hzx]⟩)
  | .exSet X phi, rho1, rho2, hf, hs => by
      simp only [eval]
      refine exists_congr (fun S => eval_congr_free phi hf ?_)
      intro Z hZ u
      simp only [Valuation.updS]
      by_cases hZX : Z = X
      · simp [hZX]
      · simp only [hZX, ite_false]
        exact hs Z (List.mem_filter.mpr ⟨hZ, by simp [hZX]⟩) u

/-- Closed formulas evaluate identically under every valuation. -/
theorem eval_closed_iff {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    {phi : MSOFormula Sigma Gamma} (hcl : Closed phi) (rho : Valuation g) :
    eval g rho phi <-> evalClosed phi g :=
  eval_congr_free phi
    (fun x hx => by rw [hcl.1] at hx; exact nomatch hx)
    (fun X hX => by rw [hcl.2] at hX; exact nomatch hX)

/-- Transporting a valuation forward along a `GraphIso`. -/
def Valuation.mapIso {Sigma Gamma : Type} {g1 g2 : FinGraph Sigma Gamma}
    (iso : GraphIso g1 g2) (rho : Valuation g1) : Valuation g2 where
  fn x := iso.toFun (rho.fn x)
  fs X v := rho.fs X (iso.invFun v)

/-- `GraphIso` preserves satisfaction of all MSO formulas. -/
theorem graphIso_eval_iff {Sigma Gamma : Type} {g1 g2 : FinGraph Sigma Gamma}
    (iso : GraphIso g1 g2) :
    forall (phi : MSOFormula Sigma Gamma) (rho : Valuation g1),
      eval g1 rho phi <-> eval g2 (rho.mapIso iso) phi
  | .lab s x, rho => by
      simp only [eval, Valuation.mapIso, iso.map_label]
  | .edge c x y, rho => by
      simp only [eval, Valuation.mapIso]
      exact iso.map_edge (rho.fn x) c (rho.fn y)
  | .mem x X, rho => by
      simp only [eval, Valuation.mapIso, iso.left_inv]
  | .neg phi, rho => not_congr (graphIso_eval_iff iso phi rho)
  | .disj phi psi, rho =>
      or_congr (graphIso_eval_iff iso phi rho) (graphIso_eval_iff iso psi rho)
  | .exNode x phi, rho => by
      simp only [eval]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨iso.toFun u, ?_⟩
        have h := (graphIso_eval_iff iso phi (rho.updN x u)).mp hu
        refine (eval_congr_free phi ?_ ?_).mp h
        · intro z _; simp only [Valuation.mapIso, Valuation.updN]; split <;> rfl
        · intro _ _ _; rfl
      · rintro ⟨v, hv⟩
        refine ⟨iso.invFun v, ?_⟩
        refine (graphIso_eval_iff iso phi (rho.updN x (iso.invFun v))).mpr ?_
        refine (eval_congr_free phi ?_ ?_).mp hv
        · intro z _; simp only [Valuation.mapIso, Valuation.updN]
          split <;> simp [iso.right_inv]
        · intro _ _ _; rfl
  | .exSet X phi, rho => by
      simp only [eval]
      constructor
      · rintro ⟨S, hS⟩
        refine ⟨fun v => S (iso.invFun v), ?_⟩
        have h := (graphIso_eval_iff iso phi (rho.updS X S)).mp hS
        refine (eval_congr_free phi ?_ ?_).mp h
        · intro _ _; rfl
        · intro Z _ v; simp only [Valuation.mapIso, Valuation.updS]; split <;> rfl
      · rintro ⟨T, hT⟩
        refine ⟨fun u => T (iso.toFun u), ?_⟩
        refine (graphIso_eval_iff iso phi (rho.updS X (fun u => T (iso.toFun u)))).mpr ?_
        refine (eval_congr_free phi ?_ ?_).mp hT
        · intro _ _; rfl
        · intro Z _ v; simp only [Valuation.mapIso, Valuation.updS]
          split <;> simp [iso.right_inv]

/-- `GraphIso` preserves `evalClosed` for closed MSO formulas. -/
theorem graphIso_evalClosed_iff {Sigma Gamma : Type} {g1 g2 : FinGraph Sigma Gamma}
    (iso : GraphIso g1 g2) {phi : MSOFormula Sigma Gamma} (hcl : Closed phi) :
    evalClosed phi g1 <-> evalClosed phi g2 := by
  have h := graphIso_eval_iff iso phi (defaultValuation g1)
  exact h.trans (eval_closed_iff hcl _)

/-- Satisfaction of a closed formula lifted to `AbstractGraph`. -/
def evalAbs {Sigma Gamma : Type} (phi : MSOFormula Sigma Gamma) (hcl : Closed phi) :
    AbstractGraph Sigma Gamma -> Prop :=
  Quotient.lift (evalClosed phi) (fun _ _ ⟨iso⟩ => propext (graphIso_evalClosed_iff iso hcl))

/-! ### Section 4: MSO Formula Macros, Relativization, and Edge Relabeling -/

/-- Closed tautology formula `true` in `MSOL(Sigma, Gamma)`. -/
def msoTrue {Sigma Gamma : Type} : MSOFormula Sigma Gamma :=
  .exNode 0 (.exSet 0 (.disj (.mem 0 0) (.neg (.mem 0 0))))

/-- Closed contradiction formula `false` in `MSOL(Sigma, Gamma)`. -/
def msoFalse {Sigma Gamma : Type} : MSOFormula Sigma Gamma :=
  .neg msoTrue

/-- Conjunction `phi /\ psi`. -/
def conj {Sigma Gamma : Type} (phi psi : MSOFormula Sigma Gamma) : MSOFormula Sigma Gamma :=
  .neg (.disj (.neg phi) (.neg psi))

/-- Implication `phi -> psi`. -/
def imp {Sigma Gamma : Type} (phi psi : MSOFormula Sigma Gamma) : MSOFormula Sigma Gamma :=
  .disj (.neg phi) psi

/-- Biconditional `phi <-> psi`. -/
def iff {Sigma Gamma : Type} (phi psi : MSOFormula Sigma Gamma) : MSOFormula Sigma Gamma :=
  conj (imp phi psi) (imp psi phi)

/-- Universal node quantifier `forall x. phi`. -/
def allNode {Sigma Gamma : Type} (x : FVar) (phi : MSOFormula Sigma Gamma) :
    MSOFormula Sigma Gamma :=
  .neg (.exNode x (.neg phi))

/-- Universal node-set quantifier `forall X. phi`. -/
def allSet {Sigma Gamma : Type} (X : SVar) (phi : MSOFormula Sigma Gamma) :
    MSOFormula Sigma Gamma :=
  .neg (.exSet X (.neg phi))

/-- Node equality macro `x = y` encoded via Leibniz second-order indiscernibility. -/
def eqNode {Sigma Gamma : Type} (x y : FVar) : MSOFormula Sigma Gamma :=
  allSet 0 (imp (.mem x 0) (.mem y 0))

/-- Node-set inclusion macro `X <= Y`. -/
def subsetSet {Sigma Gamma : Type} (X Y : SVar) : MSOFormula Sigma Gamma :=
  let z := 0
  allNode z (imp (.mem z X) (.mem z Y))

/-- Finite disjunction over a list of indices. -/
def bigOr {Sigma Gamma alpha : Type} (xs : List alpha)
    (f : alpha -> MSOFormula Sigma Gamma) : MSOFormula Sigma Gamma :=
  match xs with
  | [] => msoFalse
  | a :: rest => .disj (f a) (bigOr rest f)

/-- Finite conjunction over a list of indices. -/
def bigAnd {Sigma Gamma alpha : Type} (xs : List alpha)
    (f : alpha -> MSOFormula Sigma Gamma) : MSOFormula Sigma Gamma :=
  match xs with
  | [] => msoTrue
  | a :: rest => conj (f a) (bigAnd rest f)

/-- Semantic evaluation of `msoTrue`. -/
@[simp]
theorem eval_msoTrue {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g) :
    eval g rho msoTrue <-> True := by
  simp only [msoTrue, eval, iff_true]
  exact ⟨g.finV.nonempty_witness, fun _ => True, Or.inl True.intro⟩

/-- Semantic evaluation of `msoFalse`. -/
@[simp]
theorem eval_msoFalse {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g) :
    eval g rho msoFalse <-> False := by
  simp [msoFalse, eval]

/-- Semantic evaluation of `conj`. -/
@[simp]
theorem eval_conj {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (phi psi : MSOFormula Sigma Gamma) :
    eval g rho (conj phi psi) <-> (eval g rho phi /\ eval g rho psi) := by
  simp only [conj, eval, not_or]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨Classical.not_not.mp h1, Classical.not_not.mp h2⟩
  · intro ⟨h1, h2⟩
    exact ⟨fun hn => hn h1, fun hn => hn h2⟩

/-- Semantic evaluation of `imp`. -/
@[simp]
theorem eval_imp {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (phi psi : MSOFormula Sigma Gamma) :
    eval g rho (imp phi psi) <-> (eval g rho phi -> eval g rho psi) := by
  simp only [imp, eval]
  constructor
  · intro h hp
    cases h with
    | inl hn => exact absurd hp hn
    | inr hq => exact hq
  · intro h
    by_cases hp : eval g rho phi
    · exact Or.inr (h hp)
    · exact Or.inl hp

/-- Semantic evaluation of `iff`. -/
@[simp]
theorem eval_iff {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (phi psi : MSOFormula Sigma Gamma) :
    eval g rho (iff phi psi) <-> (eval g rho phi <-> eval g rho psi) := by
  simp only [iff, eval_conj, eval_imp]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Semantic evaluation of `allNode`. -/
@[simp]
theorem eval_allNode {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (x : FVar) (phi : MSOFormula Sigma Gamma) :
    eval g rho (allNode x phi) <-> forall u : g.V, eval g (rho.updN x u) phi := by
  simp only [allNode, eval, not_exists]
  exact ⟨fun h u => Classical.not_not.mp (h u), fun h u hn => hn (h u)⟩

/-- Semantic evaluation of `allSet`. -/
@[simp]
theorem eval_allSet {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (X : SVar) (phi : MSOFormula Sigma Gamma) :
    eval g rho (allSet X phi) <-> forall S : g.V -> Prop, eval g (rho.updS X S) phi := by
  simp only [allSet, eval, not_exists]
  exact ⟨fun h S => Classical.not_not.mp (h S), fun h S hn => hn (h S)⟩

/-- Semantic evaluation of `eqNode`. -/
@[simp]
theorem eval_eqNode {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (x y : FVar) :
    eval g rho (eqNode x y) <-> rho.fn x = rho.fn y := by
  simp only [eqNode, eval_allSet, eval_imp, eval, Valuation.updS, ite_true]
  constructor
  · intro h
    exact h (fun v => rho.fn x = v) rfl
  · intro h S hs
    rw [← h]; exact hs

/-- Semantic evaluation of `subsetSet`. -/
@[simp]
theorem eval_subsetSet {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (X Y : SVar) :
    eval g rho (subsetSet X Y) <-> forall u : g.V, rho.fs X u -> rho.fs Y u := by
  simp only [subsetSet, eval_allNode, eval_imp, eval, Valuation.updN, ite_true]

/-- Semantic evaluation of `bigOr`. -/
theorem eval_bigOr {Sigma Gamma alpha : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (xs : List alpha) (f : alpha -> MSOFormula Sigma Gamma) :
    eval g rho (bigOr xs f) <-> exists a, Membership.mem xs a /\ eval g rho (f a) := by
  induction xs with
  | nil => simp [bigOr]
  | cons a rest ih =>
      simp only [bigOr, eval, ih, List.mem_cons]
      constructor
      · intro h
        cases h with
        | inl ha => exact ⟨a, Or.inl rfl, ha⟩
        | inr hr => rcases hr with ⟨b, hb, hfb⟩; exact ⟨b, Or.inr hb, hfb⟩
      · rintro ⟨b, hb, hfb⟩
        cases hb with
        | inl heq => subst heq; exact Or.inl hfb
        | inr hm => exact Or.inr ⟨b, hm, hfb⟩

/-- Semantic evaluation of `bigAnd`. -/
theorem eval_bigAnd {Sigma Gamma alpha : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (xs : List alpha) (f : alpha -> MSOFormula Sigma Gamma) :
    eval g rho (bigAnd xs f) <-> forall a, Membership.mem xs a -> eval g rho (f a) := by
  induction xs with
  | nil => simp [bigAnd]
  | cons a rest ih =>
      simp only [bigAnd, eval_conj, ih, List.mem_cons]
      constructor
      · intro ⟨ha, hr⟩ b hb
        cases hb with
        | inl heq => subst heq; exact ha
        | inr hm => exact hr b hm
      · intro h
        exact ⟨h a (Or.inl rfl), fun b hm => h b (Or.inr hm)⟩

/-- `Closed` preservation for `msoTrue`. -/
theorem closed_msoTrue {Sigma Gamma : Type} : Closed (msoTrue : MSOFormula Sigma Gamma) := by
  simp [Closed, msoTrue, FreeF, FreeS]

/-- `Closed` preservation for `msoFalse`. -/
theorem closed_msoFalse {Sigma Gamma : Type} : Closed (msoFalse : MSOFormula Sigma Gamma) := by
  simp [Closed, msoFalse, msoTrue, FreeF, FreeS]

/-- `Closed` preservation for `neg`. -/
theorem closed_neg {Sigma Gamma : Type} {p : MSOFormula Sigma Gamma}
    (hp : Closed p) : Closed (.neg p) := by
  simp [Closed, FreeF, FreeS, hp.1, hp.2]

/-- `Closed` preservation for `disj`. -/
theorem closed_disj {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma}
    (hp : Closed p) (hq : Closed q) : Closed (.disj p q) := by
  simp [Closed, FreeF, FreeS, hp.1, hp.2, hq.1, hq.2]

/-- `Closed` preservation for `conj`. -/
theorem closed_conj {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma}
    (hp : Closed p) (hq : Closed q) : Closed (conj p q) := by
  simp [Closed, conj, FreeF, FreeS, hp.1, hp.2, hq.1, hq.2]

/-- `Closed` preservation for `imp`. -/
theorem closed_imp {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma}
    (hp : Closed p) (hq : Closed q) : Closed (imp p q) :=
  closed_disj (closed_neg hp) hq

/-- `Closed` preservation for `iff`. -/
theorem closed_iff {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma}
    (hp : Closed p) (hq : Closed q) : Closed (iff p q) :=
  closed_conj (closed_imp hp hq) (closed_imp hq hp)

/-- `Closed` preservation for `allNode` when remaining free variables are bounded by `[x]`. -/
theorem closed_allNode {Sigma Gamma : Type} {x : FVar} {p : MSOFormula Sigma Gamma}
    (hf : forall z, Membership.mem (FreeF p) z -> z = x) (hs : FreeS p = []) :
    Closed (allNode x p) := by
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    simp only [allNode, FreeF, List.mem_filter] at hz
    have hzx := hf z hz.1
    subst hzx
    simp at hz
  · exact hs

/-- `Closed` preservation for `allSet` when remaining free set variables are bounded by `[X]`. -/
theorem closed_allSet {Sigma Gamma : Type} {X : SVar} {p : MSOFormula Sigma Gamma}
    (hf : FreeF p = []) (hs : forall Z, Membership.mem (FreeS p) Z -> Z = X) :
    Closed (allSet X p) := by
  constructor
  · exact hf
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro Z hZ
    simp only [allSet, FreeS, List.mem_filter] at hZ
    have hZX := hs Z hZ.1
    subst hZX
    simp at hZ

/-- `Closed` preservation for `bigAnd`. -/
theorem closed_bigAnd {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} (hf : forall a, Membership.mem xs a -> Closed (f a)) :
    Closed (bigAnd xs f) := by
  induction xs with
  | nil => exact closed_msoTrue
  | cons a rest ih =>
      exact closed_conj (hf a List.mem_cons_self) (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))

/-- `Closed` preservation for `bigOr`. -/
theorem closed_bigOr {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} (hf : forall a, Membership.mem xs a -> Closed (f a)) :
    Closed (bigOr xs f) := by
  induction xs with
  | nil => exact closed_msoFalse
  | cons a rest ih =>
      exact closed_disj (hf a List.mem_cons_self) (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))

/-- Edge disjunction macro `edge_P(x, y)` over a list of edge labels `P`. -/
def edgeList {Sigma Gamma : Type} (P : List Gamma) (x y : FVar) : MSOFormula Sigma Gamma :=
  bigOr P (fun c => .edge c x y)

/-- Semantic evaluation of `edgeList`. -/
@[simp]
theorem eval_edgeList {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (P : List Gamma) (x y : FVar) :
    eval g rho (edgeList P x y) <->
      exists c, Membership.mem P c /\ g.edge (rho.fn x) c (rho.fn y) :=
  eval_bigOr rho P (fun c => .edge c x y)

/-- `P`-edge reachability predicate on concrete vertices. -/
def ListEdgeReach {Sigma Gamma : Type} (g : FinGraph Sigma Gamma) (P : List Gamma)
    (u v : g.V) : Prop :=
  forall S : g.V -> Prop,
    (forall a b, (exists c, Membership.mem P c /\ g.edge a c b) -> S a -> S b) ->
    S u -> S v

/-- Transitivity of `ListEdgeReach`. -/
theorem listEdgeReach_trans {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} {P : List Gamma}
    {u v w : g.V} (h1 : ListEdgeReach g P u v) (h2 : ListEdgeReach g P v w) :
    ListEdgeReach g P u w :=
  fun S hcl hu => h2 S hcl (h1 S hcl hu)

/-- One edge step implies `ListEdgeReach`. -/
theorem listEdgeReach_step {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} {P : List Gamma}
    {u v : g.V} {c : Gamma} (hc : Membership.mem P c) (he : g.edge u c v) :
    ListEdgeReach g P u v :=
  fun _ hcl hu => hcl u v ⟨c, hc, he⟩ hu

/-- MSO reachability macro `path_P(x, y)` using fresh bound variables above `x, y`. -/
def pathList {Sigma Gamma : Type} (P : List Gamma) (x y : FVar) : MSOFormula Sigma Gamma :=
  let u := max x y + 1
  let v := max x y + 2
  allSet 0 (imp
    (conj (allNode u (allNode v (imp (conj (edgeList P u v) (.mem u 0)) (.mem v 0))))
          (.mem x 0))
    (.mem y 0))

/-- Semantic evaluation of `pathList`. -/
@[simp]
theorem eval_pathList {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (rho : Valuation g)
    (P : List Gamma) (x y : FVar) :
    eval g rho (pathList P x y) <-> ListEdgeReach g P (rho.fn x) (rho.fn y) := by
  simp only [pathList, eval_allSet, eval_imp, eval_conj, eval_allNode, eval_edgeList, eval]
  have huv : Not (max x y + 1 = max x y + 2) := Nat.ne_of_lt (Nat.lt_succ_self _)
  simp only [Valuation.updN, Valuation.updS, ite_true, huv, ite_false]
  constructor
  · intro h S hcl hx
    exact h S ⟨fun a b ⟨hc, ha⟩ => hcl a b hc ha, hx⟩
  · intro h S ⟨hcl, hx⟩
    exact h S (fun a b hc ha => hcl a b ⟨hc, ha⟩) hx

/-- Relativization `phi|_Y` restricting all quantifiers in `phi` to `Y` (Section 2.2). -/
def relativize {Sigma Gamma : Type} (Y : SVar) :
    MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma
  | .lab s x => .lab s x
  | .edge c x y => .edge c x y
  | .mem x X => .mem x X
  | .neg phi => .neg (relativize Y phi)
  | .disj phi psi => .disj (relativize Y phi) (relativize Y psi)
  | .exNode x phi => .exNode x (conj (.mem x Y) (relativize Y phi))
  | .exSet X phi => .exSet X (conj (subsetSet X Y) (relativize Y phi))

/-- Variable membership helper for `relativize` (`FreeF`). -/
theorem freeF_relativize {Sigma Gamma : Type} (Y : SVar) :
    forall phi : MSOFormula Sigma Gamma,
      forall z, Membership.mem (FreeF (relativize Y phi)) z -> Membership.mem (FreeF phi) z
  | .lab _ _, _, h => h
  | .edge _ _ _, _, h => h
  | .mem _ _, _, h => h
  | .neg phi, z, h => freeF_relativize Y phi z h
  | .disj phi psi, z, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact List.mem_append_left _ (freeF_relativize Y phi z h1)
      | inr h2 => exact List.mem_append_right _ (freeF_relativize Y psi z h2)
  | .exNode x phi, z, h => by
      have hm := List.mem_filter.mp h
      have hne := hm.2
      simp only [conj, FreeF, List.mem_append, List.mem_singleton] at hm
      rcases hm.1 with heq | hrem
      · subst heq; simp at hne
      · exact List.mem_filter.mpr ⟨freeF_relativize Y phi z hrem, hne⟩
  | .exSet X phi, z, h => by
      simp only [relativize, conj, subsetSet, allNode, imp, FreeF, List.mem_append] at h
      cases h with
      | inl hs =>
          simp only [List.mem_filter, List.mem_append, List.mem_singleton] at hs
          rcases hs with ⟨hs0 | hs0, hne⟩ <;> subst hs0 <;> simp at hne
      | inr hrem => exact freeF_relativize Y phi z hrem

/-- Variable membership helper for `relativize` (`FreeS`). -/
theorem freeS_relativize {Sigma Gamma : Type} (Y : SVar) :
    forall phi : MSOFormula Sigma Gamma,
      forall Z, Membership.mem (FreeS (relativize Y phi)) Z ->
        Z = Y \/ Membership.mem (FreeS phi) Z
  | .lab _ _, _, h => nomatch h
  | .edge _ _ _, _, h => nomatch h
  | .mem _ _, _, h => Or.inr h
  | .neg phi, Z, h => freeS_relativize Y phi Z h
  | .disj phi psi, Z, h => by
      cases List.mem_append.mp h with
      | inl h1 =>
          rcases freeS_relativize Y phi Z h1 with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_left _ hm)
      | inr h2 =>
          rcases freeS_relativize Y psi Z h2 with rfl | hm
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ hm)
  | .exNode _ phi, Z, h => by
      simp only [relativize, conj, FreeS, List.mem_append, List.mem_singleton] at h
      cases h with
      | inl heq => exact Or.inl heq
      | inr hm => exact freeS_relativize Y phi Z hm
  | .exSet X phi, Z, h => by
      have hm := List.mem_filter.mp h
      simp only [conj, FreeS, subsetSet, allNode, imp, List.mem_append,
        List.mem_singleton] at hm
      rcases hm.1 with (h1 | h1) | h2
      · subst h1; simp at hm
      · exact Or.inl h1
      · rcases freeS_relativize Y phi Z h2 with rfl | hrem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_filter.mpr ⟨hrem, hm.2⟩)

/-- Relativization preserves satisfaction on induced subgraphs `g[V']` whenever `Y`
does not appear inside `phi` and all free variables of `phi` lie inside `V'`. -/
theorem relativize_eval_iff {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    {S : g.V -> Prop} (hne : exists v : g.V, S v) {Y : SVar} :
    forall (phi : MSOFormula Sigma Gamma) (rhoSub : Valuation (g.inducedSubgraph S hne))
      (rho : Valuation g),
      Not (Membership.mem (AllS phi) Y) ->
      (forall v, rho.fs Y v <-> S v) ->
      (forall x, Membership.mem (FreeF phi) x -> rho.fn x = (rhoSub.fn x).1) ->
      (forall X, Membership.mem (FreeS phi) X ->
        forall u : { v : g.V // S v }, rho.fs X u.1 <-> rhoSub.fs X u) ->
      (eval (g.inducedSubgraph S hne) rhoSub phi <-> eval g rho (relativize Y phi))
  | .lab s x, rhoSub, rho, _, _, hf, _ => by
      have hx := hf x List.mem_cons_self
      simp only [relativize, eval, FinGraph.inducedSubgraph, hx]
  | .edge c x y, rhoSub, rho, _, _, hf, _ => by
      have hx := hf x List.mem_cons_self
      have hy := hf y (List.mem_cons_of_mem x List.mem_cons_self)
      simp only [relativize, eval, FinGraph.inducedSubgraph, hx, hy]
  | .mem x X, rhoSub, rho, _, _, hf, hs => by
      have hx := hf x List.mem_cons_self
      have hX := hs X List.mem_cons_self (rhoSub.fn x)
      simp only [relativize, eval, hx]
      exact hX.symm
  | .neg phi, rhoSub, rho, hY, hYS, hf, hs =>
      not_congr (relativize_eval_iff hne phi rhoSub rho hY hYS hf hs)
  | .disj phi psi, rhoSub, rho, hY, hYS, hf, hs => by
      have hY1 : Not (Membership.mem (AllS phi) Y) :=
        fun hm => hY (List.mem_append_left _ hm)
      have hY2 : Not (Membership.mem (AllS psi) Y) :=
        fun hm => hY (List.mem_append_right _ hm)
      exact or_congr
        (relativize_eval_iff hne phi rhoSub rho hY1 hYS
          (fun x hx => hf x (List.mem_append_left _ hx))
          (fun X hX => hs X (List.mem_append_left _ hX)))
        (relativize_eval_iff hne psi rhoSub rho hY2 hYS
          (fun x hx => hf x (List.mem_append_right _ hx))
          (fun X hX => hs X (List.mem_append_right _ hX)))
  | .exNode x phi, rhoSub, rho, hY, hYS, hf, hs => by
      simp only [relativize, eval, eval_conj, Valuation.updN, ite_true]
      constructor
      · rintro ⟨⟨u, hu⟩, hphi⟩
        refine ⟨u, (hYS u).mpr hu, ?_⟩
        refine (relativize_eval_iff hne phi (rhoSub.updN x ⟨u, hu⟩) (rho.updN x u) hY hYS ?_ hs).mp hphi
        intro z hz
        simp only [Valuation.updN]
        by_cases hzx : z = x
        · simp [hzx]
        · simp only [hzx, ite_false]
          exact hf z (List.mem_filter.mpr ⟨hz, by simp [hzx]⟩)
      · rintro ⟨u, huY, hphi⟩
        have hu : S u := (hYS u).mp huY
        refine ⟨⟨u, hu⟩, ?_⟩
        refine (relativize_eval_iff hne phi (rhoSub.updN x ⟨u, hu⟩) (rho.updN x u) hY hYS ?_ hs).mpr hphi
        intro z hz
        simp only [Valuation.updN]
        by_cases hzx : z = x
        · simp [hzx]
        · simp only [hzx, ite_false]
          exact hf z (List.mem_filter.mpr ⟨hz, by simp [hzx]⟩)
  | .exSet X phi, rhoSub, rho, hY, hYS, hf, hs => by
      have hXY : Not (X = Y) := fun heq => hY (heq ▸ List.mem_cons_self)
      have hYX : Not (Y = X) := fun heq => hXY heq.symm
      have hY' : Not (Membership.mem (AllS phi) Y) :=
        fun hm => hY (List.mem_cons_of_mem X hm)
      simp only [relativize, eval, eval_conj, eval_subsetSet]
      constructor
      · rintro ⟨T, hT⟩
        refine ⟨fun v => exists hv : S v, T ⟨v, hv⟩, ⟨?_, ?_⟩⟩
        · intro u hmem
          simp only [Valuation.updS, ite_true] at hmem
          rcases hmem with ⟨hu, _⟩
          simp only [Valuation.updS, hYX, ite_false]
          exact (hYS u).mpr hu
        · refine (relativize_eval_iff hne phi (rhoSub.updS X T)
              (rho.updS X (fun v => exists hv : S v, T ⟨v, hv⟩)) hY' ?_ hf ?_).mp hT
          · intro v; simp only [Valuation.updS, hYX, ite_false]; exact hYS v
          · intro Z hZ u
            simp only [Valuation.updS]
            by_cases hZX : Z = X
            · subst hZX; simp only [ite_true]
              exact ⟨fun ⟨_, ht⟩ => ht, fun ht => ⟨u.2, ht⟩⟩
            · simp only [hZX, ite_false]
              exact hs Z (List.mem_filter.mpr ⟨hZ, by simp [hZX]⟩) u
      · rintro ⟨T, hsub, hT⟩
        refine ⟨fun u => T u.1, ?_⟩
        refine (relativize_eval_iff hne phi (rhoSub.updS X (fun u => T u.1))
            (rho.updS X T) hY' ?_ hf ?_).mpr hT
        · intro v; simp only [Valuation.updS, hYX, ite_false]; exact hYS v
        · intro Z hZ u
          simp only [Valuation.updS]
          by_cases hZX : Z = X
          · subst hZX; simp
          · simp only [hZX, ite_false]
            exact hs Z (List.mem_filter.mpr ⟨hZ, by simp [hZX]⟩) u

/-- Closed-formula specialization of `relativize_eval_iff`. -/
theorem relativize_evalClosed_iff {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    {S : g.V -> Prop} (hne : exists v : g.V, S v) {Y : SVar}
    {phi : MSOFormula Sigma Gamma} (hcl : Closed phi)
    (hY : Not (Membership.mem (AllS phi) Y))
    (rho : Valuation g) (hYS : forall v, rho.fs Y v <-> S v) :
    evalClosed phi (g.inducedSubgraph S hne) <-> eval g rho (relativize Y phi) := by
  refine relativize_eval_iff hne phi (defaultValuation _) rho hY hYS ?_ ?_
  · intro x hx; rw [hcl.1] at hx; exact nomatch hx
  · intro X hX; rw [hcl.2] at hX; exact nomatch hX

/-- Map edge labels inside an MSO formula by `f : Gamma -> Gamma'`. -/
def mapEdge {Sigma Gamma Gamma' : Type} (f : Gamma -> Gamma') :
    MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma'
  | .lab s x => .lab s x
  | .edge c x y => .edge (f c) x y
  | .mem x X => .mem x X
  | .neg phi => .neg (mapEdge f phi)
  | .disj phi psi => .disj (mapEdge f phi) (mapEdge f psi)
  | .exNode x phi => .exNode x (mapEdge f phi)
  | .exSet X phi => .exSet X (mapEdge f phi)

/-- `mapEdge` preserves `FreeF`. -/
theorem freeF_mapEdge {Sigma Gamma Gamma' : Type} (f : Gamma -> Gamma') :
    forall phi : MSOFormula Sigma Gamma, FreeF (mapEdge f phi) = FreeF phi
  | .lab _ _ => rfl
  | .edge _ _ _ => rfl
  | .mem _ _ => rfl
  | .neg phi => freeF_mapEdge f phi
  | .disj phi psi => by simp [mapEdge, FreeF, freeF_mapEdge f phi, freeF_mapEdge f psi]
  | .exNode _ phi => by simp [mapEdge, FreeF, freeF_mapEdge f phi]
  | .exSet _ phi => freeF_mapEdge f phi

/-- `mapEdge` preserves `FreeS`. -/
theorem freeS_mapEdge {Sigma Gamma Gamma' : Type} (f : Gamma -> Gamma') :
    forall phi : MSOFormula Sigma Gamma, FreeS (mapEdge f phi) = FreeS phi
  | .lab _ _ => rfl
  | .edge _ _ _ => rfl
  | .mem _ _ => rfl
  | .neg phi => freeS_mapEdge f phi
  | .disj phi psi => by simp [mapEdge, FreeS, freeS_mapEdge f phi, freeS_mapEdge f psi]
  | .exNode _ phi => freeS_mapEdge f phi
  | .exSet _ phi => by simp [mapEdge, FreeS, freeS_mapEdge f phi]

/-- `mapEdge` preserves `AllS`. -/
theorem allS_mapEdge {Sigma Gamma Gamma' : Type} (f : Gamma -> Gamma') :
    forall phi : MSOFormula Sigma Gamma, AllS (mapEdge f phi) = AllS phi
  | .lab _ _ => rfl
  | .edge _ _ _ => rfl
  | .mem _ _ => rfl
  | .neg phi => allS_mapEdge f phi
  | .disj phi psi => by simp [mapEdge, AllS, allS_mapEdge f phi, allS_mapEdge f psi]
  | .exNode _ phi => allS_mapEdge f phi
  | .exSet _ phi => by simp [mapEdge, AllS, allS_mapEdge f phi]

/-- `mapEdge` preserves `Closed`. -/
theorem closed_mapEdge {Sigma Gamma Gamma' : Type} (f : Gamma -> Gamma')
    {phi : MSOFormula Sigma Gamma} (hcl : Closed phi) : Closed (mapEdge f phi) :=
  ⟨(freeF_mapEdge f phi).trans hcl.1, (freeS_mapEdge f phi).trans hcl.2⟩

/-- Evaluation of `mapEdge f phi` across a vertex bijection whose edge map reflects `f`. -/
theorem mapEdge_eval_iff {Sigma Gamma Gamma' : Type} {f : Gamma -> Gamma'}
    {g : FinGraph Sigma Gamma} {g' : FinGraph Sigma Gamma'}
    (toFun : g.V -> g'.V) (invFun : g'.V -> g.V)
    (hleft : forall u, invFun (toFun u) = u) (hright : forall v, toFun (invFun v) = v)
    (hl : forall u : g.V, g'.label (toFun u) = g.label u)
    (he : forall u c v, g'.edge (toFun u) (f c) (toFun v) <-> g.edge u c v) :
    forall (phi : MSOFormula Sigma Gamma) (rho : Valuation g),
      eval g rho phi <->
        eval g' { fn := fun x => toFun (rho.fn x), fs := fun X v => rho.fs X (invFun v) }
          (mapEdge f phi) := by
  intro phi rho
  induction phi generalizing rho with
  | lab s x => simp only [mapEdge, eval, hl]
  | edge c x y => simp only [mapEdge, eval, he]
  | mem x X => simp only [mapEdge, eval, hleft]
  | neg phi ih => exact not_congr (ih rho)
  | disj phi psi ih1 ih2 => exact or_congr (ih1 rho) (ih2 rho)
  | exNode x phi ih =>
      simp only [mapEdge, eval]
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨toFun u, ?_⟩
        have h := (ih (rho.updN x u)).mp hu
        refine (eval_congr_free (mapEdge f phi) ?_ ?_).mp h
        · intro z _; simp only [Valuation.updN]; split <;> rfl
        · intro _ _ _; rfl
      · rintro ⟨v, hv⟩
        refine ⟨invFun v, ?_⟩
        refine (ih (rho.updN x (invFun v))).mpr ?_
        refine (eval_congr_free (mapEdge f phi) ?_ ?_).mp hv
        · intro z _; simp only [Valuation.updN]; split <;> simp [hright]
        · intro _ _ _; rfl
  | exSet X phi ih =>
      simp only [mapEdge, eval]
      constructor
      · rintro ⟨S, hS⟩
        refine ⟨fun v => S (invFun v), ?_⟩
        have h := (ih (rho.updS X S)).mp hS
        refine (eval_congr_free (mapEdge f phi) ?_ ?_).mp h
        · intro _ _; rfl
        · intro Z _ v; simp only [Valuation.updS]; split <;> rfl
      · rintro ⟨T, hT⟩
        refine ⟨fun u => T (toFun u), ?_⟩
        refine (ih (rho.updS X (fun u => T (toFun u)))).mpr ?_
        refine (eval_congr_free (mapEdge f phi) ?_ ?_).mp hT
        · intro _ _; rfl
        · intro Z _ v; simp only [Valuation.updS]; split <;> simp [hright]

/-- Evaluation of `mapEdge f phi` directly on `g.relabelEdge f` when `f` is injective. -/
theorem mapEdge_relabel_eval_iff {Sigma Gamma Gamma' : Type} {f : Gamma -> Gamma'}
    (hinj : forall c1 c2, f c1 = f c2 -> c1 = c2)
    (g : FinGraph Sigma Gamma) (phi : MSOFormula Sigma Gamma) (rho : Valuation g) :
    eval g rho phi <->
      eval (g.relabelEdge f) { fn := rho.fn, fs := rho.fs } (mapEdge f phi) := by
  refine mapEdge_eval_iff (g := g) (g' := g.relabelEdge f) id id (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ?_ phi rho
  intro u c v
  simp only [FinGraph.relabelEdge, id]
  constructor
  · rintro ⟨c0, h0, hfc⟩
    rw [hinj c0 c hfc] at h0
    exact h0
  · intro h; exact ⟨c, h, rfl⟩

/-- Closed-formula specialization of `mapEdge_relabel_eval_iff`. -/
theorem mapEdge_relabel_evalClosed_iff {Sigma Gamma Gamma' : Type} {f : Gamma -> Gamma'}
    (hinj : forall c1 c2, f c1 = f c2 -> c1 = c2)
    (g : FinGraph Sigma Gamma) {phi : MSOFormula Sigma Gamma} (hcl : Closed phi) :
    evalClosed phi g <-> evalClosed (mapEdge f phi) (g.relabelEdge f) := by
  have h1 := mapEdge_relabel_eval_iff hinj g phi (defaultValuation g)
  exact h1.trans (eval_closed_iff (closed_mapEdge f hcl) _)

end PNP.Engelfriet20
