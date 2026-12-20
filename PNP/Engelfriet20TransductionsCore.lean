/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20GraphBETCore

/-!
# MSO Graph Transductions (`Engelfriet20TransductionsCore`)

Self-contained zero-Mathlib, zero-black-box formalization of Section 7.1 of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **Formula Variable Bounds and Disjoint Union Helpers:**
   - Free/bound variable membership bounds, `maxAllF`/`maxAllS` composition lemmas,
     `FinAlpha` index bijections, and `FinList` product builders.
2. **MSO Graph Transductions (`Theorem 7.1` and `Corollary 7.2`):**
   - Finite-copy parameter-valued `MSOGraphTransducer` with empty-output and looplessness
     well-formedness guards, `thm7_1_transduction_expressible`, `IsMSODefinableStorage`, and
     `cor7_2_definable_expressible`.
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

universe u v

/-! ## Section 1: Formula Bounds, Index Bijections, and `FinList` Helpers -/

/-- Maximum of a `Nat`-valued function over a list (`0` for empty lists). -/
def maxListNat {alpha : Type} (xs : List alpha) (f : alpha -> Nat) : Nat :=
  xs.foldl (fun acc x => max acc (f x)) 0

/-- Every list element is bounded above by `maxListNat`. -/
theorem le_maxListNat {alpha : Type} (f : alpha -> Nat) :
    forall (xs : List alpha) (init : Nat) (a : alpha),
      init <= xs.foldl (fun acc x => max acc (f x)) init /\
      (Membership.mem xs a -> f a <= xs.foldl (fun acc x => max acc (f x)) init)
  | [], init, _ => And.intro (Nat.le_refl init) (fun h => nomatch h)
  | x :: rest, init, a => by
      have ih := le_maxListNat f rest (max init (f x)) a
      refine And.intro (Nat.le_trans (Nat.le_max_left init (f x)) ih.1) ?_
      intro hm
      rcases List.mem_cons.mp hm with rfl | hr
      . exact Nat.le_trans (Nat.le_max_right init (f a)) ih.1
      . exact ih.2 hr

/-- Membership in `maxListNat` bound. -/
theorem mem_le_maxListNat {alpha : Type} {xs : List alpha} {f : alpha -> Nat} {a : alpha}
    (ha : Membership.mem xs a) : f a <= maxListNat xs f :=
  (le_maxListNat f xs 0 a).2 ha

/-- Length of `FinAlpha.univ` for finite type `D`. -/
def finAlphaLen (D : Type) [FinAlpha D] : Nat :=
  (FinAlpha.univ : List D).length

/-- Index of `d : D` inside `FinAlpha.univ`. -/
noncomputable def finAlphaToFin {D : Type} [FinAlpha D] (d : D) : Fin (finAlphaLen D) :=
  let ex := List.getElem_of_mem (FinAlpha.mem_univ d)
  Fin.mk (Classical.choose ex) (Classical.choose_spec ex).1

/-- Element of `D` at index `i : Fin (finAlphaLen D)`. -/
def finAlphaOfFin {D : Type} [FinAlpha D] (i : Fin (finAlphaLen D)) : D :=
  (FinAlpha.univ : List D)[i.val]'i.isLt

/-- Left inverse identity for `finAlphaToFin` / `finAlphaOfFin`. -/
theorem finAlpha_left_inv {D : Type} [FinAlpha D] (d : D) :
    finAlphaOfFin (finAlphaToFin d) = d := by
  unfold finAlphaOfFin finAlphaToFin
  exact (Classical.choose_spec (List.getElem_of_mem (FinAlpha.mem_univ d))).2

/-- Right inverse identity for `finAlphaToFin` / `finAlphaOfFin`. -/
theorem finAlpha_right_inv {D : Type} [FinAlpha D] (i : Fin (finAlphaLen D)) :
    finAlphaToFin (finAlphaOfFin i) = i := by
  apply nodup_getElem_inj (FinAlpha.nodup_univ : (FinAlpha.univ : List D).Nodup)
  exact finAlpha_left_inv (finAlphaOfFin i)

/-- Injectivity of `finAlphaToFin`. -/
theorem finAlphaToFin_inj {D : Type} [FinAlpha D] {d1 d2 : D}
    (h : finAlphaToFin d1 = finAlphaToFin d2) : d1 = d2 := by
  have h1 := congrArg finAlphaOfFin h
  rwa [finAlpha_left_inv, finAlpha_left_inv] at h1

/-- Product `FinList` of `D x V` given `[FinAlpha D]`, `FinList V`, and `d0 : D`. -/
def finListProdAlpha {D V : Type} [FinAlpha D] (fv : FinList V) (d0 : D) :
    FinList (Prod D V) where
  elems := (FinAlpha.univ : List D).flatMap (fun d => fv.elems.map (fun v => (d, v)))
  nodup := by
    have hnd : forall (ds : List D), ds.Nodup ->
        (ds.flatMap (fun d => fv.elems.map (fun v => (d, v)))).Nodup := by
      intro ds
      induction ds with
      | nil => intro _; exact List.nodup_nil
      | cons d rest ih =>
          intro hd
          have hc := List.nodup_cons.mp hd
          rw [List.flatMap_cons]
          refine List.nodup_append.mpr (And.intro ?_ (And.intro (ih hc.2) ?_))
          . have hmap : forall (vs : List V), vs.Nodup -> (vs.map (fun v => (d, v))).Nodup := by
              intro vs hvs
              induction vs with
              | nil => exact List.nodup_nil
              | cons v vrest ihv =>
                  have hvc := List.nodup_cons.mp hvs
                  refine List.nodup_cons.mpr (And.intro ?_ (ihv hvc.2))
                  intro hm
                  cases List.mem_map.mp hm with
                  | intro v' hv' =>
                      have hv1 := hv'.1
                      rw [(Prod.mk.inj hv'.2).2] at hv1
                      exact hvc.1 hv1
            exact hmap fv.elems fv.nodup
          . intro p1 hp1 p2 hp2 heq
            subst heq
            cases List.mem_map.mp hp1 with
            | intro v1 hv1p =>
                cases List.mem_flatMap.mp hp2 with
                | intro d2 hd2p =>
                    cases List.mem_map.mp hd2p.2 with
                    | intro v2 hv2p =>
                        have hv2 := hv2p.2
                        rw [<- hv1p.2] at hv2
                        have hd_eq : d2 = d := (Prod.mk.inj hv2).1
                        have hd2 := hd2p.1
                        rw [hd_eq] at hd2
                        exact hc.1 hd2
    exact hnd FinAlpha.univ FinAlpha.nodup_univ
  complete p := by
    refine List.mem_flatMap.mpr (Exists.intro p.1 (And.intro (FinAlpha.mem_univ p.1) ?_))
    exact List.mem_map.mpr (Exists.intro p.2 (And.intro (fv.complete p.2) (by cases p; rfl)))
  nonempty_witness := (d0, fv.nonempty_witness)

/-- `FreeF` membership helper for `conj`. -/
theorem mem_freeF_conj {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma} {z : FVar} :
    Membership.mem (FreeF (conj p q)) z <->
      Membership.mem (FreeF p) z \/ Membership.mem (FreeF q) z := by
  simp only [conj, FreeF, List.mem_append]

/-- `FreeS` membership helper for `conj`. -/
theorem mem_freeS_conj {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma} {Z : SVar} :
    Membership.mem (FreeS (conj p q)) Z <->
      Membership.mem (FreeS p) Z \/ Membership.mem (FreeS q) Z := by
  simp only [conj, FreeS, List.mem_append]

/-- `FreeF` membership helper for `imp`. -/
theorem mem_freeF_imp {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma} {z : FVar} :
    Membership.mem (FreeF (imp p q)) z <->
      Membership.mem (FreeF p) z \/ Membership.mem (FreeF q) z := by
  simp only [imp, FreeF, List.mem_append]

/-- `FreeS` membership helper for `imp`. -/
theorem mem_freeS_imp {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma} {Z : SVar} :
    Membership.mem (FreeS (imp p q)) Z <->
      Membership.mem (FreeS p) Z \/ Membership.mem (FreeS q) Z := by
  simp only [imp, FreeS, List.mem_append]

/-- `FreeF` membership helper for `iff`. -/
theorem mem_freeF_iff {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma} {z : FVar} :
    Membership.mem (FreeF (iff p q)) z <->
      Membership.mem (FreeF p) z \/ Membership.mem (FreeF q) z := by
  simp only [iff, mem_freeF_conj, mem_freeF_imp]
  constructor
  . intro h; rcases h with (h | h) | (h | h) <;> first | exact Or.inl h | exact Or.inr h
  . intro h; exact Or.inl h

/-- `FreeS` membership helper for `iff`. -/
theorem mem_freeS_iff {Sigma Gamma : Type} {p q : MSOFormula Sigma Gamma} {Z : SVar} :
    Membership.mem (FreeS (iff p q)) Z <->
      Membership.mem (FreeS p) Z \/ Membership.mem (FreeS q) Z := by
  simp only [iff, mem_freeS_conj, mem_freeS_imp]
  constructor
  . intro h; rcases h with (h | h) | (h | h) <;> first | exact Or.inl h | exact Or.inr h
  . intro h; exact Or.inl h

/-- `FreeF` membership helper for `allNode`. -/
theorem mem_freeF_allNode {Sigma Gamma : Type} {x : FVar} {p : MSOFormula Sigma Gamma} {z : FVar} :
    Membership.mem (FreeF (allNode x p)) z <-> Membership.mem (FreeF p) z /\ z != x := by
  simp only [allNode, FreeF, List.mem_filter]

/-- `FreeS` membership helper for `allNode`. -/
theorem mem_freeS_allNode {Sigma Gamma : Type} {x : FVar} {p : MSOFormula Sigma Gamma} {Z : SVar} :
    Membership.mem (FreeS (allNode x p)) Z <-> Membership.mem (FreeS p) Z := Iff.rfl

/-- `FreeF` membership helper for `allSet`. -/
theorem mem_freeF_allSet {Sigma Gamma : Type} {X : SVar} {p : MSOFormula Sigma Gamma} {z : FVar} :
    Membership.mem (FreeF (allSet X p)) z <-> Membership.mem (FreeF p) z := Iff.rfl

/-- `FreeS` membership helper for `allSet`. -/
theorem mem_freeS_allSet {Sigma Gamma : Type} {X : SVar} {p : MSOFormula Sigma Gamma} {Z : SVar} :
    Membership.mem (FreeS (allSet X p)) Z <-> Membership.mem (FreeS p) Z /\ Z != X := by
  simp only [allSet, FreeS, List.mem_filter]

/-- `FreeF` membership helper for `eqNode`. -/
theorem mem_freeF_eqNode {Sigma Gamma : Type} {x y z : FVar} :
    Membership.mem (FreeF (eqNode (Sigma := Sigma) (Gamma := Gamma) x y)) z <-> z = x \/ z = y := by
  simp only [eqNode, FreeF, allSet, imp, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]

/-- `FreeS` is empty for `eqNode`. -/
theorem freeS_eqNode {Sigma Gamma : Type} (x y : FVar) :
    FreeS (eqNode (Sigma := Sigma) (Gamma := Gamma) x y) = [] := by
  simp [eqNode, allSet, imp, FreeS]

/-- `FreeF` is empty for `subsetSet`. -/
theorem freeF_subsetSet {Sigma Gamma : Type} (X Y : SVar) :
    FreeF (subsetSet (Sigma := Sigma) (Gamma := Gamma) X Y) = [] := by
  simp [subsetSet, allNode, imp, FreeF]

/-- `FreeS` membership helper for `subsetSet`. -/
theorem mem_freeS_subsetSet {Sigma Gamma : Type} (X Y Z : SVar) :
    Membership.mem (FreeS (subsetSet (Sigma := Sigma) (Gamma := Gamma) X Y)) Z <->
      Z = X \/ Z = Y := by
  simp only [subsetSet, allNode, imp, FreeS, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false]

/-- `FreeF` membership helper for `bigAnd`. -/
theorem mem_freeF_bigAnd {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} {z : FVar} :
    Membership.mem (FreeF (bigAnd xs f)) z ->
      exists a, Membership.mem xs a /\ Membership.mem (FreeF (f a)) z := by
  induction xs with
  | nil => intro h; simp [bigAnd, msoTrue, FreeF] at h
  | cons a rest ih =>
      intro h
      rcases mem_freeF_conj.mp h with h1 | h2
      . exact Exists.intro a (And.intro List.mem_cons_self h1)
      . cases ih h2 with
        | intro b hbp => exact Exists.intro b (And.intro (List.mem_cons_of_mem a hbp.1) hbp.2)

/-- `FreeS` membership helper for `bigAnd`. -/
theorem mem_freeS_bigAnd {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} {Z : SVar} :
    Membership.mem (FreeS (bigAnd xs f)) Z ->
      exists a, Membership.mem xs a /\ Membership.mem (FreeS (f a)) Z := by
  induction xs with
  | nil => intro h; simp [bigAnd, msoTrue, FreeS] at h
  | cons a rest ih =>
      intro h
      rcases mem_freeS_conj.mp h with h1 | h2
      . exact Exists.intro a (And.intro List.mem_cons_self h1)
      . cases ih h2 with
        | intro b hbp => exact Exists.intro b (And.intro (List.mem_cons_of_mem a hbp.1) hbp.2)

/-- `FreeF` membership helper for `bigOr`. -/
theorem mem_freeF_bigOr {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} {z : FVar} :
    Membership.mem (FreeF (bigOr xs f)) z ->
      exists a, Membership.mem xs a /\ Membership.mem (FreeF (f a)) z := by
  induction xs with
  | nil => intro h; simp [bigOr, msoFalse, msoTrue, FreeF] at h
  | cons a rest ih =>
      intro h
      simp only [bigOr, FreeF, List.mem_append] at h
      cases h with
      | inl h1 => exact Exists.intro a (And.intro List.mem_cons_self h1)
      | inr h2 =>
          cases ih h2 with
          | intro b hbp => exact Exists.intro b (And.intro (List.mem_cons_of_mem a hbp.1) hbp.2)

/-- `FreeS` membership helper for `bigOr`. -/
theorem mem_freeS_bigOr {Sigma Gamma alpha : Type} {xs : List alpha}
    {f : alpha -> MSOFormula Sigma Gamma} {Z : SVar} :
    Membership.mem (FreeS (bigOr xs f)) Z ->
      exists a, Membership.mem xs a /\ Membership.mem (FreeS (f a)) Z := by
  induction xs with
  | nil => intro h; simp [bigOr, msoFalse, msoTrue, FreeS] at h
  | cons a rest ih =>
      intro h
      simp only [bigOr, FreeS, List.mem_append] at h
      cases h with
      | inl h1 => exact Exists.intro a (And.intro List.mem_cons_self h1)
      | inr h2 =>
          cases ih h2 with
          | intro b hbp => exact Exists.intro b (And.intro (List.mem_cons_of_mem a hbp.1) hbp.2)

/-- `maxAllS` preserves `mapEdge`. -/
theorem maxAllS_mapEdge {Sigma Gamma Gamma' : Type} (f : Gamma -> Gamma') :
    forall phi : MSOFormula Sigma Gamma, maxAllS (mapEdge f phi) = maxAllS phi
  | .lab _ _ => rfl
  | .edge _ _ _ => rfl
  | .mem _ _ => rfl
  | .neg p => maxAllS_mapEdge f p
  | .disj p q => by simp [mapEdge, maxAllS, maxAllS_mapEdge f p, maxAllS_mapEdge f q]
  | .exNode _ p => maxAllS_mapEdge f p
  | .exSet X p => by simp [mapEdge, maxAllS, maxAllS_mapEdge f p]

/-- `maxAllS` bound for `conj`. -/
theorem maxAllS_conj {Sigma Gamma : Type} (p q : MSOFormula Sigma Gamma) :
    maxAllS (conj p q) = max (maxAllS p) (maxAllS q) := rfl

/-- `maxAllS` bound for `bigOr`. -/
theorem maxAllS_bigOr {Sigma Gamma alpha : Type} (xs : List alpha)
    (f : alpha -> MSOFormula Sigma Gamma) :
    maxAllS (bigOr xs f) <= maxListNat xs (fun a => maxAllS (f a)) := by
  have hgen : forall (init : Nat),
      init <= xs.foldl (fun acc a => max acc (maxAllS (f a))) init /\
      maxAllS (bigOr xs f) <= xs.foldl (fun acc a => max acc (maxAllS (f a))) init := by
    induction xs with
    | nil =>
        intro init
        simp [bigOr, msoFalse, msoTrue, maxAllS]
    | cons a rest ih =>
        intro init
        have ih1 := ih (max init (maxAllS (f a)))
        refine And.intro (Nat.le_trans (Nat.le_max_left init _) ih1.1) ?_
        simp only [bigOr, maxAllS, List.foldl_cons]
        exact Nat.max_le.mpr (And.intro (Nat.le_trans (Nat.le_max_right init _) ih1.1) ih1.2)
  exact (hgen 0).2

/-- `maxAllS` bound for `bigAnd`. -/
theorem maxAllS_bigAnd {Sigma Gamma alpha : Type} (xs : List alpha)
    (f : alpha -> MSOFormula Sigma Gamma) :
    maxAllS (bigAnd xs f) <= maxListNat xs (fun a => maxAllS (f a)) := by
  have hgen : forall (init : Nat),
      init <= xs.foldl (fun acc a => max acc (maxAllS (f a))) init /\
      maxAllS (bigAnd xs f) <= xs.foldl (fun acc a => max acc (maxAllS (f a))) init := by
    induction xs with
    | nil =>
        intro init
        simp [bigAnd, msoTrue, maxAllS]
    | cons a rest ih =>
        intro init
        have ih1 := ih (max init (maxAllS (f a)))
        refine And.intro (Nat.le_trans (Nat.le_max_left init _) ih1.1) ?_
        simp only [bigAnd, conj, maxAllS, List.foldl_cons]
        exact Nat.max_le.mpr (And.intro (Nat.le_trans (Nat.le_max_right init _) ih1.1) ih1.2)
  exact (hgen 0).2

/-- `AllS` membership bound for `relativize`. -/
theorem mem_allS_relativize {Sigma Gamma : Type} (Y : SVar) :
    forall (phi : MSOFormula Sigma Gamma) (Z : SVar),
      Membership.mem (AllS (relativize Y phi)) Z -> Z = Y \/ Membership.mem (AllS phi) Z
  | .lab _ _, _, h => by simp [relativize, AllS] at h
  | .edge _ _ _, _, h => by simp [relativize, AllS] at h
  | .mem _ _, _, h => Or.inr h
  | .neg p, Z, h => mem_allS_relativize Y p Z h
  | .disj p q, Z, h => by
      cases List.mem_append.mp h with
      | inl h1 =>
          rcases mem_allS_relativize Y p Z h1 with rfl | hp
          . exact Or.inl rfl
          . exact Or.inr (List.mem_append_left _ hp)
      | inr h2 =>
          rcases mem_allS_relativize Y q Z h2 with rfl | hq
          . exact Or.inl rfl
          . exact Or.inr (List.mem_append_right _ hq)
  | .exNode _ p, Z, h => by
      simp only [relativize, conj, AllS, List.mem_append] at h
      cases h with
      | inl hm => exact Or.inl (List.mem_singleton.mp hm)
      | inr hp => exact mem_allS_relativize Y p Z hp
  | .exSet X p, Z, h => by
      rcases List.mem_cons.mp h with rfl | hm
      . exact Or.inr List.mem_cons_self
      . simp only [conj, subsetSet, allNode, imp, AllS, List.mem_append, List.mem_singleton] at hm
        rcases hm with (h1 | h2) | hp
        . subst h1; exact Or.inr List.mem_cons_self
        . exact Or.inl h2
        . rcases mem_allS_relativize Y p Z hp with rfl | hps
          . exact Or.inl rfl
          . exact Or.inr (List.mem_cons_of_mem X hps)

/-- `maxAllS` bound for `relativize`. -/
theorem maxAllS_relativize {Sigma Gamma : Type} (Y : SVar) :
    forall phi : MSOFormula Sigma Gamma, maxAllS (relativize Y phi) <= max Y (maxAllS phi)
  | .lab _ _ => Nat.zero_le _
  | .edge _ _ _ => Nat.zero_le _
  | .mem _ _ => Nat.le_max_right _ _
  | .neg p => maxAllS_relativize Y p
  | .disj p q => by
      simp only [relativize, maxAllS]
      exact Nat.max_le.mpr (And.intro
        (Nat.le_trans (maxAllS_relativize Y p) (Nat.max_le.mpr
          (And.intro (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))))
        (Nat.le_trans (maxAllS_relativize Y q) (Nat.max_le.mpr
          (And.intro (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))
  | .exNode _ p => by
      simp only [relativize, conj, maxAllS]
      exact Nat.max_le.mpr (And.intro (Nat.le_max_left _ _) (maxAllS_relativize Y p))
  | .exSet X p => by
      simp only [relativize, conj, subsetSet, allNode, imp, maxAllS]
      refine Nat.max_le.mpr (And.intro (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) ?_)
      refine Nat.max_le.mpr (And.intro (Nat.max_le.mpr (And.intro
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _))) ?_)
      exact Nat.le_trans (maxAllS_relativize Y p) (Nat.max_le.mpr
        (And.intro (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))

/-! ## Section 2: MSO Graph Transductions (Section 7.1, Theorem 7.1, Corollary 7.2) -/

/-- Parameterized MSO graph transducer `T = (chi, D, Psi, Phi)` over `(Sigma, Gamma, V)`
where parameter variables are `0 .. nParams - 1`, `x = 0`, and `x' = 1` (Section 7.1). -/
structure MSOGraphTransducer (Sigma Gamma D : Type) where
  -- Finite node-label alphabet witness.
  finSigma : FinAlpha Sigma
  -- Decidable node-label equality.
  decSigma : DecidableEq Sigma
  -- Finite edge-label alphabet witness.
  finGamma : FinAlpha Gamma
  -- Decidable edge-label equality.
  decGamma : DecidableEq Gamma
  -- Finite duplicate-name alphabet witness.
  finD : FinAlpha D
  -- Decidable duplicate-name equality.
  decD : DecidableEq D
  -- Number of second-order parameter variables `0 .. nParams - 1`.
  nParams : Nat
  -- Domain formula `chi in MSOL(Sigma, Gamma, V)`.
  chi : MSOFormula Sigma Gamma
  -- `chi` has no free first-order variables.
  chi_freeF : FreeF chi = []
  -- Free second-order variables of `chi` are parameters.
  chi_freeS : forall Z, Membership.mem (FreeS chi) Z -> Z < nParams
  -- Node formulas `psi_{sigma, d}(0)` with free `FVar` subset `[0]`.
  psi : Sigma -> D -> MSOFormula Sigma Gamma
  -- Free first-order variables of `psi s d` are contained in `{0}`.
  psi_freeF : forall s d z, Membership.mem (FreeF (psi s d)) z -> z = 0
  -- Free second-order variables of `psi s d` are parameters.
  psi_freeS : forall s d Z, Membership.mem (FreeS (psi s d)) Z -> Z < nParams
  -- Edge formulas `phi_{gamma, d, d'}(0, 1)` with free `FVar` subset `[0, 1]`.
  phi : Gamma -> D -> D -> MSOFormula Sigma Gamma
  -- Free first-order variables of `phi c d d'` are contained in `{0, 1}`.
  phi_freeF : forall c d d' z, Membership.mem (FreeF (phi c d d')) z -> z = 0 \/ z = 1
  -- Free second-order variables of `phi c d d'` are parameters.
  phi_freeS : forall c d d' Z, Membership.mem (FreeS (phi c d d')) Z -> Z < nParams

/-- Predicate asserting `s` is the unique node label satisfying `T.psi _ d` at `(g, rho, u)`. -/
def transducerUniqueSigma {Sigma Gamma D : Type} (T : MSOGraphTransducer Sigma Gamma D)
    (g : FinGraph Sigma Gamma) (rho : Valuation g) (d : D) (u : g.V) (s : Sigma) : Prop :=
  eval g (rho.updN 0 u) (T.psi s d) /\
    forall s' : Sigma, eval g (rho.updN 0 u) (T.psi s' d) -> s' = s

/-- Predicate asserting node `(d, u)` belongs to the output graph `T(g, rho)`. -/
def transducerActive {Sigma Gamma D : Type} (T : MSOGraphTransducer Sigma Gamma D)
    (g : FinGraph Sigma Gamma) (rho : Valuation g) (d : D) (u : g.V) : Prop :=
  exists s : Sigma, transducerUniqueSigma T g rho d u s

/-- Well-formedness guard (`[EV20-P2-3]`): on every `(g, rho) |= T.chi`, the output graph
has at least one node (`V_2` nonempty) and no self-loops (`not phi_{gamma, d, d}(u, u)`). -/
def WellFormedTransducer {Sigma Gamma D : Type} (T : MSOGraphTransducer Sigma Gamma D) : Prop :=
  forall (g : FinGraph Sigma Gamma) (rho : Valuation g), eval g rho T.chi ->
    (exists p : Prod D g.V, transducerActive T g rho p.1 p.2) /\
    (forall (c : Gamma) (d : D) (u : g.V),
      transducerActive T g rho d u ->
      Not (eval g ((rho.updN 0 u).updN 1 u) (T.phi c d d)))

/-- Concrete output graph `T(g, rho)` for a well-formed MSO graph transducer. -/
noncomputable def MSOGraphTransducer.outGraph {Sigma Gamma D : Type}
    (T : MSOGraphTransducer Sigma Gamma D) (hwf : WellFormedTransducer T)
    (g : FinGraph Sigma Gamma) (rho : Valuation g) (hchi : eval g rho T.chi) :
    FinGraph Sigma Gamma where
  V := { p : Prod D g.V // transducerActive T g rho p.1 p.2 }
  finV :=
    letI := T.finD
    let d0 := (Classical.choose (hwf g rho hchi).1).1
    (finListProdAlpha g.finV d0).subtype
      (fun p => transducerActive T g rho p.1 p.2)
      (hwf g rho hchi).1
  edge p c q := eval g ((rho.updN 0 p.1.2).updN 1 q.1.2) (T.phi c p.1.1 q.1.1)
  loopless p c he := (hwf g rho hchi).2 c p.1.1 p.1.2 p.2 he
  label p := Classical.choose p.2

/-- Label of `p` in `T.outGraph` is the unique `Sigma` satisfying `T.psi _ p.1.1` at `p.1.2`. -/
theorem transducer_outGraph_label_iff {Sigma Gamma D : Type}
    (T : MSOGraphTransducer Sigma Gamma D) (hwf : WellFormedTransducer T)
    (g : FinGraph Sigma Gamma) (rho : Valuation g) (hchi : eval g rho T.chi)
    (p : (T.outGraph hwf g rho hchi).V) (s : Sigma) :
    (T.outGraph hwf g rho hchi).label p = s <->
      eval g (rho.updN 0 p.1.2) (T.psi s p.1.1) := by
  have hspec : transducerUniqueSigma T g rho p.1.1 p.1.2
      ((T.outGraph hwf g rho hchi).label p) :=
    Classical.choose_spec p.2
  constructor
  . intro h; rw [<- h]; exact hspec.1
  . intro hev; exact (hspec.2 s hev).symm

/-- Binary graph relation `[[T]]` on `AbstractGraph Sigma Gamma` induced by transducer `T`. -/
def transducerRel {Sigma Gamma D : Type} (T : MSOGraphTransducer Sigma Gamma D)
    (hwf : WellFormedTransducer T)
    (G1 G2 : AbstractGraph Sigma Gamma) : Prop :=
  exists (g1 : FinGraph Sigma Gamma) (rho : Valuation g1) (hchi : eval g1 rho T.chi),
    Quotient.mk _ g1 = G1 /\
    Quotient.mk _ (T.outGraph hwf g1 rho hchi) = G2

/-- Syntactic uniqueness formula `exists! sigma. psi_{sigma, d}(0)`. -/
def uniquePsiFormula {Sigma Gamma D : Type} (T : MSOGraphTransducer Sigma Gamma D)
    (d : D) : MSOFormula Sigma Gamma :=
  letI := T.finSigma
  letI := T.decSigma
  bigOr (FinAlpha.univ : List Sigma) (fun s =>
    conj (T.psi s d)
      (bigAnd ((FinAlpha.univ : List Sigma).filter (fun s' => s' != s))
        (fun s' => .neg (T.psi s' d))))

private theorem freeF_uniquePsiFormula {Sigma Gamma D : Type}
    (T : MSOGraphTransducer Sigma Gamma D) (d : D) (z : FVar) :
    Membership.mem (FreeF (uniquePsiFormula T d)) z -> z = 0 := by
  letI := T.finSigma
  letI := T.decSigma
  intro hz
  unfold uniquePsiFormula at hz
  cases mem_freeF_bigOr hz with
  | intro s hs =>
      rcases mem_freeF_conj.mp hs.2 with h1 | h2
      . exact T.psi_freeF s d z h1
      . cases mem_freeF_bigAnd h2 with
        | intro s' hs' => exact T.psi_freeF s' d z hs'.2

private theorem freeS_uniquePsiFormula {Sigma Gamma D : Type}
    (T : MSOGraphTransducer Sigma Gamma D) (d : D) (Z : SVar) :
    Membership.mem (FreeS (uniquePsiFormula T d)) Z -> Z < T.nParams := by
  letI := T.finSigma
  letI := T.decSigma
  intro hZ
  unfold uniquePsiFormula at hZ
  cases mem_freeS_bigOr hZ with
  | intro s hs =>
      rcases mem_freeS_conj.mp hs.2 with h1 | h2
      . exact T.psi_freeS s d Z h1
      . cases mem_freeS_bigAnd h2 with
        | intro s' hs' => exact T.psi_freeS s' d Z hs'.2

private theorem eval_uniquePsiFormula {Sigma Gamma D : Type}
    (T : MSOGraphTransducer Sigma Gamma D) (g : FinGraph Sigma Gamma)
    (rho : Valuation g) (d : D) :
    eval g rho (uniquePsiFormula T d) <->
      exists s : Sigma, eval g rho (T.psi s d) /\
        forall s' : Sigma, eval g rho (T.psi s' d) -> s' = s := by
  letI := T.finSigma
  letI := T.decSigma
  unfold uniquePsiFormula
  rw [eval_bigOr]
  constructor
  . intro hex
    cases hex with
    | intro s hsp =>
        have hconj := hsp.2
        rw [eval_conj, eval_bigAnd] at hconj
        refine Exists.intro s (And.intro hconj.1 (fun s' hs' => ?_))
        exact Classical.byContradiction (fun hne =>
          hconj.2 s' (List.mem_filter.mpr (And.intro (FinAlpha.mem_univ s') (bne_iff_ne.mpr hne))) hs')
  . intro hex
    cases hex with
    | intro s hsp =>
        refine Exists.intro s (And.intro (FinAlpha.mem_univ s) ?_)
        rw [eval_conj, eval_bigAnd]
        refine And.intro hsp.1 (fun s' hs' => ?_)
        have hne : s' != s := (List.mem_filter.mp hs').2
        intro hev
        exact bne_iff_ne.mp hne (hsp.2 s' hev)

private theorem maxAllS_uniquePsiFormula {Sigma Gamma D : Type}
    (T : MSOGraphTransducer Sigma Gamma D) (d : D) (maxPsi : Nat)
    (hmax : forall s, maxAllS (T.psi s d) <= maxPsi) :
    maxAllS (uniquePsiFormula T d) <= maxPsi := by
  letI := T.finSigma
  letI := T.decSigma
  unfold uniquePsiFormula
  refine Nat.le_trans (maxAllS_bigOr _ _) ?_
  have hle : forall s, Membership.mem (FinAlpha.univ : List Sigma) s ->
      maxAllS (conj (T.psi s d) (bigAnd ((FinAlpha.univ : List Sigma).filter (fun s' => s' != s))
        (fun s' => .neg (T.psi s' d)))) <= maxPsi := by
    intro s _
    rw [maxAllS_conj]
    refine Nat.max_le.mpr (And.intro (hmax s) ?_)
    refine Nat.le_trans (maxAllS_bigAnd _ _) ?_
    have h0 : 0 <= maxPsi := Nat.zero_le maxPsi
    have hfold : forall (xs : List Sigma) (init : Nat), init <= maxPsi ->
        xs.foldl (fun acc s' => max acc (maxAllS (.neg (T.psi s' d)))) init <= maxPsi := by
      intro xs
      induction xs with
      | nil => intro init hi; exact hi
      | cons a rest ih =>
          intro init hi
          exact ih _ (Nat.max_le.mpr (And.intro hi (hmax a)))
    exact hfold _ 0 h0
  have hfold2 : forall (xs : List Sigma) (init : Nat), init <= maxPsi ->
      (forall s, Membership.mem xs s -> maxAllS (conj (T.psi s d)
        (bigAnd ((FinAlpha.univ : List Sigma).filter (fun s' => s' != s))
          (fun s' => .neg (T.psi s' d)))) <= maxPsi) ->
      xs.foldl (fun acc s => max acc (maxAllS (conj (T.psi s d)
        (bigAnd ((FinAlpha.univ : List Sigma).filter (fun s' => s' != s))
          (fun s' => .neg (T.psi s' d)))))) init <= maxPsi := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons a rest ih =>
        intro init hi hf
        exact ih _ (Nat.max_le.mpr (And.intro hi (hf a List.mem_cons_self)))
          (fun b hb => hf b (List.mem_cons_of_mem a hb))
  exact hfold2 FinAlpha.univ 0 (Nat.zero_le maxPsi) hle

/-- Bind parameter variables `0 .. n - 1` restricted to subsets of `X1`. -/
def bindExSetsSubset {Sigma Gamma : Type} :
    Nat -> SVar -> MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma
  | 0, _, body => body
  | k + 1, X1, body => .exSet k (conj (subsetSet k X1) (bindExSetsSubset k X1 body))

private theorem freeF_bindExSetsSubset {Sigma Gamma : Type} (X1 : SVar) :
    forall (n : Nat) (body : MSOFormula Sigma Gamma) (z : FVar),
      Membership.mem (FreeF (bindExSetsSubset n X1 body)) z <-> Membership.mem (FreeF body) z
  | 0, _, _ => Iff.rfl
  | k + 1, body, z => by
      simp only [bindExSetsSubset, FreeF, mem_freeF_conj, freeF_subsetSet,
        List.not_mem_nil, false_or]
      exact freeF_bindExSetsSubset X1 k body z

private theorem freeS_bindExSetsSubset {Sigma Gamma : Type} (X1 : SVar) :
    forall (n : Nat) (body : MSOFormula Sigma Gamma) (Z : SVar),
      (Membership.mem (FreeS (bindExSetsSubset n X1 body)) Z ->
        (n <= Z /\ Membership.mem (FreeS body) Z) \/ (0 < n /\ Z = X1))
  | 0, _, Z, h => Or.inl (And.intro (Nat.zero_le Z) h)
  | k + 1, body, Z, h => by
      simp only [bindExSetsSubset, FreeS, List.mem_filter, mem_freeS_conj,
        mem_freeS_subsetSet] at h
      have hne : Z != k := h.2
      cases h.1 with
      | inl hk =>
          cases hk with
          | inl hzk => subst hzk; simp at hne
          | inr hzx => exact Or.inr (And.intro (Nat.zero_lt_succ k) hzx)
      | inr hrem =>
          rcases freeS_bindExSetsSubset X1 k body Z hrem with hpair | hzx
          . have hnek : Not (Z = k) := bne_iff_ne.mp hne
            exact Or.inl (And.intro
              (Nat.lt_of_le_of_ne hpair.1 (fun heq => hnek heq.symm)) hpair.2)
          . exact Or.inr (And.intro (Nat.zero_lt_succ k) hzx.2)

private theorem eval_bindExSetsSubset {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (X1 : SVar) :
    forall (n : Nat), n <= X1 -> forall (body : MSOFormula Sigma Gamma) (rho : Valuation g),
      eval g rho (bindExSetsSubset n X1 body) <->
        exists (Y : Fin n -> g.V -> Prop),
          (forall i u, Y i u -> rho.fs X1 u) /\
          eval g { fn := rho.fn
                   fs := fun Z => if hZ : Z < n then Y (Fin.mk Z hZ) else rho.fs Z } body
  | 0, _, body, rho => by
      simp only [bindExSetsSubset]
      constructor
      . intro h
        refine Exists.intro (fun i => nomatch i) (And.intro (fun i => nomatch i) ?_)
        have hc : eval g rho body <->
            eval g { fn := rho.fn
                     fs := fun Z => if hZ : Z < 0 then (fun (i : Fin 0) => nomatch i) (Fin.mk Z hZ)
                       else rho.fs Z } body := by
          refine eval_congr_free body (fun _ _ => rfl) (fun Z _ _ => ?_)
          dsimp only
          simp only [Nat.not_lt_zero, dite_false] <;> exact Iff.rfl
        exact hc.mp h
      . intro hex; cases hex with | intro Y hpair =>
        have hc : eval g { fn := rho.fn, fs := fun Z => if hZ : Z < 0 then Y (Fin.mk Z hZ) else rho.fs Z }
            body <-> eval g rho body := by
          refine eval_congr_free body (fun _ _ => rfl) (fun Z _ _ => ?_)
          dsimp only; simp only [Nat.not_lt_zero, dite_false] <;> exact Iff.rfl
        exact hc.mp hpair.2
  | k + 1, hX1, body, rho => by
      simp only [bindExSetsSubset, eval, eval_conj, eval_subsetSet]
      have ih := eval_bindExSetsSubset (g := g) X1 k (Nat.le_of_succ_le hX1) body
      constructor
      . intro hstep; cases hstep with | intro Sk hrest =>
        have hSk_sub := hrest.1; have hX1k : Not (X1 = k) := Nat.ne_of_gt hX1
        cases (ih (rho.updS k Sk)).mp hrest.2 with | intro Yk hpair =>
        have hYk_sub := hpair.1; have hbody := hpair.2
        let Y : Fin (k + 1) -> g.V -> Prop := fun i u =>
          if hi : i.val < k then Yk (Fin.mk i.val hi) u else Sk u
        refine Exists.intro Y (And.intro ?_ ?_)
        . intro i u hi
          dsimp only [Y] at hi
          by_cases hik : i.val < k
          . simp only [hik, dite_true] at hi
            simpa [Valuation.updS, hX1k] using hYk_sub (Fin.mk i.val hik) u hi
          . simp only [hik, dite_false] at hi
            simpa [Valuation.updS, hX1k] using hSk_sub u (by simpa [Valuation.updS] using hi)
        . have hc : eval g
              { fn := (rho.updS k Sk).fn
                fs := fun Z => if hZ : Z < k then Yk (Fin.mk Z hZ) else (rho.updS k Sk).fs Z } body <->
              eval g
              { fn := rho.fn
                fs := fun Z => if hZ : Z < k + 1 then Y (Fin.mk Z hZ) else rho.fs Z } body := by
            refine eval_congr_free body (fun _ _ => rfl) (fun Z _ v => ?_)
            dsimp only
            by_cases hZk : Z < k
            . have hZk1 := Nat.lt_succ_of_lt hZk
              simp only [hZk, hZk1, dite_true, Y] <;> exact Iff.rfl
            . by_cases hZeq : Z = k
              . subst hZeq
                have hlt := Nat.lt_succ_self Z
                simp only [hZk, hlt, dite_false, dite_true, Valuation.updS, ite_true, Y] <;> exact Iff.rfl
              . have hn : Not (Z < k + 1) := fun h => hZeq (Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hZk) h)
                simp only [hZk, hn, dite_false, Valuation.updS, hZeq, ite_false] <;> exact Iff.rfl
          exact hc.mp hbody
      . intro hstep; cases hstep with | intro Y hpair =>
        have hY_sub := hpair.1; have hbody := hpair.2; have hX1k : Not (X1 = k) := Nat.ne_of_gt hX1
        refine Exists.intro (Y (Fin.mk k (Nat.lt_succ_self k))) (And.intro ?_ ?_)
        . intro u hu
          have hu' : Y (Fin.mk k (Nat.lt_succ_self k)) u := by simpa [Valuation.updS, ite_true] using hu
          simpa [Valuation.updS, hX1k, ite_false] using hY_sub (Fin.mk k (Nat.lt_succ_self k)) u hu'
        . refine (ih (rho.updS k (Y (Fin.mk k (Nat.lt_succ_self k))))).mpr ?_
          refine Exists.intro (fun i => Y (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))) (And.intro ?_ ?_)
          . intro i u hu
            simp only [Valuation.updS, hX1k, ite_false]
            exact hY_sub (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) u hu
          . have hc : eval g
                { fn := rho.fn
                  fs := fun Z => if hZ : Z < k + 1 then Y (Fin.mk Z hZ) else rho.fs Z } body <->
                eval g
                { fn := (rho.updS k (Y (Fin.mk k (Nat.lt_succ_self k)))).fn
                  fs := fun Z => if hZ : Z < k then Y (Fin.mk Z (Nat.lt_succ_of_lt hZ))
                    else (rho.updS k (Y (Fin.mk k (Nat.lt_succ_self k)))).fs Z } body := by
              refine eval_congr_free body (fun _ _ => rfl) (fun Z _ v => ?_)
              dsimp only
              by_cases hZk : Z < k
              . have hZk1 := Nat.lt_succ_of_lt hZk
                simp only [hZk, hZk1, dite_true] <;> exact Iff.rfl
              . by_cases hZeq : Z = k
                . subst hZeq
                  have hlt := Nat.lt_succ_self Z
                  simp only [hZk, hlt, dite_true, dite_false, Valuation.updS, ite_true] <;> exact Iff.rfl
                . have hn : Not (Z < k + 1) := fun h => hZeq (Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hZk) h)
                  simp only [hZk, hn, dite_false, Valuation.updS, hZeq, ite_false] <;> exact Iff.rfl
            exact hc.mp hbody

/-- Helper connecting relativized lifted evaluation on `h` to evaluation on `dropDeltaComp1 hp`. -/
private theorem relativize_lift_eval_iff {Sigma Gamma : Type} {k nParams : Nat}
    {h : FinGraph Sigma (Sum (Sum Gamma (Fin k)) Unit)} (hp : IsPairGraph h)
    (Y : Fin nParams -> h.V -> Prop) (X1 : SVar) (phi : MSOFormula Sigma Gamma)
    (hX1 : Not (Membership.mem (AllS phi) X1))
    (hFS : forall Z, Membership.mem (FreeS phi) Z -> Z < nParams)
    (rhoH : Valuation h) (hX1V : forall v, rhoH.fs X1 v <-> pairV1 h v)
    (hYS : forall Z (hZ : Z < nParams) v, rhoH.fs Z v <-> Y (Fin.mk Z hZ) v)
    (rho1 : Valuation (dropDeltaComp1 hp))
    (hfn : forall x, Membership.mem (FreeF phi) x -> rhoH.fn x = (rho1.fn x).1)
    (hfs : forall Z (hZ : Z < nParams) (u : (dropDeltaComp1 hp).V),
      rho1.fs Z u <-> Y (Fin.mk Z hZ) u.1) :
    eval (dropDeltaComp1 hp) rho1 phi <->
      eval h rhoH (relativize X1 (mapEdge (fun c => Sum.inl (Sum.inl c)) phi)) := by
  let liftG : Gamma -> Sum (Sum Gamma (Fin k)) Unit := fun c => Sum.inl (Sum.inl c)
  have hcomp_hne : exists v : h.V, pairV1 h v := (isPairGraph_components hp).1
  let hSub := h.inducedSubgraph (pairV1 h) hcomp_hne
  let rhoSub : Valuation hSub := {
    fn := fun x => rho1.fn x
    fs := fun Z u => rho1.fs Z u
  }
  have hmap : eval (dropDeltaComp1 hp) rho1 phi <->
      eval hSub rhoSub (mapEdge liftG phi) := by
    refine mapEdge_eval_iff (g := dropDeltaComp1 hp) (g' := hSub)
      id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl) phi rho1
  have hrel : eval hSub rhoSub (mapEdge liftG phi) <->
      eval h rhoH (relativize X1 (mapEdge liftG phi)) := by
    refine relativize_eval_iff hcomp_hne (mapEdge liftG phi) rhoSub rhoH ?_ hX1V ?_ ?_
    . rwa [allS_mapEdge]
    . intro x hx
      rw [freeF_mapEdge] at hx
      exact hfn x hx
    . intro Z hZ u
      rw [freeS_mapEdge] at hZ
      have hZn := hFS Z hZ
      exact (hYS Z hZn u.1).trans (hfs Z hZn u).symm
  exact hmap.trans hrel

private theorem eval_conj6 {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} {rho : Valuation g}
    {a b c d e f : MSOFormula Sigma Gamma} :
    eval g rho (conj a (conj b (conj c (conj d (conj e f))))) <->
      eval g rho a /\ eval g rho b /\ eval g rho c /\ eval g rho d /\ eval g rho e /\ eval g rho f := by
  rw [eval_conj, eval_conj, eval_conj, eval_conj, eval_conj]

/-- Theorem 7.1: every well-formed MSO graph transduction is an MSO-expressible graph relation. -/
theorem thm7_1_transduction_expressible {Sigma Gamma D : Type}
    (T : MSOGraphTransducer Sigma Gamma D) (hwf : WellFormedTransducer T) :
    @MSOExpressibleRel Sigma Gamma T.finGamma (transducerRel T hwf) := by
  letI := T.finSigma
  letI := T.decSigma
  letI := T.finGamma
  letI := T.decGamma
  letI := T.finD
  letI := T.decD
  let k := finAlphaLen D
  let GPair := Sum (Sum Gamma (Fin k)) Unit
  let liftG : Gamma -> GPair := fun c => Sum.inl (Sum.inl c)
  let dEdge : Fin k -> GPair := fun i => Sum.inl (Sum.inr i)
  let maxPsiS := maxListNat (FinAlpha.univ : List Sigma) (fun s =>
    maxListNat (FinAlpha.univ : List D) (fun d => maxAllS (T.psi s d)))
  let maxPhiS := maxListNat (FinAlpha.univ : List Gamma) (fun c =>
    maxListNat (FinAlpha.univ : List D) (fun d =>
      maxListNat (FinAlpha.univ : List D) (fun d' => maxAllS (T.phi c d d'))))
  let baseS := max T.nParams (max (maxAllS T.chi) (max maxPsiS maxPhiS))
  let X1 : SVar := baseS + 1
  let X2 : SVar := baseS + 2
  have hX1_ge : T.nParams <= X1 := by omega
  have hX1_gt_chi : maxAllS T.chi < X1 := by omega
  have hX1_gt_psi : forall s d, maxAllS (T.psi s d) < X1 := by
    intro s d
    have h1 := mem_le_maxListNat (f := fun d => maxAllS (T.psi s d)) (FinAlpha.mem_univ d)
    have h2 := mem_le_maxListNat (f := fun s =>
      maxListNat (FinAlpha.univ : List D) (fun d => maxAllS (T.psi s d))) (FinAlpha.mem_univ s)
    have h3 : maxAllS (T.psi s d) <= maxPsiS := Nat.le_trans h1 h2
    omega
  have hX1_gt_uniq : forall d, maxAllS (uniquePsiFormula T d) < X1 := by
    intro d
    have hle := maxAllS_uniquePsiFormula T d maxPsiS (fun s => Nat.le_trans
      (mem_le_maxListNat (f := fun d => maxAllS (T.psi s d)) (FinAlpha.mem_univ d))
      (mem_le_maxListNat (f := fun s => maxListNat (FinAlpha.univ : List D) (fun d =>
        maxAllS (T.psi s d))) (FinAlpha.mem_univ s)))
    omega
  have hX1_gt_phi : forall c d d', maxAllS (T.phi c d d') < X1 := by
    intro c d d'
    have h1 := mem_le_maxListNat (f := fun d' => maxAllS (T.phi c d d')) (FinAlpha.mem_univ d')
    have h2 := mem_le_maxListNat (f := fun d =>
      maxListNat (FinAlpha.univ : List D) (fun d' => maxAllS (T.phi c d d'))) (FinAlpha.mem_univ d)
    have h3 := mem_le_maxListNat (f := fun c =>
      maxListNat (FinAlpha.univ : List D) (fun d =>
        maxListNat (FinAlpha.univ : List D) (fun d' => maxAllS (T.phi c d d')))) (FinAlpha.mem_univ c)
    have h4 : maxAllS (T.phi c d d') <= maxPhiS := Nat.le_trans h1 (Nat.le_trans h2 h3)
    omega
  -- Formula clauses on `h : FinGraph Sigma GPair`
  let noCrossDGamma : MSOFormula Sigma GPair :=
    allNode 0 (allNode 1 (conj
      (bigAnd (FinAlpha.univ : List (Fin k)) (fun i =>
        imp (.edge (dEdge i) 0 1) (conj (.mem 0 X1) (.mem 1 X2))))
      (bigAnd (FinAlpha.univ : List Gamma) (fun c =>
        imp (.edge (liftG c) 0 1)
          (.disj (conj (.mem 0 X1) (.mem 1 X1)) (conj (.mem 0 X2) (.mem 1 X2)))))))
  let chiRel : MSOFormula Sigma GPair := relativize X1 (mapEdge liftG T.chi)
  let uniqOrig : MSOFormula Sigma GPair :=
    conj
      (allNode 1 (imp (.mem 1 X2)
        (bigOr (FinAlpha.univ : List (Fin k)) (fun i =>
          .exNode 0 (conj (.mem 0 X1) (conj (.edge (dEdge i) 0 1)
            (conj
              (bigAnd ((FinAlpha.univ : List (Fin k)).filter (fun j => j != i)) (fun j =>
                .neg (.exNode 2 (.edge (dEdge j) 2 1))))
              (allNode 2 (imp (.edge (dEdge i) 2 1) (eqNode 2 0))))))))))
      (allNode 0 (imp (.mem 0 X1)
        (bigAnd (FinAlpha.univ : List (Fin k)) (fun i =>
          allNode 1 (allNode 2 (imp (conj (.edge (dEdge i) 0 1) (.edge (dEdge i) 0 2))
            (eqNode 1 2)))))))
  let activeMatch : MSOFormula Sigma GPair :=
    allNode 0 (imp (.mem 0 X1)
      (bigAnd (FinAlpha.univ : List D) (fun d =>
        iff (.exNode 1 (conj (.mem 1 X2) (.edge (dEdge (finAlphaToFin d)) 0 1)))
            (relativize X1 (mapEdge liftG (uniquePsiFormula T d))))))
  let edgeMatch : MSOFormula Sigma GPair :=
    allNode 0 (allNode 1 (allNode 2 (allNode 3
      (bigAnd (FinAlpha.univ : List Gamma) (fun c =>
        bigAnd (FinAlpha.univ : List D) (fun d =>
          bigAnd (FinAlpha.univ : List D) (fun d' =>
            imp (conj (.mem 0 X1) (conj (.mem 1 X1)
                  (conj (.edge (dEdge (finAlphaToFin d)) 0 2)
                        (.edge (dEdge (finAlphaToFin d')) 1 3))))
                (iff (.edge (liftG c) 2 3)
                     (relativize X1 (mapEdge liftG (T.phi c d d')))))))))))
  let labelMatch : MSOFormula Sigma GPair :=
    allNode 0 (allNode 1
      (bigAnd (FinAlpha.univ : List D) (fun d =>
        imp (conj (.mem 0 X1) (conj (.mem 1 X2) (.edge (dEdge (finAlphaToFin d)) 0 1)))
          (bigAnd (FinAlpha.univ : List Sigma) (fun s =>
            iff (.lab s 1) (relativize X1 (mapEdge liftG (T.psi s d))))))))
  let body : MSOFormula Sigma GPair :=
    conj noCrossDGamma (conj chiRel (conj uniqOrig (conj activeMatch (conj edgeMatch labelMatch))))
  let psi : MSOFormula Sigma GPair :=
    .exSet X1 (.exSet X2 (conj (pairGraphBodyFormula X1 X2) (bindExSetsSubset T.nParams X1 body)))
  -- Prove `Closed psi`
  have hnoCross_f : FreeF noCrossDGamma = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz
    have hz1 := (mem_freeF_allNode.mp hz).1; have hne0 := (mem_freeF_allNode.mp hz).2
    have hz2 := (mem_freeF_allNode.mp hz1).1; have hne1 := (mem_freeF_allNode.mp hz1).2
    rcases mem_freeF_conj.mp hz2 with hA | hB
    . cases mem_freeF_bigAnd hA with | intro i hip =>
      have hi := hip.2
      simp only [imp, conj, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with (rfl | rfl) | (rfl | rfl) <;>
        first | exact absurd rfl (bne_iff_ne.mp hne0) | exact absurd rfl (bne_iff_ne.mp hne1)
    . cases mem_freeF_bigAnd hB with | intro c hcp =>
      have hc := hcp.2
      simp only [imp, conj, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (rfl | rfl) | ((rfl | rfl) | (rfl | rfl)) <;>
        first | exact absurd rfl (bne_iff_ne.mp hne0) | exact absurd rfl (bne_iff_ne.mp hne1)
  have hnoCross_s : forall Z, Membership.mem (FreeS noCrossDGamma) Z -> Z = X1 \/ Z = X2 := by
    intro Z hZ
    rcases mem_freeS_conj.mp hZ with hA | hB
    . cases mem_freeS_bigAnd hA with | intro i hip =>
      have hi := hip.2
      simp only [imp, conj, FreeS, List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at hi
      rcases hi with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
    . cases mem_freeS_bigAnd hB with | intro c hcp =>
      have hc := hcp.2
      simp only [imp, conj, FreeS, List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at hc
      rcases hc with (rfl | rfl) | (rfl | rfl) <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hchiRel_f : FreeF chiRel = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz
    have h1 := freeF_relativize X1 _ z hz; rw [freeF_mapEdge, T.chi_freeF] at h1; exact nomatch h1
  have hchiRel_s : forall Z, Membership.mem (FreeS chiRel) Z -> Z = X1 \/ Z < T.nParams := by
    intro Z hZ
    rcases freeS_relativize X1 _ Z hZ with rfl | hm
    . exact Or.inl rfl
    . rw [freeS_mapEdge] at hm; exact Or.inr (T.chi_freeS Z hm)
  have huniqOrig_f : FreeF uniqOrig = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz
    rcases mem_freeF_conj.mp hz with hA | hB
    . have hA1 := (mem_freeF_allNode.mp hA).1; have hne1 := (mem_freeF_allNode.mp hA).2
      rcases mem_freeF_imp.mp hA1 with hA1l | hA1r
      . simp only [FreeF, List.mem_singleton] at hA1l; subst hA1l; simp at hne1
      . cases mem_freeF_bigOr hA1r with | intro i hip =>
        have hi := hip.2
        simp only [FreeF, List.mem_filter, mem_freeF_conj, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi.1 with rfl | ((rfl | rfl) | (hJ | hEq))
        . simp at hi
        . simp at hi
        . exact absurd rfl (bne_iff_ne.mp hne1)
        . cases mem_freeF_bigAnd hJ with | intro j hjp =>
          have hj := hjp.2
          simp only [FreeF, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj.1 with rfl | rfl; simp at hj; exact absurd rfl (bne_iff_ne.mp hne1)
        . have hEq1 := (mem_freeF_allNode.mp hEq).1; have hne2 := (mem_freeF_allNode.mp hEq).2
          rcases mem_freeF_imp.mp hEq1 with hEqL | hEqR
          . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hEqL
            rcases hEqL with rfl | rfl
            . exact absurd rfl (bne_iff_ne.mp hne2)
            . exact absurd rfl (bne_iff_ne.mp hne1)
          . rcases mem_freeF_eqNode.mp hEqR with rfl | rfl
            . exact absurd rfl (bne_iff_ne.mp hne2)
            . simp at hi
    . have hB1 := (mem_freeF_allNode.mp hB).1; have hne0 := (mem_freeF_allNode.mp hB).2
      rcases mem_freeF_imp.mp hB1 with hB1l | hB1r
      . simp only [FreeF, List.mem_singleton] at hB1l; subst hB1l; simp at hne0
      . cases mem_freeF_bigAnd hB1r with | intro i hip =>
        have hi1 := (mem_freeF_allNode.mp hip.2).1; have hne1 := (mem_freeF_allNode.mp hip.2).2
        have hi2 := (mem_freeF_allNode.mp hi1).1; have hne2 := (mem_freeF_allNode.mp hi1).2
        rcases mem_freeF_imp.mp hi2 with hiL | hiR
        . simp only [mem_freeF_conj, FreeF, List.mem_cons, List.not_mem_nil, or_false] at hiL
          rcases hiL with (rfl | rfl) | (rfl | rfl) <;> first
            | exact absurd rfl (bne_iff_ne.mp hne0) | exact absurd rfl (bne_iff_ne.mp hne1)
            | exact absurd rfl (bne_iff_ne.mp hne2)
        . rcases mem_freeF_eqNode.mp hiR with rfl | rfl
          . exact absurd rfl (bne_iff_ne.mp hne1)
          . exact absurd rfl (bne_iff_ne.mp hne2)
  have huniqOrig_s : forall Z, Membership.mem (FreeS uniqOrig) Z -> Z = X1 \/ Z = X2 := by
    intro Z hZ
    rcases mem_freeS_conj.mp hZ with hA | hB
    . rcases mem_freeS_imp.mp hA with hA1 | hA2
      . exact Or.inr (List.mem_singleton.mp hA1)
      . cases mem_freeS_bigOr hA2 with | intro i hip =>
        have hi := hip.2
        simp only [FreeS, conj, List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at hi
        rcases hi with rfl | (hJ | hEq)
        . exact Or.inl rfl
        . cases mem_freeS_bigAnd hJ with | intro j hjp => have hj := hjp.2; simp [FreeS] at hj
        . rcases mem_freeS_imp.mp hEq with hEq1 | hEq2
          . simp [FreeS] at hEq1
          . rw [freeS_eqNode] at hEq2; exact nomatch hEq2
    . rcases mem_freeS_imp.mp hB with hB1 | hB2
      . exact Or.inl (List.mem_singleton.mp hB1)
      . cases mem_freeS_bigAnd hB2 with | intro i hip =>
        have hi := hip.2
        simp only [mem_freeS_allNode, mem_freeS_imp, mem_freeS_conj, FreeS, freeS_eqNode,
          List.not_mem_nil, or_false] at hi
  have hactiveMatch_f : FreeF activeMatch = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz
    have hz1 := (mem_freeF_allNode.mp hz).1; have hne0 := (mem_freeF_allNode.mp hz).2
    rcases mem_freeF_imp.mp hz1 with hL | hR
    . simp only [FreeF, List.mem_singleton] at hL; subst hL; simp at hne0
    . cases mem_freeF_bigAnd hR with | intro d hdp =>
      rcases mem_freeF_iff.mp hdp.2 with hdL | hdR
      . simp only [FreeF, List.mem_filter, mem_freeF_conj, List.mem_cons, List.not_mem_nil, or_false] at hdL
        rcases hdL.1 with rfl | (rfl | rfl)
        . simp at hdL
        . exact absurd rfl (bne_iff_ne.mp hne0)
        . simp at hdL
      . have h2 := freeF_relativize X1 _ z hdR; rw [freeF_mapEdge] at h2
        have hz0 := freeF_uniquePsiFormula T d z h2; subst hz0; simp at hne0
  have hactiveMatch_s : forall Z, Membership.mem (FreeS activeMatch) Z ->
      Z = X1 \/ Z = X2 \/ Z < T.nParams := by
    intro Z hZ
    rcases mem_freeS_imp.mp hZ with hL | hR
    . exact Or.inl (List.mem_singleton.mp hL)
    . cases mem_freeS_bigAnd hR with | intro d hdp =>
      rcases mem_freeS_iff.mp hdp.2 with hdL | hdR
      . simp only [FreeS, mem_freeS_conj, List.mem_singleton] at hdL
        rcases hdL with rfl | hfalse; exact Or.inr (Or.inl rfl); exact nomatch hfalse
      . rcases freeS_relativize X1 _ Z hdR with rfl | hm
        . exact Or.inl rfl
        . rw [freeS_mapEdge] at hm; exact Or.inr (Or.inr (freeS_uniquePsiFormula T d Z hm))
  have hedgeMatch_f : FreeF edgeMatch = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz
    have hz1 := (mem_freeF_allNode.mp hz).1; have hne0 := (mem_freeF_allNode.mp hz).2
    have hz2 := (mem_freeF_allNode.mp hz1).1; have hne1 := (mem_freeF_allNode.mp hz1).2
    have hz3 := (mem_freeF_allNode.mp hz2).1; have hne2 := (mem_freeF_allNode.mp hz2).2
    have hz4 := (mem_freeF_allNode.mp hz3).1; have hne3 := (mem_freeF_allNode.mp hz3).2
    cases mem_freeF_bigAnd hz4 with | intro c hcp =>
    cases mem_freeF_bigAnd hcp.2 with | intro d hdp =>
    cases mem_freeF_bigAnd hdp.2 with | intro d' hd'p =>
    rcases mem_freeF_imp.mp hd'p.2 with hL | hR
    . simp only [mem_freeF_conj, FreeF, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | (rfl | ((rfl | rfl) | (rfl | rfl))) <;> first
        | exact absurd rfl (bne_iff_ne.mp hne0) | exact absurd rfl (bne_iff_ne.mp hne1)
        | exact absurd rfl (bne_iff_ne.mp hne2) | exact absurd rfl (bne_iff_ne.mp hne3)
    . rcases mem_freeF_iff.mp hR with hRl | hRr
      . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hRl
        rcases hRl with rfl | rfl <;> first
          | exact absurd rfl (bne_iff_ne.mp hne2) | exact absurd rfl (bne_iff_ne.mp hne3)
      . have h2 := freeF_relativize X1 _ z hRr; rw [freeF_mapEdge] at h2
        rcases T.phi_freeF c d d' z h2 with rfl | rfl <;> first
          | exact absurd rfl (bne_iff_ne.mp hne0) | exact absurd rfl (bne_iff_ne.mp hne1)
  have hedgeMatch_s : forall Z, Membership.mem (FreeS edgeMatch) Z -> Z = X1 \/ Z < T.nParams := by
    intro Z hZ
    cases mem_freeS_bigAnd hZ with | intro c hcp =>
    cases mem_freeS_bigAnd hcp.2 with | intro d hdp =>
    cases mem_freeS_bigAnd hdp.2 with | intro d' hd'p =>
    rcases mem_freeS_imp.mp hd'p.2 with hL | hR
    . simp only [mem_freeS_conj, FreeS, List.mem_singleton] at hL
      rcases hL with rfl | (rfl | (h | h)) <;> first | exact Or.inl rfl | exact nomatch h
    . rcases mem_freeS_iff.mp hR with hRl | hRr
      . simp [FreeS] at hRl
      . rcases freeS_relativize X1 _ Z hRr with rfl | hm
        . exact Or.inl rfl
        . rw [freeS_mapEdge] at hm; exact Or.inr (T.phi_freeS c d d' Z hm)
  have hlabelMatch_f : FreeF labelMatch = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr; intro z hz
    have hz1 := (mem_freeF_allNode.mp hz).1; have hne0 := (mem_freeF_allNode.mp hz).2
    have hz2 := (mem_freeF_allNode.mp hz1).1; have hne1 := (mem_freeF_allNode.mp hz1).2
    cases mem_freeF_bigAnd hz2 with | intro d hdp =>
    rcases mem_freeF_imp.mp hdp.2 with hL | hR
    . simp only [mem_freeF_conj, FreeF, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | (rfl | (rfl | rfl)) <;> first
        | exact absurd rfl (bne_iff_ne.mp hne0) | exact absurd rfl (bne_iff_ne.mp hne1)
    . cases mem_freeF_bigAnd hR with | intro s hsp =>
      rcases mem_freeF_iff.mp hsp.2 with hL' | hR'
      . simp only [FreeF, List.mem_singleton] at hL'; subst hL'; simp at hne1
      . have h2 := freeF_relativize X1 _ z hR'; rw [freeF_mapEdge] at h2
        have hz0 := T.psi_freeF s d z h2; subst hz0; simp at hne0
  have hlabelMatch_s : forall Z, Membership.mem (FreeS labelMatch) Z ->
      Z = X1 \/ Z = X2 \/ Z < T.nParams := by
    intro Z hZ
    cases mem_freeS_bigAnd hZ with | intro d hdp =>
    rcases mem_freeS_imp.mp hdp.2 with hL | hR
    . simp only [mem_freeS_conj, FreeS, List.mem_singleton] at hL
      rcases hL with rfl | (rfl | h); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact nomatch h
    . cases mem_freeS_bigAnd hR with | intro s hsp =>
      rcases mem_freeS_iff.mp hsp.2 with hL' | hR'
      . simp [FreeS] at hL'
      . rcases freeS_relativize X1 _ Z hR' with rfl | hm
        . exact Or.inl rfl
        . rw [freeS_mapEdge] at hm; exact Or.inr (Or.inr (T.psi_freeS s d Z hm))
  have hbody_f : FreeF body = [] := by
    simp only [body, conj, FreeF, hnoCross_f, hchiRel_f, huniqOrig_f, hactiveMatch_f,
      hedgeMatch_f, hlabelMatch_f, List.append_nil]
  have hbody_s : forall Z, Membership.mem (FreeS body) Z -> Z = X1 \/ Z = X2 \/ Z < T.nParams := by
    intro Z hZ
    simp only [body, mem_freeS_conj] at hZ
    rcases hZ with h1 | h2 | h3 | h4 | h5 | h6
    . rcases hnoCross_s Z h1 with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    . rcases hchiRel_s Z h2 with rfl | hlt <;> first | exact Or.inl rfl | exact Or.inr (Or.inr hlt)
    . rcases huniqOrig_s Z h3 with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
    . exact hactiveMatch_s Z h4
    . rcases hedgeMatch_s Z h5 with rfl | hlt <;> first | exact Or.inl rfl | exact Or.inr (Or.inr hlt)
    . exact hlabelMatch_s Z h6
  have hpsi_closed : Closed psi := by
    have hpg_f : FreeF (pairGraphBodyFormula (Sigma := Sigma) (Gamma := Sum Gamma (Fin k)) X1 X2) = [] := by
      simp [pairGraphBodyFormula, conj, allNode, iff, imp, FreeF]
    have hpg_s : forall Z, Membership.mem (FreeS (pairGraphBodyFormula (Sigma := Sigma)
        (Gamma := Sum Gamma (Fin k)) X1 X2)) Z -> Z = X1 \/ Z = X2 := by
      intro Z hZ
      simp only [pairGraphBodyFormula, conj, allNode, iff, imp, FreeS, List.mem_append,
        List.mem_singleton] at hZ
      by_cases h1 : Z = X1
      . exact Or.inl h1
      . by_cases h2 : Z = X2
        . exact Or.inr h2
        . simp [h1, h2] at hZ
    refine And.intro ?_ ?_
    . apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      simp only [psi, FreeF, mem_freeF_conj, hpg_f, freeF_bindExSetsSubset, hbody_f,
        List.not_mem_nil, or_self] at hz
    . apply List.eq_nil_iff_forall_not_mem.mpr
      intro Z hZ
      simp only [psi, FreeS, List.mem_filter, mem_freeS_conj] at hZ
      rcases hZ.1 with h1 | h2
      . rcases hpg_s Z h1 with hzx | hzx
        . subst hzx; simp at hZ
        . subst hzx; simp at hZ
      . rcases freeS_bindExSetsSubset X1 T.nParams body Z h2 with hpair | hzx
        . rcases hbody_s Z hpair.2 with hzx | hzx | hlt
          . subst hzx; simp at hZ
          . subst hzx; simp at hZ
          . exact absurd (Nat.lt_of_le_of_lt hpair.1 hlt) (Nat.lt_irrefl _)
        . have hzx2 := hzx.2; subst hzx2; simp at hZ
  have hX1_ne_X2 : Not (X1 = X2) := by
    dsimp only [X1, X2, baseS, SVar]
    omega
  -- Semantic equivalence proof
  refine Exists.intro k (Exists.intro psi (And.intro hpsi_closed (And.intro ?_ ?_)))
  -- Direction 1: `evalClosed psi h -> ...`
  . intro h hev
    dsimp only [psi, evalClosed] at hev
    rw [eval] at hev
    cases hev with | intro V1 hev1 =>
    rw [eval] at hev1
    cases hev1 with | intro V2 hev2 =>
    rw [eval_conj] at hev2
    have hpg_body := hev2.1; have hbind := hev2.2; have hX2_ne_X1 : Not (X2 = X1) := Ne.symm hX1_ne_X2
    have hp : IsPairGraph h := by
      dsimp only [pairGraphBodyFormula] at hpg_body
      simp only [eval_conj, eval, eval_allNode, eval_iff, Valuation.updS, Valuation.updN,
        ite_true, hX1_ne_X2, hX2_ne_X1, (by decide : Not ((0 : FVar) = 1)), ite_false] at hpg_body
      exact Exists.intro V1 (Exists.intro V2 (And.intro hpg_body.1 (And.intro hpg_body.2.1
        (And.intro hpg_body.2.2.1 hpg_body.2.2.2))))
    have hcomp := isPairGraph_components hp
    have hV1 : forall v, (((defaultValuation h).updS X1 V1).updS X2 V2).fs X1 v <-> pairV1 h v := by
      intro v
      have h1 : pairV1 h v <-> V1 v := by
        dsimp [pairGraphBodyFormula] at hpg_body
        simp only [eval_conj, eval, eval_allNode, eval_iff, Valuation.updS, Valuation.updN,
          ite_true, hX1_ne_X2, hX2_ne_X1, (by decide : Not ((0 : FVar) = 1)), ite_false] at hpg_body
        constructor
        . intro hex; cases hex with | intro w hw => exact ((hpg_body.2.2.2 v w).mp hw).1
        . intro hv1
          cases hpg_body.2.1 with
          | intro w0 hw0 => exact Exists.intro w0 ((hpg_body.2.2.2 v w0).mpr (And.intro hv1 hw0))
      simp only [Valuation.updS, ite_true, hX1_ne_X2, ite_false]
      exact h1.symm
    have hV2 : forall v, (((defaultValuation h).updS X1 V1).updS X2 V2).fs X2 v <-> pairV2 h v := by
      intro v
      have h2 : pairV2 h v <-> V2 v := by
        dsimp [pairGraphBodyFormula] at hpg_body
        simp only [eval_conj, eval, eval_allNode, eval_iff, Valuation.updS, Valuation.updN,
          ite_true, hX1_ne_X2, hX2_ne_X1, (by decide : Not ((0 : FVar) = 1)), ite_false] at hpg_body
        constructor
        . intro hex; cases hex with | intro u hu => exact ((hpg_body.2.2.2 u v).mp hu).2
        . intro hv2
          cases hpg_body.1 with
          | intro u0 hu0 => exact Exists.intro u0 ((hpg_body.2.2.2 u0 v).mpr (And.intro hu0 hv2))
      simp only [Valuation.updS, ite_true]
      exact h2.symm
    cases (eval_bindExSetsSubset X1 T.nParams hX1_ge body _).mp hbind with | intro Y hYpair =>
    have hbody := hYpair.2
    let rhoB : Valuation h := {
      fn := (defaultValuation h).fn
      fs := fun Z => if hZ : Z < T.nParams then Y (Fin.mk Z hZ) else
        (((defaultValuation h).updS X1 V1).updS X2 V2).fs Z
    }
    have hrhoB_X1 : forall v, rhoB.fs X1 v <-> pairV1 h v := fun v => by
      have hnot : Not (X1 < T.nParams) := Nat.not_lt_of_le hX1_ge
      simp only [rhoB, hnot, dite_false]; exact hV1 v
    have hrhoB_X2 : forall v, rhoB.fs X2 v <-> pairV2 h v := fun v => by
      have hnot : Not (X2 < T.nParams) := Nat.not_lt_of_le (Nat.le_trans hX1_ge (Nat.le_succ _))
      simp only [rhoB, hnot, dite_false]; exact hV2 v
    have hrhoB_Y : forall Z (hZ : Z < T.nParams) v, rhoB.fs Z v <-> Y (Fin.mk Z hZ) v := fun Z hZ v => by
      simp only [rhoB, hZ, dite_true]
    dsimp only [body] at hbody
    rw [eval_conj6] at hbody
    have hnc := hbody.1; have hchi_ev := hbody.2.1; have huniq_ev := hbody.2.2.1
    have hact_ev := hbody.2.2.2.1; have hedge_ev := hbody.2.2.2.2.1; have hlab_ev := hbody.2.2.2.2.2
    -- Unpack `noCrossDGamma`
    have hnoD : forall u v (i : Fin k), h.edge u (dEdge i) v -> pairV1 h u /\ pairV2 h v := by
      dsimp only [noCrossDGamma] at hnc
      simp only [eval_allNode, eval_conj, eval_bigAnd, eval_imp, eval, Valuation.updN,
        ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hnc
      intro u v i he
      have h0 := (hnc u v).1 i (FinAlpha.mem_univ i) he
      exact And.intro ((hrhoB_X1 u).mp h0.1) ((hrhoB_X2 v).mp h0.2)
    have hnoD_in : forall u v i, h.edge u (Sum.inl (Sum.inr i)) v ->
        Not (pairV1 h u /\ pairV1 h v) /\ Not (pairV2 h u /\ pairV2 h v) := by
      intro u v i he
      have hd := hnoD u v i he
      refine And.intro (fun hpv => (hcomp.2.2.1 v).2 (And.intro hpv.2 hd.2))
        (fun hpv => (hcomp.2.2.1 u).2 (And.intro hd.1 hpv.1))
    refine Exists.intro hp (And.intro hnoD_in ?_)
    -- Build `g1 := dropDeltaComp1 hp` and `rho1`
    let g1 := dropDeltaComp1 hp
    let rho1 : Valuation g1 := {
      fn := fun _ => g1.finV.nonempty_witness
      fs := fun Z u => if hZ : Z < T.nParams then Y (Fin.mk Z hZ) u.1 else False
    }
    have hg1_chi : eval g1 rho1 T.chi := by
      refine (relativize_lift_eval_iff hp Y X1 T.chi
        (fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_maxAllS T.chi X1 hm) hX1_gt_chi))
        T.chi_freeS rhoB hrhoB_X1 hrhoB_Y rho1
        (fun x hx => by rw [T.chi_freeF] at hx; exact nomatch hx)
        (fun Z hZ u => by simp only [rho1, hZ, dite_true])).mpr hchi_ev
    let g2 := T.outGraph hwf g1 rho1 hg1_chi
    -- Unpack `uniqOrig`
    have huniq_ex : forall y : (dropDeltaComp2 hp).V,
        exists (i : Fin k) (x : g1.V), h.edge x.1 (dEdge i) y.1 /\
          (forall j : Fin k, forall z : h.V, h.edge z (dEdge j) y.1 -> j = i /\ z = x.1) := by
      dsimp only [uniqOrig] at huniq_ev
      rw [eval_conj] at huniq_ev
      have h1 := huniq_ev.1
      simp only [eval_allNode, eval_imp, eval, eval_bigOr, eval_conj, eval_bigAnd,
        eval_eqNode, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 1)), (by decide : Not ((0 : FVar) = 2)),
        (by decide : Not ((1 : FVar) = 0)), (by decide : Not ((1 : FVar) = 2)),
        (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)),
        ite_false, List.mem_filter] at h1
      intro y
      cases h1 y.1 ((hrhoB_X2 y.1).mpr y.2) with
      | intro i hip =>
        cases hip.2 with
        | intro x0 hx0p =>
          have hx01 := hx0p.1
          have hxy := hx0p.2.1
          have hother := hx0p.2.2.1
          have hsame := hx0p.2.2.2
          let x : g1.V := Subtype.mk x0 ((hrhoB_X1 x0).mp hx01)
          refine Exists.intro i (Exists.intro x (And.intro hxy (fun j z hj => ?_)))
          have hji : j = i := Classical.byContradiction (fun hne =>
            hother j (And.intro (FinAlpha.mem_univ j) (bne_iff_ne.mpr hne)) (Exists.intro z hj))
          subst hji
          exact And.intro rfl (hsame z hj)
    have huniq_fn : forall (x : g1.V) (i : Fin k) (y1 y2 : h.V),
        h.edge x.1 (dEdge i) y1 -> h.edge x.1 (dEdge i) y2 -> y1 = y2 := by
      dsimp only [uniqOrig] at huniq_ev
      rw [eval_conj] at huniq_ev
      have h2 := huniq_ev.2
      simp only [eval_allNode, eval_imp, eval_bigAnd, eval_conj, eval_eqNode, eval,
        Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 1)), (by decide : Not ((0 : FVar) = 2)),
        (by decide : Not ((1 : FVar) = 2)), ite_false] at h2
      intro x i y1 y2 h1 h2e
      exact h2 x.1 ((hrhoB_X1 x.1).mpr x.2) i (FinAlpha.mem_univ i) y1 y2 (And.intro h1 h2e)
    -- Unpack `activeMatch`
    have hact_iff : forall (x : g1.V) (d : D),
        (exists y : (dropDeltaComp2 hp).V, h.edge x.1 (dEdge (finAlphaToFin d)) y.1) <->
        transducerActive T g1 rho1 d x := by
      dsimp only [activeMatch] at hact_ev
      simp only [eval_allNode, eval_imp, eval_bigAnd, eval_conj, eval_iff, eval, Valuation.updN,
        ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hact_ev
      intro x d
      have ha := hact_ev x.1 ((hrhoB_X1 x.1).mpr x.2) d (FinAlpha.mem_univ d)
      have hrel : eval g1 (rho1.updN 0 x) (uniquePsiFormula T d) <->
          eval h (rhoB.updN 0 x.1) (relativize X1 (mapEdge liftG (uniquePsiFormula T d))) := by
        refine relativize_lift_eval_iff hp Y X1 (uniquePsiFormula T d)
          (fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_maxAllS _ X1 hm) (hX1_gt_uniq d)))
          (freeS_uniquePsiFormula T d) (rhoB.updN 0 x.1)
          (fun v => by simp only [Valuation.updN]; exact hrhoB_X1 v)
          (fun Z hZ v => by simp only [Valuation.updN]; exact hrhoB_Y Z hZ v)
          (rho1.updN 0 x)
          (fun z hz => by
            have hz0 := freeF_uniquePsiFormula T d z hz
            subst hz0; simp [Valuation.updN])
          (fun Z hZ u => by simp only [Valuation.updN, rho1, hZ, dite_true])
      have h1 : (exists y : (dropDeltaComp2 hp).V, h.edge x.1 (dEdge (finAlphaToFin d)) y.1) <->
          eval h (rhoB.updN 0 x.1) (relativize X1 (mapEdge liftG (uniquePsiFormula T d))) := by
        refine Iff.trans ?_ ha
        constructor
        . intro hex; cases hex with
          | intro y hy => exact Exists.intro y.1 (And.intro ((hrhoB_X2 y.1).mpr y.2) hy)
        . intro hex; cases hex with
          | intro y hyp => exact Exists.intro (Subtype.mk y ((hrhoB_X2 y).mp hyp.1)) hyp.2
      exact h1.trans (hrel.symm.trans (eval_uniquePsiFormula T g1 (rho1.updN 0 x) d))
    -- Unpack `edgeMatch`
    have hedge_iff : forall (x x' : g1.V) (y y' : (dropDeltaComp2 hp).V) (d d' : D) (c : Gamma),
        h.edge x.1 (dEdge (finAlphaToFin d)) y.1 ->
        h.edge x'.1 (dEdge (finAlphaToFin d')) y'.1 ->
        ((dropDeltaComp2 hp).edge y c y' <->
          eval g1 ((rho1.updN 0 x).updN 1 x') (T.phi c d d')) := by
      dsimp only [edgeMatch] at hedge_ev
      simp only [eval_allNode, eval_bigAnd, eval_imp, eval_conj, eval_iff, eval,
        Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 1)), (by decide : Not ((0 : FVar) = 2)),
        (by decide : Not ((0 : FVar) = 3)), (by decide : Not ((1 : FVar) = 2)),
        (by decide : Not ((1 : FVar) = 3)), (by decide : Not ((2 : FVar) = 3)),
        ite_false] at hedge_ev
      intro x x' y y' d d' c hx hy
      have he := hedge_ev x.1 x'.1 y.1 y'.1 c (FinAlpha.mem_univ c) d (FinAlpha.mem_univ d)
        d' (FinAlpha.mem_univ d')
        (And.intro ((hrhoB_X1 x.1).mpr x.2) (And.intro ((hrhoB_X1 x'.1).mpr x'.2) (And.intro hx hy)))
      have hrel : eval g1 ((rho1.updN 0 x).updN 1 x') (T.phi c d d') <->
          eval h ((((rhoB.updN 0 x.1).updN 1 x'.1).updN 2 y.1).updN 3 y'.1)
            (relativize X1 (mapEdge liftG (T.phi c d d'))) := by
        refine relativize_lift_eval_iff hp Y X1 (T.phi c d d')
          (fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_maxAllS _ X1 hm) (hX1_gt_phi c d d')))
          (T.phi_freeS c d d') _
          (fun v => by simp only [Valuation.updN]; exact hrhoB_X1 v)
          (fun Z hZ v => by simp only [Valuation.updN]; exact hrhoB_Y Z hZ v)
          ((rho1.updN 0 x).updN 1 x')
          (fun z hz => by
            rcases T.phi_freeF c d d' z hz with rfl | rfl
            . simp [Valuation.updN, (by decide : Not ((0 : FVar) = 1)),
                (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((0 : FVar) = 3))]
            . simp [Valuation.updN, (by decide : Not ((1 : FVar) = 2)),
                (by decide : Not ((1 : FVar) = 3))])
          (fun Z hZ u => by simp only [Valuation.updN, rho1, hZ, dite_true])
      exact he.trans hrel.symm
    -- Unpack `labelMatch`
    have hlab_iff : forall (x : g1.V) (y : (dropDeltaComp2 hp).V) (d : D) (s : Sigma),
        h.edge x.1 (dEdge (finAlphaToFin d)) y.1 ->
        ((dropDeltaComp2 hp).label y = s <-> eval g1 (rho1.updN 0 x) (T.psi s d)) := by
      dsimp only [labelMatch] at hlab_ev
      simp only [eval_allNode, eval_bigAnd, eval_imp, eval_conj, eval_iff, eval,
        Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hlab_ev
      intro x y d s hxy
      have hl := hlab_ev x.1 y.1 d (FinAlpha.mem_univ d)
        (And.intro ((hrhoB_X1 x.1).mpr x.2) (And.intro ((hrhoB_X2 y.1).mpr y.2) hxy))
        s (FinAlpha.mem_univ s)
      have hrel : eval g1 (rho1.updN 0 x) (T.psi s d) <->
          eval h ((rhoB.updN 0 x.1).updN 1 y.1) (relativize X1 (mapEdge liftG (T.psi s d))) := by
        refine relativize_lift_eval_iff hp Y X1 (T.psi s d)
          (fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_maxAllS _ X1 hm) (hX1_gt_psi s d)))
          (T.psi_freeS s d) _
          (fun v => by simp only [Valuation.updN]; exact hrhoB_X1 v)
          (fun Z hZ v => by simp only [Valuation.updN]; exact hrhoB_Y Z hZ v)
          (rho1.updN 0 x)
          (fun z hz => by
            have hz0 := T.psi_freeF s d z hz
            subst hz0
            simp [Valuation.updN, (by decide : Not ((0 : FVar) = 1))])
          (fun Z hZ u => by simp only [Valuation.updN, rho1, hZ, dite_true])
      exact hl.trans hrel.symm
    -- Build `GraphIso g2 (dropDeltaComp2 hp)`
    have hto : forall p : g2.V, exists y : (dropDeltaComp2 hp).V,
        h.edge p.1.2.1 (dEdge (finAlphaToFin p.1.1)) y.1 :=
      fun p => (hact_iff p.1.2 p.1.1).mpr p.2
    let toFun : g2.V -> (dropDeltaComp2 hp).V := fun p => Classical.choose (hto p)
    have hto_spec : forall p : g2.V, h.edge p.1.2.1 (dEdge (finAlphaToFin p.1.1)) (toFun p).1 :=
      fun p => Classical.choose_spec (hto p)
    let invFun : (dropDeltaComp2 hp).V -> g2.V := fun y =>
      let i := Classical.choose (huniq_ex y)
      let x := Classical.choose (Classical.choose_spec (huniq_ex y))
      Subtype.mk (finAlphaOfFin i, x) ((hact_iff x (finAlphaOfFin i)).mp (Exists.intro y (by
        have hsp := (Classical.choose_spec (Classical.choose_spec (huniq_ex y))).1
        rwa [finAlpha_right_inv])))
    have hinv_spec : forall y : (dropDeltaComp2 hp).V,
        h.edge (invFun y).1.2.1 (dEdge (finAlphaToFin (invFun y).1.1)) y.1 := by
      intro y
      dsimp only [invFun]
      rw [finAlpha_right_inv]
      exact (Classical.choose_spec (Classical.choose_spec (huniq_ex y))).1
    have hiso2 : GraphIso g2 (dropDeltaComp2 hp) := {
      toFun := toFun
      invFun := invFun
      left_inv := fun p => by
        apply Subtype.ext
        have hy := hinv_spec (toFun p)
        have hp_edge := hto_spec p
        have hspec := (Classical.choose_spec (Classical.choose_spec (huniq_ex (toFun p)))).2
          (finAlphaToFin p.1.1) p.1.2.1 hp_edge
        have hd : (invFun (toFun p)).1.1 = p.1.1 := by
          apply finAlphaToFin_inj
          dsimp only [invFun]
          rw [finAlpha_right_inv]
          exact hspec.1.symm
        have hx : (invFun (toFun p)).1.2 = p.1.2 := Subtype.ext hspec.2.symm
        exact Prod.ext hd hx
      right_inv := fun y => by
        apply Subtype.ext
        exact huniq_fn (invFun y).1.2 (finAlphaToFin (invFun y).1.1) (toFun (invFun y)).1 y.1
          (hto_spec (invFun y)) (hinv_spec y)
      map_edge := fun p c q => (hedge_iff p.1.2 q.1.2 (toFun p) (toFun q) p.1.1 q.1.1 c
        (hto_spec p) (hto_spec q)).symm
      map_label := fun p => by
        have h1 := hlab_iff p.1.2 (toFun p) p.1.1 (g2.label p) (hto_spec p)
        exact h1.mpr ((transducer_outGraph_label_iff T hwf g1 rho1 hg1_chi p (g2.label p)).mp rfl)
    }
    refine Exists.intro g1 (Exists.intro rho1 (Exists.intro hg1_chi (And.intro rfl ?_)))
    exact Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro hiso2)
  -- Direction 2: `transducerRel T hwf G1 G2 -> ...`
  . intro G1 G2 htr
    cases htr with | intro g1 htr1 =>
    cases htr1 with | intro rho1 htr2 =>
    cases htr2 with | intro hg1_chi htr3 =>
    have hG1 := htr3.1; have hG2 := htr3.2
    let g2 := T.outGraph hwf g1 rho1 hg1_chi
    let h : FinGraph Sigma GPair := {
      V := Sum g1.V g2.V
      finV := g1.finV.sum g2.finV
      edge := fun u c v =>
        match u, c, v with
        | Sum.inl u1, Sum.inl (Sum.inl g), Sum.inl u2 => g1.edge u1 g u2
        | Sum.inr v1, Sum.inl (Sum.inl g), Sum.inr v2 => g2.edge v1 g v2
        | Sum.inl u1, Sum.inl (Sum.inr i), Sum.inr v2 =>
            v2.1.1 = finAlphaOfFin i /\ v2.1.2 = u1
        | Sum.inl _, Sum.inr (), Sum.inr _ => True
        | _, _, _ => False
      loopless := fun u c he => by
        cases u with
        | inl u1 => cases c with
          | inl cg => cases cg with
            | inl g => exact g1.loopless u1 g he
            | inr i => exact he
          | inr u0 => exact he
        | inr v1 => cases c with
          | inl cg => cases cg with
            | inl g => exact g2.loopless v1 g he
            | inr i => exact he
          | inr u0 => exact he
      label := fun u => match u with | Sum.inl u1 => g1.label u1 | Sum.inr v2 => g2.label v2
    }
    have hp : IsPairGraph h := by
      refine Exists.intro (fun u => match u with | Sum.inl _ => True | Sum.inr _ => False)
        (Exists.intro (fun u => match u with | Sum.inl _ => False | Sum.inr _ => True)
          (And.intro (Exists.intro (Sum.inl g1.finV.nonempty_witness) True.intro)
            (And.intro (Exists.intro (Sum.inr g2.finV.nonempty_witness) True.intro)
              (And.intro ?_ ?_))))
      . intro u
        cases u with
        | inl _ => exact And.intro (Or.inl True.intro) (fun hf => hf.2)
        | inr _ => exact And.intro (Or.inr True.intro) (fun hf => hf.1)
      . intro u v
        cases u <;> cases v <;> simp [h]
    have hpV1 : forall u : h.V, pairV1 h u <-> exists u1 : g1.V, u = Sum.inl u1 := by
      intro u; constructor
      . intro hex; cases hex with
        | intro v hv =>
          cases u with
          | inl u1 => exact Exists.intro u1 rfl
          | inr v1 => cases v <;> exact False.elim hv
      . intro hex; cases hex with
        | intro u1 hu1 =>
          subst hu1; exact Exists.intro (Sum.inr g2.finV.nonempty_witness) True.intro
    have hpV2 : forall v : h.V, pairV2 h v <-> exists v2 : g2.V, v = Sum.inr v2 := by
      intro v; constructor
      . intro hex; cases hex with
        | intro u hu =>
          cases v with
          | inl u1 => cases u <;> exact False.elim hu
          | inr v2 => exact Exists.intro v2 rfl
      . intro hex; cases hex with
        | intro v2 hv2 =>
          subst hv2; exact Exists.intro (Sum.inl g1.finV.nonempty_witness) True.intro
    have hbad1 : forall {x : h.V} {v1 : g2.V}, pairV1 h x -> x = Sum.inr v1 -> False := by
      intro x v1 hpv hx
      cases (hpV1 x).mp hpv with
      | intro _ hc => rw [hx] at hc; cases hc
    have hbad2 : forall {x : h.V} {u1 : g1.V}, pairV2 h x -> x = Sum.inl u1 -> False := by
      intro x u1 hpv hx
      cases (hpV2 x).mp hpv with
      | intro _ hc => rw [hx] at hc; cases hc
    let toFun1 : (dropDeltaComp1 hp).V -> g1.V := fun u =>
      match u with
      | Subtype.mk (Sum.inl u1) _ => u1
      | Subtype.mk (Sum.inr _) hpv => False.elim (hbad1 hpv rfl)
    let toFun2 : (dropDeltaComp2 hp).V -> g2.V := fun v =>
      match v with
      | Subtype.mk (Sum.inr v2) _ => v2
      | Subtype.mk (Sum.inl _) hpv => False.elim (hbad2 hpv rfl)
    let hiso1 : GraphIso (dropDeltaComp1 hp) g1 := {
      toFun := toFun1
      invFun := fun u1 => Subtype.mk (Sum.inl u1) ((hpV1 (Sum.inl u1)).mpr (Exists.intro u1 rfl))
      left_inv := fun u => by cases u with | mk uv up => cases uv with
        | inl u1 => rfl
        | inr _ => exact False.elim (hbad1 up rfl)
      right_inv := fun _ => rfl
      map_edge := fun u c v => by cases u with | mk uv up => cases uv with
        | inr _ => exact False.elim (hbad1 up rfl)
        | inl u1 => cases v with | mk vv vp => cases vv with
          | inr _ => exact False.elim (hbad1 vp rfl)
          | inl u2 => exact Iff.rfl
      map_label := fun u => by cases u with | mk uv up => cases uv with
        | inr _ => exact False.elim (hbad1 up rfl)
        | inl u1 => rfl
    }
    let hiso2 : GraphIso (dropDeltaComp2 hp) g2 := {
      toFun := toFun2
      invFun := fun v2 => Subtype.mk (Sum.inr v2) ((hpV2 (Sum.inr v2)).mpr (Exists.intro v2 rfl))
      left_inv := fun v => by cases v with | mk vv vp => cases vv with
        | inl _ => exact False.elim (hbad2 vp rfl)
        | inr v2 => rfl
      right_inv := fun _ => rfl
      map_edge := fun u c v => by cases u with | mk uv up => cases uv with
        | inl _ => exact False.elim (hbad2 up rfl)
        | inr v1 => cases v with | mk vv vp => cases vv with
          | inl _ => exact False.elim (hbad2 vp rfl)
          | inr v2 => exact Iff.rfl
      map_label := fun v => by cases v with | mk vv vp => cases vv with
        | inl _ => exact False.elim (hbad2 vp rfl)
        | inr v2 => rfl
    }
    -- Evaluate `psi` on `h`
    let S1 : h.V -> Prop := fun u => match u with | Sum.inl _ => True | Sum.inr _ => False
    let S2 : h.V -> Prop := fun u => match u with | Sum.inl _ => False | Sum.inr _ => True
    let Y : Fin T.nParams -> h.V -> Prop := fun i u =>
      match u with | Sum.inl u1 => rho1.fs i.val u1 | Sum.inr _ => False
    let rho0 : Valuation h := ((defaultValuation h).updS X1 S1).updS X2 S2
    have hX2_ne_X1 : Not (X2 = X1) := Ne.symm hX1_ne_X2
    have hev_psi : evalClosed psi h := by
      dsimp only [psi, evalClosed]
      rw [eval]
      refine Exists.intro S1 ?_
      rw [eval]
      refine Exists.intro S2 ?_
      rw [eval_conj]
      constructor
      . dsimp [pairGraphBodyFormula]
        simp only [eval_conj, eval, eval_allNode, eval_iff, Valuation.updS, Valuation.updN,
          ite_true, hX1_ne_X2, hX2_ne_X1, (by decide : Not ((0 : FVar) = 1)), ite_false]
        refine And.intro (Exists.intro (Sum.inl g1.finV.nonempty_witness) True.intro)
          (And.intro (Exists.intro (Sum.inr g2.finV.nonempty_witness) True.intro) (And.intro ?_ ?_))
        . intro u; cases u <;> simp [S1, S2]
        . intro u v; cases u <;> cases v <;> simp [h, S1, S2]
      . refine (eval_bindExSetsSubset X1 T.nParams hX1_ge body _).mpr ?_
        refine Exists.intro Y (And.intro ?_ ?_)
        . intro i u hu
          cases u with
          | inl _ => simp only [Valuation.updS, hX1_ne_X2, ite_true, ite_false, S1]
          | inr _ => exact False.elim hu
        . let rhoB : Valuation h := {
            fn := (defaultValuation h).fn
            fs := fun Z => if hZ : Z < T.nParams then Y (Fin.mk Z hZ) else rho0.fs Z
          }
          have hrhoB_X1 : forall v, rhoB.fs X1 v <-> pairV1 h v := by
            intro v
            have hnot : Not (X1 < T.nParams) := Nat.not_lt_of_le hX1_ge
            simp only [rhoB, rho0, hnot, dite_false, Valuation.updS, hX1_ne_X2, ite_true, ite_false]
            rw [hpV1 v]
            cases v with
            | inl u1 => simp [S1]; exact Exists.intro u1 rfl
            | inr _ => simp [S1]
          have hrhoB_X2 : forall v, rhoB.fs X2 v <-> pairV2 h v := by
            intro v
            have hX2_ge : T.nParams <= X2 := Nat.le_trans hX1_ge (Nat.le_succ _)
            have hnot : Not (X2 < T.nParams) := Nat.not_lt_of_le hX2_ge
            simp only [rhoB, rho0, hnot, dite_false, Valuation.updS, ite_true]
            rw [hpV2 v]
            cases v with
            | inl _ => simp [S2]
            | inr v2 => simp [S2]; exact Exists.intro v2 rfl
          have hrhoB_Y : forall Z (hZ : Z < T.nParams) v, rhoB.fs Z v <-> Y (Fin.mk Z hZ) v := by
            intro Z hZ v; simp only [rhoB, hZ, dite_true]
          change eval h rhoB body
          dsimp only [body]
          rw [eval_conj6]
          refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
          -- 1. `noCrossDGamma`
          . dsimp only [noCrossDGamma]
            simp only [eval_allNode, eval_conj, eval_bigAnd, eval_imp, eval, Valuation.updN,
              ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
            intro u v
            refine And.intro (fun i _ he => ?_) (fun c _ he => ?_)
            . cases u with
              | inl u1 => cases v with
                | inl u2 => exact False.elim he
                | inr v2 => exact (And.intro
                    ((hrhoB_X1 _).mpr ((hpV1 _).mpr (Exists.intro u1 rfl)))
                    ((hrhoB_X2 _).mpr ((hpV2 _).mpr (Exists.intro v2 rfl))))
              | inr v1 => exact False.elim he
            . cases u with
              | inl u1 => cases v with
                | inl u2 => exact Or.inl (And.intro
                    ((hrhoB_X1 _).mpr ((hpV1 _).mpr (Exists.intro u1 rfl)))
                    ((hrhoB_X1 _).mpr ((hpV1 _).mpr (Exists.intro u2 rfl))))
                | inr v2 => exact False.elim he
              | inr v1 => cases v with
                | inl u2 => exact False.elim he
                | inr v2 => exact Or.inr (And.intro
                    ((hrhoB_X2 _).mpr ((hpV2 _).mpr (Exists.intro v1 rfl)))
                    ((hrhoB_X2 _).mpr ((hpV2 _).mpr (Exists.intro v2 rfl))))
          -- 2. `chiRel`
          . let rhoDrop : Valuation (dropDeltaComp1 hp) :=
              { fn := fun x => hiso1.invFun (rho1.fn x), fs := fun Z u => rho1.fs Z (hiso1.toFun u) }
            have hg1_drop : eval (dropDeltaComp1 hp) rhoDrop T.chi := by
              have hiso_ev := (graphIso_eval_iff hiso1 T.chi rhoDrop).mpr
              refine hiso_ev ?_
              refine (eval_congr_free T.chi (fun x _ => ?_) (fun Z _ v => ?_)).mp hg1_chi
              . simp [Valuation.mapIso, rhoDrop, hiso1.right_inv]
              . simp [Valuation.mapIso, rhoDrop, hiso1.right_inv]
            refine (relativize_lift_eval_iff hp Y X1 T.chi
              (fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_maxAllS T.chi X1 hm) hX1_gt_chi))
              T.chi_freeS rhoB hrhoB_X1 hrhoB_Y rhoDrop
              (fun x hx => by rw [T.chi_freeF] at hx; exact nomatch hx)
              (fun Z hZ u => by
                cases u with | mk uv up => cases uv with
                | inl _ => exact Iff.rfl
                | inr _ => exact False.elim (hbad1 up rfl))).mp hg1_drop
          -- 3. `uniqOrig`
          . dsimp only [uniqOrig]
            rw [eval_conj]
            constructor
            . simp only [eval_allNode, eval_imp, eval, eval_bigOr, eval_conj, eval_bigAnd,
                eval_eqNode, Valuation.updN, ite_true,
                (by decide : Not ((0 : FVar) = 1)), (by decide : Not ((0 : FVar) = 2)),
                (by decide : Not ((1 : FVar) = 0)), (by decide : Not ((1 : FVar) = 2)),
                (by decide : Not ((2 : FVar) = 0)), (by decide : Not ((2 : FVar) = 1)),
                ite_false, List.mem_filter]
              intro v hv
              cases (hpV2 v).mp ((hrhoB_X2 v).mp hv) with
              | intro v2 hv2 =>
                subst hv2
                refine Exists.intro (finAlphaToFin v2.1.1) (And.intro (FinAlpha.mem_univ _)
                  (Exists.intro (Sum.inl v2.1.2) (And.intro ((hrhoB_X1 _).mpr ((hpV1 _).mpr
                    (Exists.intro v2.1.2 rfl))) (And.intro (And.intro (finAlpha_left_inv _).symm rfl)
                    (And.intro ?_ ?_)))))
                . intro j hj hex
                  cases hex with | intro z hz =>
                  cases z with
                  | inr _ => exact False.elim hz
                  | inl z1 =>
                      have heq : finAlphaToFin v2.1.1 = j := by
                        apply nodup_getElem_inj (FinAlpha.nodup_univ : (FinAlpha.univ : List D).Nodup)
                        exact (finAlpha_left_inv v2.1.1).trans hz.1
                      exact bne_iff_ne.mp hj.2 heq.symm
                . intro z hz
                  cases z with
                  | inr _ => exact False.elim hz
                  | inl z1 => exact congrArg Sum.inl hz.2.symm
            . simp only [eval_allNode, eval_imp, eval_bigAnd, eval_conj, eval_eqNode, eval,
                Valuation.updN, ite_true,
                (by decide : Not ((0 : FVar) = 1)), (by decide : Not ((0 : FVar) = 2)),
                (by decide : Not ((1 : FVar) = 2)), ite_false]
              intro u hu i _ v1 v2 h12
              have h1 := h12.1; have h2 := h12.2
              cases u with
              | inr _ => exact False.elim (hbad1 ((hrhoB_X1 _).mp hu) rfl)
              | inl u1 =>
                  cases v1 with
                  | inl _ => exact False.elim h1
                  | inr w1 => cases v2 with
                    | inl _ => exact False.elim h2
                    | inr w2 =>
                        have hw : w1 = w2 := Subtype.ext (Prod.ext (h1.1.trans h2.1.symm)
                          (h1.2.trans h2.2.symm))
                        subst hw; rfl
          -- 4. `activeMatch`
          . dsimp only [activeMatch]
            simp only [eval_allNode, eval_imp, eval_bigAnd, eval_conj, eval_iff, eval, Valuation.updN,
              ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
            intro u hu d _
            cases (hpV1 u).mp ((hrhoB_X1 u).mp hu) with
            | intro u1 hu1 =>
              subst hu1
              let xD : (dropDeltaComp1 hp).V :=
                Subtype.mk (Sum.inl u1) ((hpV1 (Sum.inl u1)).mpr (Exists.intro u1 rfl))
              let rhoDrop : Valuation (dropDeltaComp1 hp) :=
                { fn := fun _ => xD, fs := fun Z w => rho1.fs Z (hiso1.toFun w) }
              have hg1_uniq : eval (dropDeltaComp1 hp) rhoDrop (uniquePsiFormula T d) <->
                  eval g1 (rho1.updN 0 u1) (uniquePsiFormula T d) := by
                have hiso_ev := graphIso_eval_iff hiso1 (uniquePsiFormula T d) rhoDrop
                refine hiso_ev.trans (eval_congr_free (uniquePsiFormula T d) (fun z hz => ?_)
                  (fun Z _ w => ?_))
                . have hz0 := freeF_uniquePsiFormula T d z hz; subst hz0
                  simp [Valuation.mapIso, rhoDrop, hiso1, toFun1, xD, Valuation.updN]
                . simp [Valuation.mapIso, rhoDrop, hiso1.right_inv, Valuation.updN]
              have hrel : eval (dropDeltaComp1 hp) rhoDrop (uniquePsiFormula T d) <->
                  eval h (rhoB.updN 0 (Sum.inl u1))
                    (relativize X1 (mapEdge liftG (uniquePsiFormula T d))) := by
                refine relativize_lift_eval_iff hp Y X1 (uniquePsiFormula T d)
                  (fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_maxAllS _ X1 hm) (hX1_gt_uniq d)))
                  (freeS_uniquePsiFormula T d) (rhoB.updN 0 (Sum.inl u1))
                  (fun v => by simp only [Valuation.updN]; exact hrhoB_X1 v)
                  (fun Z hZ v => by simp only [Valuation.updN]; exact hrhoB_Y Z hZ v)
                  rhoDrop
                  (fun z hz => by
                    have hz0 := freeF_uniquePsiFormula T d z hz; subst hz0
                    simp [Valuation.updN, rhoDrop, xD])
                  (fun Z hZ w => by
                    cases w with | mk wv wp => cases wv with
                    | inl _ => exact Iff.rfl
                    | inr _ => exact False.elim (hbad1 wp rfl))
              dsimp only [Valuation.updN] at hrel
              rw [<- hrel, hg1_uniq, eval_uniquePsiFormula]
              constructor
              . intro hex; cases hex with
                | intro v hvp =>
                  have hv := hvp.2
                  cases v with
                  | inl _ => exact False.elim hv
                  | inr v2 =>
                      have hd_eq : v2.1.1 = d := hv.1.trans (finAlpha_left_inv d)
                      have hu_eq : v2.1.2 = u1 := hv.2
                      cases v2.2 with
                      | intro s hs =>
                        have hs1 := hs.1; rw [hd_eq, hu_eq] at hs1
                        refine Exists.intro s (And.intro hs1 (fun s' hs' => ?_))
                        rw [<- hd_eq, <- hu_eq] at hs'
                        exact hs.2 s' hs'
              . intro hact
                let v2 : g2.V := Subtype.mk (d, u1) hact
                refine Exists.intro (Sum.inr v2) (And.intro ((hrhoB_X2 _).mpr ((hpV2 _).mpr
                  (Exists.intro v2 rfl))) ?_)
                exact And.intro (finAlpha_left_inv d).symm rfl
          -- 5. `edgeMatch`
          . dsimp only [edgeMatch]
            simp only [eval_allNode, eval_bigAnd, eval_imp, eval_conj, eval_iff, eval,
              Valuation.updN, ite_true,
              (by decide : Not ((0 : FVar) = 1)), (by decide : Not ((0 : FVar) = 2)),
              (by decide : Not ((0 : FVar) = 3)), (by decide : Not ((1 : FVar) = 2)),
              (by decide : Not ((1 : FVar) = 3)), (by decide : Not ((2 : FVar) = 3)),
              ite_false]
            intro u u' v v' c _ d _ d' _ hpre
            have hu := hpre.1
            have hu' := hpre.2.1
            have huv := hpre.2.2.1
            have huv' := hpre.2.2.2
            cases (hpV1 u).mp ((hrhoB_X1 u).mp hu) with
            | intro u1 hu1 =>
              subst hu1
              cases (hpV1 u').mp ((hrhoB_X1 u').mp hu') with
              | intro u1' hu1' =>
                subst hu1'
                cases v with
                | inl _ => exact False.elim huv
                | inr v2 => cases v' with
                  | inl _ => exact False.elim huv'
                  | inr v2' =>
                      have hd1 : v2.1.1 = d := huv.1.trans (finAlpha_left_inv d)
                      have hu1e : v2.1.2 = u1 := huv.2
                      have hd2 : v2'.1.1 = d' := huv'.1.trans (finAlpha_left_inv d')
                      have hu2e : v2'.1.2 = u1' := huv'.2
                      let xD : (dropDeltaComp1 hp).V :=
                        Subtype.mk (Sum.inl u1) ((hpV1 (Sum.inl u1)).mpr (Exists.intro u1 rfl))
                      let xD' : (dropDeltaComp1 hp).V :=
                        Subtype.mk (Sum.inl u1') ((hpV1 (Sum.inl u1')).mpr (Exists.intro u1' rfl))
                      let rhoDrop : Valuation (dropDeltaComp1 hp) := {
                        fn := fun z => if z = 0 then xD else xD'
                        fs := fun Z w => rho1.fs Z (hiso1.toFun w)
                      }
                      have hg1_phi : eval (dropDeltaComp1 hp) rhoDrop (T.phi c d d') <->
                          eval g1 ((rho1.updN 0 u1).updN 1 u1') (T.phi c d d') := by
                        have hiso_ev := graphIso_eval_iff hiso1 (T.phi c d d') rhoDrop
                        refine hiso_ev.trans (eval_congr_free (T.phi c d d') (fun z hz => ?_)
                          (fun Z _ w => ?_))
                        . rcases T.phi_freeF c d d' z hz with rfl | rfl
                          . simp [Valuation.mapIso, rhoDrop, hiso1, toFun1, xD, Valuation.updN]
                          . simp [Valuation.mapIso, rhoDrop, hiso1, toFun1, xD', Valuation.updN]
                        . simp [Valuation.mapIso, rhoDrop, hiso1.right_inv, Valuation.updN]
                      have hrel : eval (dropDeltaComp1 hp) rhoDrop (T.phi c d d') <->
                          eval h ((((rhoB.updN 0 (Sum.inl u1)).updN 1 (Sum.inl u1')).updN 2
                            (Sum.inr v2)).updN 3 (Sum.inr v2'))
                            (relativize X1 (mapEdge liftG (T.phi c d d'))) := by
                        refine relativize_lift_eval_iff hp Y X1 (T.phi c d d')
                          (fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_maxAllS _ X1 hm) (hX1_gt_phi c d d')))
                          (T.phi_freeS c d d') _
                          (fun w => by simp only [Valuation.updN]; exact hrhoB_X1 w)
                          (fun Z hZ w => by simp only [Valuation.updN]; exact hrhoB_Y Z hZ w)
                          rhoDrop
                          (fun z hz => by
                            rcases T.phi_freeF c d d' z hz with rfl | rfl
                            . simp [Valuation.updN, rhoDrop, xD, (by decide : Not ((0 : FVar) = 1)),
                                (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((0 : FVar) = 3))]
                            . simp [Valuation.updN, rhoDrop, xD', (by decide : Not ((1 : FVar) = 2)),
                                (by decide : Not ((1 : FVar) = 3))])
                          (fun Z hZ w => by
                            cases w with | mk wv wp => cases wv with
                            | inl _ => exact Iff.rfl
                            | inr _ => exact False.elim (hbad1 wp rfl))
                      dsimp only [Valuation.updN] at hrel
                      rw [<- hrel, hg1_phi]
                      dsimp only [h, liftG, g2, MSOGraphTransducer.outGraph]
                      rw [hd1, hu1e, hd2, hu2e] <;> exact Iff.rfl
          -- 6. `labelMatch`
          . dsimp only [labelMatch]
            simp only [eval_allNode, eval_bigAnd, eval_imp, eval_conj, eval_iff, eval,
              Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
            intro u v d _ hpre s _
            have hu := hpre.1
            have huv := hpre.2.2
            cases (hpV1 u).mp ((hrhoB_X1 u).mp hu) with
            | intro u1 hu1 =>
              subst hu1
              cases v with
              | inl _ => exact False.elim huv
              | inr v2 =>
                  have hv2_eq : v2.1 = (d, u1) :=
                    Prod.ext (huv.1.trans (finAlpha_left_inv d)) huv.2
                  let xD : (dropDeltaComp1 hp).V :=
                    Subtype.mk (Sum.inl u1) ((hpV1 (Sum.inl u1)).mpr (Exists.intro u1 rfl))
                  let rhoDrop : Valuation (dropDeltaComp1 hp) :=
                    { fn := fun _ => xD, fs := fun Z w => rho1.fs Z (hiso1.toFun w) }
                  have hg1_psi : eval (dropDeltaComp1 hp) rhoDrop (T.psi s d) <->
                      eval g1 (rho1.updN 0 u1) (T.psi s d) := by
                    have hiso_ev := graphIso_eval_iff hiso1 (T.psi s d) rhoDrop
                    refine hiso_ev.trans (eval_congr_free (T.psi s d) (fun z hz => ?_)
                      (fun Z _ w => ?_))
                    . have hz0 := T.psi_freeF s d z hz; subst hz0
                      simp [Valuation.mapIso, rhoDrop, hiso1, toFun1, xD, Valuation.updN]
                    . simp [Valuation.mapIso, rhoDrop, hiso1.right_inv, Valuation.updN]
                  have hrel : eval (dropDeltaComp1 hp) rhoDrop (T.psi s d) <->
                      eval h ((rhoB.updN 0 (Sum.inl u1)).updN 1 (Sum.inr v2))
                        (relativize X1 (mapEdge liftG (T.psi s d))) := by
                    refine relativize_lift_eval_iff hp Y X1 (T.psi s d)
                      (fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_maxAllS _ X1 hm) (hX1_gt_psi s d)))
                      (T.psi_freeS s d) _
                      (fun w => by simp only [Valuation.updN]; exact hrhoB_X1 w)
                      (fun Z hZ w => by simp only [Valuation.updN]; exact hrhoB_Y Z hZ w)
                      rhoDrop
                      (fun z hz => by
                        have hz0 := T.psi_freeF s d z hz; subst hz0
                        simp [Valuation.updN, rhoDrop, xD, (by decide : Not ((0 : FVar) = 1))])
                      (fun Z hZ w => by
                        cases w with | mk wv wp => cases wv with
                        | inl _ => exact Iff.rfl
                        | inr _ => exact False.elim (hbad1 wp rfl))
                  dsimp only [Valuation.updN] at hrel
                  rw [<- hrel, hg1_psi]
                  dsimp only [h]
                  rw [transducer_outGraph_label_iff T hwf g1 rho1 hg1_chi v2 s, hv2_eq] <;> exact Iff.rfl
    exact Exists.intro h (And.intro hev_psi (Exists.intro hp (And.intro
      ((Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro hiso1)).trans hG1)
      ((Quotient.sound (s := graphIsoSetoid Sigma Gamma) (Nonempty.intro hiso2)).trans hG2))))

/-- Storage type whose configurations are MSO-definable abstract graphs and whose instructions
are well-formed MSO graph transductions (Section 7.1). -/
def IsMSODefinableStorage {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) : Prop :=
  exists (Sigma Gamma : Type) (_ : FinAlpha Sigma) (_ : DecidableEq Sigma)
      (_ : FinAlpha Gamma) (_ : DecidableEq Gamma)
      (phi_c : MSOFormula Sigma Gamma) (hcl : Closed phi_c)
      (g_in : FinGraph Sigma Gamma) (hgin : evalClosed phi_c g_in)
      (Th : Type) (_ : FinAlpha Th) (_ : DecidableEq Th)
      (T : Th -> Type)
      (trans : forall t, MSOGraphTransducer Sigma Gamma (T t))
      (hwf : forall t, WellFormedTransducer (trans t)),
    (forall t G1 G2, transducerRel (trans t) (hwf t) G1 G2 ->
      evalAbs phi_c hcl G1 /\ evalAbs phi_c hcl G2) /\
    Nonempty (StorageIso S
      ({ c_in := Subtype.mk (Quotient.mk _ g_in) hgin
         m := fun t c1 c2 => transducerRel (trans t) (hwf t) c1.1 c2.1 } :
        StorageType { G : AbstractGraph Sigma Gamma // evalAbs phi_c hcl G } Th))

/-- Helper: storage isomorphism composition. -/
def StorageIso.trans {C1 : Type u} {T1 : Type v} {C2 : Type 1} {T2 : Type} {C3 : Type 1} {T3 : Type}
    {S1 : StorageType C1 T1} {S2 : StorageType C2 T2} {S3 : StorageType C3 T3}
    (i12 : StorageIso S1 S2) (i23 : StorageIso S2 S3) : StorageIso S1 S3 where
  eCfg := {
    toFun := fun c => i23.eCfg.toFun (i12.eCfg.toFun c)
    invFun := fun c => i12.eCfg.invFun (i23.eCfg.invFun c)
    left_inv := fun c => by rw [i23.eCfg.left_inv, i12.eCfg.left_inv]
    right_inv := fun c => by rw [i12.eCfg.right_inv, i23.eCfg.right_inv]
  }
  eTheta := {
    toFun := fun t => i23.eTheta.toFun (i12.eTheta.toFun t)
    invFun := fun t => i12.eTheta.invFun (i23.eTheta.invFun t)
    left_inv := fun t => by rw [i23.eTheta.left_inv, i12.eTheta.left_inv]
    right_inv := fun t => by rw [i12.eTheta.right_inv, i23.eTheta.right_inv]
  }
  map_init := by dsimp only; rw [i12.map_init, i23.map_init]
  map_m := fun t c1 c2 => (i12.map_m t c1 c2).trans
    (i23.map_m (i12.eTheta.toFun t) (i12.eCfg.toFun c1) (i12.eCfg.toFun c2))

/-- Corollary 7.2: every MSO-definable storage type is MSO-expressible. -/
theorem cor7_2_definable_expressible {Cfg : Type u} {Theta : Type v}
    (S : StorageType Cfg Theta) (hdef : IsMSODefinableStorage S) :
    IsMSOExpressibleStorage S := by
  cases hdef with | intro Sigma h1 => cases h1 with | intro Gamma h2 =>
  cases h2 with | intro hfs h3 => cases h3 with | intro hds h4 =>
  cases h4 with | intro hfg h5 => cases h5 with | intro hdg h6 =>
  cases h6 with | intro phi_c h7 => cases h7 with | intro hcl h8 =>
  cases h8 with | intro g_in h9 => cases h9 with | intro hgin h10 =>
  cases h10 with | intro Th h11 => cases h11 with | intro hfth h12 =>
  cases h12 with | intro hdth h13 => cases h13 with | intro Dfam h14 =>
  cases h14 with | intro trans h15 => cases h15 with | intro hwf h16 =>
  have hm_cfg := h16.1
  cases h16.2 with | intro iso1 =>
  letI := hfs; letI := hds; letI := hfg; letI := hdg; letI := hfth; letI := hdth
  have hm_exp : forall t : Th, MSOExpressibleRel (fun G1 G2 =>
      transducerRel (trans t) (hwf t) G1 G2) := fun t =>
    thm7_1_transduction_expressible (trans t) (hwf t)
  cases obs3_2_disjointify phi_c hcl g_in hgin
    (fun t G1 G2 => transducerRel (trans t) (hwf t) G1 G2) hm_cfg hm_exp with | intro Sigma' h17 =>
  cases h17 with | intro Gamma' h18 => cases h18 with | intro M' h19 => cases h19 with | intro iso2 =>
  exact Exists.intro Sigma' (Exists.intro Gamma' (Exists.intro M'
    (Nonempty.intro (StorageIso.trans iso1 iso2))))

end PNP.Engelfriet20
