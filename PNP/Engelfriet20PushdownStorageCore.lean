/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20AutomaticStorageCore

/-!
# Pushdown of Storage and Theorem 7.5 (`Engelfriet20PushdownStorageCore`)

Self-contained zero-Mathlib, zero-black-box formalization of Section 7.3 (`P(S)` and
Theorem 7.5) of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **Abstract Pushdown Storage Type (`PushdownSym`, `PushdownInst`, `pushdownStorage`):**
   - Pushdown alphabet `Omega = {alpha, beta, gamma}`, `top`/`pop`/`push` instructions,
     stack configurations above the fixed bottom cell `(gamma, c_in)`, and isomorphism
     transport `pushdownStorage_iso`.
2. **Repaired Configuration Formula (`barPhiC`) and Pair-Graph Implementation (`barPushdownStorage`):**
   - Disjoint edge alphabet `GammaBar Gamma = Gamma (+) (Omega (+) Unit)`, `toAeGraph`/`barFromAe`
     translation, strengthened configuration formula `barPhiC` enforcing `phi_c` on every
     component and `not edge_d`, `d`-isomorphism pair-graph formulas excluding stray intermediate
     edges, and `thm7_5_pushdown_bet`.
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

universe u v u1 v1 u2 v2

/-! ## Section 1: Abstract Pushdown Operator `P(S)` (Section 7.3) -/

/-- Fixed three-symbol pushdown alphabet `Omega = {alpha, beta, gamma}` (Section 7.3). -/
inductive PushdownSym : Type where
  -- First pushdown symbol `alpha`.
  | alpha : PushdownSym
  -- Second pushdown symbol `beta`.
  | beta : PushdownSym
  -- Initial bottom pushdown symbol `gamma`.
  | gamma : PushdownSym
  deriving DecidableEq

/-- `FinAlpha` instance for `PushdownSym`. -/
instance instFinAlphaPushdownSym : FinAlpha PushdownSym where
  univ := [PushdownSym.alpha, PushdownSym.beta, PushdownSym.gamma]
  nodup_univ := by decide
  mem_univ w := by cases w <;> decide

/-- Instruction alphabet of `P(S)` for a base storage instruction type `Theta` (Section 7.3). -/
inductive PushdownInst (Theta : Type v) : Type v where
  -- Top-symbol test `top(omega)`.
  | top : PushdownSym -> PushdownInst Theta
  -- Pop instruction `pop` (enabled iff stack has at least two cells).
  | pop : PushdownInst Theta
  -- Push instruction `push(omega, theta)` transforming top storage configuration by `theta`.
  | push : PushdownSym -> Theta -> PushdownInst Theta

/-- `DecidableEq` instance for `PushdownInst Theta`. -/
instance instDecEqPushdownInst {Theta : Type v} [DecidableEq Theta] :
    DecidableEq (PushdownInst Theta) := by
  intro a b
  cases a with
  | top w1 =>
      cases b with
      | top w2 =>
          by_cases h : w1 = w2
          . subst h; exact isTrue rfl
          . exact isFalse (fun h0 => by cases h0; exact h rfl)
      | pop => exact isFalse (fun h0 => by cases h0)
      | push _ _ => exact isFalse (fun h0 => by cases h0)
  | pop =>
      cases b with
      | top _ => exact isFalse (fun h0 => by cases h0)
      | pop => exact isTrue rfl
      | push _ _ => exact isFalse (fun h0 => by cases h0)
  | push w1 t1 =>
      cases b with
      | top _ => exact isFalse (fun h0 => by cases h0)
      | pop => exact isFalse (fun h0 => by cases h0)
      | push w2 t2 =>
          by_cases hw : w1 = w2
          . subst hw
            by_cases ht : t1 = t2
            . subst ht; exact isTrue rfl
            . exact isFalse (fun h0 => by cases h0; exact ht rfl)
          . exact isFalse (fun h0 => by cases h0; exact hw rfl)

/-- Helper for `List.Nodup` under `List.map` by an injective function. -/
private theorem nodup_map_inj' {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall a1 a2, f a1 = f a2 -> a1 = a2) :
    forall {xs : List alpha}, xs.Nodup -> (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hc := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr (And.intro ?_ (nodup_map_inj' hinj hc.2))
      intro hm
      cases List.mem_map.mp hm with
      | intro y hy =>
          have hxy := hinj y x hy.2
          subst hxy
          exact hc.1 hy.1

/-- Helper for `List.Nodup` under `List.flatMap` with pairwise disjoint mapped lists. -/
private theorem nodup_flatMap_disjoint' {alpha beta : Type} (f : alpha -> List beta)
    (hndf : forall a, (f a).Nodup)
    (hdisj : forall a1 a2 b, Membership.mem (f a1) b -> Membership.mem (f a2) b -> a1 = a2) :
    forall {xs : List alpha}, xs.Nodup -> (xs.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have hc := List.nodup_cons.mp hnd
      have ih := nodup_flatMap_disjoint' f hndf hdisj hc.2
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr (And.intro (hndf x) (And.intro ih ?_))
      intro b hb1 c hc2 heq
      subst heq
      cases List.mem_flatMap.mp hc2 with
      | intro y hy =>
          have hxy := hdisj x y b hb1 hy.2
          subst hxy
          exact hc.1 hy.1

/-- `FinAlpha` instance for `PushdownInst Theta`. -/
instance instFinAlphaPushdownInst {Theta : Type} [FinAlpha Theta] :
    FinAlpha (PushdownInst Theta) where
  univ :=
    (FinAlpha.univ : List PushdownSym).map PushdownInst.top ++
    [PushdownInst.pop] ++
    (FinAlpha.univ : List PushdownSym).flatMap (fun w =>
      (FinAlpha.univ : List Theta).map (fun t => PushdownInst.push w t))
  nodup_univ := by
    refine List.nodup_append.mpr (And.intro (List.nodup_append.mpr (And.intro ?_ (And.intro ?_ ?_)))
      (And.intro ?_ ?_))
    . refine nodup_map_inj' ?_ FinAlpha.nodup_univ
      intro a b h; cases h; rfl
    . exact List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)
    . intro x hx y hy heq
      subst heq
      cases List.mem_map.mp hx with
      | intro _ hx =>
          cases List.mem_singleton.mp hy
          cases hx.2
    . refine nodup_flatMap_disjoint' _ ?_ ?_ FinAlpha.nodup_univ
      . intro w; refine nodup_map_inj' ?_ FinAlpha.nodup_univ
        intro t1 t2 h; cases h; rfl
      . intro w1 w2 b hb1 hb2
        cases List.mem_map.mp hb1 with
        | intro _ h1 =>
            cases List.mem_map.mp hb2 with
            | intro _ h2 =>
                rw [<- h1.2] at h2; cases h2.2; rfl
    . intro x hx y hy heq
      subst heq
      cases List.mem_flatMap.mp hy with
      | intro w hyw =>
          cases List.mem_map.mp hyw.2 with
          | intro t hy =>
              cases List.mem_append.mp hx with
              | inl hx1 =>
                  cases List.mem_map.mp hx1 with
                  | intro _ hx1 => rw [<- hx1.2] at hy; cases hy.2
              | inr hx2 => cases List.mem_singleton.mp hx2; cases hy.2
  mem_univ x := by
    cases x with
    | top w =>
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr (Exists.intro w (And.intro (FinAlpha.mem_univ w) rfl))))
    | pop =>
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    | push w t =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro w (And.intro (FinAlpha.mem_univ w)
          (List.mem_map.mpr (Exists.intro t (And.intro (FinAlpha.mem_univ t) rfl))))))

/-- Top pushdown cell `(omega, c)` of a pushdown configuration `s` (stored top-first above the
fixed bottom cell `(gamma, S.c_in)`). -/
def pushdownTopCell {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) :
    List (Prod PushdownSym Cfg) -> Prod PushdownSym Cfg
  | [] => (PushdownSym.gamma, S.c_in)
  | p :: _ => p

/-- Pushdown of storage type `P(S)` (Section 7.3). Configurations `List (PushdownSym x Cfg)`
encode the cells stacked above the fixed bottom cell `(gamma, S.c_in)` in top-first order. -/
def pushdownStorage {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) :
    StorageType (List (Prod PushdownSym Cfg)) (PushdownInst Theta) where
  c_in := []
  m inst s1 s2 :=
    match inst with
    | .top w => s1 = s2 /\ (pushdownTopCell S s1).1 = w
    | .pop => exists p, s1 = p :: s2
    | .push w t => exists c', S.m t (pushdownTopCell S s1).2 c' /\ s2 = (w, c') :: s1

/-- `P` preserves storage isomorphism: `StorageIso S1 S2 -> StorageIso (P(S1)) (P(S2))`. -/
def pushdownStorage_iso {Cfg1 : Type u1} {Theta1 : Type v1} {Cfg2 : Type u2} {Theta2 : Type v2}
    {S1 : StorageType Cfg1 Theta1} {S2 : StorageType Cfg2 Theta2}
    (iso : StorageIso S1 S2) :
    StorageIso (pushdownStorage S1) (pushdownStorage S2) where
  eCfg := {
    toFun := List.map (fun p => (p.1, iso.eCfg.toFun p.2))
    invFun := List.map (fun p => (p.1, iso.eCfg.invFun p.2))
    left_inv := fun xs => by
      induction xs with
      | nil => rfl
      | cons p rest ih => simp [iso.eCfg.left_inv, ih]
    right_inv := fun xs => by
      induction xs with
      | nil => rfl
      | cons p rest ih => simp [iso.eCfg.right_inv, ih]
  }
  eTheta := {
    toFun := fun inst => match inst with
      | .top w => .top w
      | .pop => .pop
      | .push w t => .push w (iso.eTheta.toFun t)
    invFun := fun inst => match inst with
      | .top w => .top w
      | .pop => .pop
      | .push w t => .push w (iso.eTheta.invFun t)
    left_inv := fun inst => by cases inst <;> simp [iso.eTheta.left_inv]
    right_inv := fun inst => by cases inst <;> simp [iso.eTheta.right_inv]
  }
  map_init := rfl
  map_m := fun inst s1 s2 => by
    cases inst with
    | top w =>
        dsimp only [pushdownStorage]
        have htop : (pushdownTopCell S2 (s1.map (fun p => (p.1, iso.eCfg.toFun p.2)))).1 =
            (pushdownTopCell S1 s1).1 := by
          cases s1 <;> rfl
        rw [htop]
        constructor
        . intro h; cases h.1; exact And.intro rfl h.2
        . intro h
          have hs : s1 = s2 := by
            have h1 := congrArg (List.map (fun p : Prod PushdownSym Cfg2 =>
              (p.1, iso.eCfg.invFun p.2))) h.1
            simpa [List.map_map, Function.comp_def, iso.eCfg.left_inv] using h1
          exact And.intro hs h.2
    | pop =>
        dsimp only [pushdownStorage]
        constructor
        . intro h; cases h with | intro p hp => cases hp; exact Exists.intro (p.1, iso.eCfg.toFun p.2) rfl
        . intro h; cases h with
          | intro p hp =>
              cases s1 with
              | nil => simp at hp
              | cons q rest =>
                  simp only [List.map_cons, List.cons.injEq] at hp
                  have hrest : rest = s2 := by
                    have h1 := congrArg (List.map (fun p : Prod PushdownSym Cfg2 =>
                      (p.1, iso.eCfg.invFun p.2))) hp.2
                    simpa [List.map_map, Function.comp_def, iso.eCfg.left_inv] using h1
                  exact Exists.intro q (congrArg (List.cons q) hrest)
    | push w t =>
        dsimp only [pushdownStorage]
        have htop2 : (pushdownTopCell S2 (s1.map (fun p => (p.1, iso.eCfg.toFun p.2)))).2 =
            iso.eCfg.toFun (pushdownTopCell S1 s1).2 := by
          cases s1 with
          | nil => exact iso.map_init.symm
          | cons _ _ => rfl
        rw [htop2]
        constructor
        . intro h
          cases h with
          | intro c' hc =>
              cases hc.2
              exact Exists.intro (iso.eCfg.toFun c') (And.intro ((iso.map_m t _ c').mp hc.1) rfl)
        . intro h
          cases h with
          | intro c2' hc =>
              refine Exists.intro (iso.eCfg.invFun c2') (And.intro ((iso.map_m t _ _).mpr ?_) ?_)
              . rw [iso.eCfg.right_inv]; exact hc.1
              . have h1 := congrArg (List.map (fun p : Prod PushdownSym Cfg2 =>
                    (p.1, iso.eCfg.invFun p.2))) hc.2
                simpa [List.map_map, Function.comp_def, iso.eCfg.left_inv] using h1

/-! ## Section 2: Disjoint Alphabet `GammaBar`, `toAeGraph`, and Repaired `bar(phi)_c` -/

/-- Extended edge alphabet `Gamma U Omega U {d}` with disjoint constructors (`[EV20-P2-2]`). -/
abbrev GammaBar (Gamma : Type) : Type :=
  Sum Gamma (Sum PushdownSym Unit)

private theorem freeS_conj' {Sigma Gamma : Type} (p q : MSOFormula Sigma Gamma) :
    FreeS (conj p q) = FreeS p ++ FreeS q := rfl

private theorem freeS_imp' {Sigma Gamma : Type} (p q : MSOFormula Sigma Gamma) :
    FreeS (imp p q) = FreeS p ++ FreeS q := rfl

private theorem freeS_iff' {Sigma Gamma : Type} (p q : MSOFormula Sigma Gamma) :
    FreeS (iff p q) = (FreeS p ++ FreeS q) ++ (FreeS q ++ FreeS p) := rfl

private theorem freeS_allNode' {Sigma Gamma : Type} (x : FVar)
    (p : MSOFormula Sigma Gamma) :
    FreeS (allNode x p) = FreeS p := rfl

/-- `GammaBar Gamma` helper: lifted `Gamma` edge label. -/
abbrev liftGamma {Gamma : Type} (c : Gamma) : GammaBar Gamma := Sum.inl c

/-- Lift a pushdown edge label into `GammaBar Gamma`. -/
abbrev liftOmega {Gamma : Type} (w : PushdownSym) : GammaBar Gamma := Sum.inr (Sum.inl w)

/-- Distinguished intermediate `d`-edge label in `GammaBar Gamma`. -/
abbrev dBarLabel {Gamma : Type} : GammaBar Gamma := Sum.inr (Sum.inr ())

/-- View a graph over `(Sigma, GammaBar Gamma)` as a graph over `(Sigma, Gamma (+) Option PushdownSym)`
by dropping `d`-edges and setting `none`-edges to `False`. -/
def toAeGraph {Sigma Gamma : Type} (g : FinGraph Sigma (GammaBar Gamma)) :
    FinGraph Sigma (Sum Gamma (Option PushdownSym)) where
  V := g.V
  finV := g.finV
  edge u c v := match c with
    | Sum.inl g0 => g.edge u (Sum.inl g0) v
    | Sum.inr (some w) => g.edge u (Sum.inr (Sum.inl w)) v
    | Sum.inr none => False
  loopless u c he := by
    rcases c with g0 | (_ | w)
    . exact g.loopless u (Sum.inl g0) he
    . exact he
    . exact g.loopless u (Sum.inr (Sum.inl w)) he
  label := g.label

/-- Translate a formula over `(Sigma, Gamma (+) Option PushdownSym)` to `(Sigma, GammaBar Gamma)`
replacing `none`-edges by an identically false formula on `(x, y)` preserving `FreeF`/`AllS`. -/
def barFromAe {Sigma Gamma : Type} :
    MSOFormula Sigma (Sum Gamma (Option PushdownSym)) -> MSOFormula Sigma (GammaBar Gamma)
  | .lab s x => .lab s x
  | .edge (Sum.inl g0) x y => .edge (Sum.inl g0) x y
  | .edge (Sum.inr (some w)) x y => .edge (Sum.inr (Sum.inl w)) x y
  | .edge (Sum.inr none) x y =>
      conj (.edge (dBarLabel : GammaBar Gamma) x y) (.neg (.edge (dBarLabel : GammaBar Gamma) x y))
  | .mem x X => .mem x X
  | .neg phi => .neg (barFromAe phi)
  | .disj phi psi => .disj (barFromAe phi) (barFromAe psi)
  | .exNode x phi => .exNode x (barFromAe phi)
  | .exSet X phi => .exSet X (barFromAe phi)

/-- Free first-order variable preservation for `barFromAe`. -/
theorem mem_freeF_barFromAe {Sigma Gamma : Type} :
    forall (phi : MSOFormula Sigma (Sum Gamma (Option PushdownSym))) (z : FVar),
      Membership.mem (FreeF (barFromAe phi)) z <-> Membership.mem (FreeF phi) z
  | .lab _ _, _ => Iff.rfl
  | .edge (Sum.inl _) _ _, _ => Iff.rfl
  | .edge (Sum.inr (some _)) _ _, _ => Iff.rfl
  | .edge (Sum.inr none) x y, z => by
      simp only [barFromAe, conj, FreeF, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_self]
  | .mem _ _, _ => Iff.rfl
  | .neg phi, z => mem_freeF_barFromAe phi z
  | .disj phi psi, z => by
      simp only [barFromAe, FreeF, List.mem_append]
      exact or_congr (mem_freeF_barFromAe phi z) (mem_freeF_barFromAe psi z)
  | .exNode x phi, z => by
      simp only [barFromAe, FreeF, List.mem_filter]
      exact and_congr (mem_freeF_barFromAe phi z) Iff.rfl
  | .exSet _ phi, z => mem_freeF_barFromAe phi z

/-- `barFromAe` preserves `FreeS` identically. -/
theorem freeS_barFromAe {Sigma Gamma : Type} :
    forall phi : MSOFormula Sigma (Sum Gamma (Option PushdownSym)),
      FreeS (barFromAe phi) = FreeS phi
  | .lab _ _ => rfl
  | .edge (Sum.inl _) _ _ => rfl
  | .edge (Sum.inr (some _)) _ _ => rfl
  | .edge (Sum.inr none) _ _ => rfl
  | .mem _ _ => rfl
  | .neg phi => freeS_barFromAe phi
  | .disj phi psi => by simp [barFromAe, FreeS, freeS_barFromAe phi, freeS_barFromAe psi]
  | .exNode _ phi => freeS_barFromAe phi
  | .exSet _ phi => by simp [barFromAe, FreeS, freeS_barFromAe phi]

/-- `barFromAe` preserves `AllS` identically. -/
theorem allS_barFromAe {Sigma Gamma : Type} :
    forall phi : MSOFormula Sigma (Sum Gamma (Option PushdownSym)),
      AllS (barFromAe phi) = AllS phi
  | .lab _ _ => rfl
  | .edge (Sum.inl _) _ _ => rfl
  | .edge (Sum.inr (some _)) _ _ => rfl
  | .edge (Sum.inr none) _ _ => rfl
  | .mem _ _ => rfl
  | .neg phi => allS_barFromAe phi
  | .disj phi psi => by simp [barFromAe, AllS, allS_barFromAe phi, allS_barFromAe psi]
  | .exNode _ phi => allS_barFromAe phi
  | .exSet _ phi => by simp [barFromAe, AllS, allS_barFromAe phi]

/-- `barFromAe` preserves `Closed`. -/
theorem closed_barFromAe {Sigma Gamma : Type}
    {phi : MSOFormula Sigma (Sum Gamma (Option PushdownSym))} (hcl : Closed phi) :
    Closed (barFromAe phi) := by
  refine And.intro (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)) ((freeS_barFromAe phi).trans hcl.2)
  have h0 := (mem_freeF_barFromAe phi z).mp hz
  rw [hcl.1] at h0; exact nomatch h0

/-- Exact semantic correspondence between `barFromAe phi` on `g` and `phi` on `toAeGraph g`. -/
theorem eval_barFromAe_iff {Sigma Gamma : Type} {g : FinGraph Sigma (GammaBar Gamma)} :
    forall (phi : MSOFormula Sigma (Sum Gamma (Option PushdownSym))) (rho : Valuation g),
      eval g rho (barFromAe phi) <->
        eval (toAeGraph g) ({ fn := rho.fn, fs := rho.fs } : Valuation (toAeGraph g)) phi
  | .lab _ _, _ => Iff.rfl
  | .edge (Sum.inl _) _ _, _ => Iff.rfl
  | .edge (Sum.inr (some _)) _ _, _ => Iff.rfl
  | .edge (Sum.inr none) x y, rho => by
      simp only [barFromAe, eval_conj, eval, toAeGraph]
      exact Iff.intro (fun h => h.2 h.1) (fun h => False.elim h)
  | .mem _ _, _ => Iff.rfl
  | .neg phi, rho => not_congr (eval_barFromAe_iff phi rho)
  | .disj phi psi, rho => or_congr (eval_barFromAe_iff phi rho) (eval_barFromAe_iff psi rho)
  | .exNode x phi, rho => exists_congr (fun u => eval_barFromAe_iff phi (rho.updN x u))
  | .exSet X phi, rho => exists_congr (fun U => eval_barFromAe_iff phi (rho.updS X U))

/-- Induced `Gamma`-subgraph of a single component `i` in a `GammaBar Gamma` graph. -/
noncomputable def barCompSubgraph {Sigma Gamma : Type} (g : FinGraph Sigma (GammaBar Gamma))
    {n : Nat} (comp : g.V -> Fin (n + 1)) (i : Fin (n + 1))
    (hne : exists u : g.V, comp u = i) : FinGraph Sigma Gamma where
  V := { u : g.V // comp u = i }
  finV := g.finV.subtype (fun u => comp u = i) hne
  edge u c v := g.edge u.1 (Sum.inl c) v.1
  loopless u c := g.loopless u.1 (Sum.inl c)
  label u := g.label u.1

/-- Semantic decomposition witnessing that `g` is a valid `bar(P)(M)` storage configuration. -/
structure BarPushdownDecomp {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (g : FinGraph Sigma (GammaBar Gamma)) where
  -- Number of pushdown transitions above the bottom cell (`n + 1` components).
  n : Nat
  -- Pushdown symbols labeling the `n` bridges `V_0 -> ... -> V_n`.
  ws : List PushdownSym
  -- Length invariant `ws.length = n`.
  ws_len : ws.length = n
  -- Component assignment `V -> Fin (n + 1)`.
  comp : g.V -> Fin (n + 1)
  -- Every component is nonempty.
  comp_nonempty : forall i : Fin (n + 1), exists u : g.V, comp u = i
  -- Absence of stray `d`-edges inside `g` (`[EV20-P2-2]`).
  no_d : forall u v, Not (g.edge u dBarLabel v)
  -- Every `Gamma`-edge stays within a single component.
  gamma_same_comp : forall u c v, g.edge u (Sum.inl c) v -> comp u = comp v
  -- Exact `Omega`-bridge correspondence.
  omega_bridge : forall u w v, g.edge u (liftOmega w) v <->
    exists h : (comp v).val = (comp u).val + 1,
      w = ws[(comp u).val]'(Nat.lt_of_lt_of_eq (by have := (comp v).isLt; omega) ws_len.symm)
  -- First component `g[V_0]` is isomorphic to `M.g_in`.
  init_iso : Nonempty (GraphIso
    (barCompSubgraph g comp (Fin.mk 0 (Nat.zero_lt_succ n))
      (comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ n)))) M.g_in)
  -- Every component `g[V_i]` satisfies `M.phi_c` (`[EV20-P2-2]`).
  comp_valid : forall i : Fin (n + 1),
    evalClosed M.phi_c (barCompSubgraph g comp i (comp_nonempty i))

/-- Lift a `BarPushdownDecomp` to a `StringLikeDecomp M PushdownSym (toAeGraph g)`. -/
def BarPushdownDecomp.toStringLike {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (GammaBar Gamma)} (d : BarPushdownDecomp M g) :
    StringLikeDecomp M PushdownSym (toAeGraph g) where
  n := d.n
  tr := d.ws.map some
  tr_len := by simp [d.ws_len]
  comp := d.comp
  comp_nonempty := d.comp_nonempty
  gamma_local u c v he := Or.inl (d.gamma_same_comp u c v he)
  ae_bridge u a v := by
    cases a with
    | none =>
        constructor
        . intro he; exact False.elim he
        . intro h
          cases h with
          | intro hlt ha =>
              have hidx : (d.comp u).val < d.ws.length := by
                rw [d.ws_len]; have := (d.comp v).isLt; omega
              have hget : (d.ws.map some)[(d.comp u).val]'(by simpa using hidx) =
                  some (d.ws[(d.comp u).val]'hidx) := List.getElem_map _
              rw [hget] at ha; cases ha
    | some w =>
        have hb := d.omega_bridge u w v
        dsimp only [toAeGraph, liftOmega] at hb |-
        rw [hb]
        constructor
        . intro h
          cases h with
          | intro hlt hw =>
              cases hw
              exact Exists.intro hlt (by simp)
        . intro h
          cases h with
          | intro hlt ha =>
              have hidx : (d.comp u).val < d.ws.length := by
                rw [d.ws_len]; have := (d.comp v).isLt; omega
              have hget : (d.ws.map some)[(d.comp u).val]'(by simpa using hidx) =
                  some (d.ws[(d.comp u).val]'hidx) := List.getElem_map _
              rw [hget] at ha
              exact Exists.intro hlt (Option.some.inj ha)
  init_iso := by
    cases d.init_iso with
    | intro iso =>
        refine Nonempty.intro {
          toFun := iso.toFun
          invFun := iso.invFun
          left_inv := iso.left_inv
          right_inv := iso.right_inv
          map_edge := fun u c' v => by
            cases c' with
            | inl c =>
                constructor
                . intro he; exact Exists.intro c (And.intro ((iso.map_edge u c v).mp he) rfl)
                . intro h; cases h with | intro c0 hc => cases hc.2; exact (iso.map_edge u c v).mpr hc.1
            | inr a =>
                constructor
                . intro he
                  cases a with
                  | none => exact False.elim he
                  | some w =>
                      have hstep := ((d.omega_bridge u.1 w v.1).mp he).1
                      have hv0 : (d.comp v.1).val = 0 := congrArg Fin.val v.2
                      rw [hv0] at hstep; exact False.elim (Nat.succ_ne_zero _ hstep.symm)
                . intro h; cases h with | intro _ hc => cases hc.2
          map_label := iso.map_label
        }

/-- Uniqueness of `BarPushdownDecomp` (`n`, `ws`, `comp`). -/
theorem barPushdownDecomp_unique {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (GammaBar Gamma)} (d1 d2 : BarPushdownDecomp M g) :
    d1.n = d2.n /\ d1.ws = d2.ws /\ forall u : g.V, (d1.comp u).val = (d2.comp u).val := by
  have hu := stringLike_decomp_unique d1.toStringLike d2.toStringLike
  refine And.intro hu.1 (And.intro ?_ hu.2.2)
  have htr : d1.ws.map some = d2.ws.map some := hu.2.1
  apply List.ext_getElem (by
    have h1 := congrArg List.length htr; simp only [List.length_map] at h1; exact h1)
  intro i hi1 hi2
  have hg := congrArg (fun xs : List (Option PushdownSym) => xs[i]?) htr
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.map_some, Option.some.injEq] at hg
  exact hg

/-- Equivalence-class formula `ec_Omega(x, X)` over `(Sigma, GammaBar Gamma)`. -/
def ecOmegaFormula {Sigma Gamma : Type} (x : FVar) (X : SVar) :
    MSOFormula Sigma (GammaBar Gamma) :=
  allNode (x + 1) (iff (.mem (x + 1) X) (barFromAe (eqAeFormula PushdownSym x (x + 1))))

/-- Fresh set variable index used to relativize `M.phi_c` inside `barPhiC`. -/
noncomputable def barXcomp {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) : SVar :=
  maxAllS (mapEdge (Sum.inl : Gamma -> GammaBar Gamma) M.phi_c) + 1

/-- Repaired configuration formula `bar(phi)_c` for `bar(P)(M)` (`[EV20-P2-2]`):
conjoins `string-like_Omega`, intra-component `Gamma`-edges, `not edge_d`, and `M.phi_c`
on every component `V_i`. -/
noncomputable def barPhiC {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    MSOFormula Sigma (GammaBar Gamma) :=
  letI := M.finGamma
  letI := M.decGamma
  let barStringLike := barFromAe (stringLikeFormula M PushdownSym)
  let noGammaCross := allNode 0 (allNode 1 (imp
    (bigOr (FinAlpha.univ : List Gamma) (fun c => .edge (Sum.inl c) 0 1))
    (barFromAe (eqAeFormula PushdownSym 0 1))))
  let noDEdge := allNode 0 (allNode 1 (.neg (.edge (dBarLabel : GammaBar Gamma) 0 1)))
  let phiGamma : MSOFormula Sigma (GammaBar Gamma) := mapEdge Sum.inl M.phi_c
  let Xcomp : SVar := barXcomp M
  let allCompsValid := allSet Xcomp (imp (.exNode 0 (ecOmegaFormula 0 Xcomp))
    (relativize Xcomp phiGamma))
  conj barStringLike (conj noGammaCross (conj noDEdge allCompsValid))

private theorem free_ecOmegaFormula {Sigma Gamma : Type} (x : FVar) (X : SVar) :
    (forall z, Membership.mem (FreeF (ecOmegaFormula (Sigma := Sigma) (Gamma := Gamma) x X)) z ->
      z = x) /\
    forall Z, Membership.mem (FreeS (ecOmegaFormula (Sigma := Sigma) (Gamma := Gamma) x X)) Z ->
      Z = X := by
  constructor
  . intro z hz
    rw [ecOmegaFormula, mem_freeF_allNode] at hz
    rw [mem_freeF_iff] at hz
    rcases hz.1 with hz1 | hz2
    . simp only [FreeF, List.mem_singleton] at hz1
      exact absurd hz1 (bne_iff_ne.mp hz.2)
    . have hz2' := (mem_freeF_barFromAe _ z).mp hz2
      rcases freeF_eqAeFormula (Sigma := Sigma) (Gamma := Gamma) (A := PushdownSym) x (x + 1) z hz2' with
        rfl | rfl
      . rfl
      . exact absurd rfl (bne_iff_ne.mp hz.2)
  . intro Z hZ
    rw [ecOmegaFormula, freeS_allNode', freeS_iff'] at hZ
    simp only [FreeS, freeS_barFromAe, freeS_eqAeFormula, List.append_nil, List.nil_append,
      List.mem_append, List.mem_singleton] at hZ
    rcases hZ with rfl | rfl <;> rfl

/-- Closedness of `barPhiC M`. -/
theorem barPhiC_closed {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    Closed (barPhiC M) := by
  letI := M.finGamma
  letI := M.decGamma
  unfold barPhiC
  dsimp only
  refine closed_conj (closed_barFromAe (stringLikeFormula_closed M PushdownSym))
    (closed_conj ?_ (closed_conj ?_ ?_))
  . refine closed_allNode (fun z hz => ?_) ?_
    . rw [mem_freeF_allNode, mem_freeF_imp] at hz
      rcases hz.1 with h1 | h2
      . cases mem_freeF_bigOr h1 with
        | intro c hc =>
            simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc.2 with rfl | rfl
            . rfl
            . exact absurd rfl (bne_iff_ne.mp hz.2)
      . have h2' := (mem_freeF_barFromAe _ z).mp h2
        rcases freeF_eqAeFormula (Sigma := Sigma) (Gamma := Gamma) (A := PushdownSym) 0 1 z h2' with
          rfl | rfl
        . rfl
        . exact absurd rfl (bne_iff_ne.mp hz.2)
    . rw [freeS_allNode', freeS_imp', freeS_bigOr_empty (fun _ => rfl), freeS_barFromAe,
        freeS_eqAeFormula]
      rfl
  . refine closed_allNode (fun z hz => ?_) rfl
    rw [mem_freeF_allNode] at hz
    simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz.1 with rfl | rfl
    . rfl
    . exact absurd rfl (bne_iff_ne.mp hz.2)
  . refine closed_allSet (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)) (fun Z hZ => ?_)
    . rw [mem_freeF_imp] at hz
      rcases hz with h1 | h2
      . simp only [FreeF, List.mem_filter] at h1
        exact absurd ((free_ecOmegaFormula 0 (barXcomp M)).1 z h1.1) (bne_iff_ne.mp h1.2)
      . have hfr := freeF_relativize (barXcomp M) _ z h2
        rw [freeF_mapEdge, M.phi_c_closed.1] at hfr; exact nomatch hfr
    . rw [freeS_imp', List.mem_append] at hZ
      rcases hZ with h1 | h2
      . exact (free_ecOmegaFormula 0 (barXcomp M)).2 Z h1
      . rcases freeS_relativize (barXcomp M) _ Z h2 with rfl | hm
        . rfl
        . rw [freeS_mapEdge, M.phi_c_closed.2] at hm; exact nomatch hm

private theorem barCompSubgraph_eval_iff {Sigma Gamma : Type}
    (M : MSOStorageType Sigma Gamma) (g : FinGraph Sigma (GammaBar Gamma))
    {n : Nat} (comp : g.V -> Fin (n + 1)) (i : Fin (n + 1))
    (hne : exists u : g.V, comp u = i) :
    evalClosed M.phi_c (barCompSubgraph g comp i hne) <->
      evalClosed (mapEdge Sum.inl M.phi_c)
        (g.inducedSubgraph (fun u => comp u = i) hne) := by
  have hm := mapEdge_eval_iff (f := (Sum.inl : Gamma -> GammaBar Gamma))
    (g := barCompSubgraph g comp i hne) (g' := g.inducedSubgraph (fun u => comp u = i) hne)
    id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => Iff.rfl) M.phi_c (defaultValuation _)
  exact hm.trans (eval_closed_iff (closed_mapEdge Sum.inl M.phi_c_closed) _)

/-- Exact characterization of `barPhiC M`: `g |= barPhiC M` iff `Nonempty (BarPushdownDecomp M g)`. -/
theorem evalClosed_barPhiC_iff {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (g : FinGraph Sigma (GammaBar Gamma)) :
    evalClosed (barPhiC M) g <-> Nonempty (BarPushdownDecomp M g) := by
  letI := M.finGamma
  letI := M.decGamma
  classical
  constructor
  . intro hev
    unfold barPhiC evalClosed at hev
    dsimp only at hev
    rw [eval_conj, eval_conj, eval_conj] at hev
    have hsl_bar := hev.1
    have hgamma_cross := hev.2.1
    have hno_d := hev.2.2.1
    have hall_valid := hev.2.2.2
    have hsl : StringLikeGraph M PushdownSym (toAeGraph g) :=
      (evalClosed_stringLikeFormula_iff M PushdownSym (toAeGraph g)).mp
        ((eval_barFromAe_iff (stringLikeFormula M PushdownSym) (defaultValuation g)).mp hsl_bar)
    cases hsl with
    | intro ds =>
    have hno_d' : forall u v, Not (g.edge u dBarLabel v) := by
      simp only [eval_allNode, eval, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 1)), ite_false] at hno_d
      exact hno_d
    have hws_ex : forall i : Fin ds.n, exists w : PushdownSym,
        ds.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt ds.tr_len.symm) = some w := by
      intro i
      cases ds.comp_nonempty (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt)) with
      | intro u hu =>
      cases ds.comp_nonempty (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) with
      | intro v hv =>
      have hlt : (ds.comp u).val < ds.tr.length := by rw [ds.tr_len, hu]; exact i.isLt
      have he := (ds.ae_bridge u (ds.tr[(ds.comp u).val]'hlt) v).mpr
        (Exists.intro (by simp [hu, hv]) rfl)
      cases ha : ds.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt ds.tr_len.symm) with
      | none =>
          have he' := he
          have hidx : (ds.comp u).val = i.val := by simp [hu]
          simp only [hidx, ha, toAeGraph] at he'
      | some w => exact Exists.intro w rfl
    let ws : List PushdownSym := (List.finRange ds.n).map (fun i => Classical.choose (hws_ex i))
    have hws_len : ws.length = ds.n := by simp [ws]
    have hws_eq : forall i : Fin ds.n,
        ds.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt ds.tr_len.symm) =
        some (ws[i.val]'(Nat.lt_of_lt_of_eq i.isLt hws_len.symm)) := by
      intro i; simp only [ws, List.getElem_map, List.getElem_finRange]
      exact Classical.choose_spec (hws_ex i)
    have hgamma_same : forall u c v, g.edge u (Sum.inl c) v -> ds.comp u = ds.comp v := by
      simp only [eval_allNode, eval_imp, eval_bigOr, eval, eval_barFromAe_iff, eval_eqAeFormula,
        Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hgamma_cross
      intro u c v he
      have heq := hgamma_cross u v (Exists.intro c (And.intro (FinAlpha.mem_univ c) he))
      exact (stringLike_same_comp_iff_eqAe ds u v).mpr heq
    have homega : forall u w v, g.edge u (liftOmega w) v <->
        exists h : (ds.comp v).val = (ds.comp u).val + 1,
          w = ws[(ds.comp u).val]'(Nat.lt_of_lt_of_eq (by have := (ds.comp v).isLt; omega) hws_len.symm) := by
      intro u w v
      have hb := ds.ae_bridge u (some w) v
      dsimp only [toAeGraph, liftOmega] at hb |-
      rw [hb]
      constructor
      . intro h; cases h with
        | intro hsucc ha =>
            have hlt : (ds.comp u).val < ds.n := by have := (ds.comp v).isLt; omega
            have hw := hws_eq (Fin.mk (ds.comp u).val hlt)
            rw [<- ha] at hw
            exact Exists.intro hsucc (Option.some.inj hw)
      . intro h; cases h with
        | intro hsucc hweq =>
            cases hweq
            have hlt : (ds.comp u).val < ds.n := by have := (ds.comp v).isLt; omega
            exact Exists.intro hsucc (hws_eq (Fin.mk (ds.comp u).val hlt)).symm
    have hinit : Nonempty (GraphIso
        (barCompSubgraph g ds.comp (Fin.mk 0 (Nat.zero_lt_succ ds.n))
          (ds.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ ds.n)))) M.g_in) := by
      cases ds.init_iso with
      | intro iso0 =>
      refine Nonempty.intro {
        toFun := iso0.toFun
        invFun := iso0.invFun
        left_inv := iso0.left_inv
        right_inv := iso0.right_inv
        map_edge := fun u c v => by
          constructor
          . intro he
            cases (iso0.map_edge u (Sum.inl c) v).mp (he : (toAeGraph g).edge u.1 (Sum.inl c) v.1) with
            | intro c0 hc => cases hc.2; exact hc.1
          . intro he
            exact (iso0.map_edge u (Sum.inl c) v).mpr (Exists.intro c (And.intro he rfl))
        map_label := iso0.map_label
      }
    have hvalid : forall i : Fin (ds.n + 1),
        evalClosed M.phi_c (barCompSubgraph g ds.comp i (ds.comp_nonempty i)) := by
      intro i
      let phiGamma : MSOFormula Sigma (GammaBar Gamma) := mapEdge Sum.inl M.phi_c
      have hX_fresh : Not (Membership.mem (AllS phiGamma) (barXcomp M)) := fun hm =>
        Nat.not_succ_le_self _ (le_maxAllS phiGamma (barXcomp M) hm)
      have hall_i := (eval_allSet _ (barXcomp M) _).mp hall_valid (fun u => ds.comp u = i)
      rw [eval_imp] at hall_i
      cases ds.comp_nonempty i with
      | intro ui hui =>
      have hec : eval g ((defaultValuation g).updS (barXcomp M) (fun u => ds.comp u = i))
          (.exNode 0 (ecOmegaFormula 0 (barXcomp M))) := by
        refine Exists.intro ui ?_
        unfold ecOmegaFormula
        simp only [eval_allNode, eval_iff, eval, eval_barFromAe_iff, eval_eqAeFormula,
          Valuation.updN, Valuation.updS, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
        intro v
        have hcomp : ds.comp v = i <-> EdgeEquiv (fun c => Sum.isRight c = true) (toAeGraph g) ui v := by
          rw [<- hui]
          exact (Iff.intro Eq.symm Eq.symm : ds.comp v = ds.comp ui <-> ds.comp ui = ds.comp v).trans
            (stringLike_same_comp_iff_eqAe ds ui v)
        exact hcomp
      have hrel := hall_i hec
      let compS : g.V -> Prop := fun u => ds.comp u = i
      have hgne : exists u : g.V, compS u := ds.comp_nonempty i
      have hev_sub : evalClosed phiGamma (g.inducedSubgraph compS hgne) :=
        (relativize_evalClosed_iff (g := g) (S := compS) hgne
          (closed_mapEdge Sum.inl M.phi_c_closed) hX_fresh
          ((defaultValuation g).updS (barXcomp M) compS)
          (fun v => by dsimp only [Valuation.updS]; simp)).mpr hrel
      exact (barCompSubgraph_eval_iff M g ds.comp i hgne).mpr hev_sub
    exact Nonempty.intro {
      n := ds.n
      ws := ws
      ws_len := hws_len
      comp := ds.comp
      comp_nonempty := ds.comp_nonempty
      no_d := hno_d'
      gamma_same_comp := hgamma_same
      omega_bridge := homega
      init_iso := hinit
      comp_valid := hvalid
    }
  . intro h; cases h with
    | intro d =>
    unfold barPhiC evalClosed
    dsimp only
    rw [eval_conj, eval_conj, eval_conj]
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . exact (eval_barFromAe_iff (stringLikeFormula M PushdownSym) (defaultValuation g)).mpr
        ((evalClosed_stringLikeFormula_iff M PushdownSym (toAeGraph g)).mpr
          (Nonempty.intro d.toStringLike))
    . simp only [eval_allNode, eval_imp, eval_bigOr, eval, eval_barFromAe_iff, eval_eqAeFormula,
        Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
      intro u v h
      cases h with
      | intro c hc =>
          exact (stringLike_same_comp_iff_eqAe d.toStringLike u v).mp (d.gamma_same_comp u c v hc.2)
    . simp only [eval_allNode, eval, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 1)), ite_false]
      exact d.no_d
    . let phiGamma : MSOFormula Sigma (GammaBar Gamma) := mapEdge Sum.inl M.phi_c
      have hX_fresh : Not (Membership.mem (AllS phiGamma) (barXcomp M)) := fun hm =>
        Nat.not_succ_le_self _ (le_maxAllS phiGamma (barXcomp M) hm)
      refine (eval_allSet _ (barXcomp M) _).mpr ?_
      intro S_set
      rw [eval_imp]
      intro h; cases h with
      | intro ui hui =>
      unfold ecOmegaFormula at hui
      simp only [eval_allNode, eval_iff, eval, eval_barFromAe_iff, eval_eqAeFormula,
        Valuation.updN, Valuation.updS, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hui
      have hS_eq : forall v, S_set v <-> d.comp v = d.comp ui := by
        intro v
        exact (hui v).trans ((stringLike_same_comp_iff_eqAe d.toStringLike ui v).symm.trans
          (Iff.intro Eq.symm Eq.symm))
      have hne_s : exists v : g.V, S_set v := Exists.intro ui ((hS_eq ui).mpr rfl)
      have hisoSub : GraphIso (g.inducedSubgraph S_set hne_s)
          (g.inducedSubgraph (fun v => d.comp v = d.comp ui) (d.comp_nonempty (d.comp ui))) := {
        toFun := fun u => Subtype.mk u.1 ((hS_eq u.1).mp u.2)
        invFun := fun v => Subtype.mk v.1 ((hS_eq v.1).mpr v.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_edge := fun _ _ _ => Iff.rfl
        map_label := fun _ => rfl
      }
      have hev_comp : evalClosed phiGamma
          (g.inducedSubgraph (fun v => d.comp v = d.comp ui) (d.comp_nonempty (d.comp ui))) :=
        (barCompSubgraph_eval_iff M g d.comp (d.comp ui) (d.comp_nonempty (d.comp ui))).mp
          (d.comp_valid (d.comp ui))
      refine (relativize_evalClosed_iff hne_s (closed_mapEdge Sum.inl M.phi_c_closed) hX_fresh _
        (fun v => by simp only [Valuation.updS, ite_true])).mp ?_
      exact (graphIso_evalClosed_iff hisoSub (closed_mapEdge Sum.inl M.phi_c_closed)).mpr hev_comp

/-! ## Section 3: Pair-Graph Instruction Formulas and `barPushdownStorage` (`Theorem 7.5`) -/

/-- Lift `GammaBar Gamma` into pair-graph labels `Sum (GammaBar Gamma) Unit`. -/
def liftBar {Gamma : Type} (c : GammaBar Gamma) : Sum (GammaBar Gamma) Unit := Sum.inl c

/-- Lift a base instruction pair-graph label `Sum Gamma Unit` into `Sum (GammaBar Gamma) Unit`. -/
def liftInstPair {Gamma : Type} : Sum Gamma Unit -> Sum (GammaBar Gamma) Unit
  | Sum.inl c => Sum.inl (Sum.inl c)
  | Sum.inr () => Sum.inr ()

private theorem liftInstPair_inj {Gamma : Type} :
    forall c1 c2 : Sum Gamma Unit, liftInstPair c1 = liftInstPair c2 -> c1 = c2 := by
  intro c1 c2 h
  cases c1 <;> cases c2 <;> simp [liftInstPair] at h |-
  exact h

/-- `d`-edge label inside `Sum (GammaBar Gamma) Unit`. -/
def dPairEdge {Gamma : Type} : Sum (GammaBar Gamma) Unit := Sum.inl dBarLabel

/-- Maximum `SVar` appearing across all instruction formulas of `M`. -/
def maxAllSInst {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) : Nat :=
  letI := M.finTheta
  (FinAlpha.univ : List M.Theta).foldl (fun acc t => max acc (maxAllS (M.instFormula t))) 0

private theorem le_foldl_max_inst {alpha : Type} (f : alpha -> Nat) :
    forall (xs : List alpha) (acc : Nat) (a : alpha),
      Membership.mem xs a -> f a <= xs.foldl (fun m x => max m (f x)) acc
  | [], _, _, h => nomatch h
  | x :: rest, acc, a, ha => by
      simp only [List.foldl_cons]
      have hge : forall (ys : List alpha) (m : Nat), m <= ys.foldl (fun k y => max k (f y)) m := by
        intro ys; induction ys with
        | nil => intro _; exact Nat.le_refl _
        | cons y ys' ih =>
            intro m; exact Nat.le_trans (Nat.le_max_left m (f y)) (ih _)
      rcases List.mem_cons.mp ha with rfl | hrest
      . exact Nat.le_trans (Nat.le_max_right acc (f a)) (hge rest _)
      . exact le_foldl_max_inst f rest _ a hrest

/-- Fixed safe `SVar` base strictly above all set variables in `M.phi_c` and `M.instFormula t`. -/
noncomputable def barBaseS {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) : SVar :=
  max (maxAllS (barPhiC M)) (maxAllSInst M) + 10

/-- Disjunction testing whether `(x, y)` carries any `Omega`-edge in `Sum (GammaBar Gamma) Unit`. -/
def hasOmegaEdgeH {Sigma Gamma : Type} (x y : FVar) :
    MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  bigOr (FinAlpha.univ : List PushdownSym) (fun w => .edge (liftBar (liftOmega w)) x y)

/-- Disjunction testing whether `(x, y)` carries any `Gamma`-edge in `Sum (GammaBar Gamma) Unit`. -/
def hasGammaEdgeH {Sigma Gamma : Type} [FinAlpha Gamma] (x y : FVar) :
    MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  bigOr (FinAlpha.univ : List Gamma) (fun c => .edge (liftBar (liftGamma c)) x y)

/-- Predicate testing if `x` is in `V1` (`inPairV1 x`). -/
def predV1 {Sigma Gamma : Type} (x : FVar) : MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  inPairV1 x

/-- Predicate testing if `x` is in `V2` (`inPairV2 x`). -/
def predV2 {Sigma Gamma : Type} (x : FVar) : MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  inPairV2 x

/-- Predicate testing if `x` is in the last component `T1` of `V1` (no outgoing `Omega`-edge). -/
def predLast1 {Sigma Gamma : Type} (x : FVar) : MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  conj (inPairV1 x) (.neg (.exNode (x + 2) (hasOmegaEdgeH x (x + 2))))

/-- Predicate testing if `x` is in `V1 \ T1` (has an outgoing `Omega`-edge). -/
def predInit1 {Sigma Gamma : Type} (x : FVar) : MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  conj (inPairV1 x) (.exNode (x + 2) (hasOmegaEdgeH x (x + 2)))

/-- Predicate testing if `x` is in the last component `T2` of `V2` (no outgoing `Omega`-edge). -/
def predLast2 {Sigma Gamma : Type} (x : FVar) : MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  conj (inPairV2 x) (.neg (.exNode (x + 2) (hasOmegaEdgeH x (x + 2))))

/-- Predicate testing if `x` is in `V2 \ T2` (has an outgoing `Omega`-edge). -/
def predInit2 {Sigma Gamma : Type} (x : FVar) : MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  conj (inPairV2 x) (.exNode (x + 2) (hasOmegaEdgeH x (x + 2)))

/-- Formula asserting `d`-edges establish a graph isomorphism between `U1` and `U2` with zero
stray `d`-edges anywhere else (`[EV20-P2-2]`). Uses outer variables `0, 10, 20, 30`. -/
def dIsoFormula {Sigma Gamma : Type} [FinAlpha Sigma] [FinAlpha Gamma]
    (U1 U2 : FVar -> MSOFormula Sigma (Sum (GammaBar Gamma) Unit)) :
    MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  let fwd := allNode 0 (imp (U1 0) (.exNode 10 (conj (U2 10)
    (conj (.edge dPairEdge 0 10) (allNode 20 (imp (.edge dPairEdge 0 20) (eqNode 20 10)))))))
  let bwd := allNode 10 (imp (U2 10) (.exNode 0 (conj (U1 0)
    (conj (.edge dPairEdge 0 10) (allNode 20 (imp (.edge dPairEdge 20 10) (eqNode 20 0)))))))
  let supp := allNode 0 (allNode 10 (imp (.edge dPairEdge 0 10) (conj (U1 0) (U2 10))))
  let labPres := allNode 0 (allNode 10 (imp (.edge dPairEdge 0 10)
    (bigOr (FinAlpha.univ : List Sigma) (fun s => conj (.lab s 0) (.lab s 10)))))
  let edgePres := allNode 0 (allNode 10 (allNode 20 (allNode 30 (imp
    (conj (.edge dPairEdge 0 10) (.edge dPairEdge 20 30))
    (conj
      (bigAnd (FinAlpha.univ : List Gamma) (fun c =>
        iff (.edge (liftBar (liftGamma c)) 0 20) (.edge (liftBar (liftGamma c)) 10 30)))
      (bigAnd (FinAlpha.univ : List PushdownSym) (fun w =>
        iff (.edge (liftBar (liftOmega w)) 0 20) (.edge (liftBar (liftOmega w)) 10 30))))))))
  conj fwd (conj bwd (conj supp (conj labPres edgePres)))

/-- Guard forbidding any `Omega`-edge crossing between `V1` and `V2` (`[EV20-P2-2]`). -/
def noInterOmegaFormula {Sigma Gamma : Type} : MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  allNode 0 (allNode 10 (imp (hasOmegaEdgeH 0 10)
    (.disj (conj (inPairV1 0) (inPairV1 10)) (conj (inPairV2 0) (inPairV2 10)))))

/-- Guard forbidding any `Gamma`-edge crossing between `V1` and `V2` (`[EV20-P2-2]`). -/
def noInterGammaFormula {Sigma Gamma : Type} [FinAlpha Gamma] :
    MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  allNode 0 (allNode 10 (imp (hasGammaEdgeH 0 10)
    (.disj (conj (inPairV1 0) (inPairV1 10)) (conj (inPairV2 0) (inPairV2 10)))))

/-- Guard forbidding any intermediate `Gamma`-edge outside `T1 x T2` (`[EV20-P2-2]`). -/
def pushInterGammaFormula {Sigma Gamma : Type} [FinAlpha Gamma] :
    MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  allNode 0 (allNode 10 (imp (hasGammaEdgeH 0 10)
    (.disj (.disj (conj (inPairV1 0) (inPairV1 10)) (conj (inPairV2 0) (inPairV2 10)))
           (.disj (conj (predLast1 0) (predLast2 10)) (conj (predLast2 0) (predLast1 10))))))

/-- Formula `phi_omega = forall x. last(x) -> exists y. edge_omega(y, x)` over `GammaBar Gamma`. -/
def topOmegaFormula {Sigma Gamma : Type} (w : PushdownSym) : MSOFormula Sigma (GammaBar Gamma) :=
  let hasOut := bigOr (FinAlpha.univ : List PushdownSym) (fun w' => .edge (liftOmega w') 0 1)
  allNode 0 (imp (.neg (.exNode 1 hasOut)) (.exNode 1 (.edge (liftOmega w) 1 0)))

/-- Formula `phi'_omega` allowing single-component bottom cell `(gamma, c_in)` when `omega = gamma`. -/
def topOmegaStrictFormula {Sigma Gamma : Type} (w : PushdownSym) : MSOFormula Sigma (GammaBar Gamma) :=
  let hasIn := bigOr (FinAlpha.univ : List PushdownSym) (fun w' => .edge (liftOmega w') 1 0)
  let hasOut := bigOr (FinAlpha.univ : List PushdownSym) (fun w' => .edge (liftOmega w') 0 1)
  match w with
  | .gamma => .disj (topOmegaFormula .gamma)
      (allNode 0 (conj (.neg (.exNode 1 hasIn)) (.neg (.exNode 1 hasOut))))
  | _ => topOmegaFormula w

/-- Set-characterizing helper `forall x. x in X <-> P(x)`. -/
def setEqPredFormula {Sigma Gamma : Type} (X : SVar)
    (P : FVar -> MSOFormula Sigma (Sum (GammaBar Gamma) Unit)) :
    MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  allNode 0 (iff (.mem 0 X) (P 0))

/-- Pair-graph instruction formula implementing `PushdownInst M.Theta` on `bar(P)(M)`. -/
noncomputable def barPushdownInstFormula {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (inst : PushdownInst M.Theta) : MSOFormula Sigma (Sum (GammaBar Gamma) Unit) :=
  letI := M.finSigma
  letI := M.finGamma
  let X1 : SVar := barBaseS M + 1
  let X2 : SVar := barBaseS M + 2
  let Z12 : SVar := barBaseS M + 3
  let comp1Valid := allSet X1 (imp (setEqPredFormula X1 predV1)
    (relativize X1 (mapEdge liftBar (barPhiC M))))
  let comp2Valid := allSet X2 (imp (setEqPredFormula X2 predV2)
    (relativize X2 (mapEdge liftBar (barPhiC M))))
  let basePair := conj pairGraphFormula (conj comp1Valid (conj comp2Valid noInterOmegaFormula))
  match inst with
  | .top w =>
      let topCheck := allSet X1 (imp (setEqPredFormula X1 predV1)
        (relativize X1 (mapEdge liftBar (topOmegaStrictFormula w))))
      conj basePair (conj noInterGammaFormula (conj (dIsoFormula predV1 predV2) topCheck))
  | .pop =>
      conj basePair (conj noInterGammaFormula (dIsoFormula predInit1 predV2))
  | .push w theta =>
      let topCheck := allSet X2 (imp (setEqPredFormula X2 predV2)
        (relativize X2 (mapEdge liftBar (topOmegaFormula w))))
      let instCheck := allSet Z12 (imp (setEqPredFormula Z12 (fun x => .disj (predLast1 x) (predLast2 x)))
        (relativize Z12 (mapEdge liftInstPair (M.instFormula theta))))
      conj basePair (conj pushInterGammaFormula
        (conj (dIsoFormula predV1 predInit2) (conj topCheck instCheck)))

private theorem freeF_pred_eq {Sigma Gamma : Type}
    (P : FVar -> MSOFormula Sigma (Sum (GammaBar Gamma) Unit))
    (hP : forall x z, Membership.mem (FreeF (P x)) z -> z = x) :
    forall x z, Membership.mem (FreeF (P x)) z -> z = x := hP

private theorem free_hasOmegaEdgeH {Sigma Gamma : Type} (x y : FVar) :
    (forall z, Membership.mem (FreeF (hasOmegaEdgeH (Sigma := Sigma) (Gamma := Gamma) x y)) z ->
      z = x \/ z = y) /\
    FreeS (hasOmegaEdgeH (Sigma := Sigma) (Gamma := Gamma) x y) = [] := by
  refine And.intro (fun z hz => ?_) (freeS_bigOr_empty (fun _ => rfl))
  cases mem_freeF_bigOr hz with
  | intro w hw =>
      simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hw
      exact hw.2

private theorem free_hasGammaEdgeH {Sigma Gamma : Type} [FinAlpha Gamma] (x y : FVar) :
    (forall z, Membership.mem (FreeF (hasGammaEdgeH (Sigma := Sigma) (Gamma := Gamma) x y)) z ->
      z = x \/ z = y) /\
    FreeS (hasGammaEdgeH (Sigma := Sigma) (Gamma := Gamma) x y) = [] := by
  refine And.intro (fun z hz => ?_) (freeS_bigOr_empty (fun _ => rfl))
  cases mem_freeF_bigOr hz with
  | intro c hc =>
      simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hc
      exact hc.2

private theorem free_predV1 {Sigma Gamma : Type} (x : FVar) :
    (forall z, Membership.mem (FreeF (predV1 (Sigma := Sigma) (Gamma := Gamma) x)) z -> z = x) /\
    FreeS (predV1 (Sigma := Sigma) (Gamma := Gamma) x) = [] :=
  And.intro (fun z hz => (freeF_inPairV1 x z).mp hz) (freeS_inPairV1 x)

private theorem free_predV2 {Sigma Gamma : Type} (x : FVar) :
    (forall z, Membership.mem (FreeF (predV2 (Sigma := Sigma) (Gamma := Gamma) x)) z -> z = x) /\
    FreeS (predV2 (Sigma := Sigma) (Gamma := Gamma) x) = [] :=
  And.intro (fun z hz => (freeF_inPairV2 x z).mp hz) (freeS_inPairV2 x)

private theorem free_predLast1 {Sigma Gamma : Type} (x : FVar) :
    (forall z, Membership.mem (FreeF (predLast1 (Sigma := Sigma) (Gamma := Gamma) x)) z -> z = x) /\
    FreeS (predLast1 (Sigma := Sigma) (Gamma := Gamma) x) = [] := by
  refine And.intro (fun z hz => ?_) ?_
  . rw [predLast1, mem_freeF_conj] at hz
    rcases hz with h1 | h2
    . exact (free_predV1 x).1 z h1
    . simp only [FreeF, List.mem_filter] at h2
      rcases (free_hasOmegaEdgeH x (x + 2)).1 z h2.1 with rfl | rfl
      . rfl
      . exact absurd rfl (bne_iff_ne.mp h2.2)
  . rw [predLast1, freeS_conj', freeS_inPairV1 x, List.nil_append]
    exact (free_hasOmegaEdgeH (Sigma := Sigma) (Gamma := Gamma) x (x + 2)).2

private theorem free_predInit1 {Sigma Gamma : Type} (x : FVar) :
    (forall z, Membership.mem (FreeF (predInit1 (Sigma := Sigma) (Gamma := Gamma) x)) z -> z = x) /\
    FreeS (predInit1 (Sigma := Sigma) (Gamma := Gamma) x) = [] := by
  refine And.intro (fun z hz => ?_) ?_
  . rw [predInit1, mem_freeF_conj] at hz
    rcases hz with h1 | h2
    . exact (free_predV1 x).1 z h1
    . simp only [FreeF, List.mem_filter] at h2
      rcases (free_hasOmegaEdgeH x (x + 2)).1 z h2.1 with rfl | rfl
      . rfl
      . exact absurd rfl (bne_iff_ne.mp h2.2)
  . rw [predInit1, freeS_conj', freeS_inPairV1 x, List.nil_append]
    exact (free_hasOmegaEdgeH (Sigma := Sigma) (Gamma := Gamma) x (x + 2)).2

private theorem free_predLast2 {Sigma Gamma : Type} (x : FVar) :
    (forall z, Membership.mem (FreeF (predLast2 (Sigma := Sigma) (Gamma := Gamma) x)) z -> z = x) /\
    FreeS (predLast2 (Sigma := Sigma) (Gamma := Gamma) x) = [] := by
  refine And.intro (fun z hz => ?_) ?_
  . rw [predLast2, mem_freeF_conj] at hz
    rcases hz with h1 | h2
    . exact (free_predV2 x).1 z h1
    . simp only [FreeF, List.mem_filter] at h2
      rcases (free_hasOmegaEdgeH x (x + 2)).1 z h2.1 with rfl | rfl
      . rfl
      . exact absurd rfl (bne_iff_ne.mp h2.2)
  . rw [predLast2, freeS_conj', freeS_inPairV2 x, List.nil_append]
    exact (free_hasOmegaEdgeH (Sigma := Sigma) (Gamma := Gamma) x (x + 2)).2

private theorem free_predInit2 {Sigma Gamma : Type} (x : FVar) :
    (forall z, Membership.mem (FreeF (predInit2 (Sigma := Sigma) (Gamma := Gamma) x)) z -> z = x) /\
    FreeS (predInit2 (Sigma := Sigma) (Gamma := Gamma) x) = [] := by
  refine And.intro (fun z hz => ?_) ?_
  . rw [predInit2, mem_freeF_conj] at hz
    rcases hz with h1 | h2
    . exact (free_predV2 x).1 z h1
    . simp only [FreeF, List.mem_filter] at h2
      rcases (free_hasOmegaEdgeH x (x + 2)).1 z h2.1 with rfl | rfl
      . rfl
      . exact absurd rfl (bne_iff_ne.mp h2.2)
  . rw [predInit2, freeS_conj', freeS_inPairV2 x, List.nil_append]
    exact (free_hasOmegaEdgeH (Sigma := Sigma) (Gamma := Gamma) x (x + 2)).2

private theorem closed_setEqPredFormula {Sigma Gamma : Type} (X : SVar)
    (P : FVar -> MSOFormula Sigma (Sum (GammaBar Gamma) Unit))
    (hPf : forall x z, Membership.mem (FreeF (P x)) z -> z = x)
    (hPs : forall x, FreeS (P x) = []) :
    FreeF (setEqPredFormula X P) = [] /\
    forall Z, Membership.mem (FreeS (setEqPredFormula X P)) Z -> Z = X := by
  constructor
  . apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    rw [setEqPredFormula, mem_freeF_allNode, mem_freeF_iff] at hz
    rcases hz.1 with hz1 | hz2
    . simp only [FreeF, List.mem_singleton] at hz1
      exact absurd hz1 (bne_iff_ne.mp hz.2)
    . exact absurd (hPf 0 z hz2) (bne_iff_ne.mp hz.2)
  . intro Z hZ
    rw [setEqPredFormula, freeS_allNode', freeS_iff', hPs 0] at hZ
    simp only [FreeS, List.append_nil, List.nil_append, List.mem_append, List.mem_singleton] at hZ
    rcases hZ with rfl | rfl <;> rfl

private theorem closed_dIsoFormula {Sigma Gamma : Type} [FinAlpha Sigma] [FinAlpha Gamma]
    (U1 U2 : FVar -> MSOFormula Sigma (Sum (GammaBar Gamma) Unit))
    (h1f : forall x z, Membership.mem (FreeF (U1 x)) z -> z = x) (h1s : forall x, FreeS (U1 x) = [])
    (h2f : forall x z, Membership.mem (FreeF (U2 x)) z -> z = x) (h2s : forall x, FreeS (U2 x) = []) :
    Closed (dIsoFormula U1 U2) := by
  unfold dIsoFormula
  refine closed_conj ?_ (closed_conj ?_ (closed_conj ?_ (closed_conj ?_ ?_)))
  . refine closed_allNode (fun z hz => ?_) ?_
    . rw [mem_freeF_imp] at hz
      rcases hz with h1 | h2
      . exact h1f 0 z h1
      . simp only [FreeF, List.mem_filter] at h2
        rw [mem_freeF_conj] at h2
        rcases h2.1 with h2a | h2b
        . exact absurd (h2f 10 z h2a) (bne_iff_ne.mp h2.2)
        . rw [mem_freeF_conj] at h2b
          rcases h2b with h2b1 | h2b2
          . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h2b1
            rcases h2b1 with rfl | rfl
            . rfl
            . exact absurd rfl (bne_iff_ne.mp h2.2)
          . rw [mem_freeF_allNode, mem_freeF_imp] at h2b2
            rcases h2b2.1 with h3 | h4
            . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl | rfl
              . rfl
              . exact absurd rfl (bne_iff_ne.mp h2b2.2)
            . simp only [eqNode, allSet, imp, FreeF, List.mem_append, List.mem_singleton] at h4
              rcases h4 with rfl | rfl
              . exact absurd rfl (bne_iff_ne.mp h2b2.2)
              . exact absurd rfl (bne_iff_ne.mp h2.2)
    . rw [freeS_imp', h1s 0]
      dsimp only [FreeS]
      rw [freeS_conj', h2s 10, freeS_conj', freeS_allNode', freeS_imp']
      simp only [eqNode, allSet, imp, FreeS]
      rfl
  . refine closed_allNode (fun z hz => ?_) ?_
    . rw [mem_freeF_imp] at hz
      rcases hz with h1 | h2
      . exact h2f 10 z h1
      . simp only [FreeF, List.mem_filter] at h2
        rw [mem_freeF_conj] at h2
        rcases h2.1 with h2a | h2b
        . exact absurd (h1f 0 z h2a) (bne_iff_ne.mp h2.2)
        . rw [mem_freeF_conj] at h2b
          rcases h2b with h2b1 | h2b2
          . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h2b1
            rcases h2b1 with rfl | rfl
            . exact absurd rfl (bne_iff_ne.mp h2.2)
            . rfl
          . rw [mem_freeF_allNode, mem_freeF_imp] at h2b2
            rcases h2b2.1 with h3 | h4
            . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl | rfl
              . exact absurd rfl (bne_iff_ne.mp h2b2.2)
              . rfl
            . simp only [eqNode, allSet, imp, FreeF, List.mem_append, List.mem_singleton] at h4
              rcases h4 with rfl | rfl
              . exact absurd rfl (bne_iff_ne.mp h2b2.2)
              . exact absurd rfl (bne_iff_ne.mp h2.2)
    . rw [freeS_imp', h2s 10]
      dsimp only [FreeS]
      rw [freeS_conj', h1s 0, freeS_conj', freeS_allNode', freeS_imp']
      simp only [eqNode, allSet, imp, FreeS]
      rfl
  . refine closed_allNode (fun z hz => ?_) ?_
    . rw [mem_freeF_allNode, mem_freeF_imp] at hz
      rcases hz.1 with h1 | h2
      . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        . rfl
        . exact absurd rfl (bne_iff_ne.mp hz.2)
      . rw [mem_freeF_conj] at h2
        rcases h2 with h2a | h2b
        . exact h1f 0 z h2a
        . exact absurd (h2f 10 z h2b) (bne_iff_ne.mp hz.2)
    . rw [freeS_allNode', freeS_imp', freeS_conj', h1s 0, h2s 10]
      rfl
  . refine closed_allNode (fun z hz => ?_) ?_
    . rw [mem_freeF_allNode, mem_freeF_imp] at hz
      rcases hz.1 with h1 | h2
      . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl
        . rfl
        . exact absurd rfl (bne_iff_ne.mp hz.2)
      . cases mem_freeF_bigOr h2 with
        | intro s hs =>
            have hs2 := hs.2
            rw [mem_freeF_conj] at hs2
            rcases hs2 with h1 | h2
            . simp only [FreeF, List.mem_singleton] at h1; exact h1
            . simp only [FreeF, List.mem_singleton] at h2
              exact absurd h2 (bne_iff_ne.mp hz.2)
    . rw [freeS_allNode', freeS_imp',
        freeS_bigOr_empty (f := fun s : Sigma => conj (.lab s 0) (.lab s 10))
          (fun _ => by rw [freeS_conj']; rfl)]
      rfl
  . refine closed_allNode (fun z hz => ?_) ?_
    . rw [mem_freeF_allNode, mem_freeF_allNode, mem_freeF_allNode, mem_freeF_imp] at hz
      have hmain := hz.1.1.1
      have hne30 := hz.1.1.2
      have hne20 := hz.1.2
      have hne10 := hz.2
      rcases hmain with hpre | hpost
      . rw [mem_freeF_conj] at hpre
        rcases hpre with h1 | h2
        . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          . rfl
          . exact absurd rfl (bne_iff_ne.mp hne10)
        . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          . exact absurd rfl (bne_iff_ne.mp hne20)
          . exact absurd rfl (bne_iff_ne.mp hne30)
      . rw [mem_freeF_conj] at hpost
        rcases hpost with hba1 | hba2
        . cases mem_freeF_bigAnd hba1 with
          | intro c hc =>
              have hc2 := hc.2
              rw [mem_freeF_iff] at hc2
              rcases hc2 with h1 | h2
              . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with rfl | rfl
                . rfl
                . exact absurd rfl (bne_iff_ne.mp hne20)
              . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                . exact absurd rfl (bne_iff_ne.mp hne10)
                . exact absurd rfl (bne_iff_ne.mp hne30)
        . cases mem_freeF_bigAnd hba2 with
          | intro w hw =>
              have hw2 := hw.2
              rw [mem_freeF_iff] at hw2
              rcases hw2 with h1 | h2
              . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with rfl | rfl
                . rfl
                . exact absurd rfl (bne_iff_ne.mp hne20)
              . simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                . exact absurd rfl (bne_iff_ne.mp hne10)
                . exact absurd rfl (bne_iff_ne.mp hne30)
    . rw [freeS_allNode', freeS_allNode', freeS_allNode', freeS_imp', freeS_conj', freeS_conj',
        freeS_bigAnd_empty (f := fun c : Gamma =>
          iff (.edge (liftBar (liftGamma c)) 0 20) (.edge (liftBar (liftGamma c)) 10 30))
          (fun _ => by rw [freeS_iff']; rfl),
        freeS_bigAnd_empty (f := fun w : PushdownSym =>
          iff (.edge (liftBar (liftOmega w)) 0 20) (.edge (liftBar (liftOmega w)) 10 30))
          (fun _ => by rw [freeS_iff']; rfl)]
      rfl

private theorem closed_topOmegaFormula {Sigma Gamma : Type} (w : PushdownSym) :
    Closed (topOmegaFormula (Sigma := Sigma) (Gamma := Gamma) w) := by
  dsimp only [topOmegaFormula]
  refine closed_allNode (fun z hz => ?_) ?_
  . rw [mem_freeF_imp] at hz
    rcases hz with h1 | h2
    . simp only [FreeF, List.mem_filter] at h1
      cases mem_freeF_bigOr h1.1 with
      | intro w' hw' =>
          simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hw'
          rcases hw'.2 with rfl | rfl
          . rfl
          . exact absurd rfl (bne_iff_ne.mp h1.2)
    . simp only [FreeF, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2.1 with rfl | rfl
      . exact absurd rfl (bne_iff_ne.mp h2.2)
      . rfl
  . rw [freeS_imp']
    dsimp only [FreeS]
    rw [freeS_bigOr_empty (f := fun w' : PushdownSym => MSOFormula.edge (liftOmega w') 0 1)
      (fun _ => rfl)]
    rfl

private theorem closed_topOmegaStrictFormula {Sigma Gamma : Type} (w : PushdownSym) :
    Closed (topOmegaStrictFormula (Sigma := Sigma) (Gamma := Gamma) w) := by
  cases w with
  | alpha => exact closed_topOmegaFormula .alpha
  | beta => exact closed_topOmegaFormula .beta
  | gamma =>
      dsimp only [topOmegaStrictFormula]
      refine closed_disj (closed_topOmegaFormula .gamma) (closed_allNode (fun z hz => ?_) ?_)
      . rw [mem_freeF_conj] at hz
        rcases hz with h1 | h2
        . simp only [FreeF, List.mem_filter] at h1
          cases mem_freeF_bigOr h1.1 with
          | intro w' hw' =>
              simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hw'
              rcases hw'.2 with rfl | rfl
              . exact absurd rfl (bne_iff_ne.mp h1.2)
              . rfl
        . simp only [FreeF, List.mem_filter] at h2
          cases mem_freeF_bigOr h2.1 with
          | intro w' hw' =>
              simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hw'
              rcases hw'.2 with rfl | rfl
              . rfl
              . exact absurd rfl (bne_iff_ne.mp h2.2)
      . rw [freeS_conj']
        dsimp only [FreeS]
        rw [freeS_bigOr_empty (f := fun w' : PushdownSym => MSOFormula.edge (liftOmega w') 1 0) (fun _ => rfl),
          freeS_bigOr_empty (f := fun w' : PushdownSym => MSOFormula.edge (liftOmega w') 0 1) (fun _ => rfl)]
        rfl

/-- `barPushdownInstFormula M inst` is closed for every instruction `inst`. -/
theorem barPushdownInstFormula_closed {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (inst : PushdownInst M.Theta) :
    Closed (barPushdownInstFormula M inst) := by
  letI := M.finSigma
  letI := M.finGamma
  have h1s := free_predV1 (Sigma := Sigma) (Gamma := Gamma)
  have h2s := free_predV2 (Sigma := Sigma) (Gamma := Gamma)
  have hc1 : Closed (allSet (barBaseS M + 1) (imp (setEqPredFormula (barBaseS M + 1) predV1)
      (relativize (barBaseS M + 1) (mapEdge liftBar (barPhiC M))))) := by
    have hs := closed_setEqPredFormula (barBaseS M + 1) predV1 (fun x => (h1s x).1)
      (fun x => (h1s x).2)
    refine closed_allSet (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)) (fun Z hZ => ?_)
    . rw [mem_freeF_imp] at hz
      cases hz with
      | inl h => rw [hs.1] at h; exact nomatch h
      | inr h =>
          have h0 := freeF_relativize (barBaseS M + 1) _ z h
          rw [freeF_mapEdge, (barPhiC_closed M).1] at h0; exact nomatch h0
    . rw [freeS_imp', List.mem_append] at hZ
      cases hZ with
      | inl h => exact hs.2 Z h
      | inr h =>
          rcases freeS_relativize (barBaseS M + 1) _ Z h with rfl | hm
          . rfl
          . rw [freeS_mapEdge, (barPhiC_closed M).2] at hm; exact nomatch hm
  have hc2 : Closed (allSet (barBaseS M + 2) (imp (setEqPredFormula (barBaseS M + 2) predV2)
      (relativize (barBaseS M + 2) (mapEdge liftBar (barPhiC M))))) := by
    have hs := closed_setEqPredFormula (barBaseS M + 2) predV2 (fun x => (h2s x).1)
      (fun x => (h2s x).2)
    refine closed_allSet (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)) (fun Z hZ => ?_)
    . rw [mem_freeF_imp] at hz
      cases hz with
      | inl h => rw [hs.1] at h; exact nomatch h
      | inr h =>
          have h0 := freeF_relativize (barBaseS M + 2) _ z h
          rw [freeF_mapEdge, (barPhiC_closed M).1] at h0; exact nomatch h0
    . rw [freeS_imp', List.mem_append] at hZ
      cases hZ with
      | inl h => exact hs.2 Z h
      | inr h =>
          rcases freeS_relativize (barBaseS M + 2) _ Z h with rfl | hm
          . rfl
          . rw [freeS_mapEdge, (barPhiC_closed M).2] at hm; exact nomatch hm
  have hnoO : Closed (noInterOmegaFormula (Sigma := Sigma) (Gamma := Gamma)) := by
    refine closed_allNode (fun z hz => ?_) ?_
    . rw [mem_freeF_allNode, mem_freeF_imp] at hz
      rcases hz.1 with h1 | h2
      . rcases (free_hasOmegaEdgeH 0 10).1 z h1 with rfl | rfl
        . rfl
        . exact absurd rfl (bne_iff_ne.mp hz.2)
      . simp only [FreeF, List.mem_append] at h2
        cases h2 with
        | inl h =>
            rw [mem_freeF_conj] at h
            cases h with
            | inl h2a => exact (h1s 0).1 z h2a
            | inr h2b => exact absurd ((h1s 10).1 z h2b) (bne_iff_ne.mp hz.2)
        | inr h =>
            rw [mem_freeF_conj] at h
            cases h with
            | inl h2a => exact (h2s 0).1 z h2a
            | inr h2b => exact absurd ((h2s 10).1 z h2b) (bne_iff_ne.mp hz.2)
    . rw [freeS_allNode', freeS_imp', (free_hasOmegaEdgeH 0 10).2]
      dsimp only [FreeS]
      rw [freeS_conj', freeS_conj', freeS_inPairV1 0, freeS_inPairV1 10,
        freeS_inPairV2 0, freeS_inPairV2 10]
      rfl
  have hnoG : Closed (noInterGammaFormula (Sigma := Sigma) (Gamma := Gamma)) := by
    refine closed_allNode (fun z hz => ?_) ?_
    . rw [mem_freeF_allNode, mem_freeF_imp] at hz
      rcases hz.1 with h1 | h2
      . rcases (free_hasGammaEdgeH 0 10).1 z h1 with rfl | rfl
        . rfl
        . exact absurd rfl (bne_iff_ne.mp hz.2)
      . simp only [FreeF, List.mem_append] at h2
        cases h2 with
        | inl h =>
            rw [mem_freeF_conj] at h
            cases h with
            | inl h2a => exact (h1s 0).1 z h2a
            | inr h2b => exact absurd ((h1s 10).1 z h2b) (bne_iff_ne.mp hz.2)
        | inr h =>
            rw [mem_freeF_conj] at h
            cases h with
            | inl h2a => exact (h2s 0).1 z h2a
            | inr h2b => exact absurd ((h2s 10).1 z h2b) (bne_iff_ne.mp hz.2)
    . rw [freeS_allNode', freeS_imp', (free_hasGammaEdgeH 0 10).2]
      dsimp only [FreeS]
      rw [freeS_conj', freeS_conj', freeS_inPairV1 0, freeS_inPairV1 10,
        freeS_inPairV2 0, freeS_inPairV2 10]
      rfl
  have hbase : Closed (conj pairGraphFormula (conj
      (allSet (barBaseS M + 1) (imp (setEqPredFormula (barBaseS M + 1) predV1)
        (relativize (barBaseS M + 1) (mapEdge liftBar (barPhiC M)))))
      (conj (allSet (barBaseS M + 2) (imp (setEqPredFormula (barBaseS M + 2) predV2)
        (relativize (barBaseS M + 2) (mapEdge liftBar (barPhiC M)))))
        noInterOmegaFormula))) :=
    closed_conj pairGraphFormula_closed (closed_conj hc1 (closed_conj hc2 hnoO))
  cases inst with
  | top w =>
      have htop : Closed (allSet (barBaseS M + 1) (imp (setEqPredFormula (barBaseS M + 1) predV1)
          (relativize (barBaseS M + 1)
            (mapEdge liftBar (topOmegaStrictFormula (Sigma := Sigma) (Gamma := Gamma) w))))) := by
        have hs := closed_setEqPredFormula (barBaseS M + 1) predV1 (fun x => (h1s x).1)
          (fun x => (h1s x).2)
        refine closed_allSet (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)) (fun Z hZ => ?_)
        . rw [mem_freeF_imp] at hz
          cases hz with
          | inl h => rw [hs.1] at h; exact nomatch h
          | inr h =>
              have h0 := freeF_relativize (barBaseS M + 1) _ z h
              rw [freeF_mapEdge, (closed_topOmegaStrictFormula w).1] at h0; exact nomatch h0
        . rw [freeS_imp', List.mem_append] at hZ
          cases hZ with
          | inl h => exact hs.2 Z h
          | inr h =>
              rcases freeS_relativize (barBaseS M + 1) _ Z h with rfl | hm
              . rfl
              . rw [freeS_mapEdge, (closed_topOmegaStrictFormula w).2] at hm; exact nomatch hm
      exact closed_conj hbase (closed_conj hnoG
        (closed_conj (closed_dIsoFormula predV1 predV2 (fun x => (h1s x).1) (fun x => (h1s x).2)
          (fun x => (h2s x).1) (fun x => (h2s x).2)) htop))
  | pop =>
      have hi1s := free_predInit1 (Sigma := Sigma) (Gamma := Gamma)
      exact closed_conj hbase (closed_conj hnoG
        (closed_dIsoFormula predInit1 predV2 (fun x => (hi1s x).1) (fun x => (hi1s x).2)
          (fun x => (h2s x).1) (fun x => (h2s x).2)))
  | push w theta =>
      have hl1s := free_predLast1 (Sigma := Sigma) (Gamma := Gamma)
      have hl2s := free_predLast2 (Sigma := Sigma) (Gamma := Gamma)
      have hi2s := free_predInit2 (Sigma := Sigma) (Gamma := Gamma)
      have hpushG : Closed (pushInterGammaFormula (Sigma := Sigma) (Gamma := Gamma)) := by
        refine closed_allNode (fun z hz => ?_) ?_
        . rw [mem_freeF_allNode, mem_freeF_imp] at hz
          rcases hz.1 with h1 | h2
          . rcases (free_hasGammaEdgeH 0 10).1 z h1 with rfl | rfl
            . rfl
            . exact absurd rfl (bne_iff_ne.mp hz.2)
          . simp only [FreeF, List.mem_append] at h2
            rcases h2 with (h2a | h2b) | (h2c | h2d)
            . rw [mem_freeF_conj] at h2a
              cases h2a with
              | inl h => exact (h1s 0).1 z h
              | inr h => exact absurd ((h1s 10).1 z h) (bne_iff_ne.mp hz.2)
            . rw [mem_freeF_conj] at h2b
              cases h2b with
              | inl h => exact (h2s 0).1 z h
              | inr h => exact absurd ((h2s 10).1 z h) (bne_iff_ne.mp hz.2)
            . rw [mem_freeF_conj] at h2c
              cases h2c with
              | inl h => exact (hl1s 0).1 z h
              | inr h => exact absurd ((hl2s 10).1 z h) (bne_iff_ne.mp hz.2)
            . rw [mem_freeF_conj] at h2d
              cases h2d with
              | inl h => exact (hl2s 0).1 z h
              | inr h => exact absurd ((hl1s 10).1 z h) (bne_iff_ne.mp hz.2)
        . rw [freeS_allNode', freeS_imp', (free_hasGammaEdgeH 0 10).2]
          dsimp only [FreeS]
          rw [freeS_conj', freeS_conj', freeS_conj', freeS_conj',
            freeS_inPairV1 0, freeS_inPairV1 10, freeS_inPairV2 0, freeS_inPairV2 10,
            (hl1s 0).2, (hl1s 10).2, (hl2s 0).2, (hl2s 10).2]
          rfl
      have htop : Closed (allSet (barBaseS M + 2) (imp (setEqPredFormula (barBaseS M + 2) predV2)
          (relativize (barBaseS M + 2)
            (mapEdge liftBar (topOmegaFormula (Sigma := Sigma) (Gamma := Gamma) w))))) := by
        have hs := closed_setEqPredFormula (barBaseS M + 2) predV2 (fun x => (h2s x).1)
          (fun x => (h2s x).2)
        refine closed_allSet (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)) (fun Z hZ => ?_)
        . rw [mem_freeF_imp] at hz
          cases hz with
          | inl h => rw [hs.1] at h; exact nomatch h
          | inr h =>
              have h0 := freeF_relativize (barBaseS M + 2) _ z h
              rw [freeF_mapEdge, (closed_topOmegaFormula w).1] at h0; exact nomatch h0
        . rw [freeS_imp', List.mem_append] at hZ
          cases hZ with
          | inl h => exact hs.2 Z h
          | inr h =>
              rcases freeS_relativize (barBaseS M + 2) _ Z h with rfl | hm
              . rfl
              . rw [freeS_mapEdge, (closed_topOmegaFormula w).2] at hm; exact nomatch hm
      have hinst : Closed (allSet (barBaseS M + 3) (imp (setEqPredFormula (barBaseS M + 3)
          (fun x => .disj (predLast1 x) (predLast2 x)))
          (relativize (barBaseS M + 3) (mapEdge liftInstPair (M.instFormula theta))))) := by
        have hs := closed_setEqPredFormula (barBaseS M + 3)
          (fun x => .disj (predLast1 x) (predLast2 x))
          (fun x z hz => by
            simp only [FreeF, List.mem_append] at hz
            cases hz with
            | inl h => exact (hl1s x).1 z h
            | inr h => exact (hl2s x).1 z h)
          (fun x => by simp only [FreeS, (hl1s x).2, (hl2s x).2, List.append_nil])
        refine closed_allSet (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)) (fun Z hZ => ?_)
        . rw [mem_freeF_imp] at hz
          cases hz with
          | inl h => rw [hs.1] at h; exact nomatch h
          | inr h =>
              have h0 := freeF_relativize (barBaseS M + 3) _ z h
              rw [freeF_mapEdge, (M.inst_closed theta).1] at h0; exact nomatch h0
        . rw [freeS_imp', List.mem_append] at hZ
          cases hZ with
          | inl h => exact hs.2 Z h
          | inr h =>
              rcases freeS_relativize (barBaseS M + 3) _ Z h with rfl | hm
              . rfl
              . rw [freeS_mapEdge, (M.inst_closed theta).2] at hm; exact nomatch hm
      exact closed_conj hbase (closed_conj hpushG
        (closed_conj (closed_dIsoFormula predV1 predInit2 (fun x => (h1s x).1) (fun x => (h1s x).2)
          (fun x => (hi2s x).1) (fun x => (hi2s x).2)) (closed_conj htop hinst)))

end PNP.Engelfriet20
