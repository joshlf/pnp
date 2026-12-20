/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20PushdownStorageCore

/-!
# Pushdown of Storage BET Theorem (`Engelfriet20PushdownBETCore`)

Self-contained zero-Mathlib, zero-black-box formalization completing Section 7.3 (`Theorem 7.5`) of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **Initial Configuration & Pair-Graph Predicate Semantics:**
   - `barPushdownGIn`, `barPushdownGIn_valid`, `eval_setEqRelativize_iff`,
     `eval_predLast1_iff`, `eval_predInit1_iff`, `eval_predLast2_iff`, `eval_predInit2_iff`,
     `eval_topOmegaFormula_iff`, `eval_topOmegaStrictFormula_iff`, and `eval_dIsoFormula_iff`.
2. **Stack-Graph Bijection & Component Isomorphisms:**
   - `decompToStack`, `barInitSubgraph`, `barInitDecomp`, `decompToStack_succ`,
     `topCell_decompToStack`, `stackToGraph`, and injectivity `decompToStack_inj`.
3. **Pushdown Storage Realization & Preservation (`barPushdownStorage`, `thm7_5_pushdown_bet`):**
   - Complete MSO graph storage type `barPushdownStorage M`, storage isomorphism
     `barPushdownStorage_iso` across `top`/`pop`/`push`, and `thm7_5_pushdown_bet`.
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

universe u v u1 v1 u2 v2

private theorem my_dite_pos {c : Prop} [Decidable c] {alpha : Sort u} {t : c -> alpha}
    {e : Not c -> alpha} (hc : c) : (if h : c then t h else e h) = t hc := by
  split
  . rfl
  . next hnc => exact False.elim (hnc hc)

private theorem my_dite_neg {c : Prop} [Decidable c] {alpha : Sort u} {t : c -> alpha}
    {e : Not c -> alpha} (hnc : Not c) : (if h : c then t h else e h) = e hnc := by
  split
  . next hc => exact False.elim (hnc hc)
  . rfl


/-- Initial graph of `barPushdownStorage M`: `M.g_in` lifted into `(Sigma, GammaBar Gamma)`. -/
def barPushdownGIn {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    FinGraph Sigma (GammaBar Gamma) where
  V := M.g_in.V
  finV := M.g_in.finV
  edge u c v := match c with
    | Sum.inl c0 => M.g_in.edge u c0 v
    | Sum.inr _ => False
  loopless u c := match c with
    | Sum.inl c0 => M.g_in.loopless u c0
    | Sum.inr _ => False.elim
  label := M.g_in.label

private noncomputable def barPushdownGIn_decomp {Sigma Gamma : Type}
    (M : MSOStorageType Sigma Gamma) :
    BarPushdownDecomp M (barPushdownGIn M) where
  n := 0
  ws := []
  ws_len := rfl
  comp _ := Fin.mk 0 (Nat.zero_lt_succ 0)
  comp_nonempty i := Exists.intro M.g_in.finV.nonempty_witness
    (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm)
  no_d _ _ he := False.elim he
  gamma_same_comp _ _ _ _ := rfl
  omega_bridge _ _ _ :=
    Iff.intro (fun he => False.elim he) (fun h => False.elim (Nat.succ_ne_zero _ h.1.symm))
  init_iso := Nonempty.intro {
    toFun := fun u => u.1
    invFun := fun u => Subtype.mk u rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_edge := fun _ _ _ => Iff.rfl
    map_label := fun _ => rfl
  }
  comp_valid i := by
    have hiso : GraphIso (barCompSubgraph (barPushdownGIn M)
        (fun _ => Fin.mk 0 (Nat.zero_lt_succ 0)) i
        (Exists.intro M.g_in.finV.nonempty_witness
          (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm))) M.g_in := {
      toFun := fun u => u.1
      invFun := fun u => Subtype.mk u
        (Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun _ _ _ => Iff.rfl
      map_label := fun _ => rfl
    }
    exact (graphIso_evalClosed_iff hiso M.phi_c_closed).mpr M.g_in_valid

/-- Initial graph `barPushdownGIn M` satisfies `barPhiC M`. -/
theorem barPushdownGIn_valid {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    evalClosed (barPhiC M) (barPushdownGIn M) :=
  (evalClosed_barPhiC_iff M (barPushdownGIn M)).mpr
    (Nonempty.intro (barPushdownGIn_decomp M))

private theorem allS_bigOr_zero {Sigma Gamma alpha : Type}
    (xs : List alpha) (f : alpha -> MSOFormula Sigma Gamma)
    (hf : forall a Z, Membership.mem (AllS (f a)) Z -> Z = 0) :
    forall Z, Membership.mem (AllS (bigOr xs f)) Z -> Z = 0 := by
  induction xs with
  | nil =>
      intro Z hZ
      simp only [bigOr, msoFalse, msoTrue, AllS, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, or_self] at hZ
      exact hZ
  | cons a rest ih =>
      intro Z hZ
      simp only [bigOr, AllS] at hZ
      cases List.mem_append.mp hZ with
      | inl h1 => exact hf a Z h1
      | inr h2 => exact ih Z h2

private theorem allS_topOmegaFormula_zero {Sigma Gamma : Type} (w : PushdownSym) :
    forall Z, Membership.mem (AllS (topOmegaFormula (Sigma := Sigma) (Gamma := Gamma) w)) Z ->
      Z = 0 := by
  intro Z hZ
  simp only [topOmegaFormula, allNode, imp, AllS, List.append_nil] at hZ
  exact allS_bigOr_zero _ _ (fun _ _ h => by simp only [AllS] at h; exact absurd h List.not_mem_nil) Z hZ

private theorem allS_topOmegaStrict_zero {Sigma Gamma : Type} (w : PushdownSym) :
    forall Z, Membership.mem (AllS (topOmegaStrictFormula (Sigma := Sigma) (Gamma := Gamma) w)) Z ->
      Z = 0 := by
  cases w with
  | alpha => exact allS_topOmegaFormula_zero .alpha
  | beta => exact allS_topOmegaFormula_zero .beta
  | gamma =>
      intro Z hZ
      simp only [topOmegaStrictFormula, allNode, conj, AllS] at hZ
      cases List.mem_append.mp hZ with
      | inl h1 => exact allS_topOmegaFormula_zero .gamma Z h1
      | inr h2 =>
          cases List.mem_append.mp h2 with
          | inl h2a =>
              exact allS_bigOr_zero _ _
                (fun _ _ h => by simp only [AllS] at h; exact absurd h List.not_mem_nil) Z h2a
          | inr h2b =>
              exact allS_bigOr_zero _ _
                (fun _ _ h => by simp only [AllS] at h; exact absurd h List.not_mem_nil) Z h2b

private theorem fresh_barBaseS_barPhiC {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (k : Nat) (hk : 0 < k) :
    Not (Membership.mem (AllS (mapEdge (liftBar (Gamma := Gamma)) (barPhiC M)))
      (barBaseS M + k)) := by
  rw [allS_mapEdge]
  intro hm
  have hle := Nat.le_trans (le_maxAllS (barPhiC M) _ hm) (Nat.le_max_left _ (maxAllSInst M))
  dsimp only [barBaseS] at hle
  omega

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

private theorem fresh_barBaseS_inst {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (theta : M.Theta) :
    Not (Membership.mem (AllS (mapEdge liftInstPair (M.instFormula theta))) (barBaseS M + 3)) := by
  letI := M.finTheta
  rw [allS_mapEdge]
  intro hm
  have hm_le := le_maxAllS (M.instFormula theta) _ hm
  have h1 : maxAllS (M.instFormula theta) <= maxAllS (M.instFormula theta) := Nat.le_refl _
  have h2 : maxAllS (M.instFormula theta) <= maxAllSInst M :=
    le_foldl_max_inst (fun t => maxAllS (M.instFormula t))
      FinAlpha.univ 0 theta (FinAlpha.mem_univ theta)
  have hle : max (maxAllS (barPhiC M)) (maxAllSInst M) + 13 <=
      max (maxAllS (barPhiC M)) (maxAllSInst M) :=
    Nat.le_trans (Nat.le_trans hm_le h1)
      (Nat.le_trans h2 (Nat.le_max_right (maxAllS (barPhiC M)) (maxAllSInst M)))
  exact absurd hle (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 13)))

private theorem eval_setEqRelativize_iff {Sigma Gamma : Type}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)}
    {X : SVar} {P : FVar -> MSOFormula Sigma (Sum (GammaBar Gamma) Unit)}
    {psi : MSOFormula Sigma (Sum (GammaBar Gamma) Unit)}
    (S : h.V -> Prop) (hne : exists v : h.V, S v)
    (hP : forall rho : Valuation h, eval h rho (P 0) <-> S (rho.fn 0))
    (hcl : Closed psi) (hX : Not (Membership.mem (AllS psi) X)) :
    eval h (defaultValuation h) (allSet X (imp (setEqPredFormula X P) (relativize X psi))) <->
      evalClosed psi (h.inducedSubgraph S hne) := by
  classical
  constructor
  . intro hall
    have hinst := (eval_allSet _ X _).mp hall S
    rw [eval_imp] at hinst
    have hset : eval h ((defaultValuation h).updS X S) (setEqPredFormula X P) := by
      unfold setEqPredFormula
      rw [eval_allNode]
      intro v
      rw [eval_iff]
      have hmem : eval h (((defaultValuation h).updS X S).updN 0 v) (.mem 0 X) <-> S v := by
        simp only [eval, Valuation.updN, Valuation.updS, ite_true]
      have hPv : eval h (((defaultValuation h).updS X S).updN 0 v) (P 0) <-> S v := by
        simpa [Valuation.updN] using hP (((defaultValuation h).updS X S).updN 0 v)
      exact hmem.trans hPv.symm
    have hYS : forall v, ((defaultValuation h).updS X S).fs X v <-> S v := by
      intro v; simp only [Valuation.updS, ite_true]
    exact (relativize_evalClosed_iff hne hcl hX _ hYS).mpr (hinst hset)
  . intro hev
    rw [eval_allSet]
    intro S'
    rw [eval_imp]
    intro hset
    have hEq : forall v, S' v <-> S v := by
      intro v
      unfold setEqPredFormula at hset
      rw [eval_allNode] at hset
      have hv := (eval_iff _ _ _).mp (hset v)
      have hmem : eval h (((defaultValuation h).updS X S').updN 0 v) (.mem 0 X) <-> S' v := by
        simp only [eval, Valuation.updN, Valuation.updS, ite_true]
      exact hmem.symm.trans (hv.trans (hP _))
    have hne' : exists v : h.V, S' v :=
      Exists.intro (Classical.choose hne) ((hEq (Classical.choose hne)).mpr (Classical.choose_spec hne))
    have hiso : GraphIso (h.inducedSubgraph S hne) (h.inducedSubgraph S' hne') := {
      toFun := fun u => Subtype.mk u.1 ((hEq u.1).mpr u.2)
      invFun := fun v => Subtype.mk v.1 ((hEq v.1).mp v.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun _ _ _ => Iff.rfl
      map_label := fun _ => rfl
    }
    have hYS : forall v, ((defaultValuation h).updS X S').fs X v <-> S' v := by
      intro v; simp only [Valuation.updS, ite_true]
    exact (relativize_evalClosed_iff hne' hcl hX _ hYS).mp
      ((graphIso_evalClosed_iff hiso hcl).mp hev)

private theorem pairComp1_mapEdge_liftBar_iff {Sigma Gamma : Type}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (psi : MSOFormula Sigma (GammaBar Gamma)) (hcl : Closed psi) :
    evalClosed (mapEdge liftBar psi) (h.inducedSubgraph (pairV1 h) (isPairGraph_components hp).1) <->
      evalClosed psi (pairComp1 hp) := by
  have hm := mapEdge_eval_iff (f := (liftBar : GammaBar Gamma -> Sum (GammaBar Gamma) Unit))
    (g := pairComp1 hp) (g' := h.inducedSubgraph (pairV1 h) (isPairGraph_components hp).1)
    id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    psi (defaultValuation _)
  exact (hm.trans (eval_closed_iff (closed_mapEdge liftBar hcl) _)).symm

private theorem pairComp2_mapEdge_liftBar_iff {Sigma Gamma : Type}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (psi : MSOFormula Sigma (GammaBar Gamma)) (hcl : Closed psi) :
    evalClosed (mapEdge liftBar psi) (h.inducedSubgraph (pairV2 h) (isPairGraph_components hp).2.1) <->
      evalClosed psi (pairComp2 hp) := by
  have hm := mapEdge_eval_iff (f := (liftBar : GammaBar Gamma -> Sum (GammaBar Gamma) Unit))
    (g := pairComp2 hp) (g' := h.inducedSubgraph (pairV2 h) (isPairGraph_components hp).2.1)
    id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    psi (defaultValuation _)
  exact (hm.trans (eval_closed_iff (closed_mapEdge liftBar hcl) _)).symm

private theorem eval_noInterOmega_iff {Sigma Gamma : Type}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} :
    eval h (defaultValuation h) (noInterOmegaFormula (Sigma := Sigma) (Gamma := Gamma)) <->
      forall u w v, h.edge u (liftBar (liftOmega w)) v ->
        (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v) := by
  unfold noInterOmegaFormula
  simp only [eval_allNode, eval_imp, eval_bigOr, eval, Valuation.updN, ite_true,
    (by decide : Not ((0 : FVar) = 10)), ite_false, hasOmegaEdgeH]
  constructor
  . intro h0 u w v he
    have := h0 u v (Exists.intro w (And.intro (FinAlpha.mem_univ w) he))
    simpa only [eval_inPairV1_iff, eval_inPairV2_iff, eval_conj,
      ite_true, (by decide : Not ((0 : FVar) = 10)), ite_false] using this
  . intro h0 u v hw; cases hw with | intro w hw => cases hw with | intro _ he =>
    have hv := h0 u w v he
    simp only [eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
      ite_true, (by decide : Not ((0 : FVar) = 10)), ite_false]
    exact hv

private theorem eval_predLast1_iff {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp))
    (hnoO : forall u w v, h.edge u (liftBar (liftOmega w)) v ->
      (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v))
    (rho : Valuation h) (x : FVar) :
    eval h rho (predLast1 x) <->
      exists hu : pairV1 h (rho.fn x), (d1.comp (Subtype.mk (rho.fn x) hu)).val = d1.n := by
  have hex : forall u : h.V, (exists y : h.V, exists w : PushdownSym,
      h.edge u (liftBar (liftOmega w)) y) -> pairV1 h u ->
      exists hu : pairV1 h u, (d1.comp (Subtype.mk u hu)).val < d1.n := by
    intro u hyw hu
    cases hyw with | intro y hw => cases hw with | intro w he =>
    rcases hnoO u w y he with h1 | h2
    . have hb := (d1.omega_bridge (Subtype.mk u hu) w (Subtype.mk y h1.2)).mp he
      have hstep := hb.1
      have hlt := (d1.comp (Subtype.mk y h1.2)).isLt
      exact Exists.intro hu (by omega)
    . exact False.elim ((isPairGraph_components hp).2.2.1 u |>.2 (And.intro hu h2.1))
  have hex_bwd : forall (u : h.V) (hu : pairV1 h u), (d1.comp (Subtype.mk u hu)).val < d1.n ->
      exists y : h.V, exists w : PushdownSym, h.edge u (liftBar (liftOmega w)) y := by
    intro u hu hlt
    cases d1.comp_nonempty (Fin.mk ((d1.comp (Subtype.mk u hu)).val + 1) (Nat.succ_lt_succ hlt)) with
    | intro y hy =>
        let w := d1.ws[(d1.comp (Subtype.mk u hu)).val]'(Nat.lt_of_lt_of_eq hlt d1.ws_len.symm)
        have he : (pairComp1 hp).edge (Subtype.mk u hu) (liftOmega w) y :=
          (d1.omega_bridge (Subtype.mk u hu) w y).mpr (Exists.intro (congrArg Fin.val hy) rfl)
        exact Exists.intro y.1 (Exists.intro w he)
  have hne : Not (x = x + 2) := Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  unfold predLast1 hasOmegaEdgeH
  simp only [eval_conj, eval_inPairV1_iff, eval, eval_bigOr, Valuation.updN, ite_true, hne, ite_false]
  constructor
  . intro h0; cases h0 with | intro hu hno =>
    refine Exists.intro hu
      (Nat.le_antisymm (Nat.lt_succ_iff.mp (d1.comp (Subtype.mk (rho.fn x) hu)).isLt) ?_)
    apply Classical.byContradiction; intro hlt
    have hlt' : (d1.comp (Subtype.mk (rho.fn x) hu)).val < d1.n := Nat.lt_of_not_ge hlt
    cases hex_bwd (rho.fn x) hu hlt' with | intro y hy => cases hy with | intro w he =>
    exact hno (Exists.intro y (Exists.intro w (And.intro (FinAlpha.mem_univ w) he)))
  . intro h0; cases h0 with | intro hu heq =>
    refine And.intro hu (fun hy => ?_)
    cases hy with | intro y hy => cases hy with | intro w hw =>
    cases hex (rho.fn x) (Exists.intro y (Exists.intro w hw.2)) hu with | intro hu' hlt =>
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt

private theorem eval_predInit1_iff {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp))
    (hnoO : forall u w v, h.edge u (liftBar (liftOmega w)) v ->
      (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v))
    (rho : Valuation h) (x : FVar) :
    eval h rho (predInit1 x) <->
      exists hu : pairV1 h (rho.fn x), (d1.comp (Subtype.mk (rho.fn x) hu)).val < d1.n := by
  have hl := eval_predLast1_iff hp d1 hnoO rho x
  unfold predLast1 at hl
  unfold predInit1
  rw [eval_conj, eval] at hl
  rw [eval_conj]
  constructor
  . intro h0; cases h0 with | intro h1 hex =>
    have hu := (eval_inPairV1_iff rho x).mp h1
    refine Exists.intro hu
      (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (d1.comp (Subtype.mk (rho.fn x) hu)).isLt) ?_)
    intro heq
    exact (hl.mpr (Exists.intro hu heq)).2 hex
  . intro h0; cases h0 with | intro hu hlt =>
    refine And.intro ((eval_inPairV1_iff rho x).mpr hu) ?_
    apply Classical.byContradiction; intro hneg
    cases hl.mp (And.intro ((eval_inPairV1_iff rho x).mpr hu) hneg) with | intro _ heq =>
    omega

private theorem eval_predLast2_iff {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d2 : BarPushdownDecomp M (pairComp2 hp))
    (hnoO : forall u w v, h.edge u (liftBar (liftOmega w)) v ->
      (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v))
    (rho : Valuation h) (x : FVar) :
    eval h rho (predLast2 x) <->
      exists hv : pairV2 h (rho.fn x), (d2.comp (Subtype.mk (rho.fn x) hv)).val = d2.n := by
  have hex : forall u : h.V, (exists y : h.V, exists w : PushdownSym,
      h.edge u (liftBar (liftOmega w)) y) -> pairV2 h u ->
      exists hv : pairV2 h u, (d2.comp (Subtype.mk u hv)).val < d2.n := by
    intro u hyw hv
    cases hyw with | intro y hw => cases hw with | intro w he =>
    rcases hnoO u w y he with h1 | h2
    . exact False.elim ((isPairGraph_components hp).2.2.1 u |>.2 (And.intro h1.1 hv))
    . have hb := (d2.omega_bridge (Subtype.mk u hv) w (Subtype.mk y h2.2)).mp he
      have hstep := hb.1
      have hlt := (d2.comp (Subtype.mk y h2.2)).isLt
      exact Exists.intro hv (by omega)
  have hex_bwd : forall (u : h.V) (hv : pairV2 h u), (d2.comp (Subtype.mk u hv)).val < d2.n ->
      exists y : h.V, exists w : PushdownSym, h.edge u (liftBar (liftOmega w)) y := by
    intro u hv hlt
    cases d2.comp_nonempty (Fin.mk ((d2.comp (Subtype.mk u hv)).val + 1) (Nat.succ_lt_succ hlt)) with
    | intro y hy =>
        let w := d2.ws[(d2.comp (Subtype.mk u hv)).val]'(Nat.lt_of_lt_of_eq hlt d2.ws_len.symm)
        have he : (pairComp2 hp).edge (Subtype.mk u hv) (liftOmega w) y :=
          (d2.omega_bridge (Subtype.mk u hv) w y).mpr (Exists.intro (congrArg Fin.val hy) rfl)
        exact Exists.intro y.1 (Exists.intro w he)
  have hne : Not (x = x + 2) := Nat.ne_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2))
  unfold predLast2 hasOmegaEdgeH
  simp only [eval_conj, eval_inPairV2_iff, eval, eval_bigOr, Valuation.updN, ite_true, hne, ite_false]
  constructor
  . intro h0; cases h0 with | intro hv hno =>
    refine Exists.intro hv
      (Nat.le_antisymm (Nat.lt_succ_iff.mp (d2.comp (Subtype.mk (rho.fn x) hv)).isLt) ?_)
    apply Classical.byContradiction; intro hlt
    have hlt' : (d2.comp (Subtype.mk (rho.fn x) hv)).val < d2.n := Nat.lt_of_not_ge hlt
    cases hex_bwd (rho.fn x) hv hlt' with | intro y hy => cases hy with | intro w he =>
    exact hno (Exists.intro y (Exists.intro w (And.intro (FinAlpha.mem_univ w) he)))
  . intro h0; cases h0 with | intro hv heq =>
    refine And.intro hv (fun hy => ?_)
    cases hy with | intro y hy => cases hy with | intro w hw =>
    cases hex (rho.fn x) (Exists.intro y (Exists.intro w hw.2)) hv with | intro _ hlt =>
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt

private theorem eval_predInit2_iff {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d2 : BarPushdownDecomp M (pairComp2 hp))
    (hnoO : forall u w v, h.edge u (liftBar (liftOmega w)) v ->
      (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v))
    (rho : Valuation h) (x : FVar) :
    eval h rho (predInit2 x) <->
      exists hv : pairV2 h (rho.fn x), (d2.comp (Subtype.mk (rho.fn x) hv)).val < d2.n := by
  have hl := eval_predLast2_iff hp d2 hnoO rho x
  unfold predLast2 at hl
  unfold predInit2
  rw [eval_conj, eval] at hl
  rw [eval_conj]
  constructor
  . intro h0; cases h0 with | intro h2 hex =>
    have hv := (eval_inPairV2_iff rho x).mp h2
    refine Exists.intro hv
      (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (d2.comp (Subtype.mk (rho.fn x) hv)).isLt) ?_)
    intro heq
    exact (hl.mpr (Exists.intro hv heq)).2 hex
  . intro h0; cases h0 with | intro hv hlt =>
    refine And.intro ((eval_inPairV2_iff rho x).mpr hv) ?_
    apply Classical.byContradiction; intro hneg
    cases hl.mp (And.intro ((eval_inPairV2_iff rho x).mpr hv) hneg) with | intro _ heq =>
    omega

private theorem eval_topOmegaFormula_iff {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (GammaBar Gamma)} (d : BarPushdownDecomp M g) (w : PushdownSym) :
    evalClosed (topOmegaFormula (Sigma := Sigma) (Gamma := Gamma) w) g <->
      exists hn : 0 < d.n,
        d.ws[d.n - 1]'(by rw [d.ws_len]; exact Nat.sub_lt hn Nat.zero_lt_one) = w := by
  have hlast : forall x : g.V,
      (Not (exists y : g.V, exists w' : PushdownSym, g.edge x (liftOmega w') y)) <->
      (d.comp x).val = d.n := by
    intro x
    constructor
    . intro hno
      apply Nat.le_antisymm (Nat.lt_succ_iff.mp (d.comp x).isLt)
      apply Classical.byContradiction; intro hlt
      have hlt' : (d.comp x).val < d.n := Nat.lt_of_not_ge hlt
      cases d.comp_nonempty (Fin.mk ((d.comp x).val + 1) (Nat.succ_lt_succ hlt')) with
      | intro y hy =>
          let w0 := d.ws[(d.comp x).val]'(Nat.lt_of_lt_of_eq hlt' d.ws_len.symm)
          exact hno (Exists.intro y (Exists.intro w0
            ((d.omega_bridge x w0 y).mpr (Exists.intro (congrArg Fin.val hy) rfl))))
    . intro heq hy; cases hy with | intro y hw => cases hw with | intro w' he =>
      have hstep := ((d.omega_bridge x w' y).mp he).1
      have := (d.comp y).isLt
      omega
  unfold topOmegaFormula evalClosed
  simp only [eval_allNode, eval_imp, eval, eval_bigOr, Valuation.updN, ite_true,
    (by decide : Not ((0 : FVar) = 1)), ite_false]
  constructor
  . intro hall
    cases d.comp_nonempty (Fin.mk d.n (Nat.lt_succ_self d.n)) with | intro xtop hxtop =>
    have hno : Not (exists y : g.V, exists w' : PushdownSym,
        Membership.mem FinAlpha.univ w' /\ g.edge xtop (liftOmega w') y) := by
      intro hy; cases hy with | intro y hy => cases hy with | intro w' hw =>
      exact (hlast xtop).mpr (congrArg Fin.val hxtop) (Exists.intro y (Exists.intro w' hw.2))
    cases hall xtop hno with | intro y he =>
    have hst := (d.omega_bridge y w xtop).mp he
    have hstep := hst.1
    have hxval : (d.comp xtop).val = d.n := congrArg Fin.val hxtop
    have hn : 0 < d.n := by omega
    refine Exists.intro hn ?_
    have hidx : (d.comp y).val = d.n - 1 := by omega
    have hget := hst.2.symm
    simpa [hidx] using hget
  . intro h0; cases h0 with | intro hn hws =>
      intro x hno
      have hx : (d.comp x).val = d.n := (hlast x).mp (fun hy => by
        cases hy with | intro y hy => cases hy with | intro w' he =>
        exact hno (Exists.intro y (Exists.intro w' (And.intro (FinAlpha.mem_univ w') he))))
      cases d.comp_nonempty (Fin.mk (d.n - 1) (Nat.lt_succ_of_le (Nat.pred_le d.n))) with
      | intro y hy =>
          have hyv : (d.comp y).val = d.n - 1 := congrArg Fin.val hy
          have hstep : (d.comp x).val = (d.comp y).val + 1 := by omega
          refine Exists.intro y ((d.omega_bridge y w x).mpr (Exists.intro hstep ?_))
          simpa [hyv] using hws.symm

private theorem eval_topOmegaStrictFormula_iff {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (GammaBar Gamma)} (d : BarPushdownDecomp M g) (w : PushdownSym) :
    evalClosed (topOmegaStrictFormula (Sigma := Sigma) (Gamma := Gamma) w) g <->
      (d.n = 0 /\ w = .gamma) \/
      (exists hn : 0 < d.n,
        d.ws[d.n - 1]'(by rw [d.ws_len]; exact Nat.sub_lt hn Nat.zero_lt_one) = w) := by
  have hzero : evalClosed (allNode 0 (conj
      (.neg (.exNode 1 (bigOr FinAlpha.univ fun w' => .edge (liftOmega w') 1 0)))
      (.neg (.exNode 1 (bigOr FinAlpha.univ fun w' => .edge (liftOmega w') 0 1))))) g <->
      d.n = 0 := by
    unfold evalClosed
    simp only [eval_allNode, eval_conj, eval, eval_bigOr, Valuation.updN, ite_true,
      (by decide : Not ((0 : FVar) = 1)), ite_false]
    constructor
    . intro hall
      apply Classical.byContradiction; intro hn
      have hn' : 0 < d.n := Nat.pos_of_ne_zero hn
      cases d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n)) with | intro y hy =>
      cases d.comp_nonempty (Fin.mk 1 (Nat.succ_lt_succ hn')) with | intro x hx =>
      let w0 := d.ws[0]'(Nat.lt_of_lt_of_eq hn' d.ws_len.symm)
      have he : g.edge y (liftOmega w0) x := (d.omega_bridge y w0 x).mpr
        (Exists.intro (by simp [congrArg Fin.val hy, congrArg Fin.val hx])
          (by simp [congrArg Fin.val hy, w0]))
      exact (hall x).1 (Exists.intro y (Exists.intro w0 (And.intro (FinAlpha.mem_univ w0) he)))
    . intro hn x
      constructor
      . intro hy; cases hy with | intro y hy => cases hy with | intro w' hw =>
        have hst := ((d.omega_bridge y w' x).mp hw.2).1
        have := (d.comp x).isLt
        omega
      . intro hy; cases hy with | intro y hy => cases hy with | intro w' hw =>
        have hst := ((d.omega_bridge x w' y).mp hw.2).1
        have := (d.comp y).isLt
        omega
  cases w with
  | alpha =>
      unfold topOmegaStrictFormula
      rw [eval_topOmegaFormula_iff d .alpha]
      constructor
      . intro h; exact Or.inr h
      . intro h
        cases h with
        | inl h0 => exact False.elim (by cases h0.2)
        | inr h1 => exact h1
  | beta =>
      unfold topOmegaStrictFormula
      rw [eval_topOmegaFormula_iff d .beta]
      constructor
      . intro h; exact Or.inr h
      . intro h
        cases h with
        | inl h0 => exact False.elim (by cases h0.2)
        | inr h1 => exact h1
  | gamma =>
      unfold topOmegaStrictFormula
      rw [evalClosed, eval]
      change evalClosed (topOmegaFormula .gamma) g \/
        evalClosed (allNode 0 (conj
          (.neg (.exNode 1 (bigOr FinAlpha.univ fun w' => .edge (liftOmega w') 1 0)))
          (.neg (.exNode 1 (bigOr FinAlpha.univ fun w' => .edge (liftOmega w') 0 1))))) g <-> _
      rw [eval_topOmegaFormula_iff d .gamma, hzero]
      exact Iff.intro
        (fun h => by cases h with | inl h1 => exact Or.inr h1 | inr h0 => exact Or.inl (And.intro h0 rfl))
        (fun h => by cases h with | inl h0 => exact Or.inr h0.1 | inr h1 => exact Or.inl h1)

private structure DPairIso {Sigma Gamma : Type}
    (h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)) (P1 P2 : h.V -> Prop) where
  toFun : { u : h.V // P1 u } -> { v : h.V // P2 v }
  invFun : { v : h.V // P2 v } -> { u : h.V // P1 u }
  left_inv : forall u, invFun (toFun u) = u
  right_inv : forall v, toFun (invFun v) = v
  d_iff : forall u v, h.edge u dPairEdge v <->
    exists (hu : P1 u) (_hv : P2 v), (toFun (Subtype.mk u hu)).1 = v
  map_label : forall u, h.label (toFun u).1 = h.label u.1
  map_gamma : forall u u' c,
    h.edge u.1 (liftBar (liftGamma c)) u'.1 <->
      h.edge (toFun u).1 (liftBar (liftGamma c)) (toFun u').1
  map_omega : forall u u' w,
    h.edge u.1 (liftBar (liftOmega w)) u'.1 <->
      h.edge (toFun u).1 (liftBar (liftOmega w)) (toFun u').1

private theorem eval_dIsoFormula_iff {Sigma Gamma : Type} [FinAlpha Sigma] [FinAlpha Gamma]
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)}
    {U1 U2 : FVar -> MSOFormula Sigma (Sum (GammaBar Gamma) Unit)}
    {P1 P2 : h.V -> Prop}
    (hU1 : forall rho : Valuation h, eval h rho (U1 0) <-> P1 (rho.fn 0))
    (hU2 : forall rho : Valuation h, eval h rho (U2 10) <-> P2 (rho.fn 10)) :
    eval h (defaultValuation h) (dIsoFormula U1 U2) <-> Nonempty (DPairIso h P1 P2) := by
  classical
  constructor
  . intro hev
    unfold dIsoFormula at hev
    rw [eval_conj, eval_conj, eval_conj, eval_conj] at hev
    have hfwd := hev.1
    have hbwd := hev.2.1
    have hsupp := hev.2.2.1
    have hlab := hev.2.2.2.1
    have hedge := hev.2.2.2.2
    have hfwd' : forall u : h.V, P1 u -> exists v : h.V,
        P2 v /\ h.edge u dPairEdge v /\ forall z : h.V, h.edge u dPairEdge z -> z = v := by
      intro u hu
      have h0 := (eval_allNode _ 0 _).mp hfwd u
      rw [eval_imp] at h0
      have hu0 := h0 ((hU1 _).mpr hu)
      cases hu0 with | intro v hv =>
      rw [eval_conj, eval_conj] at hv
      refine Exists.intro v (And.intro ((hU2 _).mp hv.1) (And.intro hv.2.1 (fun z hz => ?_)))
      have hz0 := (eval_allNode _ 20 _).mp hv.2.2 z
      rw [eval_imp] at hz0
      have heq := (eval_eqNode _ 20 10).mp (hz0 hz)
      dsimp only [Valuation.updN] at heq
      simp only [ite_true, (by decide : Not ((10 : FVar) = 20)), ite_false] at heq
      exact heq
    have hbwd' : forall v : h.V, P2 v -> exists u : h.V,
        P1 u /\ h.edge u dPairEdge v /\ forall z : h.V, h.edge z dPairEdge v -> z = u := by
      intro v hv
      have h0 := (eval_allNode _ 10 _).mp hbwd v
      rw [eval_imp] at h0
      have hv0 := h0 ((hU2 _).mpr hv)
      cases hv0 with | intro u hu =>
      rw [eval_conj, eval_conj] at hu
      refine Exists.intro u (And.intro ((hU1 _).mp hu.1) (And.intro hu.2.1 (fun z hz => ?_)))
      have hz0 := (eval_allNode _ 20 _).mp hu.2.2 z
      rw [eval_imp] at hz0
      have heq := (eval_eqNode _ 20 0).mp (hz0 hz)
      dsimp only [Valuation.updN] at heq
      simp only [ite_true, (by decide : Not ((0 : FVar) = 20)), ite_false] at heq
      exact heq
    have hsupp' : forall u v : h.V, h.edge u dPairEdge v -> P1 u /\ P2 v := by
      intro u v he
      have h0 := (eval_allNode _ 10 _).mp ((eval_allNode _ 0 _).mp hsupp u) v
      rw [eval_imp, eval_conj] at h0
      have hp := h0 he
      exact And.intro ((hU1 _).mp hp.1) ((hU2 _).mp hp.2)
    let toFun : { u : h.V // P1 u } -> { v : h.V // P2 v } := fun u =>
      Subtype.mk (Classical.choose (hfwd' u.1 u.2)) (Classical.choose_spec (hfwd' u.1 u.2)).1
    let invFun : { v : h.V // P2 v } -> { u : h.V // P1 u } := fun v =>
      Subtype.mk (Classical.choose (hbwd' v.1 v.2)) (Classical.choose_spec (hbwd' v.1 v.2)).1
    have hto_e : forall u, h.edge u.1 dPairEdge (toFun u).1 :=
      fun u => (Classical.choose_spec (hfwd' u.1 u.2)).2.1
    have hinv_e : forall v, h.edge (invFun v).1 dPairEdge v.1 :=
      fun v => (Classical.choose_spec (hbwd' v.1 v.2)).2.1
    refine Nonempty.intro {
      toFun := toFun
      invFun := invFun
      left_inv := fun u => by
        apply Subtype.ext
        exact (Classical.choose_spec (hbwd' (toFun u).1 (toFun u).2)).2.2 u.1 (hto_e u) |>.symm
      right_inv := fun v => by
        apply Subtype.ext
        exact (Classical.choose_spec (hfwd' (invFun v).1 (invFun v).2)).2.2 v.1 (hinv_e v) |>.symm
      d_iff := fun u v => by
        constructor
        . intro he
          have hs := hsupp' u v he
          exact Exists.intro hs.1 (Exists.intro hs.2
            ((Classical.choose_spec (hfwd' u hs.1)).2.2 v he |>.symm))
        . intro h0; cases h0 with | intro hu h0 => cases h0 with | intro _ heq =>
          subst heq
          exact hto_e (Subtype.mk u hu)
      map_label := fun u => by
        have h0 := (eval_allNode _ 10 _).mp ((eval_allNode _ 0 _).mp hlab u.1) (toFun u).1
        rw [eval_imp] at h0
        cases (eval_bigOr _ _ _).mp (h0 (hto_e u)) with | intro s hs =>
        have hs2 := hs.2
        rw [eval_conj] at hs2
        exact hs2.2.trans hs2.1.symm
      map_gamma := fun u u' c => by
        have h0 := (eval_allNode _ 30 _).mp ((eval_allNode _ 20 _).mp
          ((eval_allNode _ 10 _).mp ((eval_allNode _ 0 _).mp hedge u.1) (toFun u).1)
          u'.1) (toFun u').1
        rw [eval_imp, eval_conj, eval_conj] at h0
        have hp := (eval_bigAnd _ _ _).mp (h0 (And.intro (hto_e u) (hto_e u'))).1 c
          (FinAlpha.mem_univ c)
        rw [eval_iff] at hp
        simpa only [eval, Valuation.updN, ite_true,
          (by decide : Not ((0 : FVar) = 30)),
          (by decide : Not ((0 : FVar) = 20)),
          (by decide : Not ((0 : FVar) = 10)),
          (by decide : Not ((20 : FVar) = 30)),
          (by decide : Not ((10 : FVar) = 30)),
          (by decide : Not ((10 : FVar) = 20)), ite_false] using hp
      map_omega := fun u u' w => by
        have h0 := (eval_allNode _ 30 _).mp ((eval_allNode _ 20 _).mp
          ((eval_allNode _ 10 _).mp ((eval_allNode _ 0 _).mp hedge u.1) (toFun u).1)
          u'.1) (toFun u').1
        rw [eval_imp, eval_conj, eval_conj] at h0
        have hp := (eval_bigAnd _ _ _).mp (h0 (And.intro (hto_e u) (hto_e u'))).2 w
          (FinAlpha.mem_univ w)
        rw [eval_iff] at hp
        simpa only [eval, Valuation.updN, ite_true,
          (by decide : Not ((0 : FVar) = 30)),
          (by decide : Not ((0 : FVar) = 20)),
          (by decide : Not ((0 : FVar) = 10)),
          (by decide : Not ((20 : FVar) = 30)),
          (by decide : Not ((10 : FVar) = 30)),
          (by decide : Not ((10 : FVar) = 20)), ite_false] using hp
    }
  . intro h0; cases h0 with | intro d =>
    unfold dIsoFormula
    rw [eval_conj, eval_conj, eval_conj, eval_conj]
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
    . rw [eval_allNode]; intro u; rw [eval_imp]; intro hu
      have hu' := (hU1 ((defaultValuation h).updN 0 u)).mp hu
      simp only [Valuation.updN, ite_true] at hu'
      refine Exists.intro (d.toFun (Subtype.mk u hu')).1 ?_
      rw [eval_conj, eval_conj]
      refine And.intro ((hU2 _).mpr (d.toFun (Subtype.mk u hu')).2)
        (And.intro ((d.d_iff u _).mpr (Exists.intro hu'
          (Exists.intro (d.toFun (Subtype.mk u hu')).2 rfl))) ?_)
      rw [eval_allNode]; intro z; rw [eval_imp]; intro hz
      cases (d.d_iff u z).mp hz with | intro _ hz2 =>
      cases hz2 with | intro _ hzv =>
      simp only [eval_eqNode, Valuation.updN, ite_true,
        (by decide : Not ((10 : FVar) = 20)), ite_false]
      exact hzv.symm
    . rw [eval_allNode]; intro v; rw [eval_imp]; intro hv
      have hv' := (hU2 ((defaultValuation h).updN 10 v)).mp hv
      simp only [Valuation.updN, ite_true] at hv'
      let u := d.invFun (Subtype.mk v hv')
      refine Exists.intro u.1 ?_
      rw [eval_conj, eval_conj]
      have htv : (d.toFun u).1 = v := congrArg Subtype.val (d.right_inv (Subtype.mk v hv'))
      refine And.intro ((hU1 _).mpr u.2)
        (And.intro ((d.d_iff u.1 v).mpr (Exists.intro u.2 (Exists.intro hv' htv))) ?_)
      rw [eval_allNode]; intro z; rw [eval_imp]; intro hz
      cases (d.d_iff z v).mp hz with | intro hz1 hz2 =>
      cases hz2 with | intro _ hzv =>
      have hsub : d.toFun (Subtype.mk z hz1) = d.toFun u := Subtype.ext (hzv.trans htv.symm)
      have heq1 := congrArg (fun x => (d.invFun x).1) hsub
      rw [d.left_inv, d.left_inv] at heq1
      simp only [eval_eqNode, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 20)), ite_false]
      exact heq1
    . rw [eval_allNode]; intro u; rw [eval_allNode]; intro v; rw [eval_imp]; intro he
      cases (d.d_iff u v).mp he with | intro hu h2 => cases h2 with | intro hv _ =>
      rw [eval_conj]
      exact And.intro ((hU1 _).mpr hu) ((hU2 _).mpr hv)
    . rw [eval_allNode]; intro u; rw [eval_allNode]; intro v; rw [eval_imp]; intro he
      cases (d.d_iff u v).mp he with | intro hu h2 => cases h2 with | intro _ heq =>
      subst heq
      rw [eval_bigOr]
      refine Exists.intro (h.label u) (And.intro (FinAlpha.mem_univ _) ?_)
      rw [eval_conj]
      exact And.intro rfl (d.map_label (Subtype.mk u hu))
    . rw [eval_allNode]; intro u; rw [eval_allNode]; intro v
      rw [eval_allNode]; intro u'; rw [eval_allNode]; intro v'; rw [eval_imp, eval_conj]
      intro hpair
      cases (d.d_iff u v).mp hpair.1 with | intro hu h2 => cases h2 with | intro _ heq1 =>
      cases (d.d_iff u' v').mp hpair.2 with | intro hu' h2' => cases h2' with | intro _ heq2 =>
      subst heq1; subst heq2
      rw [eval_conj, eval_bigAnd, eval_bigAnd]
      refine And.intro (fun c _ => ?_) (fun w _ => ?_)
      . rw [eval_iff]
        simpa only [eval, Valuation.updN, ite_true,
          (by decide : Not ((0 : FVar) = 30)),
          (by decide : Not ((0 : FVar) = 20)),
          (by decide : Not ((0 : FVar) = 10)),
          (by decide : Not ((20 : FVar) = 30)),
          (by decide : Not ((10 : FVar) = 30)),
          (by decide : Not ((10 : FVar) = 20)), ite_false] using
          d.map_gamma (Subtype.mk u hu) (Subtype.mk u' hu') c
      . rw [eval_iff]
        simpa only [eval, Valuation.updN, ite_true,
          (by decide : Not ((0 : FVar) = 30)),
          (by decide : Not ((0 : FVar) = 20)),
          (by decide : Not ((0 : FVar) = 10)),
          (by decide : Not ((20 : FVar) = 30)),
          (by decide : Not ((10 : FVar) = 30)),
          (by decide : Not ((10 : FVar) = 20)), ite_false] using
          d.map_omega (Subtype.mk u hu) (Subtype.mk u' hu') w

private noncomputable def barCompCfg {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    {g : FinGraph Sigma (GammaBar Gamma)} (d : BarPushdownDecomp M g)
    (i : Fin (d.n + 1)) : M.Cfg :=
  Subtype.mk (Quotient.mk (graphIsoSetoid Sigma Gamma)
    (barCompSubgraph g d.comp i (d.comp_nonempty i))) (d.comp_valid i)

/-- Convert a `BarPushdownDecomp M g` to its stack `List (Prod PushdownSym M.Cfg)`. -/
noncomputable def decompToStack {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (GammaBar Gamma)} (d : BarPushdownDecomp M g) :
    List (Prod PushdownSym M.Cfg) :=
  ((List.finRange d.n).map (fun i =>
    (d.ws[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.ws_len.symm),
     barCompCfg M d (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt))))).reverse

private noncomputable def BarPushdownDecomp.mapIso {Sigma Gamma : Type}
    {M : MSOStorageType Sigma Gamma} {g1 g2 : FinGraph Sigma (GammaBar Gamma)}
    (d1 : BarPushdownDecomp M g1) (iso : GraphIso g1 g2) :
    BarPushdownDecomp M g2 where
  n := d1.n
  ws := d1.ws
  ws_len := d1.ws_len
  comp v := d1.comp (iso.invFun v)
  comp_nonempty i :=
    let w := d1.comp_nonempty i
    Exists.intro (iso.toFun (Classical.choose w)) (by simp [iso.left_inv, Classical.choose_spec w])
  no_d u v he := d1.no_d (iso.invFun u) (iso.invFun v) (by
    rw [iso.map_edge (iso.invFun u) dBarLabel (iso.invFun v), iso.right_inv, iso.right_inv]
    exact he)
  gamma_same_comp u c v he := d1.gamma_same_comp (iso.invFun u) c (iso.invFun v) (by
    rw [iso.map_edge (iso.invFun u) (Sum.inl c) (iso.invFun v), iso.right_inv, iso.right_inv]
    exact he)
  omega_bridge u w v := by
    have h1 := iso.map_edge (iso.invFun u) (liftOmega w) (iso.invFun v)
    rw [iso.right_inv, iso.right_inv] at h1
    exact h1.symm.trans (d1.omega_bridge (iso.invFun u) w (iso.invFun v))
  init_iso := by
    cases d1.init_iso with | intro i0 =>
    refine Nonempty.intro (GraphIso.trans ?_ i0)
    exact {
      toFun := fun u => Subtype.mk (iso.invFun u.1) u.2
      invFun := fun u => Subtype.mk (iso.toFun u.1) (by simp [iso.left_inv, u.2])
      left_inv := fun u => Subtype.ext (iso.right_inv u.1)
      right_inv := fun u => Subtype.ext (iso.left_inv u.1)
      map_edge := fun u c v => by
        have h1 := iso.map_edge (iso.invFun u.1) (Sum.inl c) (iso.invFun v.1)
        rw [iso.right_inv, iso.right_inv] at h1
        exact h1.symm
      map_label := fun u => by
        have h1 := iso.map_label (iso.invFun u.1)
        rw [iso.right_inv] at h1
        exact h1.symm
    }
  comp_valid i := by
    have hne2 : exists v : g2.V, d1.comp (iso.invFun v) = i :=
      let w := d1.comp_nonempty i
      Exists.intro (iso.toFun (Classical.choose w)) (by simp [iso.left_inv, Classical.choose_spec w])
    have hiso : GraphIso (barCompSubgraph g1 d1.comp i (d1.comp_nonempty i))
        (barCompSubgraph g2 (fun v => d1.comp (iso.invFun v)) i hne2) := {
      toFun := fun u => Subtype.mk (iso.toFun u.1) (by simp [iso.left_inv, u.2])
      invFun := fun v => Subtype.mk (iso.invFun v.1) v.2
      left_inv := fun u => Subtype.ext (iso.left_inv u.1)
      right_inv := fun v => Subtype.ext (iso.right_inv v.1)
      map_edge := fun u c v => iso.map_edge u.1 (Sum.inl c) v.1
      map_label := fun u => iso.map_label u.1
    }
    exact (graphIso_evalClosed_iff hiso M.phi_c_closed).mp (d1.comp_valid i)

private theorem decompToStack_mapIso {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g1 g2 : FinGraph Sigma (GammaBar Gamma)}
    (d1 : BarPushdownDecomp M g1) (iso : GraphIso g1 g2) :
    decompToStack (d1.mapIso iso) = decompToStack d1 := by
  unfold decompToStack BarPushdownDecomp.mapIso
  dsimp only [barCompCfg]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  apply Subtype.ext
  apply Quotient.sound
  exact Nonempty.intro {
    toFun := fun u => Subtype.mk (iso.invFun u.1) u.2
    invFun := fun u => Subtype.mk (iso.toFun u.1) (by simp [iso.left_inv, u.2])
    left_inv := fun u => Subtype.ext (iso.right_inv u.1)
    right_inv := fun u => Subtype.ext (iso.left_inv u.1)
    map_edge := fun u c v => by
      have h1 := iso.map_edge (iso.invFun u.1) (Sum.inl c) (iso.invFun v.1)
      rw [iso.right_inv, iso.right_inv] at h1
      exact h1.symm
    map_label := fun u => by
      have h1 := iso.map_label (iso.invFun u.1)
      rw [iso.right_inv] at h1
      exact h1.symm
  }

private theorem decompToStack_unique {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (GammaBar Gamma)} (d1 d2 : BarPushdownDecomp M g) :
    decompToStack d1 = decompToStack d2 := by
  have hu := barPushdownDecomp_unique d1 d2
  have hn := hu.1
  have hws := hu.2.1
  have hcomp := hu.2.2
  apply List.reverse_inj.mp
  dsimp only [decompToStack]
  rw [List.reverse_reverse, List.reverse_reverse]
  apply List.ext_getElem (by simp [hn])
  intro k hk1 hk2
  simp only [List.length_map, List.length_finRange] at hk1 hk2
  simp only [List.getElem_map, List.getElem_finRange]
  apply Prod.ext
  . simp [hws]
  . apply Subtype.ext
    dsimp only [barCompCfg]
    apply Quotient.sound
    exact Nonempty.intro {
      toFun := fun u => Subtype.mk u.1 (Fin.ext ((hcomp u.1).symm.trans (congrArg Fin.val u.2)))
      invFun := fun v => Subtype.mk v.1 (Fin.ext ((hcomp v.1).trans (congrArg Fin.val v.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun _ _ _ => Iff.rfl
      map_label := fun _ => rfl
    }

private theorem decompToStack_iso_eq {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g1 g2 : FinGraph Sigma (GammaBar Gamma)}
    (iso : GraphIso g1 g2) (d1 : BarPushdownDecomp M g1) (d2 : BarPushdownDecomp M g2) :
    decompToStack d1 = decompToStack d2 :=
  (decompToStack_mapIso d1 iso).symm.trans (decompToStack_unique (d1.mapIso iso) d2)

private noncomputable def barInitSubgraph {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    (g : FinGraph Sigma (GammaBar Gamma)) (d : BarPushdownDecomp M g) (_hn : 0 < d.n) :
    FinGraph Sigma (GammaBar Gamma) where
  V := { u : g.V // (d.comp u).val < d.n }
  finV := g.finV.subtype (fun u => (d.comp u).val < d.n) (by
    cases d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n)) with | intro u hu =>
    exact Exists.intro u (by simp [hu, _hn]))
  edge u c v := g.edge u.1 c v.1
  loopless u c := g.loopless u.1 c
  label u := g.label u.1

private noncomputable def barInitDecomp {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    (g : FinGraph Sigma (GammaBar Gamma)) (d : BarPushdownDecomp M g) (hn : 0 < d.n) :
    BarPushdownDecomp M (barInitSubgraph g d hn) where
  n := d.n - 1
  ws := d.ws.take (d.n - 1)
  ws_len := by rw [List.length_take, d.ws_len]; omega
  comp u := Fin.mk (d.comp u.1).val (by have := u.2; omega)
  comp_nonempty i := by
    cases d.comp_nonempty (Fin.mk i.val (by have := i.isLt; omega)) with | intro u hu =>
    have hu_lt : (d.comp u).val < d.n := by
      have hi := i.isLt
      have hv := congrArg (@Fin.val (d.n + 1)) hu
      dsimp only at hv; omega
    exact Exists.intro (Subtype.mk u hu_lt) (Fin.ext (congrArg (@Fin.val (d.n + 1)) hu))
  no_d u v := d.no_d u.1 v.1
  gamma_same_comp u c v he :=
    Fin.ext (congrArg (@Fin.val (d.n + 1)) (d.gamma_same_comp u.1 c v.1 he))
  omega_bridge u w v := by
    dsimp only [barInitSubgraph]
    rw [d.omega_bridge u.1 w v.1]
    constructor
    . intro h0; cases h0 with | intro hsucc hw =>
      have hv_lt : (d.comp v.1).val < d.n := v.2
      have hu_lt : (d.comp u.1).val < d.n - 1 := by omega
      refine Exists.intro hsucc (hw.trans ?_)
      exact (List.getElem_take (xs := d.ws) (j := d.n - 1) (i := (d.comp u.1).val)).symm
    . intro h0; cases h0 with | intro hsucc hw =>
      have hv_lt : (d.comp v.1).val < d.n := v.2
      have hu_lt : (d.comp u.1).val < d.n - 1 := by omega
      refine Exists.intro hsucc (hw.trans ?_)
      exact List.getElem_take (xs := d.ws) (j := d.n - 1) (i := (d.comp u.1).val)
  init_iso := by
    cases d.init_iso with | intro i0 =>
    refine Nonempty.intro (GraphIso.trans ?_ i0)
    exact {
      toFun := fun u => Subtype.mk u.1.1 (Fin.ext (congrArg (@Fin.val (d.n - 1 + 1)) u.2))
      invFun := fun u => Subtype.mk
        (Subtype.mk u.1 (by have hv := congrArg (@Fin.val (d.n + 1)) u.2; dsimp only at hv; omega))
        (Fin.ext (congrArg (@Fin.val (d.n + 1)) u.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun _ _ _ => Iff.rfl
      map_label := fun _ => rfl
    }
  comp_valid i := by
    have hi : i.val < d.n + 1 := by have := i.isLt; omega
    have hne_i : exists u : (barInitSubgraph g d hn).V,
        Fin.mk (d.comp u.1).val (by have := u.2; omega) = i := by
      cases d.comp_nonempty (Fin.mk i.val hi) with | intro u hu =>
      have hu_lt : (d.comp u).val < d.n := by
        have hv := congrArg (@Fin.val (d.n + 1)) hu
        have hi' := i.isLt
        dsimp only at hv; omega
      exact Exists.intro (Subtype.mk u hu_lt) (Fin.ext (congrArg (@Fin.val (d.n + 1)) hu))
    have hiso : GraphIso (barCompSubgraph (barInitSubgraph g d hn)
          (fun u => Fin.mk (d.comp u.1).val (by have := u.2; omega)) i hne_i)
        (barCompSubgraph g d.comp (Fin.mk i.val hi) (d.comp_nonempty (Fin.mk i.val hi))) := {
      toFun := fun u => Subtype.mk u.1.1 (Fin.ext (congrArg (@Fin.val (d.n - 1 + 1)) u.2))
      invFun := fun u => Subtype.mk
        (Subtype.mk u.1 (by
          have hv := congrArg (@Fin.val (d.n + 1)) u.2
          have hi' := i.isLt
          dsimp only at hv; omega))
        (Fin.ext (congrArg (@Fin.val (d.n + 1)) u.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun _ _ _ => Iff.rfl
      map_label := fun _ => rfl
    }
    exact (graphIso_evalClosed_iff hiso M.phi_c_closed).mpr (d.comp_valid (Fin.mk i.val hi))

private theorem decompToStack_succ {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (GammaBar Gamma)} (d : BarPushdownDecomp M g) (hn : 0 < d.n) :
    decompToStack d =
      (d.ws[d.n - 1]'(by rw [d.ws_len]; exact Nat.sub_lt hn Nat.zero_lt_one),
       barCompCfg M d (Fin.mk d.n (Nat.lt_succ_self d.n))) ::
      decompToStack (barInitDecomp g d hn) := by
  let f : Nat -> Prod PushdownSym M.Cfg := fun k =>
    if hk : k < d.n then
      (d.ws[k]'(Nat.lt_of_lt_of_eq hk d.ws_len.symm),
       barCompCfg M d (Fin.mk (k + 1) (Nat.succ_lt_succ hk)))
    else
      (PushdownSym.gamma, M.toStorageType.c_in)
  have hL : (decompToStack d).reverse = (List.range (d.n - 1)).map f ++ [f (d.n - 1)] := by
    dsimp only [decompToStack]
    rw [List.reverse_reverse]
    apply List.ext_getElem
    . simp; omega
    . intro idx hi1 hi2
      simp only [List.length_map, List.length_finRange] at hi1
      by_cases hlast : idx = d.n - 1
      . subst hlast
        rw [List.getElem_append_right (by simp)]
        simp [f, hi1]
      . have hlt : idx < d.n - 1 := Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hi1) hlast
        rw [List.getElem_append_left (by simp [hlt])]
        simp [f, hi1]
  have hR : (decompToStack (barInitDecomp g d hn)).reverse = (List.range (d.n - 1)).map f := by
    dsimp only [decompToStack, barInitDecomp]
    rw [List.reverse_reverse]
    apply List.ext_getElem
    . simp
    . intro idx hi1 _
      simp only [List.length_map, List.length_finRange] at hi1
      have hlt : idx < d.n := Nat.lt_of_lt_of_le hi1 (Nat.pred_le d.n)
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, List.getElem_take]
      dsimp only [f]
      simp only [hlt, dite_true]
      congr 1
      apply Subtype.ext
      dsimp only [barCompCfg]
      apply Quotient.sound
      exact Nonempty.intro {
        toFun := fun u => Subtype.mk u.1.1 (Fin.ext (congrArg (@Fin.val (d.n - 1 + 1)) u.2))
        invFun := fun u => Subtype.mk
          (Subtype.mk u.1 (by
            have hv := congrArg (@Fin.val (d.n + 1)) u.2
            dsimp only at hv; omega))
          (Fin.ext (congrArg (@Fin.val (d.n + 1)) u.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_edge := fun _ _ _ => Iff.rfl
        map_label := fun _ => rfl
      }
  have hrev : (decompToStack d).reverse =
      ((d.ws[d.n - 1]'(by rw [d.ws_len]; exact Nat.sub_lt hn Nat.zero_lt_one),
        barCompCfg M d (Fin.mk d.n (Nat.lt_succ_self d.n))) ::
        decompToStack (barInitDecomp g d hn)).reverse := by
    rw [List.reverse_cons, hL, hR]
    congr 1
    simp only [List.cons.injEq, and_true]
    dsimp only [f]
    simp only [Nat.sub_lt hn Nat.zero_lt_one, dite_true]
    have heq : (d.n - 1) + 1 = d.n := Nat.sub_add_cancel hn
    congr 1
    exact congrArg (barCompCfg M d) (Fin.ext heq)
  exact List.reverse_inj.mp hrev

private theorem topCell_decompToStack {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g : FinGraph Sigma (GammaBar Gamma)} (d : BarPushdownDecomp M g) :
    (pushdownTopCell M.toStorageType (decompToStack d)).2 =
      Subtype.mk (Quotient.mk _ (barCompSubgraph g d.comp (Fin.mk d.n (Nat.lt_succ_self d.n))
          (d.comp_nonempty (Fin.mk d.n (Nat.lt_succ_self d.n)))))
       (d.comp_valid (Fin.mk d.n (Nat.lt_succ_self d.n))) := by
  by_cases hn0 : d.n = 0
  . have hemp : decompToStack d = [] := by
      apply List.length_eq_zero_iff.mp
      dsimp only [decompToStack]
      simp only [List.length_reverse, List.length_map, List.length_finRange]
      exact hn0
    rw [hemp]
    dsimp only [pushdownTopCell]
    apply Subtype.ext
    cases d.init_iso with | intro i0 =>
    apply Quotient.sound
    let iStep : GraphIso
        (barCompSubgraph g d.comp (Fin.mk d.n (Nat.lt_succ_self d.n))
          (d.comp_nonempty (Fin.mk d.n (Nat.lt_succ_self d.n))))
        (barCompSubgraph g d.comp (Fin.mk 0 (Nat.zero_lt_succ d.n))
          (d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n)))) := {
      toFun := fun u => Subtype.mk u.1 (Fin.ext ((congrArg Fin.val u.2).trans hn0))
      invFun := fun u => Subtype.mk u.1 (Fin.ext ((congrArg Fin.val u.2).trans hn0.symm))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun _ _ _ => Iff.rfl
      map_label := fun _ => rfl
    }
    exact Nonempty.intro (GraphIso.trans iStep i0).symm
  . rw [decompToStack_succ d (Nat.pos_of_ne_zero hn0)]
    rfl

private noncomputable def stackCompGraph {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (xs : List (Prod PushdownSym M.Cfg)) (i : Fin (xs.length + 1)) : FinGraph Sigma Gamma :=
  match i with
  | Fin.mk 0 _ => M.g_in
  | Fin.mk (k + 1) hk => Classical.choose (Quotient.exists_rep
      (xs.reverse[k]'(by rw [List.length_reverse]; exact Nat.lt_of_succ_lt_succ hk)).2.1)

private noncomputable def castCompV {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {xs : List (Prod PushdownSym M.Cfg)} {i j : Fin (xs.length + 1)} (h : i = j)
    (v : (stackCompGraph M xs i).V) : (stackCompGraph M xs j).V :=
  Eq.mp (congrArg (fun k => (stackCompGraph M xs k).V) h) v

private theorem castCompV_self {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {xs : List (Prod PushdownSym M.Cfg)} {i : Fin (xs.length + 1)} (h : i = i)
    (v : (stackCompGraph M xs i).V) : castCompV h v = v := rfl

private theorem stackCompGraph_valid {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (xs : List (Prod PushdownSym M.Cfg)) (i : Fin (xs.length + 1)) :
    evalClosed M.phi_c (stackCompGraph M xs i) := by
  cases i with | mk iv hiv =>
  cases iv with
  | zero => exact M.g_in_valid
  | succ k =>
      let c := (xs.reverse[k]'(by rw [List.length_reverse]; exact Nat.lt_of_succ_lt_succ hiv)).2
      have hq : Quotient.mk _ (stackCompGraph M xs (Fin.mk (k + 1) hiv)) = c.1 :=
        Classical.choose_spec (Quotient.exists_rep c.1)
      have h := c.2
      rw [<- hq] at h
      exact h

private noncomputable def stackToGraph {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (xs : List (Prod PushdownSym M.Cfg)) : FinGraph Sigma (GammaBar Gamma) where
  V := _root_.Sigma (fun i : Fin (xs.length + 1) => (stackCompGraph M xs i).V)
  finV := FinList.sigmaFinSucc (fun i => (stackCompGraph M xs i).finV)
  edge u c v :=
    match c with
    | Sum.inl g_edge =>
        if h : u.1 = v.1 then
          (stackCompGraph M xs u.1).edge u.2 g_edge (castCompV h.symm v.2)
        else False
    | Sum.inr (Sum.inl w) =>
        if h : v.1.val = u.1.val + 1 then
          (xs.reverse[u.1.val]'(by
            rw [List.length_reverse]; have := v.1.isLt; omega)).1 = w
        else False
    | Sum.inr (Sum.inr ()) => False
  loopless u c := by
    cases c with
    | inl g_edge =>
        dsimp only
        rw [my_dite_pos rfl]
        exact (stackCompGraph M xs u.1).loopless u.2 g_edge
    | inr a =>
        cases a with
        | inl w =>
            dsimp only
            rw [my_dite_neg (by omega)]
            exact False.elim
        | inr _ => exact False.elim
  label u := (stackCompGraph M xs u.1).label u.2

private noncomputable def stackToGraph_decomp {Sigma Gamma : Type}
    (M : MSOStorageType Sigma Gamma) (xs : List (Prod PushdownSym M.Cfg)) :
    BarPushdownDecomp M (stackToGraph M xs) where
  n := xs.length
  ws := xs.reverse.map Prod.fst
  ws_len := by simp
  comp u := u.1
  comp_nonempty i :=
    Exists.intro (_root_.Sigma.mk i (stackCompGraph M xs i).finV.nonempty_witness) rfl
  no_d _ _ := False.elim
  gamma_same_comp u c v he := by
    dsimp only [stackToGraph] at he
    by_cases huv : u.1 = v.1
    . exact huv
    . rw [my_dite_neg huv] at he; exact False.elim he
  omega_bridge u w v := by
    dsimp only [stackToGraph, liftOmega]
    constructor
    . intro he
      by_cases hsucc : v.1.val = u.1.val + 1
      . rw [my_dite_pos hsucc] at he
        refine Exists.intro hsucc ?_
        simpa [List.getElem_map] using he.symm
      . rw [my_dite_neg hsucc] at he; exact False.elim he
    . intro h0; cases h0 with | intro hsucc hw =>
      rw [my_dite_pos hsucc]
      simpa [List.getElem_map] using hw.symm
  init_iso := Nonempty.intro {
    toFun := fun u => castCompV u.2 u.1.2
    invFun := fun v => Subtype.mk (_root_.Sigma.mk (Fin.mk 0 (Nat.zero_lt_succ xs.length)) v) rfl
    left_inv := fun u => by
      cases u with | mk p hp => cases p with | mk i v =>
      dsimp only at hp
      subst hp
      rfl
    right_inv := fun _ => rfl
    map_edge := fun u c v => by
      cases u with | mk pu hu => cases pu with | mk i v1 =>
      cases v with | mk pv hv => cases pv with | mk j v2 =>
      dsimp only at hu hv
      subst hu; subst hv
      dsimp only [barCompSubgraph, stackToGraph]
      simp only [castCompV_self]
      exact Iff.rfl
    map_label := fun u => by
      cases u with | mk pu hu => cases pu with | mk i v1 =>
      dsimp only at hu
      subst hu
      rfl
  }
  comp_valid i := by
    have hiso : GraphIso (barCompSubgraph (stackToGraph M xs) _root_.Sigma.fst i
          (Exists.intro (_root_.Sigma.mk i (stackCompGraph M xs i).finV.nonempty_witness) rfl))
        (stackCompGraph M xs i) := {
      toFun := fun u => castCompV u.2 u.1.2
      invFun := fun v => Subtype.mk (_root_.Sigma.mk i v) rfl
      left_inv := fun u => by
        cases u with | mk pu hu => cases pu with | mk j v =>
        dsimp only at hu; cases hu; rfl
      right_inv := fun _ => rfl
      map_edge := fun u c v => by
        cases u with | mk p1 hj1 => cases p1 with | mk j1 v1 =>
        cases v with | mk p2 hj2 => cases p2 with | mk j2 v2 =>
        dsimp only at hj1 hj2; cases hj1; cases hj2
        dsimp only [barCompSubgraph, stackToGraph]
        simp only [castCompV_self]
        exact Iff.rfl
      map_label := fun u => by
        cases u with | mk p hj => cases p with | mk j v =>
        dsimp only at hj; cases hj; rfl
    }
    exact (graphIso_evalClosed_iff hiso M.phi_c_closed).mpr (stackCompGraph_valid M xs i)

private theorem stackToGraph_valid {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (xs : List (Prod PushdownSym M.Cfg)) :
    evalClosed (barPhiC M) (stackToGraph M xs) :=
  (evalClosed_barPhiC_iff M (stackToGraph M xs)).mpr
    (Nonempty.intro (stackToGraph_decomp M xs))

private theorem decompToStack_stackToGraph {Sigma Gamma : Type}
    (M : MSOStorageType Sigma Gamma) (xs : List (Prod PushdownSym M.Cfg)) :
    decompToStack (stackToGraph_decomp M xs) = xs := by
  have hrev : (decompToStack (stackToGraph_decomp M xs)).reverse = xs.reverse := by
    unfold decompToStack stackToGraph_decomp
    rw [List.reverse_reverse]
    apply List.ext_getElem
    . simp
    . intro k hk1 hk2
      simp only [List.length_map, List.length_finRange] at hk1
      simp only [List.getElem_map, List.getElem_finRange]
      apply Prod.ext
      . simp
      . apply Subtype.ext
        have hiso : GraphIso (barCompSubgraph (stackToGraph M xs) _root_.Sigma.fst
              (Fin.mk (k + 1) (Nat.succ_lt_succ hk1))
              ((stackToGraph_decomp M xs).comp_nonempty (Fin.mk (k + 1) (Nat.succ_lt_succ hk1))))
            (stackCompGraph M xs (Fin.mk (k + 1) (Nat.succ_lt_succ hk1))) := {
          toFun := fun u => castCompV u.2 u.1.2
          invFun := fun v =>
            Subtype.mk (_root_.Sigma.mk (Fin.mk (k + 1) (Nat.succ_lt_succ hk1)) v) rfl
          left_inv := fun u => by
            cases u with | mk p hj => cases p with | mk j v =>
            dsimp only at hj; cases hj; rfl
          right_inv := fun _ => rfl
          map_edge := fun u c v => by
            cases u with | mk p1 hj1 => cases p1 with | mk j1 v1 =>
            cases v with | mk p2 hj2 => cases p2 with | mk j2 v2 =>
            dsimp only at hj1 hj2; cases hj1; cases hj2
            dsimp only [barCompSubgraph, stackToGraph]
            simp only [castCompV_self]
            exact Iff.rfl
          map_label := fun u => by
            cases u with | mk p hj => cases p with | mk j v =>
            dsimp only at hj; cases hj; rfl
        }
        have hq := Classical.choose_spec (Quotient.exists_rep
          (xs.reverse[k]'hk2).2.1)
        dsimp only [barCompCfg]
        exact (Quotient.sound (Nonempty.intro hiso)).trans hq
  calc
    decompToStack (stackToGraph_decomp M xs)
        = (decompToStack (stackToGraph_decomp M xs)).reverse.reverse :=
            (List.reverse_reverse _).symm
    _ = xs.reverse.reverse := by rw [hrev]
    _ = xs := List.reverse_reverse xs

private theorem graphIso_of_decomp_eq {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g1 g2 : FinGraph Sigma (GammaBar Gamma)}
    (d1 : BarPushdownDecomp M g1) (d2 : BarPushdownDecomp M g2)
    (hn : d1.n = d2.n) (hws : d1.ws = d2.ws)
    (hcomp : forall i : Fin (d1.n + 1), Nonempty (GraphIso
      (barCompSubgraph g1 d1.comp i (d1.comp_nonempty i))
      (barCompSubgraph g2 d2.comp (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (congrArg (fun x => x + 1) hn)))
        (d2.comp_nonempty (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (congrArg (fun x => x + 1) hn))))))) :
    Nonempty (GraphIso g1 g2) := by
  let iso : forall i : Fin (d1.n + 1),
      GraphIso (barCompSubgraph g1 d1.comp i (d1.comp_nonempty i))
        (barCompSubgraph g2 d2.comp (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (congrArg (fun x => x + 1) hn)))
          (d2.comp_nonempty (Fin.mk i.val (Nat.lt_of_lt_of_eq i.isLt (congrArg (fun x => x + 1) hn))))) :=
    fun i => Classical.choice (hcomp i)
  let toF : g1.V -> g2.V := fun u => ((iso (d1.comp u)).toFun (Subtype.mk u rfl)).1
  let jOf : Fin (d2.n + 1) -> Fin (d1.n + 1) :=
    fun j => Fin.mk j.val (Nat.lt_of_lt_of_eq j.isLt (congrArg (fun x => x + 1) hn.symm))
  let invF : g2.V -> g1.V := fun v => ((iso (jOf (d2.comp v))).invFun (Subtype.mk v rfl)).1
  have hcomp_to : forall u : g1.V,
      d2.comp (toF u) = Fin.mk (d1.comp u).val
        (Nat.lt_of_lt_of_eq (d1.comp u).isLt (congrArg (fun x => x + 1) hn)) :=
    fun u => ((iso (d1.comp u)).toFun (Subtype.mk u rfl)).2
  have hcomp_inv : forall v : g2.V, d1.comp (invF v) = jOf (d2.comp v) :=
    fun v => ((iso (jOf (d2.comp v))).invFun (Subtype.mk v rfl)).2
  have hto_inj_comp : forall (i j : Fin (d1.n + 1)) (h : i = j)
      (u : g1.V) (hu1 : d1.comp u = i) (hu2 : d1.comp u = j),
      ((iso i).toFun (Subtype.mk u hu1)).1 = ((iso j).toFun (Subtype.mk u hu2)).1 := by
    intro i j h u hu1 hu2; subst h; rfl
  have hinv_congr : forall (i j : Fin (d1.n + 1)) (h : i = j)
      (v : g2.V) (hv1 : d2.comp v = Fin.mk i.val _) (hv2 : d2.comp v = Fin.mk j.val _),
      ((iso i).invFun (Subtype.mk v hv1)).1 = ((iso j).invFun (Subtype.mk v hv2)).1 := by
    intro i j h v hv1 hv2; subst h; rfl
  refine Nonempty.intro {
    toFun := toF
    invFun := invF
    left_inv := fun u => by
      dsimp only [invF]
      have hj : jOf (d2.comp (toF u)) = d1.comp u :=
        Fin.ext (congrArg (@Fin.val (d2.n + 1)) (hcomp_to u))
      have heq := hinv_congr (jOf (d2.comp (toF u))) (d1.comp u) hj (toF u) rfl (hcomp_to u)
      exact heq.trans (congrArg Subtype.val ((iso (d1.comp u)).left_inv (Subtype.mk u rfl)))
    right_inv := fun v => by
      dsimp only [toF]
      have heq := hto_inj_comp (d1.comp (invF v)) (jOf (d2.comp v)) (hcomp_inv v) (invF v) rfl
        (hcomp_inv v)
      exact heq.trans (congrArg Subtype.val ((iso (jOf (d2.comp v))).right_inv (Subtype.mk v rfl)))
    map_edge := fun u c v => by
      cases c with
      | inl g_edge =>
          constructor
          . intro he
            have hc := d1.gamma_same_comp u g_edge v he
            have hm := ((iso (d1.comp u)).map_edge (Subtype.mk u rfl) g_edge (Subtype.mk v hc.symm)).mp he
            have hveq : toF v = ((iso (d1.comp u)).toFun (Subtype.mk v hc.symm)).1 :=
              hto_inj_comp (d1.comp v) (d1.comp u) hc.symm v rfl hc.symm
            change g2.edge (toF u) (Sum.inl g_edge) (toF v)
            rw [hveq]
            exact hm
          . intro he
            have hc2 := d2.gamma_same_comp (toF u) g_edge (toF v) he
            have hc : d1.comp u = d1.comp v := Fin.ext (by
              have h1 := congrArg (@Fin.val (d2.n + 1)) (hcomp_to u)
              have h2 := congrArg (@Fin.val (d2.n + 1)) (hcomp_to v)
              have h3 := congrArg (@Fin.val (d2.n + 1)) hc2
              dsimp only at h1 h2; omega)
            have hveq : toF v = ((iso (d1.comp u)).toFun (Subtype.mk v hc.symm)).1 :=
              hto_inj_comp (d1.comp v) (d1.comp u) hc.symm v rfl hc.symm
            change g2.edge (toF u) (Sum.inl g_edge) (toF v) at he
            rw [hveq] at he
            exact ((iso (d1.comp u)).map_edge (Subtype.mk u rfl) g_edge (Subtype.mk v hc.symm)).mpr he
      | inr a =>
          cases a with
          | inl w =>
              rw [d1.omega_bridge u w v, d2.omega_bridge (toF u) w (toF v)]
              have h1 := congrArg (@Fin.val (d2.n + 1)) (hcomp_to u)
              have h2 := congrArg (@Fin.val (d2.n + 1)) (hcomp_to v)
              dsimp only at h1 h2
              constructor
              . intro h0; cases h0 with | intro hsucc hw =>
                refine Exists.intro (by omega) ?_
                have hget : d1.ws[(d1.comp u).val]'(Nat.lt_of_lt_of_eq (by omega) d1.ws_len.symm) =
                    d2.ws[(d2.comp (toF u)).val]'(Nat.lt_of_lt_of_eq (by omega) d2.ws_len.symm) := by
                  have hlt1 : (d1.comp u).val < d1.ws.length := by
                    rw [d1.ws_len]; have := (d1.comp v).isLt; omega
                  have hlt2 : (d2.comp (toF u)).val < d2.ws.length := by
                    rw [d2.ws_len]; have := (d1.comp v).isLt; omega
                  have hin : d1.ws[(d1.comp u).val]? = d2.ws[(d2.comp (toF u)).val]? :=
                    (congrArg (fun xs => xs[(d1.comp u).val]?) hws).trans
                      (congrArg (fun idx => d2.ws[idx]?) h1.symm)
                  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hin
                  exact Option.some.inj hin
                exact hw.trans hget
              . intro h0; cases h0 with | intro hsucc hw =>
                refine Exists.intro (by omega) ?_
                have hget : d2.ws[(d2.comp (toF u)).val]'(Nat.lt_of_lt_of_eq (by omega) d2.ws_len.symm) =
                    d1.ws[(d1.comp u).val]'(Nat.lt_of_lt_of_eq (by omega) d1.ws_len.symm) := by
                  have hlt2 : (d2.comp (toF u)).val < d2.ws.length := by
                    rw [d2.ws_len]; have := (d2.comp (toF v)).isLt; omega
                  have hlt1 : (d1.comp u).val < d1.ws.length := by
                    rw [d1.ws_len]; have := (d2.comp (toF v)).isLt; omega
                  have hin : d2.ws[(d2.comp (toF u)).val]? = d1.ws[(d1.comp u).val]? :=
                    (congrArg (fun idx => d2.ws[idx]?) h1).trans
                      (congrArg (fun xs => xs[(d1.comp u).val]?) hws.symm)
                  rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hlt1] at hin
                  exact Option.some.inj hin
                exact hw.trans hget
          | inr _ =>
              exact Iff.intro (fun he => False.elim (d1.no_d u v he))
                (fun he => False.elim (d2.no_d _ _ he))
    map_label := fun u => (iso (d1.comp u)).map_label (Subtype.mk u rfl)
  }

private theorem decompToStack_inj {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {g1 g2 : FinGraph Sigma (GammaBar Gamma)}
    (d1 : BarPushdownDecomp M g1) (d2 : BarPushdownDecomp M g2)
    (heq : decompToStack d1 = decompToStack d2) :
    Nonempty (GraphIso g1 g2) := by
  have hn : d1.n = d2.n := by
    have hl := congrArg List.length heq
    dsimp only [decompToStack] at hl
    simp only [List.length_reverse, List.length_map, List.length_finRange] at hl
    exact hl
  have hrev :
      (List.finRange d1.n).map (fun i =>
        (d1.ws[i.val]'(Nat.lt_of_lt_of_eq i.isLt d1.ws_len.symm),
         barCompCfg M d1 (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))) =
      (List.finRange d2.n).map (fun i =>
        (d2.ws[i.val]'(Nat.lt_of_lt_of_eq i.isLt d2.ws_len.symm),
         barCompCfg M d2 (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))) := by
    have hr1 := List.reverse_reverse ((List.finRange d1.n).map (fun i =>
      (d1.ws[i.val]'(Nat.lt_of_lt_of_eq i.isLt d1.ws_len.symm),
       barCompCfg M d1 (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))))
    have hr2 := List.reverse_reverse ((List.finRange d2.n).map (fun i =>
      (d2.ws[i.val]'(Nat.lt_of_lt_of_eq i.isLt d2.ws_len.symm),
       barCompCfg M d2 (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))))
    exact hr1.symm.trans ((congrArg List.reverse heq).trans hr2)
  have hws : d1.ws = d2.ws := by
    apply List.ext_getElem (by rw [d1.ws_len, d2.ws_len, hn])
    intro k hk1 hk2
    have hlt1 : k < d1.n := by rw [<- d1.ws_len]; exact hk1
    have hlt2 : k < d2.n := Nat.lt_of_lt_of_eq hlt1 hn
    have hget := congrArg (fun xs : List (Prod PushdownSym M.Cfg) => xs[k]?) hrev
    rw [List.getElem?_eq_getElem (by simp [hlt1]),
      List.getElem?_eq_getElem (by simp [hlt2])] at hget
    have hget' := Option.some.inj hget
    simp only [List.getElem_map, List.getElem_finRange] at hget'
    exact congrArg Prod.fst hget'
  refine graphIso_of_decomp_eq d1 d2 hn hws (fun i => ?_)
  cases i with | mk iv hiv =>
  cases iv with
  | zero =>
      cases d1.init_iso with | intro i1 =>
      cases d2.init_iso with | intro i2 =>
      exact Nonempty.intro (GraphIso.trans i1 i2.symm)
  | succ k =>
      have hk1 : k < d1.n := Nat.lt_of_succ_lt_succ hiv
      have hk2 : k < d2.n := Nat.lt_of_lt_of_eq hk1 hn
      have hget := congrArg (fun xs : List (Prod PushdownSym M.Cfg) => xs[k]?) hrev
      rw [List.getElem?_eq_getElem (by simp [hk1]),
        List.getElem?_eq_getElem (by simp [hk2])] at hget
      have hget' := Option.some.inj hget
      simp only [List.getElem_map, List.getElem_finRange] at hget'
      have hq : Quotient.mk _ (barCompSubgraph g1 d1.comp (Fin.mk (k + 1) hiv) _) =
          Quotient.mk _ (barCompSubgraph g2 d2.comp
            (Fin.mk (k + 1) (Nat.lt_of_lt_of_eq hiv (congrArg (fun x => x + 1) hn))) _) :=
        congrArg (fun p : Prod PushdownSym M.Cfg => p.2.1) hget'
      exact Quotient.exact hq


private theorem eval_noInterGamma_iff {Sigma Gamma : Type} [FinAlpha Gamma]
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} :
    eval h (defaultValuation h) (noInterGammaFormula (Sigma := Sigma) (Gamma := Gamma)) <->
      forall u c v, h.edge u (liftBar (liftGamma c)) v ->
        (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v) := by
  unfold noInterGammaFormula
  simp only [eval_allNode, eval_imp, eval_bigOr, eval, Valuation.updN, ite_true,
    (by decide : Not ((0 : FVar) = 10)), ite_false, hasGammaEdgeH]
  constructor
  . intro h0 u c v he
    have h1 := h0 u v (Exists.intro c (And.intro (FinAlpha.mem_univ c) he))
    simpa only [eval_inPairV1_iff, eval_inPairV2_iff, eval_conj,
      ite_true, (by decide : Not ((0 : FVar) = 10)), ite_false] using h1
  . intro h0 u v hw; cases hw with | intro c hw => cases hw with | intro _ he =>
    have hv := h0 u c v he
    simp only [eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
      ite_true, (by decide : Not ((0 : FVar) = 10)), ite_false]
    exact hv

private theorem eval_pushInterGamma {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp)) (d2 : BarPushdownDecomp M (pairComp2 hp))
    (hnoO : forall u w v, h.edge u (liftBar (liftOmega w)) v ->
      (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v))
    (hG : forall u c v, h.edge u (liftBar (liftGamma c)) v ->
      ((pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v)) \/
      ((exists hu : pairV1 h u, (d1.comp (Subtype.mk u hu)).val = d1.n) /\
       (exists hv : pairV2 h v, (d2.comp (Subtype.mk v hv)).val = d2.n)) \/
      ((exists hv : pairV2 h u, (d2.comp (Subtype.mk u hv)).val = d2.n) /\
       (exists hu : pairV1 h v, (d1.comp (Subtype.mk v hu)).val = d1.n))) :
    letI := M.finGamma
    eval h (defaultValuation h) (pushInterGammaFormula (Sigma := Sigma) (Gamma := Gamma)) := by
  letI := M.finGamma
  unfold pushInterGammaFormula
  simp only [eval_allNode, eval_imp, eval_bigOr, eval, Valuation.updN, ite_true,
    (by decide : Not ((0 : FVar) = 10)), ite_false, hasGammaEdgeH]
  intro u v hw
  cases hw with | intro c hw =>
  have hv := hG u c v hw.2
  simp only [eval_conj, eval_inPairV1_iff, eval_inPairV2_iff,
    eval_predLast1_iff hp d1 hnoO, eval_predLast2_iff hp d2 hnoO,
    ite_true, (by decide : Not ((0 : FVar) = 10)), ite_false]
  exact hv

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
  . simp only [imp, FreeS]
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
      . simp only [conj, FreeS]
        rw [freeS_bigOr_empty (f := fun w' : PushdownSym => MSOFormula.edge (liftOmega w') 1 0) (fun _ => rfl),
          freeS_bigOr_empty (f := fun w' : PushdownSym => MSOFormula.edge (liftOmega w') 0 1) (fun _ => rfl)]
        rfl

private theorem fresh_topOmega_barBaseS {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (w : PushdownSym) (k : Nat) (hk : 0 < k) :
    Not (Membership.mem (AllS (mapEdge (liftBar (Gamma := Gamma))
      (topOmegaStrictFormula (Sigma := Sigma) (Gamma := Gamma) w))) (barBaseS M + k)) := by
  rw [allS_mapEdge]
  intro hm
  have h0 : barBaseS M + k = 0 := allS_topOmegaStrict_zero (Sigma := Sigma) (Gamma := Gamma) w _ hm
  exact absurd h0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_left k (barBaseS M))))

private theorem fresh_topOmegaSimple_barBaseS {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma)
    (w : PushdownSym) (k : Nat) (hk : 0 < k) :
    Not (Membership.mem (AllS (mapEdge (liftBar (Gamma := Gamma))
      (topOmegaFormula (Sigma := Sigma) (Gamma := Gamma) w))) (barBaseS M + k)) := by
  rw [allS_mapEdge]
  intro hm
  have h0 : barBaseS M + k = 0 := allS_topOmegaFormula_zero (Sigma := Sigma) (Gamma := Gamma) w _ hm
  exact absurd h0 (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk (Nat.le_add_left k (barBaseS M))))

private theorem barPushdownInstFormula_base {Sigma Gamma : Type}
    (M : MSOStorageType Sigma Gamma) (inst : PushdownInst M.Theta)
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)}
    (hev : evalClosed (barPushdownInstFormula M inst) h) :
    exists hp : IsPairGraph h,
      evalClosed (barPhiC M) (pairComp1 hp) /\
      evalClosed (barPhiC M) (pairComp2 hp) /\
      (forall u w v, h.edge u (liftBar (liftOmega w)) v ->
        (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v)) := by
  letI := M.finSigma
  letI := M.finGamma
  have hbase : eval h (defaultValuation h) (conj pairGraphFormula (conj
      (allSet (barBaseS M + 1) (imp (setEqPredFormula (barBaseS M + 1) predV1)
        (relativize (barBaseS M + 1) (mapEdge liftBar (barPhiC M)))))
      (conj (allSet (barBaseS M + 2) (imp (setEqPredFormula (barBaseS M + 2) predV2)
        (relativize (barBaseS M + 2) (mapEdge liftBar (barPhiC M)))))
        noInterOmegaFormula))) := by
    cases inst with
    | top _ => unfold barPushdownInstFormula evalClosed at hev; exact ((eval_conj _ _ _).mp hev).1
    | pop => unfold barPushdownInstFormula evalClosed at hev; exact ((eval_conj _ _ _).mp hev).1
    | push _ _ => unfold barPushdownInstFormula evalClosed at hev; exact ((eval_conj _ _ _).mp hev).1
  have h1a := (eval_conj _ _ _).mp hbase
  have h2a := (eval_conj _ _ _).mp h1a.2
  have h3a := (eval_conj _ _ _).mp h2a.2
  have hp := (evalClosed_pairGraphFormula_iff h).mp h1a.1
  have h1 := (eval_setEqRelativize_iff (pairV1 h) (isPairGraph_components hp).1
    (fun rho => eval_inPairV1_iff rho 0) (closed_mapEdge liftBar (barPhiC_closed M))
    (fresh_barBaseS_barPhiC M 1 Nat.zero_lt_one)).mp h2a.1
  have h2 := (eval_setEqRelativize_iff (pairV2 h) (isPairGraph_components hp).2.1
    (fun rho => eval_inPairV2_iff rho 0) (closed_mapEdge liftBar (barPhiC_closed M))
    (fresh_barBaseS_barPhiC M 2 (by decide))).mp h3a.1
  exact Exists.intro hp (And.intro
    ((pairComp1_mapEdge_liftBar_iff hp (barPhiC M) (barPhiC_closed M)).mp h1)
    (And.intro
      ((pairComp2_mapEdge_liftBar_iff hp (barPhiC M) (barPhiC_closed M)).mp h2)
      (eval_noInterOmega_iff.mp h3a.2)))

private noncomputable def pushLastZ {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp)) (d2 : BarPushdownDecomp M (pairComp2 hp))
    (u : h.V) : Prop :=
  (exists hu : pairV1 h u, (d1.comp (Subtype.mk u hu)).val = d1.n) \/
  (exists hv : pairV2 h u, (d2.comp (Subtype.mk u hv)).val = d2.n)

private theorem pushLastZ_ne {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp)) (d2 : BarPushdownDecomp M (pairComp2 hp)) :
    exists u : h.V, pushLastZ hp d1 d2 u := by
  cases d1.comp_nonempty (Fin.mk d1.n (Nat.lt_succ_self d1.n)) with | intro u hu =>
  exact Exists.intro u.1 (Or.inl (Exists.intro u.2 (congrArg Fin.val hu)))

private noncomputable def pushLastPairGraph {Sigma Gamma : Type}
    {M : MSOStorageType Sigma Gamma} {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)}
    (hp : IsPairGraph h) (d1 : BarPushdownDecomp M (pairComp1 hp))
    (d2 : BarPushdownDecomp M (pairComp2 hp)) : FinGraph Sigma (Sum Gamma Unit) where
  V := { u : h.V // pushLastZ hp d1 d2 u }
  finV := (h.inducedSubgraph (pushLastZ hp d1 d2) (pushLastZ_ne hp d1 d2)).finV
  edge u c v := h.edge u.1 (liftInstPair c) v.1
  loopless u c := h.loopless u.1 (liftInstPair c)
  label u := h.label u.1

private theorem pushLastPairGraph_eval {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp)) (d2 : BarPushdownDecomp M (pairComp2 hp))
    (hnoO : forall u w v, h.edge u (liftBar (liftOmega w)) v ->
      (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v))
    (theta : M.Theta)
    (hinst : eval h (defaultValuation h) (allSet (barBaseS M + 3)
      (imp (setEqPredFormula (barBaseS M + 3) (fun x => .disj (predLast1 x) (predLast2 x)))
        (relativize (barBaseS M + 3) (mapEdge liftInstPair (M.instFormula theta)))))) :
    evalClosed (M.instFormula theta) (pushLastPairGraph hp d1 d2) := by
  have hP_last : forall rho : Valuation h,
      eval h rho (.disj (predLast1 0) (predLast2 0)) <-> pushLastZ hp d1 d2 (rho.fn 0) := by
    intro rho
    dsimp only [eval]
    rw [eval_predLast1_iff hp d1 hnoO, eval_predLast2_iff hp d2 hnoO]
    rfl
  have hm := (eval_setEqRelativize_iff (pushLastZ hp d1 d2) (pushLastZ_ne hp d1 d2) hP_last
    (closed_mapEdge liftInstPair (M.inst_closed theta)) (fresh_barBaseS_inst M theta)).mp hinst
  have hm2 := mapEdge_eval_iff
    (f := (liftInstPair : Sum Gamma Unit -> Sum (GammaBar Gamma) Unit))
    (g := pushLastPairGraph hp d1 d2)
    (g' := h.inducedSubgraph (pushLastZ hp d1 d2) (pushLastZ_ne hp d1 d2))
    id id (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
    (M.instFormula theta) (defaultValuation (pushLastPairGraph hp d1 d2))
  exact hm2.mpr ((eval_closed_iff (closed_mapEdge liftInstPair (M.inst_closed theta)) _).mp hm)

private theorem pushLastPairGraph_isos {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp)) (d2 : BarPushdownDecomp M (pairComp2 hp))
    (hp_pair : IsPairGraph (pushLastPairGraph hp d1 d2)) :
    Nonempty (GraphIso (pairComp1 hp_pair)
      (barCompSubgraph (pairComp1 hp) d1.comp (Fin.mk d1.n (Nat.lt_succ_self d1.n))
        (d1.comp_nonempty (Fin.mk d1.n (Nat.lt_succ_self d1.n))))) /\
    Nonempty (GraphIso (pairComp2 hp_pair)
      (barCompSubgraph (pairComp2 hp) d2.comp (Fin.mk d2.n (Nat.lt_succ_self d2.n))
        (d2.comp_nonempty (Fin.mk d2.n (Nat.lt_succ_self d2.n))))) := by
  have hv1 : forall u : (pushLastPairGraph hp d1 d2).V,
      pairV1 (pushLastPairGraph hp d1 d2) u <-> pairV1 h u.1 := by
    intro u; constructor
    . intro h0; cases h0 with | intro v he => exact Exists.intro v.1 he
    . intro hu1
      cases d2.comp_nonempty (Fin.mk d2.n (Nat.lt_succ_self d2.n)) with | intro vtop hvtop =>
      have hvZ : pushLastZ hp d1 d2 vtop.1 :=
        Or.inr (Exists.intro vtop.2 (congrArg Fin.val hvtop))
      exact Exists.intro (Subtype.mk vtop.1 hvZ)
        ((isPairGraph_components hp).2.2.2 u.1 vtop.1 |>.mpr (And.intro hu1 vtop.2))
  have hv2 : forall u : (pushLastPairGraph hp d1 d2).V,
      pairV2 (pushLastPairGraph hp d1 d2) u <-> pairV2 h u.1 := by
    intro u; constructor
    . intro h0; cases h0 with | intro v he => exact Exists.intro v.1 he
    . intro hu2
      cases d1.comp_nonempty (Fin.mk d1.n (Nat.lt_succ_self d1.n)) with | intro utop hutop =>
      have huZ : pushLastZ hp d1 d2 utop.1 :=
        Or.inl (Exists.intro utop.2 (congrArg Fin.val hutop))
      exact Exists.intro (Subtype.mk utop.1 huZ)
        ((isPairGraph_components hp).2.2.2 utop.1 u.1 |>.mpr (And.intro utop.2 hu2))
  constructor
  . refine Nonempty.intro {
      toFun := fun x =>
        have hx1 : pairV1 h x.1.1 := (hv1 x.1).mp x.2
        have hcomp : d1.comp (Subtype.mk x.1.1 hx1) = Fin.mk d1.n (Nat.lt_succ_self d1.n) := by
          cases x.1.2 with
          | inl h1 => cases h1 with | intro _ heq => exact Fin.ext heq
          | inr h2 =>
              cases h2 with | intro hx2 _ =>
              exact False.elim ((isPairGraph_components hp).2.2.1 x.1.1 |>.2 (And.intro hx1 hx2))
        Subtype.mk (Subtype.mk x.1.1 hx1) hcomp
      invFun := fun y =>
        have hyZ : pushLastZ hp d1 d2 y.1.1 :=
          Or.inl (Exists.intro y.1.2 (congrArg Fin.val y.2))
        Subtype.mk (Subtype.mk y.1.1 hyZ) ((hv1 (Subtype.mk y.1.1 hyZ)).mpr y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun _ _ _ => Iff.rfl
      map_label := fun _ => rfl
    }
  . refine Nonempty.intro {
      toFun := fun x =>
        have hx2 : pairV2 h x.1.1 := (hv2 x.1).mp x.2
        have hcomp : d2.comp (Subtype.mk x.1.1 hx2) = Fin.mk d2.n (Nat.lt_succ_self d2.n) := by
          cases x.1.2 with
          | inl h1 =>
              cases h1 with | intro hx1 _ =>
              exact False.elim ((isPairGraph_components hp).2.2.1 x.1.1 |>.2 (And.intro hx1 hx2))
          | inr h2 => cases h2 with | intro _ heq => exact Fin.ext heq
        Subtype.mk (Subtype.mk x.1.1 hx2) hcomp
      invFun := fun y =>
        have hyZ : pushLastZ hp d1 d2 y.1.1 :=
          Or.inr (Exists.intro y.1.2 (congrArg Fin.val y.2))
        Subtype.mk (Subtype.mk y.1.1 hyZ) ((hv2 (Subtype.mk y.1.1 hyZ)).mpr y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_edge := fun _ _ _ => Iff.rfl
      map_label := fun _ => rfl
    }

private theorem eval_barTop {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp)) (d2 : BarPushdownDecomp M (pairComp2 hp))
    (w : PushdownSym) (hevt : evalClosed (barPushdownInstFormula M (.top w)) h) :
    Nonempty (GraphIso (pairComp1 hp) (pairComp2 hp)) /\ d1.n = d2.n /\
    evalClosed (topOmegaStrictFormula (Sigma := Sigma) (Gamma := Gamma) w) (pairComp1 hp) := by
  letI := M.finSigma; letI := M.finGamma
  unfold barPushdownInstFormula evalClosed at hevt
  have h1 := ((eval_conj _ _ _).mp hevt).2
  have h2 := ((eval_conj _ _ _).mp h1).2
  have h3 := (eval_conj _ _ _).mp h2
  cases (eval_dIsoFormula_iff (fun rho => eval_inPairV1_iff rho 0)
    (fun rho => eval_inPairV2_iff rho 10)).mp h3.1 with | intro diso =>
  have hiso12 : GraphIso (pairComp1 hp) (pairComp2 hp) := {
    toFun := diso.toFun
    invFun := diso.invFun
    left_inv := diso.left_inv
    right_inv := diso.right_inv
    map_edge := fun u c v => by
      cases c with
      | inl g_e => exact diso.map_gamma u v g_e
      | inr a => cases a with
        | inl w0 => exact diso.map_omega u v w0
        | inr _ =>
            exact Iff.intro (fun h0 => False.elim (d1.no_d _ _ h0))
              (fun h0 => False.elim (d2.no_d _ _ h0))
    map_label := fun u => diso.map_label u
  }
  have hn : d1.n = d2.n := (barPushdownDecomp_unique (d1.mapIso hiso12) d2).1
  have ht := (eval_setEqRelativize_iff (pairV1 h) (isPairGraph_components hp).1
    (fun rho => eval_inPairV1_iff rho 0) (closed_mapEdge liftBar (closed_topOmegaStrictFormula w))
    (fresh_topOmega_barBaseS M w 1 Nat.zero_lt_one)).mp h3.2
  exact And.intro (Nonempty.intro hiso12)
    (And.intro hn ((pairComp1_mapEdge_liftBar_iff hp _ (closed_topOmegaStrictFormula w)).mp ht))

private theorem eval_barPop {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp)) (d2 : BarPushdownDecomp M (pairComp2 hp))
    (hnoO : forall u w v, h.edge u (liftBar (liftOmega w)) v ->
      (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v))
    (hevp : evalClosed (barPushdownInstFormula M .pop) h) :
    exists hn1 : 0 < d1.n,
      Nonempty (GraphIso (barInitSubgraph (pairComp1 hp) d1 hn1) (pairComp2 hp)) /\
      d1.n = d2.n + 1 := by
  letI := M.finSigma; letI := M.finGamma
  unfold barPushdownInstFormula evalClosed at hevp
  have hdiso := ((eval_conj _ _ _).mp ((eval_conj _ _ _).mp hevp).2).2
  cases (eval_dIsoFormula_iff
    (P1 := fun x => exists hu : pairV1 h x, (d1.comp (Subtype.mk x hu)).val < d1.n)
    (P2 := pairV2 h)
    (fun rho => eval_predInit1_iff hp d1 hnoO rho 0)
    (fun rho => eval_inPairV2_iff rho 10)).mp hdiso with | intro diso =>
  have hn1 : 0 < d1.n := by
    cases (isPairGraph_components hp).2.1 with | intro v0 hv0 =>
    exact Nat.zero_lt_of_lt (diso.invFun (Subtype.mk v0 hv0)).2.2
  let s1 : BarPushdownDecomp M (barInitSubgraph (pairComp1 hp) d1 hn1) :=
    barInitDecomp (pairComp1 hp) d1 hn1
  have hiso12 : GraphIso (barInitSubgraph (pairComp1 hp) d1 hn1) (pairComp2 hp) := {
    toFun := fun u => diso.toFun (Subtype.mk u.1.1 (Exists.intro u.1.2 u.2))
    invFun := fun v => let u := diso.invFun v; Subtype.mk (Subtype.mk u.1 u.2.1) u.2.2
    left_inv := fun u => Subtype.ext (Subtype.ext (congrArg (fun x => x.1)
      (diso.left_inv (Subtype.mk u.1.1 (Exists.intro u.1.2 u.2)))))
    right_inv := fun v => diso.right_inv v
    map_edge := fun u c v => by
      cases c with
      | inl g_e =>
          exact diso.map_gamma (Subtype.mk u.1.1 (Exists.intro u.1.2 u.2))
            (Subtype.mk v.1.1 (Exists.intro v.1.2 v.2)) g_e
      | inr a => cases a with
        | inl w0 =>
            exact diso.map_omega (Subtype.mk u.1.1 (Exists.intro u.1.2 u.2))
              (Subtype.mk v.1.1 (Exists.intro v.1.2 v.2)) w0
        | inr _ =>
            exact Iff.intro (fun h0 => False.elim (s1.no_d _ _ h0))
              (fun h0 => False.elim (d2.no_d _ _ h0))
    map_label := fun u => diso.map_label (Subtype.mk u.1.1 (Exists.intro u.1.2 u.2))
  }
  have hn : s1.n = d2.n := (barPushdownDecomp_unique (s1.mapIso hiso12) d2).1
  dsimp only [s1, barInitDecomp] at hn
  exact Exists.intro hn1 (And.intro (Nonempty.intro hiso12) (by omega))

private theorem eval_barPush {Sigma Gamma : Type} {M : MSOStorageType Sigma Gamma}
    {h : FinGraph Sigma (Sum (GammaBar Gamma) Unit)} (hp : IsPairGraph h)
    (d1 : BarPushdownDecomp M (pairComp1 hp)) (d2 : BarPushdownDecomp M (pairComp2 hp))
    (hnoO : forall u w v, h.edge u (liftBar (liftOmega w)) v ->
      (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v))
    (w : PushdownSym) (theta : M.Theta)
    (hevps : evalClosed (barPushdownInstFormula M (.push w theta)) h) :
    exists hn2 : 0 < d2.n,
      Nonempty (GraphIso (pairComp1 hp) (barInitSubgraph (pairComp2 hp) d2 hn2)) /\
      d2.n = d1.n + 1 /\
      evalClosed (topOmegaFormula (Sigma := Sigma) (Gamma := Gamma) w) (pairComp2 hp) /\
      evalClosed (M.instFormula theta) (pushLastPairGraph hp d1 d2) := by
  letI := M.finSigma; letI := M.finGamma
  unfold barPushdownInstFormula evalClosed at hevps
  have h1 := ((eval_conj _ _ _).mp hevps).2
  have h2 := ((eval_conj _ _ _).mp h1).2
  have h3 := (eval_conj _ _ _).mp h2
  have h4 := (eval_conj _ _ _).mp h3.2
  have ht := (eval_setEqRelativize_iff (pairV2 h) (isPairGraph_components hp).2.1
    (fun rho => eval_inPairV2_iff rho 0) (closed_mapEdge liftBar (closed_topOmegaFormula w))
    (fresh_topOmegaSimple_barBaseS M w 2 (by decide))).mp h4.1
  have ht' := (pairComp2_mapEdge_liftBar_iff hp _ (closed_topOmegaFormula w)).mp ht
  cases (eval_topOmegaFormula_iff d2 w).mp ht' with | intro hn2 _ =>
  cases (eval_dIsoFormula_iff
    (P1 := pairV1 h)
    (P2 := fun x => exists hv : pairV2 h x, (d2.comp (Subtype.mk x hv)).val < d2.n)
    (fun rho => eval_inPairV1_iff rho 0)
    (fun rho => eval_predInit2_iff hp d2 hnoO rho 10)).mp h3.1 with | intro diso =>
  let s2 : BarPushdownDecomp M (barInitSubgraph (pairComp2 hp) d2 hn2) :=
    barInitDecomp (pairComp2 hp) d2 hn2
  have hiso12 : GraphIso (pairComp1 hp) (barInitSubgraph (pairComp2 hp) d2 hn2) := {
    toFun := fun u => let v := diso.toFun u; Subtype.mk (Subtype.mk v.1 v.2.1) v.2.2
    invFun := fun v => diso.invFun (Subtype.mk v.1.1 (Exists.intro v.1.2 v.2))
    left_inv := fun u => diso.left_inv u
    right_inv := fun v => Subtype.ext (Subtype.ext (congrArg (fun x => x.1)
      (diso.right_inv (Subtype.mk v.1.1 (Exists.intro v.1.2 v.2)))))
    map_edge := fun u c v => by
      cases c with
      | inl g_e => exact diso.map_gamma u v g_e
      | inr a => cases a with
        | inl w0 => exact diso.map_omega u v w0
        | inr _ =>
            exact Iff.intro (fun h0 => False.elim (d1.no_d _ _ h0))
              (fun h0 => False.elim (s2.no_d _ _ h0))
    map_label := fun u => diso.map_label u
  }
  have hn : d1.n = s2.n := (barPushdownDecomp_unique (d1.mapIso hiso12) s2).1
  dsimp only [s2, barInitDecomp] at hn
  exact Exists.intro hn2 (And.intro (Nonempty.intro hiso12)
    (And.intro (by omega) (And.intro ht' (pushLastPairGraph_eval hp d1 d2 hnoO theta h4.2))))

private def mkPushdownPairGraph {Sigma Gamma : Type}
    (g1 g2 : FinGraph Sigma (GammaBar Gamma))
    (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop)
    (gBwd : g2.V -> Gamma -> g1.V -> Prop) :
    FinGraph Sigma (Sum (GammaBar Gamma) Unit) where
  V := Sum g1.V g2.V
  finV := FinList.sum g1.finV g2.finV
  edge u c v := match u, c, v with
    | Sum.inl u1, Sum.inl c0, Sum.inl u2 => g1.edge u1 c0 u2
    | Sum.inr v1, Sum.inl c0, Sum.inr v2 => g2.edge v1 c0 v2
    | Sum.inl u1, Sum.inl (Sum.inl c0), Sum.inr v1 => gFwd u1 c0 v1
    | Sum.inr v1, Sum.inl (Sum.inl c0), Sum.inl u1 => gBwd v1 c0 u1
    | Sum.inl u1, Sum.inl (Sum.inr (Sum.inr ())), Sum.inr v1 => dRel u1 v1
    | Sum.inl _, Sum.inr (), Sum.inr _ => True
    | _, _, _ => False
  loopless u c := by
    cases u with
    | inl u1 => cases c with | inl c0 => exact g1.loopless u1 c0 | inr _ => exact False.elim
    | inr v1 => cases c with | inl c0 => exact g2.loopless v1 c0 | inr _ => exact False.elim
  label := Sum.elim g1.label g2.label

private theorem mkPushdownPairGraph_isPairGraph {Sigma Gamma : Type}
    (g1 g2 : FinGraph Sigma (GammaBar Gamma)) (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop) (gBwd : g2.V -> Gamma -> g1.V -> Prop) :
    IsPairGraph (mkPushdownPairGraph g1 g2 dRel gFwd gBwd) := by
  refine Exists.intro (fun x => match x with | Sum.inl _ => True | Sum.inr _ => False)
    (Exists.intro (fun x => match x with | Sum.inl _ => False | Sum.inr _ => True)
      (And.intro (Exists.intro (Sum.inl g1.finV.nonempty_witness) True.intro)
        (And.intro (Exists.intro (Sum.inr g2.finV.nonempty_witness) True.intro)
          (And.intro
            (fun x => by
              cases x with
              | inl _ => exact And.intro (Or.inl True.intro) (fun h => h.2)
              | inr _ => exact And.intro (Or.inr True.intro) (fun h => h.1))
            (fun u v => by
              cases u <;> cases v <;> exact Iff.intro
                (fun h => by first | exact And.intro True.intro True.intro | exact False.elim h)
                (fun h => by
                  first | exact True.intro | exact False.elim h.1 | exact False.elim h.2))))))

private theorem mkPushdownPairGraph_pairV1_inl {Sigma Gamma : Type}
    (g1 g2 : FinGraph Sigma (GammaBar Gamma)) (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop) (gBwd : g2.V -> Gamma -> g1.V -> Prop) (u1 : g1.V) :
    pairV1 (mkPushdownPairGraph g1 g2 dRel gFwd gBwd) (Sum.inl u1) :=
  Exists.intro (Sum.inr g2.finV.nonempty_witness) True.intro

private theorem mkPushdownPairGraph_pairV1_inr {Sigma Gamma : Type}
    (g1 g2 : FinGraph Sigma (GammaBar Gamma)) (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop) (gBwd : g2.V -> Gamma -> g1.V -> Prop) (v1 : g2.V) :
    Not (pairV1 (mkPushdownPairGraph g1 g2 dRel gFwd gBwd) (Sum.inr v1)) := by
  intro h; cases h with | intro y hy => cases y <;> exact hy

private theorem mkPushdownPairGraph_pairV2_inr {Sigma Gamma : Type}
    (g1 g2 : FinGraph Sigma (GammaBar Gamma)) (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop) (gBwd : g2.V -> Gamma -> g1.V -> Prop) (v1 : g2.V) :
    pairV2 (mkPushdownPairGraph g1 g2 dRel gFwd gBwd) (Sum.inr v1) :=
  Exists.intro (Sum.inl g1.finV.nonempty_witness) True.intro

private theorem mkPushdownPairGraph_pairV2_inl {Sigma Gamma : Type}
    (g1 g2 : FinGraph Sigma (GammaBar Gamma)) (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop) (gBwd : g2.V -> Gamma -> g1.V -> Prop) (u1 : g1.V) :
    Not (pairV2 (mkPushdownPairGraph g1 g2 dRel gFwd gBwd) (Sum.inl u1)) := by
  intro h; cases h with | intro x hx => cases x <;> exact hx

private noncomputable def mkPushdownPairGraph_iso1 {Sigma Gamma : Type}
    (g1 g2 : FinGraph Sigma (GammaBar Gamma)) (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop) (gBwd : g2.V -> Gamma -> g1.V -> Prop)
    (hp : IsPairGraph (mkPushdownPairGraph g1 g2 dRel gFwd gBwd)) :
    GraphIso (pairComp1 hp) g1 where
  toFun u := match h : u.1 with
    | Sum.inl u1 => u1
    | Sum.inr v1 =>
        False.elim (mkPushdownPairGraph_pairV1_inr g1 g2 dRel gFwd gBwd v1
          (Eq.mp (congrArg (pairV1 _) h) u.2))
  invFun u1 := Subtype.mk (Sum.inl u1) (mkPushdownPairGraph_pairV1_inl g1 g2 dRel gFwd gBwd u1)
  left_inv u := by
    cases u with | mk x hx => cases x with
    | inl u1 => rfl
    | inr v1 => exact False.elim (mkPushdownPairGraph_pairV1_inr g1 g2 dRel gFwd gBwd v1 hx)
  right_inv _ := rfl
  map_edge u c v := by
    cases u with | mk ux hux => cases ux with
    | inr v1 => exact False.elim (mkPushdownPairGraph_pairV1_inr g1 g2 dRel gFwd gBwd v1 hux)
    | inl u1 =>
        cases v with | mk vx hvx => cases vx with
        | inr v2 => exact False.elim (mkPushdownPairGraph_pairV1_inr g1 g2 dRel gFwd gBwd v2 hvx)
        | inl u2 => exact Iff.rfl
  map_label u := by
    cases u with | mk ux hux => cases ux with
    | inr v1 => exact False.elim (mkPushdownPairGraph_pairV1_inr g1 g2 dRel gFwd gBwd v1 hux)
    | inl u1 => rfl

private noncomputable def mkPushdownPairGraph_iso2 {Sigma Gamma : Type}
    (g1 g2 : FinGraph Sigma (GammaBar Gamma)) (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop) (gBwd : g2.V -> Gamma -> g1.V -> Prop)
    (hp : IsPairGraph (mkPushdownPairGraph g1 g2 dRel gFwd gBwd)) :
    GraphIso (pairComp2 hp) g2 where
  toFun v := match h : v.1 with
    | Sum.inr v1 => v1
    | Sum.inl u1 =>
        False.elim (mkPushdownPairGraph_pairV2_inl g1 g2 dRel gFwd gBwd u1
          (Eq.mp (congrArg (pairV2 _) h) v.2))
  invFun v1 := Subtype.mk (Sum.inr v1) (mkPushdownPairGraph_pairV2_inr g1 g2 dRel gFwd gBwd v1)
  left_inv v := by
    cases v with | mk x hx => cases x with
    | inl u1 => exact False.elim (mkPushdownPairGraph_pairV2_inl g1 g2 dRel gFwd gBwd u1 hx)
    | inr v1 => rfl
  right_inv _ := rfl
  map_edge u c v := by
    cases u with | mk ux hux => cases ux with
    | inl u1 => exact False.elim (mkPushdownPairGraph_pairV2_inl g1 g2 dRel gFwd gBwd u1 hux)
    | inr v1 =>
        cases v with | mk vx hvx => cases vx with
        | inl u2 => exact False.elim (mkPushdownPairGraph_pairV2_inl g1 g2 dRel gFwd gBwd u2 hvx)
        | inr v2 => exact Iff.rfl
  map_label v := by
    cases v with | mk vx hvx => cases vx with
    | inl u1 => exact False.elim (mkPushdownPairGraph_pairV2_inl g1 g2 dRel gFwd gBwd u1 hvx)
    | inr v1 => rfl

private theorem mkPushdownPairGraph_noInterOmega {Sigma Gamma : Type}
    (g1 g2 : FinGraph Sigma (GammaBar Gamma)) (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop) (gBwd : g2.V -> Gamma -> g1.V -> Prop) :
    let h := mkPushdownPairGraph g1 g2 dRel gFwd gBwd
    forall u w v, h.edge u (liftBar (liftOmega w)) v ->
      (pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v) := by
  intro h u w v he
  cases u with
  | inl u1 =>
      cases v with
      | inl u2 => exact Or.inl (And.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u1)
          (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u2))
      | inr _ => exact False.elim he
  | inr v1 =>
      cases v with
      | inl _ => exact False.elim he
      | inr v2 => exact Or.inr (And.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v1)
          (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v2))

private theorem mkPushdownPairGraph_noInterGamma {Sigma Gamma : Type} [FinAlpha Gamma]
    (g1 g2 : FinGraph Sigma (GammaBar Gamma)) (dRel : g1.V -> g2.V -> Prop) :
    let h := mkPushdownPairGraph g1 g2 dRel (fun _ _ _ => False) (fun _ _ _ => False)
    eval h (defaultValuation h) (noInterGammaFormula (Sigma := Sigma) (Gamma := Gamma)) := by
  refine eval_noInterGamma_iff.mpr (fun u c v he => ?_)
  cases u with
  | inl u1 =>
      cases v with
      | inl u2 => exact Or.inl (And.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u1)
          (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u2))
      | inr _ => exact False.elim he
  | inr v1 =>
      cases v with
      | inl _ => exact False.elim he
      | inr v2 => exact Or.inr (And.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v1)
          (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v2))

private theorem mkPushdownPairGraph_basePair {Sigma Gamma : Type}
    (M : MSOStorageType Sigma Gamma) {g1 g2 : FinGraph Sigma (GammaBar Gamma)}
    (hg1 : evalClosed (barPhiC M) g1) (hg2 : evalClosed (barPhiC M) g2)
    (dRel : g1.V -> g2.V -> Prop)
    (gFwd : g1.V -> Gamma -> g2.V -> Prop) (gBwd : g2.V -> Gamma -> g1.V -> Prop) :
    let h := mkPushdownPairGraph g1 g2 dRel gFwd gBwd
    letI := M.finSigma; letI := M.finGamma
    eval h (defaultValuation h) (conj pairGraphFormula (conj
      (allSet (barBaseS M + 1) (imp (setEqPredFormula (barBaseS M + 1) predV1)
        (relativize (barBaseS M + 1) (mapEdge liftBar (barPhiC M)))))
      (conj (allSet (barBaseS M + 2) (imp (setEqPredFormula (barBaseS M + 2) predV2)
        (relativize (barBaseS M + 2) (mapEdge liftBar (barPhiC M)))))
        noInterOmegaFormula))) := by
  letI := M.finSigma; letI := M.finGamma
  let h := mkPushdownPairGraph g1 g2 dRel gFwd gBwd
  have hp := mkPushdownPairGraph_isPairGraph g1 g2 dRel gFwd gBwd
  have iso1 := mkPushdownPairGraph_iso1 g1 g2 dRel gFwd gBwd hp
  have iso2 := mkPushdownPairGraph_iso2 g1 g2 dRel gFwd gBwd hp
  rw [eval_conj, eval_conj, eval_conj]
  refine And.intro ((evalClosed_pairGraphFormula_iff h).mpr hp) (And.intro ?_ (And.intro ?_ ?_))
  . exact (eval_setEqRelativize_iff (pairV1 h) (isPairGraph_components hp).1
      (fun rho => eval_inPairV1_iff rho 0) (closed_mapEdge liftBar (barPhiC_closed M))
      (fresh_barBaseS_barPhiC M 1 Nat.zero_lt_one)).mpr
      ((pairComp1_mapEdge_liftBar_iff hp (barPhiC M) (barPhiC_closed M)).mpr
        ((graphIso_evalClosed_iff iso1 (barPhiC_closed M)).mpr hg1))
  . exact (eval_setEqRelativize_iff (pairV2 h) (isPairGraph_components hp).2.1
      (fun rho => eval_inPairV2_iff rho 0) (closed_mapEdge liftBar (barPhiC_closed M))
      (fresh_barBaseS_barPhiC M 2 (by decide))).mpr
      ((pairComp2_mapEdge_liftBar_iff hp (barPhiC M) (barPhiC_closed M)).mpr
        ((graphIso_evalClosed_iff iso2 (barPhiC_closed M)).mpr hg2))
  . exact eval_noInterOmega_iff.mpr (mkPushdownPairGraph_noInterOmega g1 g2 dRel gFwd gBwd)

private theorem mkPushdownPairGraph_dIso {Sigma Gamma : Type} [FinAlpha Sigma] [FinAlpha Gamma]
    {g1 g2 : FinGraph Sigma (GammaBar Gamma)}
    {dRel : g1.V -> g2.V -> Prop}
    {gFwd : g1.V -> Gamma -> g2.V -> Prop} {gBwd : g2.V -> Gamma -> g1.V -> Prop}
    {U1 U2 : FVar -> MSOFormula Sigma (Sum (GammaBar Gamma) Unit)}
    {Q1 Q2 : (mkPushdownPairGraph g1 g2 dRel gFwd gBwd).V -> Prop}
    (hU1 : forall rho : Valuation (mkPushdownPairGraph g1 g2 dRel gFwd gBwd),
      eval (mkPushdownPairGraph g1 g2 dRel gFwd gBwd) rho (U1 0) <-> Q1 (rho.fn 0))
    (hU2 : forall rho : Valuation (mkPushdownPairGraph g1 g2 dRel gFwd gBwd),
      eval (mkPushdownPairGraph g1 g2 dRel gFwd gBwd) rho (U2 10) <-> Q2 (rho.fn 10))
    (hnoD1 : forall u1 u2 : g1.V, Not (g1.edge u1 dBarLabel u2))
    (hnoD2 : forall v1 v2 : g2.V, Not (g2.edge v1 dBarLabel v2))
    (hQ1 : forall v2 : g2.V, Not (Q1 (Sum.inr v2)))
    (hQ2 : forall u1 : g1.V, Not (Q2 (Sum.inl u1)))
    (toF : { u1 : g1.V // Q1 (Sum.inl u1) } -> { v2 : g2.V // Q2 (Sum.inr v2) })
    (invF : { v2 : g2.V // Q2 (Sum.inr v2) } -> { u1 : g1.V // Q1 (Sum.inl u1) })
    (hleft : forall u, invF (toF u) = u) (hright : forall v, toF (invF v) = v)
    (hlab : forall u, g2.label (toF u).1 = g1.label u.1)
    (hedge : forall u c v, g1.edge u.1 c v.1 <-> g2.edge (toF u).1 c (toF v).1)
    (hd : forall u1 v2, dRel u1 v2 <->
      exists (hu : Q1 (Sum.inl u1)) (_ : Q2 (Sum.inr v2)), (toF (Subtype.mk u1 hu)).1 = v2) :
    eval (mkPushdownPairGraph g1 g2 dRel gFwd gBwd)
      (defaultValuation (mkPushdownPairGraph g1 g2 dRel gFwd gBwd)) (dIsoFormula U1 U2) := by
  refine (eval_dIsoFormula_iff hU1 hU2).mpr (Nonempty.intro {
    toFun := fun u => match hu : u.1 with
      | Sum.inl u1 =>
          let v := toF (Subtype.mk u1 (Eq.mp (congrArg Q1 hu) u.2))
          Subtype.mk (Sum.inr v.1) v.2
      | Sum.inr v1 => False.elim (hQ1 v1 (Eq.mp (congrArg Q1 hu) u.2))
    invFun := fun v => match hv : v.1 with
      | Sum.inr v2 =>
          let u := invF (Subtype.mk v2 (Eq.mp (congrArg Q2 hv) v.2))
          Subtype.mk (Sum.inl u.1) u.2
      | Sum.inl u1 => False.elim (hQ2 u1 (Eq.mp (congrArg Q2 hv) v.2))
    left_inv := fun u => by
      cases u with | mk ux hux => cases ux with
      | inr v1 => exact False.elim (hQ1 v1 hux)
      | inl u1 =>
          apply Subtype.ext
          exact congrArg Sum.inl (congrArg Subtype.val (hleft (Subtype.mk u1 hux)))
    right_inv := fun v => by
      cases v with | mk vx hvx => cases vx with
      | inl u1 => exact False.elim (hQ2 u1 hvx)
      | inr v2 =>
          apply Subtype.ext
          exact congrArg Sum.inr (congrArg Subtype.val (hright (Subtype.mk v2 hvx)))
    d_iff := fun u v => by
      dsimp only [mkPushdownPairGraph, dPairEdge, dBarLabel]
      cases u with
      | inl u1 =>
          cases v with
          | inl u2 =>
              exact Iff.intro (fun he => False.elim (hnoD1 u1 u2 he)) (fun h0 => by
                cases h0 with | intro _ h0 => cases h0 with | intro _ heq => cases heq)
          | inr v2 =>
              refine (hd u1 v2).trans (Iff.intro ?_ ?_)
              . intro h0; cases h0 with | intro hu h0 => cases h0 with | intro hv heq =>
                exact Exists.intro hu (Exists.intro hv (congrArg Sum.inr heq))
              . intro h0; cases h0 with | intro hu h0 => cases h0 with | intro hv heq =>
                exact Exists.intro hu (Exists.intro hv (Sum.inr.inj heq))
      | inr v1 =>
          cases v with
          | inl u2 =>
              exact Iff.intro (fun he => False.elim he) (fun h0 => by
                cases h0 with | intro hv1 _ => exact False.elim (hQ1 v1 hv1))
          | inr v2 =>
              exact Iff.intro (fun he => False.elim (hnoD2 v1 v2 he)) (fun h0 => by
                cases h0 with | intro hv1 _ => exact False.elim (hQ1 v1 hv1))
    map_label := fun u => by
      cases u with | mk ux hux => cases ux with
      | inr v1 => exact False.elim (hQ1 v1 hux)
      | inl u1 => exact hlab (Subtype.mk u1 hux)
    map_gamma := fun u u' c => by
      cases u with | mk ux hux => cases ux with
      | inr v1 => exact False.elim (hQ1 v1 hux)
      | inl u1 =>
          cases u' with | mk ux' hux' => cases ux' with
          | inr v2 => exact False.elim (hQ1 v2 hux')
          | inl u2 => exact hedge (Subtype.mk u1 hux) (Sum.inl c) (Subtype.mk u2 hux')
    map_omega := fun u u' w0 => by
      cases u with | mk ux hux => cases ux with
      | inr v1 => exact False.elim (hQ1 v1 hux)
      | inl u1 =>
          cases u' with | mk ux' hux' => cases ux' with
          | inr v2 => exact False.elim (hQ1 v2 hux')
          | inl u2 => exact hedge (Subtype.mk u1 hux) (liftOmega w0) (Subtype.mk u2 hux')
  })

/-- Explicit `MSOStorageType Sigma (GammaBar Gamma)` implementing Engelfriet-Vogler `bar(P)(M)`. -/
noncomputable def barPushdownStorage {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    MSOStorageType Sigma (GammaBar Gamma) :=
  letI := M.finSigma
  letI := M.decSigma
  letI := M.finGamma
  letI := M.decGamma
  {
    finSigma := M.finSigma
    decSigma := M.decSigma
    finGamma := inferInstance
    decGamma := inferInstance
    phi_c := barPhiC M
    phi_c_closed := barPhiC_closed M
    g_in := barPushdownGIn M
    g_in_valid := barPushdownGIn_valid M
    Theta := PushdownInst M.Theta
    finTheta := inferInstance
    decTheta := inferInstance
    instFormula := barPushdownInstFormula M
    inst_closed := barPushdownInstFormula_closed M
    inst_valid := fun t h hev => by
      cases barPushdownInstFormula_base M t hev with | intro hp hrest =>
      exact Exists.intro hp (And.intro hrest.1 hrest.2.1)
    inst_exclusive := fun t1 t2 h hne hev1 hev2 => by
      letI := M.decTheta
      have hne' : Not (t1 = t2) := bne_iff_ne.mp hne
      have hbase := barPushdownInstFormula_base M t1 hev1
      cases hbase with | intro hp hrest =>
      cases (evalClosed_barPhiC_iff M (pairComp1 hp)).mp hrest.1 with | intro d1 =>
      cases (evalClosed_barPhiC_iff M (pairComp2 hp)).mp hrest.2.1 with | intro d2 =>
      have hnoO := hrest.2.2
      cases t1 with
      | top w1 =>
          have g1 := eval_barTop hp d1 d2 w1 hev1
          cases t2 with
          | top w2 =>
              have g2 := eval_barTop hp d1 d2 w2 hev2
              have ht1 := g1.2.2; have ht2 := g2.2.2
              rw [eval_topOmegaStrictFormula_iff d1 w1] at ht1
              rw [eval_topOmegaStrictFormula_iff d1 w2] at ht2
              cases ht1 with
              | inl h10 =>
                  cases ht2 with
                  | inl h20 => exact hne' (congrArg PushdownInst.top (h10.2.trans h20.2.symm))
                  | inr h2p => exact False.elim (Nat.ne_of_gt h2p.1 h10.1)
              | inr h1p =>
                  cases ht2 with
                  | inl h20 => exact False.elim (Nat.ne_of_gt h1p.1 h20.1)
                  | inr h2p => exact hne' (congrArg PushdownInst.top (h1p.2.symm.trans h2p.2))
          | pop =>
              have g2 := eval_barPop hp d1 d2 hnoO hev2
              have h1 := g1.2.1; have h2 := g2.2.2; omega
          | push w2 th2 =>
              cases eval_barPush hp d1 d2 hnoO w2 th2 hev2 with | intro _ g2 =>
              have h1 := g1.2.1; have h2 := g2.2.1; omega
      | pop =>
          have g1 := eval_barPop hp d1 d2 hnoO hev1
          cases t2 with
          | top w2 =>
              have g2 := eval_barTop hp d1 d2 w2 hev2
              have h1 := g1.2.2; have h2 := g2.2.1; omega
          | pop => exact hne' rfl
          | push w2 th2 =>
              cases eval_barPush hp d1 d2 hnoO w2 th2 hev2 with | intro _ g2 =>
              have h1 := g1.2.2; have h2 := g2.2.1; omega
      | push w1 th1 =>
          cases eval_barPush hp d1 d2 hnoO w1 th1 hev1 with | intro _ g1 =>
          cases t2 with
          | top w2 =>
              have g2 := eval_barTop hp d1 d2 w2 hev2
              have h1 := g1.2.1; have h2 := g2.2.1; omega
          | pop =>
              have g2 := eval_barPop hp d1 d2 hnoO hev2
              have h1 := g1.2.1; have h2 := g2.2.2; omega
          | push w2 th2 =>
              cases eval_barPush hp d1 d2 hnoO w2 th2 hev2 with | intro _ g2 =>
              have hw_eq : w1 = w2 := by
                cases (eval_topOmegaFormula_iff d2 w1).mp g1.2.2.1 with | intro _ hw1 =>
                cases (eval_topOmegaFormula_iff d2 w2).mp g2.2.2.1 with | intro _ hw2 =>
                exact hw1.symm.trans hw2
              subst hw_eq
              have hth : th1 != th2 :=
                bne_iff_ne.mpr (fun h => hne' (congrArg (PushdownInst.push w1) h))
              exact M.inst_exclusive th1 th2 (pushLastPairGraph hp d1 d2) hth
                g1.2.2.2 g2.2.2.2
  }

private theorem pushLastPairGraph_fwd_eval {Sigma Gamma : Type}
    {M : MSOStorageType Sigma Gamma}
    {g1 g2 : FinGraph Sigma (GammaBar Gamma)}
    (d1 : BarPushdownDecomp M g1) (d2 : BarPushdownDecomp M g2)
    {h_t : FinGraph Sigma (Sum Gamma Unit)} (hp_t : IsPairGraph h_t)
    (isoLast1 : GraphIso (barCompSubgraph g1 d1.comp (Fin.mk d1.n (Nat.lt_succ_self d1.n))
      (d1.comp_nonempty (Fin.mk d1.n (Nat.lt_succ_self d1.n)))) (pairComp1 hp_t))
    (isoLast2 : GraphIso (barCompSubgraph g2 d2.comp (Fin.mk d2.n (Nat.lt_succ_self d2.n))
      (d2.comp_nonempty (Fin.mk d2.n (Nat.lt_succ_self d2.n)))) (pairComp2 hp_t))
    (dRel : g1.V -> g2.V -> Prop) (theta : M.Theta) (hev_t : evalClosed (M.instFormula theta) h_t) :
    let gFwd : g1.V -> Gamma -> g2.V -> Prop := fun u1 c v2 =>
      exists (hu : d1.comp u1 = Fin.mk d1.n (Nat.lt_succ_self d1.n))
        (hv : d2.comp v2 = Fin.mk d2.n (Nat.lt_succ_self d2.n)),
        h_t.edge (isoLast1.toFun (Subtype.mk u1 hu)).1 (Sum.inl c)
          (isoLast2.toFun (Subtype.mk v2 hv)).1
    let gBwd : g2.V -> Gamma -> g1.V -> Prop := fun v2 c u1 =>
      exists (hv : d2.comp v2 = Fin.mk d2.n (Nat.lt_succ_self d2.n))
        (hu : d1.comp u1 = Fin.mk d1.n (Nat.lt_succ_self d1.n)),
        h_t.edge (isoLast2.toFun (Subtype.mk v2 hv)).1 (Sum.inl c)
          (isoLast1.toFun (Subtype.mk u1 hu)).1
    let h := mkPushdownPairGraph g1 g2 dRel gFwd gBwd
    eval h (defaultValuation h) (allSet (barBaseS M + 3)
      (imp (setEqPredFormula (barBaseS M + 3) (fun x => .disj (predLast1 x) (predLast2 x)))
        (relativize (barBaseS M + 3) (mapEdge liftInstPair (M.instFormula theta))))) := by
  intro gFwd gBwd h
  let hp := mkPushdownPairGraph_isPairGraph g1 g2 dRel gFwd gBwd
  let d1p : BarPushdownDecomp M (pairComp1 hp) :=
    d1.mapIso (mkPushdownPairGraph_iso1 g1 g2 dRel gFwd gBwd hp).symm
  let d2p : BarPushdownDecomp M (pairComp2 hp) :=
    d2.mapIso (mkPushdownPairGraph_iso2 g1 g2 dRel gFwd gBwd hp).symm
  have hnoO := mkPushdownPairGraph_noInterOmega g1 g2 dRel gFwd gBwd
  have hP_last : forall rho : Valuation h,
      eval h rho (.disj (predLast1 0) (predLast2 0)) <-> pushLastZ hp d1p d2p (rho.fn 0) := by
    intro rho; dsimp only [eval]
    rw [eval_predLast1_iff hp d1p hnoO, eval_predLast2_iff hp d2p hnoO]
    rfl
  refine (eval_setEqRelativize_iff (pushLastZ hp d1p d2p) (pushLastZ_ne hp d1p d2p)
    hP_last (closed_mapEdge liftInstPair (M.inst_closed theta))
    (fresh_barBaseS_inst M theta)).mpr ?_
  open Classical in
  let toFun : h_t.V -> { u : h.V // pushLastZ hp d1p d2p u } := fun x =>
    if hx1 : pairV1 h_t x then
      let u1 := isoLast1.invFun (Subtype.mk x hx1)
      Subtype.mk (Sum.inl u1.1)
        (Or.inl (Exists.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u1.1)
          (congrArg Fin.val u1.2)))
    else
      have hx2 : pairV2 h_t x := by
        cases (isPairGraph_components hp_t).2.2.1 x |>.1 with
        | inl h1 => exact False.elim (hx1 h1)
        | inr h2 => exact h2
      let v2 := isoLast2.invFun (Subtype.mk x hx2)
      Subtype.mk (Sum.inr v2.1)
        (Or.inr (Exists.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v2.1)
          (congrArg Fin.val v2.2)))
  let invFun : { u : h.V // pushLastZ hp d1p d2p u } -> h_t.V := fun y =>
    match hy : y.1 with
    | Sum.inl u1 =>
        have hu : d1.comp u1 = Fin.mk d1.n (Nat.lt_succ_self d1.n) := by
          cases Eq.mp (congrArg (pushLastZ hp d1p d2p) hy) y.2 with
          | inl h1 => exact Fin.ext h1.2
          | inr h2 => exact False.elim (mkPushdownPairGraph_pairV2_inl _ _ _ _ _ u1 h2.1)
        (isoLast1.toFun (Subtype.mk u1 hu)).1
    | Sum.inr v2 =>
        have hv : d2.comp v2 = Fin.mk d2.n (Nat.lt_succ_self d2.n) := by
          cases Eq.mp (congrArg (pushLastZ hp d1p d2p) hy) y.2 with
          | inl h1 => exact False.elim (mkPushdownPairGraph_pairV1_inr _ _ _ _ _ v2 h1.1)
          | inr h2 => exact Fin.ext h2.2
        (isoLast2.toFun (Subtype.mk v2 hv)).1
  have hri1 : forall (x : h_t.V) (hx : pairV1 h_t x),
      (isoLast1.toFun (isoLast1.invFun (Subtype.mk x hx : (pairComp1 hp_t).V))).1 = x :=
    fun x hx => congrArg Subtype.val (isoLast1.right_inv (Subtype.mk x hx : (pairComp1 hp_t).V))
  have hri2 : forall (x : h_t.V) (hx : pairV2 h_t x),
      (isoLast2.toFun (isoLast2.invFun (Subtype.mk x hx : (pairComp2 hp_t).V))).1 = x :=
    fun x hx => congrArg Subtype.val (isoLast2.right_inv (Subtype.mk x hx : (pairComp2 hp_t).V))
  have hri1' : forall (x : h_t.V) (hx : pairV1 h_t x)
      (hw : d1.comp (isoLast1.invFun (Subtype.mk x hx : (pairComp1 hp_t).V)).1 =
        Fin.mk d1.n (Nat.lt_succ_self d1.n)),
      (isoLast1.toFun (Subtype.mk
        (isoLast1.invFun (Subtype.mk x hx : (pairComp1 hp_t).V)).1 hw)).1 = x := by
    intro x hx hw
    have hs : Subtype.mk (isoLast1.invFun (Subtype.mk x hx : (pairComp1 hp_t).V)).1 hw =
        isoLast1.invFun (Subtype.mk x hx : (pairComp1 hp_t).V) := Subtype.ext rfl
    rw [hs]; exact hri1 x hx
  have hri2' : forall (x : h_t.V) (hx : pairV2 h_t x)
      (hw : d2.comp (isoLast2.invFun (Subtype.mk x hx : (pairComp2 hp_t).V)).1 =
        Fin.mk d2.n (Nat.lt_succ_self d2.n)),
      (isoLast2.toFun (Subtype.mk
        (isoLast2.invFun (Subtype.mk x hx : (pairComp2 hp_t).V)).1 hw)).1 = x := by
    intro x hx hw
    have hs : Subtype.mk (isoLast2.invFun (Subtype.mk x hx : (pairComp2 hp_t).V)).1 hw =
        isoLast2.invFun (Subtype.mk x hx : (pairComp2 hp_t).V) := Subtype.ext rfl
    rw [hs]; exact hri2 x hx
  have hm := mapEdge_eval_iff
    (f := (liftInstPair : Sum Gamma Unit -> Sum (GammaBar Gamma) Unit))
    (g := h_t) (g' := h.inducedSubgraph (pushLastZ hp d1p d2p) (pushLastZ_ne hp d1p d2p))
    toFun invFun
    (fun u => by
      dsimp only [toFun, invFun]
      by_cases hu1 : pairV1 h_t u
      . rw [my_dite_pos hu1]
        exact hri1 u hu1
      . rw [my_dite_neg hu1]
        have hu2 : pairV2 h_t u := by
          cases (isPairGraph_components hp_t).2.2.1 u |>.1 with
          | inl h1 => exact False.elim (hu1 h1)
          | inr h2 => exact h2
        exact hri2 u hu2)
    (fun y => by
      cases y with | mk yx hyx => cases yx with
      | inl u1 =>
          dsimp only [invFun, toFun]
          have hu : d1.comp u1 = Fin.mk d1.n (Nat.lt_succ_self d1.n) := by
            cases hyx with
            | inl h1 => exact Fin.ext h1.2
            | inr h2 => exact False.elim (mkPushdownPairGraph_pairV2_inl _ _ _ _ _ u1 h2.1)
          have hx1 : pairV1 h_t (isoLast1.toFun (Subtype.mk u1 hu)).1 :=
            (isoLast1.toFun (Subtype.mk u1 hu)).2
          rw [my_dite_pos hx1]
          apply Subtype.ext
          exact congrArg (fun x => Sum.inl x.1) (isoLast1.left_inv (Subtype.mk u1 hu))
      | inr v2 =>
          dsimp only [invFun, toFun]
          have hv : d2.comp v2 = Fin.mk d2.n (Nat.lt_succ_self d2.n) := by
            cases hyx with
            | inl h1 => exact False.elim (mkPushdownPairGraph_pairV1_inr _ _ _ _ _ v2 h1.1)
            | inr h2 => exact Fin.ext h2.2
          have hx2 : pairV2 h_t (isoLast2.toFun (Subtype.mk v2 hv)).1 :=
            (isoLast2.toFun (Subtype.mk v2 hv)).2
          have hx1 : Not (pairV1 h_t (isoLast2.toFun (Subtype.mk v2 hv)).1) :=
            fun h1 => (isPairGraph_components hp_t).2.2.1 _ |>.2 (And.intro h1 hx2)
          rw [my_dite_neg hx1]
          apply Subtype.ext
          exact congrArg (fun x => Sum.inr x.1) (isoLast2.left_inv (Subtype.mk v2 hv)))
    (fun u => by
      dsimp only [toFun]
      by_cases hu1 : pairV1 h_t u
      . rw [my_dite_pos hu1]
        have hl := isoLast1.map_label (isoLast1.invFun (Subtype.mk u hu1 : (pairComp1 hp_t).V))
        change h_t.label (isoLast1.toFun (isoLast1.invFun (Subtype.mk u hu1 : (pairComp1 hp_t).V))).1 =
          g1.label (isoLast1.invFun (Subtype.mk u hu1 : (pairComp1 hp_t).V)).1 at hl
        rw [hri1 u hu1] at hl
        exact hl.symm
      . rw [my_dite_neg hu1]
        have hu2 : pairV2 h_t u := by
          cases (isPairGraph_components hp_t).2.2.1 u |>.1 with
          | inl h1 => exact False.elim (hu1 h1)
          | inr h2 => exact h2
        have hl := isoLast2.map_label (isoLast2.invFun (Subtype.mk u hu2 : (pairComp2 hp_t).V))
        change h_t.label (isoLast2.toFun (isoLast2.invFun (Subtype.mk u hu2 : (pairComp2 hp_t).V))).1 =
          g2.label (isoLast2.invFun (Subtype.mk u hu2 : (pairComp2 hp_t).V)).1 at hl
        rw [hri2 u hu2] at hl
        exact hl.symm)
    (fun u c v => by
      dsimp only [toFun, FinGraph.inducedSubgraph]
      by_cases hu1 : pairV1 h_t u <;> by_cases hv1 : pairV1 h_t v
      . rw [my_dite_pos hu1, my_dite_pos hv1]
        cases c with
        | inl c0 =>
            have he := isoLast1.map_edge (isoLast1.invFun (Subtype.mk u hu1 : (pairComp1 hp_t).V)) c0
              (isoLast1.invFun (Subtype.mk v hv1 : (pairComp1 hp_t).V))
            change g1.edge _ (Sum.inl c0) _ <->
              h_t.edge (isoLast1.toFun (isoLast1.invFun (Subtype.mk u hu1 : (pairComp1 hp_t).V))).1 (Sum.inl c0)
                (isoLast1.toFun (isoLast1.invFun (Subtype.mk v hv1 : (pairComp1 hp_t).V))).1 at he
            rw [hri1 u hu1, hri1 v hv1] at he
            exact he
        | inr a =>
            cases a
            exact Iff.intro (fun he => False.elim he) (fun he => by
              have hv2 := ((isPairGraph_components hp_t).2.2.2 u v |>.mp he).2
              exact False.elim ((isPairGraph_components hp_t).2.2.1 v |>.2 (And.intro hv1 hv2)))
      . rw [my_dite_pos hu1, my_dite_neg hv1]
        have hv2 : pairV2 h_t v := by
          cases (isPairGraph_components hp_t).2.2.1 v |>.1 with
          | inl h1 => exact False.elim (hv1 h1)
          | inr h2 => exact h2
        cases c with
        | inl c0 =>
            constructor
            . intro he
              cases he with | intro wu hhe => cases hhe with | intro wv hhe =>
              rw [hri1' u hu1 wu, hri2' v hv2 wv] at hhe
              exact hhe
            . intro he
              refine Exists.intro (isoLast1.invFun (Subtype.mk u hu1 : (pairComp1 hp_t).V)).2
                (Exists.intro (isoLast2.invFun (Subtype.mk v hv2 : (pairComp2 hp_t).V)).2 ?_)
              rw [hri1' u hu1 (isoLast1.invFun (Subtype.mk u hu1 : (pairComp1 hp_t).V)).2,
                hri2' v hv2 (isoLast2.invFun (Subtype.mk v hv2 : (pairComp2 hp_t).V)).2]
              exact he
        | inr a =>
            cases a
            exact Iff.intro
              (fun _ => (isPairGraph_components hp_t).2.2.2 u v |>.mpr (And.intro hu1 hv2))
              (fun _ => True.intro)
      . rw [my_dite_neg hu1, my_dite_pos hv1]
        have hu2 : pairV2 h_t u := by
          cases (isPairGraph_components hp_t).2.2.1 u |>.1 with
          | inl h1 => exact False.elim (hu1 h1)
          | inr h2 => exact h2
        cases c with
        | inl c0 =>
            constructor
            . intro he
              cases he with | intro wu hhe => cases hhe with | intro wv hhe =>
              rw [hri2' u hu2 wu, hri1' v hv1 wv] at hhe
              exact hhe
            . intro he
              refine Exists.intro (isoLast2.invFun (Subtype.mk u hu2 : (pairComp2 hp_t).V)).2
                (Exists.intro (isoLast1.invFun (Subtype.mk v hv1 : (pairComp1 hp_t).V)).2 ?_)
              rw [hri2' u hu2 (isoLast2.invFun (Subtype.mk u hu2 : (pairComp2 hp_t).V)).2,
                hri1' v hv1 (isoLast1.invFun (Subtype.mk v hv1 : (pairComp1 hp_t).V)).2]
              exact he
        | inr a =>
            cases a
            exact Iff.intro (fun he => False.elim he) (fun he => by
              have hu1' := ((isPairGraph_components hp_t).2.2.2 u v |>.mp he).1
              exact False.elim (hu1 hu1'))
      . rw [my_dite_neg hu1, my_dite_neg hv1]
        have hu2 : pairV2 h_t u := by
          cases (isPairGraph_components hp_t).2.2.1 u |>.1 with
          | inl h1 => exact False.elim (hu1 h1)
          | inr h2 => exact h2
        have hv2 : pairV2 h_t v := by
          cases (isPairGraph_components hp_t).2.2.1 v |>.1 with
          | inl h1 => exact False.elim (hv1 h1)
          | inr h2 => exact h2
        cases c with
        | inl c0 =>
            have he := isoLast2.map_edge (isoLast2.invFun (Subtype.mk u hu2 : (pairComp2 hp_t).V)) c0
              (isoLast2.invFun (Subtype.mk v hv2 : (pairComp2 hp_t).V))
            change g2.edge _ (Sum.inl c0) _ <->
              h_t.edge (isoLast2.toFun (isoLast2.invFun (Subtype.mk u hu2 : (pairComp2 hp_t).V))).1 (Sum.inl c0)
                (isoLast2.toFun (isoLast2.invFun (Subtype.mk v hv2 : (pairComp2 hp_t).V))).1 at he
            rw [hri2 u hu2, hri2 v hv2] at he
            exact he
        | inr a =>
            cases a
            exact Iff.intro (fun he => False.elim he) (fun he => by
              have hu1' := ((isPairGraph_components hp_t).2.2.2 u v |>.mp he).1
              exact False.elim (hu1 hu1')))
    (M.instFormula theta) (defaultValuation h_t)
  exact (eval_closed_iff (closed_mapEdge liftInstPair (M.inst_closed theta)) _).mp (hm.mp hev_t)

/-- Storage isomorphism between `pushdownStorage M.toStorageType` and
`(barPushdownStorage M).toStorageType`. -/
noncomputable def barPushdownStorage_iso {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    StorageIso (pushdownStorage M.toStorageType) (barPushdownStorage M).toStorageType where
  eCfg := {
    toFun := fun xs => Subtype.mk (Quotient.mk _ (stackToGraph M xs)) (stackToGraph_valid M xs)
    invFun := fun c =>
      let g := Classical.choose (Quotient.exists_rep c.1)
      have hg : evalClosed (barPhiC M) g := by
        let q : AbstractGraph Sigma (GammaBar Gamma) := c.1
        have hq : Quotient.mk _ g = q := Classical.choose_spec (Quotient.exists_rep q)
        have hc : evalAbs (barPhiC M) (barPhiC_closed M) q := c.2
        rw [<- hq] at hc
        exact hc
      let d := Classical.choice ((evalClosed_barPhiC_iff M g).mp hg)
      decompToStack d
    left_inv := fun xs => by
      dsimp only
      let c : (barPushdownStorage M).Cfg :=
        Subtype.mk (Quotient.mk _ (stackToGraph M xs)) (stackToGraph_valid M xs)
      let g := Classical.choose (Quotient.exists_rep c.1)
      have hq : Quotient.mk _ g = Quotient.mk _ (stackToGraph M xs) :=
        Classical.choose_spec (Quotient.exists_rep c.1)
      cases Quotient.exact hq with | intro iso =>
      have hg : evalClosed (barPhiC M) g := by
        let q : AbstractGraph Sigma (GammaBar Gamma) :=
          Quotient.mk (graphIsoSetoid Sigma (GammaBar Gamma)) (stackToGraph M xs)
        have hq' : Quotient.mk _ g = q := hq
        have hc : evalAbs (barPhiC M) (barPhiC_closed M) q := c.2
        rw [<- hq'] at hc
        exact hc
      let d := Classical.choice ((evalClosed_barPhiC_iff M g).mp hg)
      exact (decompToStack_iso_eq iso d (stackToGraph_decomp M xs)).trans
        (decompToStack_stackToGraph M xs)
    right_inv := fun c => by
      dsimp only
      apply Subtype.ext
      let g := Classical.choose (Quotient.exists_rep c.1)
      let q : AbstractGraph Sigma (GammaBar Gamma) := c.1
      have hq : Quotient.mk _ g = q := Classical.choose_spec (Quotient.exists_rep q)
      have hg : evalClosed (barPhiC M) g := by
        have hc : evalAbs (barPhiC M) (barPhiC_closed M) q := c.2
        rw [<- hq] at hc
        exact hc
      let d := Classical.choice ((evalClosed_barPhiC_iff M g).mp hg)
      have heq : decompToStack (stackToGraph_decomp M (decompToStack d)) = decompToStack d :=
        decompToStack_stackToGraph M (decompToStack d)
      exact (Quotient.sound (decompToStack_inj (stackToGraph_decomp M (decompToStack d)) d heq)).trans hq
  }
  eTheta := { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  map_init := by
    dsimp only [pushdownStorage, MSOStorageType.toStorageType, barPushdownStorage]
    apply Subtype.ext
    apply Quotient.sound
    have heq : decompToStack (stackToGraph_decomp M []) = decompToStack (barPushdownGIn_decomp M) := by
      rw [decompToStack_stackToGraph]
      unfold decompToStack barPushdownGIn_decomp; rfl
    exact decompToStack_inj (stackToGraph_decomp M []) (barPushdownGIn_decomp M) heq
  map_m inst xs1 xs2 := by
    letI := M.finSigma; letI := M.finGamma
    let g1 := stackToGraph M xs1; let g2 := stackToGraph M xs2
    let d1 := stackToGraph_decomp M xs1; let d2 := stackToGraph_decomp M xs2
    have hstk1 : decompToStack d1 = xs1 := decompToStack_stackToGraph M xs1
    have hstk2 : decompToStack d2 = xs2 := decompToStack_stackToGraph M xs2
    have hg1 : evalClosed (barPhiC M) g1 := stackToGraph_valid M xs1
    have hg2 : evalClosed (barPhiC M) g2 := stackToGraph_valid M xs2
    dsimp only [barPushdownStorage, MSOStorageType.toStorageType, id]
    constructor
    . intro hm
      cases inst with
      | top w =>
          cases hm.1
          let h := mkPushdownPairGraph g1 g1 (fun u v => u = v)
            (fun _ _ _ => False) (fun _ _ _ => False)
          have hp := mkPushdownPairGraph_isPairGraph g1 g1 (fun u v => u = v)
            (fun _ _ _ => False) (fun _ _ _ => False)
          have iso1 := mkPushdownPairGraph_iso1 g1 g1 (fun u v => u = v)
            (fun _ _ _ => False) (fun _ _ _ => False) hp
          have iso2 := mkPushdownPairGraph_iso2 g1 g1 (fun u v => u = v)
            (fun _ _ _ => False) (fun _ _ _ => False) hp
          refine Exists.intro h (And.intro ?_ (Exists.intro hp
            (And.intro (Quotient.sound (Nonempty.intro iso1))
              (Quotient.sound (Nonempty.intro iso2)))))
          unfold barPushdownInstFormula evalClosed
          dsimp only [id]
          refine (eval_conj _ _ _).mpr (And.intro (mkPushdownPairGraph_basePair M hg1 hg1 _ _ _) ?_)
          rw [eval_conj, eval_conj]
          refine And.intro (mkPushdownPairGraph_noInterGamma g1 g1 _) (And.intro ?_ ?_)
          . refine mkPushdownPairGraph_dIso (fun rho => eval_inPairV1_iff rho 0)
              (fun rho => eval_inPairV2_iff rho 10) d1.no_d d1.no_d
              (mkPushdownPairGraph_pairV1_inr _ _ _ _ _)
              (mkPushdownPairGraph_pairV2_inl _ _ _ _ _)
              (fun u => Subtype.mk u.1 (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ u.1))
              (fun v => Subtype.mk v.1 (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ v.1))
              (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
              (fun u1 v2 => Iff.intro
                (fun he => Exists.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u1)
                  (Exists.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v2) he))
                (fun h0 => by cases h0 with | intro _ h0 => cases h0 with | intro _ he => exact he))
          . refine (eval_setEqRelativize_iff (pairV1 h) (isPairGraph_components hp).1
              (fun rho => eval_inPairV1_iff rho 0)
              (closed_mapEdge liftBar (closed_topOmegaStrictFormula w))
              (fresh_topOmega_barBaseS M w 1 Nat.zero_lt_one)).mpr ?_
            refine (pairComp1_mapEdge_liftBar_iff hp _ (closed_topOmegaStrictFormula w)).mpr ?_
            refine (graphIso_evalClosed_iff iso1 (closed_topOmegaStrictFormula w)).mpr ?_
            rw [eval_topOmegaStrictFormula_iff d1 w]
            cases xs1 with
            | nil => exact Or.inl (And.intro rfl hm.2.symm)
            | cons p rest =>
                have hpw : p.1 = w := hm.2
                dsimp only [d1, stackToGraph_decomp]
                refine Or.inr (Exists.intro (Nat.zero_lt_succ rest.length) ?_)
                simp [hpw]
      | pop =>
          cases hm with | intro p hxs1 =>
          have hn1 : 0 < d1.n := by dsimp only [d1, stackToGraph_decomp]; rw [hxs1]; simp
          have hsub_stk : decompToStack (barInitDecomp g1 d1 hn1) = decompToStack d2 := by
            have hs := decompToStack_succ d1 hn1
            rw [hstk1] at hs
            have hcons := (List.cons.inj (hxs1.symm.trans hs)).2
            exact hcons.symm.trans hstk2.symm
          have hiso_init : GraphIso (barInitSubgraph g1 d1 hn1) g2 :=
            Classical.choice (decompToStack_inj (barInitDecomp g1 d1 hn1) d2 hsub_stk)
          let dRel : g1.V -> g2.V -> Prop := fun u1 v2 =>
            exists hu : (d1.comp u1).val < d1.n, hiso_init.toFun (Subtype.mk u1 hu) = v2
          let h := mkPushdownPairGraph g1 g2 dRel (fun _ _ _ => False) (fun _ _ _ => False)
          have hp := mkPushdownPairGraph_isPairGraph g1 g2 dRel
            (fun _ _ _ => False) (fun _ _ _ => False)
          let iso1 := mkPushdownPairGraph_iso1 g1 g2 dRel
            (fun _ _ _ => False) (fun _ _ _ => False) hp
          let iso2 := mkPushdownPairGraph_iso2 g1 g2 dRel
            (fun _ _ _ => False) (fun _ _ _ => False) hp
          have hnoO := mkPushdownPairGraph_noInterOmega g1 g2 dRel
            (fun _ _ _ => False) (fun _ _ _ => False)
          let d1p : BarPushdownDecomp M (pairComp1 hp) := d1.mapIso iso1.symm
          refine Exists.intro h (And.intro ?_ (Exists.intro hp
            (And.intro (Quotient.sound (Nonempty.intro iso1))
              (Quotient.sound (Nonempty.intro iso2)))))
          unfold barPushdownInstFormula evalClosed
          dsimp only [id]
          refine (eval_conj _ _ _).mpr (And.intro (mkPushdownPairGraph_basePair M hg1 hg2 _ _ _) ?_)
          rw [eval_conj]
          refine And.intro (mkPushdownPairGraph_noInterGamma g1 g2 _) ?_
          have hlt1 : forall {u1 : g1.V} {hu : pairV1 h (Sum.inl u1)},
              (d1p.comp (Subtype.mk (Sum.inl u1) hu)).val < d1p.n -> (d1.comp u1).val < d1.n :=
            fun hlt => hlt
          have hlt1' : forall {u1 : g1.V} {hu : pairV1 h (Sum.inl u1)},
              (d1.comp u1).val < d1.n -> (d1p.comp (Subtype.mk (Sum.inl u1) hu)).val < d1p.n :=
            fun hlt => hlt
          refine mkPushdownPairGraph_dIso
            (Q1 := fun x => exists hu : pairV1 h x, (d1p.comp (Subtype.mk x hu)).val < d1p.n)
            (Q2 := pairV2 h)
            (fun rho => eval_predInit1_iff hp d1p hnoO rho 0)
            (fun rho => eval_inPairV2_iff rho 10) d1.no_d d2.no_d
            (fun v2 hv => mkPushdownPairGraph_pairV1_inr _ _ _ _ _ v2 hv.1)
            (mkPushdownPairGraph_pairV2_inl _ _ _ _ _)
            (fun u => Subtype.mk (hiso_init.toFun (Subtype.mk u.1 (hlt1 u.2.2)))
              (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ _))
            (fun v => let u := hiso_init.invFun v.1
              Subtype.mk u.1 (Exists.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u.1) (hlt1' u.2)))
            (fun u => Subtype.ext (congrArg (fun x : (barInitSubgraph g1 d1 hn1).V => x.1)
              (hiso_init.left_inv (Subtype.mk u.1 (hlt1 u.2.2)))))
            (fun v => Subtype.ext (hiso_init.right_inv v.1))
            (fun u => hiso_init.map_label (Subtype.mk u.1 (hlt1 u.2.2)))
            (fun u c v => hiso_init.map_edge (Subtype.mk u.1 (hlt1 u.2.2)) c
              (Subtype.mk v.1 (hlt1 v.2.2)))
            (fun u1 v2 => Iff.intro
              (fun h0 => by cases h0 with | intro hu heq =>
                exact Exists.intro (Exists.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u1) (hlt1' hu))
                  (Exists.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v2) heq))
              (fun h0 => by cases h0 with | intro hu h0 => cases h0 with | intro _ heq =>
                exact Exists.intro (hlt1 hu.2) heq))
      | push w theta =>
          cases hm with | intro c' hm_t =>
          cases hm_t.1 with | intro h_t hev_t =>
          cases hev_t.2 with | intro hp_t hqs_t =>
          have hxs2 := hm_t.2
          have hn2 : 0 < d2.n := by dsimp only [d2, stackToGraph_decomp]; rw [hxs2]; simp
          have hsub_stk : decompToStack d1 = decompToStack (barInitDecomp g2 d2 hn2) := by
            have hs := decompToStack_succ d2 hn2
            rw [hstk2] at hs
            exact hstk1.trans (List.cons.inj (hxs2.symm.trans hs)).2
          have hiso_init : GraphIso g1 (barInitSubgraph g2 d2 hn2) :=
            Classical.choice (decompToStack_inj d1 (barInitDecomp g2 d2 hn2) hsub_stk)
          let last1 := barCompSubgraph g1 d1.comp (Fin.mk d1.n (Nat.lt_succ_self d1.n))
            (d1.comp_nonempty (Fin.mk d1.n (Nat.lt_succ_self d1.n)))
          let last2 := barCompSubgraph g2 d2.comp (Fin.mk d2.n (Nat.lt_succ_self d2.n))
            (d2.comp_nonempty (Fin.mk d2.n (Nat.lt_succ_self d2.n)))
          have hqlast1 : Quotient.mk (graphIsoSetoid Sigma Gamma) last1 =
              Quotient.mk (graphIsoSetoid Sigma Gamma) (pairComp1 hp_t) := by
            have ht := congrArg (fun p : M.Cfg => p.1) (topCell_decompToStack d1)
            rw [hstk1] at ht; exact ht.symm.trans hqs_t.1.symm
          have hqlast2 : Quotient.mk (graphIsoSetoid Sigma Gamma) last2 =
              Quotient.mk (graphIsoSetoid Sigma Gamma) (pairComp2 hp_t) := by
            have ht := congrArg (fun p : M.Cfg => p.1) (topCell_decompToStack d2)
            rw [hstk2] at ht
            have hcell : (pushdownTopCell M.toStorageType xs2).2.1 = c'.1 := by
              rw [hxs2]; rfl
            exact ht.symm.trans (hcell.trans hqs_t.2.symm)
          have isoLast1 : GraphIso last1 (pairComp1 hp_t) := Classical.choice (Quotient.exact hqlast1)
          have isoLast2 : GraphIso last2 (pairComp2 hp_t) := Classical.choice (Quotient.exact hqlast2)
          let dRel : g1.V -> g2.V -> Prop := fun u1 v2 => (hiso_init.toFun u1).1 = v2
          let gFwd : g1.V -> Gamma -> g2.V -> Prop := fun u1 c v2 =>
            exists (hu : d1.comp u1 = Fin.mk d1.n (Nat.lt_succ_self d1.n))
              (hv : d2.comp v2 = Fin.mk d2.n (Nat.lt_succ_self d2.n)),
              h_t.edge (isoLast1.toFun (Subtype.mk u1 hu)).1 (Sum.inl c)
                (isoLast2.toFun (Subtype.mk v2 hv)).1
          let gBwd : g2.V -> Gamma -> g1.V -> Prop := fun v2 c u1 =>
            exists (hv : d2.comp v2 = Fin.mk d2.n (Nat.lt_succ_self d2.n))
              (hu : d1.comp u1 = Fin.mk d1.n (Nat.lt_succ_self d1.n)),
              h_t.edge (isoLast2.toFun (Subtype.mk v2 hv)).1 (Sum.inl c)
                (isoLast1.toFun (Subtype.mk u1 hu)).1
          let h := mkPushdownPairGraph g1 g2 dRel gFwd gBwd
          have hp := mkPushdownPairGraph_isPairGraph g1 g2 dRel gFwd gBwd
          let iso1 := mkPushdownPairGraph_iso1 g1 g2 dRel gFwd gBwd hp
          let iso2 := mkPushdownPairGraph_iso2 g1 g2 dRel gFwd gBwd hp
          have hnoO := mkPushdownPairGraph_noInterOmega g1 g2 dRel gFwd gBwd
          let d1p : BarPushdownDecomp M (pairComp1 hp) := d1.mapIso iso1.symm
          let d2p : BarPushdownDecomp M (pairComp2 hp) := d2.mapIso iso2.symm
          refine Exists.intro h (And.intro ?_ (Exists.intro hp
            (And.intro (Quotient.sound (Nonempty.intro iso1))
              (Quotient.sound (Nonempty.intro iso2)))))
          unfold barPushdownInstFormula evalClosed
          dsimp only [id]
          refine (eval_conj _ _ _).mpr (And.intro (mkPushdownPairGraph_basePair M hg1 hg2 _ _ _) ?_)
          rw [eval_conj, eval_conj, eval_conj]
          refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
          . refine eval_pushInterGamma hp d1p d2p hnoO (fun u c v he => ?_)
            cases u with
            | inl u1 => cases v with
              | inl u2 => exact Or.inl (Or.inl (And.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u1)
                  (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u2)))
              | inr v2 =>
                  cases he with | intro hu hhe => cases hhe with | intro hv _ =>
                  refine Or.inr (Or.inl (And.intro
                    (Exists.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u1) (congrArg Fin.val hu))
                    (Exists.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v2) (congrArg Fin.val hv))))
            | inr v1 => cases v with
              | inl u2 =>
                  cases he with | intro hv hhe => cases hhe with | intro hu _ =>
                  refine Or.inr (Or.inr (And.intro
                    (Exists.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v1) (congrArg Fin.val hv))
                    (Exists.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u2) (congrArg Fin.val hu))))
              | inr v2 => exact Or.inl (Or.inr (And.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v1)
                  (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v2)))
          . have hlt2 : forall {v2 : g2.V} {hv : pairV2 h (Sum.inr v2)},
                (d2p.comp (Subtype.mk (Sum.inr v2) hv)).val < d2p.n -> (d2.comp v2).val < d2.n :=
              fun hlt => hlt
            have hlt2' : forall {v2 : g2.V} {hv : pairV2 h (Sum.inr v2)},
                (d2.comp v2).val < d2.n -> (d2p.comp (Subtype.mk (Sum.inr v2) hv)).val < d2p.n :=
              fun hlt => hlt
            refine mkPushdownPairGraph_dIso
              (Q1 := pairV1 h)
              (Q2 := fun x => exists hv : pairV2 h x, (d2p.comp (Subtype.mk x hv)).val < d2p.n)
              (fun rho => eval_inPairV1_iff rho 0)
              (fun rho => eval_predInit2_iff hp d2p hnoO rho 10) d1.no_d d2.no_d
              (mkPushdownPairGraph_pairV1_inr _ _ _ _ _)
              (fun u1 hu => mkPushdownPairGraph_pairV2_inl _ _ _ _ _ u1 hu.1)
              (fun u => Subtype.mk (hiso_init.toFun u.1).1
                (Exists.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ _)
                  (hlt2' (hiso_init.toFun u.1).2)))
              (fun v => Subtype.mk (hiso_init.invFun (Subtype.mk v.1 (hlt2 v.2.2)))
                (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ _))
              (fun u => Subtype.ext (hiso_init.left_inv u.1))
              (fun v => Subtype.ext (congrArg (fun x : (barInitSubgraph g2 d2 hn2).V => x.1)
                (hiso_init.right_inv (Subtype.mk v.1 (hlt2 v.2.2)))))
              (fun u => hiso_init.map_label u.1)
              (fun u c v => hiso_init.map_edge u.1 c v.1)
              (fun u1 v2 => Iff.intro
                (fun he => Exists.intro (mkPushdownPairGraph_pairV1_inl _ _ _ _ _ u1)
                  (Exists.intro (Exists.intro (mkPushdownPairGraph_pairV2_inr _ _ _ _ _ v2)
                    (hlt2' (by rw [<- he]; exact (hiso_init.toFun u1).2))) he))
                (fun h0 => by cases h0 with | intro _ h0 => cases h0 with | intro _ he => exact he))
          . refine (eval_setEqRelativize_iff (pairV2 h) (isPairGraph_components hp).2.1
              (fun rho => eval_inPairV2_iff rho 0)
              (closed_mapEdge liftBar (closed_topOmegaFormula w))
              (fresh_topOmegaSimple_barBaseS M w 2 (by decide))).mpr ?_
            refine (pairComp2_mapEdge_liftBar_iff hp _ (closed_topOmegaFormula w)).mpr ?_
            refine (graphIso_evalClosed_iff iso2 (closed_topOmegaFormula w)).mpr ?_
            rw [eval_topOmegaFormula_iff d2 w]
            refine Exists.intro hn2 ?_
            have hopt :
                Option.some (d2.ws[d2.n - 1]'(by rw [d2.ws_len]; exact Nat.sub_lt hn2 Nat.zero_lt_one)) =
                Option.some w := by
              rw [<- List.getElem?_eq_getElem (by rw [d2.ws_len]; exact Nat.sub_lt hn2 Nat.zero_lt_one)]
              dsimp only [d2, stackToGraph_decomp]
              rw [hxs2]
              simp
            exact Option.some.inj hopt
          . exact pushLastPairGraph_fwd_eval d1 d2 hp_t isoLast1 isoLast2 dRel theta hev_t.1
    . intro hm
      cases hm with | intro h hm =>
      cases hm with | intro hev hrest =>
      cases hrest with | intro hp hqs =>
      cases Quotient.exact hqs.1 with | intro iso1 =>
      cases Quotient.exact hqs.2 with | intro iso2 =>
      have hbase := barPushdownInstFormula_base M inst hev
      cases hbase with | intro _ hbase' =>
      have hnoO := hbase'.2.2
      let d1p : BarPushdownDecomp M (pairComp1 hp) := d1.mapIso iso1.symm
      let d2p : BarPushdownDecomp M (pairComp2 hp) := d2.mapIso iso2.symm
      cases inst with
      | top w =>
          have g12 := eval_barTop hp d1p d2p w hev
          cases g12.1 with | intro hiso12 =>
          have heq_stk : xs1 = xs2 := by
            have h12 := decompToStack_iso_eq hiso12 d1p d2p
            rw [decompToStack_mapIso, hstk1, decompToStack_mapIso, hstk2] at h12
            exact h12
          have ht1 := (graphIso_evalClosed_iff iso1 (closed_topOmegaStrictFormula w)).mp g12.2.2
          rw [eval_topOmegaStrictFormula_iff d1 w] at ht1
          refine And.intro heq_stk ?_
          cases hxs1 : xs1 with
          | nil =>
              cases ht1 with
              | inl h0 => exact h0.2.symm
              | inr hpos =>
                  have h0 : 0 < 0 := by simpa [d1, stackToGraph_decomp, hxs1] using hpos.1
                  exact False.elim (Nat.lt_irrefl 0 h0)
          | cons p rest =>
              cases ht1 with
              | inl h0 =>
                  have h0' : (p :: rest).length = 0 := by
                    simpa [d1, stackToGraph_decomp, hxs1] using h0.1
                  cases h0'
              | inr hpos =>
                  have hopt :
                      Option.some (d1.ws[d1.n - 1]'(by rw [d1.ws_len]; exact Nat.sub_lt hpos.1 Nat.zero_lt_one)) =
                      Option.some p.1 := by
                    rw [<- List.getElem?_eq_getElem (by rw [d1.ws_len]; exact Nat.sub_lt hpos.1 Nat.zero_lt_one)]
                    dsimp only [d1, stackToGraph_decomp]
                    rw [hxs1]
                    simp
                  exact (Option.some.inj hopt).symm.trans hpos.2
      | pop =>
          cases eval_barPop hp d1p d2p hnoO hev with | intro hn1 g12 =>
          cases g12.1 with | intro hiso12 =>
          let s1 := barInitDecomp (pairComp1 hp) d1p hn1
          have hrest : decompToStack s1 = xs2 := by
            have he := decompToStack_iso_eq hiso12 s1 d2p
            rw [decompToStack_mapIso, hstk2] at he; exact he
          have hs := decompToStack_succ d1p hn1
          rw [decompToStack_mapIso, hstk1] at hs
          dsimp only [s1] at hrest
          rw [hrest] at hs
          exact Exists.intro _ hs
      | push w theta =>
          cases eval_barPush hp d1p d2p hnoO w theta hev with | intro hn2p g12 =>
          cases g12.1 with | intro hiso12 =>
          let s2 := barInitDecomp (pairComp2 hp) d2p hn2p
          have hrest : decompToStack s2 = xs1 := by
            have he := decompToStack_iso_eq hiso12 d1p s2
            rw [decompToStack_mapIso, hstk1] at he; exact he.symm
          have hw2p := ((eval_topOmegaFormula_iff d2p w).mp g12.2.2.1).2
          have hs := decompToStack_succ d2p hn2p
          rw [decompToStack_mapIso, hstk2] at hs
          dsimp only [s2] at hrest
          rw [hrest, hw2p] at hs
          let c' : M.Cfg := Subtype.mk
            (Quotient.mk _ (barCompSubgraph (pairComp2 hp) d2p.comp (Fin.mk d2p.n (Nat.lt_succ_self d2p.n))
              (d2p.comp_nonempty (Fin.mk d2p.n (Nat.lt_succ_self d2p.n)))))
            (d2p.comp_valid (Fin.mk d2p.n (Nat.lt_succ_self d2p.n)))
          have hev_pair := g12.2.2.2
          have hp_pair := (M.inst_valid theta (pushLastPairGraph hp d1p d2p) hev_pair).1
          have hisos := pushLastPairGraph_isos hp d1p d2p hp_pair
          have htop1 : (pushdownTopCell M.toStorageType xs1).2.1 =
              Quotient.mk _ (barCompSubgraph (pairComp1 hp) d1p.comp
                (Fin.mk d1p.n (Nat.lt_succ_self d1p.n))
                (d1p.comp_nonempty (Fin.mk d1p.n (Nat.lt_succ_self d1p.n)))) := by
            have ht := congrArg (fun p : M.Cfg => p.1) (topCell_decompToStack d1p)
            rw [decompToStack_mapIso, hstk1] at ht; exact ht
          refine Exists.intro c' (And.intro (Exists.intro (pushLastPairGraph hp d1p d2p)
            (And.intro hev_pair (Exists.intro hp_pair (And.intro
              ((Quotient.sound hisos.1).trans htop1.symm)
              (Quotient.sound hisos.2))))) hs)

/-- Theorem 7.5: the pushdown operator `P` preserves MSO-expressibility of storage types. -/
theorem thm7_5_pushdown_bet {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta)
    (hexp : IsMSOExpressibleStorage S) :
    IsMSOExpressibleStorage (pushdownStorage S) := by
  cases hexp with | intro Sigma h1 =>
  cases h1 with | intro Gamma h2 =>
  cases h2 with | intro M h3 =>
  cases h3 with | intro iso =>
  exact Exists.intro Sigma (Exists.intro (GammaBar Gamma)
    (Exists.intro (barPushdownStorage M)
      (Nonempty.intro (StorageIso.trans (pushdownStorage_iso iso) (barPushdownStorage_iso M)))))

end PNP.Engelfriet20
