/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20StoragePairCore

/-!
# String-Like Graphs `G[S, A]` and Observation 4.1 (`Engelfriet20GraphStorageCore`)

Self-contained zero-Mathlib formalization of Section 4.1 of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **String-Like Graphs (`StringLikeDecomp`, `StringLikeGraph`) and Observation 4.1:**
   - Partitioned string-like graphs `G[S, A]`, trace uniqueness (`stringLike_decomp_unique`),
     `eqAeFormula`, repaired `Obs 4.1` formula `stringLikeFormula` (`eqAe \/ pathAe` +
     saturation + initial component isomorphism), and `evalClosed_stringLikeFormula_iff`.
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

/-! ## Section 1: String-Like Graphs `G[S, A]` and Observation 4.1 -/

/-- Decomposition witnessing that `g` over `(Sigma, Gamma (+) Ae)` is string-like over `S`
and `A` (Section 4.1). -/
structure StringLikeDecomp {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type)
    (g : FinGraph Sigma (Sum Gamma (Option A))) where
  -- Number `n` of transitions (`n + 1` components).
  n : Nat
  -- Trace `alpha_1 ... alpha_n` over `Ae = Option A`.
  tr : List (Option A)
  -- Trace length matches `n`.
  tr_len : tr.length = n
  -- Component index assignment `V -> [0 .. n]`.
  comp : g.V -> Fin (n + 1)
  -- Every component `V_i` is nonempty.
  comp_nonempty : forall i : Fin (n + 1), exists u : g.V, comp u = i
  -- Condition (1): every `Gamma`-edge stays within `V_i` or links consecutive `V_i, V_{i+1}`.
  gamma_local : forall u c v, g.edge u (Sum.inl c) v ->
    comp u = comp v \/
    (comp v).val = (comp u).val + 1 \/
    (comp u).val = (comp v).val + 1
  -- Condition (2): `Ae`-edges run iff `u in V_i`, `v in V_{i+1}`, and `alpha = tr[i]`.
  ae_bridge : forall u a v, g.edge u (Sum.inr a) v <->
    exists h : (comp v).val = (comp u).val + 1,
      a = tr[(comp u).val]'(Nat.lt_of_lt_of_eq (by
        have _hlt := (comp v).isLt; omega) tr_len.symm)
  -- Condition (3): first component `g[V_1]` is isomorphic to `S.g_in` (over `Gamma (+) Ae`).
  init_iso : Nonempty (GraphIso
    (g.inducedSubgraph (fun u => comp u = Fin.mk 0 (Nat.zero_lt_succ n))
      (comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ n))))
    (S.g_in.relabelEdge Sum.inl))

/-- Predicate asserting `g` belongs to `G[S, A]`. -/
def StringLikeGraph {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type)
    (g : FinGraph Sigma (Sum Gamma (Option A))) : Prop :=
  Nonempty (StringLikeDecomp S A g)

/-- Two nodes in `g` lie in the same component iff they have identical `Ae`-neighbors. -/
theorem stringLike_same_comp_iff_eqAe {Sigma Gamma A : Type}
    {S : MSOStorageType Sigma Gamma} {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d : StringLikeDecomp S A g) (u v : g.V) :
    d.comp u = d.comp v <-> EdgeEquiv (fun c => Sum.isRight c = true) g u v := by
  constructor
  . intro h c hc
    cases c with
    | inl _ => simp at hc
    | inr a =>
        constructor
        . intro z
          simp only [d.ae_bridge, h]
        . intro z
          simp only [d.ae_bridge, h]
  . intro heq
    apply Fin.ext
    by_cases hu0 : (d.comp u).val = 0
    . by_cases hv0 : (d.comp v).val = 0
      . rw [hu0, hv0]
      . have hvpos : 0 < (d.comp v).val := Nat.pos_of_ne_zero hv0
        have hprev_lt : (d.comp v).val - 1 < d.n + 1 := by
          have := (d.comp v).isLt; omega
        cases d.comp_nonempty (Fin.mk ((d.comp v).val - 1) hprev_lt) with
        | intro w hw =>
            have hlt : (d.comp w).val < d.tr.length := by
              rw [d.tr_len]; have := (d.comp v).isLt; simp only [hw]; omega
            have hwe : g.edge w (Sum.inr (d.tr[(d.comp w).val]'hlt)) v :=
              (d.ae_bridge w _ v).mpr (Exists.intro (by simp only [hw]; omega) rfl)
            have hue : g.edge w (Sum.inr (d.tr[(d.comp w).val]'hlt)) u :=
              ((heq (Sum.inr _) rfl).1 w).mpr hwe
            have hstep := (d.ae_bridge w _ u).mp hue
            cases hstep with
            | intro hstep_eq _ =>
                rw [hu0] at hstep_eq
                exact False.elim (Nat.succ_ne_zero _ hstep_eq.symm)
    . have hupos : 0 < (d.comp u).val := Nat.pos_of_ne_zero hu0
      have hprev_lt : (d.comp u).val - 1 < d.n + 1 := by
        have := (d.comp u).isLt; omega
      cases d.comp_nonempty (Fin.mk ((d.comp u).val - 1) hprev_lt) with
      | intro w hw =>
          have hlt : (d.comp w).val < d.tr.length := by
            rw [d.tr_len]; have := (d.comp u).isLt; simp only [hw]; omega
          have hwe : g.edge w (Sum.inr (d.tr[(d.comp w).val]'hlt)) u :=
            (d.ae_bridge w _ u).mpr (Exists.intro (by simp only [hw]; omega) rfl)
          have hve : g.edge w (Sum.inr (d.tr[(d.comp w).val]'hlt)) v :=
            ((heq (Sum.inr _) rfl).1 w).mp hwe
          have hstep := (d.ae_bridge w _ v).mp hve
          cases hstep with
          | intro hstep_eq _ =>
              simp only [hw] at hstep_eq
              omega

/-- Helper: trace `tr(g)` is uniquely determined by `g` (two decompositions share `n`,
`tr`, and `comp`). -/
theorem stringLike_decomp_unique {Sigma Gamma A : Type}
    {S : MSOStorageType Sigma Gamma} {g : FinGraph Sigma (Sum Gamma (Option A))}
    (d1 d2 : StringLikeDecomp S A g) :
    d1.n = d2.n /\ d1.tr = d2.tr /\
      forall u : g.V, (d1.comp u).val = (d2.comp u).val := by
  have hzero : forall u : g.V, (d1.comp u).val = 0 <-> (d2.comp u).val = 0 := by
    intro u
    constructor
    . intro hu0
      by_cases hv0 : (d2.comp u).val = 0
      . exact hv0
      . have hlt : (d2.comp u).val - 1 < d2.n + 1 := by have := (d2.comp u).isLt; omega
        cases d2.comp_nonempty (Fin.mk ((d2.comp u).val - 1) hlt) with
        | intro w hw =>
            have hltw : (d2.comp w).val < d2.tr.length := by
              rw [d2.tr_len]; have := (d2.comp u).isLt; simp only [hw]; omega
            have he2 : g.edge w (Sum.inr (d2.tr[(d2.comp w).val]'hltw)) u :=
              (d2.ae_bridge w _ u).mpr (Exists.intro (by simp only [hw]; omega) rfl)
            have he1 := (d1.ae_bridge w _ u).mp he2
            cases he1 with
            | intro hstep _ =>
                rw [hu0] at hstep
                exact False.elim (Nat.succ_ne_zero _ hstep.symm)
    . intro hu0
      by_cases hv0 : (d1.comp u).val = 0
      . exact hv0
      . have hlt : (d1.comp u).val - 1 < d1.n + 1 := by have := (d1.comp u).isLt; omega
        cases d1.comp_nonempty (Fin.mk ((d1.comp u).val - 1) hlt) with
        | intro w hw =>
            have hltw : (d1.comp w).val < d1.tr.length := by
              rw [d1.tr_len]; have := (d1.comp u).isLt; simp only [hw]; omega
            have he1 : g.edge w (Sum.inr (d1.tr[(d1.comp w).val]'hltw)) u :=
              (d1.ae_bridge w _ u).mpr (Exists.intro (by simp only [hw]; omega) rfl)
            have he2 := (d2.ae_bridge w _ u).mp he1
            cases he2 with
            | intro hstep _ =>
                rw [hu0] at hstep
                exact False.elim (Nat.succ_ne_zero _ hstep.symm)
  have hcomp_val : forall k (u : g.V),
      ((d1.comp u).val = k -> (d2.comp u).val = k) /\
      ((d2.comp u).val = k -> (d1.comp u).val = k) := by
    intro k
    induction k with
    | zero => intro u; exact And.intro (hzero u).mp (hzero u).mpr
    | succ k ih =>
        intro u
        constructor
        . intro hu1
          cases d1.comp_nonempty (Fin.mk k (by have := (d1.comp u).isLt; omega)) with
          | intro w hw =>
              have hwk : (d1.comp w).val = k := by simp only [hw]
              have hwk2 := (ih w).1 hwk
              have hltw : (d1.comp w).val < d1.tr.length := by
                rw [d1.tr_len]; have := (d1.comp u).isLt; omega
              have he1 : g.edge w (Sum.inr (d1.tr[(d1.comp w).val]'hltw)) u :=
                (d1.ae_bridge w _ u).mpr (Exists.intro (by omega) rfl)
              have he2 := (d2.ae_bridge w _ u).mp he1
              cases he2 with
              | intro hstep _ => rw [hstep, hwk2]
        . intro hu2
          cases d2.comp_nonempty (Fin.mk k (by have := (d2.comp u).isLt; omega)) with
          | intro w hw =>
              have hwk : (d2.comp w).val = k := by simp only [hw]
              have hwk1 := (ih w).2 hwk
              have hltw : (d2.comp w).val < d2.tr.length := by
                rw [d2.tr_len]; have := (d2.comp u).isLt; omega
              have he2 : g.edge w (Sum.inr (d2.tr[(d2.comp w).val]'hltw)) u :=
                (d2.ae_bridge w _ u).mpr (Exists.intro (by omega) rfl)
              have he1 := (d1.ae_bridge w _ u).mp he2
              cases he1 with
              | intro hstep _ => rw [hstep, hwk1]
  have hcomp_all : forall u : g.V, (d1.comp u).val = (d2.comp u).val :=
    fun u => ((hcomp_val (d1.comp u).val u).1 rfl).symm
  have hn : d1.n = d2.n := by
    apply Nat.le_antisymm
    . cases d1.comp_nonempty (Fin.mk d1.n (Nat.lt_succ_self d1.n)) with
      | intro u hu =>
          have hlt := (d2.comp u).isLt
          have heq := hcomp_all u
          simp only [hu] at heq
          omega
    . cases d2.comp_nonempty (Fin.mk d2.n (Nat.lt_succ_self d2.n)) with
      | intro u hu =>
          have hlt := (d1.comp u).isLt
          have heq := hcomp_all u
          simp only [hu] at heq
          omega
  refine And.intro hn (And.intro ?_ hcomp_all)
  apply List.ext_getElem (d1.tr_len.trans (hn.trans d2.tr_len.symm))
  intro i hi1 hi2
  have hi_n1 : i < d1.n := by rw [← d1.tr_len]; exact hi1
  cases d1.comp_nonempty (Fin.mk i (Nat.lt_succ_of_lt hi_n1)) with
  | intro u hu =>
      cases d1.comp_nonempty (Fin.mk (i + 1) (Nat.succ_lt_succ hi_n1)) with
      | intro v hv =>
          have hlt1 : (d1.comp u).val < d1.tr.length := by rw [d1.tr_len]; simp only [hu]; exact hi_n1
          have he : g.edge u (Sum.inr (d1.tr[i]'hi1)) v := by
            have he' := (d1.ae_bridge u (d1.tr[(d1.comp u).val]'hlt1) v).mpr
              (Exists.intro (by simp only [hu, hv]) rfl)
            simp only [hu] at he'
            exact he'
          have he2 := (d2.ae_bridge u (d1.tr[i]'hi1) v).mp he
          cases he2 with
          | intro _ ha =>
              have hu2 : (d2.comp u).val = i := by rw [← hcomp_all u]; simp only [hu]
              simp only [hu2] at ha
              exact ha

/-- Canonical trace `tr(g)` of a string-like graph `g`. -/
noncomputable def StringLikeGraph.trace {Sigma Gamma A : Type}
    {S : MSOStorageType Sigma Gamma} {g : FinGraph Sigma (Sum Gamma (Option A))}
    (hg : StringLikeGraph S A g) : List (Option A) :=
  (Classical.choice hg).tr

/-- Formula `eq_Ae(x, y)` asserting nodes `x` and `y` have identical incoming and outgoing
`Ae`-edges (Observation 4.1). -/
def eqAeFormula {Sigma Gamma : Type} (A : Type) [FinAlpha A] (x y : FVar) :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let z := max x y + 1
  allNode z (bigAnd (FinAlpha.univ : List (Option A)) (fun a =>
    conj (iff (.edge (Sum.inr a) z x) (.edge (Sum.inr a) z y))
         (iff (.edge (Sum.inr a) x z) (.edge (Sum.inr a) y z))))

/-- `eqAeFormula` contains no second-order free variables. -/
theorem freeS_eqAeFormula {Sigma Gamma A : Type} [FinAlpha A] (x y : FVar) :
    FreeS (eqAeFormula (Sigma := Sigma) (Gamma := Gamma) A x y) = [] := by
  unfold eqAeFormula
  simp only [allNode, FreeS]
  exact freeS_bigAnd_empty (fun _ => by simp [conj, iff, imp, FreeS])

/-- Free first-order variables of `eqAeFormula A x y` are contained in `{x, y}`. -/
theorem freeF_eqAeFormula {Sigma Gamma A : Type} [FinAlpha A] (x y : FVar) :
    forall z0, Membership.mem (FreeF (eqAeFormula (Sigma := Sigma) (Gamma := Gamma) A x y)) z0 ->
      z0 = x \/ z0 = y := by
  unfold eqAeFormula
  intro z0 hz0
  simp only [allNode, FreeF, List.mem_filter] at hz0
  have hsub : forall (xs : List (Option A)) z1,
      Membership.mem (FreeF (bigAnd (Sigma := Sigma) (Gamma := Sum Gamma (Option A)) xs (fun a =>
        conj (iff (.edge (Sum.inr a) (max x y + 1) x) (.edge (Sum.inr a) (max x y + 1) y))
             (iff (.edge (Sum.inr a) x (max x y + 1)) (.edge (Sum.inr a) y (max x y + 1)))))) z1 ->
      z1 = x \/ z1 = y \/ z1 = max x y + 1 := by
    intro xs
    induction xs with
    | nil => intro z1 hz1; simp [bigAnd, msoTrue, FreeF] at hz1
    | cons a rest ih =>
        intro z1 hz1
        simp only [bigAnd, conj, iff, imp, FreeF, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hz1
        rcases hz1 with ((((h | h) | (h | h)) | ((h | h) | (h | h))) |
          (((h | h) | (h | h)) | ((h | h) | (h | h)))) | hr
        all_goals first
          | (subst h; exact Or.inl rfl)
          | (subst h; exact Or.inr (Or.inl rfl))
          | (subst h; exact Or.inr (Or.inr rfl))
          | exact ih z1 hr
  rcases hsub FinAlpha.univ z0 hz0.1 with rfl | rfl | heq
  . exact Or.inl rfl
  . exact Or.inr rfl
  . rw [heq] at hz0
    simp at hz0

/-- Semantics of `eqAeFormula A x y`: nodes `rho.fn x` and `rho.fn y` are `Ae`-edge-equivalent. -/
theorem eval_eqAeFormula {Sigma Gamma A : Type} [FinAlpha A]
    {g : FinGraph Sigma (Sum Gamma (Option A))} (rho : Valuation g) (x y : FVar) :
    eval g rho (eqAeFormula A x y) <->
      EdgeEquiv (fun c => Sum.isRight c = true) g (rho.fn x) (rho.fn y) := by
  unfold eqAeFormula
  have hneX : Not (x = max x y + 1) := by dsimp [FVar]; omega
  have hneY : Not (y = max x y + 1) := by dsimp [FVar]; omega
  simp only [eval_allNode, eval_bigAnd, eval_conj, eval_iff, eval, Valuation.updN,
    ite_true, hneX, hneY, ite_false]
  constructor
  . intro h c hc
    cases c with
    | inl _ => simp at hc
    | inr a =>
        exact And.intro (fun z => (h z a (FinAlpha.mem_univ a)).1)
                        (fun z => (h z a (FinAlpha.mem_univ a)).2)
  . intro h z a _
    exact And.intro ((h (Sum.inr a) rfl).1 z) ((h (Sum.inr a) rfl).2 z)

/-- List of all `Ae`-labels `(Sum.inr a : Sum Gamma (Option A))`. -/
def aeEdgeList (Gamma A : Type) [FinAlpha A] : List (Sum Gamma (Option A)) :=
  (FinAlpha.univ : List (Option A)).map Sum.inr

/-- List of all `Gamma`-labels `(Sum.inl c : Sum Gamma (Option A))`. -/
def gammaEdgeList (Gamma A : Type) [FinAlpha Gamma] : List (Sum Gamma (Option A)) :=
  (FinAlpha.univ : List Gamma).map Sum.inl

/-- Formula `first_Ae(x)` asserting `x` has no incoming `Ae`-edge and every node with no
incoming `Ae`-edge is `Ae`-equivalent to `x`. -/
def firstNodeAe {Sigma Gamma A : Type} [FinAlpha A] (x : FVar) :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let y := x + 4
  let z := x + 5
  let w := x + 6
  let ae := aeEdgeList Gamma A
  conj (.neg (.exNode y (edgeList ae y x)))
       (allNode z (imp (.neg (.exNode w (edgeList ae w z))) (eqAeFormula A z x)))

/-- Formula `last_Ae(x)` asserting `x` has no outgoing `Ae`-edge and every node with no
outgoing `Ae`-edge is `Ae`-equivalent to `x`. -/
def lastNodeAe {Sigma Gamma A : Type} [FinAlpha A] (x : FVar) :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let y := x + 4
  let z := x + 5
  let w := x + 6
  let ae := aeEdgeList Gamma A
  conj (.neg (.exNode y (edgeList ae x y)))
       (allNode z (imp (.neg (.exNode w (edgeList ae z w))) (eqAeFormula A z x)))

/-- Formula `succ_<=1,Ae(x)` asserting any two `Ae`-successors of `x` are `Ae`-equivalent. -/
def succLe1Ae {Sigma Gamma A : Type} [FinAlpha A] (x : FVar) :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let y := x + 4
  let z := x + 5
  let ae := aeEdgeList Gamma A
  allNode y (allNode z (imp (conj (edgeList ae x y) (edgeList ae x z)) (eqAeFormula A y z)))

/-- Formula `pred_<=1,Ae(x)` asserting any two `Ae`-predecessors of `x` are `Ae`-equivalent. -/
def predLe1Ae {Sigma Gamma A : Type} [FinAlpha A] (x : FVar) :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let y := x + 4
  let z := x + 5
  let ae := aeEdgeList Gamma A
  allNode y (allNode z (imp (conj (edgeList ae y x) (edgeList ae z x)) (eqAeFormula A y z)))

/-- Condition (1) of string-like graphs (`phi_1` in Observation 4.1). -/
def stringLikePhi1 {Sigma Gamma A : Type} [FinAlpha Gamma] [FinAlpha A] :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let ae := aeEdgeList Gamma A
  let gl := gammaEdgeList Gamma A
  allNode 0 (allNode 1 (imp (edgeList gl 0 1)
    (.disj (eqAeFormula A 0 1) (.disj (edgeList ae 0 1) (edgeList ae 1 0)))))

/-- Condition (2) of string-like graphs (`phi_2` in Observation 4.1, repaired with
`eq_Ae(x, y) \/ path_Ae(x, y)` per `[EV20-P2-1]`). -/
def stringLikePhi2 {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A] :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let ae := aeEdgeList Gamma A
  let exclAe : MSOFormula Sigma (Sum Gamma (Option A)) :=
    bigAnd (FinAlpha.univ : List (Option A)) (fun a =>
      imp (.edge (Sum.inr a) 0 1)
          (.neg (bigOr ((FinAlpha.univ : List (Option A)).filter (fun b => b != a))
            (fun b => .edge (Sum.inr b) 0 1))))
  conj (.exNode 0 (firstNodeAe 0))
    (conj (.exNode 0 (lastNodeAe 0))
      (conj (allNode 0 (conj (succLe1Ae 0) (predLe1Ae 0)))
        (conj (allNode 0 (allNode 1 exclAe))
          (allNode 0 (allNode 1 (allNode 2
            (imp (conj (firstNodeAe 0) (lastNodeAe 2))
                 (conj (.disj (eqAeFormula A 0 1) (pathList ae 0 1))
                       (.disj (eqAeFormula A 1 2) (pathList ae 1 2))))))))))

/-- Set-defining formula `first_set(X)` characterizing the first component `V_1`. -/
def firstSetFormula {Sigma Gamma A : Type} [FinAlpha A] (X : SVar) :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let ae := aeEdgeList Gamma A
  allNode 0 (iff (.mem 0 X) (.neg (.exNode 1 (edgeList ae 1 0))))

/-- Condition (3) of string-like graphs (`phi_3` in Observation 4.1): the first component `V_1`
satisfies the relativized isomorphism formula of `S.g_in.relabelEdge Sum.inl`. -/
noncomputable def stringLikePhi3 {Sigma Gamma A : Type}
    (S : MSOStorageType Sigma Gamma) [FinAlpha A] :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  let initFormula : MSOFormula Sigma (Sum Gamma (Option A)) :=
    letI := S.finGamma
    mapEdge Sum.inl (isoFormula S.g_in)
  let X : SVar := maxAllS initFormula + 1
  allSet X (imp (firstSetFormula X) (relativize X initFormula))

/-- Closed MSO formula defining `G[S, A]` (Observation 4.1). -/
noncomputable def stringLikeFormula {Sigma Gamma : Type}
    (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A] [DecidableEq A] :
    MSOFormula Sigma (Sum Gamma (Option A)) :=
  letI := S.finGamma
  conj stringLikePhi2 (conj stringLikePhi1 (stringLikePhi3 S))

private theorem closed_firstNodeAe {Sigma Gamma A : Type} [FinAlpha A] (x : FVar) :
    (forall z, Membership.mem (FreeF (firstNodeAe (Sigma := Sigma) (Gamma := Gamma) x :
      MSOFormula Sigma (Sum Gamma (Option A)))) z -> z = x) /\
    FreeS (firstNodeAe (Sigma := Sigma) (Gamma := Gamma) x :
      MSOFormula Sigma (Sum Gamma (Option A))) = [] := by
  constructor
  . intro z hz
    simp only [firstNodeAe, conj, allNode, imp, FreeF, List.mem_append, List.mem_filter] at hz
    rcases hz with ⟨h1, hne1⟩ | ⟨(⟨h2, hne2⟩ | h3), hnez⟩
    . rcases freeF_edgeList _ (x + 4) x z h1 with rfl | rfl
      . simp at hne1
      . rfl
    . rcases freeF_edgeList _ (x + 6) (x + 5) z h2 with rfl | rfl
      . simp at hne2
      . simp at hnez
    . rcases freeF_eqAeFormula (A := A) (x + 5) x z h3 with rfl | rfl
      . simp at hnez
      . rfl
  . simp only [firstNodeAe, conj, allNode, imp, FreeS, freeS_edgeList, freeS_eqAeFormula,
      List.append_nil]

private theorem closed_lastNodeAe {Sigma Gamma A : Type} [FinAlpha A] (x : FVar) :
    (forall z, Membership.mem (FreeF (lastNodeAe (Sigma := Sigma) (Gamma := Gamma) x :
      MSOFormula Sigma (Sum Gamma (Option A)))) z -> z = x) /\
    FreeS (lastNodeAe (Sigma := Sigma) (Gamma := Gamma) x :
      MSOFormula Sigma (Sum Gamma (Option A))) = [] := by
  constructor
  . intro z hz
    simp only [lastNodeAe, conj, allNode, imp, FreeF, List.mem_append, List.mem_filter] at hz
    rcases hz with ⟨h1, hne1⟩ | ⟨(⟨h2, hne2⟩ | h3), hnez⟩
    . rcases freeF_edgeList _ x (x + 4) z h1 with rfl | rfl
      . rfl
      . simp at hne1
    . rcases freeF_edgeList _ (x + 5) (x + 6) z h2 with rfl | rfl
      . simp at hnez
      . simp at hne2
    . rcases freeF_eqAeFormula (A := A) (x + 5) x z h3 with rfl | rfl
      . simp at hnez
      . rfl
  . simp only [lastNodeAe, conj, allNode, imp, FreeS, freeS_edgeList, freeS_eqAeFormula,
      List.append_nil]

private theorem closed_succLe1Ae {Sigma Gamma A : Type} [FinAlpha A] (x : FVar) :
    (forall z, Membership.mem (FreeF (succLe1Ae (Sigma := Sigma) (Gamma := Gamma) x :
      MSOFormula Sigma (Sum Gamma (Option A)))) z -> z = x) /\
    FreeS (succLe1Ae (Sigma := Sigma) (Gamma := Gamma) x :
      MSOFormula Sigma (Sum Gamma (Option A))) = [] := by
  constructor
  . intro z hz
    simp only [succLe1Ae, allNode, imp, conj, FreeF, List.mem_filter, List.mem_append] at hz
    rcases hz with ⟨⟨(h1 | h2) | h3, hne2⟩, hne1⟩
    . rcases freeF_edgeList _ x (x + 4) z h1 with rfl | rfl
      . rfl
      . simp at hne1
    . rcases freeF_edgeList _ x (x + 5) z h2 with rfl | rfl
      . rfl
      . simp at hne2
    . rcases freeF_eqAeFormula (A := A) (x + 4) (x + 5) z h3 with rfl | rfl
      . simp at hne1
      . simp at hne2
  . simp only [succLe1Ae, allNode, imp, conj, FreeS, freeS_edgeList, freeS_eqAeFormula,
      List.append_nil]

private theorem closed_predLe1Ae {Sigma Gamma A : Type} [FinAlpha A] (x : FVar) :
    (forall z, Membership.mem (FreeF (predLe1Ae (Sigma := Sigma) (Gamma := Gamma) x :
      MSOFormula Sigma (Sum Gamma (Option A)))) z -> z = x) /\
    FreeS (predLe1Ae (Sigma := Sigma) (Gamma := Gamma) x :
      MSOFormula Sigma (Sum Gamma (Option A))) = [] := by
  constructor
  . intro z hz
    simp only [predLe1Ae, allNode, imp, conj, FreeF, List.mem_filter, List.mem_append] at hz
    rcases hz with ⟨⟨(h1 | h2) | h3, hne2⟩, hne1⟩
    . rcases freeF_edgeList _ (x + 4) x z h1 with rfl | rfl
      . simp at hne1
      . rfl
    . rcases freeF_edgeList _ (x + 5) x z h2 with rfl | rfl
      . simp at hne2
      . rfl
    . rcases freeF_eqAeFormula (A := A) (x + 4) (x + 5) z h3 with rfl | rfl
      . simp at hne1
      . simp at hne2
  . simp only [predLe1Ae, allNode, imp, conj, FreeS, freeS_edgeList, freeS_eqAeFormula,
      List.append_nil]

/-- `stringLikeFormula` is closed. -/
theorem stringLikeFormula_closed {Sigma Gamma : Type}
    (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A] [DecidableEq A] :
    Closed (stringLikeFormula S A) := by
  letI := S.finGamma
  unfold stringLikeFormula
  refine closed_conj ?_ (closed_conj ?_ ?_)
  . unfold stringLikePhi2
    refine closed_conj ?_ (closed_conj ?_ (closed_conj ?_ (closed_conj ?_ ?_)))
    . constructor
      . apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        simp only [FreeF, List.mem_filter] at hz
        have := (closed_firstNodeAe (A := A) 0).1 z hz.1
        subst this; simp at hz
      . exact (closed_firstNodeAe (A := A) 0).2
    . constructor
      . apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        simp only [FreeF, List.mem_filter] at hz
        have := (closed_lastNodeAe (A := A) 0).1 z hz.1
        subst this; simp at hz
      . exact (closed_lastNodeAe (A := A) 0).2
    . refine closed_allNode (fun z hz => ?_) ?_
      . simp only [conj, FreeF, List.mem_append] at hz
        cases hz with
        | inl h1 => exact (closed_succLe1Ae (A := A) 0).1 z h1
        | inr h2 => exact (closed_predLe1Ae (A := A) 0).1 z h2
      . simp [conj, FreeS, (closed_succLe1Ae (A := A) 0).2, (closed_predLe1Ae (A := A) 0).2]
    . have hexcl_free : (forall z, Membership.mem (FreeF (bigAnd (Sigma := Sigma)
          (Gamma := Sum Gamma (Option A)) (FinAlpha.univ : List (Option A))
          (fun a => imp (.edge (Sum.inr a) 0 1) (.neg (bigOr ((FinAlpha.univ : List (Option A)).filter
            (fun b => b != a)) (fun b => .edge (Sum.inr b) 0 1)))))) z -> z = 0 \/ z = 1) /\
          FreeS (bigAnd (Sigma := Sigma) (Gamma := Sum Gamma (Option A))
            (FinAlpha.univ : List (Option A)) (fun a => imp (.edge (Sum.inr a) 0 1)
            (.neg (bigOr ((FinAlpha.univ : List (Option A)).filter (fun b => b != a))
              (fun b => .edge (Sum.inr b) 0 1))))) = [] := by
        constructor
        . have hsub : forall (xs : List (Option A)) z, Membership.mem (FreeF (bigAnd (Sigma := Sigma)
              (Gamma := Sum Gamma (Option A)) xs (fun a =>
              imp (.edge (Sum.inr a) 0 1) (.neg (bigOr ((FinAlpha.univ : List (Option A)).filter
                (fun b => b != a)) (fun b => .edge (Sum.inr b) 0 1)))))) z -> z = 0 \/ z = 1 := by
            intro xs
            induction xs with
            | nil => intro z hz; simp [bigAnd, msoTrue, FreeF] at hz
            | cons a rest ih =>
                intro z hz
                simp only [bigAnd, conj, imp, FreeF, List.mem_append, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                rcases hz with ((rfl | rfl) | hbo) | hr
                . exact Or.inl rfl
                . exact Or.inr rfl
                . have hds : forall (ds : List (Option A)) z,
                      Membership.mem (FreeF (bigOr ds (fun b => .edge (Sum.inr b) 0 1) :
                        MSOFormula Sigma (Sum Gamma (Option A)))) z -> z = 0 \/ z = 1 := by
                    intro ds
                    induction ds with
                    | nil => intro z h0; simp [bigOr, msoFalse, msoTrue, FreeF] at h0
                    | cons b ds' ihd =>
                        intro z h0
                        simp only [bigOr, FreeF, List.mem_append, List.mem_cons,
                          List.not_mem_nil, or_false] at h0
                        rcases h0 with (rfl | rfl) | hr'
                        . exact Or.inl rfl
                        . exact Or.inr rfl
                        . exact ihd z hr'
                  exact hds _ z hbo
                . exact ih z hr
          exact hsub FinAlpha.univ
        . exact freeS_bigAnd_empty (fun _ => by
            simp only [imp, FreeS]; rw [freeS_bigOr_empty (fun _ => rfl)]; rfl)
      refine closed_allNode (fun z hz => ?_) (by simp [allNode, FreeS, hexcl_free.2])
      simp only [allNode, FreeF, List.mem_filter] at hz
      rcases hexcl_free.1 z hz.1 with rfl | rfl
      . rfl
      . simp at hz
    . refine closed_allNode (fun z hz => ?_) ?_
      . simp only [allNode, imp, conj, FreeF, List.mem_filter, List.mem_append] at hz
        rcases hz with ⟨⟨((h1 | h2) | ((h3 | h4) | (h5 | h6))), hne2⟩, hne1⟩
        . exact (closed_firstNodeAe (A := A) 0).1 z h1
        . have := (closed_lastNodeAe (A := A) 2).1 z h2; subst this; simp at hne2
        . rcases freeF_eqAeFormula (A := A) 0 1 z h3 with rfl | rfl
          . rfl
          . simp at hne1
        . rcases freeF_pathList _ 0 1 z h4 with rfl | rfl
          . rfl
          . simp at hne1
        . rcases freeF_eqAeFormula (A := A) 1 2 z h5 with rfl | rfl
          . simp at hne1
          . simp at hne2
        . rcases freeF_pathList _ 1 2 z h6 with rfl | rfl
          . simp at hne1
          . simp at hne2
      . simp [allNode, imp, conj, FreeS, (closed_firstNodeAe (A := A) 0).2,
          (closed_lastNodeAe (A := A) 2).2, freeS_eqAeFormula, freeS_pathList]
  . unfold stringLikePhi1
    refine closed_allNode (fun z hz => ?_) ?_
    . simp only [allNode, imp, FreeF, List.mem_filter, List.mem_append] at hz
      rcases hz with ⟨h1 | (h2 | (h3 | h4)), hne1⟩
      . rcases freeF_edgeList (gammaEdgeList Gamma A) 0 1 z h1 with rfl | rfl
        . rfl
        . simp at hne1
      . rcases freeF_eqAeFormula (A := A) 0 1 z h2 with rfl | rfl
        . rfl
        . simp at hne1
      . rcases freeF_edgeList (aeEdgeList Gamma A) 0 1 z h3 with rfl | rfl
        . rfl
        . simp at hne1
      . rcases freeF_edgeList (aeEdgeList Gamma A) 1 0 z h4 with rfl | rfl
        . simp at hne1
        . rfl
    . simp [allNode, imp, FreeS, freeS_edgeList, freeS_eqAeFormula]
  . unfold stringLikePhi3
    let initFormula : MSOFormula Sigma (Sum Gamma (Option A)) :=
      mapEdge Sum.inl (isoFormula S.g_in)
    have hinit_cl : Closed initFormula := closed_mapEdge Sum.inl (isoFormula_closed S.g_in)
    let X : SVar := maxAllS initFormula + 1
    refine closed_allSet (List.eq_nil_iff_forall_not_mem.mpr (fun z hz => ?_)) ?_
    . simp only [imp, firstSetFormula, allNode, iff, conj, FreeF, List.mem_append, List.mem_filter,
        List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with
      | inl h1 =>
          rcases h1 with ⟨((rfl | h2) | (h3 | rfl)), hne⟩
          . simp at hne
          . rcases freeF_edgeList (aeEdgeList Gamma A) 1 0 z h2.1 with rfl | rfl
            . simp at h2
            . simp at hne
          . rcases freeF_edgeList (aeEdgeList Gamma A) 1 0 z h3.1 with rfl | rfl
            . simp at h3
            . simp at hne
          . simp at hne
      | inr hrel =>
          have := freeF_relativize X initFormula z hrel
          rw [hinit_cl.1] at this
          exact nomatch this
    . intro Z hZ
      simp only [imp, firstSetFormula, allNode, iff, conj, FreeS, List.mem_append,
        freeS_edgeList, List.mem_cons, List.not_mem_nil, or_false, false_or] at hZ
      rcases hZ with (h1 | h2) | hrel
      . exact h1
      . exact h2
      . rcases freeS_relativize X initFormula Z hrel with rfl | hmem
        . rfl
        . rw [hinit_cl.2] at hmem; exact nomatch hmem

private theorem eval_firstNodeAe {Sigma Gamma A : Type} [FinAlpha A]
    {g : FinGraph Sigma (Sum Gamma (Option A))} (rho : Valuation g) (x : FVar) :
    eval g rho (firstNodeAe x) <->
      (forall y a, Not (g.edge y (Sum.inr a) (rho.fn x))) /\
      (forall z, (forall y a, Not (g.edge y (Sum.inr a) z)) ->
        EdgeEquiv (fun c => Sum.isRight c = true) g z (rho.fn x)) := by
  unfold firstNodeAe
  have h1 : Not (x = x + 4) := by dsimp [FVar]; omega
  have h2 : Not (x = x + 5) := by dsimp [FVar]; omega
  have h56 : Not (x + 5 = x + 6) := by dsimp [FVar]; omega
  simp only [eval_conj, eval, eval_edgeList, eval_allNode, eval_imp, eval_eqAeFormula,
    aeEdgeList, List.mem_map, Valuation.updN, ite_true, h1, h2, h56, ite_false]
  constructor
  . rintro ⟨hno, huniq⟩
    refine And.intro (fun y a he => hno ⟨y, Sum.inr a, ⟨a, FinAlpha.mem_univ a, rfl⟩, he⟩)
      (fun z hz => huniq z (fun ⟨w, _, ⟨a, _, rfl⟩, he⟩ => hz w a he))
  . rintro ⟨hno, huniq⟩
    refine And.intro (fun ⟨y, _, ⟨a, _, rfl⟩, he⟩ => hno y a he)
      (fun z hz => huniq z (fun w a he => hz ⟨w, Sum.inr a, ⟨a, FinAlpha.mem_univ a, rfl⟩, he⟩))

private theorem eval_lastNodeAe {Sigma Gamma A : Type} [FinAlpha A]
    {g : FinGraph Sigma (Sum Gamma (Option A))} (rho : Valuation g) (x : FVar) :
    eval g rho (lastNodeAe x) <->
      (forall y a, Not (g.edge (rho.fn x) (Sum.inr a) y)) /\
      (forall z, (forall y a, Not (g.edge z (Sum.inr a) y)) ->
        EdgeEquiv (fun c => Sum.isRight c = true) g z (rho.fn x)) := by
  unfold lastNodeAe
  have h1 : Not (x = x + 4) := by dsimp [FVar]; omega
  have h2 : Not (x = x + 5) := by dsimp [FVar]; omega
  have h56 : Not (x + 5 = x + 6) := by dsimp [FVar]; omega
  simp only [eval_conj, eval, eval_edgeList, eval_allNode, eval_imp, eval_eqAeFormula,
    aeEdgeList, List.mem_map, Valuation.updN, ite_true, h1, h2, h56, ite_false]
  constructor
  . rintro ⟨hno, huniq⟩
    refine And.intro (fun y a he => hno ⟨y, Sum.inr a, ⟨a, FinAlpha.mem_univ a, rfl⟩, he⟩)
      (fun z hz => huniq z (fun ⟨w, _, ⟨a, _, rfl⟩, he⟩ => hz w a he))
  . rintro ⟨hno, huniq⟩
    refine And.intro (fun ⟨y, _, ⟨a, _, rfl⟩, he⟩ => hno y a he)
      (fun z hz => huniq z (fun w a he => hz ⟨w, Sum.inr a, ⟨a, FinAlpha.mem_univ a, rfl⟩, he⟩))

private theorem eval_succLe1Ae {Sigma Gamma A : Type} [FinAlpha A]
    {g : FinGraph Sigma (Sum Gamma (Option A))} (rho : Valuation g) (x : FVar) :
    eval g rho (succLe1Ae x) <->
      forall y z a1 a2, g.edge (rho.fn x) (Sum.inr a1) y -> g.edge (rho.fn x) (Sum.inr a2) z ->
        EdgeEquiv (fun c => Sum.isRight c = true) g y z := by
  unfold succLe1Ae
  have h1 : Not (x = x + 4) := by dsimp [FVar]; omega
  have h2 : Not (x = x + 5) := by dsimp [FVar]; omega
  have h45 : Not (x + 4 = x + 5) := by dsimp [FVar]; omega
  simp only [eval_allNode, eval_imp, eval_conj, eval_edgeList, eval_eqAeFormula,
    aeEdgeList, List.mem_map, Valuation.updN, ite_true, h1, h2, h45, ite_false]
  constructor
  . intro h y z a1 a2 he1 he2
    exact h y z ⟨⟨Sum.inr a1, ⟨a1, FinAlpha.mem_univ a1, rfl⟩, he1⟩,
                 ⟨Sum.inr a2, ⟨a2, FinAlpha.mem_univ a2, rfl⟩, he2⟩⟩
  . rintro h y z ⟨⟨_, ⟨a1, _, rfl⟩, he1⟩, ⟨_, ⟨a2, _, rfl⟩, he2⟩⟩
    exact h y z a1 a2 he1 he2

private theorem eval_predLe1Ae {Sigma Gamma A : Type} [FinAlpha A]
    {g : FinGraph Sigma (Sum Gamma (Option A))} (rho : Valuation g) (x : FVar) :
    eval g rho (predLe1Ae x) <->
      forall y z a1 a2, g.edge y (Sum.inr a1) (rho.fn x) -> g.edge z (Sum.inr a2) (rho.fn x) ->
        EdgeEquiv (fun c => Sum.isRight c = true) g y z := by
  unfold predLe1Ae
  have h1 : Not (x = x + 4) := by dsimp [FVar]; omega
  have h2 : Not (x = x + 5) := by dsimp [FVar]; omega
  have h45 : Not (x + 4 = x + 5) := by dsimp [FVar]; omega
  simp only [eval_allNode, eval_imp, eval_conj, eval_edgeList, eval_eqAeFormula,
    aeEdgeList, List.mem_map, Valuation.updN, ite_true, h1, h2, h45, ite_false]
  constructor
  . intro h y z a1 a2 he1 he2
    exact h y z ⟨⟨Sum.inr a1, ⟨a1, FinAlpha.mem_univ a1, rfl⟩, he1⟩,
                 ⟨Sum.inr a2, ⟨a2, FinAlpha.mem_univ a2, rfl⟩, he2⟩⟩
  . rintro h y z ⟨⟨_, ⟨a1, _, rfl⟩, he1⟩, ⟨_, ⟨a2, _, rfl⟩, he2⟩⟩
    exact h y z a1 a2 he1 he2

private noncomputable def dedupEqAe {Sigma Gamma A : Type}
    (g : FinGraph Sigma (Sum Gamma (Option A))) : List g.V -> List g.V
  | [] => []
  | u :: rest =>
      open Classical in
      u :: (dedupEqAe g rest).filter (fun v => !decide (EdgeEquiv (fun c => Sum.isRight c = true) g u v))

private theorem dedupEqAe_nodup {Sigma Gamma A : Type}
    (g : FinGraph Sigma (Sum Gamma (Option A))) :
    forall xs : List g.V, xs.Nodup -> (dedupEqAe g xs).Nodup
  | [], _ => List.nodup_nil
  | u :: rest, hnd => by
      have hc := List.nodup_cons.mp hnd
      have ih := dedupEqAe_nodup g rest hc.2
      dsimp only [dedupEqAe]
      refine List.nodup_cons.mpr (And.intro ?_ (ih.filter _))
      intro hm
      have hmem := (List.mem_filter.mp hm).1
      have hsub : forall ys : List g.V, Membership.mem (dedupEqAe g ys) u -> Membership.mem ys u := by
        intro ys
        induction ys with
        | nil => intro h; cases h
        | cons y ys' ihy =>
            intro h
            dsimp only [dedupEqAe] at h
            rcases List.mem_cons.mp h with rfl | ht
            . exact List.mem_cons_self
            . exact List.mem_cons_of_mem y (ihy (List.mem_filter.mp ht).1)
      exact hc.1 (hsub rest hmem)

private theorem dedupEqAe_spec {Sigma Gamma A : Type}
    (g : FinGraph Sigma (Sum Gamma (Option A))) :
    forall xs : List g.V,
      (forall x, Membership.mem xs x ->
        exists r, Membership.mem (dedupEqAe g xs) r /\
          EdgeEquiv (fun c => Sum.isRight c = true) g x r) /\
      (forall r1 r2, Membership.mem (dedupEqAe g xs) r1 ->
        Membership.mem (dedupEqAe g xs) r2 ->
        EdgeEquiv (fun c => Sum.isRight c = true) g r1 r2 -> r1 = r2) := by
  classical
  intro xs
  induction xs with
  | nil => exact And.intro (fun _ h => nomatch h) (fun _ _ h => nomatch h)
  | cons u rest ih =>
      constructor
      . intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_rest
        . exact Exists.intro x (And.intro List.mem_cons_self (edgeEquiv_refl x))
        . rcases ih.1 x hx_rest with ⟨r, hr_mem, hxr⟩
          by_cases hur : EdgeEquiv (fun c => Sum.isRight c = true) g u r
          . exact Exists.intro u (And.intro List.mem_cons_self
              (edgeEquiv_trans hxr (edgeEquiv_symm hur)))
          . refine Exists.intro r (And.intro (List.mem_cons_of_mem u ?_) hxr)
            exact List.mem_filter.mpr (And.intro hr_mem (by simp [hur]))
      . intro r1 r2 h1 h2 heq
        dsimp only [dedupEqAe] at h1 h2
        rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
        . rfl
        . have hf := (List.mem_filter.mp h2').2
          simp [heq] at hf
        . have hf := (List.mem_filter.mp h1').2
          have heq' := edgeEquiv_symm heq
          simp [heq'] at hf
        . exact ih.2 r1 r2 (List.mem_filter.mp h1').1 (List.mem_filter.mp h2').1 heq

/-- Observation 4.1 (`[EV20-P2-1]`): `stringLikeFormula S A` defines the set `G[S, A]` of
string-like graphs over `S` and `A`. -/
theorem evalClosed_stringLikeFormula_iff {Sigma Gamma : Type}
    (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A] [DecidableEq A]
    (g : FinGraph Sigma (Sum Gamma (Option A))) :
    evalClosed (stringLikeFormula S A) g <-> StringLikeGraph S A g := by
  letI := S.finGamma
  letI := S.decGamma
  classical
  constructor
  . intro hev
    unfold stringLikeFormula evalClosed at hev
    rw [eval_conj, eval_conj] at hev
    rcases hev with ⟨hphi2, hphi1, hphi3⟩
    -- Parse `phi2`
    unfold stringLikePhi2 at hphi2
    simp only [eval_conj, eval, eval_allNode, eval_imp] at hphi2
    rcases hphi2 with ⟨⟨f0, hf0⟩, ⟨l0, hl0⟩, hdeg, hexcl, hconn⟩
    have hf0' := (eval_firstNodeAe (A := A) _ 0).mp hf0
    have hl0' := (eval_lastNodeAe (A := A) _ 0).mp hl0
    simp only [Valuation.updN, ite_true] at hf0' hl0'
    -- Build quotient graph `gQuot` over `dedupEqAe g g.finV.elems`
    let reps := dedupEqAe g g.finV.elems
    have hreps_spec := dedupEqAe_spec g g.finV.elems
    have hreps_nd : reps.Nodup := dedupEqAe_nodup g g.finV.elems g.finV.nodup
    have hreps_ne : exists r : g.V, Membership.mem reps r := by
      rcases hreps_spec.1 g.finV.nonempty_witness (g.finV.complete _) with ⟨r, hr, _⟩
      exact Exists.intro r hr
    have hnodup_map : forall {alpha beta : Type} (f : alpha -> beta)
        (hf : forall a b, f a = f b -> a = b) (l : List alpha), l.Nodup -> (l.map f).Nodup := by
      intro alpha beta f hf l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as iha =>
          intro hnd
          rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
          refine List.nodup_cons.mpr (And.intro ?_ (iha has))
          intro hm
          rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
          have hba : b = a := hf b a hfab
          rw [hba] at hb
          exact ha hb
    have hreps_attach_nd : reps.attach.Nodup := by
      have hgen : forall (l : List g.V), l.Nodup -> l.attach.Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
            intro hnd
            have hc := List.nodup_cons.mp hnd
            simp only [List.attach_cons]
            refine List.nodup_cons.mpr (And.intro ?_ ?_)
            . intro hm
              rcases List.mem_map.mp hm with ⟨⟨y, hy⟩, _, heq⟩
              have hxy : y = x := congrArg Subtype.val heq
              rw [hxy] at hy
              exact hc.1 hy
            . exact hnodup_map
                (fun (a : { z : g.V // Membership.mem xs z }) =>
                  (⟨a.val, List.mem_cons_of_mem x a.2⟩ :
                    { z : g.V // Membership.mem (x :: xs) z }))
                (fun a b h => Subtype.ext (congrArg
                  (fun (z : { w : g.V // Membership.mem (x :: xs) w }) => z.val) h))
                xs.attach (ih hc.2)
      exact hgen reps hreps_nd
    let repFin : FinList { r : g.V // Membership.mem reps r } := {
      elems := reps.attach
      nodup := hreps_attach_nd
      complete := fun ⟨r, hr⟩ => List.mem_attach _ ⟨r, hr⟩
      nonempty_witness := ⟨Classical.choose hreps_ne, Classical.choose_spec hreps_ne⟩
    }
    let gQuot : FinGraph Unit (Option A) := {
      V := { r : g.V // Membership.mem reps r }
      finV := repFin
      edge := fun r1 a r2 => g.edge r1.1 (Sum.inr a) r2.1
      loopless := fun r a => g.loopless r.1 (Sum.inr a)
      label := fun _ => ()
    }
    let repOf : g.V -> gQuot.V := fun u =>
      ⟨Classical.choose (hreps_spec.1 u (g.finV.complete u)),
       (Classical.choose_spec (hreps_spec.1 u (g.finV.complete u))).1⟩
    have hrepOf : forall u, EdgeEquiv (fun c => Sum.isRight c = true) g u (repOf u).1 :=
      fun u => (Classical.choose_spec (hreps_spec.1 u (g.finV.complete u))).2
    have hrepOf_eq : forall u v,
        EdgeEquiv (fun c => Sum.isRight c = true) g u v <-> repOf u = repOf v := by
      intro u v
      constructor
      . intro huv
        apply Subtype.ext
        exact hreps_spec.2 _ _ (repOf u).2 (repOf v).2
          (edgeEquiv_trans (edgeEquiv_symm (hrepOf u)) (edgeEquiv_trans huv (hrepOf v)))
      . intro heq
        have hv : (repOf u).1 = (repOf v).1 := congrArg Subtype.val heq
        exact edgeEquiv_trans (hrepOf u) (hv ▸ edgeEquiv_symm (hrepOf v))
    have hq_edge : forall u v a,
        g.edge u (Sum.inr a) v <-> gQuot.edge (repOf u) a (repOf v) := by
      intro u v a
      constructor
      . intro he
        exact edgeEquiv_congr (Delta := fun c => Sum.isRight c = true) rfl he (hrepOf u) (hrepOf v)
      . intro he
        exact edgeEquiv_congr (Delta := fun c => Sum.isRight c = true) rfl he
          (edgeEquiv_symm (hrepOf u)) (edgeEquiv_symm (hrepOf v))
    -- Show `gQuot` satisfies `stringFormula`
    have hq_str : evalClosed (stringFormula : MSOFormula Unit (Option A)) gQuot := by
      unfold stringFormula evalClosed
      simp only [eval_conj, eval, eval_allNode, eval_imp]
      refine And.intro (Exists.intro (repOf f0) ?_) (And.intro (Exists.intro (repOf l0) ?_)
        (And.intro ?_ (And.intro ?_ ?_)))
      . refine (eval_firstNode _ FinAlpha.univ 0).mpr (And.intro ?_ ?_)
        . intro y a _ he
          simp only [Valuation.updN, ite_true] at he
          have he' := (hq_edge y.1 f0 a).mpr (by
            have : repOf y.1 = y := Subtype.ext (hreps_spec.2 _ _ (repOf y.1).2 y.2
              (edgeEquiv_symm (hrepOf y.1)))
            rw [this]; exact he)
          exact hf0'.1 y.1 a he'
        . intro z hz
          simp only [Valuation.updN, ite_true]
          have hzn : forall y a, Not (g.edge y (Sum.inr a) z.1) := by
            intro y a he
            exact hz (repOf y) a (FinAlpha.mem_univ a) ((hq_edge y z.1 a).mp he |> fun h => by
              have : repOf z.1 = z := Subtype.ext (hreps_spec.2 _ _ (repOf z.1).2 z.2
                (edgeEquiv_symm (hrepOf z.1)))
              rw [this] at h; exact h)
          have hrepz : repOf z.1 = z := Subtype.ext (hreps_spec.2 _ _ (repOf z.1).2 z.2
            (edgeEquiv_symm (hrepOf z.1)))
          rw [← hrepz]
          exact (hrepOf_eq z.1 f0).mp (hf0'.2 z.1 hzn)
      . refine (eval_lastNode _ FinAlpha.univ 0).mpr (And.intro ?_ ?_)
        . intro y a _ he
          simp only [Valuation.updN, ite_true] at he
          have he' := (hq_edge l0 y.1 a).mpr (by
            have : repOf y.1 = y := Subtype.ext (hreps_spec.2 _ _ (repOf y.1).2 y.2
              (edgeEquiv_symm (hrepOf y.1)))
            rw [this]; exact he)
          exact hl0'.1 y.1 a he'
        . intro z hz
          simp only [Valuation.updN, ite_true]
          have hzn : forall y a, Not (g.edge z.1 (Sum.inr a) y) := by
            intro y a he
            exact hz (repOf y) a (FinAlpha.mem_univ a) ((hq_edge z.1 y a).mp he |> fun h => by
              have : repOf z.1 = z := Subtype.ext (hreps_spec.2 _ _ (repOf z.1).2 z.2
                (edgeEquiv_symm (hrepOf z.1)))
              rw [this] at h; exact h)
          have hrepz : repOf z.1 = z := Subtype.ext (hreps_spec.2 _ _ (repOf z.1).2 z.2
            (edgeEquiv_symm (hrepOf z.1)))
          rw [← hrepz]
          exact (hrepOf_eq z.1 l0).mp (hl0'.2 z.1 hzn)
      . intro x
        constructor
        . refine (eval_succLe1 _ FinAlpha.univ 0).mpr ?_
          intro y z a1 a2 _ _ he1 he2
          simp only [Valuation.updN, ite_true] at he1 he2
          have hs := (eval_succLe1Ae (A := A) _ 0).mp (hdeg x.1).1
          simp only [Valuation.updN, ite_true] at hs
          have hyz := hs y.1 z.1 a1 a2 he1 he2
          exact Subtype.ext (hreps_spec.2 _ _ y.2 z.2 hyz)
        . refine (eval_predLe1 _ FinAlpha.univ 0).mpr ?_
          intro y z a1 a2 _ _ he1 he2
          simp only [Valuation.updN, ite_true] at he1 he2
          have hp := (eval_predLe1Ae (A := A) _ 0).mp (hdeg x.1).2
          simp only [Valuation.updN, ite_true] at hp
          have hyz := hp y.1 z.1 a1 a2 he1 he2
          exact Subtype.ext (hreps_spec.2 _ _ y.2 z.2 hyz)
      . intro x y
        refine (eval_exclusiveEdge _ 0 1).mpr ?_
        intro a1 a2 he1 he2
        simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at he1 he2
        have hxy := hexcl x.1 y.1
        simp only [eval_bigAnd, eval_imp, eval, eval_bigOr, List.mem_filter, bne_iff_ne,
          Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hxy
        exact Classical.byContradiction (fun hne =>
          (hxy a1 (FinAlpha.mem_univ a1) he1) ⟨a2, ⟨FinAlpha.mem_univ a2, Ne.symm hne⟩, he2⟩)
      . intro x y z ⟨hx, hz⟩
        have hxf : forall u a, Not (g.edge u (Sum.inr a) x.1) := by
          intro u a he
          have hx' := (eval_firstNode _ FinAlpha.univ 0).mp hx
          have hrep : repOf u = repOf u := rfl
          refine hx'.1 (repOf u) a (FinAlpha.mem_univ a) ?_
          simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
            (by decide : Not ((0 : FVar) = 2)), ite_false]
          have heq := (hq_edge u x.1 a).mp he
          have hrx : repOf x.1 = x := Subtype.ext (hreps_spec.2 _ _ (repOf x.1).2 x.2
            (edgeEquiv_symm (hrepOf x.1)))
          rw [hrx] at heq; exact heq
        have hzl : forall u a, Not (g.edge z.1 (Sum.inr a) u) := by
          intro u a he
          have hz' := (eval_lastNode _ FinAlpha.univ 2).mp hz
          refine hz'.1 (repOf u) a (FinAlpha.mem_univ a) ?_
          simp only [Valuation.updN, ite_true]
          have heq := (hq_edge z.1 u a).mp he
          have hrz : repOf z.1 = z := Subtype.ext (hreps_spec.2 _ _ (repOf z.1).2 z.2
            (edgeEquiv_symm (hrepOf z.1)))
          rw [hrz] at heq; exact heq
        have hfx_ae : eval g ((((defaultValuation g).updN 0 x.1).updN 1 y.1).updN 2 z.1)
            (firstNodeAe 0) := by
          refine (eval_firstNodeAe (A := A) _ 0).mpr ?_
          simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
            (by decide : Not ((0 : FVar) = 2)), ite_false]
          exact And.intro hxf (fun u hu => edgeEquiv_trans (hf0'.2 u hu) (edgeEquiv_symm (hf0'.2 x.1 hxf)))
        have hlz_ae : eval g ((((defaultValuation g).updN 0 x.1).updN 1 y.1).updN 2 z.1)
            (lastNodeAe 2) := by
          refine (eval_lastNodeAe (A := A) _ 2).mpr ?_
          simp only [Valuation.updN, ite_true]
          exact And.intro hzl (fun u hu => edgeEquiv_trans (hl0'.2 u hu) (edgeEquiv_symm (hl0'.2 z.1 hzl)))
        have hc := hconn x.1 y.1 z.1 (And.intro hfx_ae hlz_ae)
        simp only [eval_eqAeFormula, eval_pathList, aeEdgeList, Valuation.updN,
          ite_true, (by decide : Not ((0 : FVar) = 1)), (by decide : Not ((0 : FVar) = 2)),
          (by decide : Not ((1 : FVar) = 2)), ite_false] at hc
        rw [eval_pathList, eval_pathList]
        simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
          (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((1 : FVar) = 2)), ite_false]
        constructor
        . intro Q hcl hxQ
          rcases hc.1 with hxy_eq | hxy_path
          . have hxy : x = y := Subtype.ext (hreps_spec.2 _ _ x.2 y.2 hxy_eq)
            subst hxy; exact hxQ
          . have hry : repOf y.1 = y := Subtype.ext (hreps_spec.2 _ _ (repOf y.1).2 y.2
              (edgeEquiv_symm (hrepOf y.1)))
            rw [← hry]
            exact hxy_path (fun v => Q (repOf v)) (fun a b ⟨_, hc_mem, hab⟩ haQ => by
              rcases List.mem_map.mp hc_mem with ⟨a0, _, rfl⟩
              exact hcl (repOf a) (repOf b) ⟨a0, FinAlpha.mem_univ a0, (hq_edge a b a0).mp hab⟩ haQ)
              (by have hrx : repOf x.1 = x := Subtype.ext (hreps_spec.2 _ _ (repOf x.1).2 x.2
                    (edgeEquiv_symm (hrepOf x.1)))
                  rw [hrx]; exact hxQ)
        . intro Q hcl hyQ
          rcases hc.2 with hyz_eq | hyz_path
          . have hyz : y = z := Subtype.ext (hreps_spec.2 _ _ y.2 z.2 hyz_eq)
            subst hyz; exact hyQ
          . have hrz : repOf z.1 = z := Subtype.ext (hreps_spec.2 _ _ (repOf z.1).2 z.2
              (edgeEquiv_symm (hrepOf z.1)))
            rw [← hrz]
            exact hyz_path (fun v => Q (repOf v)) (fun a b ⟨_, hc_mem, hab⟩ haQ => by
              rcases List.mem_map.mp hc_mem with ⟨a0, _, rfl⟩
              exact hcl (repOf a) (repOf b) ⟨a0, FinAlpha.mem_univ a0, (hq_edge a b a0).mp hab⟩ haQ)
              (by have hry : repOf y.1 = y := Subtype.ext (hreps_spec.2 _ _ (repOf y.1).2 y.2
                    (edgeEquiv_symm (hrepOf y.1)))
                  rw [hry]; exact hyQ)
    -- Extract concrete `tr` and `GraphIso` from `evalClosed_stringFormula_iff`
    rcases (evalClosed_stringFormula_iff gQuot).mp hq_str with ⟨tr, lq, ⟨iso⟩⟩
    let comp : g.V -> Fin (tr.length + 1) := fun u => iso.toFun (repOf u)
    have hcomp_ne : forall i : Fin (tr.length + 1), exists u : g.V, comp u = i := by
      intro i
      refine Exists.intro (iso.invFun i).1 ?_
      have hrr : repOf (iso.invFun i).1 = iso.invFun i :=
        Subtype.ext (hreps_spec.2 _ _ (repOf (iso.invFun i).1).2 (iso.invFun i).2
          (edgeEquiv_symm (hrepOf (iso.invFun i).1)))
      dsimp only [comp]
      rw [hrr]
      exact iso.right_inv i
    have hae_bridge : forall u a v, g.edge u (Sum.inr a) v <->
        exists h : (comp v).val = (comp u).val + 1,
          a = tr[(comp u).val]'(Nat.lt_of_lt_of_eq (by
            have _hlt := (comp v).isLt; omega) rfl) := by
      intro u a v
      rw [hq_edge u v a, iso.map_edge]
      simp only [FinGraph.stringGraph, comp]
      constructor
      . rintro ⟨hlt, hsucc, rfl⟩; exact Exists.intro hsucc rfl
      . rintro ⟨hsucc, rfl⟩
        exact ⟨by have _hlt := (iso.toFun (repOf v)).isLt; omega, hsucc, rfl⟩
    have hgamma_local : forall u c v, g.edge u (Sum.inl c) v ->
        comp u = comp v \/
        (comp v).val = (comp u).val + 1 \/
        (comp u).val = (comp v).val + 1 := by
      intro u c v he
      unfold stringLikePhi1 at hphi1
      simp only [eval_allNode, eval_imp, eval_edgeList, eval, eval_eqAeFormula, gammaEdgeList,
        aeEdgeList, List.mem_map, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
        ite_false] at hphi1
      have h1 := hphi1 u v ⟨Sum.inl c, ⟨c, FinAlpha.mem_univ c, rfl⟩, he⟩
      rcases h1 with heq | ⟨_, ⟨a, _, rfl⟩, hed⟩ | ⟨_, ⟨a, _, rfl⟩, hed⟩
      . left; exact congrArg iso.toFun ((hrepOf_eq u v).mp heq)
      . right; left; exact ((hae_bridge u a v).mp hed).1
      . right; right; exact ((hae_bridge v a u).mp hed).1
    -- Extract `init_iso` from `stringLikePhi3`
    have hinit_iso : Nonempty (GraphIso
        (g.inducedSubgraph (fun u => comp u = Fin.mk 0 (Nat.zero_lt_succ tr.length))
          (hcomp_ne (Fin.mk 0 (Nat.zero_lt_succ tr.length))))
        (S.g_in.relabelEdge Sum.inl)) := by
      unfold stringLikePhi3 at hphi3
      dsimp only at hphi3
      let initF : MSOFormula Sigma (Sum Gamma (Option A)) := mapEdge Sum.inl (isoFormula S.g_in)
      let X : SVar := maxAllS initF + 1
      have hphi3_at := (eval_allSet (defaultValuation g) X _).mp hphi3
        (fun u => comp u = Fin.mk 0 (Nat.zero_lt_succ tr.length))
      rw [eval_imp] at hphi3_at
      have hfirst : eval g ((defaultValuation g).updS X
          (fun u => comp u = Fin.mk 0 (Nat.zero_lt_succ tr.length))) (firstSetFormula X) := by
        unfold firstSetFormula
        simp only [eval_allNode, eval_iff, eval, eval_edgeList, aeEdgeList, List.mem_map,
          Valuation.updN, Valuation.updS, ite_true]
        intro u
        constructor
        . intro hc0 ⟨y, _, ⟨a, _, rfl⟩, he⟩
          have hstep := ((hae_bridge y a u).mp he).1
          rw [hc0] at hstep
          exact Nat.succ_ne_zero _ hstep.symm
        . intro hno
          apply Fin.ext
          by_cases h0 : (comp u).val = 0
          . exact h0
          . cases hcomp_ne (Fin.mk ((comp u).val - 1) (by have := (comp u).isLt; omega)) with
            | intro y hy =>
                have hlt : (comp y).val < tr.length := by
                  have := (comp u).isLt; simp only [hy]; omega
                have he : g.edge y (Sum.inr (tr[(comp y).val]'hlt)) u :=
                  (hae_bridge y _ u).mpr (Exists.intro (by simp only [hy]; omega) rfl)
                exact False.elim (hno ⟨y, Sum.inr _, ⟨_, FinAlpha.mem_univ _, rfl⟩, he⟩)
      have hrel := hphi3_at hfirst
      have hX_fresh : Not (Membership.mem (AllS initF) X) := fun hm =>
        Nat.not_succ_le_self _ (le_maxAllS initF X hm)
      have hsub_ev : evalClosed initF (g.inducedSubgraph
          (fun u => comp u = Fin.mk 0 (Nat.zero_lt_succ tr.length))
          (hcomp_ne (Fin.mk 0 (Nat.zero_lt_succ tr.length)))) := by
        refine (relativize_evalClosed_iff _ (closed_mapEdge Sum.inl (isoFormula_closed S.g_in))
          hX_fresh _ (fun v => by simp only [Valuation.updS, ite_true])).mpr hrel
      let gSub := g.inducedSubgraph (fun u => comp u = Fin.mk 0 (Nat.zero_lt_succ tr.length))
        (hcomp_ne (Fin.mk 0 (Nat.zero_lt_succ tr.length)))
      let gSubDrop : FinGraph Sigma Gamma := {
        V := gSub.V
        finV := gSub.finV
        edge := fun u c v => gSub.edge u (Sum.inl c) v
        loopless := fun u c => gSub.loopless u (Sum.inl c)
        label := gSub.label
      }
      have hmap_ev : evalClosed (isoFormula S.g_in) gSubDrop := by
        have hmap := mapEdge_eval_iff (g := gSubDrop) (g' := gSub) id id
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
          (isoFormula S.g_in) (defaultValuation gSubDrop)
        exact hmap.mpr ((eval_closed_iff (closed_mapEdge Sum.inl (isoFormula_closed S.g_in)) _).mpr hsub_ev)
      rcases (evalClosed_isoFormula_iff S.g_in gSubDrop).mp hmap_ev with ⟨iso0⟩
      refine Nonempty.intro {
        toFun := iso0.toFun
        invFun := iso0.invFun
        left_inv := iso0.left_inv
        right_inv := iso0.right_inv
        map_edge := fun u c' v => by
          cases c' with
          | inl c =>
              constructor
              . intro he; exact Exists.intro c (And.intro ((iso0.map_edge u c v).mp he) rfl)
              . rintro ⟨c0, hc0, hce⟩
                cases Sum.inl.inj hce
                exact (iso0.map_edge u c v).mpr hc0
          | inr a =>
              constructor
              . intro he
                have hstep := ((hae_bridge u.1 a v.1).mp he).1
                have hv0 : (comp v.1).val = 0 := congrArg Fin.val v.2
                rw [hv0] at hstep
                exact False.elim (Nat.succ_ne_zero _ hstep.symm)
              . rintro ⟨c0, _, hc0⟩; cases hc0
        map_label := iso0.map_label
      }
    exact Nonempty.intro {
      n := tr.length
      tr := tr
      tr_len := rfl
      comp := comp
      comp_nonempty := hcomp_ne
      gamma_local := hgamma_local
      ae_bridge := hae_bridge
      init_iso := hinit_iso
    }
  . rintro ⟨d⟩
    unfold stringLikeFormula evalClosed
    rw [eval_conj, eval_conj]
    refine And.intro ?_ (And.intro ?_ ?_)
    -- `phi_2`
    . unfold stringLikePhi2
      simp only [eval_conj, eval, eval_allNode, eval_imp]
      cases d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n)) with
      | intro f0 hf0 =>
          cases d.comp_nonempty (Fin.mk d.n (Nat.lt_succ_self d.n)) with
          | intro l0 hl0 =>
              have hf0_cond : (forall y a, Not (g.edge y (Sum.inr a) f0)) /\
                  (forall z, (forall y a, Not (g.edge y (Sum.inr a) z)) ->
                    EdgeEquiv (fun c => Sum.isRight c = true) g z f0) := by
                constructor
                . intro y a he
                  have hstep := ((d.ae_bridge y a f0).mp he).1
                  simp only [hf0] at hstep
                  exact False.elim (Nat.succ_ne_zero _ hstep.symm)
                . intro z hz
                  refine (stringLike_same_comp_iff_eqAe d z f0).mp ?_
                  apply Fin.ext
                  by_cases hz0 : (d.comp z).val = 0
                  . simp only [hf0]; exact hz0
                  . cases d.comp_nonempty (Fin.mk ((d.comp z).val - 1)
                        (by have := (d.comp z).isLt; omega)) with
                    | intro w hw =>
                        have hltw : (d.comp w).val < d.tr.length := by
                          rw [d.tr_len]; have := (d.comp z).isLt; simp only [hw]; omega
                        have he : g.edge w (Sum.inr (d.tr[(d.comp w).val]'hltw)) z :=
                          (d.ae_bridge w _ z).mpr (Exists.intro (by simp only [hw]; omega) rfl)
                        exact False.elim (hz w _ he)
              have hl0_cond : (forall y a, Not (g.edge l0 (Sum.inr a) y)) /\
                  (forall z, (forall y a, Not (g.edge z (Sum.inr a) y)) ->
                    EdgeEquiv (fun c => Sum.isRight c = true) g z l0) := by
                constructor
                . intro y a he
                  have hstep := ((d.ae_bridge l0 a y).mp he).1
                  simp only [hl0] at hstep
                  have hlt := (d.comp y).isLt
                  omega
                . intro z hz
                  refine (stringLike_same_comp_iff_eqAe d z l0).mp ?_
                  apply Fin.ext
                  by_cases hzn : (d.comp z).val = d.n
                  . simp only [hl0]; exact hzn
                  . have hltz : (d.comp z).val < d.n := by have := (d.comp z).isLt; omega
                    cases d.comp_nonempty (Fin.mk ((d.comp z).val + 1) (Nat.succ_lt_succ hltz)) with
                    | intro w hw =>
                        have hltw : (d.comp z).val < d.tr.length := by rw [d.tr_len]; exact hltz
                        have he : g.edge z (Sum.inr (d.tr[(d.comp z).val]'hltw)) w :=
                          (d.ae_bridge z _ w).mpr (Exists.intro (by simp only [hw]) rfl)
                        exact False.elim (hz w _ he)
              refine And.intro (Exists.intro f0 ?_) (And.intro (Exists.intro l0 ?_)
                (And.intro ?_ (And.intro ?_ ?_)))
              . refine (eval_firstNodeAe (A := A) _ 0).mpr ?_
                simp only [Valuation.updN, ite_true]
                exact hf0_cond
              . refine (eval_lastNodeAe (A := A) _ 0).mpr ?_
                simp only [Valuation.updN, ite_true]
                exact hl0_cond
              . intro x
                constructor
                . refine (eval_succLe1Ae (A := A) _ 0).mpr ?_
                  intro y z a1 a2 he1 he2
                  have hy := ((d.ae_bridge x a1 y).mp he1).1
                  have hz := ((d.ae_bridge x a2 z).mp he2).1
                  refine (stringLike_same_comp_iff_eqAe d y z).mp (Fin.ext ?_)
                  omega
                . refine (eval_predLe1Ae (A := A) _ 0).mpr ?_
                  intro y z a1 a2 he1 he2
                  have hy := ((d.ae_bridge y a1 x).mp he1).1
                  have hz := ((d.ae_bridge z a2 x).mp he2).1
                  refine (stringLike_same_comp_iff_eqAe d y z).mp (Fin.ext ?_)
                  omega
              . intro x y
                simp only [eval_bigAnd, eval_imp, eval, eval_bigOr, List.mem_filter, bne_iff_ne,
                  Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
                intro a _ he1 ⟨b, ⟨_, hne⟩, he2⟩
                have ha := ((d.ae_bridge x a y).mp he1).2
                have hb := ((d.ae_bridge x b y).mp he2).2
                exact hne (hb.trans ha.symm)
              . intro x y z ⟨hx, hz⟩
                have hx' := (eval_firstNodeAe (A := A) _ 0).mp hx
                have hz' := (eval_lastNodeAe (A := A) _ 2).mp hz
                simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
                  (by decide : Not ((0 : FVar) = 2)), ite_false] at hx' hz'
                have hx0 : (d.comp x).val = 0 := by
                  have hxeq := (stringLike_same_comp_iff_eqAe d x f0).mpr (hf0_cond.2 x hx'.1)
                  rw [hxeq, hf0]
                have hzn : (d.comp z).val = d.n := by
                  have hzeq := (stringLike_same_comp_iff_eqAe d z l0).mpr (hl0_cond.2 z hz'.1)
                  rw [hzeq, hl0]
                simp only [eval_eqAeFormula, eval_pathList, aeEdgeList,
                  Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
                  (by decide : Not ((0 : FVar) = 2)), (by decide : Not ((1 : FVar) = 2)),
                  ite_false]
                constructor
                . by_cases hy0 : (d.comp y).val = 0
                  . left; exact (stringLike_same_comp_iff_eqAe d x y).mp (Fin.ext (hx0.trans hy0.symm))
                  . right
                    intro Q hcl hxQ
                    have hall : forall k, 0 < k -> k <= (d.comp y).val ->
                        forall u : g.V, (d.comp u).val = k -> Q u := by
                      intro k
                      induction k with
                      | zero => intro hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
                      | succ k ih =>
                          intro _ hle u hu
                          cases k with
                          | zero =>
                              have hlt0 : (d.comp x).val < d.tr.length := by
                                rw [d.tr_len, hx0]; have := (d.comp y).isLt; omega
                              have he : g.edge x (Sum.inr (d.tr[(d.comp x).val]'hlt0)) u :=
                                (d.ae_bridge x _ u).mpr (Exists.intro (by omega) rfl)
                              exact hcl x u ⟨Sum.inr _, List.mem_map.mpr ⟨_, FinAlpha.mem_univ _, rfl⟩, he⟩ hxQ
                          | succ m =>
                              have hltm : m + 1 < d.n + 1 := by have := (d.comp y).isLt; omega
                              cases d.comp_nonempty (Fin.mk (m + 1) hltm) with
                              | intro w hw =>
                                  have hQw := ih (Nat.zero_lt_succ m) (by omega) w (by simp only [hw])
                                  have hltw : (d.comp w).val < d.tr.length := by
                                    rw [d.tr_len]; simp only [hw]; have := (d.comp y).isLt; omega
                                  have he : g.edge w (Sum.inr (d.tr[(d.comp w).val]'hltw)) u :=
                                    (d.ae_bridge w _ u).mpr (Exists.intro (by simp only [hw]; omega) rfl)
                                  exact hcl w u ⟨Sum.inr _, List.mem_map.mpr ⟨_, FinAlpha.mem_univ _, rfl⟩, he⟩ hQw
                    exact hall (d.comp y).val (Nat.pos_of_ne_zero hy0) (Nat.le_refl _) y rfl
                . by_cases hyn : (d.comp y).val = d.n
                  . left; exact (stringLike_same_comp_iff_eqAe d y z).mp (Fin.ext (hyn.trans hzn.symm))
                  . right
                    intro Q hcl hyQ
                    have hall : forall k, 0 < k ->
                        forall u : g.V, (d.comp u).val + k = d.n -> Q u -> Q z := by
                      intro k
                      induction k with
                      | zero => intro hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
                      | succ k ih =>
                          intro _ u hadd hQu
                          cases k with
                          | zero =>
                              have hltu : (d.comp u).val < d.tr.length := by rw [d.tr_len]; omega
                              have he : g.edge u (Sum.inr (d.tr[(d.comp u).val]'hltu)) z :=
                                (d.ae_bridge u _ z).mpr (Exists.intro (by omega) rfl)
                              exact hcl u z ⟨Sum.inr _, List.mem_map.mpr ⟨_, FinAlpha.mem_univ _, rfl⟩, he⟩ hQu
                          | succ m =>
                              have hltw : (d.comp u).val + 1 < d.n + 1 := by omega
                              cases d.comp_nonempty (Fin.mk ((d.comp u).val + 1) hltw) with
                              | intro w hw =>
                                  have hltu : (d.comp u).val < d.tr.length := by rw [d.tr_len]; omega
                                  have he : g.edge u (Sum.inr (d.tr[(d.comp u).val]'hltu)) w :=
                                    (d.ae_bridge u _ w).mpr (Exists.intro (by simp only [hw]) rfl)
                                  have hQw := hcl u w
                                    ⟨Sum.inr _, List.mem_map.mpr ⟨_, FinAlpha.mem_univ _, rfl⟩, he⟩
                                    hQu
                                  exact ih (Nat.zero_lt_succ m) w (by simp only [hw]; omega) hQw
                    have hlt_y : (d.comp y).val < d.n := by have := (d.comp y).isLt; omega
                    exact hall (d.n - (d.comp y).val) (Nat.sub_pos_of_lt hlt_y) y
                      (Nat.add_sub_of_le (Nat.le_of_lt hlt_y)) hyQ
    -- `phi_1`
    . unfold stringLikePhi1
      simp only [eval_allNode, eval_imp, eval_edgeList, eval, eval_eqAeFormula, gammaEdgeList,
        aeEdgeList, List.mem_map, Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
        ite_false]
      intro u v ⟨_, ⟨c, _, rfl⟩, he⟩
      rcases d.gamma_local u c v he with hsame | hsucc | hpred
      . left; exact (stringLike_same_comp_iff_eqAe d u v).mp hsame
      . right; left
        have hlt : (d.comp u).val < d.tr.length := by
          rw [d.tr_len]; have := (d.comp v).isLt; omega
        exact Exists.intro (Sum.inr (d.tr[(d.comp u).val]'hlt))
          (And.intro ⟨_, FinAlpha.mem_univ _, rfl⟩ ((d.ae_bridge u _ v).mpr ⟨hsucc, rfl⟩))
      . right; right
        have hlt : (d.comp v).val < d.tr.length := by
          rw [d.tr_len]; have := (d.comp u).isLt; omega
        exact Exists.intro (Sum.inr (d.tr[(d.comp v).val]'hlt))
          (And.intro ⟨_, FinAlpha.mem_univ _, rfl⟩ ((d.ae_bridge v _ u).mpr ⟨hpred, rfl⟩))
    -- `phi_3`
    . unfold stringLikePhi3
      dsimp only
      let initF : MSOFormula Sigma (Sum Gamma (Option A)) := mapEdge Sum.inl (isoFormula S.g_in)
      let X : SVar := maxAllS initF + 1
      refine (eval_allSet _ X _).mpr ?_
      intro S_set
      rw [eval_imp]
      intro hfirst
      unfold firstSetFormula at hfirst
      dsimp only [initF, X] at hfirst
      simp only [eval_allNode, eval_iff, eval, eval_edgeList, aeEdgeList, List.mem_map,
        Valuation.updN, Valuation.updS, ite_true, (by decide : Not ((0 : FVar) = 1)),
        ite_false] at hfirst
      have hS_eq : forall u, S_set u <-> d.comp u = Fin.mk 0 (Nat.zero_lt_succ d.n) := by
        intro u
        rw [hfirst u]
        constructor
        . intro hno
          apply Fin.ext
          by_cases h0 : (d.comp u).val = 0
          . exact h0
          . cases d.comp_nonempty (Fin.mk ((d.comp u).val - 1) (by have := (d.comp u).isLt; omega)) with
            | intro y hy =>
                have hlt : (d.comp y).val < d.tr.length := by
                  rw [d.tr_len]; have := (d.comp u).isLt; simp only [hy]; omega
                have he : g.edge y (Sum.inr (d.tr[(d.comp y).val]'hlt)) u :=
                  (d.ae_bridge y _ u).mpr (Exists.intro (by simp only [hy]; omega) rfl)
                exact False.elim (hno ⟨y, Sum.inr _, ⟨_, FinAlpha.mem_univ _, rfl⟩, he⟩)
        . intro hc0 ⟨y, _, ⟨a, _, rfl⟩, he⟩
          have hstep := ((d.ae_bridge y a u).mp he).1
          rw [hc0] at hstep
          exact False.elim (Nat.succ_ne_zero _ hstep.symm)
      have hX_fresh : Not (Membership.mem (AllS initF) X) := fun hm =>
        Nat.not_succ_le_self _ (le_maxAllS initF X hm)
      refine (relativize_evalClosed_iff
          (S := S_set)
          (by cases d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n)) with
              | intro u hu => exact Exists.intro u ((hS_eq u).mpr hu))
          (closed_mapEdge Sum.inl (isoFormula_closed S.g_in)) hX_fresh _
          (fun v => by simp only [Valuation.updS, ite_true])).mp ?_
      rcases d.init_iso with ⟨iso0⟩
      let gInitSub := g.inducedSubgraph (fun u => d.comp u = Fin.mk 0 (Nat.zero_lt_succ d.n))
        (d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n)))
      let gS_sub := g.inducedSubgraph S_set (by
        cases d.comp_nonempty (Fin.mk 0 (Nat.zero_lt_succ d.n)) with
        | intro u hu => exact Exists.intro u ((hS_eq u).mpr hu))
      have hisoSub : GraphIso gS_sub (S.g_in.relabelEdge Sum.inl) := {
        toFun := fun u => iso0.toFun ⟨u.1, (hS_eq u.1).mp u.2⟩
        invFun := fun v => ⟨(iso0.invFun v).1, (hS_eq _).mpr (iso0.invFun v).2⟩
        left_inv := fun u => Subtype.ext (by
          simpa using congrArg Subtype.val (iso0.left_inv ⟨u.1, (hS_eq u.1).mp u.2⟩))
        right_inv := fun v => iso0.right_inv v
        map_edge := fun u c' v => iso0.map_edge ⟨u.1, (hS_eq u.1).mp u.2⟩ c' ⟨v.1, (hS_eq v.1).mp v.2⟩
        map_label := fun u => iso0.map_label ⟨u.1, (hS_eq u.1).mp u.2⟩
      }
      refine (graphIso_evalClosed_iff hisoSub (closed_mapEdge Sum.inl (isoFormula_closed S.g_in))).mpr ?_
      exact (mapEdge_relabel_evalClosed_iff (fun _ _ h => Sum.inl.inj h) S.g_in
        (isoFormula_closed S.g_in)).mp ((evalClosed_isoFormula_iff S.g_in S.g_in).mpr ⟨GraphIso.refl S.g_in⟩)

end PNP.Engelfriet20
