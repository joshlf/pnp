/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GhilardiGK22Example45LowerBound

/-!
# Ghilardi-Gianola-Kapur (2022) Uniform Interpolants Atlas

This capstone module completes the standalone zero-Mathlib formalization of:
- Silvio Ghilardi, Alessandro Gianola, and Deepak Kapur,
  *"Uniform Interpolants in EUF: Algorithms using DAG-representations"*,
  *Logical Methods in Computer Science* **18**(2:2), pp. 2:1-2:24 (2022),
  `doi:10.46298/lmcs-18(2:2)2022`, `arXiv:2002.09784v3`.

## Contents

1. **Shared Witness Signatures (Section 1):**
   - Unary (`unarySig`) and binary (`binSig`) test signatures and finite parameter enums.
2. **Negative Controls `NC1` and `NC3` (Section 2):**
   - `NC1` (Proposition 3.1 measure repair): concrete witnesses showing naive `|Psi|` does not
     decrease on Rules `(1.i)` and `(4.0)` and dynamic missing `e`-free disequalities increase
     `1 -> 3` on Rule `(2)`, while repaired `tabMeasure` strictly decreases.
   - `NC2` (Footnote 6 clique non-minimality): linked from `PNP.GhilardiGK22Example45LowerBound`.
   - `NC3` (Remark 3.4 unary zero-split vs binary branching): zero-split unary run with linear
     bound `<= 5` contrasted against binary splitting on Paper Example 2.1.
3. **Verified Paper Examples `2.1`, `3.1`, `3.2/4.4`, `3.3`, `4.1-4.3`, `4.5` (Section 3):**
   - Full `HasCoverByExtensions` + `ui_unique` verification for Examples `2.1`, `3.1`, `3.2`/`4.4`,
     and `3.3` (Gulwani-Musuvathi, including explicit Leaf 1, Leaf 2 with paper typo fix
     `z_3 = y_4 -> z_3 = z_4`, and Leaf 6 witnesses).
   - Structural Step 2 saturation (`IsSaturatedS3`) and conditional DAG inequivalence/extraction
     for Examples `4.1`, `4.2`, and `4.3`.
4. **Unified `GhilardiGK22Atlas` (Section 4):**
   - Packages every headline theorem across all six modules (`M1` through `M6`).
-/

set_option autoImplicit false

namespace PNP.GhilardiGK22UniformInterpolantsAtlas

open PNP.Huet80AbstractRewritingCore
open PNP.GhilardiGK22EUFSyntaxAndDagCore
open PNP.GhilardiGK22TableauxAlgorithmCore
open PNP.GhilardiGK22CondDagSaturationCore
open PNP.GhilardiGK22CompletionTheorem
open PNP.GhilardiGK22Example45LowerBound

/-! ## Section 1: Shared Witness Signatures and Helpers -/

/-- Unary function symbol for `NC1` and `NC3` witnesses. -/
inductive UnarySym : Type where
  -- Unary function symbol `u`.
  | u
  deriving DecidableEq

/-- Signature with a single unary function symbol `u`. -/
def unarySig : Sig where
  Sym := UnarySym
  arity := fun _ => 1
  decEq := inferInstance

/-- Construct a unary flat application `u(a)`. -/
def mkUnaryApp {V : Type} (a : V) : FlatApp unarySig V :=
  FlatApp.mk .u (fun _ => a)

/-- Two-parameter enum `{z_0, z_1}` for `NC1` and `NC3` witnesses. -/
inductive TwoZ : Type where
  -- Parameter `z_0`.
  | z0
  -- Parameter `z_1`.
  | z1
  deriving DecidableEq

/-- Binary function symbol for Paper Examples `2.1`, `3.1`, and `3.3`. -/
inductive BinSym : Type where
  -- Binary function symbol `f`.
  | f
  deriving DecidableEq

/-- Signature with a single binary function symbol `f`. -/
def binSig : Sig where
  Sym := BinSym
  arity := fun _ => 2
  decEq := inferInstance

/-- Construct a binary flat application `f(a, b)` using pattern matching on `i.val`. -/
def mkBinApp {V : Type} (a b : V) : FlatApp binSig V :=
  FlatApp.mk .f (fun i => match i.val with | 0 => a | _ => b)

/-- Four-parameter enum `{z_1, z_2, z_3, z_4}` for Paper Examples `2.1` and `3.1`. -/
inductive Ex21Z : Type where
  -- Parameter `z_1`.
  | z1
  -- Parameter `z_2`.
  | z2
  -- Parameter `z_3`.
  | z3
  -- Parameter `z_4`.
  | z4
  deriving DecidableEq

/-- Helper: `EUFEquiv` is transitive. -/
theorem eufEquiv_trans {sig : Sig} {V : Type} {phi1 phi2 phi3 : QFForm sig V}
    (h12 : EUFEquiv phi1 phi2) (h23 : EUFEquiv phi2 phi3) : EUFEquiv phi1 phi3 :=
  fun M rho => (h12 M rho).trans (h23 M rho)

/-- Helper: `EUFEquiv` is symmetric. -/
theorem eufEquiv_symm {sig : Sig} {V : Type} {phi1 phi2 : QFForm sig V}
    (h12 : EUFEquiv phi1 phi2) : EUFEquiv phi2 phi1 :=
  fun M rho => (h12 M rho).symm

/-- Helper: two functions on `Fin 2` agreeing at `0` and `1` are equal. -/
theorem fin2_funext {alpha : Type} {f g : Fin 2 -> alpha}
    (h0 : f (Fin.mk 0 (Nat.zero_lt_succ 1)) = g (Fin.mk 0 (Nat.zero_lt_succ 1)))
    (h1 : f (Fin.mk 1 (Nat.lt_succ_self 1)) = g (Fin.mk 1 (Nat.lt_succ_self 1))) :
    f = g := by
  funext i
  cases i with
  | mk v hv =>
    cases v with
    | zero => exact h0
    | succ v' =>
      cases v' with
      | zero => exact h1
      | succ _ => omega

/-- Helper: two functions on `Fin 1` agreeing at `0` are equal. -/
theorem fin1_funext {alpha : Type} {f g : Fin 1 -> alpha}
    (h0 : f (Fin.mk 0 (Nat.zero_lt_succ 0)) = g (Fin.mk 0 (Nat.zero_lt_succ 0))) :
    f = g := by
  funext i
  cases i with
  | mk v hv =>
    cases v with
    | zero => exact h0
    | succ _ => omega

/-- Renaming commutes with `mkBinApp`. -/
theorem mkBinApp_mapVar {V W : Type} (g : V -> W) (a b : V) :
    (mkBinApp a b).mapVar g = mkBinApp (g a) (g b) := by
  unfold FlatApp.mapVar mkBinApp; congr 1; exact fin2_funext rfl rfl

/-- Evaluation of `mkBinApp` in any `binSig`-structure. -/
theorem evalFlatApp_mkBinApp {V : Type} (M : Struct binSig) (env : V -> M.Carrier) (a b : V) :
    evalFlatApp M env (mkBinApp a b) =
      M.interp .f (fun i => match i.val with | 0 => env a | _ => env b) := by
  unfold evalFlatApp mkBinApp; congr 1; exact fin2_funext rfl rfl

/-- Structural helper: a `TabState` whose `psi` consists solely of `.appEq` literals with
non-`e`-free pairwise-distinct LHS applications and whose `phi` has no reflexive disequality has
no applicable high-priority step `(1)-(3)`. -/
theorem noHighStep_of_appOnly {sig : Sig} {Z : Type} (s : TabState sig Z)
    (hphi : forall a, Not (Membership.mem s.phi (.varNeq a a)))
    (hpsi : forall l, Membership.mem s.psi l ->
      Exists fun t => Exists fun rhs => l = .appEq t rhs /\ isEFreeApp t = false)
    (huniq : forall p1 p2 p3 t a b,
      Not (s.psi = p1 ++ .appEq t a :: p2 ++ .appEq t b :: p3)) :
    Not (HasHighStep s) := by
  intro hhas
  cases hhas with
  | intro s' hstep =>
    cases hstep with
    | rule1_0b _ hcon =>
      cases hcon with
      | inl h1 =>
        cases h1 with | intro a ha =>
          cases hpsi _ ha with | intro _ ht => cases ht with | intro _ hh => cases hh.1
      | inr h2 =>
        cases h2 with | intro a ha => exact hphi a ha
    | rule1_0a pre post a _ heq =>
      have hm : Membership.mem s.psi (.varEq a a) := by rw [heq]; simp
      cases hpsi _ hm with | intro _ ht => cases ht with | intro _ hh => cases hh.1
    | rule1_i p1 p2 p3 t a b _ heq =>
      exact huniq p1 p2 p3 t a b heq
    | rule1_ii pre post l _ _ _ _ heq hor =>
      have hm : Membership.mem s.psi l := by rw [heq]; simp
      cases hpsi _ hm with | intro _ ht => cases ht with | intro _ hh =>
        cases hor with | inl h1 => rw [h1] at hh; cases hh.1 | inr h2 => rw [h2] at hh; cases hh.1
    | rule2 pre post l _ _ _ heq hm2 =>
      have hm : Membership.mem s.psi l := by rw [heq]; simp
      cases hpsi _ hm with | intro t ht => cases ht with | intro rhs hh =>
        rw [hh.1] at hm2; unfold matchRule2 at hm2
        cases rhs with
        | y _ => cases hm2
        | z _ => cases hm2
        | e _ =>
          dsimp only [flatAppToYZ] at hm2; rw [hh.2] at hm2; cases hm2
    | rule3 pre post l _ _ heq hf =>
      have hm : Membership.mem s.psi l := by rw [heq]; simp
      cases hpsi _ hm with | intro t ht => cases ht with | intro rhs hh =>
        rw [hh.1] at hf; dsimp only [flatLitToYZ, flatAppToYZ] at hf; rw [hh.2] at hf; cases hf

/-! ## Section 2: Negative Controls `NC1` and `NC3` -/

/-- Unary input literals `u(e_0) = z_0 /\ u(e_0) = z_1` for `NC1` Rule `(1.i)` and `NC3`. -/
def nc1Rule1iLits : List (FlatLit unarySig (Sum Nat TwoZ)) :=
  [.appEq (mkUnaryApp (.inl 0)) (.inr .z0),
   .appEq (mkUnaryApp (.inl 0)) (.inr .z1)]

/-- Child state after applying Rule `(1.i)` to `initTabState nc1Rule1iLits`. -/
def nc1Rule1iNext : TabState unarySig TwoZ :=
  { initTabState nc1Rule1iLits with
    psi := [.varEq (.z .z0) (.z .z1), .appEq (mkUnaryApp (.e 0)) (.z .z1)] }

/-- **Negative Control NC1 (Part 1 - Rule `(1.i)`):**
Rule `(1.i)` preserves naive `|Psi|` (`2 -> 2`), while strictly decreasing `funcAtomCount`
(`2 -> 1`), `tabMeasure []` (`5 -> 4`), and fixed-pool `tabMeasure` (Proposition 3.1). -/
theorem nc1_rule1_i_witness :
    let s := initTabState nc1Rule1iLits
    let V0 := fixedEFreePool (initZPool nc1Rule1iLits) (initNE nc1Rule1iLits)
    TabHighStep s nc1Rule1iNext /\
    nc1Rule1iNext.psi.length = s.psi.length /\
    funcAtomCount nc1Rule1iNext.psi < funcAtomCount s.psi /\
    tabMeasure [] s = 5 /\ tabMeasure [] nc1Rule1iNext = 4 /\
    tabMeasure V0 nc1Rule1iNext < tabMeasure V0 s := by
  let s := initTabState nc1Rule1iLits
  have hstep : TabHighStep s nc1Rule1iNext :=
    TabHighStep.rule1_i s [] [] [] (mkUnaryApp (.e 0)) (.z .z0) (.z .z1) rfl rfl
  have hdec := prop3_1_tabStep_measure_lt (initTabState_wf nc1Rule1iLits)
    (TabBranchStep.high hstep) nc1Rule1iNext (List.mem_cons_self ..)
  exact And.intro hstep (And.intro rfl (And.intro (by decide)
    (And.intro rfl (And.intro rfl hdec))))

/-- Input literals of Paper Example 3.1 (`f(z_1, e_0) = z_2 /\ f(z_3, e_0) = z_4`), also serving
as the `NC1` Rule `(4.0)` counter-witness. -/
def ex31Lits : List (FlatLit binSig (Sum Nat Ex21Z)) :=
  [.appEq (mkBinApp (.inr .z1) (.inl 0)) (.inr .z2),
   .appEq (mkBinApp (.inr .z3) (.inl 0)) (.inr .z4)]

/-- Simplified initial state for Paper Example 3.1. -/
def ex31InitState : TabState binSig Ex21Z :=
  { dag := [], phi := [],
    psi := [.appEq (mkBinApp (.z .z1) (.e 0)) (.z .z2),
            .appEq (mkBinApp (.z .z3) (.e 0)) (.z .z4)],
    closed := false, nextY := 0 }

/-- `initTabState ex31Lits` equals `ex31InitState`. -/
theorem initTabState_ex31_eq : initTabState ex31Lits = ex31InitState := by
  unfold initTabState ex31Lits ex31InitState
  simp only [List.map_cons, List.map_nil, FlatLit.mapVar, mkBinApp_mapVar]

/-- Rule `(4.0)` child state of `initTabState ex31Lits`. -/
def ex31Child40 : TabState binSig Ex21Z :=
  { ex31InitState with
    phi := [.varEq (.inr .z1) (.inr .z3)],
    psi := [.varEq (.z .z2) (.z .z4), .appEq (mkBinApp (.z .z1) (.e 0)) (.z .z2)] }

/-- Rule `(4.1)` child state of `initTabState ex31Lits`. -/
def ex31Child41 : TabState binSig Ex21Z :=
  { ex31InitState with
    phi := [.varNeq (.inr .z1) (.inr .z3)] }

/-- **Negative Control NC1 (Part 2 - Rule `(4.0)`):**
Splitting Rule `(4.0)` preserves naive `|Psi|` (`2 -> 2`), while strictly decreasing
`funcAtomCount` (`2 -> 1`) and fixed-pool `tabMeasure` on both children (Proposition 3.1). -/
theorem nc1_rule4_0_witness :
    let s := initTabState ex31Lits
    let V0 := fixedEFreePool (initZPool ex31Lits) (initNE ex31Lits)
    findTabStep? s = some [ex31Child40, ex31Child41] /\
    TabBranchStep s [ex31Child40, ex31Child41] /\
    ex31Child40.psi.length = s.psi.length /\
    funcAtomCount ex31Child40.psi < funcAtomCount s.psi /\
    tabMeasure V0 ex31Child40 < tabMeasure V0 s /\
    tabMeasure V0 ex31Child41 < tabMeasure V0 s := by
  let s := initTabState ex31Lits
  have hfind : findTabStep? s = some [ex31Child40, ex31Child41] := by
    change findTabStep? (initTabState ex31Lits) = _
    rw [initTabState_ex31_eq]; rfl
  have hstep : TabBranchStep s [ex31Child40, ex31Child41] :=
    (findTabStep?_spec s).1 [ex31Child40, ex31Child41] hfind
  have hlt40 := prop3_1_tabStep_measure_lt (initTabState_wf ex31Lits) hstep
    ex31Child40 (List.mem_cons_self ..)
  have hlt41 := prop3_1_tabStep_measure_lt (initTabState_wf ex31Lits) hstep
    ex31Child41 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact And.intro hfind (And.intro hstep (And.intro rfl
    (And.intro (by decide) (And.intro hlt40 hlt41))))

/-- Pre-step state for `NC1` Rule `(2)` dynamic missing-disequality jump witness. -/
def nc1Rule2State : TabState unarySig TwoZ :=
  { dag := [], phi := [], psi := [.varEq (.e 0) (.z .z0)], closed := false, nextY := 0 }

/-- Post-step state after applying Rule `(2)` (`e_0 -> y_0 := z_0`) to `nc1Rule2State`. -/
def nc1Rule2Next : TabState unarySig TwoZ :=
  { dag := [DagEntry.mk 0 (.var (.inr .z0))], phi := [], psi := [], closed := false, nextY := 1 }

/-- **Negative Control NC1 (Part 3 - Rule `(2)` Dynamic Missing-Disequality Jump):**
Introducing `y_0` via Rule `(2)` causes the naive dynamic `e`-free missing-disequality count to
jump `1 -> 3`, whereas fixed-pool `tabC2` stays `3 -> 3` and `tabMeasure` strictly decreases
`5 -> 4`. -/
theorem nc1_rule2_dynamic_diseq_witness :
    let dynBefore : List (Sum Nat TwoZ) := [.inr .z0, .inr .z1]
    let dynAfter : List (Sum Nat TwoZ) := [.inl 0, .inr .z0, .inr .z1]
    let V0 := fixedEFreePool [TwoZ.z0, TwoZ.z1] 1
    TabHighStep nc1Rule2State nc1Rule2Next /\
    tabC2 dynBefore nc1Rule2State = 1 /\
    tabC2 dynAfter nc1Rule2Next = 3 /\
    tabC2 V0 nc1Rule2State = 3 /\
    tabC2 V0 nc1Rule2Next = 3 /\
    tabMeasure V0 nc1Rule2State = 5 /\
    tabMeasure V0 nc1Rule2Next = 4 := by
  have hstep : TabHighStep nc1Rule2State nc1Rule2Next :=
    TabHighStep.rule2 nc1Rule2State [] [] (.varEq (.e 0) (.z .z0)) 0 (.var (.inr .z0)) rfl rfl rfl
  exact And.intro hstep (And.intro rfl (And.intro rfl
    (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))

/-- Input literals of Paper Example 2.1 (`f(e_0, z_1) = z_2 /\ f(e_0, z_3) = z_4`). -/
def ex21Lits : List (FlatLit binSig (Sum Nat Ex21Z)) :=
  [.appEq (mkBinApp (.inl 0) (.inr .z1)) (.inr .z2),
   .appEq (mkBinApp (.inl 0) (.inr .z3)) (.inr .z4)]

/-- Simplified initial state for Paper Example 2.1. -/
def ex21InitState : TabState binSig Ex21Z :=
  { dag := [], phi := [],
    psi := [.appEq (mkBinApp (.e 0) (.z .z1)) (.z .z2),
            .appEq (mkBinApp (.e 0) (.z .z3)) (.z .z4)],
    closed := false, nextY := 0 }

/-- `initTabState ex21Lits` equals `ex21InitState`. -/
theorem initTabState_ex21_eq : initTabState ex21Lits = ex21InitState := by
  unfold initTabState ex21Lits ex21InitState
  simp only [List.map_cons, List.map_nil, FlatLit.mapVar, mkBinApp_mapVar]

/-- **Negative Control NC3 (Remark 3.4 Unary Zero-Split vs Binary Branching):**
Over the unary signature `unarySig`, `runTableaux` produces a single leaf (`length = 1`), every
`TabBranchStep` is a singleton high-priority step (`rem3_4_unary_no_split`), and any branch path
from `initTabState nc1Rule1iLits` has length `<= 5` (`rem3_4_unary_linear_bound`). In contrast,
over binary `binSig` (Paper Example 2.1), `findTabStep?` splits immediately into `2` children. -/
theorem nc3_unary_zero_split_vs_binary :
    IsUnarySig unarySig /\
    (runTableaux nc1Rule1iLits).length = 1 /\
    (forall (s : TabState unarySig TwoZ) (cs : List (TabState unarySig TwoZ)),
      TabBranchStep s cs -> Exists fun s' => cs = [s'] /\ TabHighStep s s') /\
    (forall (k : Nat) (sEnd : TabState unarySig TwoZ),
      TabBranchPath k (initTabState nc1Rule1iLits) sEnd -> k <= 5) /\
    (Exists fun cs : List (TabState binSig Ex21Z) =>
      findTabStep? (initTabState ex21Lits) = some cs /\
      TabBranchStep (initTabState ex21Lits) cs /\ cs.length = 2) := by
  have hunary : IsUnarySig unarySig := fun _ => Nat.le_refl 1
  refine And.intro hunary (And.intro rfl (And.intro (fun _ _ h => rem3_4_unary_no_split hunary h)
    (And.intro (fun k sEnd hpath => rem3_4_unary_linear_bound hunary hpath) ?_)))
  let c40 : TabState binSig Ex21Z :=
    { ex21InitState with
      phi := [.varEq (.inr .z1) (.inr .z3)],
      psi := [.varEq (.z .z2) (.z .z4), .appEq (mkBinApp (.e 0) (.z .z1)) (.z .z2)] }
  let c41 : TabState binSig Ex21Z :=
    { ex21InitState with
      phi := [.varNeq (.inr .z1) (.inr .z3)] }
  have hfind : findTabStep? (initTabState ex21Lits) = some [c40, c41] := by
    rw [initTabState_ex21_eq]; rfl
  exact Exists.intro [c40, c41] (And.intro hfind
    (And.intro ((findTabStep?_spec (initTabState ex21Lits)).1 [c40, c41] hfind) rfl))

/-! ## Section 3: Verified Paper Examples (`2.1`, `3.1`, `3.2/4.4`, `3.3`, `4.1-4.3`) -/

/-- Closed-form target UI `z_1 = z_3 -> z_2 = z_4` for Paper Examples `2.1` and `3.1`. -/
def ex21Target : QFForm binSig Ex21Z :=
  .imp (.eq (.var .z1) (.var .z3)) (.eq (.var .z2) (.var .z4))

/-- **Paper Example 2.1 (`HasCoverByExtensions`):**
`z_1 = z_3 -> z_2 = z_4` satisfies Cover-by-Extensions for
`Exists e_0. f(e_0, z_1) = z_2 /\ f(e_0, z_3) = z_4`. -/
theorem ex21_hasCover : HasCoverByExtensions (flatListToQF ex21Lits) ex21Target := by
  refine And.intro ?_ ?_
  . intro M rhoE rhoZ hphi h13
    have hl := (evalFlatList_eq_evalQF M (Sum.elim rhoE rhoZ) ex21Lits).mpr hphi
    have h1 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkBinApp (.inl 0) (.inr .z1)) = rhoZ .z2 :=
      hl _ (List.mem_cons_self ..)
    have h2 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkBinApp (.inl 0) (.inr .z3)) = rhoZ .z4 :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [evalFlatApp_mkBinApp] at h1 h2
    have heq : M.interp .f (fun i => match i.val with | 0 => rhoE 0 | _ => rhoZ .z1) =
        M.interp .f (fun i => match i.val with | 0 => rhoE 0 | _ => rhoZ .z3) := by
      congr 1; exact fin2_funext rfl h13
    exact (heq.symm.trans h1).symm.trans h2
  . intro M rhoZ hpsi
    letI := Classical.propDecidable
    let N : Struct binSig := {
      Carrier := Sum M.Carrier Unit
      interp := fun _ args =>
        match args (Fin.mk 0 (Nat.zero_lt_succ 1)), args (Fin.mk 1 (Nat.lt_succ_self 1)) with
        | .inl a0, .inl a1 => .inl (M.interp .f (fun i => match i.val with | 0 => a0 | _ => a1))
        | .inr (), .inl m =>
          if m = rhoZ .z1 then .inl (rhoZ .z2)
          else if m = rhoZ .z3 then .inl (rhoZ .z4)
          else .inr ()
        | _, _ => .inr ()
      nonempty := Nonempty.intro (.inr ())
    }
    let mu : Emb M N := {
      fn := Sum.inl
      inj := fun _ _ h => Sum.inl.inj h
      map_interp := fun sym args => by
        cases sym
        dsimp only [N]
        congr 1; congr 1; exact fin2_funext rfl rfl
    }
    refine Exists.intro N (Exists.intro mu (Exists.intro (fun _ => .inr ()) ?_))
    apply (evalFlatList_eq_evalQF N _ ex21Lits).mp
    intro l hl
    simp only [ex21Lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    cases hl with
    | inl h1 =>
      rw [h1]; dsimp only [evalFlatLit, evalFlatApp, mkBinApp, N, mu, Sum.elim]
      simp only [ite_true]
    | inr h2 =>
      rw [h2]; dsimp only [evalFlatLit, evalFlatApp, mkBinApp, N, mu, Sum.elim]
      by_cases h31 : rhoZ .z3 = rhoZ .z1
      . simp only [h31, ite_true]; exact congrArg Sum.inl (hpsi h31.symm)
      . simp only [h31, ite_false, ite_true]

/-- Fuel-0 saturated clause set for Paper Example 2.1. -/
def ex21S3 : List (HornClause binSig Ex21Z) :=
  pruneSubsumed (saturateStep2Fuel (condZPool ex21Lits) 0
    (step1Clauses (condZPool ex21Lits) ex21Lits))

/-- **Paper Example 2.1 (Verified UI Equivalence):**
`tableauxFlatUI`, fuel-closed `condFlatUI_of_S3`, and `condFlatUI` are all EUF-equivalent to
`z_1 = z_3 -> z_2 = z_4`. -/
theorem ex21_ui_equiv :
    IsEUFUniformInterpolant (flatListToQF ex21Lits) ex21Target /\
    IsSaturatedS3 ex21Lits ex21S3 /\
    EUFEquiv (tableauxFlatUI .z1 ex21Lits) ex21Target /\
    EUFEquiv (condFlatUI_of_S3 (condEPool ex21Lits) ex21S3) ex21Target /\
    EUFEquiv (condFlatUI ex21Lits) ex21Target := by
  have hUI := lemma5_1_cover_by_extensions_suff ex21_hasCover
  have hsat : IsSaturatedS3 ex21Lits ex21S3 := isSaturatedS3_of_fuel_closed ex21Lits 0 rfl
  exact And.intro hUI (And.intro hsat
    (And.intro (ui_unique (theorem5_1_tableauxFlatUI .z1 ex21Lits).2 hUI)
      (And.intro (ui_unique (theorem5_2_of_saturated ex21Lits ex21S3 hsat).2 hUI)
        (ui_unique (theorem5_2_condFlatUI ex21Lits).2 hUI))))

/-- **Paper Example 3.1 (`HasCoverByExtensions`):**
`z_1 = z_3 -> z_2 = z_4` satisfies Cover-by-Extensions for
`Exists e_0. f(z_1, e_0) = z_2 /\ f(z_3, e_0) = z_4`. -/
theorem ex31_hasCover : HasCoverByExtensions (flatListToQF ex31Lits) ex21Target := by
  refine And.intro ?_ ?_
  . intro M rhoE rhoZ hphi h13
    have hl := (evalFlatList_eq_evalQF M (Sum.elim rhoE rhoZ) ex31Lits).mpr hphi
    have h1 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkBinApp (.inr .z1) (.inl 0)) = rhoZ .z2 :=
      hl _ (List.mem_cons_self ..)
    have h2 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkBinApp (.inr .z3) (.inl 0)) = rhoZ .z4 :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [evalFlatApp_mkBinApp] at h1 h2
    have heq : M.interp .f (fun i => match i.val with | 0 => rhoZ .z1 | _ => rhoE 0) =
        M.interp .f (fun i => match i.val with | 0 => rhoZ .z3 | _ => rhoE 0) := by
      congr 1; exact fin2_funext h13 rfl
    exact (heq.symm.trans h1).symm.trans h2
  . intro M rhoZ hpsi
    letI := Classical.propDecidable
    let N : Struct binSig := {
      Carrier := Sum M.Carrier Unit
      interp := fun _ args =>
        match args (Fin.mk 0 (Nat.zero_lt_succ 1)), args (Fin.mk 1 (Nat.lt_succ_self 1)) with
        | .inl a0, .inl a1 => .inl (M.interp .f (fun i => match i.val with | 0 => a0 | _ => a1))
        | .inl m, .inr () =>
          if m = rhoZ .z1 then .inl (rhoZ .z2)
          else if m = rhoZ .z3 then .inl (rhoZ .z4)
          else .inr ()
        | _, _ => .inr ()
      nonempty := Nonempty.intro (.inr ())
    }
    let mu : Emb M N := {
      fn := Sum.inl
      inj := fun _ _ h => Sum.inl.inj h
      map_interp := fun sym args => by
        cases sym
        dsimp only [N]
        congr 1; congr 1; exact fin2_funext rfl rfl
    }
    refine Exists.intro N (Exists.intro mu (Exists.intro (fun _ => .inr ()) ?_))
    apply (evalFlatList_eq_evalQF N _ ex31Lits).mp
    intro l hl
    simp only [ex31Lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    cases hl with
    | inl h1 =>
      rw [h1]; dsimp only [evalFlatLit, evalFlatApp, mkBinApp, N, mu, Sum.elim]
      simp only [ite_true]
    | inr h2 =>
      rw [h2]; dsimp only [evalFlatLit, evalFlatApp, mkBinApp, N, mu, Sum.elim]
      by_cases h31 : rhoZ .z3 = rhoZ .z1
      . simp only [h31, ite_true]; exact congrArg Sum.inl (hpsi h31.symm)
      . simp only [h31, ite_false, ite_true]

/-- **Paper Example 3.1 (Verified Splitting Step and UI Equivalence):**
`findTabStep?` splits `initTabState ex31Lits` into `(4.0)` and `(4.1)` children, and both
`tableauxFlatUI` and `condFlatUI` are EUF-equivalent to `z_1 = z_3 -> z_2 = z_4`. -/
theorem ex31_ui_equiv :
    findTabStep? (initTabState ex31Lits) = some [ex31Child40, ex31Child41] /\
    EUFEquiv (tableauxFlatUI .z1 ex31Lits) ex21Target /\
    EUFEquiv (condFlatUI ex31Lits) ex21Target := by
  have hUI := lemma5_1_cover_by_extensions_suff ex31_hasCover
  exact And.intro nc1_rule4_0_witness.1
    (And.intro (ui_unique (theorem5_1_tableauxFlatUI .z1 ex31Lits).2 hUI)
      (ui_unique (theorem5_2_condFlatUI ex31Lits).2 hUI))

/-- Function symbols for Paper Examples `3.2` and `4.4`: binary `f, g` and unary `h`. -/
inductive Ex32Sym : Type where
  -- Binary symbol `f`.
  | f
  -- Binary symbol `g`.
  | g
  -- Unary symbol `h`.
  | h
  deriving DecidableEq

/-- Signature for Paper Examples `3.2` and `4.4`. -/
def ex32Sig : Sig where
  Sym := Ex32Sym
  arity := fun s => match s with | .f => 2 | .g => 2 | .h => 1
  decEq := inferInstance

/-- Parameters `{z_0, z_1, z_2, z_3, z_4}` for Paper Examples `3.2` and `4.4`. -/
inductive Ex32Z : Type where
  -- Parameter `z_0`.
  | z0
  -- Parameter `z_1`.
  | z1
  -- Parameter `z_2`.
  | z2
  -- Parameter `z_3`.
  | z3
  -- Parameter `z_4`.
  | z4
  deriving DecidableEq

/-- Construct a binary `f` application in `ex32Sig`. -/
def mkEx32F {V : Type} (a b : V) : FlatApp ex32Sig V :=
  FlatApp.mk .f (fun i => match i.val with | 0 => a | _ => b)

/-- Construct a binary `g` application in `ex32Sig`. -/
def mkEx32G {V : Type} (a b : V) : FlatApp ex32Sig V :=
  FlatApp.mk .g (fun i => match i.val with | 0 => a | _ => b)

/-- Construct a unary `h` application in `ex32Sig`. -/
def mkEx32H {V : Type} (a : V) : FlatApp ex32Sig V :=
  FlatApp.mk .h (fun _ => a)

/-- Evaluation helper for `mkEx32F`. -/
theorem evalFlatApp_mkEx32F {V : Type} (M : Struct ex32Sig) (env : V -> M.Carrier) (a b : V) :
    evalFlatApp M env (mkEx32F a b) =
      M.interp .f (fun i => match i.val with | 0 => env a | _ => env b) := by
  unfold evalFlatApp mkEx32F; congr 1; exact fin2_funext rfl rfl

/-- Evaluation helper for `mkEx32G`. -/
theorem evalFlatApp_mkEx32G {V : Type} (M : Struct ex32Sig) (env : V -> M.Carrier) (a b : V) :
    evalFlatApp M env (mkEx32G a b) =
      M.interp .g (fun i => match i.val with | 0 => env a | _ => env b) := by
  unfold evalFlatApp mkEx32G; congr 1; exact fin2_funext rfl rfl

/-- Flattened input literals of Paper Examples `3.2` and `4.4`:
`g(z_4, e_0) = z_0 /\ f(z_2, e_0) = e_1 /\ g(z_3, e_0) = e_1 /\ f(z_1, e_0) = e_2 /\ h(e_2) = z_0`. -/
def ex32Lits : List (FlatLit ex32Sig (Sum Nat Ex32Z)) :=
  [.appEq (mkEx32G (.inr .z4) (.inl 0)) (.inr .z0),
   .appEq (mkEx32F (.inr .z2) (.inl 0)) (.inl 1),
   .appEq (mkEx32G (.inr .z3) (.inl 0)) (.inl 1),
   .appEq (mkEx32F (.inr .z1) (.inl 0)) (.inl 2),
   .appEq (mkEx32H (.inl 2)) (.inr .z0)]

/-- Closed-form target UI `(z_1 = z_2 /\ z_3 = z_4) -> h(z_0) = z_0` for Examples `3.2` and `4.4`. -/
def ex32Target : QFForm ex32Sig Ex32Z :=
  .imp (.and (.eq (.var .z1) (.var .z2)) (.eq (.var .z3) (.var .z4)))
    (.eq (.app .h (fun _ => .var .z0)) (.var .z0))

/-- Three fresh domain witnesses `{e0, e1, e2}` for extending-model constructions. -/
inductive Fresh3 : Type where
  -- Fresh element for `e_0`.
  | e0
  -- Fresh element for `e_1`.
  | e1
  -- Fresh element for `e_2`.
  | e2
  deriving DecidableEq

/-- **Paper Examples `3.2` and `4.4` (`HasCoverByExtensions`):**
`(z_1 = z_2 /\ z_3 = z_4) -> h(z_0) = z_0` satisfies Cover-by-Extensions for `ex32Lits`. -/
theorem ex32_hasCover : HasCoverByExtensions (flatListToQF ex32Lits) ex32Target := by
  refine And.intro ?_ ?_
  . intro M rhoE rhoZ hphi hcond
    have hl := (evalFlatList_eq_evalQF M (Sum.elim rhoE rhoZ) ex32Lits).mpr hphi
    have hg4 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkEx32G (.inr .z4) (.inl 0)) = rhoZ .z0 :=
      hl _ (List.mem_cons_self ..)
    have hf2 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkEx32F (.inr .z2) (.inl 0)) = rhoE 1 :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hg3 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkEx32G (.inr .z3) (.inl 0)) = rhoE 1 :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hf1 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkEx32F (.inr .z1) (.inl 0)) = rhoE 2 :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))
    have hh2 : M.interp .h (fun _ => rhoE 2) = rhoZ .z0 :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rw [evalFlatApp_mkEx32G] at hg4 hg3
    rw [evalFlatApp_mkEx32F] at hf2 hf1
    have hgEq : M.interp .g (fun i => match i.val with | 0 => rhoZ .z3 | _ => rhoE 0) =
        M.interp .g (fun i => match i.val with | 0 => rhoZ .z4 | _ => rhoE 0) := by
      congr 1; exact fin2_funext hcond.2 rfl
    have he1 : rhoE 1 = rhoZ .z0 := (hgEq.symm.trans hg3).symm.trans hg4
    have hfEq : M.interp .f (fun i => match i.val with | 0 => rhoZ .z1 | _ => rhoE 0) =
        M.interp .f (fun i => match i.val with | 0 => rhoZ .z2 | _ => rhoE 0) := by
      congr 1; exact fin2_funext hcond.1 rfl
    have he2 : rhoE 2 = rhoZ .z0 := ((hfEq.symm.trans hf1).symm.trans hf2).trans he1
    have hhEq : M.interp .h (fun _ => rhoZ .z0) = M.interp .h (fun _ => rhoE 2) := by
      congr 1; exact fin1_funext he2.symm
    exact hhEq.trans hh2
  . intro M rhoZ hpsi
    letI := Classical.propDecidable
    let valE1 : Sum M.Carrier Fresh3 :=
      if rhoZ .z3 = rhoZ .z4 then .inl (rhoZ .z0) else .inr .e1
    let valE2 : Sum M.Carrier Fresh3 :=
      if rhoZ .z1 = rhoZ .z2 then valE1 else .inr .e2
    let rhoE : Nat -> Sum M.Carrier Fresh3 := fun k =>
      match k with
      | 0 => .inr .e0
      | 1 => valE1
      | 2 => valE2
      | _ => .inr .e0
    let N : Struct ex32Sig := {
      Carrier := Sum M.Carrier Fresh3
      interp := fun sym args =>
        match sym with
        | .f =>
          match args (Fin.mk 0 (Nat.zero_lt_succ 1)), args (Fin.mk 1 (Nat.lt_succ_self 1)) with
          | .inl a0, .inl a1 => .inl (M.interp .f (fun i => match i.val with | 0 => a0 | _ => a1))
          | .inl m, .inr .e0 =>
            if m = rhoZ .z2 then valE1
            else if m = rhoZ .z1 then valE2
            else .inr .e0
          | _, _ => .inr .e0
        | .g =>
          match args (Fin.mk 0 (Nat.zero_lt_succ 1)), args (Fin.mk 1 (Nat.lt_succ_self 1)) with
          | .inl a0, .inl a1 => .inl (M.interp .g (fun i => match i.val with | 0 => a0 | _ => a1))
          | .inl m, .inr .e0 =>
            if m = rhoZ .z4 then .inl (rhoZ .z0)
            else if m = rhoZ .z3 then valE1
            else .inr .e0
          | _, _ => .inr .e0
        | .h =>
          match args (Fin.mk 0 (Nat.zero_lt_succ 0)) with
          | .inl a0 => .inl (M.interp .h (fun _ => a0))
          | .inr _ => .inl (rhoZ .z0)
      nonempty := Nonempty.intro (.inr .e0)
    }
    let mu : Emb M N := {
      fn := Sum.inl
      inj := fun _ _ h => Sum.inl.inj h
      map_interp := fun sym args => by
        cases sym with
        | f => dsimp only [N]; congr 1; congr 1; exact fin2_funext rfl rfl
        | g => dsimp only [N]; congr 1; congr 1; exact fin2_funext rfl rfl
        | h => dsimp only [N]; congr 1; congr 1; exact fin1_funext rfl
    }
    refine Exists.intro N (Exists.intro mu (Exists.intro rhoE ?_))
    apply (evalFlatList_eq_evalQF N _ ex32Lits).mp
    intro l hl
    simp only [ex32Lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    cases hl with
    | inl h1 =>
      rw [h1]; dsimp only [evalFlatLit, evalFlatApp, mkEx32G, N, mu, Sum.elim, rhoE]
      simp only [ite_true]
    | inr h2 => cases h2 with
      | inl h3 =>
        rw [h3]; dsimp only [evalFlatLit, evalFlatApp, mkEx32F, N, mu, Sum.elim, rhoE]
        simp only [ite_true]
      | inr h4 => cases h4 with
        | inl h5 =>
          rw [h5]; dsimp only [evalFlatLit, evalFlatApp, mkEx32G, N, mu, Sum.elim, rhoE, valE1]
          by_cases h34 : rhoZ .z3 = rhoZ .z4
          . simp only [h34, ite_true]
          . simp only [h34, ite_false, ite_true]
        | inr h6 => cases h6 with
          | inl h7 =>
            rw [h7]; dsimp only [evalFlatLit, evalFlatApp, mkEx32F, N, mu, Sum.elim, rhoE, valE2]
            by_cases h12 : rhoZ .z1 = rhoZ .z2
            . simp only [h12, ite_true]
            . simp only [h12, ite_false, ite_true]
          | inr h8 =>
            rw [h8]; dsimp only [evalFlatLit, evalFlatApp, mkEx32H, N, mu, Sum.elim, rhoE, valE2]
            by_cases h12 : rhoZ .z1 = rhoZ .z2
            . simp only [h12, ite_true, valE1]
              by_cases h34 : rhoZ .z3 = rhoZ .z4
              . simp only [h34, ite_true]
                exact congrArg Sum.inl (hpsi (And.intro h12 h34))
              . simp only [h34, ite_false]
            . simp only [h12, ite_false]

/-- Fuel-4 saturated clause set `S_3` for Paper Examples `3.2` and `4.4`. -/
def ex32S3 : List (HornClause ex32Sig Ex32Z) :=
  pruneSubsumed (saturateStep2Fuel (condZPool ex32Lits) 4
    (step1Clauses (condZPool ex32Lits) ex32Lits))

/-- **Paper Examples `3.2` and `4.4` (Verified Saturation and UI Equivalence):**
Step 2 saturates within fuel `4` (`findStep2New? = none`), and `tableauxFlatUI`,
`condFlatUI_of_S3`, and `condFlatUI` are all EUF-equivalent to
`(z_1 = z_2 /\ z_3 = z_4) -> h(z_0) = z_0`. -/
theorem ex32_ex44_ui_equiv :
    IsSaturatedS3 ex32Lits ex32S3 /\
    EUFEquiv (tableauxFlatUI .z0 ex32Lits) ex32Target /\
    EUFEquiv (condFlatUI_of_S3 (condEPool ex32Lits) ex32S3) ex32Target /\
    EUFEquiv (condFlatUI ex32Lits) ex32Target := by
  have hUI := lemma5_1_cover_by_extensions_suff ex32_hasCover
  have hsat : IsSaturatedS3 ex32Lits ex32S3 := isSaturatedS3_of_fuel_closed ex32Lits 4 rfl
  exact And.intro hsat
    (And.intro (ui_unique (theorem5_1_tableauxFlatUI .z0 ex32Lits).2 hUI)
      (And.intro (ui_unique (theorem5_2_of_saturated ex32Lits ex32S3 hsat).2 hUI)
        (ui_unique (theorem5_2_condFlatUI ex32Lits).2 hUI)))

/-- Parameters `{z_1, z_2, z_3, z_4, s_1, s_2, t}` for Paper Example `3.3` (Gulwani-Musuvathi). -/
inductive Ex33Z : Type where
  -- Parameter `z_1`.
  | z1
  -- Parameter `z_2`.
  | z2
  -- Parameter `z_3`.
  | z3
  -- Parameter `z_4`.
  | z4
  -- Parameter `s_1`.
  | s1
  -- Parameter `s_2`.
  | s2
  -- Parameter `t`.
  | t
  deriving DecidableEq

/-- Flattened input literals of Paper Example `3.3` (Gulwani-Musuvathi):
`f(z_3, e_0) = s_1 /\ f(z_4, e_0) = s_2 /\ f(z_1, e_0) = e_1 /\ f(z_2, e_0) = e_2 /\ f(e_1, e_2) = t`. -/
def ex33Lits : List (FlatLit binSig (Sum Nat Ex33Z)) :=
  [.appEq (mkBinApp (.inr .z3) (.inl 0)) (.inr .s1),
   .appEq (mkBinApp (.inr .z4) (.inl 0)) (.inr .s2),
   .appEq (mkBinApp (.inr .z1) (.inl 0)) (.inl 1),
   .appEq (mkBinApp (.inr .z2) (.inl 0)) (.inl 2),
   .appEq (mkBinApp (.inl 1) (.inl 2)) (.inr .t)]

/-- Simplified initial state for Paper Example `3.3`. -/
def ex33InitState : TabState binSig Ex33Z :=
  { dag := [], phi := [],
    psi := [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
            .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2),
            .appEq (mkBinApp (.z .z1) (.e 0)) (.e 1),
            .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
            .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)],
    closed := false, nextY := 0 }

/-- `initTabState ex33Lits` equals `ex33InitState`. -/
theorem initTabState_ex33_eq : initTabState ex33Lits = ex33InitState := by
  unfold initTabState ex33Lits ex33InitState
  simp only [List.map_cons, List.map_nil, FlatLit.mapVar, mkBinApp_mapVar]

/-- Helper: binary term `f(a, b)` over `Ex33Z`. -/
def ex33FTerm (a b : Ex33Z) : Term binSig Ex33Z :=
  .app .f (fun i => match i.val with | 0 => .var a | _ => .var b)

/-- Closed-form target UI of Paper Example `3.3` (Gulwani-Musuvathi):
`(z_3 = z_4 -> s_1 = s_2) /\ bigwedge_{i,j in {3,4}} (z_1 = z_i /\ z_2 = z_j -> t = f(s_{i-2}, s_{j-2}))`. -/
def ex33Target : QFForm binSig Ex33Z :=
  .and (.imp (.eq (.var .z3) (.var .z4)) (.eq (.var .s1) (.var .s2)))
    (.and (.imp (.and (.eq (.var .z1) (.var .z3)) (.eq (.var .z2) (.var .z3)))
        (.eq (.var .t) (ex33FTerm .s1 .s1)))
      (.and (.imp (.and (.eq (.var .z1) (.var .z3)) (.eq (.var .z2) (.var .z4)))
          (.eq (.var .t) (ex33FTerm .s1 .s2)))
        (.and (.imp (.and (.eq (.var .z1) (.var .z4)) (.eq (.var .z2) (.var .z3)))
            (.eq (.var .t) (ex33FTerm .s2 .s1)))
          (.imp (.and (.eq (.var .z1) (.var .z4)) (.eq (.var .z2) (.var .z4)))
            (.eq (.var .t) (ex33FTerm .s2 .s2))))))

/-- **Paper Example `3.3` (`HasCoverByExtensions`):**
`ex33Target` satisfies Cover-by-Extensions for the Gulwani-Musuvathi constraint `ex33Lits`. -/
theorem ex33_hasCover : HasCoverByExtensions (flatListToQF ex33Lits) ex33Target := by
  refine And.intro ?_ ?_
  . intro M rhoE rhoZ hphi
    have hl := (evalFlatList_eq_evalQF M (Sum.elim rhoE rhoZ) ex33Lits).mpr hphi
    have h1 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkBinApp (.inr .z3) (.inl 0)) = rhoZ .s1 :=
      hl _ (List.mem_cons_self ..)
    have h2 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkBinApp (.inr .z4) (.inl 0)) = rhoZ .s2 :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkBinApp (.inr .z1) (.inl 0)) = rhoE 1 :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have h4 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkBinApp (.inr .z2) (.inl 0)) = rhoE 2 :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))))
    have h5 : evalFlatApp M (Sum.elim rhoE rhoZ) (mkBinApp (.inl 1) (.inl 2)) = rhoZ .t :=
      hl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    rw [evalFlatApp_mkBinApp] at h1 h2 h3 h4 h5
    have hEqF : forall (a b ra rb : M.Carrier),
        M.interp .f (fun i => match i.val with | 0 => a | _ => rhoE 0) = ra ->
        M.interp .f (fun i => match i.val with | 0 => b | _ => rhoE 0) = rb ->
        a = b -> ra = rb := fun a b ra rb ha hb hab => by
      have heq : M.interp .f (fun i => match i.val with | 0 => a | _ => rhoE 0) =
          M.interp .f (fun i => match i.val with | 0 => b | _ => rhoE 0) := by
        congr 1; exact fin2_funext hab rfl
      exact (heq.symm.trans ha).symm.trans hb
    have hApp : forall (a b : Ex33Z), rhoE 1 = rhoZ a -> rhoE 2 = rhoZ b ->
        rhoZ .t = evalTerm M rhoZ (ex33FTerm a b) := fun a b he1 he2 => by
      rw [<- h5]; unfold ex33FTerm evalTerm; congr 1; exact fin2_funext he1 he2
    refine And.intro (fun h34 => hEqF _ _ _ _ h1 h2 h34)
      (And.intro (fun hc => hApp .s1 .s1 (hEqF _ _ _ _ h3 h1 hc.1) (hEqF _ _ _ _ h4 h1 hc.2))
        (And.intro (fun hc => hApp .s1 .s2 (hEqF _ _ _ _ h3 h1 hc.1) (hEqF _ _ _ _ h4 h2 hc.2))
          (And.intro (fun hc => hApp .s2 .s1 (hEqF _ _ _ _ h3 h2 hc.1) (hEqF _ _ _ _ h4 h1 hc.2))
            (fun hc => hApp .s2 .s2 (hEqF _ _ _ _ h3 h2 hc.1) (hEqF _ _ _ _ h4 h2 hc.2)))))
  . intro M rhoZ hpsi
    letI := Classical.propDecidable
    let valE1 : Sum M.Carrier Fresh3 :=
      if rhoZ .z1 = rhoZ .z3 then .inl (rhoZ .s1)
      else if rhoZ .z1 = rhoZ .z4 then .inl (rhoZ .s2)
      else .inr .e1
    let valE2 : Sum M.Carrier Fresh3 :=
      if rhoZ .z2 = rhoZ .z3 then .inl (rhoZ .s1)
      else if rhoZ .z2 = rhoZ .z4 then .inl (rhoZ .s2)
      else if rhoZ .z2 = rhoZ .z1 then .inr .e1
      else .inr .e2
    let rhoE : Nat -> Sum M.Carrier Fresh3 := fun k =>
      match k with
      | 0 => .inr .e0
      | 1 => valE1
      | 2 => valE2
      | _ => .inr .e0
    let N : Struct binSig := {
      Carrier := Sum M.Carrier Fresh3
      interp := fun _ args =>
        match args (Fin.mk 0 (Nat.zero_lt_succ 1)), args (Fin.mk 1 (Nat.lt_succ_self 1)) with
        | .inl a0, .inl a1 => .inl (M.interp .f (fun i => match i.val with | 0 => a0 | _ => a1))
        | .inl m, .inr .e0 =>
          if m = rhoZ .z3 then .inl (rhoZ .s1)
          else if m = rhoZ .z4 then .inl (rhoZ .s2)
          else if m = rhoZ .z1 then valE1
          else if m = rhoZ .z2 then valE2
          else .inr .e0
        | _, _ => .inl (rhoZ .t)
      nonempty := Nonempty.intro (.inr .e0)
    }
    let mu : Emb M N := {
      fn := Sum.inl
      inj := fun _ _ h => Sum.inl.inj h
      map_interp := fun sym args => by
        cases sym; dsimp only [N]; congr 1; congr 1; exact fin2_funext rfl rfl
    }
    refine Exists.intro N (Exists.intro mu (Exists.intro rhoE ?_))
    apply (evalFlatList_eq_evalQF N _ ex33Lits).mp
    intro l hl
    simp only [ex33Lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    cases hl with
    | inl h1 =>
      rw [h1]; dsimp only [evalFlatLit, evalFlatApp, mkBinApp, N, mu, Sum.elim, rhoE]
      simp only [ite_true]
    | inr h2 => cases h2 with
      | inl h3 =>
        rw [h3]; dsimp only [evalFlatLit, evalFlatApp, mkBinApp, N, mu, Sum.elim, rhoE]
        by_cases h43 : rhoZ .z4 = rhoZ .z3
        . simp only [h43, ite_true]; exact congrArg Sum.inl (hpsi.1 h43.symm)
        . simp only [h43, ite_false, ite_true]
      | inr h4 => cases h4 with
        | inl h5 =>
          rw [h5]; dsimp only [evalFlatLit, evalFlatApp, mkBinApp, N, mu, Sum.elim, rhoE]
          by_cases h13 : rhoZ .z1 = rhoZ .z3
          . simp only [valE1, h13, ite_true]
          . simp only [valE1, h13, ite_false]
            by_cases h14 : rhoZ .z1 = rhoZ .z4
            . simp only [h14, ite_true]
            . simp only [h14, ite_false, ite_true]
        | inr h6 => cases h6 with
          | inl h7 =>
            rw [h7]; dsimp only [evalFlatLit, evalFlatApp, mkBinApp, N, mu, Sum.elim, rhoE]
            by_cases h23 : rhoZ .z2 = rhoZ .z3
            . simp only [valE2, h23, ite_true]
            . simp only [valE2, h23, ite_false]
              by_cases h24 : rhoZ .z2 = rhoZ .z4
              . simp only [h24, ite_true]
              . simp only [h24, ite_false]
                by_cases h21 : rhoZ .z2 = rhoZ .z1
                . simp only [h21, ite_true, valE1]
                  have h13 : Not (rhoZ .z1 = rhoZ .z3) := fun h => h23 (h21.trans h)
                  have h14 : Not (rhoZ .z1 = rhoZ .z4) := fun h => h24 (h21.trans h)
                  simp only [h13, h14, ite_false]
                . simp only [h21, ite_false, ite_true]
          | inr h8 =>
            rw [h8]; dsimp only [evalFlatLit, evalFlatApp, mkBinApp, N, mu, Sum.elim, rhoE]
            have hEval : forall (a b : Ex33Z),
                rhoZ .t = evalTerm M rhoZ (ex33FTerm a b) ->
                M.interp .f (fun i => match i.val with | 0 => rhoZ a | _ => rhoZ b) = rhoZ .t :=
              fun a b h => by
                rw [h]; unfold ex33FTerm evalTerm; congr 1
                exact fin2_funext rfl rfl
            have hE1Case :
                (rhoZ .z1 = rhoZ .z3 /\ valE1 = .inl (rhoZ .s1)) \/
                (rhoZ .z1 = rhoZ .z4 /\ valE1 = .inl (rhoZ .s2)) \/
                valE1 = .inr .e1 := by
              by_cases h13 : rhoZ .z1 = rhoZ .z3
              . exact Or.inl (And.intro h13 (by dsimp only [valE1]; simp only [h13, ite_true]))
              . by_cases h14 : rhoZ .z1 = rhoZ .z4
                . exact Or.inr (Or.inl (And.intro h14
                    (by dsimp only [valE1]; simp only [h13, ite_false]; simp only [h14, ite_true])))
                . exact Or.inr (Or.inr
                    (by dsimp only [valE1]; simp only [h13, ite_false]; simp only [h14, ite_false]))
            have hE2Case :
                (rhoZ .z2 = rhoZ .z3 /\ valE2 = .inl (rhoZ .s1)) \/
                (rhoZ .z2 = rhoZ .z4 /\ valE2 = .inl (rhoZ .s2)) \/
                valE2 = .inr .e1 \/ valE2 = .inr .e2 := by
              by_cases h23 : rhoZ .z2 = rhoZ .z3
              . exact Or.inl (And.intro h23 (by dsimp only [valE2]; simp only [h23, ite_true]))
              . by_cases h24 : rhoZ .z2 = rhoZ .z4
                . exact Or.inr (Or.inl (And.intro h24
                    (by dsimp only [valE2]; simp only [h23, ite_false]; simp only [h24, ite_true])))
                . by_cases h21 : rhoZ .z2 = rhoZ .z1
                  . exact Or.inr (Or.inr (Or.inl (by
                      dsimp only [valE2]; simp only [h23, ite_false]
                      simp only [h24, ite_false]; simp only [h21, ite_true])))
                  . exact Or.inr (Or.inr (Or.inr (by
                      dsimp only [valE2]; simp only [h23, ite_false]
                      simp only [h24, ite_false]; simp only [h21, ite_false])))
            cases hE1Case with
            | inl h1 =>
              rw [h1.2]
              cases hE2Case with
              | inl h2 =>
                rw [h2.2]; exact congrArg Sum.inl (hEval .s1 .s1 (hpsi.2.1 (And.intro h1.1 h2.1)))
              | inr h2r => cases h2r with
                | inl h2 =>
                  rw [h2.2]
                  exact congrArg Sum.inl (hEval .s1 .s2 (hpsi.2.2.1 (And.intro h1.1 h2.1)))
                | inr h2rr => cases h2rr with
                  | inl h2 => rw [h2]; rfl
                  | inr h2 => rw [h2]; rfl
            | inr h1r => cases h1r with
              | inl h1 =>
                rw [h1.2]
                cases hE2Case with
                | inl h2 =>
                  rw [h2.2]
                  exact congrArg Sum.inl (hEval .s2 .s1 (hpsi.2.2.2.1 (And.intro h1.1 h2.1)))
                | inr h2r => cases h2r with
                  | inl h2 =>
                    rw [h2.2]
                    exact congrArg Sum.inl (hEval .s2 .s2 (hpsi.2.2.2.2 (And.intro h1.1 h2.1)))
                  | inr h2rr => cases h2rr with
                    | inl h2 => rw [h2]; rfl
                    | inr h2 => rw [h2]; rfl
              | inr h1 =>
                rw [h1]
                cases hE2Case with
                | inl h2 => rw [h2.2]; rfl
                | inr h2r => cases h2r with
                  | inl h2 => rw [h2.2]; rfl
                  | inr h2rr => cases h2rr with
                    | inl h2 => rw [h2]; rfl
                    | inr h2 => rw [h2]; rfl

/-- Helper: inequality of `mkBinApp` applications from differing first or second arguments. -/
theorem mkBinApp_ne_of_arg0 {V : Type} {a1 b1 a2 b2 : V} (h : Not (a1 = a2)) :
    Not (mkBinApp a1 b1 = mkBinApp a2 b2) := fun heq => by
  have hargs : (mkBinApp a1 b1).args (Fin.mk 0 (Nat.zero_lt_succ 1)) =
      (mkBinApp a2 b2).args (Fin.mk 0 (Nat.zero_lt_succ 1)) := by rw [heq]
  exact h hargs

/-- Helper: inequality of `mkBinApp` applications from differing second arguments. -/
theorem mkBinApp_ne_of_arg1 {V : Type} {a1 b1 a2 b2 : V} (h : Not (b1 = b2)) :
    Not (mkBinApp a1 b1 = mkBinApp a2 b2) := fun heq => by
  have hargs : (mkBinApp a1 b1).args (Fin.mk 1 (Nat.lt_succ_self 1)) =
      (mkBinApp a2 b2).args (Fin.mk 1 (Nat.lt_succ_self 1)) := by rw [heq]
  exact h hargs

/-- Helper: in any list of `.appEq` literals with pairwise distinct LHS terms, `p1 ++ t=a :: p2 ++ t=b :: p3`
is impossible. -/
theorem appList_nodup_lhs {sig : Sig} {V : Type} {ls : List (FlatLit sig V)}
    (hnd : (ls.filterMap (fun l => match l with | .appEq t _ => some t | _ => none)).Nodup) :
    forall p1 p2 p3 t a b, Not (ls = p1 ++ .appEq t a :: p2 ++ .appEq t b :: p3) := by
  intro p1 p2 p3 t a b heq
  rw [heq] at hnd
  have hfm : forall (l1 l2 : List (FlatLit sig V)),
      (l1 ++ l2).filterMap (fun l => match l with | .appEq t _ => some t | _ => none) =
      l1.filterMap (fun l => match l with | .appEq t _ => some t | _ => none) ++
      l2.filterMap (fun l => match l with | .appEq t _ => some t | _ => none) := fun l1 l2 => by
    induction l1 with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [List.filterMap, ih]
  rw [hfm] at hnd
  have hdisj := (List.nodup_append.mp hnd).2.2
  have hl : Membership.mem
      ((p1 ++ .appEq t a :: p2).filterMap
        (fun l => match l with | .appEq t _ => some t | _ => none)) t := by
    rw [hfm]; dsimp only [List.filterMap]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hr : Membership.mem
      ((.appEq t b :: p3).filterMap
        (fun l => match l with | .appEq t _ => some t | _ => none)) t := by
    dsimp only [List.filterMap]; exact List.mem_cons_self ..
  exact hdisj t hl t hr rfl

/-- Terminal Leaf 1 (`[1.1.1]`) of Paper Example `3.3` (`example-Gulwani.tex`). -/
def ex33Leaf1 : TabState binSig Ex33Z :=
  { dag := [DagEntry.mk 0 (.var (.inr .s1)), DagEntry.mk 1 (.var (.inr .s1))],
    phi := [.appEq (mkBinApp (.inl 0) (.inl 1)) (.inr .t),
            .varEq (.inr .z3) (.inr .z2), .varEq (.inr .z3) (.inr .z1),
            .varEq (.inr .s1) (.inr .s2), .varEq (.inr .z3) (.inr .z4)],
    psi := [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1)],
    closed := false, nextY := 2 }

/-- Terminal Leaf 2 (`[1.1.2]`) of Paper Example `3.3` with the typo fix `z_3 = y_4 -> z_3 = z_4`. -/
def ex33Leaf2 : TabState binSig Ex33Z :=
  { dag := [DagEntry.mk 0 (.var (.inr .s1))],
    phi := [.varNeq (.inr .z3) (.inr .z2), .varEq (.inr .z3) (.inr .z1),
            .varEq (.inr .s1) (.inr .s2), .varEq (.inr .z3) (.inr .z4)],
    psi := [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
            .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
            .appEq (mkBinApp (.y 0) (.e 2)) (.z .t)],
    closed := false, nextY := 1 }

/-- Terminal Leaf 6 (`[2.1.1]`) of Paper Example `3.3` (`example-Gulwani.tex`). -/
def ex33Leaf6 : TabState binSig Ex33Z :=
  { dag := [DagEntry.mk 0 (.var (.inr .s1)), DagEntry.mk 1 (.var (.inr .s2))],
    phi := [.appEq (mkBinApp (.inl 0) (.inl 1)) (.inr .t),
            .varEq (.inr .z4) (.inr .z2), .varEq (.inr .z3) (.inr .z1),
            .varNeq (.inr .z3) (.inr .z4)],
    psi := [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
            .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2)],
    closed := false, nextY := 2 }

/-- Intermediate node `[1]` of Paper Example `3.3` (`(4.0)` child of root). -/
def ex33Node1 : TabState binSig Ex33Z :=
  { ex33InitState with
    phi := [.varEq (.inr .z3) (.inr .z4)],
    psi := [.varEq (.z .s1) (.z .s2),
            .appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
            .appEq (mkBinApp (.z .z1) (.e 0)) (.e 1),
            .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
            .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)] }

/-- Intermediate node `[2]` of Paper Example `3.3` (`(4.1)` child of root). -/
def ex33Node2 : TabState binSig Ex33Z :=
  { ex33InitState with phi := [.varNeq (.inr .z3) (.inr .z4)] }

/-- Root split of Paper Example `3.3`: `ex33InitState -> [ex33Node1, ex33Node2]`. -/
theorem ex33_root_split : TabBranchStep ex33InitState [ex33Node1, ex33Node2] := by
  have hnoH : Not (HasHighStep ex33InitState) := by
    apply noHighStep_of_appOnly ex33InitState (fun _ h => by cases h)
    . intro l hl
      simp only [ex33InitState, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl <;>
        exact Exists.intro _ (Exists.intro _ (And.intro rfl rfl))
    . apply appList_nodup_lhs
      simp only [ex33InitState, List.filterMap, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, true_and]
      refine And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
        (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
          (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
            (mkBinApp_ne_of_arg1 (by intro h; cases h)))))
        (And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
          (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
            (mkBinApp_ne_of_arg1 (by intro h; cases h))))
          (And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
            (mkBinApp_ne_of_arg1 (by intro h; cases h)))
            (And.intro (mkBinApp_ne_of_arg1 (by intro h; cases h)) List.nodup_nil)))
  exact TabBranchStep.split4 ex33InitState [] []
    [.appEq (mkBinApp (.z .z1) (.e 0)) (.e 1),
     .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
     .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)]
    (mkBinApp (.z .z3) (.e 0)) (mkBinApp (.z .z4) (.e 0)) (.z .s1) (.z .s2)
    rfl hnoH rfl rfl (by decide) (fun _ _ => rfl)

/-- Reachability and terminality of Leaf 1 (`[1.1.1]`) and Leaf 2 (`[1.1.2]`, with paper typo fix
`z_3 = y_4 -> z_3 = z_4`) in Paper Example `3.3`. -/
theorem ex33_leaf1_leaf2_reach :
    TabBranchPath 7 (initTabState ex33Lits) ex33Leaf1 /\ IsTerminal ex33Leaf1 /\
    TabBranchPath 5 (initTabState ex33Lits) ex33Leaf2 /\ IsTerminal ex33Leaf2 := by
  let n1a : TabState binSig Ex33Z :=
    { ex33Node1 with
      phi := [.varEq (.inr .s1) (.inr .s2), .varEq (.inr .z3) (.inr .z4)],
      psi := [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
              .appEq (mkBinApp (.z .z1) (.e 0)) (.e 1),
              .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
              .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)] }
  have hn1 : TabBranchStep ex33Node1 [n1a] :=
    TabBranchStep.high (TabHighStep.rule3 ex33Node1 [] n1a.psi
      (.varEq (.z .s1) (.z .s2)) (.varEq (.inr .s1) (.inr .s2)) rfl rfl rfl)
  let n11 : TabState binSig Ex33Z :=
    { n1a with
      phi := [.varEq (.inr .z3) (.inr .z1), .varEq (.inr .s1) (.inr .s2),
              .varEq (.inr .z3) (.inr .z4)],
      psi := [.varEq (.z .s1) (.e 1),
              .appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
              .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
              .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)] }
  let n12 : TabState binSig Ex33Z :=
    { n1a with
      phi := [.varNeq (.inr .z3) (.inr .z1), .varEq (.inr .s1) (.inr .s2),
              .varEq (.inr .z3) (.inr .z4)] }
  have hn1a : TabBranchStep n1a [n11, n12] := by
    have hnoH : Not (HasHighStep n1a) := by
      apply noHighStep_of_appOnly n1a (fun _ h => by simp [n1a] at h)
      . intro l hl
        simp only [n1a, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;>
          exact Exists.intro _ (Exists.intro _ (And.intro rfl rfl))
      . apply appList_nodup_lhs
        simp only [n1a, List.filterMap, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, true_and]
        refine And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
          (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
            (mkBinApp_ne_of_arg1 (by intro h; cases h))))
          (And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
            (mkBinApp_ne_of_arg1 (by intro h; cases h)))
            (And.intro (mkBinApp_ne_of_arg1 (by intro h; cases h)) List.nodup_nil))
    exact TabBranchStep.split4 n1a [] []
      [.appEq (mkBinApp (.z .z2) (.e 0)) (.e 2), .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)]
      (mkBinApp (.z .z3) (.e 0)) (mkBinApp (.z .z1) (.e 0)) (.z .s1) (.e 1)
      rfl hnoH rfl rfl (by decide) (fun p hp => by
        have hds : diffSet (mkBinApp (.z Ex33Z.z3) (.e 0)) (mkBinApp (.z Ex33Z.z1) (.e 0)) =
            [(.inr Ex33Z.z3, .inr Ex33Z.z1)] := rfl
        rw [hds, List.mem_singleton] at hp; rw [hp]; rfl)
  let n11a : TabState binSig Ex33Z :=
    { dag := [DagEntry.mk 0 (.var (.inr .s1))],
      phi := [.varEq (.inr .z3) (.inr .z1), .varEq (.inr .s1) (.inr .s2),
              .varEq (.inr .z3) (.inr .z4)],
      psi := [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
              .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
              .appEq (mkBinApp (.y 0) (.e 2)) (.z .t)],
      closed := false, nextY := 1 }
  have hn11 : TabBranchStep n11 [n11a] := by
    have h0 := TabHighStep.rule2 n11 []
      [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
       .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
       .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)]
      (.varEq (.z .s1) (.e 1)) 1 (.var (.inr .s1)) rfl rfl rfl
    have heq : TabState.mk (n11.dag ++ [DagEntry.mk n11.nextY (.var (.inr .s1))]) n11.phi
        (renameEInPsi 1 (.y n11.nextY)
          ([] ++ [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
                  .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
                  .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)]))
        false (n11.nextY + 1) = n11a := by
      simp only [n11, n1a, ex33Node1, ex33InitState, n11a, renameEInPsi, List.nil_append,
        List.map_cons, List.map_nil, FlatLit.mapVar, mkBinApp_mapVar, renameEVar]; rfl
    rw [heq] at h0; exact TabBranchStep.high h0
  let n111 : TabState binSig Ex33Z :=
    { n11a with
      phi := [.varEq (.inr .z3) (.inr .z2), .varEq (.inr .z3) (.inr .z1),
              .varEq (.inr .s1) (.inr .s2), .varEq (.inr .z3) (.inr .z4)],
      psi := [.varEq (.z .s1) (.e 2),
              .appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
              .appEq (mkBinApp (.y 0) (.e 2)) (.z .t)] }
  have hn11a : TabBranchStep n11a [n111, ex33Leaf2] := by
    have hnoH : Not (HasHighStep n11a) := by
      apply noHighStep_of_appOnly n11a (fun _ h => by simp [n11a] at h)
      . intro l hl
        simp only [n11a, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;>
          exact Exists.intro _ (Exists.intro _ (And.intro rfl rfl))
      . apply appList_nodup_lhs
        simp only [n11a, List.filterMap, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, true_and]
        exact And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
          (mkBinApp_ne_of_arg1 (by intro h; cases h)))
          (And.intro (mkBinApp_ne_of_arg1 (by intro h; cases h)) List.nodup_nil)
    exact TabBranchStep.split4 n11a [] [] [.appEq (mkBinApp (.y 0) (.e 2)) (.z .t)]
      (mkBinApp (.z .z3) (.e 0)) (mkBinApp (.z .z2) (.e 0)) (.z .s1) (.e 2)
      rfl hnoH rfl rfl (by decide) (fun p hp => by
        have hds : diffSet (mkBinApp (.z Ex33Z.z3) (.e 0)) (mkBinApp (.z Ex33Z.z2) (.e 0)) =
            [(.inr Ex33Z.z3, .inr Ex33Z.z2)] := rfl
        rw [hds, List.mem_singleton] at hp; rw [hp]; rfl)
  let n111a : TabState binSig Ex33Z :=
    { dag := [DagEntry.mk 0 (.var (.inr .s1)), DagEntry.mk 1 (.var (.inr .s1))],
      phi := [.varEq (.inr .z3) (.inr .z2), .varEq (.inr .z3) (.inr .z1),
              .varEq (.inr .s1) (.inr .s2), .varEq (.inr .z3) (.inr .z4)],
      psi := [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
              .appEq (mkBinApp (.y 0) (.y 1)) (.z .t)],
      closed := false, nextY := 2 }
  have hn111 : TabBranchStep n111 [n111a] := by
    have h0 := TabHighStep.rule2 n111 []
      [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1), .appEq (mkBinApp (.y 0) (.e 2)) (.z .t)]
      (.varEq (.z .s1) (.e 2)) 2 (.var (.inr .s1)) rfl rfl rfl
    have heq : TabState.mk (n111.dag ++ [DagEntry.mk n111.nextY (.var (.inr .s1))]) n111.phi
        (renameEInPsi 2 (.y n111.nextY)
          ([] ++ [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
                  .appEq (mkBinApp (.y 0) (.e 2)) (.z .t)]))
        false (n111.nextY + 1) = n111a := by
      simp only [n111, n11a, n111a, renameEInPsi, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, FlatLit.mapVar, mkBinApp_mapVar, renameEVar]; rfl
    rw [heq] at h0; exact TabBranchStep.high h0
  have hn111a : TabBranchStep n111a [ex33Leaf1] := by
    have hlit : flatLitToYZ (.appEq (mkBinApp (.y 0) (.y 1)) (.z Ex33Z.t)) =
        some (.appEq (mkBinApp (.inl 0) (.inl 1)) (.inr Ex33Z.t)) := by
      unfold flatLitToYZ flatAppToYZ isEFreeApp
      change some (FlatLit.appEq ((mkBinApp (.y 0) (.y 1)).mapVar tabToYZDef) (.inr Ex33Z.t)) = _
      rw [mkBinApp_mapVar]; rfl
    exact TabBranchStep.high (TabHighStep.rule3 n111a
      [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1)] []
      (.appEq (mkBinApp (.y 0) (.y 1)) (.z .t))
      (.appEq (mkBinApp (.inl 0) (.inl 1)) (.inr .t)) rfl rfl hlit)
  have hpath1 : TabBranchPath 7 (initTabState ex33Lits) ex33Leaf1 := by
    rw [initTabState_ex33_eq]
    exact TabBranchPath.cons ex33_root_split (List.mem_cons_self ..)
      (TabBranchPath.cons hn1 (List.mem_cons_self ..)
        (TabBranchPath.cons hn1a (List.mem_cons_self ..)
          (TabBranchPath.cons hn11 (List.mem_cons_self ..)
            (TabBranchPath.cons hn11a (List.mem_cons_self ..)
              (TabBranchPath.cons hn111 (List.mem_cons_self ..)
                (TabBranchPath.cons hn111a (List.mem_cons_self ..) (TabBranchPath.nil _)))))))
  have hpath2 : TabBranchPath 5 (initTabState ex33Lits) ex33Leaf2 := by
    rw [initTabState_ex33_eq]
    exact TabBranchPath.cons ex33_root_split (List.mem_cons_self ..)
      (TabBranchPath.cons hn1 (List.mem_cons_self ..)
        (TabBranchPath.cons hn1a (List.mem_cons_self ..)
          (TabBranchPath.cons hn11 (List.mem_cons_self ..)
            (TabBranchPath.cons hn11a (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              (TabBranchPath.nil _)))))
  exact And.intro hpath1 (And.intro ((findTabStep?_spec ex33Leaf1).2 rfl)
    (And.intro hpath2 ((findTabStep?_spec ex33Leaf2).2 rfl)))

/-- Reachability and terminality of Leaf 6 (`[2.1.1]`) in Paper Example `3.3`. -/
theorem ex33_leaf6_reach :
    TabBranchPath 6 (initTabState ex33Lits) ex33Leaf6 /\ IsTerminal ex33Leaf6 := by
  let n21 : TabState binSig Ex33Z :=
    { ex33Node2 with
      phi := [.varEq (.inr .z3) (.inr .z1), .varNeq (.inr .z3) (.inr .z4)],
      psi := [.varEq (.z .s1) (.e 1),
              .appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
              .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2),
              .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
              .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)] }
  let n22 : TabState binSig Ex33Z :=
    { ex33Node2 with phi := [.varNeq (.inr .z3) (.inr .z1), .varNeq (.inr .z3) (.inr .z4)] }
  have hn2 : TabBranchStep ex33Node2 [n21, n22] := by
    have hnoH : Not (HasHighStep ex33Node2) := by
      apply noHighStep_of_appOnly ex33Node2 (fun a h => by
        simp only [ex33Node2, List.mem_singleton, FlatLit.varNeq.injEq] at h
        cases h.1.symm.trans h.2)
      . intro l hl
        simp only [ex33Node2, ex33InitState, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl <;>
          exact Exists.intro _ (Exists.intro _ (And.intro rfl rfl))
      . apply appList_nodup_lhs
        simp only [ex33Node2, ex33InitState, List.filterMap, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, true_and]
        refine And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
          (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
            (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
              (mkBinApp_ne_of_arg1 (by intro h; cases h)))))
          (And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
            (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
              (mkBinApp_ne_of_arg1 (by intro h; cases h))))
            (And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
              (mkBinApp_ne_of_arg1 (by intro h; cases h)))
              (And.intro (mkBinApp_ne_of_arg1 (by intro h; cases h)) List.nodup_nil)))
    exact TabBranchStep.split4 ex33Node2 [] [.appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2)]
      [.appEq (mkBinApp (.z .z2) (.e 0)) (.e 2), .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)]
      (mkBinApp (.z .z3) (.e 0)) (mkBinApp (.z .z1) (.e 0)) (.z .s1) (.e 1)
      rfl hnoH rfl rfl (by decide) (fun p hp => by
        have hds : diffSet (mkBinApp (.z Ex33Z.z3) (.e 0)) (mkBinApp (.z Ex33Z.z1) (.e 0)) =
            [(.inr Ex33Z.z3, .inr Ex33Z.z1)] := rfl
        rw [hds, List.mem_singleton] at hp; rw [hp]; rfl)
  let n21a : TabState binSig Ex33Z :=
    { dag := [DagEntry.mk 0 (.var (.inr .s1))],
      phi := [.varEq (.inr .z3) (.inr .z1), .varNeq (.inr .z3) (.inr .z4)],
      psi := [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
              .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2),
              .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
              .appEq (mkBinApp (.y 0) (.e 2)) (.z .t)],
      closed := false, nextY := 1 }
  have hn21 : TabBranchStep n21 [n21a] := by
    have h0 := TabHighStep.rule2 n21 []
      [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
       .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2),
       .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
       .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)]
      (.varEq (.z .s1) (.e 1)) 1 (.var (.inr .s1)) rfl rfl rfl
    have heq : TabState.mk (n21.dag ++ [DagEntry.mk n21.nextY (.var (.inr .s1))]) n21.phi
        (renameEInPsi 1 (.y n21.nextY)
          ([] ++ [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
                  .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2),
                  .appEq (mkBinApp (.z .z2) (.e 0)) (.e 2),
                  .appEq (mkBinApp (.e 1) (.e 2)) (.z .t)]))
        false (n21.nextY + 1) = n21a := by
      simp only [n21, ex33Node2, ex33InitState, n21a, renameEInPsi, List.nil_append,
        List.map_cons, List.map_nil, FlatLit.mapVar, mkBinApp_mapVar, renameEVar]; rfl
    rw [heq] at h0; exact TabBranchStep.high h0
  let n211 : TabState binSig Ex33Z :=
    { n21a with
      phi := [.varEq (.inr .z4) (.inr .z2), .varEq (.inr .z3) (.inr .z1),
              .varNeq (.inr .z3) (.inr .z4)],
      psi := [.varEq (.z .s2) (.e 2),
              .appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
              .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2),
              .appEq (mkBinApp (.y 0) (.e 2)) (.z .t)] }
  let n212 : TabState binSig Ex33Z :=
    { n21a with
      phi := [.varNeq (.inr .z4) (.inr .z2), .varEq (.inr .z3) (.inr .z1),
              .varNeq (.inr .z3) (.inr .z4)] }
  have hn21a : TabBranchStep n21a [n211, n212] := by
    have hnoH : Not (HasHighStep n21a) := by
      apply noHighStep_of_appOnly n21a (fun a h => by
        simp only [n21a, List.mem_cons, List.not_mem_nil, or_false] at h
        cases h with | inl h1 => cases h1 | inr h2 =>
          have h2' := FlatLit.varNeq.inj h2; cases h2'.1.symm.trans h2'.2)
      . intro l hl
        simp only [n21a, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;>
          exact Exists.intro _ (Exists.intro _ (And.intro rfl rfl))
      . apply appList_nodup_lhs
        simp only [n21a, List.filterMap, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, true_and]
        refine And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
          (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
            (mkBinApp_ne_of_arg1 (by intro h; cases h))))
          (And.intro (And.intro (mkBinApp_ne_of_arg0 (by intro h; cases h))
            (mkBinApp_ne_of_arg1 (by intro h; cases h)))
            (And.intro (mkBinApp_ne_of_arg1 (by intro h; cases h)) List.nodup_nil))
    exact TabBranchStep.split4 n21a [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1)] []
      [.appEq (mkBinApp (.y 0) (.e 2)) (.z .t)]
      (mkBinApp (.z .z4) (.e 0)) (mkBinApp (.z .z2) (.e 0)) (.z .s2) (.e 2)
      rfl hnoH rfl rfl (by decide) (fun p hp => by
        have hds : diffSet (mkBinApp (.z Ex33Z.z4) (.e 0)) (mkBinApp (.z Ex33Z.z2) (.e 0)) =
            [(.inr Ex33Z.z4, .inr Ex33Z.z2)] := rfl
        rw [hds, List.mem_singleton] at hp; rw [hp]; rfl)
  let n211a : TabState binSig Ex33Z :=
    { dag := [DagEntry.mk 0 (.var (.inr .s1)), DagEntry.mk 1 (.var (.inr .s2))],
      phi := [.varEq (.inr .z4) (.inr .z2), .varEq (.inr .z3) (.inr .z1),
              .varNeq (.inr .z3) (.inr .z4)],
      psi := [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
              .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2),
              .appEq (mkBinApp (.y 0) (.y 1)) (.z .t)],
      closed := false, nextY := 2 }
  have hn211 : TabBranchStep n211 [n211a] := by
    have h0 := TabHighStep.rule2 n211 []
      [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
       .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2),
       .appEq (mkBinApp (.y 0) (.e 2)) (.z .t)]
      (.varEq (.z .s2) (.e 2)) 2 (.var (.inr .s2)) rfl rfl rfl
    have heq : TabState.mk (n211.dag ++ [DagEntry.mk n211.nextY (.var (.inr .s2))]) n211.phi
        (renameEInPsi 2 (.y n211.nextY)
          ([] ++ [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
                  .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2),
                  .appEq (mkBinApp (.y 0) (.e 2)) (.z .t)]))
        false (n211.nextY + 1) = n211a := by
      simp only [n211, n21a, n211a, renameEInPsi, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, FlatLit.mapVar, mkBinApp_mapVar, renameEVar]; rfl
    rw [heq] at h0; exact TabBranchStep.high h0
  have hn211a : TabBranchStep n211a [ex33Leaf6] := by
    have hlit : flatLitToYZ (.appEq (mkBinApp (.y 0) (.y 1)) (.z Ex33Z.t)) =
        some (.appEq (mkBinApp (.inl 0) (.inl 1)) (.inr Ex33Z.t)) := by
      unfold flatLitToYZ flatAppToYZ isEFreeApp
      change some (FlatLit.appEq ((mkBinApp (.y 0) (.y 1)).mapVar tabToYZDef) (.inr Ex33Z.t)) = _
      rw [mkBinApp_mapVar]; rfl
    exact TabBranchStep.high (TabHighStep.rule3 n211a
      [.appEq (mkBinApp (.z .z3) (.e 0)) (.z .s1),
       .appEq (mkBinApp (.z .z4) (.e 0)) (.z .s2)] []
      (.appEq (mkBinApp (.y 0) (.y 1)) (.z .t))
      (.appEq (mkBinApp (.inl 0) (.inl 1)) (.inr .t)) rfl rfl hlit)
  have hpath6 : TabBranchPath 6 (initTabState ex33Lits) ex33Leaf6 := by
    rw [initTabState_ex33_eq]
    exact TabBranchPath.cons ex33_root_split (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (TabBranchPath.cons hn2 (List.mem_cons_self ..)
        (TabBranchPath.cons hn21 (List.mem_cons_self ..)
          (TabBranchPath.cons hn21a (List.mem_cons_self ..)
            (TabBranchPath.cons hn211 (List.mem_cons_self ..)
              (TabBranchPath.cons hn211a (List.mem_cons_self ..) (TabBranchPath.nil _))))))
  exact And.intro hpath6 ((findTabStep?_spec ex33Leaf6).2 rfl)

/-- **Paper Example `3.3` (Verified UI Equivalence and Explicit Leaf 1 / Leaf 2 / Leaf 6 Witnesses):**
Both `tableauxFlatUI` and `condFlatUI` are EUF-equivalent to `ex33Target`; moreover, Leaf 1,
Leaf 2 (fixing the paper typo `z_3 = y_4 -> z_3 = z_4`), and Leaf 6 are terminal states
reachable from `initTabState ex33Lits` entailing the paper's leaf implications. -/
theorem ex33_ui_and_leaves :
    EUFEquiv (tableauxFlatUI .z1 ex33Lits) ex33Target /\
    EUFEquiv (condFlatUI ex33Lits) ex33Target /\
    TabBranchPath 7 (initTabState ex33Lits) ex33Leaf1 /\ IsTerminal ex33Leaf1 /\
    TabBranchPath 5 (initTabState ex33Lits) ex33Leaf2 /\ IsTerminal ex33Leaf2 /\
    Membership.mem ex33Leaf2.phi (.varEq (.inr .z3) (.inr .z4)) /\
    TabBranchPath 6 (initTabState ex33Lits) ex33Leaf6 /\ IsTerminal ex33Leaf6 /\
    (forall (M : Struct binSig) (rhoZ : Ex33Z -> M.Carrier),
      evalTabOutput M rhoZ ex33Leaf1 ->
      (rhoZ .z3 = rhoZ .z4 -> rhoZ .s1 = rhoZ .s2) /\
      (rhoZ .z1 = rhoZ .z3 /\ rhoZ .z2 = rhoZ .z4 ->
        rhoZ .t = evalTerm M rhoZ (ex33FTerm .s1 .s2))) /\
    (forall (M : Struct binSig) (rhoZ : Ex33Z -> M.Carrier),
      evalTabOutput M rhoZ ex33Leaf2 ->
      (rhoZ .z3 = rhoZ .z4 -> rhoZ .s1 = rhoZ .s2)) /\
    (forall (M : Struct binSig) (rhoZ : Ex33Z -> M.Carrier),
      evalTabOutput M rhoZ ex33Leaf6 ->
      (rhoZ .z1 = rhoZ .z3 /\ rhoZ .z2 = rhoZ .z4 ->
        rhoZ .t = evalTerm M rhoZ (ex33FTerm .s1 .s2))) := by
  have hUI := lemma5_1_cover_by_extensions_suff ex33_hasCover
  have hTabUI := (theorem5_1_tableauxFlatUI Ex33Z.z1 ex33Lits).2
  have hCondUI := (theorem5_2_condFlatUI ex33Lits).2
  refine And.intro (ui_unique hTabUI hUI)
    (And.intro (ui_unique hCondUI hUI)
      (And.intro ex33_leaf1_leaf2_reach.1 (And.intro ex33_leaf1_leaf2_reach.2.1
        (And.intro ex33_leaf1_leaf2_reach.2.2.1 (And.intro ex33_leaf1_leaf2_reach.2.2.2
          (And.intro (by simp [ex33Leaf2])
            (And.intro ex33_leaf6_reach.1 (And.intro ex33_leaf6_reach.2
              (And.intro ?_ (And.intro ?_ ?_))))))))))
  . intro M rhoZ hout
    cases hout.2 with
    | intro rhoY hY =>
      have hy0 : rhoY 0 = rhoZ .s1 := hY.1 _ (List.mem_cons_self ..)
      have hy1 : rhoY 1 = rhoZ .s1 := hY.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hft : evalFlatApp M (Sum.elim rhoY rhoZ) (mkBinApp (.inl 0) (.inl 1)) = rhoZ .t :=
        hY.2 _ (List.mem_cons_self ..)
      rw [evalFlatApp_mkBinApp] at hft
      have hs12 : rhoZ .s1 = rhoZ .s2 :=
        hY.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_self ..))))
      refine And.intro (fun _ => hs12) (fun _ => ?_)
      rw [<- hft]; unfold ex33FTerm evalTerm; congr 1
      exact fin2_funext hy0 (hy1.trans hs12)
  . intro M rhoZ hout _
    cases hout.2 with
    | intro rhoY hY =>
      exact hY.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  . intro M rhoZ hout _
    cases hout.2 with
    | intro rhoY hY =>
      have hy0 : rhoY 0 = rhoZ .s1 := hY.1 _ (List.mem_cons_self ..)
      have hy1 : rhoY 1 = rhoZ .s2 := hY.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hft : evalFlatApp M (Sum.elim rhoY rhoZ) (mkBinApp (.inl 0) (.inl 1)) = rhoZ .t :=
        hY.2 _ (List.mem_cons_self ..)
      rw [evalFlatApp_mkBinApp] at hft
      rw [<- hft]; unfold ex33FTerm evalTerm; congr 1
      exact fin2_funext hy0 hy1

/-- Binary function symbols `{f_1, f_2, g_1, g_2, h}` for Paper Examples `4.1`, `4.2`, and `4.3`. -/
inductive Ex41Sym : Type where
  -- Binary symbol `f_1`.
  | f1
  -- Binary symbol `f_2`.
  | f2
  -- Binary symbol `g_1`.
  | g1
  -- Binary symbol `g_2`.
  | g2
  -- Binary symbol `h`.
  | h
  deriving DecidableEq

/-- Signature for Paper Examples `4.1`, `4.2`, and `4.3` where every symbol has arity `2`. -/
def ex41Sig : Sig where
  Sym := Ex41Sym
  arity := fun _ => 2
  decEq := inferInstance

/-- Construct a binary `FlatApp` in `ex41Sig`. -/
def mkEx41App {V : Type} (s : Ex41Sym) (a b : V) : FlatApp ex41Sig V :=
  FlatApp.mk s (fun i => match i.val with | 0 => a | _ => b)

/-- Parameters of Paper Examples `4.1`, `4.2`, and `4.3`. -/
inductive Ex41Z : Type where
  -- Parameter `z_0`.
  | z0
  -- Parameter `z_1`.
  | z1
  -- Parameter `z_2`.
  | z2
  -- Parameter `z_3`.
  | z3
  -- Parameter `z_4`.
  | z4
  -- Parameter `z_5`.
  | z5
  -- Parameter `z_6`.
  | z6
  -- Parameter `z'_1`.
  | z1p
  -- Parameter `z'_2`.
  | z2p
  -- Parameter `z''_1`.
  | z1pp
  -- Parameter `z''_2`.
  | z2pp
  deriving DecidableEq

/-- The 9 flat input literals `S_1` of Paper Example `4.1` (`alt.tex`). -/
def ex41Lits : List (FlatLit ex41Sig (Sum Nat Ex41Z)) :=
  [.appEq (mkEx41App .f1 (.inl 0) (.inr .z1)) (.inl 1),
   .appEq (mkEx41App .f1 (.inl 0) (.inr .z2)) (.inr .z3),
   .appEq (mkEx41App .f2 (.inl 0) (.inr .z4)) (.inl 2),
   .appEq (mkEx41App .f2 (.inl 0) (.inr .z5)) (.inr .z6),
   .appEq (mkEx41App .g1 (.inl 0) (.inl 1)) (.inl 2),
   .appEq (mkEx41App .g1 (.inl 0) (.inr .z1p)) (.inr .z2p),
   .appEq (mkEx41App .g2 (.inl 0) (.inl 2)) (.inl 1),
   .appEq (mkEx41App .g2 (.inl 0) (.inr .z1pp)) (.inr .z2pp),
   .appEq (mkEx41App .h (.inl 1) (.inl 2)) (.inr .z0)]

/-- Concrete parameter pool of `ex41Lits`. -/
def ex41ZPool : List Ex41Z :=
  [.z1, .z3, .z2, .z4, .z6, .z5, .z2p, .z1p, .z2pp, .z1pp, .z0]

/-- `condZPool ex41Lits` equals `ex41ZPool`. -/
theorem condZPool_ex41_eq : condZPool ex41Lits = ex41ZPool := rfl

/-- `condEPool ex41Lits` equals `[0, 1, 2]`. -/
theorem condEPool_ex41_eq : condEPool ex41Lits = [0, 1, 2] := rfl

/-- Explicit 13-clause saturated set `S_3 = S_2` of Paper Example `4.1` (`9` base literals plus
the `4` Step 1 conditional equations). -/
def ex41S3 : List (HornClause ex41Sig Ex41Z) :=
  [{ ant := [], head := .appEq (mkEx41App .f1 (.inl 0) (.inr .z1)) (.inl 1) },
   { ant := [], head := .appEq (mkEx41App .f1 (.inl 0) (.inr .z2)) (.inr .z3) },
   { ant := [], head := .appEq (mkEx41App .f2 (.inl 0) (.inr .z4)) (.inl 2) },
   { ant := [], head := .appEq (mkEx41App .f2 (.inl 0) (.inr .z5)) (.inr .z6) },
   { ant := [], head := .appEq (mkEx41App .g1 (.inl 0) (.inl 1)) (.inl 2) },
   { ant := [], head := .appEq (mkEx41App .g1 (.inl 0) (.inr .z1p)) (.inr .z2p) },
   { ant := [], head := .appEq (mkEx41App .g2 (.inl 0) (.inl 2)) (.inl 1) },
   { ant := [], head := .appEq (mkEx41App .g2 (.inl 0) (.inr .z1pp)) (.inr .z2pp) },
   { ant := [], head := .appEq (mkEx41App .h (.inl 1) (.inl 2)) (.inr .z0) },
   { ant := [(.inr .z2, .inr .z1)], head := .varEq (.inl 1) (.inr .z3) },
   { ant := [(.inr .z5, .inr .z4)], head := .varEq (.inl 2) (.inr .z6) },
   { ant := [(.inl 1, .inr .z1p)], head := .varEq (.inl 2) (.inr .z2p) },
   { ant := [(.inl 2, .inr .z1pp)], head := .varEq (.inl 1) (.inr .z2pp) }]

/-- Helper: `appPairClause` on two `mkEx41App` terms with equal first argument `e_0`. -/
theorem appPairClause_mkEx41App (zPool : List Ex41Z) (s : Ex41Sym)
    (b1 r1 b2 r2 : Sum Nat Ex41Z) (hr : Not (r1 = r2)) (hb : Not (b1 = b2)) :
    appPairClause zPool (mkEx41App s (.inl 0) b1) r1 (mkEx41App s (.inl 0) b2) r2 =
      some { ant := [canonVarEq zPool b1 b2],
             head := .varEq (canonVarEq zPool r1 r2).1 (canonVarEq zPool r1 r2).2 } := by
  unfold appPairClause; dsimp only [mkEx41App]
  cases hdec : @decEq ex41Sig.Sym (instDecidableEqSigSym ex41Sig) s s with
  | isFalse hne => exact False.elim (hne rfl)
  | isTrue _ =>
    simp only [hr, ite_false]
    have hraw : finToList (fun i : Fin 2 =>
        (match i.val with | 0 => (Sum.inl 0 : Sum Nat Ex41Z) | _ => b1,
         match i.val with | 0 => (Sum.inl 0 : Sum Nat Ex41Z) | _ => b2)) =
        [(.inl 0, .inl 0), (b1, b2)] := rfl
    change some (HornClause.mk (normAnt zPool (finToList (fun i : Fin 2 =>
        (match i.val with | 0 => (Sum.inl 0 : Sum Nat Ex41Z) | _ => b1,
         match i.val with | 0 => (Sum.inl 0 : Sum Nat Ex41Z) | _ => b2))))
        (.varEq (canonVarEq zPool r1 r2).1 (canonVarEq zPool r1 r2).2)) = _
    rw [hraw]; simp only [normAnt, ite_true, hb, ite_false, insertPair]

/-- Helper: `appPairClause` returns `none` when `ex41Sig` symbols differ. -/
theorem ex41_appPairClause_ne_sym (zPool : List Ex41Z) (s1 s2 : Ex41Sym)
    (a1 b1 r1 a2 b2 r2 : Sum Nat Ex41Z) (hne : (s1 == s2) = false) :
    appPairClause zPool (mkEx41App s1 a1 b1) r1 (mkEx41App s2 a2 b2) r2 = none := by
  unfold appPairClause; dsimp only [mkEx41App]
  cases hdec : @decEq ex41Sig.Sym (instDecidableEqSigSym ex41Sig) s1 s2 with
  | isFalse _ => rfl
  | isTrue h => subst h; simp at hne

/-- Helper: `appPairClause` returns `none` when right-hand sides coincide. -/
theorem ex41_appPairClause_eq_rhs (zPool : List Ex41Z) (t1 t2 : FlatApp ex41Sig (Sum Nat Ex41Z))
    (r : Sum Nat Ex41Z) : appPairClause zPool t1 r t2 r = none := by
  unfold appPairClause
  cases hdec : @decEq ex41Sig.Sym (instDecidableEqSigSym ex41Sig) t1.sym t2.sym with
  | isFalse _ => rfl
  | isTrue _ => simp

/-- Exact membership equivalence between `step1Clauses (condZPool ex41Lits) ex41Lits` and `ex41S3`. -/
theorem ex41_mem_step1_iff (c : HornClause ex41Sig Ex41Z) :
    Membership.mem (step1Clauses (condZPool ex41Lits) ex41Lits) c <-> Membership.mem ex41S3 c := by
  rw [condZPool_ex41_eq]
  have hbase_mem : forall l, Membership.mem ex41Lits l ->
      forall c', litToClause ex41ZPool l = some c' -> Membership.mem ex41S3 c' := by
    intro l hl c' hc'
    simp only [ex41Lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [litToClause, Option.some.injEq] at hc'; rw [<- hc']; simp [ex41S3])
  have hpair_mem : forall t1 r1 t2 r2,
      Membership.mem ex41Lits (.appEq t1 r1) -> Membership.mem ex41Lits (.appEq t2 r2) ->
      forall c', appPairClause ex41ZPool t1 r1 t2 r2 = some c' -> Membership.mem ex41S3 c' := by
    intro t1 r1 t2 r2 h1 h2 c' hc'
    simp only [ex41Lits, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    have hcanon12 : canonVarEq ex41ZPool (.inr .z1) (.inr .z2) = (.inr .z2, .inr .z1) := rfl
    have hcanon21 : canonVarEq ex41ZPool (.inr .z2) (.inr .z1) = (.inr .z2, .inr .z1) := rfl
    have hcanon13 : canonVarEq ex41ZPool (.inl 1) (.inr .z3) = (.inl 1, .inr .z3) := rfl
    have hcanon31 : canonVarEq ex41ZPool (.inr .z3) (.inl 1) = (.inl 1, .inr .z3) := rfl
    have hcanon45 : canonVarEq ex41ZPool (.inr .z4) (.inr .z5) = (.inr .z5, .inr .z4) := rfl
    have hcanon54 : canonVarEq ex41ZPool (.inr .z5) (.inr .z4) = (.inr .z5, .inr .z4) := rfl
    have hcanon26 : canonVarEq ex41ZPool (.inl 2) (.inr .z6) = (.inl 2, .inr .z6) := rfl
    have hcanon62 : canonVarEq ex41ZPool (.inr .z6) (.inl 2) = (.inl 2, .inr .z6) := rfl
    have hcanon1p : canonVarEq ex41ZPool (.inl 1) (.inr .z1p) = (.inl 1, .inr .z1p) := rfl
    have hcanonp1 : canonVarEq ex41ZPool (.inr .z1p) (.inl 1) = (.inl 1, .inr .z1p) := rfl
    have hcanon2p : canonVarEq ex41ZPool (.inl 2) (.inr .z2p) = (.inl 2, .inr .z2p) := rfl
    have hcanonp2 : canonVarEq ex41ZPool (.inr .z2p) (.inl 2) = (.inl 2, .inr .z2p) := rfl
    have hcanon1pp : canonVarEq ex41ZPool (.inl 2) (.inr .z1pp) = (.inl 2, .inr .z1pp) := rfl
    have hcanonpp1 : canonVarEq ex41ZPool (.inr .z1pp) (.inl 2) = (.inl 2, .inr .z1pp) := rfl
    have hcanon2pp : canonVarEq ex41ZPool (.inl 1) (.inr .z2pp) = (.inl 1, .inr .z2pp) := rfl
    have hcanonpp2 : canonVarEq ex41ZPool (.inr .z2pp) (.inl 1) = (.inl 1, .inr .z2pp) := rfl
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
        (cases h1; cases h2)
    all_goals first
      | (rw [ex41_appPairClause_eq_rhs] at hc'; cases hc')
      | (rw [ex41_appPairClause_ne_sym _ _ _ _ _ _ _ _ _ rfl] at hc'; cases hc')
      | (rw [appPairClause_mkEx41App] at hc' <;>
         first
           | (intro h; cases h)
           | (rw [<- Option.some.inj hc']
              first
                | (rw [hcanon12, hcanon13]; simp [ex41S3])
                | (rw [hcanon21, hcanon31]; simp [ex41S3])
                | (rw [hcanon45, hcanon26]; simp [ex41S3])
                | (rw [hcanon54, hcanon62]; simp [ex41S3])
                | (rw [hcanon1p, hcanon2p]; simp [ex41S3])
                | (rw [hcanonp1, hcanonp2]; simp [ex41S3])
                | (rw [hcanon1pp, hcanon2pp]; simp [ex41S3])
                | (rw [hcanonpp1, hcanonpp2]; simp [ex41S3])))
  constructor
  . intro hc
    unfold step1Clauses at hc; rw [mem_dedup, List.mem_append] at hc
    cases hc with
    | inl hb =>
      cases List.mem_filterMap.mp hb with | intro l hl => exact hbase_mem l hl.1 c hl.2
    | inr hp =>
      cases List.mem_flatMap.mp hp with | intro l1 hl1 =>
        cases l1 with
        | varEq _ _ => cases hl1.2
        | varNeq _ _ => cases hl1.2
        | appEq t1 r1 =>
          cases List.mem_filterMap.mp hl1.2 with | intro l2 hl2 =>
            cases l2 with
            | varEq _ _ => cases hl2.2
            | varNeq _ _ => cases hl2.2
            | appEq t2 r2 => exact hpair_mem t1 r1 t2 r2 hl1.1 hl2.1 c hl2.2
  . intro hc
    have hbase_in : forall t r, Membership.mem ex41Lits (.appEq t r) ->
        Membership.mem (step1Clauses ex41ZPool ex41Lits) { ant := [], head := .appEq t r } :=
      fun t r h => by
        unfold step1Clauses; rw [mem_dedup, List.mem_append]
        exact Or.inl (List.mem_filterMap.mpr (Exists.intro (.appEq t r) (And.intro h rfl)))
    have hpair_in : forall s b1 r1 b2 r2,
        Membership.mem ex41Lits (.appEq (mkEx41App s (.inl 0) b1) r1) ->
        Membership.mem ex41Lits (.appEq (mkEx41App s (.inl 0) b2) r2) ->
        Not (r1 = r2) -> Not (b1 = b2) ->
        Membership.mem (step1Clauses ex41ZPool ex41Lits)
          { ant := [canonVarEq ex41ZPool b1 b2],
            head := .varEq (canonVarEq ex41ZPool r1 r2).1 (canonVarEq ex41ZPool r1 r2).2 } :=
      fun s b1 r1 b2 r2 h1 h2 hr hb => by
        unfold step1Clauses; rw [mem_dedup, List.mem_append]
        exact Or.inr (List.mem_flatMap.mpr (Exists.intro _ (And.intro h1
          (List.mem_filterMap.mpr (Exists.intro _ (And.intro h2
            (appPairClause_mkEx41App ex41ZPool s b1 r1 b2 r2 hr hb)))))))
    simp only [ex41S3, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    . exact hbase_in _ _ (by simp [ex41Lits])
    . exact hbase_in _ _ (by simp [ex41Lits])
    . exact hbase_in _ _ (by simp [ex41Lits])
    . exact hbase_in _ _ (by simp [ex41Lits])
    . exact hbase_in _ _ (by simp [ex41Lits])
    . exact hbase_in _ _ (by simp [ex41Lits])
    . exact hbase_in _ _ (by simp [ex41Lits])
    . exact hbase_in _ _ (by simp [ex41Lits])
    . exact hbase_in _ _ (by simp [ex41Lits])
    . exact hpair_in .f1 (.inr .z1) (.inl 1) (.inr .z2) (.inr .z3)
        (by simp [ex41Lits]) (by simp [ex41Lits]) (fun h => nomatch h) (fun h => nomatch h)
    . exact hpair_in .f2 (.inr .z4) (.inl 2) (.inr .z5) (.inr .z6)
        (by simp [ex41Lits]) (by simp [ex41Lits]) (fun h => nomatch h) (fun h => nomatch h)
    . exact hpair_in .g1 (.inl 1) (.inl 2) (.inr .z1p) (.inr .z2p)
        (by simp [ex41Lits]) (by simp [ex41Lits]) (fun h => nomatch h) (fun h => nomatch h)
    . exact hpair_in .g2 (.inl 2) (.inl 1) (.inr .z1pp) (.inr .z2pp)
        (by simp [ex41Lits]) (by simp [ex41Lits]) (fun h => nomatch h) (fun h => nomatch h)

/-- No clause in `ex41S3` has a variable-to-variable `e_j = e_i` head. -/
theorem ex41S3_no_e_eq_e {r : HornClause ex41Sig Ex41Z} (hr : Membership.mem ex41S3 r) (j i : Nat) :
    Not (r.head = .varEq (.inl j) (.inl i)) := by
  simp only [ex41S3, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (intro h; cases h)

/-- **Paper Example `4.1` (Zero Step-2 Rewrites and Saturation of `ex41S3`):**
Step 2 produces no new clauses on `ex41Lits` (`findStep2New? = none`), and the explicit 13-clause
set `ex41S3` satisfies `IsSaturatedS3 ex41Lits ex41S3`. -/
theorem ex41_saturated :
    findStep2New? (condZPool ex41Lits) (step1Clauses (condZPool ex41Lits) ex41Lits) = none /\
    IsSaturatedS3 ex41Lits ex41S3 := by
  have hnoRewrite : forall r C c', Membership.mem ex41S3 r ->
      Not (Step2Rewrite (condZPool ex41Lits) r C c') := fun r C c' hr hstep => by
    cases hstep with
    | antPos hhead _ _ _ => exact ex41S3_no_e_eq_e hr _ _ hhead
    | headVarEq hhead _ _ _ => exact ex41S3_no_e_eq_e hr _ _ hhead
    | headAppArg hhead _ _ _ => exact ex41S3_no_e_eq_e hr _ _ hhead
    | headAppRhs hhead _ _ => exact ex41S3_no_e_eq_e hr _ _ hhead
  have hnone : findStep2New? (condZPool ex41Lits) (step1Clauses (condZPool ex41Lits) ex41Lits) = none := by
    cases hf : findStep2New? (condZPool ex41Lits) (step1Clauses (condZPool ex41Lits) ex41Lits) with
    | none => rfl
    | some c' =>
      cases ((findStep2New?_spec _ _).1 c' hf).1 with | intro r hr =>
        cases hr with | intro C hC =>
          exact False.elim (hnoRewrite r C c' ((ex41_mem_step1_iff r).mp hC.1) hC.2.2)
  have hderiv : forall d c, Step2DerivN (condZPool ex41Lits)
      (step1Clauses (condZPool ex41Lits) ex41Lits) d c -> Membership.mem ex41S3 c := by
    intro d c hd
    induction hd with
    | base hb => exact (ex41_mem_step1_iff _).mp hb
    | step _ _ hstep ihr _ => exact False.elim (hnoRewrite _ _ _ ihr hstep)
  refine And.intro hnone {
    norm := fun c hc => (step1Clauses_norm_inPool ex41Lits c ((ex41_mem_step1_iff c).mpr hc)).1
    inPool := fun c hc => (step1Clauses_norm_inPool ex41Lits c ((ex41_mem_step1_iff c).mpr hc)).2
    sub_deriv := fun c hc => Exists.intro 0 (Step2DerivN.base ((ex41_mem_step1_iff c).mpr hc))
    cov_deriv := fun c hd =>
      match hd with
      | Exists.intro d hdn => Exists.intro c (And.intro (hderiv d c hdn) (subsumes_refl c))
  }

/-- Base conditional definition `z_1 = z_2 -> e_1 = z_3` in Paper Example `4.2`. -/
def ex41DefE1Base : CondDagEntry ex41Sig Ex41Z :=
  { eIdx := 1, ant := [(.inr .z2, .inr .z1)], rhs := .var (.inr .z3) }

/-- Dependent conditional definition `e_1 = z'_1 -> e_2 = z'_2` in Paper Example `4.2`. -/
def ex41DefE2Dep : CondDagEntry ex41Sig Ex41Z :=
  { eIdx := 2, ant := [(.inl 1, .inr .z1p)], rhs := .var (.inr .z2p) }

/-- Base conditional definition `z_4 = z_5 -> e_2 = z_6` in Paper Example `4.2`. -/
def ex41DefE2Base : CondDagEntry ex41Sig Ex41Z :=
  { eIdx := 2, ant := [(.inr .z5, .inr .z4)], rhs := .var (.inr .z6) }

/-- Dependent conditional definition `e_2 = z''_1 -> e_1 = z''_2` in Paper Example `4.2`. -/
def ex41DefE1Dep : CondDagEntry ex41Sig Ex41Z :=
  { eIdx := 1, ant := [(.inl 2, .inr .z1pp)], rhs := .var (.inr .z2pp) }

/-- Conditional DAG `delta_1` (`w_1 = [e_1, e_2]`, `e_2` depends on `e_1`) of Paper Example `4.2`. -/
def ex41Delta1 : List (CondDagEntry ex41Sig Ex41Z) :=
  [ex41DefE1Base, ex41DefE2Dep]

/-- Conditional DAG `delta_2` (`w_2 = [e_2, e_1]`, `e_1` depends on `e_2`) of Paper Example `4.2`. -/
def ex41Delta2 : List (CondDagEntry ex41Sig Ex41Z) :=
  [ex41DefE2Base, ex41DefE1Dep]

/-- Conditional DAG `delta_3` (`w_1 = [e_1, e_2]`, independent definitions) of Paper Example `4.2`. -/
def ex41Delta3 : List (CondDagEntry ex41Sig Ex41Z) :=
  [ex41DefE1Base, ex41DefE2Base]

/-- Reversed independent conditional DAG `[e_2 := z_6, e_1 := z_3]` equivalent to `ex41Delta3`. -/
def ex41Delta3Rev : List (CondDagEntry ex41Sig Ex41Z) :=
  [ex41DefE2Base, ex41DefE1Base]

/-- Exact finite enumeration of all conditional DAGs extracted from `ex41S3`. -/
theorem ex41_allCondDags_eq :
    allCondDags ex41S3 (condEPool ex41Lits) =
      [[], [ex41DefE1Base], ex41Delta3, ex41Delta1,
       [ex41DefE2Base], ex41Delta3Rev, ex41Delta2] := by
  rw [condEPool_ex41_eq]; rfl

/-- **Paper Example `4.2` (Conditional DAGs and Non-Equivalence of `phi_{delta_1}` and `phi_{delta_2}`):**
`delta_1`, `delta_2`, and `delta_3` are well-formed conditional DAGs of `ex41S3`, and
`phiDeltaQF ex41S3 ex41Delta1` is NOT EUF-equivalent to `phiDeltaQF ex41S3 ex41Delta2`. -/
theorem ex42_cdag_inequiv :
    IsCondDag ex41S3 ex41Delta1 /\
    IsCondDag ex41S3 ex41Delta2 /\
    IsCondDag ex41S3 ex41Delta3 /\
    Not (EUFEquiv (phiDeltaQF ex41S3 ex41Delta1) (phiDeltaQF ex41S3 ex41Delta2)) := by
  have hwfAll := allCondDagsAux_wf ex41S3 (condEPool ex41Lits).length [] (condEPool ex41Lits)
    (fun _ _ h => by cases h)
  have hwf1 : IsCondDag ex41S3 ex41Delta1 :=
    hwfAll ex41Delta1 (by
      change Membership.mem (allCondDags ex41S3 (condEPool ex41Lits)) _
      rw [ex41_allCondDags_eq]; simp)
  have hwf2 : IsCondDag ex41S3 ex41Delta2 :=
    hwfAll ex41Delta2 (by
      change Membership.mem (allCondDags ex41S3 (condEPool ex41Lits)) _
      rw [ex41_allCondDags_eq]; simp)
  have hwf3 : IsCondDag ex41S3 ex41Delta3 :=
    hwfAll ex41Delta3 (by
      change Membership.mem (allCondDags ex41S3 (condEPool ex41Lits)) _
      rw [ex41_allCondDags_eq]; simp)
  refine And.intro hwf1 (And.intro hwf2 (And.intro hwf3 ?_))
  intro heq
  let M : Struct ex41Sig := {
    Carrier := Bool
    interp := fun _ _ => true
    nonempty := Nonempty.intro false
  }
  let rhoZ : Ex41Z -> Bool := fun z =>
    match z with
    | .z0 => false
    | .z5 => false
    | _ => true
  have h2True : evalQF M rhoZ (phiDeltaQF ex41S3 ex41Delta2) := by
    apply (evalQF_phiDeltaQF ex41S3 ex41Delta2 hwf2 M (fun _ => false) rhoZ).mpr
    intro hguard
    have h45 : rhoZ .z5 = rhoZ .z4 := hguard.1
    cases h45
  have h1True : evalQF M rhoZ (phiDeltaQF ex41S3 ex41Delta1) := (heq M rhoZ).mpr h2True
  have h1Raw := (evalQF_phiDeltaQF ex41S3 ex41Delta1 hwf1 M (fun _ => false) rhoZ).mp h1True
  have hbody := h1Raw (And.intro rfl trivial) (And.intro rfl trivial)
  have hfilt : ex41S3.filter (clauseInLangWBool (condDagVars ex41Delta1)) =
      [{ ant := [], head := .appEq (mkEx41App .h (.inl 1) (.inl 2)) (.inr .z0) },
       { ant := [(.inr .z2, .inr .z1)], head := .varEq (.inl 1) (.inr .z3) },
       { ant := [(.inr .z5, .inr .z4)], head := .varEq (.inl 2) (.inr .z6) },
       { ant := [(.inl 1, .inr .z1p)], head := .varEq (.inl 2) (.inr .z2p) },
       { ant := [(.inl 2, .inr .z1pp)], head := .varEq (.inl 1) (.inr .z2pp) }] := rfl
  unfold phiDeltaRaw phiDeltaAux at hbody
  rw [hfilt] at hbody
  simp only [List.map_cons, QFForm.conj, QFForm.subst, hornClauseToQF, varEqListToQF,
    hornHeadToQF, FlatApp.toTerm, evalQF, M, rhoZ, mkEx41App] at hbody
  have htf := hbody.1 trivial
  cases htf

/-- **Paper Example `4.3` (Complete Conditional DAG Extraction):**
The uniform interpolant `condFlatUI ex41Lits` is EUF-equivalent to the conjunction of the three
non-trivial conditional DAG formulae `phi_{delta_1} /\ phi_{delta_2} /\ phi_{delta_3}`. -/
theorem ex43_condFlatUI_equiv :
    EUFEquiv (condFlatUI ex41Lits)
      (.and (phiDeltaQF ex41S3 ex41Delta1)
        (.and (phiDeltaQF ex41S3 ex41Delta2) (phiDeltaQF ex41S3 ex41Delta3))) := by
  have hsat := ex41_saturated.2
  have hUIeq : EUFEquiv (condFlatUI ex41Lits) (condFlatUI_of_S3 (condEPool ex41Lits) ex41S3) :=
    ui_unique (theorem5_2_condFlatUI ex41Lits).2 (theorem5_2_of_saturated ex41Lits ex41S3 hsat).2
  apply eufEquiv_trans hUIeq
  intro M rhoZ
  unfold condFlatUI_of_S3
  rw [ex41_allCondDags_eq]
  simp only [List.map_cons, List.map_nil, QFForm.conj, evalQF]
  have hwfAll := allCondDagsAux_wf ex41S3 (condEPool ex41Lits).length [] (condEPool ex41Lits)
    (fun _ _ h => by cases h)
  have hnil : evalQF M rhoZ (phiDeltaQF ex41S3 []) := by
    have h0 : phiDeltaQF ex41S3 [] = .top := rfl
    rw [h0]; trivial
  have hE1 : evalQF M rhoZ (phiDeltaQF ex41S3 [ex41DefE1Base]) := by
    have hwf : IsCondDag ex41S3 [ex41DefE1Base] :=
      hwfAll _ (by change Membership.mem (allCondDags ex41S3 (condEPool ex41Lits)) _; rw [ex41_allCondDags_eq]; simp)
    apply (evalQF_phiDeltaQF ex41S3 [ex41DefE1Base] hwf M (fun _ => rhoZ .z0) rhoZ).mpr
    have hfilt : ex41S3.filter (clauseInLangWBool (condDagVars [ex41DefE1Base])) =
        [{ ant := [(.inr .z2, .inr .z1)], head := .varEq (.inl 1) (.inr .z3) }] := rfl
    unfold phiDeltaRaw phiDeltaAux
    rw [hfilt]
    intro _
    simp only [List.map_cons, List.map_nil, QFForm.conj, hornClauseToQF,
      varEqListToQF, hornHeadToQF]
    exact And.intro (fun _ => rfl) trivial
  have hE2 : evalQF M rhoZ (phiDeltaQF ex41S3 [ex41DefE2Base]) := by
    have hwf : IsCondDag ex41S3 [ex41DefE2Base] :=
      hwfAll _ (by change Membership.mem (allCondDags ex41S3 (condEPool ex41Lits)) _; rw [ex41_allCondDags_eq]; simp)
    apply (evalQF_phiDeltaQF ex41S3 [ex41DefE2Base] hwf M (fun _ => rhoZ .z0) rhoZ).mpr
    have hfilt : ex41S3.filter (clauseInLangWBool (condDagVars [ex41DefE2Base])) =
        [{ ant := [(.inr .z5, .inr .z4)], head := .varEq (.inl 2) (.inr .z6) }] := rfl
    unfold phiDeltaRaw phiDeltaAux
    rw [hfilt]
    intro _
    simp only [List.map_cons, List.map_nil, QFForm.conj, hornClauseToQF,
      varEqListToQF, hornHeadToQF]
    exact And.intro (fun _ => rfl) trivial
  have h3Rev : evalQF M rhoZ (phiDeltaQF ex41S3 ex41Delta3) ->
      evalQF M rhoZ (phiDeltaQF ex41S3 ex41Delta3Rev) := by
    intro h3
    have hwf3 : IsCondDag ex41S3 ex41Delta3 :=
      hwfAll _ (by change Membership.mem (allCondDags ex41S3 (condEPool ex41Lits)) _; rw [ex41_allCondDags_eq]; simp)
    have hwfR : IsCondDag ex41S3 ex41Delta3Rev :=
      hwfAll _ (by change Membership.mem (allCondDags ex41S3 (condEPool ex41Lits)) _; rw [ex41_allCondDags_eq]; simp)
    have h3Raw := (evalQF_phiDeltaQF ex41S3 ex41Delta3 hwf3 M (fun _ => rhoZ .z0) rhoZ).mp h3
    apply (evalQF_phiDeltaQF ex41S3 ex41Delta3Rev hwfR M (fun _ => rhoZ .z0) rhoZ).mpr
    have hfiltEq : ex41S3.filter (clauseInLangWBool (condDagVars ex41Delta3Rev)) =
        ex41S3.filter (clauseInLangWBool (condDagVars ex41Delta3)) := rfl
    unfold phiDeltaRaw phiDeltaAux at h3Raw |-
    rw [hfiltEq]
    intro hg2 hg1
    have hbody := h3Raw hg1 hg2
    have hcomm : forall phi : QFForm ex41Sig (Sum Nat Ex41Z),
        evalQF M (Sum.elim (fun _ => rhoZ .z0) rhoZ)
          ((phi.subst (substSingleE 1 (.var (.inr .z3)))).subst
            (substSingleE 2 (.var (.inr .z6)))) <->
        evalQF M (Sum.elim (fun _ => rhoZ .z0) rhoZ)
          ((phi.subst (substSingleE 2 (.var (.inr .z6)))).subst
            (substSingleE 1 (.var (.inr .z3)))) := fun phi => by
      rw [evalQF_subst, evalQF_subst, evalQF_subst, evalQF_subst]
      apply evalQF_congr_on_vars
      intro v _
      cases v with
      | inr z => rfl
      | inl k =>
        by_cases hk1 : k = 1
        . rw [hk1]; rfl
        . by_cases hk2 : k = 2
          . rw [hk2]; rfl
          . simp only [substSingleE, hk1, hk2, ite_false, evalTerm, Sum.elim]
    exact (hcomm _).mpr hbody
  constructor
  . intro h
    exact And.intro h.2.2.2.1 (And.intro h.2.2.2.2.2.2.1 h.2.2.1)
  . intro h
    exact And.intro hnil (And.intro hE1 (And.intro h.2.2 (And.intro h.1
      (And.intro hE2 (And.intro (h3Rev h.2.2) (And.intro h.2.1 trivial))))))

/-! ## Section 4: Unified `GhilardiGK22Atlas` -/

/-- Unified atlas packaging every headline theorem, algorithmic complexity bound, model-theoretic
characterization, exponential lower bound, negative control (`NC1`-`NC3`), and verified paper
example (`2.1`, `3.1`, `3.2`/`4.4`, `3.3`, `4.1`-`4.5`) of Ghilardi-Gianola-Kapur (2022). -/
structure GhilardiGK22Atlas : Prop where
  -- Remark 2.1: reduction of function-symbol elimination to variable elimination.
  rem2_1_fun_elim :
    forall {sig : Sig} {Z : Type} {m k : Nat}
      (t : Fin m -> Fin k -> Term sig Z) (psi : QFForm sig (Sum (Fin m) Z))
      (M : Struct sig) (rhoZ : Z -> M.Carrier),
      (Exists fun fInterp : (Fin k -> M.Carrier) -> M.Carrier =>
        Exists fun rhoE : Fin m -> M.Carrier =>
          (forall i : Fin m, fInterp (fun r => evalTerm M rhoZ (t i r)) = rhoE i) /\
          evalQF M (Sum.elim rhoE rhoZ) psi) <->
      (Exists fun rhoE : Fin m -> M.Carrier =>
        (forall i j : Fin m,
          (forall r : Fin k, evalTerm M rhoZ (t i r) = evalTerm M rhoZ (t j r)) ->
          rhoE i = rhoE j) /\
        evalQF M (Sum.elim rhoE rhoZ) psi)
  -- Uniqueness of EUF uniform interpolants up to logical equivalence.
  ui_uniqueness :
    forall {sig : Sig} {E Z : Type} {phi : QFForm sig (Sum E Z)} {psi1 psi2 : QFForm sig Z},
      IsEUFUniformInterpolant phi psi1 -> IsEUFUniformInterpolant phi psi2 -> EUFEquiv psi1 psi2
  -- DAG unravelling equivalence (Paper Sec. 2.3).
  dag_unravelling :
    forall {sig : Sig} {Z : Type} (defaultZ : Z)
      (delta : List (DagEntry sig Z)) (phi : List (FlatLit sig (Sum Nat Z))),
      DagWF delta -> FlatListYDefined delta phi ->
      forall (M : Struct sig) (rhoZ : Z -> M.Carrier),
        (Exists fun rhoY : Nat -> M.Carrier =>
          evalDag M rhoY rhoZ delta /\ evalFlatList M (Sum.elim rhoY rhoZ) phi) <->
        evalQF M rhoZ (unravelFlatList defaultZ delta phi)
  -- Lemma 5.1 (iff for EUF): Cover-by-Extensions characterizes uniform interpolants.
  lem5_1_cover_iff :
    forall {sig : Sig} {E Z : Type} (phi : QFForm sig (Sum E Z)) (psi : QFForm sig Z),
      IsEUFUniformInterpolant phi psi <-> HasCoverByExtensions phi psi
  -- Lemma 5.2: convergent flat GRS normal-form term algebra satisfies positive and negative constraints.
  lem5_2_nf_algebra :
    forall {sig : Sig} {C : Type} (G : FlatGRS sig C) (hC : Nonempty C),
      (forall t u : Term sig C,
        evalTerm (nfStruct G hC) (nfEnv G hC) t = evalTerm (nfStruct G hC) (nfEnv G hC) u <->
        nfTerm G t = nfTerm G u) /\
      (forall t u : Term sig C,
        evalTerm (nfStruct G hC) (nfEnv G hC) t = evalTerm (nfStruct G hC) (nfEnv G hC) u <->
        Conv (FlatRed G) t u) /\
      (forall S : List (Prod (Term sig C) (Term sig C)),
        (forall p, Membership.mem S p ->
          Not (evalTerm (nfStruct G hC) (nfEnv G hC) p.1 =
            evalTerm (nfStruct G hC) (nfEnv G hC) p.2)) <->
        (forall p, Membership.mem S p -> Not (nfTerm G p.1 = nfTerm G p.2)))
  -- Proposition 3.1: repaired tableaux termination measure strictly decreases at every step.
  prop3_1_termination :
    forall {sig : Sig} {Z : Type} [DecidableEq Z]
      {zPool : List Z} {nE : Nat} {s : TabState sig Z} {cs : List (TabState sig Z)},
      TabWF zPool nE s -> TabBranchStep s cs ->
      forall c, Membership.mem cs c ->
        tabMeasure (fixedEFreePool zPool nE) c < tabMeasure (fixedEFreePool zPool nE) s
  -- Remark 3.3: quadratic per-branch step bound for Algorithm 1.
  rem3_3_quadratic_branch :
    forall {sig : Sig} {Z : Type} [DecidableEq Z]
      {zPool : List Z} {nE k : Nat} {s0 sEnd : TabState sig Z},
      TabWF zPool nE s0 -> TabBranchPath k s0 sEnd ->
      k <= 1 + 2 * s0.psi.length + (nE + zPool.length) * (nE + zPool.length - 1) / 2
  -- Remark 3.4: zero branching and linear step bound on unary signatures.
  rem3_4_unary_tractable :
    (forall {sig : Sig} {Z : Type} [DecidableEq Z],
      IsUnarySig sig ->
      forall {s : TabState sig Z} {cs : List (TabState sig Z)},
        TabBranchStep s cs -> Exists fun s' => cs = [s'] /\ TabHighStep s s') /\
    (forall {sig : Sig} {Z : Type} [DecidableEq Z],
      IsUnarySig sig ->
      forall {k : Nat} {s0 sEnd : TabState sig Z},
        TabBranchPath k s0 sEnd -> k <= 1 + 2 * s0.psi.length)
  -- Theorem 5.1: soundness and completeness of Algorithm 1 (Tableaux) for arbitrary QF formulae.
  thm5_1_tableaux :
    forall {sig : Sig} {Z : Type} [DecidableEq Z] (defaultZ : Z) (phi : QFForm sig (Sum Nat Z)),
      HasCoverByExtensions phi (tableauxUI defaultZ phi) /\
      IsEUFUniformInterpolant phi (tableauxUI defaultZ phi)
  -- Lemma 4.1: one-sided soundness of conditional DAG formulae `phi_delta`.
  lem4_1_cdag_sound :
    forall {sig : Sig} {Z : Type} (S : List (HornClause sig Z))
      (delta : List (CondDagEntry sig Z)),
      IsCondDag S delta ->
      forall (M : Struct sig) (rhoE : Nat -> M.Carrier) (rhoZ : Z -> M.Carrier),
        evalClauseList M (Sum.elim rhoE rhoZ) S -> evalQF M rhoZ (phiDeltaQF S delta)
  -- Theorem 5.2: soundness and completeness of Algorithm 2 (Conditional DAGs) for arbitrary QF formulae.
  thm5_2_conditional :
    forall {sig : Sig} {Z : Type} [DecidableEq Z] (phi : QFForm sig (Sum Nat Z)),
      HasCoverByExtensions phi (condUI phi) /\
      IsEUFUniformInterpolant phi (condUI phi)
  -- Semantic equivalence between Algorithm 1 (`tableauxUI`) and Algorithm 2 (`condUI`).
  alg1_equiv_alg2_general :
    forall {sig : Sig} {Z : Type} [DecidableEq Z] (defaultZ : Z) (phi : QFForm sig (Sum Nat Z)),
      EUFEquiv (tableauxUI defaultZ phi) (condUI phi)
  -- Example 4.5: zero conditional definitions, exponential `>= 2^{N-2}` lower bound, exact counts `1, 2, 5, 16`.
  ex45_exponential_lb :
    (forall {N : Nat}, 2 <= N -> allCondDags (condS3 (ex45Lits N)) (condEPool (ex45Lits N)) = [[]]) /\
    (forall {N : Nat}, 2 <= N -> 2 ^ (N - 2) <= (ex45L0Clauses N).length) /\
    (forall {N : Nat}, 2 <= N -> (ex45L0Clauses N).length = (allSimple1NPaths N).length) /\
    ((ex45L0Clauses 2).length = 1 /\ (ex45L0Clauses 3).length = 2 /\
     (ex45L0Clauses 4).length = 5 /\ (ex45L0Clauses 5).length = 16)
  -- Negative Control NC1: Proposition 3.1 measure repair witnesses for Rules (1.i), (4.0), and (2).
  nc1_measure_repair :
    (let s := initTabState nc1Rule1iLits
     TabHighStep s nc1Rule1iNext /\ nc1Rule1iNext.psi.length = s.psi.length /\
     tabMeasure [] s = 5 /\ tabMeasure [] nc1Rule1iNext = 4) /\
    (let s := initTabState ex31Lits
     TabBranchStep s [ex31Child40, ex31Child41] /\ ex31Child40.psi.length = s.psi.length) /\
    (TabHighStep nc1Rule2State nc1Rule2Next /\
     tabC2 [.inr TwoZ.z0, .inr TwoZ.z1] nc1Rule2State = 1 /\
     tabC2 [.inl 0, .inr TwoZ.z0, .inr TwoZ.z1] nc1Rule2Next = 3 /\
     tabMeasure (fixedEFreePool [TwoZ.z0, TwoZ.z1] 1) nc1Rule2State = 5 /\
     tabMeasure (fixedEFreePool [TwoZ.z0, TwoZ.z1] 1) nc1Rule2Next = 4)
  -- Negative Control NC2: Paper Footnote 6 clique clause is strictly subsumed for `|X| >= 3`.
  nc2_footnote6_fix :
    (forall {N m : Nat} {X : List Nat},
      1 < m -> m < N -> Membership.mem X 1 -> Membership.mem X m -> Membership.mem X N ->
      Subsumes (ex45PathClause N [1, N]) (fn6CliqueClause N X) /\
      Not (ex45PathClause N [1, N] = fn6CliqueClause N X) /\
      Not (Membership.mem (condS3 (ex45Lits N)) (fn6CliqueClause N X))) /\
    (Subsumes (ex45PathClause 3 [1, 3]) (fn6CliqueClause 3 [1, 2, 3]) /\
     Not (ex45PathClause 3 [1, 3] = fn6CliqueClause 3 [1, 2, 3]) /\
     Not (Membership.mem (condS3 (ex45Lits 3)) (fn6CliqueClause 3 [1, 2, 3])))
  -- Negative Control NC3: Remark 3.4 unary zero-split vs binary branching contrast.
  nc3_unary_vs_binary :
    IsUnarySig unarySig /\ (runTableaux nc1Rule1iLits).length = 1 /\
    (Exists fun cs : List (TabState binSig Ex21Z) =>
      findTabStep? (initTabState ex21Lits) = some cs /\
      TabBranchStep (initTabState ex21Lits) cs /\ cs.length = 2)
  -- Verified Paper Examples 2.1, 3.1, 3.2/4.4, 3.3 (with Leaf 2 typo fix), and 4.1-4.3.
  paper_examples :
    EUFEquiv (tableauxFlatUI .z1 ex21Lits) ex21Target /\
    EUFEquiv (condFlatUI ex21Lits) ex21Target /\
    EUFEquiv (tableauxFlatUI .z1 ex31Lits) ex21Target /\
    EUFEquiv (tableauxFlatUI .z0 ex32Lits) ex32Target /\
    EUFEquiv (condFlatUI ex32Lits) ex32Target /\
    EUFEquiv (tableauxFlatUI .z1 ex33Lits) ex33Target /\
    EUFEquiv (condFlatUI ex33Lits) ex33Target /\
    IsTerminal ex33Leaf1 /\ IsTerminal ex33Leaf2 /\ IsTerminal ex33Leaf6 /\
    Not (EUFEquiv (phiDeltaQF ex41S3 ex41Delta1) (phiDeltaQF ex41S3 ex41Delta2)) /\
    EUFEquiv (condFlatUI ex41Lits)
      (.and (phiDeltaQF ex41S3 ex41Delta1)
        (.and (phiDeltaQF ex41S3 ex41Delta2) (phiDeltaQF ex41S3 ex41Delta3)))

/-- Complete formal witness of `GhilardiGK22Atlas`. -/
theorem ghilardiGK22_atlas : GhilardiGK22Atlas where
  rem2_1_fun_elim := remark2_1_function_symbol_elimination
  ui_uniqueness := ui_unique
  dag_unravelling := dag_unravel_equiv
  lem5_1_cover_iff := lemma5_1_cover_by_extensions_iff_euf
  lem5_2_nf_algebra := lemma5_2_nf_term_algebra
  prop3_1_termination := prop3_1_tabStep_measure_lt
  rem3_3_quadratic_branch := rem3_3_branch_step_bound
  rem3_4_unary_tractable := And.intro rem3_4_unary_no_split rem3_4_unary_linear_bound
  thm5_1_tableaux := theorem5_1_tableauxUI
  lem4_1_cdag_sound := lemma4_1_oneside
  thm5_2_conditional := theorem5_2_condUI
  alg1_equiv_alg2_general := alg1_equiv_alg2
  ex45_exponential_lb :=
    And.intro ex45_zero_cond_dags
      (And.intro ex45_exp_lower_bound
        (And.intro ex45L0Clauses_length_eq ex45_exact_counts_2_to_5))
  nc1_measure_repair :=
    And.intro
      (And.intro nc1_rule1_i_witness.1
        (And.intro nc1_rule1_i_witness.2.1
          (And.intro nc1_rule1_i_witness.2.2.2.1 nc1_rule1_i_witness.2.2.2.2.1)))
      (And.intro
        (And.intro nc1_rule4_0_witness.2.1 nc1_rule4_0_witness.2.2.1)
        (And.intro nc1_rule2_dynamic_diseq_witness.1
          (And.intro nc1_rule2_dynamic_diseq_witness.2.1
            (And.intro nc1_rule2_dynamic_diseq_witness.2.2.1
              (And.intro nc1_rule2_dynamic_diseq_witness.2.2.2.2.2.1
                nc1_rule2_dynamic_diseq_witness.2.2.2.2.2.2)))))
  nc2_footnote6_fix := And.intro nc2_footnote6_clique_not_minimal nc2_footnote6_concrete_n3
  nc3_unary_vs_binary :=
    And.intro nc3_unary_zero_split_vs_binary.1
      (And.intro nc3_unary_zero_split_vs_binary.2.1
        nc3_unary_zero_split_vs_binary.2.2.2.2)
  paper_examples :=
    And.intro ex21_ui_equiv.2.2.1
      (And.intro ex21_ui_equiv.2.2.2.2
        (And.intro ex31_ui_equiv.2.1
          (And.intro ex32_ex44_ui_equiv.2.1
            (And.intro ex32_ex44_ui_equiv.2.2.2
              (And.intro ex33_ui_and_leaves.1
                (And.intro ex33_ui_and_leaves.2.1
                  (And.intro ex33_ui_and_leaves.2.2.2.1
                    (And.intro ex33_ui_and_leaves.2.2.2.2.2.1
                      (And.intro ex33_ui_and_leaves.2.2.2.2.2.2.2.2.1
                        (And.intro ex42_cdag_inequiv.2.2.2 ex43_condFlatUI_equiv))))))))))

end PNP.GhilardiGK22UniformInterpolantsAtlas
