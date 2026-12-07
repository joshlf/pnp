/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.GGKSResolutionLifting
import PNP.ABSRWGeneratorLowerBounds
import PNP.GKMPDagLiftingAndRRefLB

/-!
# Exponential Monotone Circuit & Cutting Planes Lower Bounds from Resolution Width

Instantiates the GGKS DAG-like communication lifting theorem (`PNP.GGKSResolutionLifting`),
the exact `RectDAG ↔ MonotoneCircuit` equivalence (`PNP.RectangleDAGCore`), and the
Simplex-DAG / Cutting Planes block-width lifting engine (`PNP.GKMPDagLiftingAndRRefLB`) on
explicit high-Resolution-width unsatisfiable CNF families:

1. **Explicit Lifted Monotone Function `liftedMonotoneFn F m` (`mCSP-SAT` / `Lifted-UNSAT`):**
   - Encodes every clause-pointer pair `(c ∈ F, β : vars(c) → Fin m)` as a Boolean input
     coordinate (`liftedInputLen F m ≤ F.length * m ^ k` when `cnfWidth F ≤ k`), proving
     monotonicity (`liftedMonotoneFn_monotone`), YES-encoding (`liftedMonotoneFn_aliceEnc`),
     NO-encoding under unsatisfiability (`liftedMonotoneFn_bobEnc_false`), and exact `mKW`
     reduction to `liftedSearchCNF F m`.
   - Proves the master lower bound `monotoneCircuit_exp_lb_from_res_width`: any unsatisfiable CNF
     `F` requiring `DAGResProof` width `> 3 * d` yields `M ^ d < 4 * (3 * C.size + 1)` (and
     `2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)`) for every well-formed `MonotoneCircuit`
     computing `liftedMonotoneFn F (M ^ 5)`.
2. **Concrete Exponential Monotone Circuit Instantiations:**
   - **4D Grid Tseitin (`liftedTseitin_monotoneCircuit_exp_lb`):** width `≥ g ^ 3 / 9`, clause
     width `≤ 8` (polynomial input length `≤ F.length * m ^ 8`), exponential monotone circuit
     lower bound from `PNP.DAGResolutionWidthSize.gridTseitinCNF`.
   - **Pigeonhole Principle (`phpCNF_dag_width_lower_bound`, `liftedPHP_rectDAG_and_monotoneCircuit_exp_lb`):**
     width `≥ n` on `phpCNF n`, yielding `M ^ ((n - 1) / 3) < 4 * D.size` for `RectDAG` and
     `M ^ ((n - 1) / 3) < 4 * (3 * C.size + 1)` for `MonotoneCircuit`.
   - **ABSRW Explicit Boundary Expander (`liftedABSRWExpander_monotoneCircuit_exp_lb`):**
     row weight `≤ 8`, width `Ω(n)`, polynomial input length `≤ F.length * m ^ 8`, and
     `2 ^ Ω(n log n)` monotone circuit lower bound.
3. **Cutting Planes & Triangle-DAG / Monotone-Real-Circuit Lower Bounds from Resolution Width:**
   - Specializes `blockLiftCNF` to `ℓ = 1` (`unitBlockLiftCNF F k`), proves
     `clauseWidth c ≤ 2 * clauseBlockWidth h1 c`, and deduces `ggks_cp_size_lb_from_res_width`:
     every `DAGRes` width lower bound `> 6 * (400 * d + 100)` lifts to `2 ^ (d * k) < ρ.size` for
     every `CPProof` and `2 ^ (d * k) < D.size` for every degree-`≤ 1` `MultiSimplexDAG`, together
     with concrete `liftedTseitin_cp_exp_lb` and `liftedPHP_cp_exp_lb`.

## References

- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2018 / 2020), *Monotone circuit
  lower bounds from resolution*, STOC 2018 / JACM 67(6), Article 34.
- Dmitry Sokolov (2017), *Dag-like communication and its applications*, CSR 2017, LNCS 10304,
  294–307.
- Pavel Pudlák (1997 / 2010), *Lower bounds for resolution and cutting plane proofs and monotone
  computations*, JSL 62(3), 981–998; FSTTCS 2010, LIPIcs 8, 30–41.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MonotoneCircuitFromResolutionLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneUnsatCertificateCore
open PNP.SimplexDAGLiftingCore
open PNP.GKMPDagLiftingAndRRefLB
open PNP.TreeCPDensityCore (XDom YDom allFinFuns allXDom allXDom_nodup mem_allXDom
  allXDom_length list_nodup_len_le_of_sub)
open PNP.RectangleDAGCore
open PNP.GGKSResolutionLifting
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.AC02FregeWRPBarrier
open PNP.ABSRWGenerator

/-! ## Section 1: Explicit Lifted Monotone Function `liftedMonotoneFn F m` (`mCSP-SAT`) -/

/-- Deduplicated list of propositional variables occurring in a clause `c : Clause N`. -/
def clauseVarList {N : Nat} (c : Clause N) : List (Fin N) :=
  dedupList (c.map Lit.var)

/-- Duplicate-freeness of `clauseVarList c`. -/
theorem clauseVarList_nodup {N : Nat} (c : Clause N) : (clauseVarList c).Nodup :=
  dedupList_nodup _

/-- Every literal's variable in `c` appears in `clauseVarList c`. -/
theorem mem_clauseVarList_of_mem {N : Nat} {c : Clause N} {lt : Lit N} (h : lt ∈ c) :
    lt.var ∈ clauseVarList c :=
  (mem_dedupList _ _).mpr (List.mem_map.mpr ⟨lt, h, rfl⟩)

/-- The number of distinct variables in `c` is bounded by `clauseWidth c`. -/
theorem clauseVarList_length_le_clauseWidth {N : Nat} (c : Clause N) :
    (clauseVarList c).length ≤ clauseWidth c := by
  have hsub : ∀ v ∈ clauseVarList c, v ∈ (dedupLits c).map Lit.var := by
    intro v hv
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp ((mem_dedupList _ _).mp hv)
    exact List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hlt, rfl⟩
  have hle := list_nodup_len_le_of_sub (clauseVarList c) ((dedupLits c).map Lit.var)
    (clauseVarList_nodup c) hsub
  simpa [clauseWidth, List.length_map] using hle

/-- Locate the index of variable `v` inside a variable list `vs`. -/
def idxOfVarAux {N : Nat} (v : Fin N) : Nat → List (Fin N) → Option Nat
  | _, [] => none
  | off, w :: ws => if w = v then some off else idxOfVarAux v (off + 1) ws

private theorem idxOfVarAux_some {N : Nat} (v : Fin N) :
    ∀ (off : Nat) (vs : List (Fin N)) (idx : Nat),
      idxOfVarAux v off vs = some idx →
      off ≤ idx ∧ ∃ hlt : idx - off < vs.length, vs[idx - off]'hlt = v
  | _, [], _, h => by cases h
  | off, w :: ws, idx, h => by
      dsimp only [idxOfVarAux] at h
      by_cases hw : w = v
      · simp only [hw, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.le_refl _, by simp, by simp [hw]⟩
      · simp only [hw, ↓reduceIte] at h
        obtain ⟨hle, hlt, heq⟩ := idxOfVarAux_some v (off + 1) ws idx h
        have hpos : idx - off = (idx - (off + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, ?_⟩
        have hget : GetElem.getElem (w :: ws) (idx - off) (by simp; omega) =
            ws[idx - (off + 1)]'hlt := by
          simp [hpos]
        rw [hget]; exact heq

private theorem idxOfVarAux_ne_none {N : Nat} (v : Fin N) :
    ∀ (off : Nat) (vs : List (Fin N)), v ∈ vs → idxOfVarAux v off vs ≠ none
  | _, [], h => by cases h
  | off, w :: ws, h => by
      dsimp only [idxOfVarAux]
      by_cases hw : w = v
      · simp [hw]
      · simp only [hw, ↓reduceIte]
        rcases List.mem_cons.mp h with rfl | hws
        · exact False.elim (hw rfl)
        · exact idxOfVarAux_ne_none v (off + 1) ws hws

/-- Index of variable `v` in `vs : List (Fin N)` as `Option (Fin vs.length)`. -/
def idxOfVar {N : Nat} (vs : List (Fin N)) (v : Fin N) : Option (Fin vs.length) :=
  match idxOfVarAux v 0 vs with
  | none => none
  | some idx =>
      if hlt : idx < vs.length then some ⟨idx, hlt⟩ else none

/-- Whenever `v ∈ vs`, `idxOfVar vs v` returns `some j` with `vs[j.val] = v`. -/
theorem idxOfVar_of_mem {N : Nat} {vs : List (Fin N)} {v : Fin N} (hv : v ∈ vs) :
    ∃ j : Fin vs.length, idxOfVar vs v = some j ∧ vs[j.val]'j.isLt = v := by
  have hne := idxOfVarAux_ne_none v 0 vs hv
  dsimp only [idxOfVar]
  cases h : idxOfVarAux v 0 vs with
  | none => exact False.elim (hne h)
  | some idx =>
      obtain ⟨_, hlt, heq⟩ := idxOfVarAux_some v 0 vs idx h
      have hlt' : idx < vs.length := by simpa using hlt
      have heq' : vs[idx]'hlt' = v := by simpa using heq
      exact ⟨⟨idx, hlt'⟩, by simp [hlt'], heq'⟩

/-- A single coordinate of the lifted monotone function `liftedMonotoneFn F m`: a clause index
`ci : Fin F.length` paired with a local Alice pointer assignment `β` on `clauseVarList F[ci]`. -/
abbrev LiftedCoord {N : Nat} (F : CNF N) (m : Nat) : Type :=
  (ci : Fin F.length) × (Fin (clauseVarList (F[ci.val]'ci.isLt)).length → Fin m)

/-- Complete enumeration of all input coordinates `LiftedCoord F m`. -/
def liftedCoordList {N : Nat} (F : CNF N) (m : Nat) : List (LiftedCoord F m) :=
  (List.finRange F.length).flatMap fun ci =>
    (allFinFuns (clauseVarList (F[ci.val]'ci.isLt)).length (List.finRange m)).map fun β =>
      ⟨ci, β⟩

/-- Input bit-length `(liftedCoordList F m).length` of `liftedMonotoneFn F m`. -/
def liftedInputLen {N : Nat} (F : CNF N) (m : Nat) : Nat :=
  (liftedCoordList F m).length

private theorem allFinFuns_len_eq {β : Type} (k : Nat) (dom : List β) :
    (allFinFuns k dom).length = dom.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [allFinFuns]
      have hfl : ∀ (l : List β) (g : β → List (Fin (k + 1) → β)) (c : Nat),
          (∀ x ∈ l, (g x).length = c) → (l.flatMap g).length = l.length * c := by
        intro l g c hc
        induction l with
        | nil => simp
        | cons x xs ihx =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
              hc x List.mem_cons_self, ihx (fun y hy => hc y (List.mem_cons_of_mem x hy)),
              Nat.add_mul, Nat.one_mul]
            omega
      rw [hfl dom _ (dom.length ^ k) (fun _ _ => by rw [List.length_map, ih]),
        Nat.pow_succ, Nat.mul_comm]

private theorem mem_allFinFuns_of_all {β : Type} (k : Nat) (dom : List β)
    (hdom : ∀ b : β, b ∈ dom) (f : Fin k → β) : f ∈ allFinFuns k dom := by
  induction k with
  | zero =>
      dsimp only [allFinFuns]
      have : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [this]; exact List.mem_cons_self
  | succ k ih =>
      dsimp only [allFinFuns]
      refine List.mem_flatMap.mpr ⟨f 0, hdom (f 0), ?_⟩
      refine List.mem_map.mpr ⟨fun i => f i.succ, ih (fun i => f i.succ), ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- Polynomial input-length bound: whenever `1 ≤ m` and every clause of `F` has `clauseWidth ≤ k`,
`liftedInputLen F m ≤ F.length * m ^ k`. -/
theorem liftedInputLen_le {N m k : Nat} {F : CNF N} (hm : 1 ≤ m)
    (hw : ∀ c ∈ F, clauseWidth c ≤ k) :
    liftedInputLen F m ≤ F.length * m ^ k := by
  dsimp only [liftedInputLen, liftedCoordList]
  have hfl : ∀ (l : List (Fin F.length)) (g : Fin F.length → List (LiftedCoord F m)) (c : Nat),
      (∀ x ∈ l, (g x).length ≤ c) → (l.flatMap g).length ≤ l.length * c := by
    intro l g c hc
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hc x List.mem_cons_self
        have h2 := ih (fun y hy => hc y (List.mem_cons_of_mem x hy))
        omega
  have hbound : ∀ ci ∈ List.finRange F.length,
      ((allFinFuns (clauseVarList (F[ci.val]'ci.isLt)).length (List.finRange m)).map
        fun β => (⟨ci, β⟩ : LiftedCoord F m)).length ≤ m ^ k := by
    intro ci _
    rw [List.length_map, allFinFuns_len_eq, List.length_finRange]
    have hcl := hw (F[ci.val]'ci.isLt) (List.getElem_mem ci.isLt)
    have hv := clauseVarList_length_le_clauseWidth (F[ci.val]'ci.isLt)
    exact Nat.pow_le_pow_right hm (Nat.le_trans hv hcl)
  have h1 := hfl (List.finRange F.length) _ (m ^ k) hbound
  rwa [List.length_finRange] at h1

/-- Extract the `q`-th input coordinate from `liftedCoordList F m`. -/
def getLiftedCoord {N : Nat} (F : CNF N) (m : Nat) (q : Fin (liftedInputLen F m)) :
    LiftedCoord F m :=
  (liftedCoordList F m).get ⟨q.val, q.isLt⟩

/-- Positivity of `liftedInputLen F m` whenever `F` is unsatisfiable and `1 ≤ m`. -/
theorem liftedInputLen_pos {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable) (hm : 1 ≤ m) :
    0 < liftedInputLen F m := by
  have hFne : F ≠ [] := by
    intro hnil
    have h := hU (fun _ => false)
    rw [hnil] at h; cases h
  have hFpos : 0 < F.length := List.length_pos_of_ne_nil hFne
  let ci : Fin F.length := ⟨0, hFpos⟩
  let vs := clauseVarList (F[ci.val]'ci.isLt)
  let β : Fin vs.length → Fin m := fun _ => ⟨0, hm⟩
  have hmem : (⟨ci, β⟩ : LiftedCoord F m) ∈ liftedCoordList F m := by
    dsimp only [liftedCoordList]
    exact List.mem_flatMap.mpr ⟨ci, List.mem_finRange ci,
      List.mem_map.mpr ⟨β, mem_allFinFuns_of_all _ (List.finRange m) List.mem_finRange β, rfl⟩⟩
  exact List.length_pos_of_mem hmem

/-- Alice's monotone YES-encoding `aliceEnc F m x : Assignment (liftedInputLen F m)`: coordinate
`(ci, β)` is `true` iff Alice's pointer tuple `x` matches `β` on every variable of clause `F[ci]`. -/
def aliceEnc {N : Nat} (F : CNF N) (m : Nat) (x : XDom N m) :
    Assignment (liftedInputLen F m) :=
  fun q =>
    let coord := getLiftedCoord F m q
    let vs := clauseVarList (F[coord.1.val]'coord.1.isLt)
    (List.finRange vs.length).all fun j => x (vs[j.val]'j.isLt) == coord.2 j

/-- Bob's monotone NO-encoding `bobEnc F m y : Assignment (liftedInputLen F m)`: coordinate
`(ci, β)` evaluates clause `F[ci]` under the local truth values `y v (β j)`. -/
def bobEnc {N : Nat} (F : CNF N) (m : Nat) (y : YDom N m) :
    Assignment (liftedInputLen F m) :=
  fun q =>
    let coord := getLiftedCoord F m q
    let c := F[coord.1.val]'coord.1.isLt
    let vs := clauseVarList c
    c.eval fun v =>
      match idxOfVar vs v with
      | some j => y v (coord.2 j)
      | none => false

/-- Fundamental consistency identity: whenever `aliceEnc F m x q = true`, `bobEnc F m y q`
equals `F[ci].eval (indAssign x y)`. -/
theorem bobEnc_eq_eval_of_aliceEnc {N m : Nat} (F : CNF N)
    (x : XDom N m) (y : YDom N m) (q : Fin (liftedInputLen F m))
    (hA : aliceEnc F m x q = true) :
    let ci := (getLiftedCoord F m q).1
    bobEnc F m y q = (F[ci.val]'ci.isLt).eval (indAssign x y) := by
  intro ci
  dsimp only [aliceEnc] at hA
  dsimp only [bobEnc]
  set coord := getLiftedCoord F m q
  set c := F[coord.1.val]'coord.1.isLt
  set vs := clauseVarList c
  have hagree : ∀ (j : Fin vs.length), x (vs[j.val]'j.isLt) = coord.2 j := fun j =>
    eq_of_beq (List.all_eq_true.mp hA j (List.mem_finRange j))
  let a1 : Assignment N := fun v =>
    match idxOfVar vs v with
    | some j => y v (coord.2 j)
    | none => false
  have hcongr : ∀ lt ∈ c, lt.eval a1 = lt.eval (indAssign x y) := by
    intro lt hlt
    have hv : lt.var ∈ vs := mem_clauseVarList_of_mem hlt
    obtain ⟨j, hj_eq, hj_var⟩ := idxOfVar_of_mem hv
    dsimp only [Lit.eval, a1, indAssign, indexGadget]
    rw [hj_eq]
    have hx : x lt.var = coord.2 j := by rw [← hj_var]; exact hagree j
    rw [hx]
  have hev : ∀ (l : List (Lit N)), (∀ lt ∈ l, lt.eval a1 = lt.eval (indAssign x y)) →
      l.any (fun lt => lt.eval a1) = l.any (fun lt => lt.eval (indAssign x y)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons u us ih =>
        simp only [List.any_cons, hl u List.mem_cons_self,
          ih (fun w hw => hl w (List.mem_cons_of_mem u hw))]
  exact hev c hcongr

/-- **Explicit Lifted Monotone Function `liftedMonotoneFn F m` (`mCSP-SAT` / `Lifted-UNSAT`):**
Accepts a Boolean string `u` iff `u` lies above `aliceEnc F m x` for some Alice input
`x : XDom N m`. -/
def liftedMonotoneFn {N : Nat} (F : CNF N) (m : Nat) :
    Assignment (liftedInputLen F m) → Bool :=
  fun u =>
    (allXDom N m).any fun x =>
      (List.finRange (liftedInputLen F m)).all fun q => !(aliceEnc F m x q) || u q

/-- Monotonicity of `liftedMonotoneFn F m`: increasing input bits preserves acceptance. -/
theorem liftedMonotoneFn_monotone {N m : Nat} (F : CNF N)
    {u v : Assignment (liftedInputLen F m)}
    (hle : ∀ q, u q = true → v q = true)
    (hu : liftedMonotoneFn F m u = true) :
    liftedMonotoneFn F m v = true := by
  dsimp only [liftedMonotoneFn] at hu ⊢
  obtain ⟨x, hx, hall⟩ := List.any_eq_true.mp hu
  refine List.any_eq_true.mpr ⟨x, hx, List.all_eq_true.mpr fun q hq => ?_⟩
  have h1 := List.all_eq_true.mp hall q hq
  cases hA : aliceEnc F m x q with
  | false => simp [hA]
  | true =>
      simp only [hA, Bool.not_true, Bool.false_or] at h1 ⊢
      exact hle q h1

/-- Every Alice encoding `aliceEnc F m x` is a YES-instance of `liftedMonotoneFn F m`. -/
theorem liftedMonotoneFn_aliceEnc {N m : Nat} (F : CNF N) (x : XDom N m) :
    liftedMonotoneFn F m (aliceEnc F m x) = true := by
  dsimp only [liftedMonotoneFn]
  refine List.any_eq_true.mpr ⟨x, mem_allXDom x, List.all_eq_true.mpr fun q _ => ?_⟩
  cases aliceEnc F m x q <;> rfl

/-- Every Bob encoding `bobEnc F m y` is a NO-instance of `liftedMonotoneFn F m` whenever `F`
is unsatisfiable. -/
theorem liftedMonotoneFn_bobEnc_false {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    (y : YDom N m) :
    liftedMonotoneFn F m (bobEnc F m y) = false := by
  cases h : liftedMonotoneFn F m (bobEnc F m y) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨x, _, hall⟩ := List.any_eq_true.mp h
      obtain ⟨c, hcF, hce⟩ := liftedSearchCNF_total (m := m) hU x y
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hcF
      let ci : Fin F.length := ⟨i, hi⟩
      let vs := clauseVarList (F[ci.val]'ci.isLt)
      let β : Fin vs.length → Fin m := fun j => x (vs[j.val]'j.isLt)
      have hcoord_mem : (⟨ci, β⟩ : LiftedCoord F m) ∈ liftedCoordList F m := by
        dsimp only [liftedCoordList]
        exact List.mem_flatMap.mpr ⟨ci, List.mem_finRange ci,
          List.mem_map.mpr ⟨β, mem_allFinFuns_of_all _ (List.finRange m) List.mem_finRange β, rfl⟩⟩
      obtain ⟨qIdx, hqLt, hqEq⟩ := List.mem_iff_getElem.mp hcoord_mem
      let q : Fin (liftedInputLen F m) := ⟨qIdx, hqLt⟩
      have hget_q : getLiftedCoord F m q = ⟨ci, β⟩ := by
        dsimp only [getLiftedCoord, q]; simpa using hqEq
      have hAq : aliceEnc F m x q = true := by
        let check : LiftedCoord F m → Bool := fun p =>
          let vs := clauseVarList (F[p.1.val]'p.1.isLt)
          (List.finRange vs.length).all fun j => x (vs[j.val]'j.isLt) == p.2 j
        change check (getLiftedCoord F m q) = true
        rw [hget_q]
        exact List.all_eq_true.mpr fun j _ => beq_self_eq_true _
      have hdom := List.all_eq_true.mp hall q (List.mem_finRange q)
      have hBq : bobEnc F m y q = true := by
        simpa [hAq] using hdom
      have hev := bobEnc_eq_eval_of_aliceEnc F x y q hAq
      dsimp only at hev
      rw [hBq] at hev
      have hci_eq : (getLiftedCoord F m q).1 = ci := by rw [hget_q]
      have hF_eq : F[(getLiftedCoord F m q).1.val]'(getLiftedCoord F m q).1.isLt = c := by
        rw [hci_eq]; exact hget
      have hce' : (F[(getLiftedCoord F m q).1.val]'(getLiftedCoord F m q).1.isLt).eval
          (indAssign x y) = false := by
        rw [hF_eq]; exact hce
      rw [hce'] at hev; cases hev

/-- Exact reduction from `mKW(liftedMonotoneFn F m)` to `liftedSearchCNF F m`: any coordinate `q`
separating `aliceEnc F m x` from `bobEnc F m y` identifies a falsified clause of `F`. -/
theorem mKW_liftedMonotoneFn_to_liftedSearchCNF {N m : Nat} {F : CNF N}
    (x : XDom N m) (y : YDom N m) (q : Fin (liftedInputLen F m))
    (hA : aliceEnc F m x q = true) (hB : bobEnc F m y q = false) :
    let ci := (getLiftedCoord F m q).1
    liftedSearchCNF F m x y (F[ci.val]'ci.isLt) := by
  intro ci
  refine ⟨List.getElem_mem ci.isLt, ?_⟩
  have hev := bobEnc_eq_eval_of_aliceEnc F x y q hA
  rw [← hev]; exact hB

/-- Compile any well-formed `MonotoneCircuit` computing `liftedMonotoneFn F m` into a `RectDAG`
solving `liftedSearchCNF F m` of size at most `3 * C.size + 1`. -/
def monotoneCircuit_to_liftedSearch_rectDAG {N m : Nat} {F : CNF N} (hU : F.Unsatisfiable)
    (hm : 1 ≤ m)
    (C : MonotoneCircuit (liftedInputLen F m)) (hWF : C.WellFormed)
    (hcomp : ∀ u, C.eval u = liftedMonotoneFn F m u) :
    { D : RectDAG (XDom N m) (YDom N m) (Clause N) (liftedSearchCNF F m) //
      D.size ≤ 3 * C.size + 1 } := by
  have hpos : 0 < liftedInputLen F m := liftedInputLen_pos hU hm
  let D0 := monotoneCircuit_to_rectDAG hpos (liftedMonotoneFn F m) C hWF hcomp
  let fX : XDom N m → MonoKWYes (liftedMonotoneFn F m) :=
    fun x => ⟨aliceEnc F m x, liftedMonotoneFn_aliceEnc F x⟩
  let fY : YDom N m → MonoKWNo (liftedMonotoneFn F m) :=
    fun y => ⟨bobEnc F m y, liftedMonotoneFn_bobEnc_false hU y⟩
  let fOut : Fin (liftedInputLen F m) → Clause N := fun q =>
    let ci := (getLiftedCoord F m q).1
    F[ci.val]'ci.isLt
  have hrel : ∀ x y q, mKWRel (liftedMonotoneFn F m) (fX x) (fY y) q →
      liftedSearchCNF F m x y (fOut q) := fun x y q hq =>
    mKW_liftedMonotoneFn_to_liftedSearchCNF x y q hq.1 hq.2
  let D := D0.mapRelation fX fY fOut hrel
  have hsz : D.size ≤ 3 * C.size + 1 := by
    have h1 : D.size = D0.size := List.length_map _
    have h2 : D0.size ≤ 3 * C.size + 1 :=
      (monotoneCircuit_to_rectDAG_bounds hpos (liftedMonotoneFn F m) C hWF hcomp).2
    omega
  exact ⟨D, hsz⟩

/-- **GGKS Exponential Monotone Circuit Lower Bound from Resolution Width:**
If `F : CNF N` is unsatisfiable and every general `DAGResProof F` requires width strictly greater
than `3 * d` (`1 ≤ N`, `1 ≤ d ≤ N`, `512 * N ≤ M`), then every well-formed `MonotoneCircuit`
computing `liftedMonotoneFn F (M ^ 5)` satisfies `M ^ d < 4 * (3 * C.size + 1)` and hence
`2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)`. -/
theorem monotoneCircuit_exp_lb_from_res_width {N d M : Nat} {F : CNF N}
    (hN : 1 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hM : 512 * N ≤ M)
    (hU : F.Unsatisfiable)
    (hwidth : ∀ π : DAGResProof F, 3 * d < π.width)
    (C : MonotoneCircuit (liftedInputLen F (M ^ 5))) (hWF : C.WellFormed)
    (hcomp : ∀ u, C.eval u = liftedMonotoneFn F (M ^ 5) u) :
    M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1) := by
  have hm1 : 1 ≤ M ^ 5 := Nat.pow_pos (by omega)
  obtain ⟨D, hDsz⟩ := monotoneCircuit_to_liftedSearch_rectDAG hU hm1 C hWF hcomp
  have hlb := ggks_rectDAG_size_lb_from_res_width hN hd1 hdN hM hwidth D
  have h1 : M ^ d < 4 * (3 * C.size + 1) := by omega
  have h2 : 2 ^ (d * Nat.log 2 M) ≤ M ^ d := by
    have hlog : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (d * Nat.log 2 M) = (2 ^ Nat.log 2 M) ^ d := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ M ^ d := Nat.pow_le_pow_left hlog d
  exact ⟨h1, Nat.lt_of_le_of_lt h2 h1⟩

/-! ## Section 2: Concrete Exponential Monotone Circuit Instantiations (Tseitin, PHP, ABSRW) -/

/-- Upper bound `liftedInputLen (gridTseitinCNF g hg) m ≤ (gridTseitinCNF g hg).length * m ^ 8`
(polynomial in `g` whenever `m = poly(g)`). -/
theorem liftedInputLen_gridTseitin_le (g m : Nat) (hg : 2 ≤ g) (hm : 1 ≤ m) :
    liftedInputLen (gridTseitinCNF g hg) m ≤ (gridTseitinCNF g hg).length * m ^ 8 := by
  apply liftedInputLen_le hm
  intro c hc
  have hw := tseitinCNF_width_le (grid4Graph g hg) (grid4OddCharge g hg) 8 (grid4_maxDeg_le_8 g hg)
  exact Nat.le_trans (clauseWidth_le_cnfWidth hc) hw

/-- **Explicit Lifted Tseitin Monotone Circuit Exponential Lower Bound:**
For every 4D grid parameter `g ≥ 4`, setting `N := (grid4Graph g hg).numE` (`1 ≤ N ≤ 4 * g ^ 4`),
`M := 512 * N`, and `d := (g ^ 3 / 9 - 1) / 3` (`= Ω(N^{3/4})`), the explicit monotone function
`liftedMonotoneFn (gridTseitinCNF g hg) (M ^ 5)` has polynomial input length
`≤ (gridTseitinCNF g hg).length * (M ^ 5) ^ 8` and requires monotone circuit size satisfying
`M ^ d < 4 * (3 * C.size + 1)` and `2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)`. -/
theorem liftedTseitin_monotoneCircuit_exp_lb (g : Nat) (hg : 4 ≤ g) :
    let hg2 : 2 ≤ g := by omega
    let N := (grid4Graph g hg2).numE
    let M := 512 * N
    let d := (g ^ 3 / 9 - 1) / 3
    liftedInputLen (gridTseitinCNF g hg2) (M ^ 5) ≤ (gridTseitinCNF g hg2).length * (M ^ 5) ^ 8 ∧
    ∀ (C : MonotoneCircuit (liftedInputLen (gridTseitinCNF g hg2) (M ^ 5))),
      C.WellFormed →
      (∀ u, C.eval u = liftedMonotoneFn (gridTseitinCNF g hg2) (M ^ 5) u) →
      M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1) := by
  intro hg2 N M d
  have hg3 : 64 ≤ g ^ 3 := by
    have h1 : 4 ^ 3 ≤ g ^ 3 := Nat.pow_le_pow_left hg 3
    exact Nat.le_trans (by decide) h1
  have hN1 : 1 ≤ N := by
    dsimp only [N, grid4Graph, grid4NumE]
    have h1 : 1 ≤ g - 1 := by omega
    have h2 : 1 ≤ g := by omega
    exact Nat.mul_pos (by decide) (Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h1)))
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hdN : d ≤ N := by
    have hg3_le : g ^ 3 ≤ N := by
      dsimp only [N, grid4Graph, grid4NumE]
      have h1 : 1 ≤ g - 1 := by omega
      have h2 : g ^ 3 = g * (g * g) := by simp only [Nat.pow_succ, Nat.pow_zero]; ring
      have h3 : g * (g * g) ≤ g * (g * (g * (g - 1))) := by
        have ha : g ≤ g * (g - 1) := Nat.le_mul_of_pos_right g h1
        exact Nat.mul_le_mul_left g (Nat.mul_le_mul_left g ha)
      have h4 : g * (g * (g * (g - 1))) ≤ 4 * (g * (g * (g * (g - 1)))) :=
        Nat.le_mul_of_pos_left _ (by decide)
      omega
    dsimp only [d]; omega
  have hM1 : 1 ≤ M ^ 5 := Nat.pow_pos (by dsimp only [M]; omega)
  refine ⟨liftedInputLen_gridTseitin_le g (M ^ 5) hg2 hM1, fun C hWF hcomp => ?_⟩
  exact monotoneCircuit_exp_lb_from_res_width hN1 hd1 hdN (Nat.le_refl M)
    (gridTseitin_unsat g hg2).1
    (fun π => by
      have hw := gridTseitin_dag_width_lower_bound g hg2 π
      dsimp only [d]; omega)
    C hWF hcomp

private theorem phpTotalityClause_width (n : Nat) (i : Fin (n + 1)) :
    clauseWidth (phpTotalityClause n i) = n := by
  have hnd : (phpTotalityClause n i).Nodup := by
    dsimp only [phpTotalityClause]
    exact (List.nodup_finRange n).map fun j₁ j₂ heq => by
      have hv : phpVar n i j₁ = phpVar n i j₂ := congrArg Lit.var heq
      exact (phpVar_inj hv).2
  have hperm : (dedupLits (phpTotalityClause n i)).Perm (phpTotalityClause n i) :=
    (List.perm_ext_iff_of_nodup (nodup_dedupLits _) hnd).mpr fun lt => mem_dedupLits
  dsimp only [clauseWidth]
  rw [hperm.length_eq]
  simp [phpTotalityClause]

/-- **Choice-Free `DAGRes` Width Lower Bound for `phpCNF n`:**
Every general `DAGResProof` of the pigeonhole CNF `phpCNF n` has clause width at least `n`.
(Under the all-false assignment, every injectivity clause is true, so any refutation must import
some totality clause `phpTotalityClause n i` of exact width `n`.) -/
theorem phpCNF_dag_width_lower_bound (n : Nat) (π : DAGResProof (phpCNF n)) :
    n ≤ π.width := by
  let z0 : Assignment ((n + 1) * n) := fun _ => false
  have hfind : ∀ (steps : List (DAGResStep ((n + 1) * n))) (prev : List (Clause ((n + 1) * n))),
      dagStepsValid (phpCNF n) prev steps = true →
      (∀ c ∈ prev, c.eval z0 = true) →
      (∃ s ∈ steps, s.clause.eval z0 = false) →
      ∃ s ∈ steps, ∃ i : Fin (n + 1), s.clause = phpTotalityClause n i := by
    intro steps
    induction steps with
    | nil => intro _ _ _ ⟨_, hs, _⟩; cases hs
    | cons s ss ih =>
        intro prev hval hprev hbad
        simp only [dagStepsValid, Bool.and_eq_true] at hval
        by_cases hsF : s.clause.eval z0 = false
        · cases s with
          | axiomClause c =>
              have hc : c ∈ phpCNF n := of_decide_eq_true hval.1
              dsimp only [phpCNF] at hc
              rcases List.mem_append.mp hc with htot | hinj
              · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
                exact ⟨.axiomClause (phpTotalityClause n i), List.mem_cons_self, i, rfl⟩
              · exfalso
                obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
                obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h1
                obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
                have htrue : (phpInjectivityClause n i₁ i₂ j).eval z0 = true := by
                  simp [phpInjectivityClause, Clause.eval, Lit.eval, z0]
                dsimp only [DAGResStep.clause] at hsF
                rw [htrue] at hsF; cases hsF
          | weaken idx c =>
              exfalso
              dsimp only [DAGResStep.isValid] at hval
              cases hg : prev[idx]? with
              | none => rw [hg] at hval; cases hval.1
              | some c₀ =>
                  rw [hg] at hval
                  have hc₀_true : c₀.eval z0 = true := hprev c₀ (List.mem_of_getElem? hg)
                  obtain ⟨lt, hlt0, hlt_true⟩ := (Clause.eval_eq_true_iff c₀ z0).mp hc₀_true
                  have hltc : lt ∈ c := of_decide_eq_true (List.all_eq_true.mp hval.1 lt hlt0)
                  have hc_true : c.eval z0 = true :=
                    (Clause.eval_eq_true_iff c z0).mpr ⟨lt, hltc, hlt_true⟩
                  dsimp only [DAGResStep.clause] at hsF
                  rw [hc_true] at hsF; cases hsF
          | resolve v iL iR c =>
              exfalso
              dsimp only [DAGResStep.isValid] at hval
              cases hL : prev[iL]? with
              | none => rw [hL] at hval; cases hval.1
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hval; cases hval.1
                  | some cR =>
                      rw [hL, hR] at hval
                      have hLtrue : cL.eval z0 = true := hprev cL (List.mem_of_getElem? hL)
                      obtain ⟨lt, hltL, hlt_true⟩ := (Clause.eval_eq_true_iff cL z0).mp hLtrue
                      have hnot_pos : lt ≠ ⟨v, true⟩ := by
                        intro heq; subst heq; simp [Lit.eval, z0] at hlt_true
                      have hsubL : ∀ x ∈ cL, x = ⟨v, true⟩ ∨ x ∈ c := by
                        have hv := hval.1
                        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                          decide_eq_true_eq] at hv
                        exact hv.1.2
                      rcases hsubL lt hltL with heq | hltc
                      · exact hnot_pos heq
                      · have hc_true : c.eval z0 = true :=
                          (Clause.eval_eq_true_iff c z0).mpr ⟨lt, hltc, hlt_true⟩
                        dsimp only [DAGResStep.clause] at hsF
                        rw [hc_true] at hsF; cases hsF
        · have hsT : s.clause.eval z0 = true := by
            cases h : s.clause.eval z0 with
            | true => rfl
            | false => exact False.elim (hsF h)
          have hbad_ss : ∃ s' ∈ ss, s'.clause.eval z0 = false := by
            obtain ⟨s', hs', hs'f⟩ := hbad
            rcases List.mem_cons.mp hs' with rfl | hrest
            · exact False.elim (hsF hs'f)
            · exact ⟨s', hrest, hs'f⟩
          have hprev' : ∀ c ∈ prev ++ [s.clause], c.eval z0 = true := by
            intro c hc
            rcases List.mem_append.mp hc with h1 | h2
            · exact hprev c h1
            · obtain rfl := List.mem_singleton.mp h2; exact hsT
          obtain ⟨s', hs', i, heq⟩ := ih (prev ++ [s.clause]) hval.2 hprev' hbad_ss
          exact ⟨s', List.mem_cons_of_mem s hs', i, heq⟩
  have hlast_bad : ∃ s ∈ π.steps, s.clause.eval z0 = false :=
    ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, by rw [π.last_nil]; rfl⟩
  obtain ⟨s, hs_mem, i, hs_eq⟩ := hfind π.steps [] π.valid (fun _ h => by cases h) hlast_bad
  have hw := clauseWidth_le_dagStepsWidth hs_mem
  rw [hs_eq, phpTotalityClause_width] at hw
  exact hw

/-- **Explicit Lifted `PHP_n` Rectangle-DAG & Monotone Circuit Lower Bound:**
For every `n ≥ 4`, setting `N := (n + 1) * n` and `M := 512 * N`:
1. Every `RectDAG` solving `liftedSearchCNF (phpCNF n) (M ^ 5)` has `M ^ ((n - 1) / 3) < 4 * D.size`;
2. Every well-formed `MonotoneCircuit` computing `liftedMonotoneFn (phpCNF n) (M ^ 5)` has
   `M ^ ((n - 1) / 3) < 4 * (3 * C.size + 1)`. -/
theorem liftedPHP_rectDAG_and_monotoneCircuit_exp_lb (n : Nat) (hn : 4 ≤ n) :
    let N := (n + 1) * n
    let M := 512 * N
    let d := (n - 1) / 3
    (∀ D : RectDAG (XDom N (M ^ 5)) (YDom N (M ^ 5)) (Clause N) (liftedSearchCNF (phpCNF n) (M ^ 5)),
      M ^ d < 4 * D.size) ∧
    (∀ C : MonotoneCircuit (liftedInputLen (phpCNF n) (M ^ 5)),
      C.WellFormed →
      (∀ u, C.eval u = liftedMonotoneFn (phpCNF n) (M ^ 5) u) →
      M ^ d < 4 * (3 * C.size + 1)) := by
  intro N M d
  have hN1 : 1 ≤ N := Nat.mul_pos (by omega) (by omega)
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hdN : d ≤ N := by
    have hnN : n ≤ N := Nat.le_mul_of_pos_left n (by omega)
    dsimp only [d]; omega
  have hw : ∀ π : DAGResProof (phpCNF n), 3 * d < π.width := fun π => by
    have h := phpCNF_dag_width_lower_bound n π
    dsimp only [d]; omega
  refine ⟨fun D => ggks_rectDAG_size_lb_from_res_width hN1 hd1 hdN (Nat.le_refl M) hw D,
    fun C hWF hcomp =>
      (monotoneCircuit_exp_lb_from_res_width hN1 hd1 hdN (Nat.le_refl M) (phpCNF_unsat n)
        hw C hWF hcomp).1⟩

private theorem allAssignList_length : ∀ n : Nat, (allAssignList n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      dsimp only [allAssignList]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
        List.length_map, allAssignList_length n, Nat.pow_succ]
      omega

private theorem allAssignList_nodup : ∀ n : Nat, (allAssignList n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
      dsimp only [allAssignList]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.nodup_append]
      have hinj : ∀ b : Bool,
          Function.Injective (fun (f : Assignment n) => (Fin.cases b f : Assignment (n + 1))) := by
        intro b f₁ f₂ heq
        funext i
        have := congrFun heq i.succ
        simpa using this
      refine ⟨(allAssignList_nodup n).map (hinj false),
        (allAssignList_nodup n).map (hinj true), fun f hf g hg heq => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
      have h0 := congrFun heq 0
      simp only [Fin.cases_zero] at h0
      cases h0

/-- Existence of an unsatisfiable target `b : Fin (2 * n) → Bool` outside the image of
`f2MatVec (explicitExpanderMat n)` for every `1 ≤ n` (pure cardinality counting `2 ^ n < 2 ^ (2 * n)`). -/
theorem exists_unsat_absrw_target (n : Nat) (hn : 1 ≤ n) :
    ∃ b : Fin (2 * n) → Bool,
      (∀ x : Fin n → Bool, f2MatVec (explicitExpanderMat n) x ≠ b) ∧
      (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable := by
  let A := explicitExpanderMat n
  let img := (allAssignList n).map (f2MatVec A)
  have hnot_all : ¬ (∀ b ∈ allAssignList (2 * n), b ∈ img) := by
    intro hall
    have hle := list_nodup_len_le_of_sub (allAssignList (2 * n)) img
      (allAssignList_nodup (2 * n)) hall
    rw [allAssignList_length, List.length_map, allAssignList_length] at hle
    have hlt : 2 ^ n < 2 ^ (2 * n) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hex_b : ∃ b : Fin (2 * n) → Bool, ∀ x : Fin n → Bool, f2MatVec A x ≠ b := by
    cases hf : (allAssignList (2 * n)).find? (fun b => decide (b ∉ img)) with
    | none =>
        exfalso
        apply hnot_all
        intro b hb
        have hnf := List.find?_eq_none.mp hf b hb
        by_contra hnot
        have : decide (b ∉ img) = true := decide_eq_true hnot
        exact hnf this
    | some b =>
        refine ⟨b, fun x hx => ?_⟩
        have hbnot : b ∉ img :=
          of_decide_eq_true (List.find?_some (p := fun b => decide (b ∉ img)) hf)
        exact hbnot (List.mem_map.mpr ⟨x, mem_allAssignList x, hx⟩)
  obtain ⟨b, hb⟩ := hex_b
  refine ⟨b, hb, fun a => ?_⟩
  cases hev : (f2LinearSystemCNF A b).eval a with
  | false => rfl
  | true =>
      exfalso
      apply hb a
      funext i
      have hsat := (CNF.eval_eq_true_iff _ a).mp hev
      have hrow_sat : (parityClausesAux (rowSupport A i) (b i)).eval a = true := by
        rw [CNF.eval_eq_true_iff]
        intro cl hcl
        exact hsat cl (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hcl⟩)
      rw [parityClausesAux_eval] at hrow_sat
      have hdot : xorList a (rowSupport A i) = f2Dot (A i) a := by
        have hgo : ∀ l : List (Fin n),
            xorList a (l.filter fun j => A i j) =
              l.foldl (fun acc j => xor acc (A i j && a j)) false := by
          intro l
          suffices hgen : ∀ (l : List (Fin n)) (init : Bool),
              xor init (xorList a (l.filter fun j => A i j)) =
                l.foldl (fun acc j => xor acc (A i j && a j)) init by
            simpa using hgen l false
          intro l
          induction l with
          | nil => intro init; simp [xorList]
          | cons j js ih =>
              intro init
              simp only [List.filter_cons, List.foldl_cons]
              cases hA : A i j with
              | false =>
                  simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
                  exact ih init
              | true =>
                  simp only [Bool.true_and, ↓reduceIte, xorList]
                  rw [← ih (xor init (a j))]
                  cases init <;> cases a j <;> cases xorList a (js.filter fun j => A i j) <;> rfl
        exact hgo (List.finRange n)
      rw [hdot] at hrow_sat
      exact eq_of_beq hrow_sat

/-- **Explicit Lifted ABSRW Expander `2 ^ Ω(n log n)` Monotone Circuit Lower Bound:**
For every `n ≥ 1208` and every target `b : Fin (2 * n) → Bool` outside the image of
`f2MatVec (explicitExpanderMat n)` (guaranteed to exist by `exists_unsat_absrw_target`), setting
`M := 512 * n` and `d := (2 * ((n / 604) / 2 + 1) - 1) / 3` (`= Ω(n)`):
1. `liftedMonotoneFn (f2LinearSystemCNF (explicitExpanderMat n) b) (M ^ 5)` has polynomial input
   length `≤ (f2LinearSystemCNF (explicitExpanderMat n) b).length * (M ^ 5) ^ 8`;
2. Every well-formed `MonotoneCircuit` computing it satisfies `M ^ d < 4 * (3 * C.size + 1)` and
   `2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)`. -/
theorem liftedABSRWExpander_monotoneCircuit_exp_lb (n : Nat) (hn : 1208 ≤ n)
    (b : Fin (2 * n) → Bool) (hU : (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable) :
    let F := f2LinearSystemCNF (explicitExpanderMat n) b
    let M := 512 * n
    let d := (2 * ((n / 604) / 2 + 1) - 1) / 3
    liftedInputLen F (M ^ 5) ≤ F.length * (M ^ 5) ^ 8 ∧
    ∀ C : MonotoneCircuit (liftedInputLen F (M ^ 5)),
      C.WellFormed →
      (∀ u, C.eval u = liftedMonotoneFn F (M ^ 5) u) →
      M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1) := by
  intro F M d
  have hn8 : 8 ≤ n := by omega
  have hr2 : 2 ≤ n / 604 := by omega
  have hN1 : 1 ≤ n := by omega
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hdN : d ≤ n := by dsimp only [d]; omega
  have hM1 : 1 ≤ M ^ 5 := Nat.pow_pos (by dsimp only [M]; omega)
  have hwt := explicitExpanderMat_rowWeight_le_8 n hn8
  have hexp := explicitExpanderMat_boundary_expander n hn8
  have hlen_le : liftedInputLen F (M ^ 5) ≤ F.length * (M ^ 5) ^ 8 := by
    apply liftedInputLen_le hM1
    intro c hc
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    have hcw : clauseWidth c ≤ c.length := clauseWidth_le_length c
    have hp : c.length ≤ (rowSupport (explicitExpanderMat n) i).length :=
      parityClausesAux_len_le _ _ c hci
    exact Nat.le_trans hcw (Nat.le_trans hp (hwt i))
  have hwidth : ∀ π : DAGResProof F, 3 * d < π.width := fun π => by
    have hw := (absrw_f2LinearSystem_dagRes_exp_lower_bound (explicitExpanderMat n) b
      hwt hexp (by omega) hr2).1 π
    dsimp only [d]; omega
  exact ⟨hlen_le, fun C hWF hcomp =>
    monotoneCircuit_exp_lb_from_res_width hN1 hd1 hdN (Nat.le_refl M) hU hwidth C hWF hcomp⟩

/-! ## Section 3: Cutting Planes & Monotone-Real-Circuit Lower Bounds from Resolution Width -/

/-- Reindex a literal from `Fin N` to `Fin (N * 1)`. -/
def litToUnitBlock {N : Nat} (lt : Lit N) : Lit (N * 1) :=
  ⟨⟨lt.var.val, by omega⟩, lt.sign⟩

/-- Reindex a literal from `Fin (N * 1)` back to `Fin N`. -/
def litFromUnitBlock {N : Nat} (lt : Lit (N * 1)) : Lit N :=
  ⟨⟨lt.var.val, by omega⟩, lt.sign⟩

/-- Cast a CNF `F : CNF N` to `CNF (N * 1)` so `blockLiftCNF` specializes to single-variable blocks
(`ℓ = 1`). -/
def cnfToUnitBlock {N : Nat} (F : CNF N) : CNF (N * 1) :=
  F.map fun c => c.map litToUnitBlock

/-- The `k`-bit single-variable-block lifted CNF `unitBlockLiftCNF F k` (`ℓ = 1`) for Cutting
Planes width-to-size lifting. -/
def unitBlockLiftCNF {N : Nat} (F : CNF N) (k : Nat) : CNF (liftVarCount N 1 k) :=
  blockLiftCNF (by decide : 0 < 1) (cnfToUnitBlock F) k

private theorem litFromToUnitBlock {N : Nat} (lt : Lit N) :
    litFromUnitBlock (litToUnitBlock lt) = lt := by
  cases lt; rfl

private theorem litToFromUnitBlock {N : Nat} (lt : Lit (N * 1)) :
    litToUnitBlock (litFromUnitBlock lt) = lt := by
  cases lt; rfl

private def stepFromUnitBlock {N : Nat} : DAGResStep (N * 1) → DAGResStep N
  | .axiomClause c => .axiomClause (c.map litFromUnitBlock)
  | .weaken idx c => .weaken idx (c.map litFromUnitBlock)
  | .resolve v iL iR c => .resolve ⟨v.val, by omega⟩ iL iR (c.map litFromUnitBlock)

private theorem stepFromUnitBlock_clause {N : Nat} (s : DAGResStep (N * 1)) :
    (stepFromUnitBlock s).clause = s.clause.map litFromUnitBlock := by
  cases s <;> rfl

private theorem dagResProof_fromUnitBlock {N : Nat} {F : CNF N}
    (π : DAGResProof (cnfToUnitBlock F)) :
    ∃ π' : DAGResProof F,
      π'.steps = π.steps.map stepFromUnitBlock := by
  have hvalid : ∀ (steps : List (DAGResStep (N * 1))) (prev : List (Clause (N * 1))),
      dagStepsValid (cnfToUnitBlock F) prev steps = true →
      dagStepsValid F (prev.map fun c => c.map litFromUnitBlock)
        (steps.map stepFromUnitBlock) = true := by
    intro steps
    induction steps with
    | nil => intro _ _; rfl
    | cons s ss ih =>
        intro prev hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · cases s with
          | axiomClause c =>
              dsimp only [stepFromUnitBlock, DAGResStep.isValid] at hv ⊢
              have hc : c ∈ cnfToUnitBlock F := of_decide_eq_true hv.1
              obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
              have heq : (c₀.map litToUnitBlock).map litFromUnitBlock = c₀ := by
                rw [List.map_map]
                have hf : (@litFromUnitBlock N) ∘ (@litToUnitBlock N) = id :=
                  funext litFromToUnitBlock
                rw [hf, List.map_id]
              rw [heq]; exact decide_eq_true hc₀
          | weaken idx c =>
              dsimp only [stepFromUnitBlock, DAGResStep.isValid] at hv ⊢
              rw [List.getElem?_map]
              cases hg : prev[idx]? with
              | none => rw [hg] at hv; cases hv.1
              | some c₀ =>
                  rw [hg] at hv
                  dsimp only [Option.map]
                  rw [List.all_eq_true]
                  intro lt hlt
                  obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
                  have hmem : lt₀ ∈ c := of_decide_eq_true (List.all_eq_true.mp hv.1 lt₀ hlt₀)
                  exact decide_eq_true (List.mem_map.mpr ⟨lt₀, hmem, rfl⟩)
          | resolve v iL iR c =>
              dsimp only [stepFromUnitBlock, DAGResStep.isValid] at hv ⊢
              rw [List.getElem?_map, List.getElem?_map]
              cases hL : prev[iL]? with
              | none => rw [hL] at hv; cases hv.1
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hv; cases hv.1
                  | some cR =>
                      rw [hL, hR] at hv
                      dsimp only [Option.map]
                      have hv1 := hv.1
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hv1 ⊢
                      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                      · exact List.mem_map.mpr ⟨⟨v, true⟩, hv1.1.1.1, rfl⟩
                      · exact List.mem_map.mpr ⟨⟨v, false⟩, hv1.1.1.2, rfl⟩
                      · intro lt hlt
                        obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
                        rcases hv1.1.2 lt₀ hlt₀ with rfl | hmc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_map.mpr ⟨lt₀, hmc, rfl⟩)
                      · intro lt hlt
                        obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
                        rcases hv1.2 lt₀ hlt₀ with rfl | hmc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_map.mpr ⟨lt₀, hmc, rfl⟩)
        · have hrec := ih (prev ++ [s.clause]) hv.2
          simpa [List.map_append, stepFromUnitBlock_clause] using hrec
  have hne : π.steps.map stepFromUnitBlock ≠ [] := by
    intro h; exact π.nonempty (List.map_eq_nil_iff.mp h)
  refine ⟨{
    steps := π.steps.map stepFromUnitBlock
    valid := by simpa using hvalid π.steps [] π.valid
    nonempty := hne
    last_nil := by
      rw [List.getLast_map hne, stepFromUnitBlock_clause, π.last_nil]; rfl }, rfl⟩

/-- For single-variable blocks (`ℓ = 1`), the literal width of any clause is at most twice its
block-width: `clauseWidth (c.map litFromUnitBlock) ≤ 2 * clauseBlockWidth h1 c`. -/
theorem clauseWidth_le_two_mul_blockWidth_one {N : Nat} (c : Clause (N * 1)) :
    let h1 : 0 < 1 := by decide
    clauseWidth (c.map litFromUnitBlock) ≤ 2 * clauseBlockWidth h1 c := by
  intro h1
  let B := clauseBlocks h1 c
  let cands : List (Lit N) := B.flatMap fun i => [⟨i, false⟩, ⟨i, true⟩]
  have hsub : ∀ lt ∈ dedupLits (c.map litFromUnitBlock), lt ∈ cands := by
    intro lt hlt
    have hm := mem_dedupLits.mp hlt
    obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hm
    have hblk : blockOf h1 lt₀.var ∈ B :=
      (mem_clauseBlocks_iff h1).mpr ⟨lt₀, hlt₀, rfl⟩
    have hvar_eq : blockOf h1 lt₀.var = (litFromUnitBlock lt₀).var := by
      apply Fin.ext; dsimp only [blockOf, litFromUnitBlock]; simp
    refine List.mem_flatMap.mpr ⟨blockOf h1 lt₀.var, hblk, ?_⟩
    rw [hvar_eq]
    cases lt₀.sign <;> simp [litFromUnitBlock]
  have hlen : cands.length = 2 * B.length := by
    dsimp only [cands]
    clear hsub
    induction B with
    | nil => simp
    | cons i is ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
  have hle := list_nodup_len_le_of_sub (dedupLits (c.map litFromUnitBlock)) cands
    (nodup_dedupLits _) hsub
  rw [hlen] at hle
  exact hle

/-- **GGKS / GKMP Cutting Planes & Monotone-Real-Circuit Size Lower Bound from Resolution Width:**
For any CNF `F : CNF N` and parameter `d` with `400 * d + 100 < N`, set
`k := 10 * (Nat.log2 (N + 16) + 20)`. If every general `DAGResProof F` has width strictly greater
than `6 * (400 * d + 100)`, then:
1. Every Cutting Planes refutation `ρ : CPProof (unitBlockLiftCNF F k)` has size `2 ^ (d * k) < ρ.size`
   (and extracts both a `TriangleDAG` via `cpProof_to_triangleDAG` and a `MonotoneRealCircuit` UNSAT
   certificate via `cp_extracts_monotone_real_unsat_certificate`);
2. Every degree-`≤ 1` `MultiSimplexDAG` refuting `unitBlockLiftCNF F k` has size `2 ^ (d * k) < D.size`. -/
theorem ggks_cp_size_lb_from_res_width {N d : Nat} {F : CNF N}
    (hN : 400 * d + 100 < N)
    (hwidth : ∀ π : DAGResProof F, 6 * (400 * d + 100) < π.width) :
    let k := 10 * (Nat.log2 (N + 16) + 20)
    (∀ ρ : CPProof (unitBlockLiftCNF F k), 2 ^ (d * k) < ρ.size) ∧
    (∀ D : MultiSimplexDAG N 1 (2 ^ k) (Clause (N * 1))
        (fun x y c => c ∈ cnfToUnitBlock F ∧ c.eval (indBlockAssign (by decide : 0 < 1) x y) = false),
      (∀ nd ∈ D.nodes, nd.simplex.constraints.length ≤ 1) → 2 ^ (d * k) < D.size) ∧
    (∀ ρ : CPProof (unitBlockLiftCNF F k),
      ∃ C : MonotoneRealCircuit (unitBlockLiftCNF F k).length,
        C.size ≤ ρ.size + 3 * (unitBlockLiftCNF F k).length + 2 ∧
        IsRealUnsatCertificate (unitBlockLiftCNF F k) C) := by
  intro k
  have hcond := gkmp_k_lifting_conditions N d (by omega)
  have hk150 : 150 ≤ k := hcond.1
  have hk_err : 2 * (k + 1) * N * 1 + 2 * d * k + 10 ≤ 2 ^ (k / 2) := by
    simpa [Nat.mul_one] using hcond.2.1
  have hcap : N * 1 * 2 ^ (k / 2) < (2 ^ (k / 5)) ^ 4 := by
    simpa [Nat.mul_one] using hcond.2.2
  have hsimplex_lb : ∀ D : MultiSimplexDAG N 1 (2 ^ k) (Clause (N * 1))
        (fun x y c => c ∈ cnfToUnitBlock F ∧ c.eval (indBlockAssign (by decide : 0 < 1) x y) = false),
      (∀ nd ∈ D.nodes, nd.simplex.constraints.length ≤ 1) → 2 ^ (d * k) < D.size := by
    intro D hdeg
    by_contra hle
    have hsz : D.nodes.length - 1 ≤ 2 ^ (d * k) := by dsimp only [MultiSimplexDAG.size] at hle; omega
    obtain ⟨π1, hbw1⟩ := simplexDAG_blockWidth_lifting hk150 hN (Nat.le_refl 1) hk_err hcap D hdeg hsz
    obtain ⟨π, hsteps⟩ := dagResProof_fromUnitBlock π1
    have hπw : π.width ≤ 6 * (400 * d + 100) := by
      apply dagStepsWidth_le_of_all
      intro s hs
      rw [hsteps] at hs
      obtain ⟨s1, hs1, rfl⟩ := List.mem_map.mp hs
      rw [stepFromUnitBlock_clause]
      have h1 := clauseWidth_le_two_mul_blockWidth_one s1.clause
      have h2 := hbw1 s1 hs1
      omega
    have hgt := hwidth π
    omega
  refine ⟨fun ρ => ?_, hsimplex_lb,
    fun ρ => cp_extracts_monotone_real_unsat_certificate (unitBlockLiftCNF F k) ρ⟩
  by_contra hle
  have hsz : ρ.size ≤ 2 ^ (d * k) := by omega
  obtain ⟨π1, hbw1⟩ := cp_blockWidth_lifting hk150 hN (Nat.le_refl 1) hk_err hcap ρ hsz
  obtain ⟨π, hsteps⟩ := dagResProof_fromUnitBlock π1
  have hπw : π.width ≤ 6 * (400 * d + 100) := by
    apply dagStepsWidth_le_of_all
    intro s hs
    rw [hsteps] at hs
    obtain ⟨s1, hs1, rfl⟩ := List.mem_map.mp hs
    rw [stepFromUnitBlock_clause]
    have h1 := clauseWidth_le_two_mul_blockWidth_one s1.clause
    have h2 := hbw1 s1 hs1
    omega
  have hgt := hwidth π
  omega

/-- **Explicit Lifted Tseitin Cutting Planes Exponential Lower Bound:**
For every 4D grid parameter `g ≥ 31`, setting `N := (grid4Graph g hg).numE`,
`d := (g ^ 3 / 9 - 601) / 2400` (`≥ 1`), and `k := 10 * (Nat.log2 (N + 16) + 20)`, every Cutting
Planes refutation of `unitBlockLiftCNF (gridTseitinCNF g hg) k` has size `> 2 ^ (d * k)`. -/
theorem liftedTseitin_cp_exp_lb (g : Nat) (hg : 31 ≤ g) :
    let hg2 : 2 ≤ g := by omega
    let N := (grid4Graph g hg2).numE
    let d := (g ^ 3 / 9 - 601) / 2400
    let k := 10 * (Nat.log2 (N + 16) + 20)
    1 ≤ d ∧ ∀ ρ : CPProof (unitBlockLiftCNF (gridTseitinCNF g hg2) k), 2 ^ (d * k) < ρ.size := by
  intro hg2 N d k
  have hg3 : 29791 ≤ g ^ 3 := by
    have h1 : 31 ^ 3 ≤ g ^ 3 := Nat.pow_le_pow_left hg 3
    exact Nat.le_trans (by decide) h1
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hN : 400 * d + 100 < N := by
    have hg3_le : g ^ 3 ≤ N := by
      dsimp only [N, grid4Graph, grid4NumE]
      have h1 : 1 ≤ g - 1 := by omega
      have h2 : g ^ 3 = g * (g * g) := by simp only [Nat.pow_succ, Nat.pow_zero]; ring
      have h3 : g * (g * g) ≤ g * (g * (g * (g - 1))) := by
        have ha : g ≤ g * (g - 1) := Nat.le_mul_of_pos_right g h1
        exact Nat.mul_le_mul_left g (Nat.mul_le_mul_left g ha)
      have h4 : g * (g * (g * (g - 1))) ≤ 4 * (g * (g * (g * (g - 1)))) :=
        Nat.le_mul_of_pos_left _ (by decide)
      omega
    dsimp only [d]; omega
  have hwidth : ∀ π : DAGResProof (gridTseitinCNF g hg2), 6 * (400 * d + 100) < π.width := by
    intro π
    have hw := gridTseitin_dag_width_lower_bound g hg2 π
    dsimp only [d]; omega
  exact ⟨hd1, (ggks_cp_size_lb_from_res_width hN hwidth).1⟩

/-- **Explicit Lifted `PHP_n` Cutting Planes Exponential Lower Bound:**
For every `n ≥ 3001`, setting `N := (n + 1) * n`, `d := (n - 601) / 2400` (`≥ 1`), and
`k := 10 * (Nat.log2 (N + 16) + 20)`, every Cutting Planes refutation of
`unitBlockLiftCNF (phpCNF n) k` has size `> 2 ^ (d * k)`. -/
theorem liftedPHP_cp_exp_lb (n : Nat) (hn : 3001 ≤ n) :
    let N := (n + 1) * n
    let d := (n - 601) / 2400
    let k := 10 * (Nat.log2 (N + 16) + 20)
    1 ≤ d ∧ ∀ ρ : CPProof (unitBlockLiftCNF (phpCNF n) k), 2 ^ (d * k) < ρ.size := by
  intro N d k
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hN : 400 * d + 100 < N := by
    have hnN : n ≤ N := Nat.le_mul_of_pos_left n (by omega)
    dsimp only [d]; omega
  have hwidth : ∀ π : DAGResProof (phpCNF n), 6 * (400 * d + 100) < π.width := fun π => by
    have hw := phpCNF_dag_width_lower_bound n π
    dsimp only [d]; omega
  exact ⟨hd1, (ggks_cp_size_lb_from_res_width hN hwidth).1⟩

end PNP.MonotoneCircuitFromResolutionLB
