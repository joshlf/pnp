/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20SSRTMyhillNerodeTheorem

/-!
# Myhill-Nerode Characterization Atlas, Concrete SSRT Witnesses, and Negative Controls (Praveen 2020)

Packages the flagship `Theorem 9` biconditional together with concrete kernel-checked examples,
boundary witnesses, and non-redundancy negative controls for:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. **Flagship Theorem Summary (`Theorem 9`):**
   - `theorem9_atlas` restating the Myhill-Nerode characterization of deterministic copyless SSRTs
     over finite alphabets and an infinite data domain, plus `ssrt_char_and_ifl_bound`.
2. **Concrete `Example 2` SSRT on `D = Nat` (`ex2_ssrt`, `ex2_transduction`):**
   - Identity transduction when the first and last data values coincide and reversal otherwise,
     implemented by a 3-state, 1-register, 2-variable copyless SSRT (`ex2_ssrt_implements`),
     with certified Myhill-Nerode invariants (`ex2_myhill_nerode`).
3. **Concrete `Lemma 30` `K = 1` Boundary Witness (`k1_reduced_tree`):**
   - Exact output of `extendDTree -> shortenDTree -> trimDTree` at `K = 1, B = 1`, certified
     `IsReducedDTree` with `(dtreeActiveNodes k1_reduced_tree).length = 2 = 2 * 1` and
     `reachesRoot k1_reduced_tree.parent 1 v = true` for all active nodes `v`.
4. **Non-Redundancy Negative Controls and Structural Guards:**
   - Four concrete transductions on `D = Nat` showing that each of the four `Theorem 9` conditions
     (`PermInvariant`, `WithoutDataPeeking`, `LinearBlowup`, `FiniteIndex (EquivF f)`) is
     non-redundant (`nc1_not_permInvariant_not_ssrt`, `nc2_peeking_not_ssrt_and_lemma40_guard`,
     `nc3_superlinear_not_ssrt`, `nc4_infinite_index_not_ssrt`).
   - Empty-word initial output guard (`nc5_empty_word_output_guard`), empty-suffix output
     separation witness (`nc6_empty_suffix_clause_guard`) certifying why `EquivSSRT` requires
     empty-suffix output agreement alongside the five core configuration clauses, and
     simultaneous-trimming self-reference guard (`nc7_trimUd_simultaneous_guard`) certifying why
     `Definition 28` trimming updates must be computed simultaneously rather than sequentially.
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Flagship Theorem 9 Summary -/

section Theorem9Atlas

/-- Flagship `Theorem 9` (Myhill-Nerode characterization of deterministic copyless SSRTs):
    a data word transduction `f` over finite alphabets `Sigma`, `Gamma` and an infinite data domain
    `D` is implemented by a deterministic copyless SSRT if and only if `f` is permutation-invariant,
    without data peeking, has linear blow-up, and has finite-index prefix congruence `EquivF f`. -/
theorem theorem9_atlas {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [FiniteAlpha Gamma] [DecidableEq Gamma] [DecidableEq D] [Infinite D]
    (f : Transduction Sigma Gamma D) :
    (Exists fun S : SSRT Sigma Gamma => SSRTImplements S f) <->
      (PermInvariant f /\ WithoutDataPeeking f /\ LinearBlowup f /\ FiniteIndex (EquivF f)) :=
  theorem9_ssrt_myhill_nerode f

/-- Forward characterization summary bundling all four `Theorem 9` properties together with the
    uniform register bound `(ifl f u).length <= S.regs.length`. -/
theorem ssrt_char_and_ifl_bound {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f) :
    PermInvariant f /\ WithoutDataPeeking f /\ LinearBlowup f /\ FiniteIndex (EquivF f) /\
      (forall u : Dataword Sigma D, (ifl f u).length <= S.regs.length) :=
  And.intro (ssrt_permInvariant himpl)
    (And.intro (ssrt_withoutDataPeeking himpl)
      (And.intro (ssrt_linearBlowup himpl)
        (And.intro (lemma37_equivF_finiteIndex himpl) (ifl_length_le_regs himpl))))

end Theorem9Atlas

/-! ## Section 2: Concrete Example 2 SSRT on `D = Nat` -/

section Example2SSRT

/-- Tag each element of a data word with its 1-based input position starting from `k`. -/
def idOriginWordAux {Sigma D : Type} : Nat -> Dataword Sigma D -> OriginWord Sigma D
  | _, [] => []
  | k, (s, d) :: rest => (s, d, k) :: idOriginWordAux (k + 1) rest

/-- Identity origin word `[(s_1, d_1, 1), ..., (s_n, d_n, n)]`. -/
def idOriginWord {Sigma D : Type} (w : Dataword Sigma D) : OriginWord Sigma D :=
  idOriginWordAux 1 w

private theorem idOriginWordAux_append_singleton {Sigma D : Type} (s : Sigma) (d : D) :
    forall (u : Dataword Sigma D) (k : Nat),
      idOriginWordAux k (u ++ [(s, d)]) = idOriginWordAux k u ++ [(s, d, k + u.length)]
  | [], k => by simp [idOriginWordAux]
  | (s0, d0) :: rest, k => by
      simp only [List.cons_append, idOriginWordAux, List.length_cons,
        idOriginWordAux_append_singleton s d rest (k + 1)]
      rw [Nat.add_assoc k 1 rest.length, Nat.add_comm 1 rest.length]

private theorem idOriginWord_append_singleton {Sigma D : Type} (u : Dataword Sigma D)
    (s : Sigma) (d : D) :
    idOriginWord (u ++ [(s, d)]) = idOriginWord u ++ [(s, d, u.length + 1)] := by
  unfold idOriginWord
  rw [idOriginWordAux_append_singleton, Nat.add_comm 1 u.length]

private theorem idOriginWordAux_origins {Sigma D : Type} :
    forall (w : Dataword Sigma D) (k : Nat) (g : Sigma) (d : D) (o : Nat),
      LMem (g, d, o) (idOriginWordAux k w) -> k <= o /\ o + 1 <= k + w.length
  | [], _, _, _, _, hm => by cases hm
  | (s0, d0) :: rest, k, g, d, o, hm => by
      simp only [idOriginWordAux, List.length_cons] at hm |-
      rcases List.mem_cons.mp hm with heq | hm'
      . injection heq with _ hp; injection hp with _ ho; rw [ho]
        exact And.intro (Nat.le_refl k) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) k)
      . have ih := idOriginWordAux_origins rest (k + 1) g d o hm'
        refine And.intro (Nat.le_trans (Nat.le_succ k) ih.1) ?_
        rw [Nat.add_assoc k 1 rest.length, Nat.add_comm 1 rest.length] at ih
        exact ih.2

private theorem getLast?_append_singleton {alpha : Type} (xs : List alpha) (a : alpha) :
    (xs ++ [a]).getLast? = some a := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
      cases rest with
      | nil => rfl
      | cons _ _ => simpa [List.cons_append, List.getLast?_cons_cons] using ih

private theorem length_pos_of_ne_nil {alpha : Type} {xs : List alpha} (h : Not (xs = [])) :
    1 <= xs.length := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem getLast?_permWord_eq {Sigma D : Type} (pi : DataPerm D) (w : Dataword Sigma D) :
    (permWord pi w).getLast? = Option.map (fun p => (p.1, pi.toFun p.2)) w.getLast? := by
  induction w with
  | nil => rfl
  | cons sd ws ih =>
      cases ws with
      | nil => rfl
      | cons sd2 ws2 => simpa [permWord, List.getLast?_cons_cons] using ih

/-- `Example 2` output function on `Sigma = Bool`, `Gamma = Bool`, `D = Nat`: identity when first
    and last data values coincide, and reversal otherwise. -/
def ex2Run : Dataword Bool Nat -> OriginWord Bool Nat
  | [] => []
  | (s0, d0) :: rest =>
      if (((s0, d0) :: rest).getLast?.map Prod.snd) == some d0 then
        idOriginWord ((s0, d0) :: rest)
      else
        (idOriginWord ((s0, d0) :: rest)).reverse

/-- Concrete `Example 2` transduction on `Sigma = Gamma = Bool`, `D = Nat`. -/
def ex2_transduction : Transduction Bool Bool Nat where
  run := ex2Run
  origins_valid := fun w g d o hm => by
    have hid : forall (u : Dataword Bool Nat),
        LMem (g, d, o) (idOriginWord u) -> 1 <= o /\ o <= u.length := fun u hmu => by
      have hb := idOriginWordAux_origins u 1 g d o hmu
      refine And.intro hb.1 ?_
      rw [Nat.add_comm 1 u.length] at hb
      exact Nat.le_of_succ_le_succ hb.2
    cases w with
    | nil => cases hm
    | cons p rest =>
        cases p with | mk s0 d0 =>
        simp only [ex2Run] at hm
        cases hcond : ((((s0, d0) :: rest).getLast?.map Prod.snd) == some d0) with
        | true => simp only [hcond, ite_true] at hm; exact hid _ hm
        | false =>
            simp only [hcond, Bool.false_eq_true, ite_false] at hm
            exact hid _ (List.mem_reverse.mp hm)

private def ex2Q0 : Fin 3 := Fin.mk 0 (by decide)
private def ex2QEq : Fin 3 := Fin.mk 1 (by decide)
private def ex2QNe : Fin 3 := Fin.mk 2 (by decide)

private def ex2TransFor (sym : Bool) : List (SSRTTransition Bool Bool (Fin 3) Unit Bool) :=
  let udInit : Bool -> List (OutAtom Bool Unit Bool) := fun _ => [.curr sym]
  let udStep : Bool -> List (OutAtom Bool Unit Bool) :=
    fun x => if x then [.curr sym, .var true] else [.var false, .curr sym]
  [ { src := ex2Q0,  sym := sym, guard := .tt,       dst := ex2QEq, assignRegs := [()], ud := udInit },
    { src := ex2QEq, sym := sym, guard := .eqReg (), dst := ex2QEq, assignRegs := [],   ud := udStep },
    { src := ex2QEq, sym := sym, guard := .neReg (), dst := ex2QNe, assignRegs := [],   ud := udStep },
    { src := ex2QNe, sym := sym, guard := .eqReg (), dst := ex2QEq, assignRegs := [],   ud := udStep },
    { src := ex2QNe, sym := sym, guard := .neReg (), dst := ex2QNe, assignRegs := [],   ud := udStep } ]

private def ex2Transitions : List (SSRTTransition Bool Bool (Fin 3) Unit Bool) :=
  ex2TransFor false ++ ex2TransFor true

private theorem ex2_guard_mutex {D : Type} [DecidableEq D] (d : D) (regVal : Unit -> Option D) :
    Not (evalGuard d regVal (.eqReg ()) = true /\ evalGuard d regVal (.neReg ()) = true) := by
  intro h
  cases hreg : regVal () with
  | none => simp [evalGuard, hreg] at h
  | some v =>
      simp only [evalGuard, hreg, bne] at h
      rw [h.1] at h; cases h.2

private theorem ex2_trans_guards_exclusive :
    forall i j : Fin ex2Transitions.length,
      i.val != j.val ->
      (ex2Transitions[i.val]'i.isLt).src = (ex2Transitions[j.val]'j.isLt).src ->
      (ex2Transitions[i.val]'i.isLt).sym = (ex2Transitions[j.val]'j.isLt).sym ->
      ((ex2Transitions[i.val]'i.isLt).guard = .eqReg () /\
        (ex2Transitions[j.val]'j.isLt).guard = .neReg ()) \/
      ((ex2Transitions[i.val]'i.isLt).guard = .neReg () /\
        (ex2Transitions[j.val]'j.isLt).guard = .eqReg ()) := by
  decide

/-- Concrete 3-state, 1-register, 2-variable deterministic copyless SSRT implementing
    `Example 2` (`ex2_transduction`). -/
def ex2_ssrt : SSRT Bool Bool where
  Q := Fin 3
  R := Unit
  X := Bool
  states := [ex2Q0, ex2QEq, ex2QNe]
  states_nodup := by decide
  mem_states := fun q => by
    cases q with | mk v hv =>
    cases v with
    | zero => exact List.mem_cons_self ..
    | succ v1 =>
        cases v1 with
        | zero => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        | succ v2 =>
            cases v2 with
            | zero => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            | succ v3 =>
                have hge : 3 <= v3 + 3 :=
                  Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le v3)))
                exact absurd hv (Nat.not_lt_of_ge hge)
  regs := [()]
  regs_nodup := by decide
  mem_regs := fun r => by cases r; exact List.mem_cons_self ..
  vars := [false, true]
  vars_nodup := by decide
  mem_vars := fun x => by cases x <;> simp [LMem]
  q0 := ex2Q0
  q0_mem := List.mem_cons_self ..
  output := fun q =>
    if q = ex2Q0 then some []
    else if q = ex2QEq then some [.var false]
    else some [.var true]
  init_output_vars_only := fun atoms ho a hm => by
    simp only [ex2Q0, ite_true, Option.some.injEq] at ho
    rw [<- ho] at hm; cases hm
  output_copyless := fun q atoms x ho => by
    cases q with | mk v hv =>
    cases v with
    | zero =>
        simp only [ex2Q0, ite_true, Option.some.injEq] at ho; rw [<- ho]; exact Nat.zero_le 1
    | succ v1 =>
        cases v1 with
        | zero =>
            simp only [ex2Q0, ex2QEq, Fin.mk.injEq, Nat.succ_ne_zero, ite_false, ite_true,
              Option.some.injEq] at ho
            rw [<- ho]; cases x <;> decide
        | succ v2 =>
            have hne0 : Not (Fin.mk (v2 + 2) hv = ex2Q0) := fun h => by
              have hv0 := congrArg Fin.val h; cases hv0
            have hne1 : Not (Fin.mk (v2 + 2) hv = ex2QEq) := fun h => by
              have hv1 := congrArg Fin.val h; injection hv1 with hv2; cases hv2
            simp only [hne0, hne1, ite_false, Option.some.injEq] at ho
            rw [<- ho]; cases x <;> decide
  transitions := ex2Transitions
  transitions_regs_mem := fun _ r _ _ => by cases r; exact List.mem_cons_self ..
  transitions_copyless := fun t x ht => by
    have hall : ex2Transitions.all (fun tr =>
        ([false, true] : List Bool).all (fun y =>
          decide (countVarInUpdate y [false, true] tr.ud <= 1))) = true := by
      decide
    have ht1 := List.all_eq_true.mp hall t ht
    have hx1 := List.all_eq_true.mp ht1 x (by cases x <;> simp)
    exact decide_eq_true_eq.mp hx1
  deterministic := fun D _ i j hi hj hne hsrc hsym d regVal => by
    rcases ex2_trans_guards_exclusive (Fin.mk i hi) (Fin.mk j hj) hne hsrc hsym with h1 | h2
    . rw [h1.1, h1.2]; exact ex2_guard_mutex d regVal
    . rw [h2.1, h2.2]; exact fun h => ex2_guard_mutex d regVal (And.intro h.2 h.1)

private theorem ex2_findTransition_q0 (sym : Bool) (d : Nat) (reg : Unit -> Option Nat) :
    findTransition ex2Transitions ex2Q0 sym d reg =
      some ({
        src := ex2Q0, sym := sym, guard := .tt, dst := ex2QEq, assignRegs := [()],
        ud := fun _ => [.curr sym]
      } : SSRTTransition Bool Bool (Fin 3) Unit Bool) := by
  cases sym <;> rfl

private theorem ex2_findTransition_eq (q : Fin 3) (hq : q = ex2QEq \/ q = ex2QNe) (sym : Bool)
    (d d0 : Nat) (reg : Unit -> Option Nat) (hreg : reg () = some d0) (heq : d = d0) :
    findTransition ex2Transitions q sym d reg =
      some ({
        src := q, sym := sym, guard := .eqReg (), dst := ex2QEq, assignRegs := [],
        ud := fun x => if x then [.curr sym, .var true] else [.var false, .curr sym]
      } : SSRTTransition Bool Bool (Fin 3) Unit Bool) := by
  subst heq
  rcases hq with rfl | rfl <;> cases sym <;>
    simp [findTransition, ex2Transitions, ex2TransFor, ex2Q0, ex2QEq, ex2QNe, evalGuard, hreg]

private theorem ex2_findTransition_ne (q : Fin 3) (hq : q = ex2QEq \/ q = ex2QNe) (sym : Bool)
    (d d0 : Nat) (reg : Unit -> Option Nat) (hreg : reg () = some d0) (hne : Not (d = d0)) :
    findTransition ex2Transitions q sym d reg =
      some ({
        src := q, sym := sym, guard := .neReg (), dst := ex2QNe, assignRegs := [],
        ud := fun x => if x then [.curr sym, .var true] else [.var false, .curr sym]
      } : SSRTTransition Bool Bool (Fin 3) Unit Bool) := by
  rcases hq with rfl | rfl <;> cases sym <;>
    simp [findTransition, ex2Transitions, ex2TransFor, ex2Q0, ex2QEq, ex2QNe, evalGuard, hreg,
      beq_false_of_ne hne, bne]

private theorem ex2_run_nonempty (s0 : Bool) (d0 : Nat) :
    forall rest : Dataword Bool Nat,
      let w := (s0, d0) :: rest
      Exists fun val : SSRTVal Unit Bool Bool Nat =>
        runSSRT ex2_ssrt w =
          some (if (w.getLast?.map Prod.snd) == some d0 then ex2QEq else ex2QNe, val, w.length) /\
        val.reg () = some d0 /\
        val.var false = idOriginWord w /\
        val.var true = (idOriginWord w).reverse := by
  intro rest
  have hsnoc : forall (P : Dataword Bool Nat -> Prop),
      P [] -> (forall u a, P u -> P (u ++ [a])) -> forall r, P r := fun P h0 hs r => by
    have hr : forall xs : Dataword Bool Nat, P xs.reverse := fun xs => by
      induction xs with | nil => exact h0 | cons a xs ih => rw [List.reverse_cons]; exact hs xs.reverse a ih
    simpa using hr r.reverse
  refine hsnoc (fun rest =>
    let w := (s0, d0) :: rest
    Exists fun val : SSRTVal Unit Bool Bool Nat =>
      runSSRT ex2_ssrt w =
        some (if (w.getLast?.map Prod.snd) == some d0 then ex2QEq else ex2QNe, val, w.length) /\
      val.reg () = some d0 /\
      val.var false = idOriginWord w /\
      val.var true = (idOriginWord w).reverse) ?_ ?_ rest
  . let val1 : SSRTVal Unit Bool Bool Nat :=
      { reg := fun _ => some d0, var := fun _ => [(s0, d0, 1)] }
    refine Exists.intro val1 (And.intro ?_ (And.intro rfl (And.intro rfl rfl)))
    have hstep : stepSSRT ex2_ssrt (ex2Q0, initSSRTVal, 0) (s0, d0) = some (ex2QEq, val1, 1) := by
      unfold stepSSRT
      dsimp only [ex2_ssrt]
      erw [ex2_findTransition_q0]
      simp only [allVarsDefinedB, evalAtoms, Nat.succ_ne_zero, ite_false, List.all_cons, List.all_nil,
        Bool.and_true, Option.isSome_some, ite_true, applyTransition, Option.some.injEq]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only [val1]; congr 1
    have hrun : runSSRT ex2_ssrt [(s0, d0)] = some (ex2QEq, val1, 1) := by
      unfold runSSRT runSSRTFrom
      erw [hstep]; rfl
    rw [hrun]
    simp only [List.getLast?_singleton, Option.map_some, beq_self_eq_true, ite_true,
      List.length_singleton]
    rfl
  . intro u sd ih
    cases sd with | mk sn dn =>
    cases ih with | intro val0 hv0 =>
    let w := (s0, d0) :: u
    let w' := (s0, d0) :: (u ++ [(sn, dn)])
    have hw'_eq : w' = w ++ [(sn, dn)] := rfl
    let qcur : Fin 3 := if (w.getLast?.map Prod.snd) == some d0 then ex2QEq else ex2QNe
    have hq0_case : qcur = ex2QEq \/ qcur = ex2QNe := by
      dsimp only [qcur]
      cases ((w.getLast?.map Prod.snd) == some d0) <;> simp
    have hlast_w' : w'.getLast?.map Prod.snd = some dn := by
      rw [hw'_eq, getLast?_append_singleton]; rfl
    let val1 : SSRTVal Unit Bool Bool Nat :=
      { reg := fun _ => some d0,
        var := fun x => if x then (idOriginWord w').reverse else idOriginWord w' }
    refine Exists.intro val1 (And.intro ?_ (And.intro rfl (And.intro rfl rfl)))
    have hlen_w' : w'.length = w.length + 1 := by rw [hw'_eq, List.length_append]; rfl
    have hstep : stepSSRT ex2_ssrt (qcur, val0, w.length) (sn, dn) =
        some (if (some dn == some d0) then ex2QEq else ex2QNe, val1, w'.length) := by
      unfold stepSSRT
      dsimp only [ex2_ssrt]
      match decEq dn d0 with
      | isTrue hdn =>
        have hft := ex2_findTransition_eq qcur hq0_case sn dn d0 val0.reg hv0.2.1 hdn
        have hbeq : (some dn == some d0) = true := by rw [hdn]; exact beq_self_eq_true (some d0)
        erw [hft]
        simp only [allVarsDefinedB, evalAtoms, Nat.succ_ne_zero, Bool.false_eq_true, ite_false,
          ite_true, List.all_cons, List.all_nil, Option.isSome_some, Bool.and_true, applyTransition,
          hbeq, hlen_w', Option.some.injEq]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only [val1]; congr 1
        . funext r; cases r; exact hv0.2.1
        . funext x; cases x
          . simp [evalAtoms, hv0.2.2.1, hw'_eq, idOriginWord_append_singleton]; rfl
          . simp [evalAtoms, hv0.2.2.2, hw'_eq, idOriginWord_append_singleton, List.reverse_append]; rfl
      | isFalse hdn =>
        have hft := ex2_findTransition_ne qcur hq0_case sn dn d0 val0.reg hv0.2.1 hdn
        have hbeq : (some dn == some d0) = false := beq_false_of_ne (fun h => hdn (Option.some.inj h))
        erw [hft]
        simp only [allVarsDefinedB, evalAtoms, Nat.succ_ne_zero, Bool.false_eq_true, ite_false,
          ite_true, List.all_cons, List.all_nil, Option.isSome_some, Bool.and_true, applyTransition,
          hbeq, hlen_w', Option.some.injEq]
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only [val1]; congr 1
        . funext r; cases r; exact hv0.2.1
        . funext x; cases x
          . simp [evalAtoms, hv0.2.2.1, hw'_eq, idOriginWord_append_singleton]; rfl
          . simp [evalAtoms, hv0.2.2.2, hw'_eq, idOriginWord_append_singleton, List.reverse_append]; rfl
    show runSSRT ex2_ssrt w' =
      some (if (w'.getLast?.map Prod.snd) == some d0 then ex2QEq else ex2QNe, val1, w'.length)
    rw [hlast_w']
    unfold runSSRT
    rw [hw'_eq, runSSRTFrom_append]
    have hv0' : runSSRTFrom ex2_ssrt (ex2_ssrt.q0, initSSRTVal, 0) w = some (qcur, val0, w.length) := hv0.1
    rw [hv0']
    dsimp only [runSSRTFrom]
    erw [hstep]; rfl

/-- Kernel-checked semantic equivalence: `ex2_ssrt` implements `ex2_transduction` on all data words. -/
theorem ex2_ssrt_implements : SSRTImplements ex2_ssrt ex2_transduction := by
  intro w
  cases w with
  | nil => rfl
  | cons p rest =>
      cases p with | mk s0 d0 =>
      cases ex2_run_nonempty s0 d0 rest with | intro val hv =>
      unfold runSSRTFull
      rw [hv.1]
      simp only [evalSSRTOutput, ex2_ssrt, ex2_transduction, ex2Run]
      cases hc : ((((s0, d0) :: rest).getLast?.map Prod.snd) == some d0) with
      | true =>
          have hne0 : Not (ex2QEq = ex2Q0) := by decide
          simp only [ite_true, hne0, ite_false, evalAtoms, List.append_nil, hv.2.2.1]
      | false =>
          have hne0 : Not (ex2QNe = ex2Q0) := by decide
          have hne1 : Not (ex2QNe = ex2QEq) := by decide
          simp only [Bool.false_eq_true, ite_false, hne0, hne1, evalAtoms, List.append_nil, hv.2.2.2]

/-- Corollary: `ex2_transduction` satisfies all four Myhill-Nerode properties and has at most `1`
    influencing data value in every prefix. -/
theorem ex2_myhill_nerode :
    PermInvariant ex2_transduction /\ WithoutDataPeeking ex2_transduction /\
      LinearBlowup ex2_transduction /\ FiniteIndex (EquivF ex2_transduction) /\
      (forall u : Dataword Bool Nat, (ifl ex2_transduction u).length <= 1) :=
  ssrt_char_and_ifl_bound ex2_ssrt_implements

end Example2SSRT

/-! ## Section 3: Concrete `Lemma 30` `K = 1` Boundary Witness -/

section Lemma30BoundaryWitness

/-- Concrete reduced dependency tree produced by `extendDTree -> shortenDTree -> trimDTree` at the
    tight `K = 1, B = 1` boundary. -/
def k1_reduced_tree : DTree 1 1 :=
  let hB : 0 < 1 := by decide
  let T1 := extendDTree hB (emptyDTree 1 1) true (fun _ => Fin.mk 0 hB) (fun _ => [[.middle 0]])
  trimDTree hB (shortenDTree T1)

/-- Concrete `K = 1` boundary certification: `k1_reduced_tree` satisfies `IsReducedDTree`, has
    exact active node count `2 = 2 * 1`, and reaches the root within `1` parent step for every
    active node. -/
theorem k1_reduced_tree_spec :
    IsReducedDTree k1_reduced_tree /\
    (dtreeActiveNodes k1_reduced_tree).length = 2 * 1 /\
    (forall v : Fin (3 * 1 + 1), k1_reduced_tree.active v = true ->
      reachesRoot k1_reduced_tree.parent 1 v = true) := by
  have hK : 0 < 1 := by decide
  have hred0 : IsReducedDTree (emptyDTree 1 1) := (emptyReducedDTree hK 1).property
  have hskel : SkelWF 1 (fun _ : Fin 1 => [[NonRightSym.middle 0]]) := by
    intro c
    dsimp only
    refine And.intro (by decide) (And.intro ?_ (And.intro ?_ ?_))
    . intro blk sym hblk hsym
      have hb : blk = [NonRightSym.middle 0] := List.mem_singleton.mp hblk
      rw [hb] at hsym
      have hs : sym = NonRightSym.middle 0 := List.mem_singleton.mp hsym
      rw [hs]; exact hK
    . intro j; simp [List.finRange]
    . intro k
      cases k with
      | zero => decide
      | succ k' => simp [List.finRange]
  have hred := (lemma30_reduce_isReduced hK hK hred0
    (Iff.intro (fun _ => isEmptyDTree_emptyDTree 1 1) (fun _ => rfl))
    (fun _ => Fin.mk 0 hK) (fun _ => [[.middle 0]]) hskel).1
  refine And.intro hred (And.intro (by decide) (by decide))

end Lemma30BoundaryWitness

/-! ## Section 4: Non-Redundancy Negative Controls and Structural Guards -/

section NegativeControls

/-- Negative control 1 (`PermInvariant` is non-redundant): emits `(true, 0, 1)` when the first
    data value is `0` and `[]` otherwise. -/
def ncFixedZeroTrans : Transduction Bool Bool Nat where
  run := fun w => match w with
    | (_, 0) :: _ => [(true, 0, 1)]
    | _ => []
  origins_valid := fun w g d o hm => by
    cases w with
    | nil => cases hm
    | cons p rest =>
        cases p with | mk s d0 =>
        cases d0 with
        | zero =>
            have heq := List.mem_singleton.mp hm
            injection heq with _ hp; injection hp with _ ho; subst ho
            exact And.intro (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le _))
        | succ _ => cases hm

/-- `ncFixedZeroTrans` is without data peeking and has linear blow-up, yet fails `PermInvariant`
    and is therefore not SSRT-implementable. -/
theorem nc1_not_permInvariant_not_ssrt :
    WithoutDataPeeking ncFixedZeroTrans /\ LinearBlowup ncFixedZeroTrans /\
      Not (PermInvariant ncFixedZeroTrans) /\
      Not (Exists fun S : SSRT Bool Bool => SSRTImplements S ncFixedZeroTrans) := by
  have hno : WithoutDataPeeking ncFixedZeroTrans := fun w g d o hm => by
    cases w with
    | nil => cases hm
    | cons p rest =>
        cases p with | mk s d0 =>
        cases d0 with
        | zero =>
            have heq := List.mem_singleton.mp hm
            injection heq with _ hp; injection hp with hd ho; subst hd; subst ho
            exact Exists.intro 1 (And.intro (Nat.le_refl 1) (And.intro (Nat.le_refl 1) (Exists.intro s rfl)))
        | succ _ => cases hm
  have hlb : LinearBlowup ncFixedZeroTrans := Exists.intro 1 (fun w o => by
    cases w with
    | nil => exact Nat.zero_le 1
    | cons p _ =>
        cases p with | mk _ d0 =>
        cases d0 with
        | zero =>
            simp only [ncFixedZeroTrans, originCount, List.filter_cons, List.filter_nil]
            cases (1 == o) <;> decide
        | succ _ => exact Nat.zero_le 1)
  have hnp : Not (PermInvariant ncFixedZeroTrans) := fun hinv => by
    have h0 := hinv (DataPerm.swap 0 1) [(true, 0)]
    simp [ncFixedZeroTrans, permWord, permOriginWord] at h0
  exact And.intro hno (And.intro hlb (And.intro hnp (fun hex => hnp (theorem9_forward hex).1)))

/-- Negative control 2 (`WithoutDataPeeking` is non-redundant and required by `Lemma 40`):
    outputs `[(true, data(w, last), 1)]` on non-empty words (origin `1` with the last datum). -/
def ncPeekTrans : Transduction Bool Bool Nat where
  run := fun w => match w.getLast? with
    | none => []
    | some (_, d) => [(true, d, 1)]
  origins_valid := fun w g d o hm => by
    cases hl : w.getLast? with
    | none => simp [hl] at hm
    | some p =>
        simp only [hl] at hm
        have heq := List.mem_singleton.mp hm
        injection heq with _ hp; injection hp with _ ho; subst ho
        have hne : Not (w = []) := fun h0 => by rw [h0] at hl; cases hl
        exact And.intro (Nat.le_refl 1) (length_pos_of_ne_nil hne)

/-- `ncPeekTrans` is permutation-invariant and has linear blow-up, yet violates `WithoutDataPeeking`,
    makes a non-occurring value `1` vulnerable in `[(true, 0)]` (witnessing necessity of
    `WithoutDataPeeking` in `Lemma 40`), and is not SSRT-implementable. -/
theorem nc2_peeking_not_ssrt_and_lemma40_guard :
    PermInvariant ncPeekTrans /\ LinearBlowup ncPeekTrans /\
      Not (WithoutDataPeeking ncPeekTrans) /\
      (Vulnerable ncPeekTrans 1 [(true, 0)] /\ Not (LMem 1 (dataVals [(true, 0)]))) /\
      Not (Exists fun S : SSRT Bool Bool => SSRTImplements S ncPeekTrans) := by
  have hinv : PermInvariant ncPeekTrans := fun pi w => by
    simp only [ncPeekTrans, getLast?_permWord_eq]
    cases w.getLast? <;> rfl
  have hlb : LinearBlowup ncPeekTrans := Exists.intro 1 (fun w o => by
    simp only [ncPeekTrans]
    cases w.getLast? with
    | none => exact Nat.zero_le 1
    | some _ =>
        simp only [originCount, List.filter_cons, List.filter_nil]
        cases (1 == o) with
        | false => exact Nat.zero_le 1
        | true => exact Nat.le_refl 1)
  have hnp : Not (WithoutDataPeeking ncPeekTrans) := fun hn => by
    cases hn [(true, 0), (true, 1)] true 1 1 (List.mem_cons_self ..) with | intro i hi =>
    cases hi.2.2 with | intro s hs =>
    have hi1 : i = 1 := Nat.le_antisymm hi.2.1 hi.1
    subst hi1; simp at hs
  have hvuln : Vulnerable ncPeekTrans 1 [(true, 0)] := by
    refine Exists.intro [] (Exists.intro [(true, 1)] (Exists.intro 2 (And.intro (by decide)
      (And.intro (safeReplacement_of_not_mem (by decide)) ?_))))
    decide
  have hnotmem : Not (LMem 1 (dataVals [(true, 0)])) := by decide
  exact And.intro hinv (And.intro hlb (And.intro hnp
    (And.intro (And.intro hvuln hnotmem) (fun hex => hnp (theorem9_forward hex).2.1))))

/-- Negative control 3 (`LinearBlowup` is non-redundant): emits `|w|` copies of `(s_1, d_1, 1)` on
    non-empty `w`, all attributed to origin `1`. -/
def ncSuperlinearTrans : Transduction Bool Bool Nat where
  run := fun w => match w with
    | [] => []
    | (s0, d0) :: rest => List.replicate (rest.length + 1) (s0, d0, 1)
  origins_valid := fun w g d o hm => by
    cases w with
    | nil => cases hm
    | cons p rest =>
        cases p with | mk s0 d0 =>
        have heq := (List.mem_replicate.mp hm).2
        injection heq with _ hp; injection hp with _ ho; subst ho
        exact And.intro (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le _))

/-- `ncSuperlinearTrans` is permutation-invariant and without data peeking, yet violates
    `LinearBlowup` and is not SSRT-implementable. -/
theorem nc3_superlinear_not_ssrt :
    PermInvariant ncSuperlinearTrans /\ WithoutDataPeeking ncSuperlinearTrans /\
      Not (LinearBlowup ncSuperlinearTrans) /\
      Not (Exists fun S : SSRT Bool Bool => SSRTImplements S ncSuperlinearTrans) := by
  have hinv : PermInvariant ncSuperlinearTrans := fun pi w => by
    cases w with
    | nil => rfl
    | cons p rest =>
        cases p with | mk s0 d0 =>
        simp [ncSuperlinearTrans, permWord, permOriginWord, List.map_replicate]
  have hno : WithoutDataPeeking ncSuperlinearTrans := fun w g d o hm => by
    cases w with
    | nil => cases hm
    | cons p rest =>
        cases p with | mk s0 d0 =>
        have heq := (List.mem_replicate.mp hm).2
        injection heq with _ hp; injection hp with hd ho; subst hd; subst ho
        exact Exists.intro 1 (And.intro (Nat.le_refl 1) (And.intro (Nat.le_refl 1) (Exists.intro s0 rfl)))
  have hnlb : Not (LinearBlowup ncSuperlinearTrans) := fun hlb => by
    cases hlb with | intro K hK =>
    have hcnt := hK (List.replicate (K + 1) (true, 0)) 1
    have hlen : originCount 1 (ncSuperlinearTrans.run (List.replicate (K + 1) (true, 0))) = K + 1 := by
      rw [List.replicate_succ]
      simp only [ncSuperlinearTrans, List.length_replicate, originCount]
      have hfil : (List.replicate (K + 1) (true, 0, 1)).filter (fun t => t.2.2 == 1) =
          List.replicate (K + 1) (true, 0, 1) :=
        List.filter_eq_self.mpr (fun t ht => by rw [(List.mem_replicate.mp ht).2]; rfl)
      rw [hfil, List.length_replicate]
    rw [hlen] at hcnt
    exact Nat.not_lt_of_ge hcnt (Nat.lt_succ_self K)
  exact And.intro hinv (And.intro hno (And.intro hnlb (fun hex => hnlb (theorem9_forward hex).2.2.1)))

-- Decidable all-distinct predicate on `List Nat`.
private def allDistinctNat : List Nat -> Bool
  | [] => true
  | d :: ds => !(memListB d ds) && allDistinctNat ds

private theorem allDistinctNat_eq_true_iff :
    forall ds : List Nat, allDistinctNat ds = true <-> ds.Nodup
  | [] => by simp [allDistinctNat]
  | d :: ds => by
      simp only [allDistinctNat, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons,
        allDistinctNat_eq_true_iff ds]
      have hnot : memListB d ds = false <-> Not (LMem d ds) :=
        Iff.intro (fun h hm => by rw [(memListB_eq_true_iff d ds).mpr hm] at h; cases h)
          (fun h => Bool.eq_false_iff.mpr (fun ht => h ((memListB_eq_true_iff d ds).mp ht)))
      exact Iff.intro (fun h => And.intro (hnot.mp h.1) h.2) (fun h => And.intro (hnot.mpr h.1) h.2)

/-- Negative control 4 (`FiniteIndex (EquivF f)` is non-redundant): emits `[(true, d_last, |w|)]`
    if all data values in `w` are pairwise distinct, and `[]` otherwise. -/
def ncDistinctTrans : Transduction Bool Bool Nat where
  run := fun w =>
    if allDistinctNat (dataVals w) then
      match w.getLast? with
      | none => []
      | some (_, d) => [(true, d, w.length)]
    else []
  origins_valid := fun w g d o hm => by
    cases hd : allDistinctNat (dataVals w) with
    | false => simp [hd] at hm
    | true =>
        simp only [hd, ite_true] at hm
        cases hl : w.getLast? with
        | none => simp [hl] at hm
        | some p =>
            simp only [hl] at hm
            have heq := List.mem_singleton.mp hm
            injection heq with _ hp; injection hp with _ ho; subst ho
            have hne : Not (w = []) := fun h0 => by rw [h0] at hl; cases hl
            exact And.intro (length_pos_of_ne_nil hne) (Nat.le_refl w.length)

private def distinctPrefix (k : Nat) : Dataword Bool Nat :=
  (List.range k).map (fun n => (true, n))

private theorem dataVals_distinctPrefix (k : Nat) : dataVals (distinctPrefix k) = List.range k := by
  simp [dataVals, distinctPrefix, List.map_map, Function.comp_def]

private theorem ifl_length_distinctPrefix (k : Nat) :
    (ifl ncDistinctTrans (distinctPrefix k)).length = k := by
  have hnd : (dataVals (distinctPrefix k)).Nodup := by
    rw [dataVals_distinctPrefix]; exact List.nodup_range
  have hmem_all : forall d : Nat, LMem d (dataVals (distinctPrefix k)) ->
      Memorable ncDistinctTrans d (distinctPrefix k) := by
    intro d hd
    have hdk : d < k := by rw [dataVals_distinctPrefix] at hd; exact List.mem_range.mp hd
    have hk_not : Not (LMem k (dataVals (distinctPrefix k))) := by
      rw [dataVals_distinctPrefix]; intro hm; exact Nat.lt_irrefl k (List.mem_range.mp hm)
    refine Exists.intro [(true, d)] (Exists.intro k (And.intro (safeReplacement_of_not_mem hk_not) ?_))
    intro heq
    have hdup : Not (dataVals (distinctPrefix k ++ [(true, d)])).Nodup := by
      intro hnd'
      have hsp := List.nodup_append.mp (by simpa [dataVals, List.map_append] using hnd')
      exact hsp.2.2 d hd d (List.mem_cons_self ..) rfl
    have hR : fOutL ncDistinctTrans (distinctPrefix k) [(true, d)] = [] := by
      have hf0 : allDistinctNat (dataVals (distinctPrefix k ++ [(true, d)])) = false :=
        Bool.eq_false_iff.mpr (fun ht => hdup ((allDistinctNat_eq_true_iff _).mp ht))
      simp [fOutL, factorOut2, factorOut3, ncDistinctTrans, hf0, collapseAbstract]
    have hnd_sub : (dataVals (substData d k (distinctPrefix k) ++ [(true, d)])).Nodup := by
      have hsub_eq : substData d k (distinctPrefix k) = permWord (DataPerm.swap d k) (distinctPrefix k) :=
        (permWord_swap_eq_substData hk_not).symm
      rw [hsub_eq]
      simp only [dataVals, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr (And.intro ?_
        (And.intro (List.nodup_cons.mpr (And.intro (fun h => by cases h) List.nodup_nil)) ?_))
      . have hdv : dataVals (permWord (DataPerm.swap d k) (distinctPrefix k)) =
            (dataVals (distinctPrefix k)).map (DataPerm.swap d k).toFun := by
          simp [dataVals, permWord, List.map_map]
        rw [<- dataVals, hdv]
        exact nodup_map_of_inj_on _ _ hnd (fun _ _ _ _ h => (DataPerm.swap d k).toFun_inj h)
      . intro x hx y hy hxy
        have hyd : y = d := List.mem_singleton.mp hy
        rw [hxy, hyd] at hx
        have hx' : LMem d (dataVals (permWord (DataPerm.swap d k) (distinctPrefix k))) := hx
        rw [mem_dataVals_permWord] at hx'
        simp only [DataPerm.swap_invFun, DataPerm.swap_left] at hx'
        exact hk_not hx'
    have hL : fOutL ncDistinctTrans (substData d k (distinctPrefix k)) [(true, d)] =
        [.concrete true d (Int.ofNat (k + 1))] := by
      have ht : allDistinctNat (dataVals (substData d k (distinctPrefix k) ++ [(true, d)])) = true :=
        (allDistinctNat_eq_true_iff _).mpr hnd_sub
      have hlen : (substData d k (distinctPrefix k)).length = k := by
        simp [substData, distinctPrefix]
      have hlast : (substData d k (distinctPrefix k) ++ [(true, d)]).getLast? = some (true, d) :=
        getLast?_append_singleton _ _
      have hgt : Not (k + 1 <= k) := Nat.not_le_of_gt (Nat.lt_succ_self k)
      simp [fOutL, factorOut2, factorOut3, ncDistinctTrans, ht, hlast, hlen, maskAtom3, hgt,
        collapseAbstract, consCollapse]
    rw [hL, hR] at heq; cases heq
  have hfil : ifl ncDistinctTrans (distinctPrefix k) = uniqRevData (distinctPrefix k) := by
    unfold ifl
    refine List.filter_eq_self.mpr (fun d hd => ?_)
    have hinfl : Influencing ncDistinctTrans d (distinctPrefix k) :=
      Or.inl (hmem_all d (mem_uniqRevData.mp hd))
    exact @decide_eq_true _ (Classical.propDecidable _) hinfl
  rw [hfil]
  have hlen1 : (uniqRevData (distinctPrefix k)).length <= k := by
    have hle := nodup_length_le_of_subset (uniqRevData (distinctPrefix k)) (List.range k)
      (nodup_uniqRevData _) (fun d hd => by rw [<- dataVals_distinctPrefix]; exact mem_uniqRevData.mp hd)
    rwa [List.length_range] at hle
  have hlen2 : k <= (uniqRevData (distinctPrefix k)).length := by
    have hle := nodup_length_le_of_subset (List.range k) (uniqRevData (distinctPrefix k))
      List.nodup_range (fun d hd => mem_uniqRevData.mpr (by rw [dataVals_distinctPrefix]; exact hd))
    rwa [List.length_range] at hle
  exact Nat.le_antisymm hlen1 hlen2

/-- `ncDistinctTrans` is permutation-invariant, without data peeking, and has linear blow-up,
    yet `EquivF ncDistinctTrans` has infinite index (`(ifl ncDistinctTrans (distinctPrefix k)).length = k`),
    so `ncDistinctTrans` is not SSRT-implementable. -/
theorem nc4_infinite_index_not_ssrt :
    PermInvariant ncDistinctTrans /\ WithoutDataPeeking ncDistinctTrans /\
      LinearBlowup ncDistinctTrans /\ Not (FiniteIndex (EquivF ncDistinctTrans)) /\
      Not (Exists fun S : SSRT Bool Bool => SSRTImplements S ncDistinctTrans) := by
  have hinv : PermInvariant ncDistinctTrans := fun pi w => by
    have hdv : dataVals (permWord pi w) = (dataVals w).map pi.toFun := by
      simp [dataVals, permWord, List.map_map]
    have hnd_iff : (dataVals (permWord pi w)).Nodup <-> (dataVals w).Nodup := by
      rw [hdv]
      refine Iff.intro (fun h => ?_) (fun h => nodup_map_of_inj_on _ _ h (fun _ _ _ _ e => pi.toFun_inj e))
      have hback : dataVals w = ((dataVals w).map pi.toFun).map pi.invFun := by
        rw [List.map_map]; symm; exact List.map_id'' (fun d => pi.left_inv d) _
      rw [hback]
      exact nodup_map_of_inj_on _ _ h (fun a b _ _ e => by
        have h0 := congrArg pi.toFun e; rwa [pi.right_inv, pi.right_inv] at h0)
    have had : allDistinctNat (dataVals (permWord pi w)) = allDistinctNat (dataVals w) := by
      cases h1 : allDistinctNat (dataVals w) with
      | true => exact (allDistinctNat_eq_true_iff _).mpr (hnd_iff.mpr ((allDistinctNat_eq_true_iff _).mp h1))
      | false =>
          exact Bool.eq_false_iff.mpr (fun ht => by
            have h2 := (allDistinctNat_eq_true_iff _).mpr (hnd_iff.mp ((allDistinctNat_eq_true_iff _).mp ht))
            rw [h2] at h1; cases h1)
    simp only [ncDistinctTrans, had, getLast?_permWord_eq, permWord_length]
    cases allDistinctNat (dataVals w) with
    | false => rfl
    | true => cases w.getLast? <;> rfl
  have hno : WithoutDataPeeking ncDistinctTrans := fun w g d o hm => by
    simp only [ncDistinctTrans] at hm
    cases had : allDistinctNat (dataVals w) with
    | false => simp [had] at hm
    | true =>
        simp only [had, ite_true] at hm
        cases hl : w.getLast? with
        | none => simp [hl] at hm
        | some p =>
            simp only [hl] at hm
            have heq := List.mem_singleton.mp hm
            injection heq with _ hp; injection hp with hd ho; subst hd; subst ho
            have hne : Not (w = []) := fun h0 => by rw [h0] at hl; cases hl
            refine Exists.intro w.length (And.intro (length_pos_of_ne_nil hne)
              (And.intro (Nat.le_refl w.length) (Exists.intro p.1 ?_)))
            rw [<- List.getLast?_eq_getElem?]; exact hl
  have hlb : LinearBlowup ncDistinctTrans := Exists.intro 1 (fun w o => by
    simp only [ncDistinctTrans]
    cases allDistinctNat (dataVals w) with
    | false => exact Nat.zero_le 1
    | true =>
        simp only [ite_true]
        cases w.getLast? with
        | none => exact Nat.zero_le 1
        | some _ =>
            simp only [originCount, List.filter_cons, List.filter_nil]
            cases (w.length == o) with
            | false => exact Nat.zero_le 1
            | true => exact Nat.le_refl 1)
  have hnfin : Not (FiniteIndex (EquivF ncDistinctTrans)) := fun hfin => by
    cases hfin with | intro reps hreps =>
    let M := (reps.map (fun r => (ifl ncDistinctTrans r).length)).foldr max 0
    cases hreps (distinctPrefix (M + 1)) with | intro r hr =>
    cases hr.2 with | intro pi hpi =>
    have hlen_eq : (ifl ncDistinctTrans r).length = M + 1 := by
      have ha := congrArg List.length hpi.2.1
      simp only [aifl_length, ifl_perm hinv pi r, List.length_map, ifl_length_distinctPrefix] at ha
      exact ha
    have hle : (ifl ncDistinctTrans r).length <= M :=
      mem_le_foldr_max (List.mem_map.mpr (Exists.intro r (And.intro hr.1 rfl)))
    rw [hlen_eq] at hle
    exact Nat.not_lt_of_ge hle (Nat.lt_succ_self M)
  exact And.intro hinv (And.intro hno (And.intro hlb
    (And.intro hnfin (fun hex => hnfin (theorem9_forward hex).2.2.2))))

/-- Guard witness 5 (empty-word `O(q0)` restriction): every deterministic copyless SSRT produces
    either `none` or `some []` on the empty input word `[]`. -/
theorem nc5_empty_word_output_guard {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) :
    runSSRTFull S ([] : Dataword Sigma D) = none \/ runSSRTFull S ([] : Dataword Sigma D) = some [] := by
  unfold runSSRTFull runSSRT runSSRTFrom evalSSRTOutput
  dsimp only
  cases ho : S.output S.q0 with
  | none => exact Or.inl rfl
  | some atoms =>
      have hev : forall xs : List (OutAtom Gamma S.R S.X),
          (forall a, LMem a xs -> Exists fun x => a = .var x) ->
          evalAtoms 0 (none : Option D) (initSSRTVal : SSRTVal S.R S.X Gamma D) xs = some [] := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons a rest ih =>
            intro hv
            cases hv a (List.mem_cons_self ..) with | intro x hx =>
            subst hx
            unfold evalAtoms
            rw [ih (fun b hb => hv b (List.mem_cons_of_mem _ hb))]
            rfl
      exact Or.inr (hev atoms (S.init_output_vars_only atoms ho))

-- Minimal 3-state variant outputting `.curr false` at `q = 1` and `.var ()` at `q = 2`.
private def sep3Transitions : List (SSRTTransition Bool Bool (Fin 3) Empty Unit) :=
  let q0 : Fin 3 := Fin.mk 0 (by decide)
  let q1 : Fin 3 := Fin.mk 1 (by decide)
  let q2 : Fin 3 := Fin.mk 2 (by decide)
  [ { src := q0, sym := false, guard := .tt, dst := q1, assignRegs := [], ud := fun _ => [.curr false] },
    { src := q0, sym := true,  guard := .tt, dst := q1, assignRegs := [], ud := fun _ => [.curr true] },
    { src := q1, sym := false, guard := .tt, dst := q2, assignRegs := [], ud := fun _ => [.var ()] },
    { src := q1, sym := true,  guard := .tt, dst := q2, assignRegs := [], ud := fun _ => [.var ()] },
    { src := q2, sym := false, guard := .tt, dst := q2, assignRegs := [], ud := fun _ => [.var ()] },
    { src := q2, sym := true,  guard := .tt, dst := q2, assignRegs := [], ud := fun _ => [.var ()] } ]

/-- Concrete 3-state, 0-register, 1-variable SSRT witnessing why empty-suffix output agreement
    is necessary in `EquivSSRT`: after reading `[(false, 0)]` versus `[(true, 0)]`, both runs reach
    the same state `q1` with identical registers (`Empty`), identical `aifl`, non-empty `var ()`,
    and identical arrangement equalities, yet disagree on `f(u | []_bar) = f(u | [(false, 0)]_bar)`. -/
def sep3SSRT : SSRT Bool Bool where
  Q := Fin 3
  R := Empty
  X := Unit
  states := [Fin.mk 0 (by decide), Fin.mk 1 (by decide), Fin.mk 2 (by decide)]
  states_nodup := by decide
  mem_states := ex2_ssrt.mem_states
  regs := []
  regs_nodup := List.nodup_nil
  mem_regs := fun r => Empty.elim r
  vars := [()]
  vars_nodup := by decide
  mem_vars := fun x => by cases x; exact List.mem_cons_self ..
  q0 := Fin.mk 0 (by decide)
  q0_mem := List.mem_cons_self ..
  output := fun q =>
    if q.val = 0 then some []
    else if q.val = 1 then some [.curr false]
    else some [.var ()]
  init_output_vars_only := fun atoms ho a hm => by
    simp only [ite_true, Option.some.injEq] at ho; rw [<- ho] at hm; cases hm
  output_copyless := fun q atoms x ho => by
    cases x; cases q with | mk v hv =>
    cases v with
    | zero => simp only [ite_true, Option.some.injEq] at ho; rw [<- ho]; exact Nat.zero_le 1
    | succ v1 =>
        cases v1 with
        | zero => simp only [Nat.succ_ne_zero, ite_false, ite_true, Option.some.injEq] at ho
                  rw [<- ho]; exact Nat.zero_le 1
        | succ v2 =>
            simp only [Nat.succ_ne_zero, Nat.succ.injEq, ite_false, Option.some.injEq] at ho
            rw [<- ho]; decide
  transitions := sep3Transitions
  transitions_regs_mem := fun _ r _ _ => Empty.elim r
  transitions_copyless := fun t x ht => by
    have hall : sep3Transitions.all (fun tr => decide (countVarInUpdate () [()] tr.ud <= 1)) = true := by
      decide
    cases x; exact decide_eq_true_eq.mp (List.all_eq_true.mp hall t ht)
  deterministic := fun _ _ i j hi hj hne hsrc hsym _ _ => by
    have hno : forall a b : Fin sep3Transitions.length,
        a.val != b.val ->
        (sep3Transitions[a.val]'a.isLt).src = (sep3Transitions[b.val]'b.isLt).src ->
        (sep3Transitions[a.val]'a.isLt).sym = (sep3Transitions[b.val]'b.isLt).sym -> False := by
      decide
    exact fun _ => hno (Fin.mk i hi) (Fin.mk j hj) hne hsrc hsym

/-- Transduction implemented by `sep3SSRT` on `D = Nat`. -/
def sep3Trans : Transduction Bool Bool Nat where
  run := fun w => match w with
    | [] => []
    | [(_, d)] => [(false, d, 1)]
    | (s0, d0) :: _ :: _ => [(s0, d0, 1)]
  origins_valid := fun w g d o hm => by
    cases w with
    | nil => cases hm
    | cons p rest =>
        cases rest with
        | nil =>
            have heq := List.mem_singleton.mp hm
            injection heq with _ hp; injection hp with _ ho; subst ho
            exact And.intro (Nat.le_refl 1) (Nat.le_refl 1)
        | cons _ _ =>
            have heq := List.mem_singleton.mp hm
            injection heq with _ hp; injection hp with _ ho; subst ho
            exact And.intro (Nat.le_refl 1) (Nat.succ_le_succ (Nat.zero_le _))

/-- Guard witness 6 (necessity of empty-suffix agreement in `EquivSSRT`): on `u1 = [(false, 0)]`
    and `u2 = [(true, 0)]`, `sep3SSRT` reaches the exact same control state `q1` with empty
    register set, non-empty `var ()`, and identical arrangement equalities, yet `u1` and `u2`
    disagree on `sep3Trans.run u = evalDVars val.var [()]` and are NOT `EquivF`-equivalent. -/
theorem nc6_empty_suffix_clause_guard :
    let u1 : Dataword Bool Nat := [(false, 0)]
    let u2 : Dataword Bool Nat := [(true, 0)]
    Exists fun q : sep3SSRT.Q =>
      Exists fun val1 : SSRTVal sep3SSRT.R sep3SSRT.X Bool Nat =>
        Exists fun val2 : SSRTVal sep3SSRT.R sep3SSRT.X Bool Nat =>
          runSSRT sep3SSRT u1 = some (q, val1, 1) /\
          runSSRT sep3SSRT u2 = some (q, val2, 1) /\
          (forall x : sep3SSRT.X, val1.var x = [] <-> val2.var x = []) /\
          (forall c1 c2 : List sep3SSRT.X, c1.Nodup -> c2.Nodup ->
            (evalDVars val1.var c1 = evalDVars val1.var c2 <->
             evalDVars val2.var c1 = evalDVars val2.var c2)) /\
          sep3Trans.run u1 = evalDVars val1.var [()] /\
          Not (sep3Trans.run u2 = evalDVars val2.var [()]) /\
          Not (EquivF sep3Trans u1 u2) := by
  let u1 : Dataword Bool Nat := [(false, 0)]
  let u2 : Dataword Bool Nat := [(true, 0)]
  let q1 : Fin 3 := Fin.mk 1 (by decide)
  let val1 : SSRTVal Empty Unit Bool Nat := { reg := fun r => Empty.elim r, var := fun _ => [(false, 0, 1)] }
  let val2 : SSRTVal Empty Unit Bool Nat := { reg := fun r => Empty.elim r, var := fun _ => [(true, 0, 1)] }
  have hft1 : findTransition sep3Transitions (Fin.mk 0 (by decide)) false 0 (fun _ : Empty => (none : Option Nat)) =
      some ({
        src := Fin.mk 0 (by decide), sym := false, guard := .tt, dst := q1,
        assignRegs := [], ud := fun _ => [.curr false]
      } : SSRTTransition Bool Bool (Fin 3) Empty Unit) := rfl
  have hft2 : findTransition sep3Transitions (Fin.mk 0 (by decide)) true 0 (fun _ : Empty => (none : Option Nat)) =
      some ({
        src := Fin.mk 0 (by decide), sym := true, guard := .tt, dst := q1,
        assignRegs := [], ud := fun _ => [.curr true]
      } : SSRTTransition Bool Bool (Fin 3) Empty Unit) := rfl
  have hr1 : runSSRT sep3SSRT u1 = some (q1, val1, 1) := by
    have hstep : stepSSRT sep3SSRT (Fin.mk 0 (by decide), initSSRTVal, 0) (false, 0) =
        some (q1, val1, 1) := by
      unfold stepSSRT
      dsimp only [sep3SSRT, initSSRTVal]
      erw [hft1]
      simp only [allVarsDefinedB, evalAtoms, Nat.succ_ne_zero, ite_false, List.all_cons, List.all_nil,
        Bool.and_true, Option.isSome_some, ite_true, applyTransition, Option.some.injEq]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only [val1]; congr 1
      funext r; exact Empty.elim r
    unfold runSSRT runSSRTFrom
    erw [hstep]; rfl
  have hr2 : runSSRT sep3SSRT u2 = some (q1, val2, 1) := by
    have hstep : stepSSRT sep3SSRT (Fin.mk 0 (by decide), initSSRTVal, 0) (true, 0) =
        some (q1, val2, 1) := by
      unfold stepSSRT
      dsimp only [sep3SSRT, initSSRTVal]
      erw [hft2]
      simp only [allVarsDefinedB, evalAtoms, Nat.succ_ne_zero, ite_false, List.all_cons, List.all_nil,
        Bool.and_true, Option.isSome_some, ite_true, applyTransition, Option.some.injEq]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only [val2]; congr 1
      funext r; exact Empty.elim r
    unfold runSSRT runSSRTFrom
    erw [hstep]; rfl
  have hunit_nd : forall c : List Unit, c.Nodup -> c = [] \/ c = [()] := fun c hnd => by
    cases c with
    | nil => exact Or.inl rfl
    | cons u rest =>
        cases u
        cases rest with
        | nil => exact Or.inr rfl
        | cons u2 _ =>
            cases u2
            exact False.elim ((List.nodup_cons.mp hnd).1 (List.mem_cons_self ..))
  have harr : forall c1 c2 : List Unit, c1.Nodup -> c2.Nodup ->
      (evalDVars val1.var c1 = evalDVars val1.var c2 <-> evalDVars val2.var c1 = evalDVars val2.var c2) := by
    intro c1 c2 h1 h2
    rcases hunit_nd c1 h1 with rfl | rfl <;> rcases hunit_nd c2 h2 with rfl | rfl <;>
      simp [evalDVars, val1, val2]
  have hneqF : Not (EquivF sep3Trans u1 u2) := fun heq => by
    cases heq with | intro pi hpi =>
    have h3 := (hpi.2.2 [] [] [(false, 0)]).mp (by decide)
    have hL : fOutR sep3Trans (permWord pi u2 ++ []) [] = [.concrete false (pi.toFun 0) 1] := by
      simp [u2, permWord, fOutR, factorOut2, factorOut3, sep3Trans, maskAtom3, collapseAbstract, consCollapse]
    have hR : fOutR sep3Trans (permWord pi u2 ++ []) [(false, 0)] = [.concrete true (pi.toFun 0) 1] := by
      simp [u2, permWord, fOutR, factorOut2, factorOut3, sep3Trans, maskAtom3, collapseAbstract, consCollapse]
    rw [hL, hR] at h3; cases h3
  refine Exists.intro q1 (Exists.intro val1 (Exists.intro val2
    (And.intro hr1 (And.intro hr2 (And.intro (fun x => by cases x; simp [val1, val2])
      (And.intro harr (And.intro rfl (And.intro (by decide) hneqF))))))))

/-- Guard witness 7 (simultaneous `Definition 28` trimming): on the `K = 1, B = 1` extended and
    shortened tree `T_short`, the active slot `y = (1, 0)` occurs inside its own simultaneous
    update `trimUd T_short y = [y]` (whereas a naive sequential overwrite clearing every variable
    listed in `z_j` after assigning `ud(y) := z_j` would wipe `ud(y)` to `[]`), while preserving
    the exact non-empty evaluation `trimUd T_short y != []`. -/
theorem nc7_trimUd_simultaneous_guard :
    let hB : 0 < 1 := by decide
    let T_short : DTree 1 1 :=
      shortenDTree (extendDTree hB (emptyDTree 1 1) true (fun _ => Fin.mk 0 hB) (fun _ => [[.middle 0]]))
    let y : DVar 1 1 := (Fin.mk 1 (by decide), Fin.mk 0 (by decide))
    LMem y (trimUd T_short y) /\ Not (trimUd T_short y = []) := by
  refine And.intro (by decide) (by decide)

end NegativeControls

end PNP.Praveen20
