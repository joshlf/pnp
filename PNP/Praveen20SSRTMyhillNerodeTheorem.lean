/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Praveen20SSRTBridgeCore

/-!
# Forward SSRT Properties and the Myhill-Nerode Characterization (Praveen 2020)

Formalizes Section 5, Appendix A (`Lemmas 48-49`), Appendix D, and the complete flagship
`Theorem 9` biconditional of:
- M. Praveen, *"What You Must Remember When Transforming Datawords"*, *FSTTCS 2020* (*LIPIcs*
  Vol. 182, pp. 55:1-55:14, `doi:10.4230/LIPIcs.FSTTCS.2020.55`) and full version
  `arXiv:2005.02596v2`.

## Main Contents

1. **Basic Properties of SSRT-Implemented Transductions (`Section 5`, `Propositions 33-34`):**
   - Permutation equivariance (`proposition33_runSSRT_perm`, `ssrt_permInvariant`), origin-valid
     no-data-peeking execution (`ssrt_withoutDataPeeking`, `proposition34_ssrt_perm_and_no_peeking`),
     and constructive copyless linear blow-up (`ssrt_linearBlowup`).
2. **Symbolic Suffix Execution and Factored Skeletons:**
   - Symbolic execution (`SymAtom`, `symRunFrom`, `symTemplate`) factoring non-empty suffix runs
     into pre-checkpoint variable references and relative-position fresh triples, preserving
     copylessness (`symTemplate_copyless_and_pos`) and equivariance (`symTemplate_perm`), with
     exact factorizations for `fOutLz` (`symToFactoredL`) and `fOutR` (`symCollapseR`,
     `evalSkeletonR`).
3. **Influencing Registers and Configuration Equivalence (`Lemma 35`, `Definition 36`,
   `Lemmas 48-49`):**
   - Every influencing data value is stored in a register (`lemma35_ifl_in_regs`), bounding
     `(ifl f u).length <= S.regs.length` (`ifl_length_le_regs`).
   - Register-partition permutation invariance (`lemma48_register_partition_perm`) and equalized
     left-block alignment (`lemma49_equalized_left_blocks`).
   - Configuration equivalence `EquivSSRT` incorporating register definedness parity and
     empty-suffix output agreement alongside control state, register equality partition,
     influencing-slot correspondence, variable emptiness, and arrangement equality.
4. **Finite Index and Flagship `Theorem 9` (`Lemma 37`, `Theorem 9`):**
   - Explicit finite signature `SSRTSig` proving `FiniteIndex (EquivSSRT S f)`, refinement
     `equivSSRT_refines_equivF`, `lemma37_equivF_finiteIndex`, `theorem9_forward`, and the
     complete biconditional `theorem9_ssrt_myhill_nerode`.
-/

set_option autoImplicit false

namespace PNP.Praveen20

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Zero-Mathlib List Helpers, Propositions 33-34, and Linear Blow-Up -/

section SSRTBasicProperties

-- Remove the first occurrence of `a` from a list.
private def eraseOnce {alpha : Type} [DecidableEq alpha] (a : alpha) : List alpha -> List alpha
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseOnce a xs

private theorem length_eraseOnce_succ {alpha : Type} [DecidableEq alpha] (a : alpha) :
    forall xs : List alpha, LMem a xs -> (eraseOnce a xs).length + 1 = xs.length
  | [], h => by cases h
  | x :: xs, h => by
      by_cases hxa : x = a
      . simp [eraseOnce, hxa]
      . simp only [eraseOnce, hxa, ite_false, List.length_cons]
        rcases List.mem_cons.mp h with heq | hmem
        . exact absurd heq.symm hxa
        . rw [length_eraseOnce_succ a xs hmem]

private theorem mem_eraseOnce_of_ne {alpha : Type} [DecidableEq alpha] {a y : alpha}
    (hne : Not (y = a)) : forall xs : List alpha, LMem y xs -> LMem y (eraseOnce a xs)
  | [], h => by cases h
  | x :: xs, h => by
      by_cases hxa : x = a
      . simp only [eraseOnce, hxa, ite_true]
        rcases List.mem_cons.mp h with heq | hmem
        . exact absurd (heq.trans hxa) hne
        . exact hmem
      . simp only [eraseOnce, hxa, ite_false]
        rcases List.mem_cons.mp h with heq | hmem
        . rw [heq]; exact List.mem_cons_self ..
        . exact List.mem_cons_of_mem x (mem_eraseOnce_of_ne hne xs hmem)

/-- Pigeonhole length bound: a duplicate-free list whose elements all lie in `ys` has length at
    most `ys.length`. -/
theorem nodup_length_le_of_subset {alpha : Type} [DecidableEq alpha] :
    forall (xs ys : List alpha), xs.Nodup -> (forall x, LMem x xs -> LMem x ys) ->
      xs.length <= ys.length
  | [], ys, _, _ => Nat.zero_le ys.length
  | a :: xs, ys, hnd, hsub => by
      have hnd' := List.nodup_cons.mp hnd
      have ha : LMem a ys := hsub a (List.mem_cons_self ..)
      have hsub' : forall x, LMem x xs -> LMem x (eraseOnce a ys) := fun x hx =>
        mem_eraseOnce_of_ne (fun heq => hnd'.1 (by rw [<- heq]; exact hx)) ys
          (hsub x (List.mem_cons_of_mem a hx))
      rw [<- length_eraseOnce_succ a ys ha]
      exact Nat.succ_le_succ (nodup_length_le_of_subset xs (eraseOnce a ys) hnd'.2 hsub')

private theorem foldl_add_eq_add_sum_map {alpha : Type} (g : alpha -> Nat) :
    forall (xs : List alpha) (init : Nat),
      xs.foldl (fun acc x => acc + g x) init = init + (xs.map g).sum
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [foldl_add_eq_add_sum_map g xs (init + g x), Nat.add_assoc]

private theorem sum_map_le {alpha : Type} (f g : alpha -> Nat)
    (hle : forall x, f x <= g x) : forall xs : List alpha, (xs.map f).sum <= (xs.map g).sum
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hle x) (sum_map_le f g hle xs)

private theorem sum_map_add {alpha : Type} (f g : alpha -> Nat) :
    forall xs : List alpha, (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons, sum_map_add f g xs]
      rw [Nat.add_assoc (f x), Nat.add_left_comm (g x) ((xs.map f).sum), Nat.add_assoc]

private theorem sum_map_zero {alpha : Type} :
    forall xs : List alpha, (xs.map (fun _ => (0 : Nat))).sum = 0
  | [] => rfl
  | _ :: xs => by simp [sum_map_zero xs]

private theorem sum_map_indicator {alpha : Type} [DecidableEq alpha] (g : alpha -> Nat) (y : alpha) :
    forall xs : List alpha, xs.Nodup -> LMem y xs ->
      (xs.map (fun z => if y == z then g z else 0)).sum = g y
  | [], _, hmem => by cases hmem
  | x :: xs, hnd, hmem => by
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      . have hcongr : xs.map (fun z => if y == z then g z else 0) = xs.map (fun _ => 0) :=
          List.map_congr_left (fun z hz => by
            have hne : Not (y = z) := fun heq => hnd'.1 (by rw [heq]; exact hz)
            simp only [beq_false_of_ne hne, Bool.false_eq_true, ite_false])
        simp only [beq_self_eq_true, ite_true, hcongr, sum_map_zero, Nat.add_zero]
      . have hne : Not (y = x) := fun heq => hnd'.1 (by rw [<- heq]; exact hmem')
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ite_false, Nat.zero_add]
        exact sum_map_indicator g y xs hnd'.2 hmem'

private theorem sum_map_swap {alpha beta : Type} (h : alpha -> beta -> Nat) :
    forall (xs : List alpha) (ys : List beta),
      (xs.map (fun x => (ys.map (fun y => h x y)).sum)).sum =
        (ys.map (fun y => (xs.map (fun x => h x y)).sum)).sum
  | [], ys => by simp [sum_map_zero]
  | x :: xs, ys => by
      simp only [List.map_cons, List.sum_cons, sum_map_swap h xs ys, sum_map_add]

private theorem le_foldr_max_map {alpha : Type} (g : alpha -> Nat) :
    forall (xs : List alpha) (a : alpha), LMem a xs ->
      g a <= xs.foldr (fun x acc => max (g x) acc) 0
  | [], _, h => by cases h
  | x :: xs, a, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      . exact Nat.le_max_left _ _
      . exact Nat.le_trans (le_foldr_max_map g xs a hmem) (Nat.le_max_right _ _)

/-- Sum `g y` across every `.var y` occurrence in an output atom list `atoms`. -/
def sumVarAtoms {Gamma R X : Type} (g : X -> Nat) : List (OutAtom Gamma R X) -> Nat
  | [] => 0
  | .var y :: rest => g y + sumVarAtoms g rest
  | .curr _ :: rest => sumVarAtoms g rest
  | .reg _ _ :: rest => sumVarAtoms g rest

/-- Count non-variable (`.curr` or `.reg`) atoms in `atoms`. -/
def nonVarCount {Gamma R X : Type} : List (OutAtom Gamma R X) -> Nat
  | [] => 0
  | .var _ :: rest => nonVarCount rest
  | .curr _ :: rest => nonVarCount rest + 1
  | .reg _ _ :: rest => nonVarCount rest + 1

/-- Express `sumVarAtoms g atoms` as a weighted sum over `vars` using `countVarInAtoms`. -/
theorem sumVarAtoms_eq_sum_count {Gamma R X : Type} [DecidableEq X] (vars : List X)
    (hnd : vars.Nodup) (hcov : forall x : X, LMem x vars) (g : X -> Nat) :
    forall atoms : List (OutAtom Gamma R X),
      sumVarAtoms g atoms = (vars.map (fun y => countVarInAtoms y atoms * g y)).sum
  | [] => by simp [sumVarAtoms, countVarInAtoms, sum_map_zero]
  | .curr _ :: rest => by
      simp only [sumVarAtoms, countVarInAtoms, List.filter_cons]
      exact sumVarAtoms_eq_sum_count vars hnd hcov g rest
  | .reg _ _ :: rest => by
      simp only [sumVarAtoms, countVarInAtoms, List.filter_cons]
      exact sumVarAtoms_eq_sum_count vars hnd hcov g rest
  | .var x :: rest => by
      simp only [sumVarAtoms]
      rw [sumVarAtoms_eq_sum_count vars hnd hcov g rest]
      have hcnt : forall y : X, countVarInAtoms y (.var x :: rest) * g y =
          (if x == y then g y else 0) + countVarInAtoms y rest * g y := by
        intro y; unfold countVarInAtoms; simp only [List.filter_cons]
        by_cases hxy : x = y
        . subst hxy
          simp only [beq_self_eq_true, ite_true, List.length_cons]
          rw [Nat.succ_mul, Nat.add_comm]
        . simp only [beq_false_of_ne hxy, Bool.false_eq_true, ite_false, Nat.zero_add]
      have hcongr : vars.map (fun y => countVarInAtoms y (.var x :: rest) * g y) =
          vars.map (fun y => (if x == y then g y else 0) + countVarInAtoms y rest * g y) :=
        List.map_congr_left (fun y _ => hcnt y)
      rw [hcongr, sum_map_add, sum_map_indicator g x vars hnd (hcov x)]

/-- Copyless summation bound: if each variable occurs at most once across `{ud x | x in vars}`,
    summing `sumVarAtoms g (ud x)` over `x in vars` is at most `(vars.map g).sum`. -/
theorem sum_sumVarAtoms_le_of_copyless {Gamma R X : Type} [DecidableEq X] (vars : List X)
    (hnd : vars.Nodup) (hcov : forall x : X, LMem x vars)
    (ud : X -> List (OutAtom Gamma R X))
    (hcopy : forall y : X, countVarInUpdate y vars ud <= 1) (g : X -> Nat) :
    (vars.map (fun x => sumVarAtoms g (ud x))).sum <= (vars.map g).sum := by
  have hrew : (vars.map (fun x => sumVarAtoms g (ud x))).sum =
      (vars.map (fun x => (vars.map (fun y => countVarInAtoms y (ud x) * g y)).sum)).sum := by
    congr 1; exact List.map_congr_left (fun x _ => sumVarAtoms_eq_sum_count vars hnd hcov g (ud x))
  rw [hrew, sum_map_swap]
  have hmul : forall y : X,
      (vars.map (fun x => countVarInAtoms y (ud x) * g y)).sum = countVarInUpdate y vars ud * g y := by
    intro y; unfold countVarInUpdate; rw [foldl_add_eq_add_sum_map, Nat.zero_add]
    clear hnd hcov hcopy hrew
    induction vars with
    | nil => simp
    | cons x xs ih => simp [List.map_cons, List.sum_cons, Nat.add_mul, ih]
  rw [List.map_congr_left (fun y _ => hmul y)]
  refine sum_map_le (fun y => countVarInUpdate y vars ud * g y) g (fun y => ?_) vars
  calc countVarInUpdate y vars ud * g y <= 1 * g y := Nat.mul_le_mul_right (g y) (hcopy y)
    _ = g y := Nat.one_mul (g y)

/-- `Proposition 33`: permuting the input data word permutes the reached SSRT valuation while
    preserving control state and step count. -/
theorem proposition33_runSSRT_perm {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (pi : DataPerm D) (u : Dataword Sigma D)
    {q : S.Q} {val : SSRTVal S.R S.X Gamma D} {n : Nat}
    (hrun : runSSRT S u = some (q, val, n)) :
    runSSRT S (permWord pi u) = some (q, permSSRTVal pi val, n) := by
  rw [runSSRT_perm, hrun]; rfl

/-- Any transduction implemented by `S` has a successful `runSSRT` configuration on every input. -/
theorem runSSRT_of_implements {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f)
    (u : Dataword Sigma D) :
    Exists fun q : S.Q => Exists fun val : SSRTVal S.R S.X Gamma D =>
      runSSRT S u = some (q, val, u.length) /\ evalSSRTOutput S u q val = some (f.run u) := by
  have hfull := himpl u
  unfold runSSRTFull at hfull
  cases hr : runSSRT S u with
  | none => simp only [hr] at hfull; cases hfull
  | some cfg =>
      cases cfg with | mk q rest =>
      cases rest with | mk val n =>
      simp only [hr] at hfull
      have hn : n = u.length := by simpa using runSSRTFrom_step_count S hr
      subst hn
      exact Exists.intro q (Exists.intro val (And.intro rfl hfull))

-- Reverse (snoc) induction on lists without Mathlib.
private theorem list_snoc_ind {alpha : Type} {P : List alpha -> Prop}
    (hnil : P []) (hsnoc : forall u a, P u -> P (u ++ [a])) : forall w : List alpha, P w := by
  intro w
  have hr : forall r : List alpha, P r.reverse := by
    intro r; induction r with
    | nil => exact hnil
    | cons a r ih => rw [List.reverse_cons]; exact hsnoc r.reverse a ih
  simpa using hr w.reverse

-- Inversion lemma for one appended step of `runSSRT`.
private theorem runSSRT_append_singleton_inv {Sigma Gamma D : Type} [DecidableEq Sigma]
    [DecidableEq D] (S : SSRT Sigma Gamma) (u : Dataword Sigma D) (sigma : Sigma) (d0 : D)
    {q : S.Q} {val : SSRTVal S.R S.X Gamma D} {n : Nat}
    (hrun : runSSRT S (u ++ [(sigma, d0)]) = some (q, val, n)) :
    Exists fun q0 : S.Q => Exists fun val0 : SSRTVal S.R S.X Gamma D =>
      Exists fun t : SSRTTransition Sigma Gamma S.Q S.R S.X =>
        runSSRT S u = some (q0, val0, u.length) /\
        findTransition S.transitions q0 sigma d0 val0.reg = some t /\
        allVarsDefinedB S.vars u.length d0 val0 t.ud = true /\
        q = t.dst /\ n = u.length + 1 /\
        (forall r : S.R, val.reg r = if memListB r t.assignRegs then some d0 else val0.reg r) /\
        (forall x : S.X, evalAtoms (u.length + 1) (some d0) val0 (t.ud x) = some (val.var x)) := by
  unfold runSSRT at hrun; rw [runSSRTFrom_append] at hrun
  cases hru : runSSRTFrom S (S.q0, initSSRTVal, 0) u with
  | none => simp only [hru] at hrun; cases hrun
  | some cfg0 =>
      cases cfg0 with | mk q0 rest0 =>
      cases rest0 with | mk val0 n0 =>
      simp only [hru, runSSRTFrom] at hrun
      have hn0 : n0 = u.length := by simpa using runSSRTFrom_step_count S hru
      subst hn0
      cases hst : stepSSRT S (q0, val0, u.length) (sigma, d0) with
      | none => simp only [hst] at hrun; cases hrun
      | some cfg1 =>
          simp only [hst, Option.some.injEq] at hrun; subst hrun
          unfold stepSSRT at hst
          cases hf : findTransition S.transitions q0 sigma d0 val0.reg with
          | none => simp only [hf] at hst; cases hst
          | some t =>
              simp only [hf] at hst
              cases hall : allVarsDefinedB S.vars u.length d0 val0 t.ud with
              | false => simp only [hall, Bool.false_eq_true, ite_false] at hst; cases hst
              | true =>
                  simp only [hall, ite_true, applyTransition, Option.some.injEq] at hst
                  have hq := (Prod.mk.inj hst).1
                  have hv := (Prod.mk.inj (Prod.mk.inj hst).2).1
                  have hn := (Prod.mk.inj (Prod.mk.inj hst).2).2
                  refine Exists.intro q0 (Exists.intro val0 (Exists.intro t
                    (And.intro hru (And.intro hf (And.intro hall
                      (And.intro hq.symm (And.intro hn.symm (And.intro ?_ ?_))))))))
                  . intro r; rw [<- hv]
                  . intro x; rw [<- hv]; dsimp only
                    have hdef := List.all_eq_true.mp hall x (S.mem_vars x)
                    cases hev : evalAtoms (u.length + 1) (some d0) val0 (t.ud x) with
                    | none => rw [hev] at hdef; cases hdef
                    | some out => rfl

-- Helper: origin and data-peeking invariant preserved by `evalAtoms`.
private theorem evalAtoms_origins_and_peeking {Sigma Gamma R X D : Type}
    {pos : Nat} {curData : Option D} {val : SSRTVal R X Gamma D} {w : Dataword Sigma D}
    (hcur : forall d, curData = some d -> Not (pos = 0) ->
      Exists fun s => w[pos - 1]? = some (s, d))
    (hreg : forall r d, val.reg r = some d ->
      Exists fun i => 1 <= i /\ i <= pos /\ Exists fun s => w[i - 1]? = some (s, d))
    (hvar : forall y g d o, LMem (g, d, o) (val.var y) ->
      1 <= o /\ o <= pos /\
      Exists fun i => 1 <= i /\ i <= o /\ Exists fun s => w[i - 1]? = some (s, d)) :
    forall (atoms : List (OutAtom Gamma R X)) (out : OriginWord Gamma D),
      evalAtoms pos curData val atoms = some out ->
      forall g d o, LMem (g, d, o) out ->
        1 <= o /\ o <= pos /\
        Exists fun i => 1 <= i /\ i <= o /\ Exists fun s => w[i - 1]? = some (s, d)
  | [], out, hev, _, _, _, hmem => by
      simp only [evalAtoms, Option.some.injEq] at hev; rw [<- hev] at hmem; cases hmem
  | a :: rest, out, hev, g, d, o, hmem => by
      simp only [evalAtoms] at hev
      cases hrest : evalAtoms pos curData val rest with
      | none => simp only [hrest] at hev; cases hev
      | some restOut =>
          simp only [hrest] at hev
          have ih := evalAtoms_origins_and_peeking hcur hreg hvar rest restOut hrest
          cases a with
          | var y =>
              simp only [Option.some.injEq] at hev; rw [<- hev] at hmem
              rcases List.mem_append.mp hmem with hm1 | hm2
              . exact hvar y g d o hm1
              . exact ih g d o hm2
          | curr g0 =>
              cases hc : curData with
              | none => simp only [hc] at hev; cases hev
              | some d0 =>
                  simp only [hc] at hev
                  by_cases hp0 : pos = 0
                  . simp only [hp0, ite_true] at hev; cases hev
                  . simp only [hp0, ite_false, Option.some.injEq] at hev; rw [<- hev] at hmem
                    rcases List.mem_cons.mp hmem with heq | hm2
                    . injection heq with _ hp; injection hp with hd_eq ho_eq
                      have hge1 : 1 <= pos := Nat.pos_of_ne_zero hp0
                      rw [hd_eq, ho_eq]
                      exact And.intro hge1 (And.intro (Nat.le_refl pos)
                        (Exists.intro pos (And.intro hge1 (And.intro (Nat.le_refl pos) (hcur d0 hc hp0)))))
                    . exact ih g d o hm2
          | reg g0 r =>
              cases hrg : val.reg r with
              | none => simp only [hrg] at hev; cases hev
              | some dr =>
                  simp only [hrg] at hev
                  by_cases hp0 : pos = 0
                  . simp only [hp0, ite_true] at hev; cases hev
                  . simp only [hp0, ite_false, Option.some.injEq] at hev; rw [<- hev] at hmem
                    rcases List.mem_cons.mp hmem with heq | hm2
                    . injection heq with _ hp; injection hp with hd_eq ho_eq
                      have hge1 : 1 <= pos := Nat.pos_of_ne_zero hp0
                      rw [hd_eq, ho_eq]
                      exact And.intro hge1 (And.intro (Nat.le_refl pos) (hreg r dr hrg))
                    . exact ih g d o hm2

/-- Origin and no-data-peeking invariant for every configuration reached by `runSSRT S w`. -/
theorem runSSRT_origins_and_peeking {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (w : Dataword Sigma D)
    {q : S.Q} {val : SSRTVal S.R S.X Gamma D} {n : Nat}
    (hrun : runSSRT S w = some (q, val, n)) :
    n = w.length /\
    (forall r d, val.reg r = some d ->
      Exists fun i => 1 <= i /\ i <= w.length /\ Exists fun s => w[i - 1]? = some (s, d)) /\
    (forall x g d o, LMem (g, d, o) (val.var x) ->
      1 <= o /\ o <= w.length /\
      Exists fun i => 1 <= i /\ i <= o /\ Exists fun s => w[i - 1]? = some (s, d)) := by
  refine list_snoc_ind (P := fun w => forall {q : S.Q} {val : SSRTVal S.R S.X Gamma D} {n : Nat},
      runSSRT S w = some (q, val, n) ->
      n = w.length /\
      (forall r d, val.reg r = some d ->
        Exists fun i => 1 <= i /\ i <= w.length /\ Exists fun s => w[i - 1]? = some (s, d)) /\
      (forall x g d o, LMem (g, d, o) (val.var x) ->
        1 <= o /\ o <= w.length /\
        Exists fun i => 1 <= i /\ i <= o /\ Exists fun s => w[i - 1]? = some (s, d))) ?_ ?_ w hrun
  . intro q val n hrun
    simp only [runSSRT, runSSRTFrom, Option.some.injEq] at hrun
    have hv := (Prod.mk.inj (Prod.mk.inj hrun).2).1
    have hn := (Prod.mk.inj (Prod.mk.inj hrun).2).2
    subst hv; subst hn
    exact And.intro rfl (And.intro (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h))
  . intro u sd ih q val n hrun
    cases sd with | mk sigma d0 =>
    cases runSSRT_append_singleton_inv S u sigma d0 hrun with | intro q0 hq0 =>
    cases hq0 with | intro val0 hv0 =>
    cases hv0 with | intro t ht =>
    have hih := ih ht.1
    have hlen : (u ++ [(sigma, d0)]).length = u.length + 1 := by simp
    have hlift : forall i s e, 1 <= i -> i <= u.length -> u[i - 1]? = some (s, e) ->
        (u ++ [(sigma, d0)])[i - 1]? = some (s, e) := fun i s e h1 h2 hs => by
      rw [List.getElem?_append_left (Nat.lt_of_lt_of_le (Nat.sub_lt h1 Nat.zero_lt_one) h2)]; exact hs
    have hlast : (u ++ [(sigma, d0)])[u.length]? = some (sigma, d0) := by
      rw [List.getElem?_append_right (Nat.le_refl u.length), Nat.sub_self]; rfl
    refine And.intro (ht.2.2.2.2.1.trans hlen.symm) (And.intro ?_ ?_)
    . intro r d hrg
      rw [ht.2.2.2.2.2.1 r] at hrg
      cases hm : memListB r t.assignRegs with
      | true =>
          simp only [hm, ite_true, Option.some.injEq] at hrg; subst hrg
          exact Exists.intro (u.length + 1)
            (And.intro (Nat.succ_le_succ (Nat.zero_le _))
              (And.intro (by rw [hlen]; exact Nat.le_refl _) (Exists.intro sigma hlast)))
      | false =>
          simp only [hm, Bool.false_eq_true, ite_false] at hrg
          cases hih.2.1 r d hrg with | intro i hi =>
          cases hi.2.2 with | intro s hs =>
          exact Exists.intro i (And.intro hi.1
            (And.intro (Nat.le_trans hi.2.1 (by rw [hlen]; exact Nat.le_succ _))
              (Exists.intro s (hlift i s d hi.1 hi.2.1 hs))))
    . intro x g d o hmem
      rw [hlen]
      exact evalAtoms_origins_and_peeking (w := u ++ [(sigma, d0)]) (pos := u.length + 1)
        (fun d1 hd1 _ => by injection hd1 with hdeq; subst hdeq; exact Exists.intro sigma hlast)
        (fun r1 dr1 hrg1 => by
          cases hih.2.1 r1 dr1 hrg1 with | intro i hi =>
          cases hi.2.2 with | intro s hs =>
          exact Exists.intro i (And.intro hi.1 (And.intro (Nat.le_trans hi.2.1 (Nat.le_succ _))
            (Exists.intro s (hlift i s dr1 hi.1 hi.2.1 hs)))))
        (fun y1 g1 d1 o1 hm1 => by
          have h1 := hih.2.2 y1 g1 d1 o1 hm1
          cases h1.2.2 with | intro i hi =>
          cases hi.2.2 with | intro s hs =>
          exact And.intro h1.1 (And.intro (Nat.le_trans h1.2.1 (Nat.le_succ _))
            (Exists.intro i (And.intro hi.1 (And.intro hi.2.1
              (Exists.intro s (hlift i s d1 hi.1 (Nat.le_trans hi.2.1 h1.2.1) hs)))))))
        (t.ud x) (val.var x) (ht.2.2.2.2.2.2 x) g d o hmem

/-- Every defined register value after `runSSRT S w` occurs in `dataVals w`. -/
theorem runSSRT_reg_mem_dataVals {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) {w : Dataword Sigma D} {q : S.Q} {val : SSRTVal S.R S.X Gamma D}
    {n : Nat} (hrun : runSSRT S w = some (q, val, n)) {r : S.R} {d : D}
    (hreg : val.reg r = some d) : LMem d (dataVals w) := by
  cases (runSSRT_origins_and_peeking S w hrun).2.1 r d hreg with | intro i hi =>
  cases hi.2.2 with | intro s hs =>
  have hlt : i - 1 < w.length := Nat.lt_of_lt_of_le (Nat.sub_lt hi.1 Nat.zero_lt_one) hi.2.1
  rw [List.getElem?_eq_getElem hlt] at hs; injection hs with hpair
  exact List.mem_map.mpr (Exists.intro (s, d) (And.intro (by rw [<- hpair]; exact List.getElem_mem hlt) rfl))

/-- Every SSRT-implemented transduction is permutation-invariant. -/
theorem ssrt_permInvariant {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f) :
    PermInvariant f := by
  intro pi w
  have h1 := himpl (permWord pi w)
  rw [runSSRTFull_perm S pi w, himpl w] at h1
  exact Option.some.inj h1.symm

/-- Every SSRT-implemented transduction is without data peeking. -/
theorem ssrt_withoutDataPeeking {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f) :
    WithoutDataPeeking f := by
  intro w g d o hmem
  cases runSSRT_of_implements himpl w with | intro q hq =>
  cases hq with | intro val hval =>
  have hinv := runSSRT_origins_and_peeking S w hval.1
  have hout := hval.2; unfold evalSSRTOutput at hout
  cases hso : S.output q with
  | none => simp only [hso] at hout; cases hout
  | some atoms =>
      simp only [hso] at hout
      exact (evalAtoms_origins_and_peeking (w := w) (pos := w.length)
        (fun d0 hd0 hne => by
          cases hl : w.getLast? with
          | none => exact absurd (by rw [List.getLast?_eq_none_iff.mp hl]; rfl) hne
          | some sd =>
              simp only [hl, Option.map_some, Option.some.injEq] at hd0; subst hd0
              exact Exists.intro sd.1 (by rw [<- List.getLast?_eq_getElem?]; exact hl))
        hinv.2.1 hinv.2.2 atoms (f.run w) hout g d o hmem).2.2

/-- `Proposition 34`: every SSRT-implemented transduction is permutation-invariant and without
    data peeking. -/
theorem proposition34_ssrt_perm_and_no_peeking {Sigma Gamma D : Type} [DecidableEq Sigma]
    [DecidableEq D] {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D}
    (himpl : SSRTImplements S f) : PermInvariant f /\ WithoutDataPeeking f :=
  And.intro (ssrt_permInvariant himpl) (ssrt_withoutDataPeeking himpl)

private theorem originCount_append {Gamma D : Type} (o : Nat) (xs ys : OriginWord Gamma D) :
    originCount o (xs ++ ys) = originCount o xs + originCount o ys := by
  simp [originCount, List.filter_append, List.length_append]

private theorem originCount_cons {Gamma D : Type} (o : Nat) (g : Gamma) (d : D) (pos : Nat)
    (rest : OriginWord Gamma D) :
    originCount o ((g, d, pos) :: rest) = (if pos = o then 1 else 0) + originCount o rest := by
  unfold originCount; simp only [List.filter_cons]
  by_cases h : pos = o
  . simp only [h, beq_self_eq_true, ite_true, List.length_cons, Nat.add_comm]
  . simp only [beq_false_of_ne h, Bool.false_eq_true, h, ite_false, Nat.zero_add]

private theorem originCount_evalAtoms {Gamma R X D : Type} (o pos : Nat) (curData : Option D)
    (val : SSRTVal R X Gamma D) :
    forall (atoms : List (OutAtom Gamma R X)) (out : OriginWord Gamma D),
      evalAtoms pos curData val atoms = some out ->
      originCount o out =
        (if pos = o then nonVarCount atoms else 0) +
          sumVarAtoms (fun y => originCount o (val.var y)) atoms
  | [], out, hev => by
      simp only [evalAtoms, Option.some.injEq] at hev; subst hev
      by_cases h : pos = o <;> simp [originCount, nonVarCount, sumVarAtoms, h]
  | a :: rest, out, hev => by
      simp only [evalAtoms] at hev
      cases hrest : evalAtoms pos curData val rest with
      | none => simp only [hrest] at hev; cases hev
      | some restOut =>
          simp only [hrest] at hev
          have ih := originCount_evalAtoms o pos curData val rest restOut hrest
          cases a with
          | var y =>
              simp only [Option.some.injEq] at hev; subst hev
              rw [originCount_append, ih]; simp only [nonVarCount, sumVarAtoms]; rw [Nat.add_left_comm]
          | curr g0 =>
              cases hc : curData with
              | none => simp only [hc] at hev; cases hev
              | some d0 =>
                  simp only [hc] at hev
                  by_cases hp0 : pos = 0
                  . simp only [hp0, ite_true] at hev; cases hev
                  . simp only [hp0, ite_false, Option.some.injEq] at hev; subst hev
                    rw [originCount_cons, ih]; simp only [nonVarCount, sumVarAtoms]
                    by_cases hpo : pos = o
                    . simp only [hpo, ite_true]; rw [<- Nat.add_assoc, Nat.add_comm 1]
                    . simp only [hpo, ite_false, Nat.zero_add]
          | reg g0 r =>
              cases hrg : val.reg r with
              | none => simp only [hrg] at hev; cases hev
              | some dr =>
                  simp only [hrg] at hev
                  by_cases hp0 : pos = 0
                  . simp only [hp0, ite_true] at hev; cases hev
                  . simp only [hp0, ite_false, Option.some.injEq] at hev; subst hev
                    rw [originCount_cons, ih]; simp only [nonVarCount, sumVarAtoms]
                    by_cases hpo : pos = o
                    . simp only [hpo, ite_true]; rw [<- Nat.add_assoc, Nat.add_comm 1]
                    . simp only [hpo, ite_false, Nat.zero_add]

private def maxTransFresh {Sigma Gamma : Type} (S : SSRT Sigma Gamma) : Nat :=
  S.transitions.foldr (fun t acc => max (S.vars.map (fun x => nonVarCount (t.ud x))).sum acc) 0

private def maxOutputFresh {Sigma Gamma : Type} (S : SSRT Sigma Gamma) : Nat :=
  S.states.foldr
    (fun q acc => max (match S.output q with | some atoms => nonVarCount atoms | none => 0) acc) 0

private def totalVarOriginCount {Sigma Gamma D : Type} (S : SSRT Sigma Gamma) (o : Nat)
    (val : SSRTVal S.R S.X Gamma D) : Nat :=
  (S.vars.map (fun x => originCount o (val.var x))).sum

private theorem originCount_eq_zero_of_lt {Gamma D : Type} {o m : Nat} (hlt : m < o)
    (out : OriginWord Gamma D) (hb : forall g d p, LMem (g, d, p) out -> p <= m) :
    originCount o out = 0 := by
  unfold originCount
  have hnil : out.filter (fun t => t.2.2 == o) = [] := List.filter_eq_nil_iff.mpr (fun t ht => by
    have hne : Not (t.2.2 = o) := Nat.ne_of_lt (Nat.lt_of_le_of_lt (hb t.1 t.2.1 t.2.2 ht) hlt)
    simp [beq_false_of_ne hne])
  rw [hnil]; rfl

private theorem runSSRT_totalVarOriginCount_le {Sigma Gamma D : Type} [DecidableEq Sigma]
    [DecidableEq D] (S : SSRT Sigma Gamma) (w : Dataword Sigma D)
    {q : S.Q} {val : SSRTVal S.R S.X Gamma D} {n : Nat}
    (hrun : runSSRT S w = some (q, val, n)) :
    forall o : Nat, totalVarOriginCount S o val <= maxTransFresh S := by
  refine list_snoc_ind (P := fun w => forall {q : S.Q} {val : SSRTVal S.R S.X Gamma D} {n : Nat},
      runSSRT S w = some (q, val, n) -> forall o : Nat, totalVarOriginCount S o val <= maxTransFresh S)
    ?_ ?_ w hrun
  . intro q val n hrun o
    simp only [runSSRT, runSSRTFrom, Option.some.injEq] at hrun
    have hv := (Prod.mk.inj (Prod.mk.inj hrun).2).1; subst hv
    unfold totalVarOriginCount
    have hc : S.vars.map (fun x => originCount o ((initSSRTVal : SSRTVal S.R S.X Gamma D).var x)) =
        S.vars.map (fun _ => 0) :=
      List.map_congr_left (fun _ _ => rfl)
    rw [hc, sum_map_zero]
    exact Nat.zero_le _
  . intro u sd ih q val n hrun o
    cases sd with | mk sigma d0 =>
    cases runSSRT_append_singleton_inv S u sigma d0 hrun with | intro q0 hq0 =>
    cases hq0 with | intro val0 hv0 =>
    cases hv0 with | intro t ht =>
    have htmem : LMem t S.transitions := (findTransition_mem_iff ht.2.1).1
    have hinv0 := runSSRT_origins_and_peeking S u ht.1
    unfold totalVarOriginCount
    have hcongr : S.vars.map (fun x => originCount o (val.var x)) =
        S.vars.map (fun x => (if u.length + 1 = o then nonVarCount (t.ud x) else 0) +
          sumVarAtoms (fun y => originCount o (val0.var y)) (t.ud x)) :=
      List.map_congr_left (fun x _ =>
        originCount_evalAtoms o (u.length + 1) (some d0) val0 (t.ud x) (val.var x) (ht.2.2.2.2.2.2 x))
    rw [hcongr, sum_map_add]
    by_cases ho : u.length + 1 = o
    . have hsum_zero : (S.vars.map (fun x =>
          sumVarAtoms (fun y => originCount o (val0.var y)) (t.ud x))).sum = 0 := by
        have hle0 := sum_sumVarAtoms_le_of_copyless S.vars S.vars_nodup S.mem_vars
          t.ud (fun y => S.transitions_copyless t y htmem) (fun y => originCount o (val0.var y))
        have hr0 : (S.vars.map (fun y => originCount o (val0.var y))).sum = 0 := by
          have hc0 : S.vars.map (fun y => originCount o (val0.var y)) = S.vars.map (fun _ => 0) :=
            List.map_congr_left (fun y _ =>
              originCount_eq_zero_of_lt (m := u.length) (by rw [<- ho]; exact Nat.lt_succ_self _)
                (val0.var y) (fun g1 d1 p1 hm1 => (hinv0.2.2 y g1 d1 p1 hm1).2.1))
          rw [hc0, sum_map_zero]
        rw [hr0] at hle0; exact Nat.le_zero.mp hle0
      have hc1 : S.vars.map (fun x => if u.length + 1 = o then nonVarCount (t.ud x) else 0) =
          S.vars.map (fun x => nonVarCount (t.ud x)) :=
        List.map_congr_left (fun x _ => by simp only [ho, ite_true])
      rw [hsum_zero, Nat.add_zero, hc1]
      exact le_foldr_max_map (fun tr => (S.vars.map (fun x => nonVarCount (tr.ud x))).sum)
        S.transitions t htmem
    . have hc2 : S.vars.map (fun x => if u.length + 1 = o then nonVarCount (t.ud x) else 0) =
          S.vars.map (fun _ => 0) :=
        List.map_congr_left (fun x _ => by simp only [ho, ite_false])
      rw [hc2, sum_map_zero, Nat.zero_add]
      exact Nat.le_trans (sum_sumVarAtoms_le_of_copyless S.vars S.vars_nodup S.mem_vars
        t.ud (fun y => S.transitions_copyless t y htmem) (fun y => originCount o (val0.var y)))
        (ih ht.1 o)

/-- Every SSRT-implemented transduction has linear blow-up, with explicit bound
    `maxOutputFresh S + maxTransFresh S`. -/
theorem ssrt_linearBlowup {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f) :
    LinearBlowup f := by
  refine Exists.intro (maxOutputFresh S + maxTransFresh S) (fun w o => ?_)
  cases runSSRT_of_implements himpl w with | intro q hq =>
  cases hq with | intro val hval =>
  have hout := hval.2; unfold evalSSRTOutput at hout
  cases hso : S.output q with
  | none => simp only [hso] at hout; cases hout
  | some atoms =>
      simp only [hso] at hout
      rw [originCount_evalAtoms o w.length (w.getLast?.map Prod.snd) val atoms (f.run w) hout]
      have h1 : (if w.length = o then nonVarCount atoms else 0) <= maxOutputFresh S := by
        by_cases hwo : w.length = o
        . simp only [hwo, ite_true]
          have hqle := le_foldr_max_map
            (fun q0 => match S.output q0 with | some as => nonVarCount as | none => 0)
            S.states q (S.mem_states q)
          rwa [hso] at hqle
        . simp only [hwo, ite_false]; exact Nat.zero_le _
      have h2 : sumVarAtoms (fun y => originCount o (val.var y)) atoms <= maxTransFresh S := by
        rw [sumVarAtoms_eq_sum_count S.vars S.vars_nodup S.mem_vars]
        refine Nat.le_trans ?_ (runSSRT_totalVarOriginCount_le S w hval.1 o)
        unfold totalVarOriginCount
        refine sum_map_le _ _ (fun y => ?_) S.vars
        calc countVarInAtoms y atoms * originCount o (val.var y)
          _ <= 1 * originCount o (val.var y) := Nat.mul_le_mul_right _ (S.output_copyless q atoms y hso)
          _ = originCount o (val.var y) := Nat.one_mul _
      exact Nat.add_le_add h1 h2

end SSRTBasicProperties

/-! ## Section 2: Symbolic Suffix Execution and Factored Skeletons -/

section SSRTSymbolicExecution

/-- Symbolic output atom produced during suffix execution from a checkpoint configuration. -/
inductive SymAtom (Gamma X D : Type) : Type where
  -- Splice the pre-checkpoint contents of variable `x`.
  | initVar (x : X)
  -- Emit `(g, d, n0 + relPos)` generated at relative suffix position `relPos`.
  | fresh (g : Gamma) (d : D) (relPos : Nat)
  deriving DecidableEq, Repr

/-- Instantiate a single symbolic atom at checkpoint `(n0, var0)`. -/
def instSymAtom {Gamma X D : Type} (n0 : Nat) (var0 : X -> OriginWord Gamma D) :
    SymAtom Gamma X D -> OriginWord Gamma D
  | .initVar x => var0 x
  | .fresh g d relPos => [(g, d, n0 + relPos)]

/-- Instantiate a symbolic atom list at checkpoint `(n0, var0)`. -/
def instSymAtoms {Gamma X D : Type} (n0 : Nat) (var0 : X -> OriginWord Gamma D)
    (sas : List (SymAtom Gamma X D)) : OriginWord Gamma D :=
  sas.flatMap (instSymAtom n0 var0)

/-- Apply a data permutation `pi` to fresh data values inside a symbolic atom. -/
def permSymAtom {Gamma X D : Type} (pi : DataPerm D) : SymAtom Gamma X D -> SymAtom Gamma X D
  | .initVar x => .initVar x
  | .fresh g d relPos => .fresh g (pi.toFun d) relPos

/-- Initial symbolic variable valuation mapping each variable `x` to `[.initVar x]`. -/
def initSymVar {Gamma X D : Type} : X -> List (SymAtom Gamma X D) :=
  fun x => [.initVar x]

/-- Symbolically evaluate an `OutAtom` list at relative step `relPos`. -/
def symEvalAtoms {Gamma R X D : Type} (relPos : Nat) (curData : Option D)
    (reg : R -> Option D) (svar : X -> List (SymAtom Gamma X D)) :
    List (OutAtom Gamma R X) -> Option (List (SymAtom Gamma X D))
  | [] => some []
  | a :: rest =>
      match symEvalAtoms relPos curData reg svar rest with
      | none => none
      | some restOut =>
          match a with
          | .var y => some (svar y ++ restOut)
          | .curr g =>
              match curData with
              | none => none
              | some d => if relPos = 0 then none else some (.fresh g d relPos :: restOut)
          | .reg g r =>
              match reg r with
              | none => none
              | some dr => if relPos = 0 then none else some (.fresh g dr relPos :: restOut)

/-- Check that every `ud x` (`x in vars`) evaluates symbolically to `some`. -/
def symAllVarsDefinedB {Gamma R X D : Type} (vars : List X) (k : Nat) (d : D)
    (reg : R -> Option D) (svar : X -> List (SymAtom Gamma X D))
    (ud : X -> List (OutAtom Gamma R X)) : Bool :=
  vars.all (fun x => (symEvalAtoms (k + 1) (some d) reg svar (ud x)).isSome)

/-- Execute one symbolic SSRT step on `(q, reg, svar, k)` reading `(sigma, d)`. -/
def symStep {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D]
    (st : Prod S.Q (Prod (S.R -> Option D) (Prod (S.X -> List (SymAtom Gamma S.X D)) Nat)))
    (sd : Prod Sigma D) :
    Option (Prod S.Q (Prod (S.R -> Option D) (Prod (S.X -> List (SymAtom Gamma S.X D)) Nat))) :=
  match findTransition S.transitions st.1 sd.1 sd.2 st.2.1 with
  | none => none
  | some t =>
      if symAllVarsDefinedB S.vars st.2.2.2 sd.2 st.2.1 st.2.2.1 t.ud then
        let reg' : S.R -> Option D := fun r => if memListB r t.assignRegs then some sd.2 else st.2.1 r
        let svar' : S.X -> List (SymAtom Gamma S.X D) := fun x =>
          match symEvalAtoms (st.2.2.2 + 1) (some sd.2) st.2.1 st.2.2.1 (t.ud x) with
          | some o => o
          | none => []
        some (t.dst, reg', svar', st.2.2.2 + 1)
      else none

/-- Symbolically execute `S` over a suffix `v` starting from symbolic state `st`. -/
def symRunFrom {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] :
    Prod S.Q (Prod (S.R -> Option D) (Prod (S.X -> List (SymAtom Gamma S.X D)) Nat)) ->
      Dataword Sigma D ->
      Option (Prod S.Q (Prod (S.R -> Option D) (Prod (S.X -> List (SymAtom Gamma S.X D)) Nat)))
  | st, [] => some st
  | st, sd :: rest =>
      match symStep S st sd with
      | none => none
      | some st' => symRunFrom S st' rest

/-- Record the exact sequence of transitions executed by `S` reading `v` from `(q, reg)`. -/
def symTrace {Sigma Gamma : Type} [DecidableEq Sigma] (S : SSRT Sigma Gamma)
    {D : Type} [DecidableEq D] :
    S.Q -> (S.R -> Option D) -> Dataword Sigma D ->
      Option (List (SSRTTransition Sigma Gamma S.Q S.R S.X))
  | _, _, [] => some []
  | q, reg, sd :: rest =>
      match findTransition S.transitions q sd.1 sd.2 reg with
      | none => none
      | some t =>
          let reg' : S.R -> Option D := fun r => if memListB r t.assignRegs then some sd.2 else reg r
          match symTrace S t.dst reg' rest with
          | none => none
          | some ts => some (t :: ts)

/-- Symbolically evaluate `S.output q` for a suffix `v` at relative position `v.length`. -/
def symEvalOutput {Sigma Gamma D : Type} (S : SSRT Sigma Gamma) (v : Dataword Sigma D)
    (q : S.Q) (reg : S.R -> Option D) (svar : S.X -> List (SymAtom Gamma S.X D)) :
    Option (List (SymAtom Gamma S.X D)) :=
  match S.output q with
  | none => none
  | some atoms => symEvalAtoms v.length (v.getLast?.map Prod.snd) reg svar atoms

/-- Full symbolic output template generated by running `S` from `(q, reg)` on suffix `v`. -/
def symTemplate {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (q : S.Q) (reg : S.R -> Option D) (v : Dataword Sigma D) :
    Option (List (SymAtom Gamma S.X D)) :=
  match symRunFrom S (q, reg, initSymVar, 0) v with
  | none => none
  | some (q', reg', svar', _) => symEvalOutput S v q' reg' svar'

private theorem instSymAtoms_append {Gamma X D : Type} (n0 : Nat)
    (var0 : X -> OriginWord Gamma D) (xs ys : List (SymAtom Gamma X D)) :
    instSymAtoms n0 var0 (xs ++ ys) = instSymAtoms n0 var0 xs ++ instSymAtoms n0 var0 ys := by
  simp [instSymAtoms, List.flatMap_append]

/-- Soundness of `symEvalAtoms` relative to `evalAtoms` whenever `relPos >= 1`. -/
theorem evalAtoms_eq_symEvalAtoms {Gamma R X D : Type} (n0 relPos : Nat) (hrel : Not (relPos = 0))
    (curData : Option D) (reg : R -> Option D) (svar : X -> List (SymAtom Gamma X D))
    (var0 : X -> OriginWord Gamma D) :
    forall atoms : List (OutAtom Gamma R X),
      evalAtoms (n0 + relPos) curData
        { reg := reg, var := fun x => instSymAtoms n0 var0 (svar x) } atoms =
      Option.map (instSymAtoms n0 var0) (symEvalAtoms relPos curData reg svar atoms)
  | [] => rfl
  | a :: rest => by
      have hsum_ne : Not (n0 + relPos = 0) := fun h0 => hrel (Nat.eq_zero_of_add_eq_zero_left h0)
      simp only [evalAtoms, symEvalAtoms, evalAtoms_eq_symEvalAtoms n0 relPos hrel curData reg svar var0 rest]
      cases symEvalAtoms relPos curData reg svar rest with
      | none => rfl
      | some restOut =>
          simp only [Option.map_some]
          cases a with
          | var y => simp [instSymAtoms_append]
          | curr g =>
              dsimp only; cases curData with
              | none => rfl
              | some d =>
                  simp only [hrel, hsum_ne, ite_false, Option.map_some, instSymAtoms, instSymAtom,
                    List.flatMap_cons, List.singleton_append]
          | reg g r =>
              dsimp only; cases reg r with
              | none => rfl
              | some dr =>
                  simp only [hrel, hsum_ne, ite_false, Option.map_some, instSymAtoms, instSymAtom,
                    List.flatMap_cons, List.singleton_append]

/-- Soundness of `symStep` relative to `stepSSRT`. -/
theorem stepSSRT_eq_symStep {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (n0 k : Nat) (q : S.Q) (reg : S.R -> Option D)
    (svar : S.X -> List (SymAtom Gamma S.X D)) (var0 : S.X -> OriginWord Gamma D)
    (sd : Prod Sigma D) :
    stepSSRT S (q, { reg := reg, var := fun x => instSymAtoms n0 var0 (svar x) }, n0 + k) sd =
      Option.map
        (fun r => (r.1, { reg := r.2.1, var := fun x => instSymAtoms n0 var0 (r.2.2.1 x) }, n0 + r.2.2.2))
        (symStep S (q, reg, svar, k) sd) := by
  unfold stepSSRT symStep
  cases findTransition S.transitions q sd.1 sd.2 reg with
  | none => rfl
  | some t =>
      dsimp only
      have hev_x : forall x, evalAtoms (n0 + k + 1) (some sd.2)
          { reg := reg, var := fun z => instSymAtoms n0 var0 (svar z) } (t.ud x) =
          Option.map (instSymAtoms n0 var0) (symEvalAtoms (k + 1) (some sd.2) reg svar (t.ud x)) := fun x => by
        rw [Nat.add_assoc]; exact evalAtoms_eq_symEvalAtoms n0 (k + 1) (Nat.succ_ne_zero k) _ _ _ _ _
      have hall : allVarsDefinedB S.vars (n0 + k) sd.2
          { reg := reg, var := fun x => instSymAtoms n0 var0 (svar x) } t.ud =
          symAllVarsDefinedB S.vars k sd.2 reg svar t.ud := by
        unfold allVarsDefinedB symAllVarsDefinedB; congr 1; funext x
        rw [hev_x x]; cases symEvalAtoms (k + 1) (some sd.2) reg svar (t.ud x) <;> rfl
      rw [hall]
      cases hb : symAllVarsDefinedB S.vars k sd.2 reg svar t.ud with
      | true =>
          simp only [ite_true, applyTransition, Option.map_some, Option.some.injEq]
          refine Prod.ext rfl (Prod.ext ?_ (Nat.add_assoc n0 k 1))
          dsimp only; congr 1; funext x; rw [hev_x x]
          cases symEvalAtoms (k + 1) (some sd.2) reg svar (t.ud x) <;> rfl
      | false => simp only [Bool.false_eq_true, ite_false, Option.map_none]

/-- Soundness of `symRunFrom` relative to `runSSRTFrom`. -/
theorem runSSRTFrom_eq_symRunFrom {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (n0 : Nat) (var0 : S.X -> OriginWord Gamma D) :
    forall (v : Dataword Sigma D) (q : S.Q) (reg : S.R -> Option D)
      (svar : S.X -> List (SymAtom Gamma S.X D)) (k : Nat),
      runSSRTFrom S (q, { reg := reg, var := fun x => instSymAtoms n0 var0 (svar x) }, n0 + k) v =
        Option.map
          (fun r => (r.1, { reg := r.2.1, var := fun x => instSymAtoms n0 var0 (r.2.2.1 x) }, n0 + r.2.2.2))
          (symRunFrom S (q, reg, svar, k) v)
  | [], _, _, _, _ => rfl
  | sd :: rest, q, reg, svar, k => by
      simp only [runSSRTFrom, symRunFrom, stepSSRT_eq_symStep S n0 k q reg svar var0 sd]
      cases symStep S (q, reg, svar, k) sd with
      | none => rfl
      | some st' =>
          simp only [Option.map_some]
          exact runSSRTFrom_eq_symRunFrom S n0 var0 rest st'.1 st'.2.1 st'.2.2.1 st'.2.2.2

private theorem getLast?_append_ne_nil {alpha : Type} (v : List alpha) (hv : Not (v = [])) :
    forall u : List alpha, (u ++ v).getLast? = v.getLast?
  | [] => rfl
  | x :: u => by
      have ih := getLast?_append_ne_nil v hv u
      rw [List.cons_append, List.getLast?_cons, ih]
      cases hv' : v.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hv') hv
      | some _ => rfl

/-- Non-empty suffix execution theorem: when `runSSRT S u = some (q, val, u.length)` and `v != []`,
    `runSSRTFull S (u ++ v)` equals `instSymAtoms u.length val.var` applied to `symTemplate`. -/
theorem runSSRTFull_append_eq_symTemplate {Sigma Gamma D : Type} [DecidableEq Sigma]
    [DecidableEq D] (S : SSRT Sigma Gamma) {u v : Dataword Sigma D} (hv : Not (v = []))
    {q : S.Q} {val : SSRTVal S.R S.X Gamma D}
    (hrun : runSSRT S u = some (q, val, u.length)) :
    runSSRTFull S (u ++ v) =
      Option.map (instSymAtoms u.length val.var) (symTemplate S q val.reg v) := by
  have hval_init : SSRTVal.mk val.reg (fun x => instSymAtoms u.length val.var (initSymVar x)) = val := by
    cases val; congr 1; funext x; simp [initSymVar, instSymAtoms, instSymAtom]
  unfold runSSRTFull symTemplate
  have hrun_uv : runSSRT S (u ++ v) =
      Option.map
        (fun r => (r.1, { reg := r.2.1, var := fun x => instSymAtoms u.length val.var (r.2.2.1 x) },
          u.length + r.2.2.2))
        (symRunFrom S (q, val.reg, initSymVar, 0) v) := by
    unfold runSSRT at hrun |-; rw [runSSRTFrom_append, hrun]
    have hsim := runSSRTFrom_eq_symRunFrom S u.length val.var v q val.reg initSymVar 0
    rwa [Nat.add_zero, hval_init] at hsim
  rw [hrun_uv]
  cases symRunFrom S (q, val.reg, initSymVar, 0) v with
  | none => rfl
  | some r =>
      cases r with | mk q' rest => cases rest with | mk reg' rest2 => cases rest2 with | mk svar' k' =>
      simp only [Option.map_some, evalSSRTOutput, symEvalOutput]
      cases S.output q' with
      | none => rfl
      | some atoms =>
          dsimp only
          have hvlen : Not (v.length = 0) := fun h0 => hv (List.eq_nil_of_length_eq_zero h0)
          rw [List.length_append, getLast?_append_ne_nil v hv u]
          exact evalAtoms_eq_symEvalAtoms u.length v.length hvlen _ reg' svar' val.var atoms

private theorem symEvalAtoms_perm {Gamma R X D : Type} (pi : DataPerm D) (relPos : Nat)
    (curData : Option D) (reg : R -> Option D) (svar : X -> List (SymAtom Gamma X D)) :
    forall atoms : List (OutAtom Gamma R X),
      symEvalAtoms relPos (Option.map pi.toFun curData)
        (fun r => Option.map pi.toFun (reg r))
        (fun x => (svar x).map (permSymAtom pi)) atoms =
      Option.map (List.map (permSymAtom pi)) (symEvalAtoms relPos curData reg svar atoms)
  | [] => rfl
  | a :: rest => by
      simp only [symEvalAtoms, symEvalAtoms_perm pi relPos curData reg svar rest]
      cases symEvalAtoms relPos curData reg svar rest with
      | none => rfl
      | some restOut =>
          simp only [Option.map_some]
          cases a with
          | var y => simp [List.map_append]
          | curr g =>
              dsimp only; cases curData with
              | none => rfl
              | some d => by_cases h0 : relPos = 0 <;> simp [h0, permSymAtom]
          | reg g r =>
              dsimp only; cases reg r with
              | none => rfl
              | some dr => by_cases h0 : relPos = 0 <;> simp [h0, permSymAtom]

/-- Equivariance of `symStep` under data permutation `pi`. -/
theorem symStep_perm {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (pi : DataPerm D) (q : S.Q) (reg : S.R -> Option D)
    (svar : S.X -> List (SymAtom Gamma S.X D)) (k : Nat) (sd : Prod Sigma D) :
    symStep S (q, fun r => Option.map pi.toFun (reg r),
        fun x => (svar x).map (permSymAtom pi), k) (sd.1, pi.toFun sd.2) =
      Option.map
        (fun r => (r.1, fun r0 => Option.map pi.toFun (r.2.1 r0),
          fun x => (r.2.2.1 x).map (permSymAtom pi), r.2.2.2))
        (symStep S (q, reg, svar, k) sd) := by
  unfold symStep; rw [findTransition_perm]
  cases findTransition S.transitions q sd.1 sd.2 reg with
  | none => rfl
  | some t =>
      dsimp only
      have hp_x : forall x, symEvalAtoms (k + 1) (some (pi.toFun sd.2))
          (fun r => Option.map pi.toFun (reg r)) (fun z => (svar z).map (permSymAtom pi)) (t.ud x) =
          Option.map (List.map (permSymAtom pi)) (symEvalAtoms (k + 1) (some sd.2) reg svar (t.ud x)) :=
        fun x => symEvalAtoms_perm pi (k + 1) (some sd.2) reg svar (t.ud x)
      have hall : symAllVarsDefinedB S.vars k (pi.toFun sd.2) (fun r => Option.map pi.toFun (reg r))
          (fun x => (svar x).map (permSymAtom pi)) t.ud =
          symAllVarsDefinedB S.vars k sd.2 reg svar t.ud := by
        unfold symAllVarsDefinedB; congr 1; funext x
        rw [hp_x x]; cases symEvalAtoms (k + 1) (some sd.2) reg svar (t.ud x) <;> rfl
      rw [hall]
      cases hb : symAllVarsDefinedB S.vars k sd.2 reg svar t.ud with
      | true =>
          simp only [ite_true, Option.map_some, Option.some.injEq]
          refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
          . funext r; cases hm : memListB r t.assignRegs with
            | true => simp only [hm, ite_true, Option.map_some]
            | false => simp only [hm, Bool.false_eq_true, ite_false]
          . funext x; dsimp only; rw [hp_x x]; cases symEvalAtoms (k + 1) (some sd.2) reg svar (t.ud x) <;> rfl
      | false => simp only [Bool.false_eq_true, ite_false, Option.map_none]

/-- Equivariance of `symRunFrom` under data permutation `pi`. -/
theorem symRunFrom_perm {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (pi : DataPerm D) :
    forall (v : Dataword Sigma D) (q : S.Q) (reg : S.R -> Option D)
      (svar : S.X -> List (SymAtom Gamma S.X D)) (k : Nat),
      symRunFrom S (q, fun r => Option.map pi.toFun (reg r),
          fun x => (svar x).map (permSymAtom pi), k) (permWord pi v) =
        Option.map
          (fun r => (r.1, fun r0 => Option.map pi.toFun (r.2.1 r0),
            fun x => (r.2.2.1 x).map (permSymAtom pi), r.2.2.2))
          (symRunFrom S (q, reg, svar, k) v)
  | [], _, _, _, _ => rfl
  | sd :: rest, q, reg, svar, k => by
      simp only [permWord, List.map_cons, symRunFrom, symStep_perm S pi q reg svar k sd]
      cases symStep S (q, reg, svar, k) sd with
      | none => rfl
      | some st' =>
          simp only [Option.map_some]
          exact symRunFrom_perm S pi rest st'.1 st'.2.1 st'.2.2.1 st'.2.2.2

/-- Equivariance of `symTrace` under data permutation `pi`. -/
theorem symTrace_perm {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (pi : DataPerm D) :
    forall (v : Dataword Sigma D) (q : S.Q) (reg : S.R -> Option D),
      symTrace S q (fun r => Option.map pi.toFun (reg r)) (permWord pi v) = symTrace S q reg v
  | [], _, _ => rfl
  | sd :: rest, q, reg => by
      simp only [permWord, List.map_cons, symTrace, findTransition_perm]
      cases findTransition S.transitions q sd.1 sd.2 reg with
      | none => rfl
      | some t =>
          dsimp only
          have hreg : (fun r => if memListB r t.assignRegs then some (pi.toFun sd.2)
              else Option.map pi.toFun (reg r)) =
              (fun r => Option.map pi.toFun (if memListB r t.assignRegs then some sd.2 else reg r)) := by
            funext r; by_cases hm : memListB r t.assignRegs = true <;> simp [hm]
          change (match symTrace S t.dst (fun r => if memListB r t.assignRegs then some (pi.toFun sd.2)
              else Option.map pi.toFun (reg r)) (permWord pi rest) with
            | none => none | some ts => some (t :: ts)) = _
          rw [hreg, symTrace_perm S pi rest t.dst]

/-- Equivariance of `symTemplate` under data permutation `pi`. -/
theorem symTemplate_perm {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (pi : DataPerm D) (q : S.Q) (reg : S.R -> Option D)
    (v : Dataword Sigma D) :
    symTemplate S q (fun r => Option.map pi.toFun (reg r)) (permWord pi v) =
      Option.map (List.map (permSymAtom pi)) (symTemplate S q reg v) := by
  have hinit : (initSymVar : S.X -> List (SymAtom Gamma S.X D)) =
      fun x => (initSymVar x).map (permSymAtom pi) := rfl
  unfold symTemplate
  conv => lhs; rw [hinit]
  rw [symRunFrom_perm S pi v q reg initSymVar 0]
  cases symRunFrom S (q, reg, initSymVar, 0) v with
  | none => rfl
  | some r =>
      cases r with | mk q' rest => cases rest with | mk reg' rest2 => cases rest2 with | mk svar' k' =>
      simp only [Option.map_some, symEvalOutput]
      cases S.output q' with
      | none => rfl
      | some atoms => dsimp only; rw [permWord_length, getLast?_permWord, symEvalAtoms_perm]

/-- Count occurrences of `.initVar x` in a symbolic atom list. -/
def countInitVar {Gamma X D : Type} [DecidableEq X] (x : X)
    (sas : List (SymAtom Gamma X D)) : Nat :=
  (sas.filter (fun a => match a with | .initVar y => y == x | _ => false)).length

private theorem countInitVar_append {Gamma X D : Type} [DecidableEq X] (x : X)
    (xs ys : List (SymAtom Gamma X D)) :
    countInitVar x (xs ++ ys) = countInitVar x xs + countInitVar x ys := by
  simp [countInitVar, List.filter_append, List.length_append]

private theorem countInitVar_symEvalAtoms {Gamma R X D : Type} [DecidableEq X] (x : X)
    (relPos : Nat) (curData : Option D) (reg : R -> Option D)
    (svar : X -> List (SymAtom Gamma X D)) :
    forall (atoms : List (OutAtom Gamma R X)) (out : List (SymAtom Gamma X D)),
      symEvalAtoms relPos curData reg svar atoms = some out ->
      countInitVar x out = sumVarAtoms (fun y => countInitVar x (svar y)) atoms
  | [], out, hev => by simp only [symEvalAtoms, Option.some.injEq] at hev; subst hev; rfl
  | a :: rest, out, hev => by
      simp only [symEvalAtoms] at hev
      cases hsr : symEvalAtoms relPos curData reg svar rest with
      | none => simp only [hsr] at hev; cases hev
      | some restOut =>
          simp only [hsr] at hev
          have ih := countInitVar_symEvalAtoms x relPos curData reg svar rest restOut hsr
          cases a with
          | var y =>
              simp only [Option.some.injEq] at hev; subst hev
              rw [countInitVar_append, ih]; rfl
          | curr g =>
              cases hc : curData with
              | none => simp only [hc] at hev; cases hev
              | some d =>
                  simp only [hc] at hev
                  by_cases h0 : relPos = 0
                  . simp only [h0, ite_true] at hev; cases hev
                  . simp only [h0, ite_false, Option.some.injEq] at hev; subst hev
                    simpa [countInitVar, sumVarAtoms] using ih
          | reg g r =>
              cases hrg : reg r with
              | none => simp only [hrg] at hev; cases hev
              | some dr =>
                  simp only [hrg] at hev
                  by_cases h0 : relPos = 0
                  . simp only [h0, ite_true] at hev; cases hev
                  . simp only [h0, ite_false, Option.some.injEq] at hev; subst hev
                    simpa [countInitVar, sumVarAtoms] using ih

private theorem relPos_pos_symEvalAtoms {Gamma R X D : Type} (relPos : Nat) (hpos : 1 <= relPos)
    (curData : Option D) (reg : R -> Option D) (svar : X -> List (SymAtom Gamma X D))
    (hsvar : forall y g d p, LMem (.fresh g d p) (svar y) -> 1 <= p) :
    forall (atoms : List (OutAtom Gamma R X)) (out : List (SymAtom Gamma X D)),
      symEvalAtoms relPos curData reg svar atoms = some out ->
      forall g d p, LMem (.fresh g d p) out -> 1 <= p
  | [], out, hev, _, _, _, hmem => by
      simp only [symEvalAtoms, Option.some.injEq] at hev; rw [<- hev] at hmem; cases hmem
  | a :: rest, out, hev, g, d, p, hmem => by
      simp only [symEvalAtoms] at hev
      cases hsr : symEvalAtoms relPos curData reg svar rest with
      | none => simp only [hsr] at hev; cases hev
      | some restOut =>
          simp only [hsr] at hev
          have ih := relPos_pos_symEvalAtoms relPos hpos curData reg svar hsvar rest restOut hsr
          cases a with
          | var y =>
              simp only [Option.some.injEq] at hev; rw [<- hev] at hmem
              rcases List.mem_append.mp hmem with h1 | h2
              . exact hsvar y g d p h1
              . exact ih g d p h2
          | curr g0 =>
              cases hc : curData with
              | none => simp only [hc] at hev; cases hev
              | some d0 =>
                  simp only [hc] at hev
                  by_cases h0 : relPos = 0
                  . simp only [h0, ite_true] at hev; cases hev
                  . simp only [h0, ite_false, Option.some.injEq] at hev; rw [<- hev] at hmem
                    rcases List.mem_cons.mp hmem with heq | h2
                    . injection heq with _ _ hp; rw [hp]; exact hpos
                    . exact ih g d p h2
          | reg g0 r =>
              cases hrg : reg r with
              | none => simp only [hrg] at hev; cases hev
              | some dr =>
                  simp only [hrg] at hev
                  by_cases h0 : relPos = 0
                  . simp only [h0, ite_true] at hev; cases hev
                  . simp only [h0, ite_false, Option.some.injEq] at hev; rw [<- hev] at hmem
                    rcases List.mem_cons.mp hmem with heq | h2
                    . injection heq with _ _ hp; rw [hp]; exact hpos
                    . exact ih g d p h2

private theorem symRunFrom_invariants {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) :
    forall (v : Dataword Sigma D) (q : S.Q) (reg : S.R -> Option D)
      (svar : S.X -> List (SymAtom Gamma S.X D)) (k : Nat)
      (q' : S.Q) (reg' : S.R -> Option D) (svar' : S.X -> List (SymAtom Gamma S.X D)) (k' : Nat),
      (forall x : S.X, (S.vars.map (fun y => countInitVar x (svar y))).sum <= 1) ->
      (forall y g d p, LMem (.fresh g d p) (svar y) -> 1 <= p) ->
      symRunFrom S (q, reg, svar, k) v = some (q', reg', svar', k') ->
      (forall x : S.X, (S.vars.map (fun y => countInitVar x (svar' y))).sum <= 1) /\
      (forall y g d p, LMem (.fresh g d p) (svar' y) -> 1 <= p)
  | [], _, _, svar, _, _, _, svar', _, hcopy, hpos, hrun => by
      simp only [symRunFrom, Option.some.injEq] at hrun
      have hs := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hrun).2).2).1
      subst hs; exact And.intro hcopy hpos
  | sd :: rest, q, reg, svar, k, q', reg', svar', k', hcopy, hpos, hrun => by
      simp only [symRunFrom] at hrun
      cases hst : symStep S (q, reg, svar, k) sd with
      | none => simp only [hst] at hrun; cases hrun
      | some st1 =>
          cases st1 with | mk q1 rest1 => cases rest1 with | mk reg1 rest2 => cases rest2 with | mk svar1 k1 =>
          simp only [hst] at hrun; unfold symStep at hst
          cases hf : findTransition S.transitions q sd.1 sd.2 reg with
          | none => simp only [hf] at hst; cases hst
          | some t =>
              simp only [hf] at hst
              have htmem : LMem t S.transitions := (findTransition_mem_iff hf).1
              cases hall : symAllVarsDefinedB S.vars k sd.2 reg svar t.ud with
              | false => simp only [hall, Bool.false_eq_true, ite_false] at hst; cases hst
              | true =>
                  simp only [hall, ite_true, Option.some.injEq] at hst
                  have hs1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hst).2).2).1
                  have hev_z : forall z, symEvalAtoms (k + 1) (some sd.2) reg svar (t.ud z) = some (svar1 z) := by
                    intro z; rw [<- hs1]; dsimp only
                    have hdef := List.all_eq_true.mp hall z (S.mem_vars z)
                    cases hev : symEvalAtoms (k + 1) (some sd.2) reg svar (t.ud z) with
                    | none => rw [hev] at hdef; cases hdef
                    | some _ => rfl
                  have hcopy1 : forall x : S.X, (S.vars.map (fun y => countInitVar x (svar1 y))).sum <= 1 := fun x => by
                    rw [List.map_congr_left (fun z _ =>
                      countInitVar_symEvalAtoms x (k + 1) (some sd.2) reg svar (t.ud z) (svar1 z) (hev_z z))]
                    exact Nat.le_trans (sum_sumVarAtoms_le_of_copyless S.vars S.vars_nodup S.mem_vars
                      t.ud (fun y => S.transitions_copyless t y htmem) (fun y => countInitVar x (svar y)))
                      (hcopy x)
                  have hpos1 : forall y g d p, LMem (.fresh g d p) (svar1 y) -> 1 <= p := fun y g d p hm =>
                    relPos_pos_symEvalAtoms (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
                      (some sd.2) reg svar hpos (t.ud y) (svar1 y) (hev_z y) g d p hm
                  exact symRunFrom_invariants S rest q1 reg1 svar1 k1 q' reg' svar' k' hcopy1 hpos1 hrun

/-- Copylessness and positive relative-origin bounds for `symTemplate` on any non-empty suffix `v`. -/
theorem symTemplate_copyless_and_pos {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (q : S.Q) (reg : S.R -> Option D) {v : Dataword Sigma D}
    (hv : Not (v = [])) {sas : List (SymAtom Gamma S.X D)}
    (ht : symTemplate S q reg v = some sas) :
    (forall x : S.X, countInitVar x sas <= 1) /\
    (forall g d p, LMem (.fresh g d p) sas -> 1 <= p) := by
  unfold symTemplate at ht
  cases hsr : symRunFrom S (q, reg, initSymVar, 0) v with
  | none => simp only [hsr] at ht; cases ht
  | some st =>
      cases st with | mk q' rest => cases rest with | mk reg' rest2 => cases rest2 with | mk svar' k' =>
      simp only [hsr] at ht
      have hcopy0 : forall x : S.X,
          (S.vars.map (fun y => countInitVar x
            ((initSymVar : S.X -> List (SymAtom Gamma S.X D)) y))).sum <= 1 := fun x => by
        have hcongr : S.vars.map (fun y => countInitVar x ((initSymVar : S.X -> List (SymAtom Gamma S.X D)) y)) =
            S.vars.map (fun y => if x == y then 1 else 0) :=
          List.map_congr_left (fun y _ => by
            unfold countInitVar initSymVar; simp only [List.filter_cons, List.filter_nil]
            by_cases hxy : x = y
            . subst hxy; simp
            . have hne : Not (y = x) := fun h => hxy h.symm
              simp [beq_false_of_ne hxy, beq_false_of_ne hne])
        rw [hcongr, sum_map_indicator (fun _ => 1) x S.vars S.vars_nodup (S.mem_vars x)]
        exact Nat.le_refl 1
      have hpos0 : forall (y : S.X) (g : Gamma) (d : D) (p : Nat),
          LMem (.fresh g d p) ((initSymVar : S.X -> List (SymAtom Gamma S.X D)) y) -> 1 <= p := fun y g d p hm => by
        cases (List.mem_singleton.mp hm)
      have hinv := symRunFrom_invariants S v q reg initSymVar 0 q' reg' svar' k' hcopy0 hpos0 hsr
      unfold symEvalOutput at ht
      cases hso : S.output q' with
      | none => simp only [hso] at ht; cases ht
      | some atoms =>
          simp only [hso] at ht
          have hvpos : 1 <= v.length := Nat.pos_of_ne_zero (fun h0 => hv (List.eq_nil_of_length_eq_zero h0))
          constructor
          . intro x
            rw [countInitVar_symEvalAtoms x v.length _ reg' svar' atoms sas ht,
              sumVarAtoms_eq_sum_count S.vars S.vars_nodup S.mem_vars]
            refine Nat.le_trans ?_ (hinv.1 x)
            refine sum_map_le _ _ (fun y => ?_) S.vars
            calc countVarInAtoms y atoms * countInitVar x (svar' y)
              _ <= 1 * countInitVar x (svar' y) := Nat.mul_le_mul_right _ (S.output_copyless q' atoms y hso)
              _ = countInitVar x (svar' y) := Nat.one_mul _
          . exact relPos_pos_symEvalAtoms v.length hvpos _ reg' svar' hinv.2 atoms sas ht

/-- Project a symbolic template directly to `f_z(u_bar | v)` given `varEmpty` and `base = |u| + z`. -/
def symToFactoredL {Gamma X D : Type} (varEmpty : X -> Bool) (base : Int)
    (sas : List (SymAtom Gamma X D)) : List (FactoredAtom Gamma D) :=
  collapseAbstract (sas.flatMap (fun a =>
    match a with
    | .initVar x => if varEmpty x then [] else [.abstract .left]
    | .fresh g d relPos => [.concrete g d (base + Int.ofNat relPos)]))

private theorem collapseAbstract_append_congr {Gamma D : Type}
    {xs1 xs2 ys1 ys2 : List (FactoredAtom Gamma D)}
    (hx : collapseAbstract xs1 = collapseAbstract xs2)
    (hy : collapseAbstract ys1 = collapseAbstract ys2) :
    collapseAbstract (xs1 ++ ys1) = collapseAbstract (xs2 ++ ys2) := by
  have hrec : forall (as bs : List (FactoredAtom Gamma D)),
      collapseAbstract (as ++ bs) = collapseAbstract (collapseAbstract as ++ collapseAbstract bs) := by
    intro as bs
    induction as with
    | nil => simp [collapseAbstract, collapseAbstract_idem]
    | cons a as ih =>
        simp only [List.cons_append, collapseAbstract, ih]
        cases hca : collapseAbstract as with
        | nil => simp [consCollapse, collapseAbstract, collapseAbstract_idem]
        | cons b bs' =>
            cases a with
            | concrete _ _ _ => simp [consCollapse, collapseAbstract]
            | abstract a0 =>
                cases b with
                | concrete _ _ _ => simp [consCollapse, collapseAbstract]
                | abstract b0 =>
                    by_cases hab : a0 = b0
                    . subst hab
                      simp only [consCollapse, ite_true, List.cons_append, collapseAbstract]
                      exact consCollapse_abstract_idem a0 _
                    . simp [consCollapse, hab, List.cons_append, collapseAbstract]
  rw [hrec xs1 ys1, hrec xs2 ys2, hx, hy]

private theorem collapseAbstract_all_left {Gamma D : Type} :
    forall (xs : List (FactoredAtom Gamma D)),
      Not (xs = []) -> (forall a, LMem a xs -> a = .abstract .left) ->
      collapseAbstract xs = [.abstract .left]
  | [], hne, _ => absurd rfl hne
  | [x], _, hall => by rw [hall x (List.mem_cons_self ..)]; rfl
  | x :: y :: xs, _, hall => by
      have hx := hall x (List.mem_cons_self ..)
      have hrec := collapseAbstract_all_left (y :: xs) (by simp)
        (fun a ha => hall a (List.mem_cons_of_mem x ha))
      change consCollapse x (collapseAbstract (y :: xs)) = _
      rw [hx, hrec]; rfl

/-- Exact left-masked factorization of `instSymAtoms n0 var0 sas` shifted by `z`. -/
theorem shiftFactored_factorOut2_L_instSymAtoms {Gamma X D : Type} (z : Int) (n0 : Nat)
    (var0 : X -> OriginWord Gamma D)
    (hvar : forall x g d o, LMem (g, d, o) (var0 x) -> o <= n0) :
    forall sas : List (SymAtom Gamma X D),
      (forall g d p, LMem (.fresh g d p) sas -> 1 <= p) ->
      shiftFactored z (factorOut2 true false n0 (instSymAtoms n0 var0 sas)) =
        symToFactoredL (fun x => (var0 x).isEmpty) (Int.ofNat n0 + z) sas
  | [], _ => rfl
  | a :: rest, hpos => by
      have ih := shiftFactored_factorOut2_L_instSymAtoms z n0 var0 hvar rest
        (fun g d p hm => hpos g d p (List.mem_cons_of_mem a hm))
      unfold factorOut2 factorOut3 symToFactoredL at ih |-
      rw [shiftFactored_collapseAbstract] at ih |-
      simp only [instSymAtoms, List.flatMap_cons, List.map_append, shiftFactored]
      refine collapseAbstract_append_congr ?_ ih
      cases a with
      | initVar x =>
          dsimp only [instSymAtom]
          by_cases hemp : var0 x = []
          . have his : (var0 x).isEmpty = true := by rw [hemp]; rfl
            have hmap : (var0 x).map (maskAtom3 true false false n0 0) = [] := by rw [hemp]; rfl
            simp only [his, ite_true, hmap]; rfl
          . have his : (var0 x).isEmpty = false := by
              cases h0 : var0 x with | nil => exact absurd h0 hemp | cons _ _ => rfl
            have hne : Not (((var0 x).map (maskAtom3 true false false n0 0)).map (shiftAtom z) = []) := by
              cases h0 : var0 x with | nil => exact absurd h0 hemp | cons _ _ => simp
            simp only [his, Bool.false_eq_true, ite_false]
            refine collapseAbstract_all_left _ hne (fun fa hfa => ?_)
            cases List.mem_map.mp hfa with | intro fa0 hfa0 =>
            cases List.mem_map.mp hfa0.1 with | intro tr htr =>
            have hle := hvar x tr.1 tr.2.1 tr.2.2 htr.1
            rw [<- hfa0.2, <- htr.2]; simp [maskAtom3, hle, shiftAtom]
      | fresh g d relPos =>
          dsimp only [instSymAtom]
          have hgt : Not (n0 + relPos <= n0) := fun hle =>
            Nat.not_lt_of_ge (Nat.le_of_add_le_add_left (by simpa [Nat.add_zero] using hle))
              (hpos g d relPos (List.mem_cons_self ..))
          have hm : maskAtom3 true false false n0 0 (g, d, n0 + relPos) =
              .concrete g d (Int.ofNat (n0 + relPos)) := by simp [maskAtom3, hgt]
          simp only [List.map_cons, List.map_nil, hm, shiftAtom, collapseAbstract, consCollapse]
          congr 2; simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_right_comm]

private def consSkeletonR {X : Type} (tok : Sum Unit X) :
    List (Sum Unit (List X)) -> List (Sum Unit (List X))
  | [] => match tok with | .inl () => [.inl ()] | .inr x => [.inr [x]]
  | .inl () :: rest => match tok with | .inl () => .inl () :: rest | .inr x => .inr [x] :: .inl () :: rest
  | .inr xs :: rest => match tok with | .inl () => .inl () :: .inr xs :: rest | .inr x => .inr (x :: xs) :: rest

/-- Collapse a symbolic template into an alternating right-masked skeleton of `.inl ()`
    (representing `.abstract .right`) and non-empty variable arrangements `.inr chi`. -/
def symCollapseR {Gamma X D : Type} (varEmpty : X -> Bool) :
    List (SymAtom Gamma X D) -> List (Sum Unit (List X))
  | [] => []
  | .initVar x :: rest =>
      if varEmpty x then symCollapseR varEmpty rest
      else consSkeletonR (.inr x) (symCollapseR varEmpty rest)
  | .fresh _ _ _ :: rest => consSkeletonR (.inl ()) (symCollapseR varEmpty rest)

/-- Evaluate an alternating right-masked skeleton against variable valuation `var0`. -/
def evalSkeletonR {Gamma X D : Type} (var0 : X -> OriginWord Gamma D) :
    List (Sum Unit (List X)) -> List (FactoredAtom Gamma D)
  | [] => []
  | .inl () :: rest => .abstract .right :: evalSkeletonR var0 rest
  | .inr chi :: rest =>
      (evalDVars var0 chi).map (fun t => .concrete t.1 t.2.1 (Int.ofNat t.2.2)) ++
        evalSkeletonR var0 rest

/-- `symCollapseR` is invariant under permuting fresh symbolic data values. -/
theorem symCollapseR_perm {Gamma X D : Type} (pi : DataPerm D) (varEmpty : X -> Bool) :
    forall sas : List (SymAtom Gamma X D),
      symCollapseR varEmpty (sas.map (permSymAtom pi)) = symCollapseR varEmpty sas
  | [] => rfl
  | .initVar _ :: rest => by simp only [List.map_cons, permSymAtom, symCollapseR, symCollapseR_perm pi varEmpty rest]
  | .fresh _ _ _ :: rest => by simp only [List.map_cons, permSymAtom, symCollapseR, symCollapseR_perm pi varEmpty rest]

private def SkeletonRWF {X : Type} (varEmpty : X -> Bool) : List (Sum Unit (List X)) -> Prop
  | [] => True
  | .inl () :: [] => True
  | .inl () :: .inl () :: _ => False
  | .inl () :: .inr chi :: rest => SkeletonRWF varEmpty (.inr chi :: rest)
  | .inr chi :: [] => Not (chi = []) /\ forall x, LMem x chi -> varEmpty x = false
  | .inr _ :: .inr _ :: _ => False
  | .inr chi :: .inl () :: rest =>
      Not (chi = []) /\ (forall x, LMem x chi -> varEmpty x = false) /\
        SkeletonRWF varEmpty (.inl () :: rest)

private theorem consSkeletonR_wf {X : Type} {varEmpty : X -> Bool} :
    forall (tok : Sum Unit X) (sk : List (Sum Unit (List X))),
      (forall x, tok = .inr x -> varEmpty x = false) ->
      SkeletonRWF varEmpty sk -> SkeletonRWF varEmpty (consSkeletonR tok sk)
  | .inl (), [], _, _ => trivial
  | .inr x, [], htok, _ =>
      And.intro (by simp) (fun y hy => by
        simp only [LMem, List.mem_singleton] at hy; rw [hy]; exact htok x rfl)
  | .inl (), .inl () :: _, _, hwf => hwf
  | .inr x, .inl () :: _, htok, hwf =>
      And.intro (by simp) (And.intro (fun y hy => by
        simp only [LMem, List.mem_singleton] at hy; rw [hy]; exact htok x rfl) hwf)
  | .inl (), .inr _ :: _, _, hwf => hwf
  | .inr x, .inr chi :: rest, htok, hwf => by
      cases rest with
      | nil =>
          exact And.intro (by simp) (fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy'
            . exact htok y rfl
            . exact hwf.2 y hy')
      | cons nxt _ =>
          cases nxt with
          | inr _ => exact False.elim hwf
          | inl u =>
              cases u
              exact And.intro (by simp) (And.intro (fun y hy => by
                rcases List.mem_cons.mp hy with rfl | hy'
                . exact htok y rfl
                . exact hwf.2.1 y hy') hwf.2.2)

private theorem symCollapseR_wf {Gamma X D : Type} (varEmpty : X -> Bool) :
    forall sas : List (SymAtom Gamma X D), SkeletonRWF varEmpty (symCollapseR varEmpty sas)
  | [] => trivial
  | .initVar x :: rest => by
      simp only [symCollapseR]
      cases hx : varEmpty x with
      | true => exact symCollapseR_wf varEmpty rest
      | false =>
          exact consSkeletonR_wf (.inr x) _ (fun y hy => by injection hy with h; rw [<- h]; exact hx)
            (symCollapseR_wf varEmpty rest)
  | .fresh _ _ _ :: rest =>
      consSkeletonR_wf (.inl ()) _ (fun _ h => by cases h) (symCollapseR_wf varEmpty rest)

private def skeletonVars {X : Type} : List (Sum Unit (List X)) -> List X
  | [] => []
  | .inl () :: rest => skeletonVars rest
  | .inr chi :: rest => chi ++ skeletonVars rest

private theorem count_skeletonVars_consSkeletonR {X : Type} [DecidableEq X] (x : X)
    (tok : Sum Unit X) (sk : List (Sum Unit (List X))) :
    ((skeletonVars (consSkeletonR tok sk)).filter (fun y => y == x)).length =
      (match tok with | .inl () => 0 | .inr z => if z == x then 1 else 0) +
        ((skeletonVars sk).filter (fun y => y == x)).length := by
  cases sk with
  | nil =>
      cases tok with
      | inl u => cases u; simp [consSkeletonR, skeletonVars]
      | inr z =>
          simp only [consSkeletonR, skeletonVars, List.append_nil, List.filter_cons, List.filter_nil]
          by_cases hzx : z = x
          . subst hzx; simp
          . simp [beq_false_of_ne hzx]
  | cons hd rest =>
      cases hd with
      | inl u =>
          cases u; cases tok with
          | inl u2 => cases u2; simp [consSkeletonR, skeletonVars]
          | inr z =>
              simp only [consSkeletonR, skeletonVars, List.singleton_append, List.filter_cons]
              by_cases hzx : z = x
              . subst hzx; simp [Nat.add_comm]
              . simp [beq_false_of_ne hzx]
      | inr chi =>
          cases tok with
          | inl u2 => cases u2; simp [consSkeletonR, skeletonVars]
          | inr z =>
              simp only [consSkeletonR, skeletonVars, List.cons_append, List.filter_cons]
              by_cases hzx : z = x
              . subst hzx; simp [Nat.add_comm]
              . simp [beq_false_of_ne hzx]

private theorem count_skeletonVars_le_countInitVar {Gamma X D : Type} [DecidableEq X]
    (varEmpty : X -> Bool) (x : X) :
    forall sas : List (SymAtom Gamma X D),
      ((skeletonVars (symCollapseR varEmpty sas)).filter (fun y => y == x)).length <= countInitVar x sas
  | [] => Nat.le_refl 0
  | .initVar z :: rest => by
      have ih := count_skeletonVars_le_countInitVar varEmpty x rest
      have hci : countInitVar x (.initVar z :: rest) =
          (if z == x then 1 else 0) + countInitVar x rest := by
        unfold countInitVar; simp only [List.filter_cons]
        by_cases hzx : z = x
        . subst hzx; simp [Nat.add_comm]
        . simp [beq_false_of_ne hzx]
      simp only [symCollapseR]; rw [hci]
      cases varEmpty z with
      | true => simp only [ite_true]; exact Nat.le_trans ih (Nat.le_add_left _ _)
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [count_skeletonVars_consSkeletonR]; exact Nat.add_le_add_left ih _
  | .fresh _ _ _ :: rest => by
      have ih := count_skeletonVars_le_countInitVar varEmpty x rest
      simp only [symCollapseR, count_skeletonVars_consSkeletonR, Nat.zero_add]
      simpa [countInitVar] using ih

private theorem nodup_of_count_le_one {alpha : Type} [DecidableEq alpha] :
    forall xs : List alpha,
      (forall x : alpha, (xs.filter (fun y => y == x)).length <= 1) -> xs.Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hcnt => by
      refine List.nodup_cons.mpr (And.intro ?_ ?_)
      . intro hmem
        have hpos : 1 <= (xs.filter (fun y => y == a)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr (And.intro hmem (beq_iff_eq.mpr rfl)))
        have ha := hcnt a
        simp only [List.filter_cons, beq_self_eq_true, ite_true, List.length_cons] at ha
        exact Nat.not_lt_of_ge ha (Nat.succ_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos))
      . refine nodup_of_count_le_one xs (fun x => ?_)
        have hx := hcnt x; simp only [List.filter_cons] at hx
        by_cases hax : a = x
        . subst hax; simp only [beq_self_eq_true, ite_true, List.length_cons] at hx
          exact Nat.le_trans (Nat.le_succ _) hx
        . simp only [beq_false_of_ne hax, Bool.false_eq_true, ite_false] at hx; exact hx

/-- Every arrangement block `.inr chi` produced by `symCollapseR` from a copyless symbolic
    template is duplicate-free (`chi.Nodup`). -/
theorem symCollapseR_block_nodup {Gamma X D : Type} [DecidableEq X] (varEmpty : X -> Bool)
    {sas : List (SymAtom Gamma X D)} (hcopy : forall x : X, countInitVar x sas <= 1)
    {chi : List X} (hmem : LMem (.inr chi) (symCollapseR varEmpty sas)) : chi.Nodup := by
  have hnd_all : (skeletonVars (symCollapseR varEmpty sas)).Nodup :=
    nodup_of_count_le_one _ (fun x => Nat.le_trans (count_skeletonVars_le_countInitVar varEmpty x sas) (hcopy x))
  suffices h : forall sk : List (Sum Unit (List X)),
      (skeletonVars sk).Nodup -> LMem (.inr chi) sk -> chi.Nodup from
    h (symCollapseR varEmpty sas) hnd_all hmem
  intro sk; induction sk with
  | nil => intro _ hm; cases hm
  | cons hd rest ih =>
      intro hnd hm; cases hd with
      | inl u => cases u; rcases List.mem_cons.mp hm with h0 | hm' ; (cases h0); exact ih hnd hm'
      | inr chi0 =>
          have hnd' := List.nodup_append.mp hnd
          rcases List.mem_cons.mp hm with h0 | hm'
          . injection h0 with hchi; rw [hchi]; exact hnd'.1
          . exact ih hnd'.2.1 hm'

private theorem evalDVars_ne_nil_of_wf_inr {Gamma X D : Type} (var0 : X -> OriginWord Gamma D)
    {chi : List X} {rest : List (Sum Unit (List X))}
    (hwf : SkeletonRWF (fun x => (var0 x).isEmpty) (.inr chi :: rest)) :
    Not (evalDVars var0 chi = []) := by
  have hspec : Not (chi = []) /\ forall x, LMem x chi -> (var0 x).isEmpty = false := by
    cases rest with
    | nil => exact hwf
    | cons a _ => cases a with | inl u => cases u; exact And.intro hwf.1 hwf.2.1 | inr _ => exact False.elim hwf
  cases hchi : chi with
  | nil => exact absurd hchi hspec.1
  | cons x xs =>
      intro h0
      simp only [evalDVars, List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at h0
      have hx := hspec.2 x (by rw [hchi]; exact List.mem_cons_self ..)
      rw [h0.1] at hx; cases hx

private theorem collapse_consSkeletonR_inl {Gamma X D : Type} (var0 : X -> OriginWord Gamma D)
    (sk : List (Sum Unit (List X))) (hwf : SkeletonRWF (fun x => (var0 x).isEmpty) sk) :
    consCollapse (.abstract .right) (evalSkeletonR var0 sk) =
      evalSkeletonR var0 (consSkeletonR (.inl ()) sk) := by
  cases sk with
  | nil => rfl
  | cons hd rest =>
      cases hd with
      | inl u => cases u; simp [consSkeletonR, evalSkeletonR, consCollapse]
      | inr chi =>
          have hne := evalDVars_ne_nil_of_wf_inr var0 hwf
          simp only [consSkeletonR, evalSkeletonR]
          cases hdv : evalDVars var0 chi with
          | nil => exact absurd hdv hne
          | cons _ _ => rfl

private theorem evalSkeletonR_consSkeletonR_inr {Gamma X D : Type} (var0 : X -> OriginWord Gamma D)
    (x : X) (sk : List (Sum Unit (List X))) :
    (var0 x).map (fun t => .concrete t.1 t.2.1 (Int.ofNat t.2.2)) ++ evalSkeletonR var0 sk =
      evalSkeletonR var0 (consSkeletonR (.inr x) sk) := by
  cases sk with
  | nil => simp [consSkeletonR, evalSkeletonR, evalDVars]
  | cons hd rest =>
      cases hd with
      | inl u => cases u; simp [consSkeletonR, evalSkeletonR, evalDVars]
      | inr chi => simp [consSkeletonR, evalSkeletonR, evalDVars, List.map_append, List.append_assoc]

/-- Exact right-masked factorization of `instSymAtoms n0 var0 sas`. -/
theorem factorOut2_R_instSymAtoms {Gamma X D : Type} (n0 : Nat)
    (var0 : X -> OriginWord Gamma D)
    (hvar : forall x g d o, LMem (g, d, o) (var0 x) -> o <= n0) :
    forall sas : List (SymAtom Gamma X D),
      (forall g d p, LMem (.fresh g d p) sas -> 1 <= p) ->
      factorOut2 false true n0 (instSymAtoms n0 var0 sas) =
        evalSkeletonR var0 (symCollapseR (fun x => (var0 x).isEmpty) sas)
  | [], _ => rfl
  | a :: rest, hpos => by
      have ih := factorOut2_R_instSymAtoms n0 var0 hvar rest
        (fun g d p hm => hpos g d p (List.mem_cons_of_mem a hm))
      have hwf := symCollapseR_wf (fun x => (var0 x).isEmpty) rest
      unfold factorOut2 factorOut3 at ih |-
      simp only [instSymAtoms, List.flatMap_cons, List.map_append]
      cases a with
      | initVar x =>
          dsimp only [instSymAtom, symCollapseR]
          have hmap : (var0 x).map (maskAtom3 false false true n0 0) =
              (var0 x).map (fun t => .concrete t.1 t.2.1 (Int.ofNat t.2.2)) :=
            List.map_congr_left (fun tr htr => by simp [maskAtom3, hvar x tr.1 tr.2.1 tr.2.2 htr])
          rw [hmap]
          have hpre : forall ws : OriginWord Gamma D,
              collapseAbstract (ws.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) ++
                (rest.flatMap (instSymAtom n0 var0)).map (maskAtom3 false false true n0 0)) =
              ws.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) ++
                collapseAbstract ((rest.flatMap (instSymAtom n0 var0)).map (maskAtom3 false false true n0 0)) := by
            intro ws; induction ws with
            | nil => rfl
            | cons _ _ iht => simp only [List.map_cons, List.cons_append, collapseAbstract, consCollapse, iht]
          rw [hpre (var0 x)]
          change (var0 x).map (fun t => .concrete t.1 t.2.1 (Int.ofNat t.2.2)) ++
            collapseAbstract ((instSymAtoms n0 var0 rest).map (maskAtom3 false false true n0 0)) = _
          rw [ih]
          by_cases hemp : var0 x = []
          . simp [hemp]
          . have his : (var0 x).isEmpty = false := by
              cases h0 : var0 x with | nil => exact absurd h0 hemp | cons _ _ => rfl
            simp only [his, Bool.false_eq_true, ite_false]
            exact evalSkeletonR_consSkeletonR_inr var0 x _
      | fresh g d relPos =>
          dsimp only [instSymAtom, symCollapseR]
          have hgt : Not (n0 + relPos <= n0) := fun hle =>
            Nat.not_lt_of_ge (Nat.le_of_add_le_add_left (by simpa [Nat.add_zero] using hle))
              (hpos g d relPos (List.mem_cons_self ..))
          have hm : maskAtom3 false false true n0 0 (g, d, n0 + relPos) = .abstract .right := by
            simp [maskAtom3, hgt]
          simp only [List.map_cons, List.map_nil, List.singleton_append, hm, collapseAbstract]
          change consCollapse (.abstract .right)
            (collapseAbstract ((instSymAtoms n0 var0 rest).map (maskAtom3 false false true n0 0))) = _
          rw [ih]
          exact collapse_consSkeletonR_inl var0 _ hwf

private theorem concrete_append_eq_iff {Gamma D : Type} (xs1 xs2 : OriginWord Gamma D)
    (t1 t2 : List (FactoredAtom Gamma D))
    (ht1 : t1 = [] \/ Exists fun r1 => t1 = .abstract .right :: r1)
    (ht2 : t2 = [] \/ Exists fun r2 => t2 = .abstract .right :: r2) :
    xs1.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) ++ t1 =
      xs2.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) ++ t2 <->
    xs1 = xs2 /\ t1 = t2 := by
  induction xs1 generalizing xs2 with
  | nil =>
      cases xs2 with
      | nil => simp
      | cons _ _ =>
          refine Iff.intro (fun h => ?_) (fun h => by cases h.1)
          simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
          rcases ht1 with rfl | h1
          . cases h
          . cases h1 with | intro _ h1' => rw [h1'] at h; cases h
  | cons a as ih =>
      cases xs2 with
      | nil =>
          refine Iff.intro (fun h => ?_) (fun h => by cases h.1)
          simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
          rcases ht2 with rfl | h2
          . cases h
          . cases h2 with | intro _ h2' => rw [h2'] at h; cases h
      | cons b bs =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq]
          constructor
          . intro h
            have hab : a = b := by
              cases a with | mk _ r1 => cases r1 with | mk _ _ =>
              cases b with | mk _ r2 => cases r2 with | mk _ _ =>
              injection h.1 with hg hd ho
              exact Prod.ext hg (Prod.ext hd (Int.ofNat.inj ho))
            have hrec := (ih bs).mp h.2
            exact And.intro (And.intro hab hrec.1) hrec.2
          . intro h; rw [h.1.1]; exact And.intro rfl ((ih bs).mpr (And.intro h.1.2 h.2))

private theorem evalSkeletonR_inr_head {Gamma X D : Type} (var0 : X -> OriginWord Gamma D)
    {chi : List X} {rest : List (Sum Unit (List X))}
    (hwf : SkeletonRWF (fun x => (var0 x).isEmpty) (.inr chi :: rest)) :
    Exists fun t : OriginTriple Gamma D => Exists fun ts : List (FactoredAtom Gamma D) =>
      evalSkeletonR var0 (.inr chi :: rest) = .concrete t.1 t.2.1 (Int.ofNat t.2.2) :: ts := by
  have hne := evalDVars_ne_nil_of_wf_inr var0 hwf
  simp only [evalSkeletonR]
  cases hdv : evalDVars var0 chi with
  | nil => exact absurd hdv hne
  | cons t ts => exact Exists.intro t (Exists.intro _ rfl)

/-- Cell-wise agreement predicate for two right-masked skeleton cells under `var0`. -/
def skeletonCellEq {Gamma X D : Type} (var0 : X -> OriginWord Gamma D) :
    Sum Unit (List X) -> Sum Unit (List X) -> Prop
  | .inl (), .inl () => True
  | .inr chi1, .inr chi2 => evalDVars var0 chi1 = evalDVars var0 chi2
  | _, _ => False

/-- Exact equality characterization for two well-formed right-masked skeletons. -/
theorem evalSkeletonR_eq_iff {Gamma X D : Type} (var0 : X -> OriginWord Gamma D) :
    forall (sk1 sk2 : List (Sum Unit (List X))),
      SkeletonRWF (fun x => (var0 x).isEmpty) sk1 ->
      SkeletonRWF (fun x => (var0 x).isEmpty) sk2 ->
      (evalSkeletonR var0 sk1 = evalSkeletonR var0 sk2 <->
        sk1.length = sk2.length /\
        forall (i : Nat) (h1 : i < sk1.length) (h2 : i < sk2.length),
          skeletonCellEq var0 (sk1[i]'h1) (sk2[i]'h2))
  | [], [], _, _ => by simp [evalSkeletonR]
  | [], .inl () :: _, _, _ => by simp [evalSkeletonR]
  | .inl () :: _, [], _, _ => by simp [evalSkeletonR]
  | [], .inr _ :: _, _, hwf2 => by
      cases evalSkeletonR_inr_head var0 hwf2 with | intro _ ht => cases ht with | intro _ h =>
      rw [h]; exact Iff.intro (fun h0 => by cases h0) (fun h0 => by cases h0.1)
  | .inr _ :: _, [], hwf1, _ => by
      cases evalSkeletonR_inr_head var0 hwf1 with | intro _ ht => cases ht with | intro _ h =>
      rw [h]; exact Iff.intro (fun h0 => by cases h0) (fun h0 => by cases h0.1)
  | .inl () :: _, .inr _ :: _, _, hwf2 => by
      cases evalSkeletonR_inr_head var0 hwf2 with | intro _ ht => cases ht with | intro _ h =>
      rw [h]; exact Iff.intro (fun h0 => by cases h0)
        (fun h0 => False.elim (h0.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)))
  | .inr _ :: _, .inl () :: _, hwf1, _ => by
      cases evalSkeletonR_inr_head var0 hwf1 with | intro _ ht => cases ht with | intro _ h =>
      rw [h]; exact Iff.intro (fun h0 => by cases h0)
        (fun h0 => False.elim (h0.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)))
  | .inl () :: r1, .inl () :: r2, hwf1, hwf2 => by
      have hr1 : SkeletonRWF (fun x => (var0 x).isEmpty) r1 := by
        cases r1 with | nil => trivial | cons a _ => cases a with | inl _ => exact False.elim hwf1 | inr _ => exact hwf1
      have hr2 : SkeletonRWF (fun x => (var0 x).isEmpty) r2 := by
        cases r2 with | nil => trivial | cons a _ => cases a with | inl _ => exact False.elim hwf2 | inr _ => exact hwf2
      simp only [evalSkeletonR, List.cons.injEq, true_and, List.length_cons, Nat.add_right_cancel_iff]
      rw [evalSkeletonR_eq_iff var0 r1 r2 hr1 hr2]
      exact Iff.intro
        (fun h => And.intro h.1 (fun i h1 h2 => by
          cases i with
          | zero => trivial
          | succ k => exact h.2 k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)))
        (fun h => And.intro h.1 (fun k h1 h2 => h.2 (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))
  | .inr chi1 :: r1, .inr chi2 :: r2, hwf1, hwf2 => by
      have hr1 : SkeletonRWF (fun x => (var0 x).isEmpty) r1 := by
        cases r1 with
        | nil => trivial
        | cons a _ => cases a with | inl u => cases u; exact hwf1.2.2 | inr _ => exact False.elim hwf1
      have hr2 : SkeletonRWF (fun x => (var0 x).isEmpty) r2 := by
        cases r2 with
        | nil => trivial
        | cons a _ => cases a with | inl u => cases u; exact hwf2.2.2 | inr _ => exact False.elim hwf2
      have ht1 : evalSkeletonR var0 r1 = [] \/ Exists fun z => evalSkeletonR var0 r1 = .abstract .right :: z := by
        cases r1 with | nil => exact Or.inl rfl | cons a rs => cases a with
          | inl u => cases u; exact Or.inr (Exists.intro _ rfl) | inr _ => exact False.elim hwf1
      have ht2 : evalSkeletonR var0 r2 = [] \/ Exists fun z => evalSkeletonR var0 r2 = .abstract .right :: z := by
        cases r2 with | nil => exact Or.inl rfl | cons a rs => cases a with
          | inl u => cases u; exact Or.inr (Exists.intro _ rfl) | inr _ => exact False.elim hwf2
      simp only [evalSkeletonR]
      rw [concrete_append_eq_iff _ _ _ _ ht1 ht2, evalSkeletonR_eq_iff var0 r1 r2 hr1 hr2]
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      exact Iff.intro
        (fun h => And.intro h.2.1 (fun i h1 h2 => by
          cases i with
          | zero => exact h.1
          | succ k => exact h.2.2 k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)))
        (fun h => And.intro (h.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
          (And.intro h.1 (fun k h1 h2 => h.2 (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))))

/-- Extract the list of variable arrangements `.inr chi` from a right-masked skeleton. -/
def skeletonArrangements {X : Type} : List (Sum Unit (List X)) -> List (List X)
  | [] => []
  | .inl () :: rest => skeletonArrangements rest
  | .inr chi :: rest => chi :: skeletonArrangements rest

private theorem factoredToOriginWord_map_concrete {Gamma D : Type} :
    forall ws : OriginWord Gamma D,
      factoredToOriginWord (ws.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2))) = ws
  | [] => rfl
  | (g, d, o) :: rest => by
      change (g, d, o) :: factoredToOriginWord
        (rest.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2))) = _
      exact congrArg (fun xs => (g, d, o) :: xs) (factoredToOriginWord_map_concrete rest)

private theorem concreteFactoredBlocks_cons_cc {Gamma D : Type}
    (g1 g2 : Gamma) (d1 d2 : D) (o1 o2 : Int) (xs : List (FactoredAtom Gamma D))
    (r : List (FactoredAtom Gamma D)) (rs : List (List (FactoredAtom Gamma D)))
    (h : concreteFactoredBlocks (.concrete g2 d2 o2 :: xs) = r :: rs) :
    concreteFactoredBlocks (.concrete g1 d1 o1 :: .concrete g2 d2 o2 :: xs) =
      (.concrete g1 d1 o1 :: r) :: rs := by
  unfold concreteFactoredBlocks at h |-
  conv => lhs; rw [maximalRuns]
  rw [h]; rfl

private theorem concreteFactoredBlocks_concrete_append {Gamma D : Type}
    (ws : OriginWord Gamma D) (hne : Not (ws = []))
    (tail : List (FactoredAtom Gamma D))
    (htail : tail = [] \/ Exists fun r => tail = .abstract .right :: r) :
    concreteFactoredBlocks (ws.map (fun t => .concrete t.1 t.2.1 (Int.ofNat t.2.2)) ++ tail) =
      ws.map (fun t => .concrete t.1 t.2.1 (Int.ofNat t.2.2)) :: concreteFactoredBlocks tail := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons a ws ih =>
      cases ws with
      | nil =>
          rcases htail with rfl | ht
          . rfl
          . cases ht with | intro _ ht' => rw [ht']; rfl
      | cons b bs =>
          have ih' := ih (by simp)
          simp only [List.map_cons, List.cons_append] at ih' |-
          exact concreteFactoredBlocks_cons_cc a.1 b.1 a.2.1 b.2.1 (Int.ofNat a.2.2) (Int.ofNat b.2.2) _ _ _ ih'

/-- Left blocks (`concreteOriginBlocks`) of `evalSkeletonR var0 sk` are the evaluations
    `evalDVars var0 chi` of `skeletonArrangements sk`. -/
theorem concreteOriginBlocks_evalSkeletonR {Gamma X D : Type} (var0 : X -> OriginWord Gamma D) :
    forall sk : List (Sum Unit (List X)),
      SkeletonRWF (fun x => (var0 x).isEmpty) sk ->
      concreteOriginBlocks (evalSkeletonR var0 sk) =
        (skeletonArrangements sk).map (evalDVars var0)
  | [], _ => rfl
  | .inl () :: rest, hwf => by
      have hrest : SkeletonRWF (fun x => (var0 x).isEmpty) rest := by
        cases rest with | nil => trivial | cons a _ => cases a with | inl _ => exact False.elim hwf | inr _ => exact hwf
      change concreteOriginBlocks (evalSkeletonR var0 rest) = _
      exact concreteOriginBlocks_evalSkeletonR var0 rest hrest
  | .inr chi :: rest, hwf => by
      have hrest : SkeletonRWF (fun x => (var0 x).isEmpty) rest := by
        cases rest with
        | nil => trivial
        | cons a _ => cases a with | inl u => cases u; exact hwf.2.2 | inr _ => exact False.elim hwf
      have htail : evalSkeletonR var0 rest = [] \/ Exists fun r => evalSkeletonR var0 rest = .abstract .right :: r := by
        cases rest with | nil => exact Or.inl rfl | cons a rs => cases a with
          | inl u => cases u; exact Or.inr (Exists.intro _ rfl) | inr _ => exact False.elim hwf
      unfold concreteOriginBlocks
      simp only [evalSkeletonR, skeletonArrangements, List.map_cons]
      rw [concreteFactoredBlocks_concrete_append _ (evalDVars_ne_nil_of_wf_inr var0 hwf) _ htail,
        List.map_cons, factoredToOriginWord_map_concrete]
      exact congrArg (fun xs => evalDVars var0 chi :: xs) (concreteOriginBlocks_evalSkeletonR var0 rest hrest)

-- Direct bridge from `himpl` and `symTemplate` to `fOutLz` and `fOutR` on non-empty suffixes.
private theorem fOutLz_and_fOutR_of_symTemplate {Sigma Gamma D : Type} [DecidableEq Sigma]
    [DecidableEq D] {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D}
    (himpl : SSRTImplements S f) {u v : Dataword Sigma D} (hv : Not (v = []))
    {q : S.Q} {val : SSRTVal S.R S.X Gamma D}
    (hrun : runSSRT S u = some (q, val, u.length)) :
    Exists fun sas : List (SymAtom Gamma S.X D) =>
      symTemplate S q val.reg v = some sas /\
      (forall x : S.X, countInitVar x sas <= 1) /\
      (forall z : Int, fOutLz f z u v = symToFactoredL (fun x => (val.var x).isEmpty) (Int.ofNat u.length + z) sas) /\
      fOutR f u v = evalSkeletonR val.var (symCollapseR (fun x => (val.var x).isEmpty) sas) := by
  have hfull := himpl (u ++ v)
  rw [runSSRTFull_append_eq_symTemplate S hv hrun] at hfull
  cases hst : symTemplate S q val.reg v with
  | none => simp only [hst] at hfull; cases hfull
  | some sas =>
      simp only [hst, Option.map_some, Option.some.injEq] at hfull
      have hcp := symTemplate_copyless_and_pos S q val.reg hv hst
      have hinv := runSSRT_origins_and_peeking S u hrun
      refine Exists.intro sas (And.intro rfl (And.intro hcp.1 (And.intro ?_ ?_)))
      . intro z; unfold fOutLz fOutL; rw [<- hfull]
        exact shiftFactored_factorOut2_L_instSymAtoms z u.length val.var
          (fun x g e o hm => (hinv.2.2 x g e o hm).2.1) sas hcp.2
      . unfold fOutR; rw [<- hfull]
        exact factorOut2_R_instSymAtoms u.length val.var
          (fun x g e o hm => (hinv.2.2 x g e o hm).2.1) sas hcp.2

end SSRTSymbolicExecution

/-! ## Section 3: Influencing Registers, Configuration Equivalence, and Lemmas 48-49 -/

section InfluencingRegistersAndLemmas48_49

private theorem fOutL_nil_eq {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    (u : Dataword Sigma D) : fOutL f u [] = if (f.run u).isEmpty then [] else [.abstract .left] := by
  unfold fOutL factorOut2 factorOut3; rw [List.append_nil]
  cases hf : f.run u with
  | nil => rfl
  | cons t ts =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      refine collapseAbstract_all_left _ (by simp) (fun fa hfa => ?_)
      cases List.mem_map.mp hfa with | intro tr htr =>
      have hle := (f.origins_valid u tr.1 tr.2.1 tr.2.2 (by rw [hf]; exact htr.1)).2
      rw [<- htr.2]; simp [maskAtom3, hle]

private theorem fOutR_nil_eq {Sigma Gamma D : Type} (f : Transduction Sigma Gamma D)
    (u : Dataword Sigma D) :
    fOutR f u [] = (f.run u).map (fun t => .concrete t.1 t.2.1 (Int.ofNat t.2.2)) := by
  unfold fOutR factorOut2 factorOut3; rw [List.append_nil]
  have hmap : (f.run u).map (maskAtom3 false false true u.length 0) =
      (f.run u).map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) :=
    List.map_congr_left (fun tr htr => by simp [maskAtom3, (f.origins_valid u tr.1 tr.2.1 tr.2.2 htr).2])
  rw [hmap]
  suffices h : forall ws : OriginWord Gamma D,
      collapseAbstract (ws.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2))) =
        ws.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) from h (f.run u)
  intro ws; induction ws with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, collapseAbstract, consCollapse, ih]

private theorem reg_not_mem_after_suffix {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (d : D) :
    forall (u' : Dataword Sigma D) (q : S.Q) (val : SSRTVal S.R S.X Gamma D) (i : Nat)
      (q' : S.Q) (val' : SSRTVal S.R S.X Gamma D) (i' : Nat),
      Not (LMem d (dataVals u')) -> (forall r : S.R, Not (val.reg r = some d)) ->
      runSSRTFrom S (q, val, i) u' = some (q', val', i') ->
      forall r : S.R, Not (val'.reg r = some d)
  | [], _, val, _, _, val', _, _, hreg, hrun => by
      simp only [runSSRTFrom, Option.some.injEq] at hrun
      have hv := (Prod.mk.inj (Prod.mk.inj hrun).2).1; subst hv; exact hreg
  | sd :: rest, q, val, i, q', val', i', hnd, hreg, hrun => by
      simp only [runSSRTFrom] at hrun
      cases hst : stepSSRT S (q, val, i) sd with
      | none => simp only [hst] at hrun; cases hrun
      | some cfg1 =>
          cases cfg1 with | mk q1 rest1 => cases rest1 with | mk val1 i1 =>
          simp only [hst] at hrun
          have hne_sd : Not (sd.2 = d) := fun heq => hnd (by rw [<- heq]; exact List.mem_cons_self ..)
          have hreg1 : forall r : S.R, Not (val1.reg r = some d) := by
            unfold stepSSRT at hst
            cases hf : findTransition S.transitions q sd.1 sd.2 val.reg with
            | none => simp only [hf] at hst; cases hst
            | some t =>
                simp only [hf] at hst
                cases hall : allVarsDefinedB S.vars i sd.2 val t.ud with
                | false => simp only [hall, Bool.false_eq_true, ite_false] at hst; cases hst
                | true =>
                    simp only [hall, ite_true, applyTransition, Option.some.injEq] at hst
                    have hv1 := (Prod.mk.inj (Prod.mk.inj hst).2).1
                    intro r hr; rw [<- hv1] at hr; dsimp only at hr
                    by_cases hm : memListB r t.assignRegs = true
                    . simp only [hm, ite_true, Option.some.injEq] at hr; exact hne_sd hr
                    . simp only [Bool.eq_false_iff.mpr hm, Bool.false_eq_true, ite_false] at hr
                      exact hreg r hr
          exact reg_not_mem_after_suffix S d rest q1 val1 i1 q' val' i'
            (fun hm => hnd (List.mem_cons_of_mem sd.2 hm)) hreg1 hrun

/-- `Lemma 35`: every `f`-influencing data value in `u` is stored in some register of `S` after
    reading `u`. -/
theorem lemma35_ifl_in_regs {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f)
    (u : Dataword Sigma D) {q : S.Q} {val : SSRTVal S.R S.X Gamma D} {n : Nat}
    (hrun : runSSRT S u = some (q, val, n)) {d : D} (hmem : LMem d (ifl f u)) :
    Exists fun r : S.R => val.reg r = some d := by
  by_cases hex : Exists fun r : S.R => val.reg r = some d
  . exact hex
  . exfalso
    have hnotr : forall r : S.R, Not (val.reg r = some d) := fun r hr => hex (Exists.intro r hr)
    have hn : n = u.length := (runSSRT_origins_and_peeking S u hrun).1; subst hn
    have hpi_inv := ssrt_permInvariant himpl
    rcases (mem_ifl_iff.mp hmem).2 with hmem_d | hvuln_d
    . cases hmem_d with | intro v hv => cases hv with | intro d' hd' =>
      rcases safeReplacement_iff.mp hd'.1 with rfl | hnd_u | hnd'_u
      . rw [substData_self] at hd'; exact hd'.2 rfl
      . rw [substData_of_not_mem hnd_u] at hd'; exact hd'.2 rfl
      . apply hd'.2
        let pi := DataPerm.swap d d'
        rw [(permWord_swap_eq_substData hnd'_u).symm]
        have hrun_p : runSSRT S (permWord pi u) = some (q, permSSRTVal pi val, (permWord pi u).length) := by
          rw [permWord_length]; exact proposition33_runSSRT_perm S pi u hrun
        have hreg_eq : (permSSRTVal pi val).reg = val.reg := by
          funext r; simp only [permSSRTVal]
          cases hr : val.reg r with
          | none => rfl
          | some e =>
              simp only [Option.map_some, Option.some.injEq]
              exact DataPerm.swap_other (fun h => hnotr r (by rw [hr, h]))
                (fun h => hnd'_u (by rw [<- h]; exact runSSRT_reg_mem_dataVals S hrun hr))
        by_cases hv0 : v = []
        . subst hv0; rw [fOutL_nil_eq, fOutL_nil_eq, hpi_inv pi u]; cases f.run u <;> rfl
        . cases fOutLz_and_fOutR_of_symTemplate himpl hv0 hrun with | intro sas1 hs1 =>
          cases fOutLz_and_fOutR_of_symTemplate himpl hv0 hrun_p with | intro sas2 hs2 =>
          rw [hreg_eq, hs1.1, Option.some.injEq] at hs2
          have hsas : sas1 = sas2 := hs2.1; subst hsas
          have h1 := hs1.2.2.1 0; have h2 := hs2.2.2.1 0
          simp only [fOutLz, shiftFactored_zero, Int.add_zero, permWord_length] at h1 h2
          have hemp_eq : (fun x => ((permSSRTVal pi val).var x).isEmpty) = (fun x => (val.var x).isEmpty) := by
            funext x; simp only [permSSRTVal, permOriginWord]; cases val.var x <;> rfl
          rw [hemp_eq] at h2; rw [h1, h2]
    . cases hvuln_d with | intro u' hu' => cases hu' with | intro v hv => cases hv with | intro d' hd' =>
      rcases safeReplacement_iff.mp hd'.2.1 with rfl | hnd_all | hnd'_all
      . rw [substData_self] at hd'; exact hd'.2.2 rfl
      . have hnd_v : Not (LMem d (dataVals v)) := fun hm => hnd_all (by
          simp only [LMem, dataVals, List.map_append, List.mem_append] at hm |-; exact Or.inr hm)
        rw [substData_of_not_mem hnd_v] at hd'; exact hd'.2.2 rfl
      . apply hd'.2.2
        have hnd'_uu' : Not (LMem d' (dataVals (u ++ u'))) := fun hm => hnd'_all (by
          simp only [LMem, dataVals, List.map_append, List.mem_append] at hm |-; exact Or.inl hm)
        have hnd'_v : Not (LMem d' (dataVals v)) := fun hm => hnd'_all (by
          simp only [LMem, dataVals, List.map_append, List.mem_append] at hm |-; exact Or.inr hm)
        by_cases hv0 : v = []
        . subst hv0; rfl
        . let pi := DataPerm.swap d d'
          rw [(permWord_swap_eq_substData hnd'_v).symm]
          cases runSSRT_of_implements himpl (u ++ u') with | intro q' hq' =>
          cases hq' with | intro val' hval' =>
          have hrun_u' : runSSRTFrom S (q, val, u.length) u' = some (q', val', (u ++ u').length) := by
            have h1 := hval'.1; unfold runSSRT at h1; rw [runSSRTFrom_append] at h1
            have hr0 : runSSRTFrom S (S.q0, initSSRTVal, 0) u = some (q, val, u.length) := hrun
            rwa [hr0] at h1
          have hnotd' := reg_not_mem_after_suffix S d u' q val u.length q' val' (u ++ u').length hd'.1 hnotr hrun_u'
          have hreg_pi : (fun r => Option.map pi.toFun (val'.reg r)) = val'.reg := by
            funext r; cases hr : val'.reg r with
            | none => rfl
            | some e =>
                simp only [Option.map_some, Option.some.injEq]
                exact DataPerm.swap_other (fun h => hnotd' r (by rw [hr, h]))
                  (fun h => hnd'_uu' (by rw [<- h]; exact runSSRT_reg_mem_dataVals S hval'.1 hr))
          have hv_p : Not (permWord pi v = []) := fun h0 =>
            hv0 (by have h1 := congrArg (permWord pi.symm) h0; simpa [permWord] using h1)
          cases fOutLz_and_fOutR_of_symTemplate himpl hv0 hval'.1 with | intro sas1 hs1 =>
          cases fOutLz_and_fOutR_of_symTemplate himpl hv_p hval'.1 with | intro sas2 hs2 =>
          have htp := symTemplate_perm S pi q' val'.reg v
          rw [hreg_pi, hs1.1, hs2.1, Option.map_some, Option.some.injEq] at htp
          rw [hs1.2.2.2, hs2.2.2.2, htp, symCollapseR_perm]

/-- Corollary of `Lemma 35`: the number of `f`-influencing values in any `u` is bounded by the
    number of registers of any SSRT implementing `f`. -/
theorem ifl_length_le_regs {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f)
    (u : Dataword Sigma D) : (ifl f u).length <= S.regs.length := by
  cases runSSRT_of_implements himpl u with | intro q hq =>
  cases hq with | intro val hval =>
  have hsub : forall d, LMem d (ifl f u) -> LMem d (S.regs.filterMap val.reg) := fun d hd => by
    cases lemma35_ifl_in_regs himpl u hval.1 hd with | intro r hr =>
    exact List.mem_filterMap.mpr (Exists.intro r (And.intro (S.mem_regs r) hr))
  exact Nat.le_trans (nodup_length_le_of_subset (ifl f u) (S.regs.filterMap val.reg) (nodup_ifl f u) hsub)
    (List.length_filterMap_le val.reg S.regs)

/-- Influencing slot `(idx, inflType)` recorded by register `r` in configuration `reg` after `u`. -/
noncomputable def regAiflSlot {Sigma Gamma D R : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) (reg : R -> Option D)
    (r : R) : Option (Prod Nat InflType) :=
  match reg r with
  | none => none
  | some d =>
      match findDatumIdx? d (ifl f u) with
      | none => none
      | some idx => some (idx, inflTypeOf f u d)

private theorem regAiflSlot_eq_some_iff {Sigma Gamma D R : Type} [DecidableEq D]
    (f : Transduction Sigma Gamma D) (u : Dataword Sigma D) (reg : R -> Option D)
    (r : R) (idx : Nat) (tp : InflType) :
    regAiflSlot f u reg r = some (idx, tp) <->
      Exists fun d : D => reg r = some d /\ findDatumIdx? d (ifl f u) = some idx /\
        inflTypeOf f u d = tp := by
  unfold regAiflSlot
  constructor
  . intro h
    cases hr : reg r with
    | none => simp only [hr] at h; cases h
    | some d =>
        simp only [hr] at h
        cases hf : findDatumIdx? d (ifl f u) with
        | none => simp only [hf] at h; cases h
        | some j =>
            simp only [hf, Option.some.injEq] at h
            exact Exists.intro d (And.intro rfl (And.intro (by rw [(Prod.mk.inj h).1] at hf; exact hf)
              (Prod.mk.inj h).2))
  . intro h; cases h with | intro d hd => simp only [hd.1, hd.2.1, hd.2.2]

private theorem regAiflSlot_perm {Sigma Gamma D R : Type} [DecidableEq D]
    {f : Transduction Sigma Gamma D} (hinv : PermInvariant f) (pi : DataPerm D)
    (u : Dataword Sigma D) (reg : R -> Option D) (r : R) :
    regAiflSlot f (permWord pi u) (fun r0 => Option.map pi.toFun (reg r0)) r =
      regAiflSlot f u reg r := by
  unfold regAiflSlot
  cases hr : reg r with
  | none => simp only [hr, Option.map_none]
  | some d =>
      simp only [hr, Option.map_some]
      have hifl := ifl_perm hinv pi u
      have haifl := lemma39_aifl_perm hinv pi u
      cases hfi : findDatumIdx? d (ifl f u) with
      | none =>
          have hnot : Not (LMem d (ifl f u)) := (findDatumIdx?_eq_none_iff d (ifl f u)).mp hfi
          have hnot' : Not (LMem (pi.toFun d) (ifl f (permWord pi u))) := by
            rw [hifl]; intro hm; cases List.mem_map.mp hm with | intro e he =>
            exact hnot (by rw [<- pi.toFun_inj he.2]; exact he.1)
          simp only [(findDatumIdx?_eq_none_iff _ _).mpr hnot']
      | some idx =>
          cases (findDatumIdx?_eq_some_iff d (ifl f u) (nodup_ifl f u) idx).mp hfi with | intro hlt hget =>
          have hlt' : idx < (ifl f (permWord pi u)).length := by rw [hifl, List.length_map]; exact hlt
          have hget' : (ifl f (permWord pi u))[idx]'hlt' = pi.toFun d := by
            simp only [hifl, List.getElem_map, hget]
          have hfi' : findDatumIdx? (pi.toFun d) (ifl f (permWord pi u)) = some idx :=
            (findDatumIdx?_eq_some_iff _ _ (nodup_ifl f (permWord pi u)) idx).mpr (Exists.intro hlt' hget')
          have htp : inflTypeOf f (permWord pi u) (pi.toFun d) = inflTypeOf f u d := by
            have hgetA := congrArg (fun xs => xs[idx]?) haifl
            rw [List.getElem?_eq_getElem (by simp [hlt']),
              List.getElem?_eq_getElem (by simp [permAifl, hlt])] at hgetA
            have h1 := Option.some.inj hgetA
            simp only [aifl, permAifl, List.getElem_map, hget', hget] at h1
            exact (Prod.mk.inj h1).2
          simp only [hfi', htp]

/-- `Definition 36` (`EquivSSRT S f u1 u2`): configuration equivalence for an SSRT `S`
    implementing `f`, including control state, register definedness parity, register equality
    partition, `aifl` slot match per register, variable emptiness, arrangement equality, and
    empty-suffix output agreement. -/
def EquivSSRT {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (f : Transduction Sigma Gamma D)
    (u1 u2 : Dataword Sigma D) : Prop :=
  Exists fun q : S.Q =>
    Exists fun val1 : SSRTVal S.R S.X Gamma D =>
      Exists fun val2 : SSRTVal S.R S.X Gamma D =>
        runSSRT S u1 = some (q, val1, u1.length) /\
        runSSRT S u2 = some (q, val2, u2.length) /\
        (forall r : S.R, (val1.reg r).isSome = (val2.reg r).isSome) /\
        (forall r1 r2 : S.R, val1.reg r1 = val1.reg r2 <-> val2.reg r1 = val2.reg r2) /\
        (forall r : S.R, regAiflSlot f u1 val1.reg r = regAiflSlot f u2 val2.reg r) /\
        (forall x : S.X, val1.var x = [] <-> val2.var x = []) /\
        (forall chi1 chi2 : List S.X, chi1.Nodup -> chi2.Nodup ->
          (evalDVars val1.var chi1 = evalDVars val1.var chi2 <->
           evalDVars val2.var chi1 = evalDVars val2.var chi2)) /\
        (f.run u1 = [] <-> f.run u2 = []) /\
        (forall chi : List S.X, chi.Nodup ->
          (f.run u1 = evalDVars val1.var chi <-> f.run u2 = evalDVars val2.var chi))

private theorem evalDVars_perm {R X Gamma D : Type} (pi : DataPerm D)
    (val : SSRTVal R X Gamma D) :
    forall chi : List X,
      evalDVars (permSSRTVal pi val).var chi = permOriginWord pi (evalDVars val.var chi)
  | [] => rfl
  | x :: xs => by
      change permOriginWord pi (val.var x) ++ evalDVars (permSSRTVal pi val).var xs =
        permOriginWord pi (val.var x ++ evalDVars val.var xs)
      rw [evalDVars_perm pi val xs, permOriginWord_append]

private theorem permOriginWord_inj {Gamma D : Type} (pi : DataPerm D)
    {xs ys : OriginWord Gamma D} (h : permOriginWord pi xs = permOriginWord pi ys) : xs = ys := by
  have h1 := congrArg (permOriginWord pi.symm) h; simpa using h1

/-- `EquivSSRT S f` is an equivalence relation whenever `S` implements `f`. -/
theorem equivSSRT_equivalence {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f) :
    Equivalence (EquivSSRT S f) where
  refl := fun u => by
    cases runSSRT_of_implements himpl u with | intro q hq => cases hq with | intro val hval =>
    exact Exists.intro q (Exists.intro val (Exists.intro val
      (And.intro hval.1 (And.intro hval.1 (And.intro (fun _ => rfl) (And.intro (fun _ _ => Iff.rfl)
        (And.intro (fun _ => rfl) (And.intro (fun _ => Iff.rfl)
          (And.intro (fun _ _ _ _ => Iff.rfl) (And.intro Iff.rfl (fun _ _ => Iff.rfl)))))))))))
  symm := fun h => by
    cases h with | intro q hq => cases hq with | intro v1 h1 => cases h1 with | intro v2 h2 =>
    exact Exists.intro q (Exists.intro v2 (Exists.intro v1
      (And.intro h2.2.1 (And.intro h2.1 (And.intro (fun r => (h2.2.2.1 r).symm)
        (And.intro (fun r1 r2 => (h2.2.2.2.1 r1 r2).symm)
          (And.intro (fun r => (h2.2.2.2.2.1 r).symm)
            (And.intro (fun x => (h2.2.2.2.2.2.1 x).symm)
              (And.intro (fun c1 c2 hnd1 hnd2 => (h2.2.2.2.2.2.2.1 c1 c2 hnd1 hnd2).symm)
                (And.intro h2.2.2.2.2.2.2.2.1.symm
                  (fun c hnd => (h2.2.2.2.2.2.2.2.2 c hnd).symm)))))))))))
  trans := fun h12 h23 => by
    cases h12 with | intro q12 hq12 => cases hq12 with | intro v1 hv1 => cases hv1 with | intro v2 hv12 =>
    cases h23 with | intro q23 hq23 => cases hq23 with | intro v2' hv2' => cases hv2' with | intro v3 hv23 =>
    have hc := hv12.2.1.symm.trans hv23.1; injection hc with hp
    have hqeq : q12 = q23 := (Prod.mk.inj hp).1
    have hveq : v2 = v2' := (Prod.mk.inj (Prod.mk.inj hp).2).1
    subst hqeq; subst hveq
    exact Exists.intro q12 (Exists.intro v1 (Exists.intro v3
      (And.intro hv12.1 (And.intro hv23.2.1
        (And.intro (fun r => (hv12.2.2.1 r).trans (hv23.2.2.1 r))
          (And.intro (fun r1 r2 => (hv12.2.2.2.1 r1 r2).trans (hv23.2.2.2.1 r1 r2))
            (And.intro (fun r => (hv12.2.2.2.2.1 r).trans (hv23.2.2.2.2.1 r))
              (And.intro (fun x => (hv12.2.2.2.2.2.1 x).trans (hv23.2.2.2.2.2.1 x))
                (And.intro (fun c1 c2 hnd1 hnd2 =>
                  (hv12.2.2.2.2.2.2.1 c1 c2 hnd1 hnd2).trans (hv23.2.2.2.2.2.2.1 c1 c2 hnd1 hnd2))
                  (And.intro (hv12.2.2.2.2.2.2.2.1.trans hv23.2.2.2.2.2.2.2.1)
                    (fun c hnd => (hv12.2.2.2.2.2.2.2.2 c hnd).trans (hv23.2.2.2.2.2.2.2.2 c hnd))))))))))))

/-- Any word is `EquivSSRT`-equivalent to any data permutation of itself. -/
theorem equivSSRT_perm {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f)
    (pi : DataPerm D) (u : Dataword Sigma D) : EquivSSRT S f (permWord pi u) u := by
  cases runSSRT_of_implements himpl u with | intro q hq => cases hq with | intro val hval =>
  have hinv := ssrt_permInvariant himpl
  have hrun_p : runSSRT S (permWord pi u) = some (q, permSSRTVal pi val, (permWord pi u).length) := by
    rw [permWord_length]; exact proposition33_runSSRT_perm S pi u hval.1
  refine Exists.intro q (Exists.intro (permSSRTVal pi val) (Exists.intro val
    (And.intro hrun_p (And.intro hval.1 (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))
  . intro r; simp only [permSSRTVal]; cases val.reg r <;> rfl
  . intro r1 r2; simp only [permSSRTVal]
    cases val.reg r1 <;> cases val.reg r2 <;> simp
    exact Iff.intro (fun h => pi.toFun_inj h) (fun h => by rw [h])
  . intro r; exact regAiflSlot_perm hinv pi u val.reg r
  . intro x; simp only [permSSRTVal, permOriginWord]; cases val.var x <;> simp
  . intro c1 c2 _ _; rw [evalDVars_perm, evalDVars_perm]
    exact Iff.intro (fun h => permOriginWord_inj pi h) (fun h => by rw [h])
  . rw [hinv pi u]; cases f.run u <;> simp [permOriginWord]
  . intro c _; rw [hinv pi u, evalDVars_perm]
    exact Iff.intro (fun h => permOriginWord_inj pi h) (fun h => by rw [h])

private def distinctRegsBy {R D : Type} [DecidableEq D] (reg1 : R -> Option D) : List R -> List R
  | [] => []
  | r :: rs =>
      let rest := distinctRegsBy reg1 rs
      match reg1 r with
      | none => rest
      | some d => if rest.any (fun r0 => reg1 r0 == some d) then rest else r :: rest

private theorem distinctRegsBy_spec {R D : Type} [DecidableEq D] (reg1 : R -> Option D) :
    forall rs : List R,
      (forall r, LMem r (distinctRegsBy reg1 rs) -> LMem r rs /\ (reg1 r).isSome = true) /\
      ((distinctRegsBy reg1 rs).filterMap reg1).Nodup /\
      (forall r d, LMem r rs -> reg1 r = some d ->
        Exists fun r0 => LMem r0 (distinctRegsBy reg1 rs) /\ reg1 r0 = some d)
  | [] => And.intro (fun _ h => by cases h) (And.intro List.nodup_nil (fun _ _ h => by cases h))
  | r :: rs => by
      have ih := distinctRegsBy_spec reg1 rs
      simp only [distinctRegsBy]
      cases hr : reg1 r with
      | none =>
          refine And.intro (fun r0 hm => And.intro (List.mem_cons_of_mem r (ih.1 r0 hm).1) (ih.1 r0 hm).2)
            (And.intro ih.2.1 (fun r0 d hm hd => ?_))
          rcases List.mem_cons.mp hm with rfl | hm'
          . rw [hr] at hd; cases hd
          . exact ih.2.2 r0 d hm' hd
      | some d =>
          cases hany : (distinctRegsBy reg1 rs).any (fun r0 => reg1 r0 == some d) with
          | true =>
              simp only [hany, ite_true]
              refine And.intro (fun r0 hm => And.intro (List.mem_cons_of_mem r (ih.1 r0 hm).1) (ih.1 r0 hm).2)
                (And.intro ih.2.1 (fun r0 d0 hm hd0 => ?_))
              rcases List.mem_cons.mp hm with rfl | hm'
              . rw [hr] at hd0; injection hd0 with hdeq; subst hdeq
                cases List.any_eq_true.mp hany with | intro r1 hr1 =>
                exact Exists.intro r1 (And.intro hr1.1 (beq_iff_eq.mp hr1.2))
              . exact ih.2.2 r0 d0 hm' hd0
          | false =>
              simp only [hany, Bool.false_eq_true, ite_false]
              have hnotd : Not (LMem d ((distinctRegsBy reg1 rs).filterMap reg1)) := fun hm => by
                cases List.mem_filterMap.mp hm with | intro r1 hr1 =>
                have ht : (distinctRegsBy reg1 rs).any (fun r0 => reg1 r0 == some d) = true :=
                  List.any_eq_true.mpr (Exists.intro r1 (And.intro hr1.1 (beq_iff_eq.mpr hr1.2)))
                rw [ht] at hany; cases hany
              refine And.intro ?_ (And.intro ?_ ?_)
              . intro r0 hm
                rcases List.mem_cons.mp hm with rfl | hm'
                . exact And.intro (List.mem_cons_self ..) (by simp [hr])
                . exact And.intro (List.mem_cons_of_mem r (ih.1 r0 hm').1) (ih.1 r0 hm').2
              . simp only [List.filterMap_cons, hr]
                exact List.nodup_cons.mpr (And.intro hnotd ih.2.1)
              . intro r0 d0 hm hd0
                rcases List.mem_cons.mp hm with rfl | hm'
                . exact Exists.intro r0 (And.intro (List.mem_cons_self ..) hd0)
                . cases ih.2.2 r0 d0 hm' hd0 with | intro r1 hr1 =>
                  exact Exists.intro r1 (And.intro (List.mem_cons_of_mem r hr1.1) hr1.2)

private theorem filterMap_regs_align {R D : Type} (reg1 reg2 : R -> Option D)
    (hdef : forall r, (reg1 r).isSome = (reg2 r).isSome)
    (heq : forall r1 r2, reg1 r1 = reg1 r2 <-> reg2 r1 = reg2 r2) :
    forall rs : List R,
      (forall r, LMem r rs -> (reg1 r).isSome = true) ->
      (rs.filterMap reg1).length = rs.length /\
      (rs.filterMap reg2).length = rs.length /\
      ((rs.filterMap reg1).Nodup -> (rs.filterMap reg2).Nodup) /\
      (forall i (hi : i < rs.length) (h1 : i < (rs.filterMap reg1).length)
          (h2 : i < (rs.filterMap reg2).length),
        reg1 (rs[i]'hi) = some ((rs.filterMap reg1)[i]'h1) /\
        reg2 (rs[i]'hi) = some ((rs.filterMap reg2)[i]'h2))
  | [], _ => And.intro rfl (And.intro rfl (And.intro (fun _ => List.nodup_nil) (fun _ hi => by cases hi)))
  | r :: rs, hall => by
      have ih := filterMap_regs_align reg1 reg2 hdef heq rs (fun r0 hm => hall r0 (List.mem_cons_of_mem r hm))
      have hr1_some := hall r (List.mem_cons_self ..)
      cases h1 : reg1 r with
      | none => rw [h1] at hr1_some; cases hr1_some
      | some d1 =>
          have hr2_some : (reg2 r).isSome = true := by rw [<- hdef r]; exact hr1_some
          cases h2 : reg2 r with
          | none => rw [h2] at hr2_some; cases hr2_some
          | some d2 =>
              simp only [List.filterMap_cons, h1, h2, List.length_cons]
              refine And.intro (congrArg Nat.succ ih.1) (And.intro (congrArg Nat.succ ih.2.1) (And.intro ?_ ?_))
              . intro hnd; have hnd' := List.nodup_cons.mp hnd
                refine List.nodup_cons.mpr (And.intro ?_ (ih.2.2.1 hnd'.2))
                intro hm2; cases List.mem_filterMap.mp hm2 with | intro r0 hr0 =>
                exact hnd'.1 (List.mem_filterMap.mpr (Exists.intro r0
                  (And.intro hr0.1 (by rw [<- h1]; exact (heq r0 r).mpr (hr0.2.trans h2.symm)))))
              . intro i hi h1i h2i
                cases i with
                | zero => exact And.intro h1 h2
                | succ k =>
                    simp only [List.getElem_cons_succ]
                    exact ih.2.2.2 k (Nat.lt_of_succ_lt_succ hi)
                      (Nat.lt_of_succ_lt_succ h1i) (Nat.lt_of_succ_lt_succ h2i)

/-- Given register valuations `reg1, reg2` over a finite register list `regs` with matching
    definedness and equality partitions, construct a permutation `pi` mapping `reg1` to `reg2`. -/
theorem exists_perm_matching_regs {R D : Type} [DecidableEq D] (regs : List R)
    (hcov : forall r : R, LMem r regs) (reg1 reg2 : R -> Option D)
    (hdef : forall r, (reg1 r).isSome = (reg2 r).isSome)
    (heq : forall r1 r2, reg1 r1 = reg1 r2 <-> reg2 r1 = reg2 r2) :
    Exists fun pi : DataPerm D => forall r : R, Option.map pi.toFun (reg1 r) = reg2 r := by
  let rs := distinctRegsBy reg1 regs
  have hspec := distinctRegsBy_spec reg1 regs
  have hal := filterMap_regs_align reg1 reg2 hdef heq rs (fun r hm => (hspec.1 r hm).2)
  cases DataPerm.extendBij (rs.filterMap reg1) (rs.filterMap reg2)
      hspec.2.1 (hal.2.2.1 hspec.2.1) (hal.1.trans hal.2.1.symm) with
  | intro pi hpi =>
      refine Exists.intro pi (fun r => ?_)
      cases hr1 : reg1 r with
      | none =>
          have hd := hdef r; rw [hr1] at hd
          cases h2 : reg2 r with | none => rfl | some _ => rw [h2] at hd; cases hd
      | some d1 =>
          cases hspec.2.2 r d1 (hcov r) hr1 with | intro r0 hr0 =>
          cases List.getElem_of_mem hr0.1 with | intro i hi =>
          cases hi with | intro hlt heqi =>
          have h1i : i < (rs.filterMap reg1).length := by rw [hal.1]; exact hlt
          have h2i : i < (rs.filterMap reg2).length := by rw [hal.2.1]; exact hlt
          have hget := hal.2.2.2 i hlt h1i h2i
          have hr0_1 : (rs.filterMap reg1)[i]'h1i = d1 := by
            have h0 := hget.1; rw [heqi, hr0.2] at h0; exact Option.some.inj h0.symm
          cases hpi.1 i h1i with | intro _ hpi_i =>
          have hr2_eq : reg2 r = reg2 r0 := (heq r r0).mp (hr1.trans hr0.2.symm)
          rw [Option.map_some, <- hr0_1, hpi_i, hr2_eq, <- heqi, hget.2]

/-- `Lemma 48`: register-partition permutation aligning `val1.reg` to `val2.reg` while fixing all
    data values stored in `inR1`, preserving the exact transition sequence `symTrace`. -/
theorem lemma48_register_partition_perm {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    (S : SSRT Sigma Gamma) (inR1 : S.R -> Bool) (q : S.Q)
    (val1 val2 : SSRTVal S.R S.X Gamma D)
    (hcoinc : forall r, inR1 r = true -> val1.reg r = val2.reg r)
    (hdef : forall r, (val1.reg r).isSome = (val2.reg r).isSome)
    (heq : forall r1 r2, val1.reg r1 = val1.reg r2 <-> val2.reg r1 = val2.reg r2)
    (hdisj1 : forall r1 r2 d, inR1 r1 = true -> inR1 r2 = false ->
      val1.reg r1 = some d -> Not (val1.reg r2 = some d))
    (hdisj2 : forall r1 r2 d, inR1 r1 = true -> inR1 r2 = false ->
      val2.reg r1 = some d -> Not (val2.reg r2 = some d)) :
    Exists fun pi : DataPerm D =>
      (forall r d, inR1 r = true -> val1.reg r = some d -> pi.toFun d = d) /\
      (forall r : S.R, Option.map pi.toFun (val1.reg r) = val2.reg r) /\
      (forall v : Dataword Sigma D, symTrace S q val2.reg (permWord pi v) = symTrace S q val1.reg v) := by
  let regs1 := S.regs.filter (fun r => inR1 r)
  let regs2 := S.regs.filter (fun r => !(inR1 r))
  let rs1 := distinctRegsBy val1.reg regs1
  let rs2 := distinctRegsBy val1.reg regs2
  have hsp1 := distinctRegsBy_spec val1.reg regs1
  have hsp2 := distinctRegsBy_spec val1.reg regs2
  have hal2 := filterMap_regs_align val1.reg val2.reg hdef heq rs2 (fun r hm => (hsp2.1 r hm).2)
  have hdisjX : forall c, LMem c (rs1.filterMap val1.reg) -> Not (LMem c (rs2.filterMap val1.reg)) := by
    intro c hc hcx
    cases List.mem_filterMap.mp hc with | intro r1 hr1 =>
    cases List.mem_filterMap.mp hcx with | intro r2 hr2 =>
    have h1 := (List.mem_filter.mp (hsp1.1 r1 hr1.1).1).2
    have h2 : inR1 r2 = false := by
      have hm := (List.mem_filter.mp (hsp2.1 r2 hr2.1).1).2
      cases hb : inR1 r2 with | false => rfl | true => rw [hb] at hm; cases hm
    exact hdisj1 r1 r2 c h1 h2 hr1.2 hr2.2
  have hdisjY : forall c, LMem c (rs1.filterMap val1.reg) -> Not (LMem c (rs2.filterMap val2.reg)) := by
    intro c hc hcy
    cases List.mem_filterMap.mp hc with | intro r1 hr1 =>
    cases List.mem_filterMap.mp hcy with | intro r2 hr2 =>
    have h1 := (List.mem_filter.mp (hsp1.1 r1 hr1.1).1).2
    have h2 : inR1 r2 = false := by
      have hm := (List.mem_filter.mp (hsp2.1 r2 hr2.1).1).2
      cases hb : inR1 r2 with | false => rfl | true => rw [hb] at hm; cases hm
    exact hdisj2 r1 r2 c h1 h2 ((hcoinc r1 h1).symm.trans hr1.2) hr2.2
  cases DataPerm.extendBijFixing (rs1.filterMap val1.reg) (rs2.filterMap val1.reg)
      (rs2.filterMap val2.reg) hsp1.2.1 hsp2.2.1 (hal2.2.2.1 hsp2.2.1)
      hdisjX hdisjY (hal2.1.trans hal2.2.1.symm) with
  | intro pi hpi =>
      have hfix : forall r d, inR1 r = true -> val1.reg r = some d -> pi.toFun d = d := by
        intro r d hr1 hd
        cases hsp1.2.2 r d (List.mem_filter.mpr (And.intro (S.mem_regs r) hr1)) hd with | intro r0 hr0 =>
        exact hpi.1 d (List.mem_filterMap.mpr (Exists.intro r0 (And.intro hr0.1 hr0.2)))
      have hreg_all : forall r : S.R, Option.map pi.toFun (val1.reg r) = val2.reg r := by
        intro r; cases h1 : inR1 r with
        | true =>
            rw [<- hcoinc r h1]
            cases hv1 : val1.reg r with | none => rfl | some d => simp [hfix r d h1 hv1]
        | false =>
            cases hv1 : val1.reg r with
            | none =>
                have hd := hdef r; rw [hv1] at hd
                cases h2 : val2.reg r with | none => rfl | some _ => rw [h2] at hd; cases hd
            | some d1 =>
                have hmr : LMem r regs2 := List.mem_filter.mpr (And.intro (S.mem_regs r) (by simp [h1]))
                cases hsp2.2.2 r d1 hmr hv1 with | intro r0 hr0 =>
                cases List.getElem_of_mem hr0.1 with | intro i hi =>
                cases hi with | intro hlt heqi =>
                have h1i : i < (rs2.filterMap val1.reg).length := by rw [hal2.1]; exact hlt
                have h2i : i < (rs2.filterMap val2.reg).length := by rw [hal2.2.1]; exact hlt
                have hget := hal2.2.2.2 i hlt h1i h2i
                have hr0_1 : (rs2.filterMap val1.reg)[i]'h1i = d1 := by
                  have h0 := hget.1; rw [heqi, hr0.2] at h0; exact Option.some.inj h0.symm
                cases hpi.2 i h1i with | intro _ hpi_i =>
                have hr2_eq : val2.reg r = val2.reg r0 := (heq r r0).mp (hv1.trans hr0.2.symm)
                rw [Option.map_some, <- hr0_1, hpi_i, hr2_eq, <- heqi, hget.2]
      refine Exists.intro pi (And.intro hfix (And.intro hreg_all (fun v => ?_)))
      have hfn : val2.reg = fun r => Option.map pi.toFun (val1.reg r) := by
        funext r; exact (hreg_all r).symm
      rw [hfn]; exact symTrace_perm S pi v q val1.reg

/-- `Lemma 49`: for `EquivSSRT`-equivalent prefixes `u1, u2` equalized by `E`, every non-empty
    suffix `v` induces the same duplicate-free arrangement list `arrs` for the left blocks of
    `f(E(u1)(u1) | v_bar)` and `f(E(u2)(u2) | v_bar)`. -/
theorem lemma49_equalized_left_blocks {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    [Infinite D] {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D}
    (himpl : SSRTImplements S f) (E : EqualizingScheme f)
    {u1 u2 : Dataword Sigma D} (heqv : EquivSSRT S f u1 u2)
    {q1 q2 : S.Q} {val1 val2 : SSRTVal S.R S.X Gamma D}
    (hrun1 : runSSRT S (E.eqWord u1) = some (q1, val1, (E.eqWord u1).length))
    (hrun2 : runSSRT S (E.eqWord u2) = some (q2, val2, (E.eqWord u2).length))
    (v : Dataword Sigma D) (hv : Not (v = [])) :
    Exists fun arrs : List (List S.X) =>
      (forall chi, LMem chi arrs -> chi.Nodup) /\
      concreteOriginBlocks (fOutR f (E.eqWord u1) v) = arrs.map (evalDVars val1.var) /\
      concreteOriginBlocks (fOutR f (E.eqWord u2) v) = arrs.map (evalDVars val2.var) := by
  have hinv := ssrt_permInvariant himpl
  have hn := ssrt_withoutDataPeeking himpl
  have heq_ssrt := equivSSRT_equivalence himpl
  have heq_eq : EquivSSRT S f (E.eqWord u1) (E.eqWord u2) :=
    heq_ssrt.trans (equivSSRT_perm himpl (E.perm u1) u1)
      (heq_ssrt.trans heqv (heq_ssrt.symm (equivSSRT_perm himpl (E.perm u2) u2)))
  cases heq_eq with | intro q hq => cases hq with | intro v1 hv1 => cases hv1 with | intro v2 hspec =>
  have hc1 := hspec.1.symm.trans hrun1; injection hc1 with hp1
  have hc2 := hspec.2.1.symm.trans hrun2; injection hc2 with hp2
  have hq1 : q = q1 := (Prod.mk.inj hp1).1
  have hv1e : v1 = val1 := (Prod.mk.inj (Prod.mk.inj hp1).2).1
  have hq2 : q = q2 := (Prod.mk.inj hp2).1
  have hv2e : v2 = val2 := (Prod.mk.inj (Prod.mk.inj hp2).2).1
  rw [hv1e, hv2e, hq1] at hspec
  have hqeq : q2 = q1 := hq2.symm.trans hq1
  rw [hqeq] at hrun2
  let w1 := E.eqWord u1; let w2 := E.eqWord u2
  let inR1 : S.R -> Bool := fun r => (regAiflSlot f w1 val1.reg r).isSome
  have hcoinc : forall r, inR1 r = true -> val1.reg r = val2.reg r := by
    intro r hr1; dsimp only [inR1] at hr1
    cases hs1 : regAiflSlot f w1 val1.reg r with
    | none => rw [hs1] at hr1; cases hr1
    | some p =>
        cases p with | mk idx tp =>
        have hs2 : regAiflSlot f w2 val2.reg r = some (idx, tp) := (hspec.2.2.2.2.1 r).symm.trans hs1
        cases (regAiflSlot_eq_some_iff f w1 val1.reg r idx tp).mp hs1 with | intro d1 hd1 =>
        cases (regAiflSlot_eq_some_iff f w2 val2.reg r idx tp).mp hs2 with | intro d2 hd2 =>
        cases (findDatumIdx?_eq_some_iff d1 (ifl f w1) (nodup_ifl f w1) idx).mp hd1.2.1 with | intro hlt1 hget1 =>
        cases (findDatumIdx?_eq_some_iff d2 (ifl f w2) (nodup_ifl f w2) idx).mp hd2.2.1 with | intro hlt2 hget2 =>
        rw [hd1.1, hd2.1, hget1.symm.trans (eqWord_ifl_getElem hinv E u1 idx hlt1),
          hget2.symm.trans (eqWord_ifl_getElem hinv E u2 idx hlt2)]
  have hdisj1 : forall r1 r2 d, inR1 r1 = true -> inR1 r2 = false ->
      val1.reg r1 = some d -> Not (val1.reg r2 = some d) := fun r1 r2 d h1 h2 hr1 hr2 => by
    have hsame : regAiflSlot f w1 val1.reg r1 = regAiflSlot f w1 val1.reg r2 := by
      unfold regAiflSlot; rw [hr1, hr2]
    dsimp only [inR1] at h1 h2; rw [hsame] at h1; rw [h1] at h2; cases h2
  have hdisj2 : forall r1 r2 d, inR1 r1 = true -> inR1 r2 = false ->
      val2.reg r1 = some d -> Not (val2.reg r2 = some d) := fun r1 r2 d h1 h2 hr1 hr2 => by
    have hsame : regAiflSlot f w2 val2.reg r1 = regAiflSlot f w2 val2.reg r2 := by
      unfold regAiflSlot; rw [hr1, hr2]
    dsimp only [inR1] at h1 h2; rw [hspec.2.2.2.2.1 r1, hsame, <- hspec.2.2.2.2.1 r2] at h1
    rw [h1] at h2; cases h2
  cases lemma48_register_partition_perm S inR1 q1 val1 val2 hcoinc hspec.2.2.1 hspec.2.2.2.1
      hdisj1 hdisj2 with
  | intro pi hpi =>
      have hfix_vuln : forall d, Vulnerable f d w2 -> pi.toFun d = d := fun d hvuln => by
        have hifl_w2 : LMem d (ifl f w2) :=
          mem_ifl_iff.mpr (And.intro (lemma40_vulnerable_mem hinv hn hvuln) (Or.inr hvuln))
        cases lemma35_ifl_in_regs himpl w2 hrun2 hifl_w2 with | intro r hr =>
        have hr_in1 : inR1 r = true := by
          dsimp only [inR1]; rw [hspec.2.2.2.2.1 r]; unfold regAiflSlot; simp only [hr]
          cases hfi : findDatumIdx? d (ifl f w2) with
          | none => exact absurd hifl_w2 ((findDatumIdx?_eq_none_iff d (ifl f w2)).mp hfi)
          | some _ => rfl
        exact hpi.1 r d hr_in1 ((hcoinc r hr_in1).trans hr)
      have hfr2_eq : fOutR f w2 (permWord pi v) = fOutR f w2 v := lemma42_perm_non_vuln hfix_vuln
      have hv_p : Not (permWord pi v = []) := fun h0 =>
        hv (by have h1 := congrArg (permWord pi.symm) h0; simpa [permWord] using h1)
      cases fOutLz_and_fOutR_of_symTemplate himpl hv hrun1 with | intro sas1 hs1 =>
      cases fOutLz_and_fOutR_of_symTemplate himpl hv_p hrun2 with | intro sas2 hs2 =>
      have hreg_fn : val2.reg = fun r => Option.map pi.toFun (val1.reg r) := by
        funext r; exact (hpi.2.1 r).symm
      have htp := symTemplate_perm S pi q1 val1.reg v
      rw [<- hreg_fn, hs1.1, hs2.1, Option.map_some, Option.some.injEq] at htp
      have hemp : (fun x => (val1.var x).isEmpty) = (fun x => (val2.var x).isEmpty) := by
        funext x; have hx := hspec.2.2.2.2.2.1 x
        cases hv1x : val1.var x <;> cases hv2x : val2.var x
        . rfl
        . rw [hv1x, hv2x] at hx; cases (hx.mp rfl)
        . rw [hv1x, hv2x] at hx; cases (hx.mpr rfl)
        . rfl
      let sk := symCollapseR (fun x => (val1.var x).isEmpty) sas1
      refine Exists.intro (skeletonArrangements sk) (And.intro ?_ (And.intro ?_ ?_))
      . intro chi hchi
        have hmem_sk : LMem (.inr chi) sk := by
          suffices h : forall s : List (Sum Unit (List S.X)),
              LMem chi (skeletonArrangements s) -> LMem (.inr chi) s from h sk hchi
          intro s; induction s with
          | nil => intro hm; cases hm
          | cons hd _ ihr =>
              cases hd with
              | inl u => cases u; intro hm; exact List.mem_cons_of_mem _ (ihr hm)
              | inr c =>
                  intro hm; rcases List.mem_cons.mp hm with rfl | hm'
                  . exact List.mem_cons_self ..
                  . exact List.mem_cons_of_mem _ (ihr hm')
        exact symCollapseR_block_nodup _ hs1.2.1 hmem_sk
      . rw [hs1.2.2.2]; exact concreteOriginBlocks_evalSkeletonR val1.var sk (symCollapseR_wf _ sas1)
      . rw [<- hfr2_eq, hs2.2.2.2, htp, symCollapseR_perm, <- hemp]
        exact concreteOriginBlocks_evalSkeletonR val2.var sk (by rw [<- hemp]; exact symCollapseR_wf _ sas1)

end InfluencingRegistersAndLemmas48_49

/-! ## Section 4: Finite Index of `EquivSSRT`, Lemma 37, and Flagship Theorem 9 -/

section MyhillNerodeTheorem9

-- `FiniteAlpha` instance for `InflType`.
instance instFiniteAlphaInflType : FiniteAlpha InflType where
  elems := [.m, .v, .vm]
  elems_nodup := by decide
  mem_elems := fun t => by cases t <;> simp [LMem]

private def isNodupB {alpha : Type} [DecidableEq alpha] : List alpha -> Bool
  | [] => true
  | x :: xs => !(memListB x xs) && isNodupB xs

private theorem isNodupB_eq_true_iff {alpha : Type} [DecidableEq alpha] :
    forall xs : List alpha, isNodupB xs = true <-> xs.Nodup
  | [] => by simp [isNodupB]
  | x :: xs => by
      simp only [isNodupB, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, isNodupB_eq_true_iff xs]
      have hnot : memListB x xs = false <-> Not (LMem x xs) :=
        Iff.intro (fun h hm => by rw [(memListB_eq_true_iff x xs).mpr hm] at h; cases h)
          (fun h => Bool.eq_false_iff.mpr (fun ht => h ((memListB_eq_true_iff x xs).mp ht)))
      exact Iff.intro (fun h => And.intro (hnot.mp h.1) h.2) (fun h => And.intro (hnot.mpr h.1) h.2)

/-- Finite enumeration of all arrangements (duplicate-free lists) of subsets of `S.X`. -/
def allArrangements {Sigma Gamma : Type} (S : SSRT Sigma Gamma) : List (List S.X) :=
  ((allBoundedLists S.vars S.vars.length).map Subtype.val).filter isNodupB

/-- Every duplicate-free list `chi` over `S.X` belongs to `allArrangements S`. -/
theorem mem_allArrangements {Sigma Gamma : Type} (S : SSRT Sigma Gamma)
    {chi : List S.X} (hnd : chi.Nodup) : LMem chi (allArrangements S) := by
  have hle : chi.length <= S.vars.length :=
    nodup_length_le_of_subset chi S.vars hnd (fun x _ => S.mem_vars x)
  exact List.mem_filter.mpr (And.intro
    (List.mem_map.mpr (Exists.intro (Subtype.mk chi hle)
      (And.intro (mem_allBoundedLists S.mem_vars S.vars.length (Subtype.mk chi hle)) rfl)))
    ((isNodupB_eq_true_iff chi).mpr hnd))

/-- Finite configuration signature type for `EquivSSRT S f`. -/
abbrev SSRTSig {Sigma Gamma : Type} (S : SSRT Sigma Gamma) : Type :=
  Prod (Fin S.states.length)
    (Prod (Fin S.regs.length -> Bool)
      (Prod (Fin S.regs.length -> Fin S.regs.length -> Bool)
        (Prod (Fin S.regs.length -> Option (Prod (Fin S.regs.length) InflType))
          (Prod (Fin S.vars.length -> Bool)
            (Prod (Fin (allArrangements S).length -> Fin (allArrangements S).length -> Bool)
              (Prod Bool (Fin (allArrangements S).length -> Bool)))))))

-- Helper evaluating `dite` in the positive branch.
private theorem dite_true_eq_some {alpha : Type} {P : Prop} {f : P -> alpha} (h : P) :
    (@dite (Option alpha) P (Classical.propDecidable P) (fun hp => some (f hp)) (fun _ => none)) = some (f h) := by
  cases Classical.propDecidable P with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

/-- Map any finite-alphabet signature refining `Rel` to a `FiniteIndex Rel` witness. -/
theorem finiteIndex_of_finiteAlpha_map {alpha beta : Type} [FiniteAlpha beta]
    {Rel : alpha -> alpha -> Prop} (sig : alpha -> beta)
    (href : forall x y, sig x = sig y -> Rel x y) : FiniteIndex Rel := by
  let reps : List alpha :=
    (FiniteAlpha.elems (alpha := beta)).filterMap (fun b =>
      @dite (Option alpha) (Exists fun x : alpha => sig x = b) (Classical.propDecidable _)
        (fun h => some (Classical.choose h)) (fun _ => none))
  refine Exists.intro reps (fun x => ?_)
  have hex : Exists fun y : alpha => sig y = sig x := Exists.intro x rfl
  refine Exists.intro (Classical.choose hex) (And.intro ?_ (href x _ (Classical.choose_spec hex).symm))
  exact List.mem_filterMap.mpr (Exists.intro (sig x)
    (And.intro (FiniteAlpha.mem_elems (sig x)) (dite_true_eq_some hex)))

private def idxInList {alpha : Type} [DecidableEq alpha] (xs : List alpha)
    (hcov : forall a : alpha, LMem a xs) (a : alpha) : Fin xs.length :=
  match findDatumIdx? a xs with
  | some i => if hi : i < xs.length then Fin.mk i hi else Fin.mk 0 (List.length_pos_of_mem (hcov a))
  | none => Fin.mk 0 (List.length_pos_of_mem (hcov a))

private theorem getElem_idxInList {alpha : Type} [DecidableEq alpha] (xs : List alpha)
    (hnd : xs.Nodup) (hcov : forall a : alpha, LMem a xs) (a : alpha) :
    xs[idxInList xs hcov a] = a := by
  cases hf : findDatumIdx? a xs with
  | none => exact absurd (hcov a) ((findDatumIdx?_eq_none_iff a xs).mp hf)
  | some i =>
      cases (findDatumIdx?_eq_some_iff a xs hnd i).mp hf with | intro hlt hget =>
      have hidx : idxInList xs hcov a = Fin.mk i hlt := by
        unfold idxInList; simp only [hf, hlt, dite_true]
      exact (congrArg (fun k : Fin xs.length => xs[k]) hidx).trans hget

/-- `EquivSSRT S f` has finite index whenever `S` implements `f`. -/
theorem equivSSRT_finiteIndex {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f) :
    FiniteIndex (EquivSSRT S f) := by
  let arrs := allArrangements S
  let cfgOf : Dataword Sigma D -> Prod S.Q (SSRTVal S.R S.X Gamma D) := fun u =>
    (Classical.choose (runSSRT_of_implements himpl u),
     Classical.choose (Classical.choose_spec (runSSRT_of_implements himpl u)))
  have hcfg : forall u, runSSRT S u = some ((cfgOf u).1, (cfgOf u).2, u.length) := fun u =>
    (Classical.choose_spec (Classical.choose_spec (runSSRT_of_implements himpl u))).1
  let sig : Dataword Sigma D -> SSRTSig S := fun u =>
    let q := (cfgOf u).1; let val := (cfgOf u).2
    (idxInList S.states S.mem_states q,
     fun i => (val.reg S.regs[i]).isSome,
     fun i j => decide (val.reg S.regs[i] = val.reg S.regs[j]),
     fun i => match regAiflSlot f u val.reg S.regs[i] with
       | none => none
       | some (idx, tp) => if hi : idx < S.regs.length then some (Fin.mk idx hi, tp) else none,
     fun i => (val.var S.vars[i]).isEmpty,
     fun a b => @decide (evalDVars val.var arrs[a] = evalDVars val.var arrs[b]) (Classical.propDecidable _),
     (f.run u).isEmpty,
     fun a => @decide (f.run u = evalDVars val.var arrs[a]) (Classical.propDecidable _))
  refine finiteIndex_of_finiteAlpha_map sig (fun u1 u2 hsig => ?_)
  have hQ : (cfgOf u1).1 = (cfgOf u2).1 := by
    have h1 := getElem_idxInList S.states S.states_nodup S.mem_states (cfgOf u1).1
    have h2 := getElem_idxInList S.states S.states_nodup S.mem_states (cfgOf u2).1
    rw [<- h1, <- h2]; exact congrArg (fun i : Fin S.states.length => S.states[i]) (Prod.mk.inj hsig).1
  have ht1 := (Prod.mk.inj hsig).2; have hDef := (Prod.mk.inj ht1).1
  have ht2 := (Prod.mk.inj ht1).2; have hEq := (Prod.mk.inj ht2).1
  have ht3 := (Prod.mk.inj ht2).2; have hSlot := (Prod.mk.inj ht3).1
  have ht4 := (Prod.mk.inj ht3).2; have hEmp := (Prod.mk.inj ht4).1
  have ht5 := (Prod.mk.inj ht4).2; have hArr := (Prod.mk.inj ht5).1
  have ht6 := (Prod.mk.inj ht5).2; have hNil := (Prod.mk.inj ht6).1; have hOut := (Prod.mk.inj ht6).2
  let val1 := (cfgOf u1).2; let val2 := (cfgOf u2).2
  have hrun2 : runSSRT S u2 = some ((cfgOf u1).1, val2, u2.length) := by rw [hQ]; exact hcfg u2
  have hslot_lt : forall u r idx tp, regAiflSlot f u (cfgOf u).2.reg r = some (idx, tp) ->
      idx < S.regs.length := fun u r idx tp hs => by
    cases (regAiflSlot_eq_some_iff f u (cfgOf u).2.reg r idx tp).mp hs with | intro d hd =>
    cases (findDatumIdx?_eq_some_iff d (ifl f u) (nodup_ifl f u) idx).mp hd.2.1 with | intro hlt _ =>
    exact Nat.lt_of_lt_of_le hlt (ifl_length_le_regs himpl u)
  refine Exists.intro (cfgOf u1).1 (Exists.intro val1 (Exists.intro val2
    (And.intro (hcfg u1) (And.intro hrun2 (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))
  . intro r
    have hd := congrFun hDef (idxInList S.regs S.mem_regs r)
    rwa [getElem_idxInList S.regs S.regs_nodup S.mem_regs r] at hd
  . intro r1 r2
    have he := congrFun (congrFun hEq (idxInList S.regs S.mem_regs r1)) (idxInList S.regs S.mem_regs r2)
    rw [getElem_idxInList S.regs S.regs_nodup S.mem_regs r1,
      getElem_idxInList S.regs S.regs_nodup S.mem_regs r2] at he
    have hd1 := @decide_eq_true_eq (val1.reg r1 = val1.reg r2) _
    have hd2 := @decide_eq_true_eq (val2.reg r1 = val2.reg r2) _
    rw [<- hd1, <- hd2]; exact iff_of_eq (congrArg (fun b => b = true) he)
  . intro r
    have hs := congrFun hSlot (idxInList S.regs S.mem_regs r)
    rw [getElem_idxInList S.regs S.regs_nodup S.mem_regs r] at hs
    change (match regAiflSlot f u1 val1.reg r with
        | none => none
        | some (idx, tp) => if hi : idx < S.regs.length then some (Fin.mk idx hi, tp) else none) =
      (match regAiflSlot f u2 val2.reg r with
        | none => none
        | some (idx, tp) => if hi : idx < S.regs.length then some (Fin.mk idx hi, tp) else none) at hs
    cases hs1 : regAiflSlot f u1 val1.reg r with
    | none =>
        cases hs2 : regAiflSlot f u2 val2.reg r with
        | none => rfl
        | some p2 =>
            cases p2 with | mk i2 t2 =>
            have hlt2 := hslot_lt u2 r i2 t2 hs2
            simp only [hs1, hs2, hlt2, dite_true] at hs; cases hs
    | some p1 =>
        cases p1 with | mk i1 t1 =>
        have hlt1 := hslot_lt u1 r i1 t1 hs1
        cases hs2 : regAiflSlot f u2 val2.reg r with
        | none => simp only [hs1, hs2, hlt1, dite_true] at hs; cases hs
        | some p2 =>
            cases p2 with | mk i2 t2 =>
            have hlt2 := hslot_lt u2 r i2 t2 hs2
            simp only [hs1, hs2, hlt1, hlt2, dite_true, Option.some.injEq] at hs
            have hi_eq : i1 = i2 := congrArg Fin.val (Prod.mk.inj hs).1
            rw [hi_eq, (Prod.mk.inj hs).2]
  . intro x
    have he := congrFun hEmp (idxInList S.vars S.mem_vars x)
    rw [getElem_idxInList S.vars S.vars_nodup S.mem_vars x] at he
    change (val1.var x).isEmpty = (val2.var x).isEmpty at he
    cases hv1 : val1.var x <;> cases hv2 : val2.var x <;> simp [hv1, hv2] at he |-
  . intro c1 c2 hnd1 hnd2
    cases List.getElem_of_mem (mem_allArrangements S hnd1) with | intro i1 hi1 =>
    cases hi1 with | intro hlt1 heq1 =>
    cases List.getElem_of_mem (mem_allArrangements S hnd2) with | intro i2 hi2 =>
    cases hi2 with | intro hlt2 heq2 =>
    have ha := congrFun (congrFun hArr (Fin.mk i1 hlt1)) (Fin.mk i2 hlt2)
    change @decide (evalDVars val1.var (arrs[i1]'hlt1) = evalDVars val1.var (arrs[i2]'hlt2))
        (Classical.propDecidable _) =
      @decide (evalDVars val2.var (arrs[i1]'hlt1) = evalDVars val2.var (arrs[i2]'hlt2))
        (Classical.propDecidable _) at ha
    rw [heq1, heq2] at ha
    have hd1 := @decide_eq_true_eq (evalDVars val1.var c1 = evalDVars val1.var c2) (Classical.propDecidable _)
    have hd2 := @decide_eq_true_eq (evalDVars val2.var c1 = evalDVars val2.var c2) (Classical.propDecidable _)
    rw [<- hd1, <- hd2, ha]
  . cases hf1 : f.run u1 <;> cases hf2 : f.run u2 <;> simp [hf1, hf2] at hNil |-
  . intro chi hnd
    cases List.getElem_of_mem (mem_allArrangements S hnd) with | intro i hi =>
    cases hi with | intro hlt heqi =>
    have ho := congrFun hOut (Fin.mk i hlt)
    change @decide (f.run u1 = evalDVars val1.var (arrs[i]'hlt)) (Classical.propDecidable _) =
      @decide (f.run u2 = evalDVars val2.var (arrs[i]'hlt)) (Classical.propDecidable _) at ho
    rw [heqi] at ho
    have hd1 := @decide_eq_true_eq (f.run u1 = evalDVars val1.var chi) (Classical.propDecidable _)
    have hd2 := @decide_eq_true_eq (f.run u2 = evalDVars val2.var chi) (Classical.propDecidable _)
    rw [<- hd1, <- hd2, ho]

private theorem equivSSRT_fOutR_eq_iff {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f)
    {u1 u2 : Dataword Sigma D} {q : S.Q} {val1 val2 : SSRTVal S.R S.X Gamma D} (pi : DataPerm D)
    (hrun1 : runSSRT S u1 = some (q, val1, u1.length))
    (hrun2 : runSSRT S u2 = some (q, val2, u2.length))
    (hreg_pi : forall r : S.R, Option.map pi.toFun (val2.reg r) = val1.reg r)
    (hemp : forall x : S.X, val1.var x = [] <-> val2.var x = [])
    (harr : forall chi1 chi2 : List S.X, chi1.Nodup -> chi2.Nodup ->
      (evalDVars val1.var chi1 = evalDVars val1.var chi2 <->
       evalDVars val2.var chi1 = evalDVars val2.var chi2))
    (hnil : f.run u1 = [] <-> f.run u2 = [])
    (hout : forall chi : List S.X, chi.Nodup ->
      (f.run u1 = evalDVars val1.var chi <-> f.run u2 = evalDVars val2.var chi))
    (w1 w2 : Dataword Sigma D) :
    fOutR f u1 w1 = fOutR f u1 w2 <->
      fOutR f (permWord pi u2) w1 = fOutR f (permWord pi u2) w2 := by
  let u2p := permWord pi u2; let val2p := permSSRTVal pi val2
  have hinv := ssrt_permInvariant himpl
  have hrun2p : runSSRT S u2p = some (q, val2p, u2p.length) := by
    rw [permWord_length]; exact proposition33_runSSRT_perm S pi u2 hrun2
  have hreg_eq : val2p.reg = val1.reg := by funext r; exact hreg_pi r
  have hemp_fn : (fun x => (val1.var x).isEmpty) = (fun x => (val2p.var x).isEmpty) := by
    funext x; have hx := hemp x
    cases h1 : val1.var x <;> cases h2 : val2.var x
    . simp [val2p, permSSRTVal, permOriginWord, h2]
    . rw [h1, h2] at hx; cases (hx.mp rfl)
    . rw [h1, h2] at hx; cases (hx.mpr rfl)
    . simp [val2p, permSSRTVal, permOriginWord, h2]
  have harr_p : forall c1 c2 : List S.X, c1.Nodup -> c2.Nodup ->
      (evalDVars val1.var c1 = evalDVars val1.var c2 <-> evalDVars val2p.var c1 = evalDVars val2p.var c2) :=
    fun c1 c2 h1 h2 => by
      rw [evalDVars_perm, evalDVars_perm]
      exact (harr c1 c2 h1 h2).trans (Iff.intro (fun h => by rw [h]) (fun h => permOriginWord_inj pi h))
  have hout_p : forall c : List S.X, c.Nodup ->
      (f.run u1 = evalDVars val1.var c <-> f.run u2p = evalDVars val2p.var c) := fun c hc => by
    rw [hinv pi u2, evalDVars_perm]
    exact (hout c hc).trans (Iff.intro (fun h => by rw [h]) (fun h => permOriginWord_inj pi h))
  have hnil_p : f.run u1 = [] <-> f.run u2p = [] := by
    rw [hinv pi u2]; exact hnil.trans (by cases f.run u2 <;> simp [permOriginWord])
  have hnil_vs : forall (w : Dataword Sigma D), Not (w = []) ->
      (fOutR f u1 [] = fOutR f u1 w <-> fOutR f u2p [] = fOutR f u2p w) := fun w hw => by
    cases fOutLz_and_fOutR_of_symTemplate himpl hw hrun1 with | intro sas1 hs1 =>
    cases fOutLz_and_fOutR_of_symTemplate himpl hw hrun2p with | intro sas2 hs2 =>
    rw [hreg_eq, hs1.1, Option.some.injEq] at hs2; have hsas := hs2.1; subst hsas
    have hwf := symCollapseR_wf (fun x => (val1.var x).isEmpty) sas1
    rw [fOutR_nil_eq, fOutR_nil_eq, hs1.2.2.2, hs2.2.2.2, <- hemp_fn]
    cases hsk : symCollapseR (fun x => (val1.var x).isEmpty) sas1 with
    | nil =>
        have hm0 : forall ws : OriginWord Gamma D,
            ws.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) = [] <-> ws = [] :=
          fun ws => by cases ws <;> simp
        simp only [evalSkeletonR, hm0]; exact hnil_p
    | cons hd rest =>
        cases hd with
        | inl u =>
            cases u; simp only [evalSkeletonR]
            have hno : forall (ws : OriginWord Gamma D) rs,
                Not (ws.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) = .abstract .right :: rs) :=
              fun ws _ h => by cases ws <;> cases h
            exact Iff.intro (fun h => absurd h (hno _ _)) (fun h => absurd h (hno _ _))
        | inr chi =>
            cases rest with
            | nil =>
                simp only [evalSkeletonR, List.append_nil]
                have hnd_chi := symCollapseR_block_nodup _ hs1.2.1 (by rw [hsk]; exact List.mem_cons_self ..)
                have hinj : forall (xs ys : OriginWord Gamma D),
                    xs.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) =
                      ys.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) <-> xs = ys :=
                  fun xs ys => by simpa using concrete_append_eq_iff xs ys [] [] (Or.inl rfl) (Or.inl rfl)
                rw [hinj, hinj]; exact hout_p chi hnd_chi
            | cons nxt rest2 =>
                cases nxt with
                | inr _ => rw [hsk] at hwf; exact False.elim hwf
                | inl u =>
                    cases u; simp only [evalSkeletonR]
                    have hno_abs : forall (ws1 ws2 : OriginWord Gamma D) rs,
                        Not (ws1.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) =
                          ws2.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2)) ++
                            (.abstract .right :: rs)) := fun ws1 ws2 rs heq0 => by
                      have hm : LMem (.abstract .right)
                          (ws1.map (fun t => FactoredAtom.concrete t.1 t.2.1 (Int.ofNat t.2.2))) := by
                        rw [heq0]; exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
                      cases List.mem_map.mp hm with | intro _ htr => cases htr.2
                    exact Iff.intro (fun h => absurd h (hno_abs _ _ _)) (fun h => absurd h (hno_abs _ _ _))
  by_cases hw1 : w1 = []
  . subst hw1; by_cases hw2 : w2 = []
    . subst hw2; exact Iff.intro (fun _ => rfl) (fun _ => rfl)
    . exact hnil_vs w2 hw2
  . by_cases hw2 : w2 = []
    . subst hw2
      exact Iff.intro (fun h => ((hnil_vs w1 hw1).mp h.symm).symm)
        (fun h => ((hnil_vs w1 hw1).mpr h.symm).symm)
    . cases fOutLz_and_fOutR_of_symTemplate himpl hw1 hrun1 with | intro sas1 hs1 =>
      cases fOutLz_and_fOutR_of_symTemplate himpl hw2 hrun1 with | intro sas2 hs2 =>
      cases fOutLz_and_fOutR_of_symTemplate himpl hw1 hrun2p with | intro sas1p hs1p =>
      cases fOutLz_and_fOutR_of_symTemplate himpl hw2 hrun2p with | intro sas2p hs2p =>
      rw [hreg_eq, hs1.1, Option.some.injEq] at hs1p; have h1e := hs1p.1; subst h1e
      rw [hreg_eq, hs2.1, Option.some.injEq] at hs2p; have h2e := hs2p.1; subst h2e
      let sk1 := symCollapseR (fun x => (val1.var x).isEmpty) sas1
      let sk2 := symCollapseR (fun x => (val1.var x).isEmpty) sas2
      have hwf1 := symCollapseR_wf (fun x => (val1.var x).isEmpty) sas1
      have hwf2 := symCollapseR_wf (fun x => (val1.var x).isEmpty) sas2
      rw [hs1.2.2.2, hs2.2.2.2, hs1p.2.2.2, hs2p.2.2.2, <- hemp_fn,
        evalSkeletonR_eq_iff val1.var sk1 sk2 hwf1 hwf2,
        evalSkeletonR_eq_iff val2p.var sk1 sk2 (by rw [<- hemp_fn]; exact hwf1) (by rw [<- hemp_fn]; exact hwf2)]
      have hstep : forall (i : Nat) (h1 : i < sk1.length) (h2 : i < sk2.length),
          skeletonCellEq val1.var (sk1[i]'h1) (sk2[i]'h2) <->
          skeletonCellEq val2p.var (sk1[i]'h1) (sk2[i]'h2) := by
        intro i h1 h2
        cases hs1i : sk1[i]'h1 with
        | inl u => cases u; cases sk2[i]'h2 <;> exact Iff.rfl
        | inr chi1 =>
            cases hs2i : sk2[i]'h2 with
            | inl u => cases u; exact Iff.rfl
            | inr chi2 =>
                exact harr_p chi1 chi2
                  (symCollapseR_block_nodup _ hs1.2.1 (by rw [<- hs1i]; exact List.getElem_mem h1))
                  (symCollapseR_block_nodup _ hs2.2.1 (by rw [<- hs2i]; exact List.getElem_mem h2))
      exact Iff.intro
        (fun h => And.intro h.1 (fun i h1 h2 => (hstep i h1 h2).mp (h.2 i h1 h2)))
        (fun h => And.intro h.1 (fun i h1 h2 => (hstep i h1 h2).mpr (h.2 i h1 h2)))

/-- Refinement theorem (`Lemma 37` core): `EquivSSRT S f` refines `EquivF f`. -/
theorem equivSSRT_refines_equivF {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f)
    {u1 u2 : Dataword Sigma D} (heqv : EquivSSRT S f u1 u2) : EquivF f u1 u2 := by
  have hinv := ssrt_permInvariant himpl
  cases heqv with | intro q hq => cases hq with | intro val1 hv1 => cases hv1 with | intro val2 hspec =>
  cases exists_perm_matching_regs S.regs S.mem_regs val2.reg val1.reg
      (fun r => (hspec.2.2.1 r).symm) (fun r1 r2 => (hspec.2.2.2.1 r1 r2).symm) with
  | intro pi hpi =>
      let u2p := permWord pi u2; let val2p := permSSRTVal pi val2
      have hrun2p : runSSRT S u2p = some (q, val2p, u2p.length) := by
        rw [permWord_length]; exact proposition33_runSSRT_perm S pi u2 hspec.2.1
      have hreg_eq : val2p.reg = val1.reg := by funext r; exact hpi r
      have hemp_fn : (fun x => (val1.var x).isEmpty) = (fun x => (val2p.var x).isEmpty) := by
        funext x; have hx := hspec.2.2.2.2.2.1 x
        cases h1 : val1.var x <;> cases h2 : val2.var x
        . simp [val2p, permSSRTVal, permOriginWord, h2]
        . rw [h1, h2] at hx; cases (hx.mp rfl)
        . rw [h1, h2] at hx; cases (hx.mpr rfl)
        . simp [val2p, permSSRTVal, permOriginWord, h2]
      have hfOutL_eq : forall v : Dataword Sigma D,
          fOutLz f ((u1.length : Int) - (u2.length : Int)) u2p v = fOutL f u1 v := fun v => by
        by_cases hv : v = []
        . subst hv; unfold fOutLz; rw [fOutL_nil_eq, fOutL_nil_eq, hinv pi u2]
          have hnil := hspec.2.2.2.2.2.2.2.1
          cases hf1 : f.run u1 <;> cases hf2 : f.run u2
          . rfl
          . rw [hf1, hf2] at hnil; cases (hnil.mp rfl)
          . rw [hf1, hf2] at hnil; cases (hnil.mpr rfl)
          . rfl
        . cases fOutLz_and_fOutR_of_symTemplate himpl hv hspec.1 with | intro sas1 hs1 =>
          cases fOutLz_and_fOutR_of_symTemplate himpl hv hrun2p with | intro sas2 hs2 =>
          rw [hreg_eq, hs1.1, Option.some.injEq] at hs2; have hsas := hs2.1; subst hsas
          have h1 := hs1.2.2.1 0; simp only [fOutLz, shiftFactored_zero, Int.add_zero] at h1
          have h2 := hs2.2.2.1 ((u1.length : Int) - (u2.length : Int))
          have hoff : Int.ofNat u2p.length + ((u1.length : Int) - (u2.length : Int)) = Int.ofNat u1.length := by
            rw [permWord_length]; simp only [Int.ofNat_eq_natCast, Int.sub_eq_add_neg]
            rw [Int.add_comm ((u1.length : Int)), <- Int.add_assoc, Int.add_right_neg, Int.zero_add]
          rw [hoff, <- hemp_fn] at h2; rw [h2, h1]
      have haifl_eq : aifl f u2p = aifl f u1 := by
        have hslot_p : forall r : S.R, regAiflSlot f u2p val2p.reg r = regAiflSlot f u1 val1.reg r :=
          fun r => (regAiflSlot_perm hinv pi u2 val2.reg r).trans (hspec.2.2.2.2.1 r).symm
        have hlen_le : forall (w1 w2 : Dataword Sigma D) (v1 v2 : SSRTVal S.R S.X Gamma D),
            runSSRT S w1 = some (q, v1, w1.length) ->
            (forall r, regAiflSlot f w1 v1.reg r = regAiflSlot f w2 v2.reg r) ->
            (ifl f w1).length <= (ifl f w2).length := fun w1 w2 v1 v2 hr1 hslot => by
          cases hlen1 : (ifl f w1).length with
          | zero => exact Nat.zero_le _
          | succ k =>
              have hk : k < (ifl f w1).length := by rw [hlen1]; exact Nat.lt_succ_self k
              let d := (ifl f w1)[k]'hk
              cases lemma35_ifl_in_regs himpl w1 hr1 (List.getElem_mem hk) with | intro r hr =>
              have hs1 : regAiflSlot f w1 v1.reg r = some (k, inflTypeOf f w1 d) :=
                (regAiflSlot_eq_some_iff f w1 v1.reg r k (inflTypeOf f w1 d)).mpr
                  (Exists.intro d (And.intro hr (And.intro
                    ((findDatumIdx?_eq_some_iff d (ifl f w1) (nodup_ifl f w1) k).mpr (Exists.intro hk rfl)) rfl)))
              cases (regAiflSlot_eq_some_iff f w2 v2.reg r k (inflTypeOf f w1 d)).mp
                  ((hslot r).symm.trans hs1) with | intro d2 hd2 =>
              cases (findDatumIdx?_eq_some_iff d2 (ifl f w2) (nodup_ifl f w2) k).mp hd2.2.1 with | intro hlt2 _ =>
              exact hlt2
        have hlen12 : (ifl f u2p).length = (ifl f u1).length :=
          Nat.le_antisymm (hlen_le u2p u1 val2p val1 hrun2p hslot_p)
            (hlen_le u1 u2p val1 val2p hspec.1 (fun r => (hslot_p r).symm))
        refine List.ext_getElem (by simp [hlen12]) (fun idx hlt2 hlt1 => ?_)
        have hi1 : idx < (ifl f u1).length := by simpa using hlt1
        let d1 := (ifl f u1)[idx]'hi1
        cases lemma35_ifl_in_regs himpl u1 hspec.1 (List.getElem_mem hi1) with | intro r hr1 =>
        have hs1 : regAiflSlot f u1 val1.reg r = some (idx, inflTypeOf f u1 d1) :=
          (regAiflSlot_eq_some_iff f u1 val1.reg r idx (inflTypeOf f u1 d1)).mpr
            (Exists.intro d1 (And.intro hr1 (And.intro
              ((findDatumIdx?_eq_some_iff d1 (ifl f u1) (nodup_ifl f u1) idx).mpr (Exists.intro hi1 rfl)) rfl)))
        cases (regAiflSlot_eq_some_iff f u2p val2p.reg r idx (inflTypeOf f u1 d1)).mp
            ((hslot_p r).trans hs1) with | intro d2 hd2 =>
        have hd_eq : d2 = d1 := Option.some.inj (hd2.1.symm.trans (by rw [hreg_eq, hr1]))
        subst hd_eq
        cases (findDatumIdx?_eq_some_iff d1 (ifl f u2p) (nodup_ifl f u2p) idx).mp hd2.2.1 with | intro _ hget2 =>
        simp only [aifl, List.getElem_map]; rw [hget2, hd2.2.2]
      refine Exists.intro pi (And.intro hfOutL_eq (And.intro haifl_eq (fun u v1 v2 => ?_)))
      have hmid_iff : fOutMid f u1 u v1 = fOutMid f u1 u v2 <->
          fOutMid f u2p u v1 = fOutMid f u2p u v2 := by
        have hm1 : fOutMid f u1 u v1 = fOutMidz f ((u1.length : Int) - (u2p.length : Int)) u2p u v1 :=
          lemma43_part1 f (by rw [permWord_length]; exact (hfOutL_eq (u ++ v1)).symm)
        have hm2 : fOutMid f u1 u v2 = fOutMidz f ((u1.length : Int) - (u2p.length : Int)) u2p u v2 :=
          lemma43_part1 f (by rw [permWord_length]; exact (hfOutL_eq (u ++ v2)).symm)
        rw [hm1, hm2]; unfold fOutMidz
        exact Iff.intro (fun h => shiftFactored_inj _ h) (fun h => by rw [h])
      have hright_iff := equivSSRT_fOutR_eq_iff himpl pi hspec.1 hspec.2.1 hpi hspec.2.2.2.2.2.1
        hspec.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.1 hspec.2.2.2.2.2.2.2.2 (u ++ v1) (u ++ v2)
      exact Iff.intro
        (fun h => lemma45_merge_right f (hmid_iff.mp (lemma43_part4 f h)) (hright_iff.mp (lemma43_part3 f h)))
        (fun h => lemma45_merge_right f (hmid_iff.mpr (lemma43_part4 f h)) (hright_iff.mpr (lemma43_part3 f h)))

/-- `Lemma 37`: if a deterministic copyless SSRT `S` implements `f`, then the prefix congruence
    `EquivF f` has finite index. -/
theorem lemma37_equivF_finiteIndex {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {S : SSRT Sigma Gamma} {f : Transduction Sigma Gamma D} (himpl : SSRTImplements S f) :
    FiniteIndex (EquivF f) := by
  cases equivSSRT_finiteIndex himpl with | intro reps hreps =>
  refine Exists.intro reps (fun u => ?_)
  cases hreps u with | intro r hr =>
  exact Exists.intro r (And.intro hr.1 (equivSSRT_refines_equivF himpl hr.2))

/-- Forward direction of `Theorem 9`: every transduction implemented by a deterministic copyless
    SSRT is permutation-invariant, without data peeking, has linear blow-up, and has finite-index
    prefix congruence `EquivF f`. -/
theorem theorem9_forward {Sigma Gamma D : Type} [DecidableEq Sigma] [DecidableEq D]
    {f : Transduction Sigma Gamma D}
    (hex : Exists fun S : SSRT Sigma Gamma => SSRTImplements S f) :
    PermInvariant f /\ WithoutDataPeeking f /\ LinearBlowup f /\ FiniteIndex (EquivF f) := by
  cases hex with | intro S himpl =>
  exact And.intro (ssrt_permInvariant himpl)
    (And.intro (ssrt_withoutDataPeeking himpl)
      (And.intro (ssrt_linearBlowup himpl) (lemma37_equivF_finiteIndex himpl)))

/-- Flagship `Theorem 9` (Myhill-Nerode characterization of deterministic copyless SSRTs):
    a data word transduction `f` over finite alphabets `Sigma`, `Gamma` and an infinite data domain
    `D` is implemented by a deterministic copyless SSRT if and only if `f` is permutation-invariant,
    without data peeking, has linear blow-up, and has finite-index prefix congruence `EquivF f`. -/
theorem theorem9_ssrt_myhill_nerode {Sigma Gamma D : Type} [FiniteAlpha Sigma] [DecidableEq Sigma]
    [FiniteAlpha Gamma] [DecidableEq Gamma] [DecidableEq D] [Infinite D]
    (f : Transduction Sigma Gamma D) :
    (Exists fun S : SSRT Sigma Gamma => SSRTImplements S f) <->
      (PermInvariant f /\ WithoutDataPeeking f /\ LinearBlowup f /\ FiniteIndex (EquivF f)) :=
  Iff.intro theorem9_forward (fun h => theorem9_reverse h.1 h.2.1 h.2.2.1 h.2.2.2)

end MyhillNerodeTheorem9

end PNP.Praveen20
