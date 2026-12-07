/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GHS91SharpnessAndWitnessTheorem
import PNP.FiniteAutomata
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Geske–Huynh–Seiferas (1991) Almost-Everywhere Time Hierarchy: Five-Bridge Atlas

This capstone module unites our formalization of John G. Geske, Dung T. Huynh, and Joel I.
Seiferas, *"A note on almost-everywhere-complex sets and separating deterministic-time-complexity
classes"* (*Information and Computation* **92**(1):97–104, May 1991,
`doi:10.1016/0890-5401(91)90022-t`) across five live public `PNP` bridges:

1. **`PNP.FiniteAutomata` (`Section 1`):**
   - Compiles every finite-state automaton `DFA Bool Q` (`[Fintype Q]`) directly into a concrete
     linear-time `DTMProg` (`dfaProg`), proving every regular language (including every finite word
     list compiled by `PNP.FiniteAutomata.decideWord`) lies in `InDTIME (fun n => n + 2)` and is
     therefore maximally easy everywhere (`InAEDTIME`, `¬ IsAEHardDTIME`, `¬ IsBiImmuneDTIME`).
   - Deduces unconditionally that the GHS91 tight polylog diagonal language in
     `InDTIME (fun n => (n + 2) * (Nat.log 2 (n + 4) + 1) ^ 2)` (and `InDTIME (fun n => (n + 2)^2)`)
     is **regularly bi-immune**: neither `L` nor `complLang L` contains any infinite regular subset,
     and `L` is provably non-regular.
2. **`PNP.ConstructiveKarpLipton` (`Section 2`):**
   - Connects GHS91's uniform almost-everywhere deterministic time hierarchy (`ghs91_ae_time_hierarchy`,
     polynomial/polylog ladders, and `P`-bi-immune `a.e.-P`-hard sets in `E`) and tally-set `a.e.`
     collapse (`ghs91_tally_collapses_ae`) with `PNP.ConstructiveKarpLipton`'s non-uniform circuit
     lower bound (`¬ InPPoly diagonalHardLang`), `inP_implies_inPPoly`, and the constructive
     Karp–Lipton `NP ⊆ P/poly → Π₂ = Σ₂` collapse trigger (`inPPoly_satWord_imp_pi2_iff_sigma2`).
3. **`PNP.SelfReduciblePSPACE` (`Section 3`):**
   - Places GHS91's polynomial `a.e.` bi-immunity ladder inside `P` and `P`-bi-immune `a.e.-P`-hard
     sets in `E` alongside self-reducible `QBF` Bellman consistency
     (`passesQBFLocalTests_iff_correct`), existential-vs.-universal witness asymmetry
     (`sat_one_branch_witness`, `universal_one_sided_spoofing_barrier`), and uniform oracle-QBF
     non-collapse (`no_uniform_qbf_collapsing_solver`).
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`Section 4`):**
   - Embeds every clocked `DTMProg` decider `M ∈ InDTIME t` (including `ghsLang t T` and its
     complement) into a deterministic CKS configuration-graph machine `dtmProgATM M x B`, proving
     exact agreement with `dfsEval` and complement duality via `ATM.dual`, paired with
     `aptime_pspace_simulations`, `alogspace_p_simulations`, and `apspace_exptime_simulations`.
5. **`PNP.GrandBarrierSynthesis` (`Section 5`):**
   - Unites GHS91's three Flagship Theorems, three Sharpness Contrasts, and five `decide` witnesses
     with the choice-free constructive core of `unconditional_constructive_separations_choice_free`
     (active-variable SAT equivalence and Shannon `¬ InPPoly diagonalHardLang`) and
     `four_barrier_and_escape_route_synthesis`, isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the
     unified atlas theorem `ae_time_hierarchy_geske_huynh_seiferas91_atlas`.
-/

set_option autoImplicit false

namespace PNP.AETimeHierarchyGeskeHuynhSeiferas91Atlas

open PNP.GHS91AEComplexTimeModelCore
open PNP.GHS91AETimeHierarchyTheoremCore
open PNP.GHS91SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (Regular Languages vs. Regular Bi-Immunity) -/

/-- Pure table-driven transition runner on natural state indices `0, ..., m - 1`. -/
def runDFATbl (s0 s1 : Nat → Nat) : Nat → Word → Nat
  | q, [] => q
  | q, false :: bs => runDFATbl s0 s1 (s0 q) bs
  | q, true :: bs => runDFATbl s0 s1 (s1 q) bs

/-- Finite lookup-table `DTMProg` over `.var 0 = Val.nat q`, returning `Val.nat (tbl q)` for every
`q < m` in `O(m * (Nat.size m + 1))` steps. -/
def natTableProg (tbl : Nat → Nat) : Nat → DTMProg
  | 0 => .const (.nat 0)
  | k + 1 =>
      .ite (.bop .eqNat (.var 0) (.const (.nat k)))
        (.const (.nat (tbl k)))
        (natTableProg tbl k)

/-- Loop condition for `dfaProg`: continue while the remaining input word `fst (var 0)` is
nonempty. -/
def dfaCondProg : DTMProg :=
  .uop .notBool (.uop .wordIsNil (.uop .fst (.var 0)))

/-- Loop body for `dfaProg`: advance `(w, q)` to `(w.tail, if w.head then s1 q else s0 q)` using
`natTableProg`. -/
def dfaBodyProg (m : Nat) (s0 s1 : Nat → Nat) : DTMProg :=
  .bop .mkPair
    (.uop .wordTail (.uop .fst (.var 0)))
    (.letE (.uop .snd (.var 0))
      (.ite (.uop .wordHead (.uop .fst (.var 1)))
        (natTableProg s1 m)
        (natTableProg s0 m)))

/-- Concrete linear-time `DTMProg` simulating an `m`-state `DFA` given transition tables `s0`, `s1`,
start state `q0`, and acceptance indicator table `acc` (`0`/`1`). -/
def dfaProg (m q0 : Nat) (s0 s1 acc : Nat → Nat) : DTMProg :=
  .letE
    (.whileLoop
      (.bop .mkPair (.var 0) (.const (.nat q0)))
      dfaCondProg
      (dfaBodyProg m s0 s1))
    (.letE (.uop .snd (.var 0)) (natTableProg acc m))

/-- Helper: exact evaluation and constant step bound for `natTableProg tbl m` on `q < m`. -/
private theorem evalDTM_natTableProg (tbl : Nat → Nat) (m : Nat) :
    ∀ {q fuel : Nat} {env : List Val}, q < m → m * (2 * Nat.size m + 8) + 4 ≤ fuel →
      ∃ s ≤ m * (2 * Nat.size m + 8) + 4,
        evalDTM fuel (.nat q :: env) (natTableProg tbl m) = some (.nat (tbl q), s) := by
  induction m with
  | zero => intro q _ _ hq; omega
  | succ k ih =>
      intro q fuel env hq hf
      have hszq : Nat.size q ≤ Nat.size (k + 1) := Nat.size_le_size (by omega)
      have hszk : Nat.size k ≤ Nat.size (k + 1) := Nat.size_le_size (Nat.le_succ k)
      have hmul_le : k * (2 * Nat.size k + 8) ≤ k * (2 * Nat.size (k + 1) + 8) :=
        Nat.mul_le_mul_left k (by omega)
      have hdist : (k + 1) * (2 * Nat.size (k + 1) + 8) =
          k * (2 * Nat.size (k + 1) + 8) + (2 * Nat.size (k + 1) + 8) := by ring
      have hv0 : evalDTM fuel (.nat q :: env) (.var 0) = some (.nat q, 1) :=
        evalDTM_var (by omega)
      have hck : evalDTM (fuel - 1) (.nat q :: env) (.const (.nat k)) = some (.nat k, 1) :=
        evalDTM_const (by omega)
      have heq : evalDTM fuel (.nat q :: env) (.bop .eqNat (.var 0) (.const (.nat k))) =
          some (Val.ofBool (q == k), 1 + 1 + (Nat.size q + Nat.size k + 1)) :=
        evalDTM_bop hv0 hck (by dsimp [bopCost, Val.toNat]; omega)
      set sc := 1 + 1 + (Nat.size q + Nat.size k + 1)
      have hsc_le : sc ≤ 2 * Nat.size (k + 1) + 3 := by dsimp [sc]; omega
      by_cases hqk : q = k
      · subst hqk
        have hc : evalDTM fuel (.nat q :: env) (.bop .eqNat (.var 0) (.const (.nat q))) =
            some (Val.ofBool true, sc) := by simpa using heq
        have ht : evalDTM (fuel - (sc + 1)) (.nat q :: env) (.const (.nat (tbl q))) =
            some (.nat (tbl q), 1) := evalDTM_const (by omega)
        exact ⟨sc + 1 + 1, by omega, evalDTM_ite_true hc rfl ht (by omega)⟩
      · have hqlt : q < k := by omega
        have hbeq : (q == k) = false := beq_false_of_ne hqk
        have hc : evalDTM fuel (.nat q :: env) (.bop .eqNat (.var 0) (.const (.nat k))) =
            some (Val.ofBool false, sc) := by simpa [hbeq] using heq
        rcases ih hqlt (fuel := fuel - (sc + 1)) (env := env) (by omega) with ⟨sr, hsr, her⟩
        exact ⟨sc + sr + 1, by omega, evalDTM_ite_false hc rfl her (by omega)⟩

/-- Helper: exact evaluation of `dfaCondProg` on `(.pair (.word w) (.nat q)) :: env`. -/
private theorem evalDTM_dfaCondProg {w : Word} {q fuel : Nat} {env : List Val} (hf : 4 ≤ fuel) :
    evalDTM fuel (.pair (.word w) (.nat q) :: env) dfaCondProg =
      some (Val.ofBool (!w.isEmpty), 4) := by
  have hv0 : evalDTM fuel (.pair (.word w) (.nat q) :: env) (.var 0) =
      some (.pair (.word w) (.nat q), 1) := evalDTM_var (by omega)
  have hfst : evalDTM fuel (.pair (.word w) (.nat q) :: env) (.uop .fst (.var 0)) =
      some (.word w, 2) := evalDTM_uop hv0 (by dsimp [uopCost]; omega)
  have hnil : evalDTM fuel (.pair (.word w) (.nat q) :: env) (.uop .wordIsNil (.uop .fst (.var 0))) =
      some (Val.ofBool w.isEmpty, 3) := evalDTM_uop hfst (by dsimp [uopCost]; omega)
  have hnot := evalDTM_uop (op := .notBool) hnil (by dsimp [uopCost]; omega)
  simpa [dfaCondProg, evalUOp, uopCost] using hnot

/-- Helper: single transition evaluation of `dfaBodyProg` on `(b :: bs, q)`. -/
private theorem evalDTM_dfaBodyProg (m : Nat) (s0 s1 : Nat → Nat) {b : Bool} {bs : Word}
    {q fuel : Nat} {env : List Val} (hq : q < m)
    (hf : m * (2 * Nat.size m + 8) + 16 ≤ fuel) :
    ∃ s ≤ m * (2 * Nat.size m + 8) + 16,
      evalDTM fuel (.pair (.word (b :: bs)) (.nat q) :: env) (dfaBodyProg m s0 s1) =
        some (.pair (.word bs) (.nat (if b then s1 q else s0 q)), s) := by
  set st := Val.pair (.word (b :: bs)) (.nat q)
  set K := m * (2 * Nat.size m + 8) + 4
  have hL : evalDTM fuel (st :: env) (.uop .wordTail (.uop .fst (.var 0))) = some (.word bs, 3) := by
    have hv0 : evalDTM fuel (st :: env) (.var 0) = some (st, 1) := evalDTM_var (by omega)
    have hfst : evalDTM fuel (st :: env) (.uop .fst (.var 0)) = some (.word (b :: bs), 2) :=
      evalDTM_uop hv0 (by dsimp [uopCost]; omega)
    exact evalDTM_uop hfst (by dsimp [uopCost]; omega)
  have hsnd : evalDTM (fuel - 3) (st :: env) (.uop .snd (.var 0)) = some (.nat q, 2) :=
    evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost]; omega)
  set F1 := fuel - 3 - 3
  have hhead : evalDTM F1 (.nat q :: st :: env) (.uop .wordHead (.uop .fst (.var 1))) =
      some (Val.ofBool b, 3) := by
    have hv1 : evalDTM F1 (.nat q :: st :: env) (.var 1) = some (st, 1) := evalDTM_var (by omega)
    have hfst : evalDTM F1 (.nat q :: st :: env) (.uop .fst (.var 1)) = some (.word (b :: bs), 2) :=
      evalDTM_uop hv1 (by dsimp [uopCost]; omega)
    exact evalDTM_uop hfst (by dsimp [uopCost]; omega)
  cases b with
  | true =>
      rcases evalDTM_natTableProg s1 m hq (fuel := F1 - 4) (env := st :: env) (by dsimp [F1]; omega)
        with ⟨stbl, hstbl, hetbl⟩
      have hite := evalDTM_ite_true (f' := natTableProg s0 m) hhead rfl hetbl
        (by dsimp [F1]; omega)
      have hlet := evalDTM_letE hsnd hite (by omega)
      exact ⟨3 + (2 + (3 + stbl + 1) + 1) + 1, by omega,
        evalDTM_bop hL hlet (by dsimp [bopCost]; omega)⟩
  | false =>
      rcases evalDTM_natTableProg s0 m hq (fuel := F1 - 4) (env := st :: env) (by dsimp [F1]; omega)
        with ⟨stbl, hstbl, hetbl⟩
      have hite := evalDTM_ite_false (t := natTableProg s1 m) hhead rfl hetbl
        (by dsimp [F1]; omega)
      have hlet := evalDTM_letE hsnd hite (by omega)
      exact ⟨3 + (2 + (3 + stbl + 1) + 1) + 1, by omega,
        evalDTM_bop hL hlet (by dsimp [bopCost]; omega)⟩

/-- Helper: inductive `evalWhile` trace for `dfaProg` running in linear time `O(|w| + 1)`. -/
private theorem evalWhile_dfaLoop (m : Nat) (s0 s1 : Nat → Nat)
    (hclosed : ∀ q < m, s0 q < m ∧ s1 q < m) (env : List Val) :
    let stepB := m * (2 * Nat.size m + 8) + 24
    ∀ (w : Word) (q : Nat), q < m →
      ∃ sw ≤ stepB * (w.length + 1),
        evalWhile (stepB * (w.length + 1)) env (.pair (.word w) (.nat q))
          dfaCondProg (dfaBodyProg m s0 s1) =
          some (.pair (.word []) (.nat (runDFATbl s0 s1 q w)), sw) := by
  dsimp only
  set stepB := m * (2 * Nat.size m + 8) + 24
  intro w
  induction w with
  | nil =>
      intro q _
      refine ⟨5, by dsimp [stepB]; omega, ?_⟩
      rw [evalWhile]
      have h1 : 1 ≤ stepB * (0 + 1) := by dsimp [stepB]; omega
      have hc := evalDTM_dfaCondProg (w := []) (q := q) (fuel := stepB * (0 + 1) - 1) (env := env)
        (by dsimp [stepB]; omega)
      have h5 : 4 + 1 ≤ stepB * (0 + 1) := by dsimp [stepB]; omega
      simp only [List.length_nil, h1, ↓reduceDIte, hc, List.isEmpty_nil, Bool.not_true,
        Val.toBool_ofBool, Bool.not_false, ↓reduceIte, h5, runDFATbl]
  | cons b bs ih =>
      intro q hq
      have hstepB : 24 ≤ stepB := by dsimp [stepB]; omega
      set F := stepB * (bs.length + 1 + 1)
      have hFsplit : F = stepB * (bs.length + 1) + stepB := by dsimp [F]; ring
      have hc := evalDTM_dfaCondProg (w := b :: bs) (q := q) (fuel := F - 1) (env := env)
        (by omega)
      rcases evalDTM_dfaBodyProg m s0 s1 hq (b := b) (bs := bs) (fuel := F - (4 + 1)) (env := env)
          (by dsimp [stepB] at hFsplit ⊢; omega) with ⟨sb, hsb, heb⟩
      have hsb' : sb + 8 ≤ stepB := by dsimp [stepB]; omega
      have hq' : (if b then s1 q else s0 q) < m := by
        cases b <;> [exact (hclosed q hq).1; exact (hclosed q hq).2]
      rcases ih (if b then s1 q else s0 q) hq' with ⟨sr, hsr, her⟩
      have hrem : sr ≤ F - (4 + sb + 1) := by omega
      have her' := (evalDTM_evalWhile_exact_fuel _).1 _ _ _ _ _ _ her (F - (4 + sb + 1)) hrem
      refine ⟨4 + sb + sr + 1, by change 4 + sb + sr + 1 ≤ F; omega, ?_⟩
      change evalWhile F env (.pair (.word (b :: bs)) (.nat q))
        dfaCondProg (dfaBodyProg m s0 s1) = _
      rw [evalWhile]
      have h1 : 1 ≤ F := by omega
      have h2 : 4 + 1 ≤ F := by omega
      have h3 : 4 + sb + 1 ≤ F := by omega
      have h4 : 4 + sb + sr + 1 ≤ F := by omega
      have hrun : runDFATbl s0 s1 (if b then s1 q else s0 q) bs =
          runDFATbl s0 s1 q (b :: bs) := by cases b <;> rfl
      simp only [h1, ↓reduceDIte, hc, List.isEmpty_cons, Bool.not_false, Val.toBool_ofBool,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, h2, heb, h3, her', h4, hrun]

/-- Helper: exact transition simulation of any `Fin m`-indexed `DFA Bool Q` by `runDFATbl`. -/
private theorem runDFATbl_equiv_evalFrom {Q : Type} [Fintype Q] (M : DFA Bool Q)
    (e : Q ≃ Fin (Fintype.card Q)) :
    let m := Fintype.card Q
    let s0 := fun i => if h : i < m then (e (M.step (e.symm ⟨i, h⟩) false)).val else 0
    let s1 := fun i => if h : i < m then (e (M.step (e.symm ⟨i, h⟩) true)).val else 0
    ∀ (x : Word) (q : Q), runDFATbl s0 s1 (e q).val x = (e (M.evalFrom q x)).val := by
  intro m s0 s1 x
  induction x with
  | nil => intro q; rfl
  | cons b bs ih =>
      intro q
      have hlt : (e q).val < m := (e q).isLt
      cases b with
      | false =>
          simp only [runDFATbl, DFA.evalFrom_cons]
          have hs : s0 (e q).val = (e (M.step q false)).val := by
            simp [s0, hlt, e.symm_apply_apply]
          rw [hs]; exact ih (M.step q false)
      | true =>
          simp only [runDFATbl, DFA.evalFrom_cons]
          have hs : s1 (e q).val = (e (M.step q true)).val := by
            simp [s1, hlt, e.symm_apply_apply]
          rw [hs]; exact ih (M.step q true)

/-- **Regular-to-`DTMProg` Linear-Time Compilation (`regular_subset_inDTIME_linear`):**
Every regular language over `Bool` is decided by a concrete `dfaProg` in `InDTIME (fun n => n + 2)`
(and hence in `InP`). -/
theorem regular_subset_inDTIME_linear {L : Lang}
    (hreg : _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool)) :
    InDTIME (fun n => n + 2) L := by
  classical
  rcases hreg with ⟨Q, hfin, M, hM⟩
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let m := Fintype.card Q
  let q0 := (e M.start).val
  let s0 : Nat → Nat := fun i => if h : i < m then (e (M.step (e.symm ⟨i, h⟩) false)).val else 0
  let s1 : Nat → Nat := fun i => if h : i < m then (e (M.step (e.symm ⟨i, h⟩) true)).val else 0
  let acc : Nat → Nat := fun i =>
    if h : i < m then (if e.symm ⟨i, h⟩ ∈ M.accept then 1 else 0) else 0
  have hclosed : ∀ q < m, s0 q < m ∧ s1 q < m := by
    intro q hq
    exact ⟨by simp only [s0, hq, ↓reduceDIte]; exact (e _).isLt,
           by simp only [s1, hq, ↓reduceDIte]; exact (e _).isLt⟩
  set stepB := m * (2 * Nat.size m + 8) + 24
  have hstepB : 24 ≤ stepB := by dsimp [stepB]; omega
  refine ⟨dfaProg m q0 s0 s1 acc, 2 * stepB, fun x => ?_⟩
  set F := 2 * stepB * (x.length + 2) + 2 * stepB
  have hF_ge : stepB * (x.length + 1) + stepB + 30 ≤ F := by
    have hF_eq : F = 2 * (stepB * (x.length + 1)) + 4 * stepB := by dsimp [F]; ring
    omega
  have hinit : evalDTM F [Val.word x] (.bop .mkPair (.var 0) (.const (.nat q0))) =
      some (.pair (.word x) (.nat q0), 3) :=
    evalDTM_bop (evalDTM_var (by omega)) (evalDTM_const (by omega)) (by dsimp [bopCost]; omega)
  rcases evalWhile_dfaLoop m s0 s1 hclosed [Val.word x] x q0 (e M.start).isLt with ⟨sw, hsw, hew⟩
  have hsw' : sw ≤ stepB * (x.length + 1) := hsw
  have hew' := (evalDTM_evalWhile_exact_fuel _).1 _ _ _ _ _ _ hew (F - 4) (by omega)
  have hwl : evalDTM F [Val.word x]
      (.whileLoop (.bop .mkPair (.var 0) (.const (.nat q0))) dfaCondProg (dfaBodyProg m s0 s1)) =
      some (.pair (.word []) (.nat (runDFATbl s0 s1 q0 x)), 3 + sw + 1) :=
    evalDTM_whileLoop hinit hew' (by omega)
  set qf := runDFATbl s0 s1 q0 x
  have hqf_eq : qf = (e (M.evalFrom M.start x)).val := runDFATbl_equiv_evalFrom M e x M.start
  have hqf_lt : qf < m := by rw [hqf_eq]; exact (e _).isLt
  set F1 := F - (3 + sw + 1 + 1)
  have hF1 : stepB + 10 ≤ F1 := by dsimp [F1]; omega
  have hsnd : evalDTM F1 [.pair (.word []) (.nat qf), Val.word x] (.uop .snd (.var 0)) =
      some (.nat qf, 2) :=
    evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost]; omega)
  have htblB : m * (2 * Nat.size m + 8) + 4 ≤ stepB := by dsimp [stepB]; omega
  rcases evalDTM_natTableProg acc m hqf_lt (fuel := F1 - 3)
      (env := [.pair (.word []) (.nat qf), Val.word x]) (by omega) with
    ⟨sa, hsa, hea⟩
  have hsa' : sa + 20 ≤ stepB := by dsimp [stepB]; omega
  have hbody : evalDTM F1 [.pair (.word []) (.nat qf), Val.word x]
      (.letE (.uop .snd (.var 0)) (natTableProg acc m)) = some (.nat (acc qf), 2 + sa + 1) :=
    evalDTM_letE hsnd hea (by omega)
  have hfull : evalDTM F [Val.word x] (dfaProg m q0 s0 s1 acc) =
      some (.nat (acc qf), (3 + sw + 1) + (2 + sa + 1) + 1) :=
    evalDTM_letE hwl hbody (by omega)
  have hacc_bool : (Val.nat (acc qf)).toBool = L x := by
    have hmem : M.evalFrom M.start x ∈ M.accept ↔ L x = true := by
      change x ∈ M.accepts ↔ x ∈ ({y | L y = true} : _root_.Language Bool)
      rw [hM]; rfl
    have hsymm : e.symm ⟨qf, hqf_lt⟩ = M.evalFrom M.start x := by
      apply e.injective
      apply Fin.ext
      simpa [e.apply_symm_apply] using hqf_eq
    simp only [acc, hqf_lt, ↓reduceDIte, hsymm]
    cases hLx : L x with
    | true =>
        have hm : M.evalFrom M.start x ∈ M.accept := hmem.mpr hLx
        simp [hm, Val.toBool]
    | false =>
        have hm : M.evalFrom M.start x ∉ M.accept := fun h => by
          have := hmem.mp h; rw [hLx] at this; exact Bool.noConfusion this
        simp [hm, Val.toBool]
  refine ⟨(3 + sw + 1) + (2 + sa + 1) + 1, ?_⟩
  unfold runClocked
  change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM F [Val.word x] (dfaProg m q0 s0 s1 acc)) = _
  rw [hfull, Option.map_some, hacc_bool]

/-- Every finite word list compiled by `PNP.FiniteAutomata.decideWord` belongs to
`InDTIME (fun n => n + 2)` and `InP`, and fails `IsBiImmuneDTIME (fun n => n + 2)`. -/
theorem finiteAutomata_decideWord_inDTIME_linear (words : List Word) :
    InDTIME (fun n => n + 2) (PNP.FiniteAutomata.decideWord words) ∧
    InP (PNP.FiniteAutomata.decideWord words) ∧
    ¬ IsBiImmuneDTIME (fun n => n + 2) (PNP.FiniteAutomata.decideWord words) := by
  have hreg : _root_.Language.IsRegular
      ({x | PNP.FiniteAutomata.decideWord words x = true} : _root_.Language Bool) := by
    have heq : ({x | PNP.FiniteAutomata.decideWord words x = true} : _root_.Language Bool) =
        {input | input ∈ words} := by
      ext u; exact PNP.FiniteAutomata.decideWord_iff words u
    rw [heq]; exact PNP.FiniteAutomata.list_language_regular words
  have hd := regular_subset_inDTIME_linear hreg
  have hp : InP (PNP.FiniteAutomata.decideWord words) := ⟨1, by simpa using hd⟩
  exact ⟨hd, hp, (inDTIME_self_defeat hd).2.2.2.2⟩

/-- **Bridge 1 (`PNP.FiniteAutomata`):**
Contrasts regular languages (maximally easy everywhere inside `InDTIME (fun n => n + 2)`) with
GHS91's tight polylog almost-everywhere hard language:
1. Every regular language lies in `InDTIME (fun n => n + 2)` and fails `IsAEHardDTIME` and
   `IsBiImmuneDTIME` at linear time;
2. Every `PNP.FiniteAutomata.decideWord words` lies in `InDTIME (fun n => n + 2)` and `InP`;
3. There exists an explicit computable language `L ∈ InDTIME (fun n => (n + 2) * (log(n + 4) + 1)^2)`
   that is `DTIME(n + 2)`-bi-immune, `a.e.-DTIME(n + 2)`-hard, and **regularly bi-immune** (neither
   `L` nor `complLang L` contains any infinite regular subset, so `L` is provably non-regular). -/
theorem ghs91_finiteAutomata_bridge :
    (∀ L : Lang, _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool) →
      InDTIME (fun n => n + 2) L ∧ InAEDTIME (fun n => n + 2) L ∧
      ¬ IsAEHardDTIME (fun n => n + 2) L ∧ ¬ IsBiImmuneDTIME (fun n => n + 2) L) ∧
    (∀ words : List Word,
      InDTIME (fun n => n + 2) (PNP.FiniteAutomata.decideWord words) ∧
      InP (PNP.FiniteAutomata.decideWord words)) ∧
    (∃ L : Lang,
      InDTIME (fun n => (n + 2) * (Nat.log 2 (n + 4) + 1) ^ 2) L ∧
      IsBiImmuneDTIME (fun n => n + 2) L ∧
      IsAEHardDTIME (fun n => n + 2) L ∧
      (∀ R : Lang, _root_.Language.IsRegular ({x | R x = true} : _root_.Language Bool) →
        ((∀ x, R x = true → L x = true) → IsFiniteLang R) ∧
        ((∀ x, R x = true → complLang L x = true) → IsFiniteLang R)) ∧
      ¬ _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool)) := by
  rcases ghs91_poly_ae_hierarchy_and_bi_immunity.2.1 1 (le_refl 1) with ⟨L, hT, hbi, hae, _⟩
  have hT' : InDTIME (fun n => (n + 2) * (Nat.log 2 (n + 4) + 1) ^ 2) L := by
    simpa [pow_one, Nat.add_assoc] using hT
  have hbi' : IsBiImmuneDTIME (fun n => n + 2) L := by simpa [pow_one] using hbi
  have hae' : IsAEHardDTIME (fun n => n + 2) L := by simpa [pow_one] using hae
  refine ⟨fun _ hr => ?_, fun w => ⟨(finiteAutomata_decideWord_inDTIME_linear w).1,
      (finiteAutomata_decideWord_inDTIME_linear w).2.1⟩,
    ⟨L, hT', hbi', hae', fun R hR => ?_, fun hreg => ?_⟩⟩
  · have hd := regular_subset_inDTIME_linear hr
    have hsd := inDTIME_self_defeat hd
    exact ⟨hd, hsd.1, hsd.2.2.1, hsd.2.2.2.2⟩
  · have hRlin := regular_subset_inDTIME_linear hR
    exact ⟨fun hsub => hbi'.1.2 R hRlin hsub, fun hsub => hbi'.2.2 R hRlin hsub⟩
  · exact (inDTIME_self_defeat (regular_subset_inDTIME_linear hreg)).2.2.2.2 hbi'

/-! ## Section 2: Bridge to `PNP.ConstructiveKarpLipton` (`a.e.` Time vs. Circuit Advice) -/

/-- **Bridge 2 (`PNP.ConstructiveKarpLipton`):**
Unites GHS91's uniform almost-everywhere deterministic time hierarchy, `P`-bi-immune `E`
separation, and unary-tally `a.e.` collapse with `PNP.ConstructiveKarpLipton`'s non-uniform circuit
lower bound (`¬ InPPoly diagonalHardLang`), `inP_implies_inPPoly`, and the constructive
Karp–Lipton `NP ⊆ P/poly → Π₂ = Σ₂` collapse trigger (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem ghs91_constructiveKarpLipton_bridge :
    ((∀ k : Nat, 1 ≤ k →
        ∃ L : Lang,
          InDTIME (fun n => (n + 2) ^ (k + 1)) L ∧
          IsBiImmuneDTIME (fun n => (n + 2) ^ k) L ∧
          IsAEHardDTIME (fun n => (n + 2) ^ k) L ∧
          ¬ InIODTIME (fun n => (n + 2) ^ k) L) ∧
      (∃ L : Lang, InE L ∧ IsPBiImmune L ∧ IsAEHardP L ∧ ¬ InP L) ∧
      (∀ L : Lang, IsTallyLang L →
        ¬ IsBiImmuneDTIME (fun n => n + 2) L ∧ InIODTIME (fun n => n + 2) L)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ¬ PNP.SATCertificate.InP PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n1 n2 : Nat) (φ : PNP.FiniteSearch.Formula (n1 + n2)),
        PNP.ConstructiveKarpLipton.evalPi2 n1 n2 φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n1),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) := by
  have hlin : LinearOrAbove (fun n => n + 2) := ⟨1, fun n => by dsimp only; omega⟩
  exact ⟨⟨ghs91_poly_ae_hierarchy_and_bi_immunity.1,
      ghs91_poly_ae_hierarchy_and_bi_immunity.2.2,
      fun L hL => ⟨(ghs91_tally_collapses_ae hlin hL).2.2.2.1,
        (ghs91_tally_collapses_ae hlin hL).2.2.2.2.1⟩⟩,
    ⟨PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
     PNP.ConstructiveKarpLipton.diagonalHardLang_not_inP⟩,
    fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
    PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` (`a.e.` Polynomial Ladder & QBF) -/

/-- Every polynomial level `k ≥ 1` has a `DTIME((n+2)^k)`-bi-immune, `a.e.-DTIME((n+2)^k)`-hard
language inside `InP`, while `InE` contains a `P`-bi-immune, `a.e.-P`-hard language outside `InP`. -/
theorem poly_ae_ladder_inside_p (k : Nat) (hk : 1 ≤ k) :
    (∃ L : Lang, InP L ∧ IsBiImmuneDTIME (fun n => (n + 2) ^ k) L ∧
      IsAEHardDTIME (fun n => (n + 2) ^ k) L) ∧
    (∃ L : Lang, InE L ∧ IsPBiImmune L ∧ IsAEHardP L ∧ ¬ InP L) := by
  rcases ghs91_poly_ae_hierarchy_and_bi_immunity.1 k hk with ⟨L, hLk1, hbi, hae, _⟩
  exact ⟨⟨L, ⟨k + 1, hLk1⟩, hbi, hae⟩, ghs91_poly_ae_hierarchy_and_bi_immunity.2.2⟩

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):**
Connects GHS91's polynomial `a.e.` bi-immunity ladder inside `P` and `P`-bi-immune separation in
`E` with `PNP.SelfReduciblePSPACE`'s self-reducible `QBF` Bellman local check
(`passesQBFLocalTests_iff_correct`), existential-vs.-universal witness asymmetry
(`sat_one_branch_witness`, `universal_one_sided_spoofing_barrier`), and uniform oracle-QBF
non-collapse (`no_uniform_qbf_collapsing_solver`). -/
theorem ghs91_selfReduciblePSPACE_bridge :
    (∀ k : Nat, 1 ≤ k →
      ∃ L : Lang, InP L ∧ IsBiImmuneDTIME (fun n => (n + 2) ^ k) L ∧
        IsAEHardDTIME (fun n => (n + 2) ^ k) L) ∧
    (∃ L : Lang, InE L ∧ IsPBiImmune L ∧ IsAEHardP L ∧ ¬ InP L) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
      ∀ (f : PNP.FiniteSearch.Formula qs.length) (a : PNP.FiniteSearch.Assignment qs.length),
        f.eval a = true → PNP.SelfReduciblePSPACE.evalQBF qs f = true) ∧
    (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
      ∀ (Q : List (PNP.FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
        ∃ s : PNP.FiniteSearch.Assignment qs.length,
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.avoidSecret s) = false ∧
          PNP.SelfReduciblePSPACE.evalQBF qs (PNP.SelfReduciblePSPACE.tautFormula qs.length) = true) ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨fun k hk => (poly_ae_ladder_inside_p k hk).1,
    ghs91_poly_ae_hierarchy_and_bi_immunity.2.2,
    PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    fun qs hq f a ha => PNP.SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
    fun qs hq Q hQ => ?_,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  obtain ⟨s, h1, h2, _, _, _⟩ :=
    PNP.SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
  exact ⟨s, h1, h2⟩

/-! ## Section 4: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (Deterministic `ATM` & `APTIME = PSPACE`) -/

/-- Deterministic CKS configuration-graph machine wrapping a clocked `DTMProg` execution
`runClocked M x B` as a leaf-deciding `ATM Unit`. -/
def dtmProgATM (M : DTMProg) (x : Word) (B : Nat) : PNP.CKSAlternatingTMCore.ATM Unit where
  mode _ := if (runClocked M x B).map Prod.fst == some true then .acc else .rej
  next _ := []

/-- `dtmProgATM M x B` has zero universal configurations (`IsNondet`). -/
theorem dtmProgATM_isNondet (M : DTMProg) (x : Word) (B : Nat) :
    (dtmProgATM M x B).IsNondet := by
  intro _
  change (if (runClocked M x B).map Prod.fst == some true
    then PNP.CKSAlternatingTMCore.Mode.acc else .rej) ≠ .univ
  split <;> simp

/-- Exact depth-`1` path-replay evaluation and complement duality for any `L ∈ InDTIME t` wrapped
into CKS's `ATM` framework. -/
theorem inDTIME_to_cks_dfs_and_dual {t : Nat → Nat} {L : Lang} (hL : InDTIME t L) :
    ∃ (M : DTMProg) (c : Nat), ∀ x : Word,
      let B := c * t x.length + c
      (dtmProgATM M x B).IsNondet ∧
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (dtmProgATM M x B) () 1 [] = L x ∧
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (dtmProgATM M x B).dual () 1 [] = complLang L x := by
  rcases hL with ⟨M, c, hM⟩
  refine ⟨M, c, fun x => ?_⟩
  set B := c * t x.length + c
  rcases hM x with ⟨s, hs⟩
  have hmap : (runClocked M x B).map Prod.fst = some (L x) := by
    dsimp [B]; rw [hs]; rfl
  refine ⟨dtmProgATM_isNondet M x B, ?_, ?_⟩
  · cases hLx : L x <;>
      simp [PNP.CKSAlternatingTimeVsSpaceCore.dfsEval, PNP.CKSAlternatingTimeVsSpaceCore.follow,
        dtmProgATM, hmap, hLx]
  · cases hLx : L x <;>
      simp [PNP.CKSAlternatingTimeVsSpaceCore.dfsEval, PNP.CKSAlternatingTimeVsSpaceCore.follow,
        PNP.CKSAlternatingTMCore.ATM.dual, PNP.CKSAlternatingTMCore.Mode.dual,
        dtmProgATM, complLang, hmap, hLx]

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):**
Connects GHS91's deterministic time classes (`InDTIME T`, `InP`, `InE`, and their complement-closed
`a.e.`-hard diagonal witnesses `ghsLang t T` and `complLang (ghsLang t T)`) directly with CKS's
alternating path-replay evaluator (`dfsEval`), `ATM.dual` complement symmetry, and the
`APTIME = PSPACE`, `ALOGSPACE = P`, and `APSPACE = EXPTIME` simulation theorems. -/
theorem ghs91_cks_aptime_pspace_bridge :
    (∀ (t : Nat → Nat) (L : Lang), InDTIME t L →
      ∃ (M : DTMProg) (c : Nat), ∀ x : Word,
        let B := c * t x.length + c
        (dtmProgATM M x B).IsNondet ∧
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (dtmProgATM M x B) () 1 [] = L x ∧
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (dtmProgATM M x B).dual () 1 [] =
          complLang L x) ∧
    (∃ (L : Lang) (M : DTMProg) (c e : Nat),
      IsPBiImmune L ∧ IsAEHardP L ∧ ¬ InP L ∧
      ∀ x : Word,
        let B := c * 2 ^ (e * x.length + e) + c
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (dtmProgATM M x B) () 1 [] = L x ∧
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (dtmProgATM M x B).dual () 1 [] =
          complLang L x) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  rcases ghs91_poly_ae_hierarchy_and_bi_immunity.2.2 with ⟨L, ⟨e, hLe⟩, hbi, hae, hnotP⟩
  rcases inDTIME_to_cks_dfs_and_dual hLe with ⟨M, c, hsim⟩
  exact ⟨fun _ _ hL => inDTIME_to_cks_dfs_and_dual hL,
    ⟨L, M, c, e, hbi, hae, hnotP, fun x => ⟨(hsim x).2.1, (hsim x).2.2⟩⟩,
    ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
     PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` & Unified GHS91 Atlas -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):**
Unites Geske–Huynh–Seiferas (1991)'s almost-everywhere deterministic time hierarchy,
`DTIME((n+2)^k)` bi-immunity, `P`-bi-immune `E` separation, and tally/agenda/equal-bound sharpness
with the choice-free constructive core of `unconditional_constructive_separations_choice_free`
(active-variable SAT equivalence and Shannon `¬ InPPoly diagonalHardLang`) and
`four_barrier_and_escape_route_synthesis` (isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly here and in
`ae_time_hierarchy_geske_huynh_seiferas91_atlas`). -/
theorem ghs91_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) GHS91 Flagship Theorems 1–2 (`a.e.` time hierarchy, poly/polylog ladders, `E` vs. `P`):
    ((∀ {t T : Nat → Nat}, TimeConstructible t → TimeConstructible T →
        (∀ a b, a ≤ b → T a ≤ T b) → LinearOrAbove T → TimeHierarchyGap t T →
        InDTIME T (ghsLang t T) ∧ IsBiImmuneDTIME t (ghsLang t T) ∧
        IsAEHardDTIME t (ghsLang t T) ∧ IsWholeDomainCore t (ghsLang t T) ∧
        ¬ InIODTIME t (ghsLang t T) ∧ ¬ InDTIME t (ghsLang t T)) ∧
      (∃ L : Lang, InE L ∧ IsPBiImmune L ∧ IsAEHardP L ∧ ¬ InP L)) ∧
    -- (2) GHS91 Sharpness Contrasts (tally collapse, unbounded-agenda breach, equal-bound defeat):
    ((∀ {t : Nat → Nat} {L : Lang}, LinearOrAbove t → IsTallyLang L →
        ¬ IsBiImmuneDTIME t L ∧ InIODTIME t L) ∧
      (∀ t : Nat → Nat, (¬ ∃ L : Lang, InDTIME t L ∧ IsAEHardDTIME t L) ∧
        ¬ TimeHierarchyGap t t)) ∧
    -- (3) Choice-free constructive separations (`satActiveVars = sat` & Shannon `¬ InPPoly`):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (4) Four-barrier and escape-route synthesis (relativization, natural proofs, Williams):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hunc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfour := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun tc_t tc_T hTm hTl hg => ghs91_ae_time_hierarchy tc_t tc_T hTm hTl hg,
      ghs91_poly_ae_hierarchy_and_bi_immunity.2.2⟩,
    ⟨fun ht hL => ⟨(ghs91_tally_collapses_ae ht hL).2.2.2.1,
        (ghs91_tally_collapses_ae ht hL).2.2.2.2.1⟩,
      fun t => ⟨(ghs91_self_defeat_at_equal_bound t).2.1,
        (ghs91_self_defeat_at_equal_bound t).2.2.2.1⟩⟩,
    ⟨hunc.1, hunc.2.1⟩,
    ⟨hfour.1.1.1, hfour.1.1.2.1, hfour.2.1.1, hfour.2.2.2.1⟩⟩

/-- **Unified Geske–Huynh–Seiferas (1991) Almost-Everywhere Time Hierarchy Atlas
(`ae_time_hierarchy_geske_huynh_seiferas91_atlas`):**
Master capstone theorem assembling:
1. Flagship Theorem 1 (`ghs91_ae_time_hierarchy`): tight `T(n) = ω(t(n) log t(n))` almost-everywhere
   deterministic time hierarchy with simultaneous `InDTIME T`, `IsBiImmuneDTIME t`,
   `IsAEHardDTIME t`, `IsWholeDomainCore t`, `¬ InIODTIME t`, and `¬ InDTIME t`;
2. Flagship Theorems 2–3 (`ghs91_poly_ae_hierarchy_and_bi_immunity`,
   `ghs91_strong_separation_and_core`): polynomial and tight polylog `a.e.` ladders, `P`-bi-immune
   and `a.e.-P`-hard set in `E`, complementary symmetry, sound-partial-decider finiteness, and
   two-sided strong separation;
3. Sharpness Contrasts (`ghs91_tally_collapses_ae`, `ghs91_unbounded_agenda_fails_time_bound`,
   `ghs91_self_defeat_at_equal_bound`) and kernel-checked (`decide`) executable witnesses;
4. All five live public `PNP` bridges (`FiniteAutomata`, `ConstructiveKarpLipton`,
   `SelfReduciblePSPACE`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem ae_time_hierarchy_geske_huynh_seiferas91_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1 — Tight GHS91 Almost-Everywhere Deterministic Time Hierarchy:
    (∀ {t T : Nat → Nat}, TimeConstructible t → TimeConstructible T →
      (∀ a b, a ≤ b → T a ≤ T b) → LinearOrAbove T → TimeHierarchyGap t T →
      InDTIME T (ghsLang t T) ∧ IsBiImmuneDTIME t (ghsLang t T) ∧
      IsAEHardDTIME t (ghsLang t T) ∧ IsWholeDomainCore t (ghsLang t T) ∧
      ¬ InIODTIME t (ghsLang t T) ∧ ¬ InDTIME t (ghsLang t T)) ∧
    -- (2) Flagship Theorems 2 & 3 — Polynomial/Polylog Ladders, `E` vs. `P`, Strong Separation:
    ((∀ k : Nat, 1 ≤ k →
        ∃ L : Lang,
          InDTIME (fun n => (n + 2) ^ (k + 1)) L ∧
          IsBiImmuneDTIME (fun n => (n + 2) ^ k) L ∧
          IsAEHardDTIME (fun n => (n + 2) ^ k) L ∧
          ¬ InIODTIME (fun n => (n + 2) ^ k) L) ∧
      (∀ k : Nat, 1 ≤ k →
        ∃ L : Lang,
          InDTIME (fun n => (n + 2) ^ k * (Nat.log 2 ((n + 2) ^ k + 2) + 1) ^ 2) L ∧
          IsBiImmuneDTIME (fun n => (n + 2) ^ k) L ∧
          IsAEHardDTIME (fun n => (n + 2) ^ k) L ∧
          ¬ InIODTIME (fun n => (n + 2) ^ k) L) ∧
      (∃ L : Lang, InE L ∧ IsPBiImmune L ∧ IsAEHardP L ∧ ¬ InP L) ∧
      (∀ {t T : Nat → Nat}, TimeConstructible t → TimeConstructible T →
        (∀ a b, a ≤ b → T a ≤ T b) → LinearOrAbove T → TimeHierarchyGap t T →
        ∀ (M : DTMProg) (c : Nat), SoundPartialDecider M (ghsLang t T) t c →
          IsFiniteLang (fun x => (runClocked M x (c * t x.length + c)).isSome))) ∧
    -- (3) Sharpness Contrasts & Kernel-Checked (`decide`) Witnesses:
    ((∀ {t : Nat → Nat} {L : Lang}, LinearOrAbove t → IsTallyLang L →
        ¬ IsBiImmuneDTIME t L ∧ InIODTIME t L) ∧
      (∀ k : Nat, 1 ≤ k → ∀ sz C : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
        C * ((n + 2) ^ k * (Nat.log 2 ((n + 2) ^ k + 2) + 1) ^ 2) + C <
          naiveFixedSizeScanCost sz (fun m => (m + 2) ^ k) n) ∧
      (∀ t : Nat → Nat, (¬ ∃ L : Lang, InDTIME t L ∧ IsAEHardDTIME t L) ∧
        ¬ TimeHierarchyGap t t) ∧
      (finiteAgendaTrace 0
        [ [false, true, true, false], [true, true, false, true],
          [true, true, false, true], [true, true, true, true] ] =
        [ (some 1, 2), (some 0, 3), (some 3, 11), (some 2, 15) ])) ∧
    -- (4) Bridge 1 (`FiniteAutomata` regular bi-immunity) + Bridge 4 (`CKS` path-replay & dual):
    ((∃ L : Lang,
        InDTIME (fun n => (n + 2) * (Nat.log 2 (n + 4) + 1) ^ 2) L ∧
        IsBiImmuneDTIME (fun n => n + 2) L ∧
        ¬ _root_.Language.IsRegular ({x | L x = true} : _root_.Language Bool)) ∧
      (∀ (t : Nat → Nat) (L : Lang), InDTIME t L →
        ∃ (M : DTMProg) (c : Nat), ∀ x : Word,
          let B := c * t x.length + c
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (dtmProgATM M x B) () 1 [] = L x ∧
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (dtmProgATM M x B).dual () 1 [] =
            complLang L x)) ∧
    -- (5) Bridge 2 (`ConstructiveKarpLipton`) + Bridge 3 (`SelfReduciblePSPACE`) +
    --     Bridge 5 (`GrandBarrierSynthesis`):
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hpoly := ghs91_poly_ae_hierarchy_and_bi_immunity
  have hfa := ghs91_finiteAutomata_bridge
  have hcks := ghs91_cks_aptime_pspace_bridge
  have hgb := ghs91_grand_barrier_synthesis_bridge
  refine ⟨fun tc_t tc_T hTm hTl hg => ghs91_ae_time_hierarchy tc_t tc_T hTm hTl hg,
    ⟨hpoly.1, hpoly.2.1, hpoly.2.2,
      fun tc_t tc_T hTm hTl hg =>
        (ghs91_strong_separation_and_core tc_t tc_T hTm hTl hg).2.2.2.2.1⟩,
    ⟨hgb.2.1.1,
      fun k hk sz C => by
        rcases (ghs91_unbounded_agenda_fails_time_bound k hk).2.1 sz C with ⟨N, hN⟩
        exact ⟨N, fun n hn => (hN n hn).1⟩,
      hgb.2.1.2,
      ghs91_witness_agenda_cancellation_trace⟩,
    ⟨let ⟨L, hT, hbi, _, _, hnr⟩ := hfa.2.2; ⟨L, hT, hbi, hnr⟩,
      fun t L hL => by
        rcases hcks.1 t L hL with ⟨M, c, hsim⟩
        exact ⟨M, c, fun x => ⟨(hsim x).2.1, (hsim x).2.2⟩⟩⟩,
    ⟨hgb.2.2.1.2, ghs91_selfReduciblePSPACE_bridge.2.2.2.2.2, hgb.2.2.2.2.2.2⟩⟩

end PNP.AETimeHierarchyGeskeHuynhSeiferas91Atlas
