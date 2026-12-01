/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCEIPBlackBoxLonelyCore

/-!
# Black-Box `PLS` Separations: Morioka Adversary (`{PPAD, PPADS, PPA, PPP} ⊈ PLS`) & Pyramid Pebbling (`PLS ⊈ PPA_p`)

This module establishes unconditional black-box decision-tree separations between `PLS` and the
rest of the `TFNP` pentagram (Beame–Cook–Edmonds–Impagliazzo–Pitassi *JCSS* 1998, Morioka 2001,
Buss–Johnson *APAL* 2012, Göös–Hollender–Jain–Maystre–Pires–Robere–Tao *JACM* 2024):

1. **Generic `Iter` Strong-Induction Adversary & Morioka Separations (`{PPAD, PPADS, PPA, PPP} ⊈ PLS`):**
   - Formalizes `IterAdversarySpec`, a stateful partial-oracle extension and trace-pruning framework
     against arbitrary `iterProblem M` reductions (`∀ M : Nat`).
   - Instantiates `IterAdversarySpec` for `pigeonProblem n` (`2 * qd + sd + 2 ≤ n`),
     `lonelyProblem n` (`4 * qd + 2 * sd + 3 ≤ 2 * n + 1`), and `endOfLineProblem n`
     (`4 * qd + sd + 2 ≤ n`), proving linear query+solution depth lower bounds for every
     `M : Nat` (hence `{endOfLineProblem, sinkOfLineProblem, lonelyProblem, pigeonProblem} ∉ InPLS`).

2. **Pyramid Pebbling (`PLS ⊈ PPA_p` for Every Prime `p`, `PLS ⊈ PPA`, `PLS ⊈ PPAD`):**
   - Defines the width-`3` pyramid pebbling contradiction `pyrCNF h` on `(h + 1) * (h + 1)`
     grid variables, proves choice-free unsatisfiability (`pyrCNF_unsat`), packages
     `pyrSearchProblem h`, and constructs an `O(1)`-depth reduction `pyrToIter h` showing
     `pyrSearchProblem ∈ InPLS`.
   - Constructs a `pyrClosure`-based rational/field Nullstellensatz pseudo-expectation `pyrEval`
     over ANY `[Field F]`, proving `h + 1 ≤ π.degree` for every
     `π : NSProof F (cnfToPolySystem F (pyrCNF h))` via straight-left / anti-diagonal column
     witness disjointness, separating `PLS` from `PPA_p` (for all primes `p ≥ 2`), `PPA`, and `PPAD`.
-/

set_option maxHeartbeats 1600000

namespace PNP.BCEIPTFNP

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.PolynomialCalculusPHP
open PNP.IdealProofSystem
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Generic `Iter` Adversary & Morioka Separations (`{PPAD, PPADS, PPA, PPP} ⊈ PLS`) -/

private def runAdvTrace {Q Ans Out State : Type} [DecidableEq Q]
    (step : State → Q → State × Ans) :
    State → List (Q × Ans) → QueryDT Q Ans Out → State × List (Q × Ans) × Out
  | st, τ, .leaf out => (st, τ, out)
  | st, τ, .branch q k =>
    match τ.lookup q with
    | some a => runAdvTrace step st τ (k a)
    | none =>
      let res := step st q
      runAdvTrace step res.1 ((q, res.2) :: τ) (k res.2)

private theorem mem_of_lookup_some_adv {Q Ans : Type} [DecidableEq Q]
    {q : Q} {a : Ans} : ∀ {ρ : List (Q × Ans)}, ρ.lookup q = some a → (q, a) ∈ ρ
  | [], h => by simp at h
  | (k, v) :: rest, h => by
    dsimp only [List.lookup] at h
    by_cases hqk : q = k
    · subst hqk; simp at h; subst h; exact List.mem_cons_self
    · have hb : (q == k) = false := beq_false_of_ne hqk
      rw [hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_some_adv h)

private theorem nodupKeys_of_lookup_none_adv {Q Ans : Type} [DecidableEq Q]
    {q : Q} {ρ : List (Q × Ans)} (h : ρ.lookup q = none) : q ∉ ρ.map Prod.fst := by
  induction ρ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.lookup, List.map_cons, List.mem_cons, not_or] at h ⊢
    by_cases hqk : q = k
    · have hb : (q == k) = true := beq_iff_eq.mpr hqk
      rw [hb] at h; cases h
    · have hb : (q == k) = false := beq_false_of_ne hqk
      rw [hb] at h
      exact ⟨hqk, ih h⟩

private theorem lookup_eq_some_of_mem_adv {Q Ans : Type} [DecidableEq Q]
    {ρ : List (Q × Ans)} (hnd : NodupKeys ρ) {q : Q} {a : Ans} (hm : (q, a) ∈ ρ) :
    ρ.lookup q = some a := by
  induction ρ with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    obtain ⟨hnk, hndRest⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with h_eq | hrest
    · cases h_eq; simp [List.lookup]
    · have hqk : q ≠ k := fun h => hnk (h ▸ List.mem_map.mpr ⟨(q, a), hrest, rfl⟩)
      have hb : (q == k) = false := beq_false_of_ne hqk
      change (match (q == k) with | true => some v | false => rest.lookup q) = some a
      rw [hb]
      exact ih hndRest hrest

private theorem runAdvTrace_subset {Q Ans Out State : Type} [DecidableEq Q]
    (step : State → Q → State × Ans) :
    ∀ (t : QueryDT Q Ans Out) (st : State) (τ : List (Q × Ans)),
      τ ⊆ (runAdvTrace step st τ t).2.1
  | .leaf _, _, τ => List.Subset.refl τ
  | .branch q k, st, τ => by
    cases hlu : τ.lookup q with
    | some a =>
      have heq : runAdvTrace step st τ (.branch q k) = runAdvTrace step st τ (k a) := by
        simp [runAdvTrace, hlu]
      rw [heq]
      exact runAdvTrace_subset step (k a) st τ
    | none =>
      have heq : runAdvTrace step st τ (.branch q k) =
          runAdvTrace step (step st q).1 ((q, (step st q).2) :: τ) (k (step st q).2) := by
        simp [runAdvTrace, hlu]
      rw [heq]
      exact fun p hp => runAdvTrace_subset step (k (step st q).2) (step st q).1
        ((q, (step st q).2) :: τ) (List.mem_cons_of_mem _ hp)

private theorem runAdvTrace_eval {Q Ans Out State : Type} [DecidableEq Q]
    (step : State → Q → State × Ans) :
    ∀ (t : QueryDT Q Ans Out) (st : State) (τ : List (Q × Ans)) (f : Q → Ans),
      (∀ p ∈ (runAdvTrace step st τ t).2.1, f p.1 = p.2) →
      t.eval f = (runAdvTrace step st τ t).2.2
  | .leaf out, st, τ, _f, _ => rfl
  | .branch q k, st, τ, f, hagree => by
    cases hlu : τ.lookup q with
    | some a =>
      have heq : runAdvTrace step st τ (.branch q k) = runAdvTrace step st τ (k a) := by
        simp [runAdvTrace, hlu]
      rw [heq] at hagree ⊢
      have hmem : (q, a) ∈ (runAdvTrace step st τ (k a)).2.1 :=
        runAdvTrace_subset step (k a) st τ (mem_of_lookup_some_adv hlu)
      have hfq : f q = a := hagree (q, a) hmem
      dsimp only [QueryDT.eval]
      rw [hfq]
      exact runAdvTrace_eval step (k a) st τ f hagree
    | none =>
      have heq : runAdvTrace step st τ (.branch q k) =
          runAdvTrace step (step st q).1 ((q, (step st q).2) :: τ) (k (step st q).2) := by
        simp [runAdvTrace, hlu]
      rw [heq] at hagree ⊢
      have hmem : (q, (step st q).2) ∈
          (runAdvTrace step (step st q).1 ((q, (step st q).2) :: τ) (k (step st q).2)).2.1 :=
        runAdvTrace_subset step (k (step st q).2) (step st q).1 ((q, (step st q).2) :: τ)
          List.mem_cons_self
      have hfq : f q = (step st q).2 := hagree (q, (step st q).2) hmem
      dsimp only [QueryDT.eval]
      rw [hfq]
      exact runAdvTrace_eval step (k (step st q).2) (step st q).1 ((q, (step st q).2) :: τ) f hagree

private structure IterAdversarySpec (P : QueryTFNPProblem)
    (repCap inc qd sd : Nat) where
  State : Type
  ValidSt : State → Prop
  SizeLe : State → Nat → Prop
  queryAnswer : State → P.Q → Option P.Ans
  initSt : State
  step : State → P.Q → State × P.Ans
  repair : State → List (P.Q × P.Ans) → State
  init_valid : ValidSt initSt
  init_size : SizeLe initSt repCap
  size_mono : ∀ {st k₁ k₂}, k₁ ≤ k₂ → SizeLe st k₁ → SizeLe st k₂
  step_valid : ∀ st q, ValidSt st → SizeLe st (repCap + inc * qd + inc * sd) →
    ValidSt (step st q).1
  step_size : ∀ st q k, ValidSt st → SizeLe st k → k ≤ repCap + inc * qd + inc * sd →
    SizeLe (step st q).1 (k + inc)
  step_mono : ∀ st q q' a', ValidSt st → SizeLe st (repCap + inc * qd + inc * sd) →
    queryAnswer st q' = some a' → queryAnswer (step st q).1 q' = some a'
  step_self : ∀ st q, ValidSt st → SizeLe st (repCap + inc * qd + inc * sd) →
    queryAnswer (step st q).1 q = some (step st q).2
  repair_spec : ∀ st τ, ValidSt st → SizeLe st (repCap + inc * qd) →
    NodupKeys τ → τ.length ≤ qd → (∀ p ∈ τ, queryAnswer st p.1 = some p.2) →
    ValidSt (repair st τ) ∧ SizeLe (repair st τ) repCap ∧
      (∀ p ∈ τ, queryAnswer (repair st τ) p.1 = some p.2)
  avoidSol : ∀ st (sol : P.Sol), ValidSt st → SizeLe st (repCap + inc * qd + inc * sd) →
    ∃ f : P.Q → P.Ans, (∀ q a, queryAnswer st q = some a → f q = a) ∧ ¬ P.Verify f sol

private theorem runAdvTrace_spec {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    {repCap inc qd sd : Nat} (A : IterAdversarySpec P repCap inc qd sd) :
    ∀ (d : Nat) {Out : Type} (t : QueryDT P.Q P.Ans Out) (st : A.State) (τ : List (P.Q × P.Ans))
      (k : Nat),
      t.DepthLe d → A.ValidSt st → A.SizeLe st k →
      k + inc * d ≤ repCap + inc * qd + inc * sd →
      NodupKeys τ →
      (∀ p ∈ τ, A.queryAnswer st p.1 = some p.2) →
      let res := runAdvTrace A.step st τ t
      A.ValidSt res.1 ∧
      A.SizeLe res.1 (k + inc * d) ∧
      NodupKeys res.2.1 ∧
      res.2.1.length ≤ τ.length + d ∧
      (∀ q' a', A.queryAnswer st q' = some a' → A.queryAnswer res.1 q' = some a') ∧
      (∀ p ∈ res.2.1, A.queryAnswer res.1 p.1 = some p.2) := by
  intro d
  induction d with
  | zero =>
    intro Out t st τ k ht hval hsize _hk hnd hcon
    cases t with
    | leaf out =>
      refine ⟨hval, A.size_mono (by omega) hsize, hnd, by simp [runAdvTrace],
        (fun _ _ h => h), hcon⟩
    | branch _ _ => cases ht
  | succ d ih =>
    intro Out t st τ k ht hval hsize hk hnd hcon
    cases t with
    | leaf out =>
      refine ⟨hval, A.size_mono (by omega) hsize, hnd, by simp [runAdvTrace],
        (fun _ _ h => h), hcon⟩
    | branch q fn =>
      cases hlu : τ.lookup q with
      | some a =>
        have heq : runAdvTrace A.step st τ (.branch q fn) = runAdvTrace A.step st τ (fn a) := by
          simp [runAdvTrace, hlu]
        rw [heq]
        obtain ⟨hv, hs, hnd2, hl, hm, hc⟩ := ih (fn a) st τ k (ht a) hval hsize (by
          rw [Nat.mul_succ] at hk; omega) hnd hcon
        exact ⟨hv, A.size_mono (by rw [Nat.mul_succ]; omega) hs, hnd2, by omega, hm, hc⟩
      | none =>
        have heq : runAdvTrace A.step st τ (.branch q fn) =
            runAdvTrace A.step (A.step st q).1 ((q, (A.step st q).2) :: τ) (fn (A.step st q).2) := by
          simp [runAdvTrace, hlu]
        rw [heq]
        have hk0 : k ≤ repCap + inc * qd + inc * sd := by
          have : 0 ≤ inc * (d + 1) := Nat.zero_le _
          omega
        have hs0 := A.size_mono hk0 hsize
        have hval1 := A.step_valid st q hval hs0
        have hs1 := A.step_size st q k hval hsize hk0
        have hm1 : ∀ q' a', A.queryAnswer st q' = some a' →
            A.queryAnswer (A.step st q).1 q' = some a' :=
          fun q' a' h => A.step_mono st q q' a' hval hs0 h
        have hself1 := A.step_self st q hval hs0
        have hnd1 : NodupKeys ((q, (A.step st q).2) :: τ) :=
          List.nodup_cons.mpr ⟨nodupKeys_of_lookup_none_adv hlu, hnd⟩
        have hcon1 : ∀ p ∈ (q, (A.step st q).2) :: τ, A.queryAnswer (A.step st q).1 p.1 = some p.2 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hr
          · exact hself1
          · exact hm1 p.1 p.2 (hcon p hr)
        have hk' : (k + inc) + inc * d ≤ repCap + inc * qd + inc * sd := by
          rw [Nat.mul_succ] at hk; omega
        obtain ⟨hv2, hs2, hnd2, hl2, hm2, hc2⟩ :=
          ih (fn (A.step st q).2) (A.step st q).1 ((q, (A.step st q).2) :: τ) (k + inc)
            (ht _) hval1 hs1 hk' hnd1 hcon1
        refine ⟨hv2, A.size_mono (by rw [Nat.mul_succ]; omega) hs2, hnd2, ?_, ?_, hc2⟩
        · simp only [List.length_cons] at hl2; omega
        · intro q' a' hq'; exact hm2 q' a' (hm1 q' a' hq')

private theorem iter_adversary_contradiction {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    {repCap inc qd sd M : Nat} (A : IterAdversarySpec P repCap inc qd sd)
    (r : QueryReduces qd sd P (iterProblem M)) : False := by
  let matchesSt : A.State → (P.Q → P.Ans) → Prop := fun st f =>
    ∀ q a, A.queryAnswer st q = some a → f q = a
  have hgo : ∀ (k : Nat) (u : Fin (M + 1)) (st_u : A.State) (w : Fin (M + 1)),
      M - u.val ≤ k →
      A.ValidSt st_u →
      A.SizeLe st_u repCap →
      (∀ f : P.Q → P.Ans, matchesSt st_u f → (r.queryMap u).eval f = w) →
      ((u = 0 ∧ w = 0) ∨ u < w) →
      False := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro u st_u w hk hval_u hsize_u hw_eval huw
      by_cases hwu : w ≤ u
      · have hu0 : u = 0 ∧ w = 0 := by
          rcases huw with h | hlt
          · exact h
          · exact False.elim ((Fin.not_lt.mpr hwu) hlt)
        rcases hu0 with ⟨rfl, rfl⟩
        let zM : Fin (M + 1) := 0
        have htr := runAdvTrace_spec A sd (r.solMap zM) st_u [] repCap (r.solDepth zM) hval_u hsize_u
          (by omega) List.nodup_nil (fun _ h => nomatch h)
        dsimp only at htr
        rcases htr with ⟨hval_s, hsize_s, _, _, hmono_s, hcon_s⟩
        let res_s := runAdvTrace A.step st_u [] (r.solMap zM)
        have hsize_s' : A.SizeLe res_s.1 (repCap + inc * qd + inc * sd) :=
          A.size_mono (by omega) hsize_s
        obtain ⟨f, hf_match, hf_not⟩ := A.avoidSol res_s.1 res_s.2.2 hval_s hsize_s'
        have hf_u : matchesSt st_u f := fun q a h => hf_match q a (hmono_s q a h)
        have hgu0 : (r.queryMap zM).eval f = zM := hw_eval f hf_u
        have hsol_eval : (r.solMap zM).eval f = res_s.2.2 :=
          runAdvTrace_eval A.step (r.solMap zM) st_u [] f fun p hp => hf_match p.1 p.2 (hcon_s p hp)
        have hver0 : iterVerify (fun v => (r.queryMap v).eval f) zM = true := by
          simp only [iterVerify, decide_eq_true_eq]
          left
          refine ⟨rfl, ?_⟩
          dsimp only [zM] at hgu0 ⊢
          exact hgu0
        have hsound := r.sound f zM hver0
        rw [hsol_eval] at hsound
        exact hf_not hsound
      · have huw_lt : u < w := lt_of_not_ge hwu
        have htr_w := runAdvTrace_spec A qd (r.queryMap w) st_u [] repCap (r.queryDepth w) hval_u hsize_u
          (by omega) List.nodup_nil (fun _ h => nomatch h)
        dsimp only at htr_w
        rcases htr_w with ⟨hval_w, hsize_w, hnd_w, hlen_w, hmono_w, hcon_w⟩
        let res_w := runAdvTrace A.step st_u [] (r.queryMap w)
        let z : Fin (M + 1) := res_w.2.2
        by_cases hzw : z ≤ w
        · have htr_s := runAdvTrace_spec A sd (r.solMap u) res_w.1 [] (repCap + inc * qd) (r.solDepth u)
            hval_w hsize_w (by omega) List.nodup_nil (fun _ h => nomatch h)
          dsimp only at htr_s
          rcases htr_s with ⟨hval_s, hsize_s, _, _, hmono_s, hcon_s⟩
          let res_s := runAdvTrace A.step res_w.1 [] (r.solMap u)
          obtain ⟨f, hf_match, hf_not⟩ := A.avoidSol res_s.1 res_s.2.2 hval_s hsize_s
          have hf_w : matchesSt res_w.1 f := fun q a h => hf_match q a (hmono_s q a h)
          have hf_u : matchesSt st_u f := fun q a h => hf_w q a (hmono_w q a h)
          have hgu : (r.queryMap u).eval f = w := hw_eval f hf_u
          have hgw : (r.queryMap w).eval f = z :=
            runAdvTrace_eval A.step (r.queryMap w) st_u [] f fun p hp => hf_w p.1 p.2 (hcon_w p hp)
          have hsol_eval : (r.solMap u).eval f = res_s.2.2 :=
            runAdvTrace_eval A.step (r.solMap u) res_w.1 [] f fun p hp => hf_match p.1 p.2 (hcon_s p hp)
          have hver : iterVerify (fun v => (r.queryMap v).eval f) u = true := by
            simp only [iterVerify, decide_eq_true_eq]
            right
            rw [hgu, hgw]
            exact ⟨huw_lt, hzw⟩
          have hsound := r.sound f u hver
          rw [hsol_eval] at hsound
          exact hf_not hsound
        · have hwz_lt : w < z := lt_of_not_ge hzw
          have hrep := A.repair_spec res_w.1 res_w.2.1 hval_w hsize_w hnd_w (by simpa using hlen_w) hcon_w
          rcases hrep with ⟨hval_w', hsize_w', hcon_w'⟩
          have hz_eval : ∀ f : P.Q → P.Ans, matchesSt (A.repair res_w.1 res_w.2.1) f →
              (r.queryMap w).eval f = z := fun f hf =>
            runAdvTrace_eval A.step (r.queryMap w) st_u [] f fun p hp => hf p.1 p.2 (hcon_w' p hp)
          have hk' : M - w.val < k := by
            have hlt_val : u.val < w.val := huw_lt
            have hw_le : w.val ≤ M := Nat.lt_succ_iff.mp w.isLt
            omega
          exact ih (M - w.val) hk' w (A.repair res_w.1 res_w.2.1) z (Nat.le_refl _)
            hval_w' hsize_w' hz_eval (Or.inr hwz_lt)
  let zM0 : Fin (M + 1) := 0
  have htr0 := runAdvTrace_spec A qd (r.queryMap zM0) A.initSt [] repCap (r.queryDepth zM0)
    A.init_valid A.init_size (by omega) List.nodup_nil (fun _ h => nomatch h)
  dsimp only at htr0
  rcases htr0 with ⟨hval0, hsize0, hnd0, hlen0, _, hcon0⟩
  let res0 := runAdvTrace A.step A.initSt [] (r.queryMap zM0)
  let st0 := A.repair res0.1 res0.2.1
  have hrep0 := A.repair_spec res0.1 res0.2.1 hval0 hsize0 hnd0 (by simpa using hlen0) hcon0
  rcases hrep0 with ⟨hval0', hsize0', hcon0'⟩
  let z0 : Fin (M + 1) := res0.2.2
  have hw0 : ∀ f : P.Q → P.Ans, matchesSt st0 f → (r.queryMap zM0).eval f = z0 := fun f hf =>
    runAdvTrace_eval A.step (r.queryMap zM0) A.initSt [] f fun p hp => hf p.1 p.2 (hcon0' p hp)
  have huw0 : (zM0 = (0 : Fin (M + 1)) ∧ z0 = 0) ∨ zM0 < z0 := by
    by_cases hz : z0 = 0
    · exact Or.inl ⟨rfl, hz⟩
    · exact Or.inr (Fin.pos_of_ne_zero hz)
  exact hgo M zM0 st0 z0 (Nat.le_refl M) hval0' hsize0' hw0 huw0

/-! ### `Pigeon` (`PPP`) ⊈ `PLS` (`iterProblem M`) -/

private noncomputable def freshFinAvoid {N : Nat} (used : List (Fin N)) (h : used.length < N) :
    Fin N :=
  Classical.choose (show ∃ j : Fin N, j ∉ used from by
    by_contra hnone
    push Not at hnone
    have hle := nodup_length_le_of_subset (List.finRange N) used (List.nodup_finRange N) fun j _ => hnone j
    rw [List.length_finRange] at hle
    omega)

private theorem freshFinAvoid_not_mem {N : Nat} (used : List (Fin N)) (h : used.length < N) :
    freshFinAvoid used h ∉ used :=
  Classical.choose_spec (show ∃ j : Fin N, j ∉ used from by
    by_contra hnone
    push Not at hnone
    have hle := nodup_length_le_of_subset (List.finRange N) used (List.nodup_finRange N) fun j _ => hnone j
    rw [List.length_finRange] at hle
    omega)

private theorem nodup_snd_inj {α β : Type} {σ : List (α × β)} (hval : (σ.map Prod.snd).Nodup)
    {a₁ a₂ : α} {b : β} (h1 : (a₁, b) ∈ σ) (h2 : (a₂, b) ∈ σ) : a₁ = a₂ := by
  induction σ with
  | nil => cases h1
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    obtain ⟨hp, hrest⟩ := List.nodup_cons.mp hval
    rcases List.mem_cons.mp h1 with h1' | hm1 <;> rcases List.mem_cons.mp h2 with h2' | hm2
    · cases h1'; cases h2'; rfl
    · cases h1'; exact False.elim (hp (List.mem_map.mpr ⟨(a₂, b), hm2, rfl⟩))
    · cases h2'; exact False.elim (hp (List.mem_map.mpr ⟨(a₁, b), hm1, rfl⟩))
    · exact ih hrest hm1 hm2

private theorem pigeon_vals_nodup_of_subset {n : Nat} {ρ σ : List (Fin (n + 1) × Fin n)}
    (hsub : ρ ⊆ σ) (_hnd : NodupKeys σ) (hval : (σ.map Prod.snd).Nodup) (hndρ : NodupKeys ρ) :
    (ρ.map Prod.snd).Nodup := by
  induction ρ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    obtain ⟨hi_nin, hnd_rest⟩ := List.nodup_cons.mp hndρ
    have hrest_val := ih (fun x hx => hsub (List.mem_cons_of_mem _ hx)) hnd_rest
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, hrest_val⟩
    intro hj_mem
    obtain ⟨⟨i', j'⟩, hmem', hj_eq⟩ := List.mem_map.mp hj_mem
    dsimp only at hj_eq
    subst hj_eq
    have hne_i : i' ≠ i := fun heq => hi_nin (heq ▸ List.mem_map.mpr ⟨(i', j'), hmem', rfl⟩)
    have heq_i := nodup_snd_inj hval (hsub List.mem_cons_self)
      (hsub (List.mem_cons_of_mem _ hmem'))
    exact hne_i heq_i.symm

private noncomputable def pigeonStep (n : Nat) (hn : 0 < n)
    (st : List (Fin (n + 1) × Fin n)) (q : Fin (n + 1)) :
    List (Fin (n + 1) × Fin n) × Fin n :=
  match st.lookup q with
  | some j => (st, j)
  | none =>
    if h : st.length < n then
      let j := freshFinAvoid (st.map Prod.snd) (by simpa using h)
      ((q, j) :: st, j)
    else
      (st, ⟨0, hn⟩)

private theorem pigeonStep_spec (n : Nat) (hn : 0 < n)
    (st : List (Fin (n + 1) × Fin n)) (q : Fin (n + 1))
    (hv : NodupKeys st ∧ (st.map Prod.snd).Nodup) (hs : st.length < n) :
    (NodupKeys (pigeonStep n hn st q).1 ∧ ((pigeonStep n hn st q).1.map Prod.snd).Nodup) ∧
    (pigeonStep n hn st q).1.length ≤ st.length + 1 ∧
    (∀ q' a', st.lookup q' = some a' → (pigeonStep n hn st q).1.lookup q' = some a') ∧
    (pigeonStep n hn st q).1.lookup q = some (pigeonStep n hn st q).2 := by
  cases hlu : st.lookup q with
  | some j =>
    have hst : pigeonStep n hn st q = (st, j) := by simp [pigeonStep, hlu]
    rw [hst]
    exact ⟨hv, by dsimp only; omega, fun _ _ h => h, hlu⟩
  | none =>
    have hst : pigeonStep n hn st q =
        ((q, freshFinAvoid (st.map Prod.snd) (by simpa using hs)) :: st,
         freshFinAvoid (st.map Prod.snd) (by simpa using hs)) := by
      simp [pigeonStep, hlu, hs]
    rw [hst]
    refine ⟨⟨List.nodup_cons.mpr ⟨nodupKeys_of_lookup_none_adv hlu, hv.1⟩,
      List.nodup_cons.mpr ⟨freshFinAvoid_not_mem _ (by simpa using hs), hv.2⟩⟩,
      by simp, ?_, by simp [List.lookup]⟩
    intro q' a' hq'
    have hne : q' ≠ q := fun he => by rw [he, hlu] at hq'; cases hq'
    dsimp only [List.lookup]
    rw [beq_false_of_ne hne]
    exact hq'

private def pigeonQueryAns (n : Nat)
    (st : List (Fin (n + 1) × Fin n)) (q : Fin (n + 1)) : Option (Fin n) :=
  st.lookup q

private theorem pigeonAvoidSolAux (n : Nat)
    (st : List (Fin (n + 1) × Fin n)) (sol : Fin (n + 1) × Fin (n + 1))
    (hv : NodupKeys st ∧ (st.map Prod.snd).Nodup) (hlt2_b : st.length + 2 ≤ n) :
    ∃ f : Fin (n + 1) → Fin n, (∀ q a, st.lookup q = some a → f q = a) ∧
      ¬ (pigeonProblem n).Verify f sol := by
  have hlt1 : st.length < n := by omega
  let j1 := freshFinAvoid (st.map Prod.snd) (by simpa using hlt1)
  have hj1_not : j1 ∉ st.map Prod.snd := freshFinAvoid_not_mem _ _
  have hlt2 : (j1 :: st.map Prod.snd).length < n := by
    simp only [List.length_cons, List.length_map]; omega
  let j2 := freshFinAvoid (j1 :: st.map Prod.snd) hlt2
  have hj2_not : j2 ∉ j1 :: st.map Prod.snd := freshFinAvoid_not_mem _ _
  have hj2_ne_j1 : j2 ≠ j1 := fun h => hj2_not (h ▸ List.mem_cons_self)
  have hj2_st : j2 ∉ st.map Prod.snd := fun h => hj2_not (List.mem_cons_of_mem _ h)
  let f : Fin (n + 1) → Fin n := fun i =>
    match st.lookup i with
    | some j => j
    | none => if i = sol.1 then j1 else j2
  refine ⟨f, fun q a hqa => by simp [f, hqa], fun hver => ?_⟩
  dsimp only [pigeonProblem] at hver
  rcases hver with ⟨hne, heq⟩
  by_cases h1 : ∃ a1, st.lookup sol.1 = some a1
  · obtain ⟨a1, ha1⟩ := h1
    have hf1 : f sol.1 = a1 := by simp [f, ha1]
    by_cases h2 : ∃ a2, st.lookup sol.2 = some a2
    · obtain ⟨a2, ha2⟩ := h2
      have hf2 : f sol.2 = a2 := by simp [f, ha2]
      have ha_eq : a1 = a2 := by rw [← hf1, ← hf2, heq]
      subst ha_eq
      exact hne (nodup_snd_inj hv.2 (mem_of_lookup_some_adv ha1) (mem_of_lookup_some_adv ha2))
    · have hlu2 : st.lookup sol.2 = none := Option.eq_none_iff_forall_ne_some.mpr fun a => by
        intro he; exact h2 ⟨a, he⟩
      have hf2 : f sol.2 = j2 := by simp [f, hlu2, Ne.symm hne]
      have ha1_mem : a1 ∈ st.map Prod.snd :=
        List.mem_map.mpr ⟨(sol.1, a1), mem_of_lookup_some_adv ha1, rfl⟩
      exact hj2_st (by rw [← hf2, ← heq, hf1]; exact ha1_mem)
  · have hlu1 : st.lookup sol.1 = none := Option.eq_none_iff_forall_ne_some.mpr fun a => by
      intro he; exact h1 ⟨a, he⟩
    have hf1 : f sol.1 = j1 := by simp [f, hlu1]
    by_cases h2 : ∃ a2, st.lookup sol.2 = some a2
    · obtain ⟨a2, ha2⟩ := h2
      have hf2 : f sol.2 = a2 := by simp [f, ha2]
      have ha2_mem : a2 ∈ st.map Prod.snd :=
        List.mem_map.mpr ⟨(sol.2, a2), mem_of_lookup_some_adv ha2, rfl⟩
      exact hj1_not (by rw [← hf1, heq, hf2]; exact ha2_mem)
    · have hlu2 : st.lookup sol.2 = none := Option.eq_none_iff_forall_ne_some.mpr fun a => by
        intro he; exact h2 ⟨a, he⟩
      have hf2 : f sol.2 = j2 := by simp [f, hlu2, Ne.symm hne]
      exact hj2_ne_j1 (by rw [← hf2, ← heq, hf1])

private noncomputable def pigeonAdvSpec (n qd sd : Nat) (hbound : 2 * qd + sd + 2 ≤ n) :
    IterAdversarySpec (pigeonProblem n) qd 1 qd sd where
  State := List (Fin (n + 1) × Fin n)
  ValidSt st := NodupKeys st ∧ (st.map Prod.snd).Nodup
  SizeLe st k := st.length ≤ k
  queryAnswer := pigeonQueryAns n
  initSt := []
  step := pigeonStep n (by omega)
  repair _ τ := τ
  init_valid := ⟨List.nodup_nil, List.nodup_nil⟩
  init_size := Nat.zero_le _
  size_mono hle h := le_trans h hle
  step_valid st q hv hs := (pigeonStep_spec n (by omega) st q hv (by omega)).1
  step_size st q k hv hs hk := le_trans (pigeonStep_spec n (by omega) st q hv (by omega)).2.1 (by omega)
  step_mono st q q' a' hv hs hq' := (pigeonStep_spec n (by omega) st q hv (by omega)).2.2.1 q' a' hq'
  step_self st q hv hs := (pigeonStep_spec n (by omega) st q hv (by omega)).2.2.2
  repair_spec (st : List (Fin (n + 1) × Fin n)) (τ : List (Fin (n + 1) × Fin n)) hv _ hndτ hlen hcon :=
    ⟨⟨hndτ, pigeon_vals_nodup_of_subset
        (fun p hp => @mem_of_lookup_some_adv (Fin (n + 1)) (Fin n) _ p.1 p.2 st (hcon p hp))
        hv.1 hv.2 hndτ⟩,
     hlen, fun p hp => @lookup_eq_some_of_mem_adv (Fin (n + 1)) (Fin n) _ τ hndτ p.1 p.2 hp⟩
  avoidSol (st : List (Fin (n + 1) × Fin n)) (sol : Fin (n + 1) × Fin (n + 1)) hv hs :=
    pigeonAvoidSolAux n st sol hv (by omega)

/-- **Morioka's Theorem (`Pigeon ∉ PLS`, Arbitrary `M`):**
For every `M : Nat`, any decision-tree reduction `QueryReduces qd sd (pigeonProblem n) (iterProblem M)`
satisfies `n ≤ 2 * qd + sd + 1`. -/
theorem pigeon_not_queryRed_to_iter {n qd sd M : Nat}
    (r : QueryReduces qd sd (pigeonProblem n) (iterProblem M)) :
    n ≤ 2 * qd + sd + 1 := by
  by_contra hlt
  let : DecidableEq (pigeonProblem n).Q := inferInstanceAs (DecidableEq (Fin (n + 1)))
  let : DecidableEq (pigeonProblem n).Ans := inferInstanceAs (DecidableEq (Fin n))
  exact iter_adversary_contradiction (pigeonAdvSpec n qd sd (by omega)) r

/-- Unconditional black-box separation `Pigeon ∉ InPLS` (`PPP ⊈ PLS`). -/
theorem pigeon_not_in_pls : ¬ InPLS pigeonProblem := by
  intro ⟨c, k, hck⟩
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 4 (3 * c + 2) k (by omega)
  let n := max N₀ 8
  have hnN : N₀ ≤ n := le_max_left _ _
  have hn8 : 8 ≤ n := le_max_right _ _
  obtain ⟨M, _, ⟨r⟩⟩ := hck n
  have hle := pigeon_not_queryRed_to_iter r
  have hlt := hN₀ n hnN
  have hlog : 1 ≤ (Nat.log 2 (n + 2) + 1) ^ k := Nat.one_le_pow k _ (Nat.le_add_left 1 _)
  have hassoc : 3 * (c * (Nat.log 2 (n + 2) + 1) ^ k) =
      3 * c * (Nat.log 2 (n + 2) + 1) ^ k := by ring
  have h3 : 3 * (c * (Nat.log 2 (n + 2) + 1) ^ k) + 1 < n := by
    have hmul : 3 * (c * (Nat.log 2 (n + 2) + 1) ^ k) + 2 ≤
        (3 * c + 2) * (Nat.log 2 (n + 2) + 1) ^ k := by
      have : 2 ≤ 2 * (Nat.log 2 (n + 2) + 1) ^ k := by omega
      calc 3 * (c * (Nat.log 2 (n + 2) + 1) ^ k) + 2
          ≤ 3 * c * (Nat.log 2 (n + 2) + 1) ^ k + 2 * (Nat.log 2 (n + 2) + 1) ^ k := by omega
        _ = (3 * c + 2) * (Nat.log 2 (n + 2) + 1) ^ k := by ring
    have hdiv : n / 4 ≤ n := Nat.div_le_self n 4
    omega
  omega

/-! ### `Lonely` (`PPA`) ⊈ `PLS` (`iterProblem M`) -/

private theorem nodupKeys_filter_adv {α β : Type} [DecidableEq α]
    (l : List (α × β)) (p : α × β → Bool) (hnd : NodupKeys l) :
    NodupKeys (l.filter p) := by
  induction l with
  | nil => simp [NodupKeys]
  | cons x rest ih =>
    rcases x with ⟨k, v⟩
    obtain ⟨hk, hndR⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    split_ifs
    · refine List.nodup_cons.mpr ⟨?_, ih hndR⟩
      intro hm
      obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hm
      exact hk (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, hyk⟩)
    · exact ih hndR

private def lonelyQueryAns (n : Nat)
    (st : List (Fin (2 * n + 1) × Fin (2 * n + 1))) (q : Fin (2 * n + 1)) :
    Option (Fin (2 * n + 1)) :=
  st.lookup q

private noncomputable def lonelyStep (n : Nat)
    (st : List (Fin (2 * n + 1) × Fin (2 * n + 1))) (q : Fin (2 * n + 1)) :
    List (Fin (2 * n + 1) × Fin (2 * n + 1)) × Fin (2 * n + 1) :=
  match st.lookup q with
  | some v => (st, v)
  | none =>
    if h : st.length + 2 ≤ 2 * n + 1 then
      let v := freshFinAvoid (q :: st.map Prod.fst) (by simp; omega)
      ((q, v) :: (v, q) :: st, v)
    else
      (st, q)

private theorem lonelyStep_spec (n : Nat)
    (st : List (Fin (2 * n + 1) × Fin (2 * n + 1))) (q : Fin (2 * n + 1))
    (hv : NodupKeys st ∧ ∀ p ∈ st, p.1 ≠ p.2 ∧ (p.2, p.1) ∈ st)
    (hs : st.length + 2 ≤ 2 * n + 1) :
    (NodupKeys (lonelyStep n st q).1 ∧
      ∀ p ∈ (lonelyStep n st q).1, p.1 ≠ p.2 ∧ (p.2, p.1) ∈ (lonelyStep n st q).1) ∧
    (lonelyStep n st q).1.length ≤ st.length + 2 ∧
    (∀ q' a', st.lookup q' = some a' → (lonelyStep n st q).1.lookup q' = some a') ∧
    (lonelyStep n st q).1.lookup q = some (lonelyStep n st q).2 := by
  cases hlu : st.lookup q with
  | some v =>
    have hst : lonelyStep n st q = (st, v) := by simp [lonelyStep, hlu]
    rw [hst]
    exact ⟨hv, by dsimp only; omega, fun _ _ h => h, hlu⟩
  | none =>
    let v := freshFinAvoid (q :: st.map Prod.fst) (by simp; omega)
    have hst : lonelyStep n st q = ((q, v) :: (v, q) :: st, v) := by
      simp [lonelyStep, hlu, hs, v]
    rw [hst]
    have hv_not : v ∉ q :: st.map Prod.fst := freshFinAvoid_not_mem _ _
    have hv_ne_q : v ≠ q := fun h => hv_not (h ▸ List.mem_cons_self)
    have hv_not_st : v ∉ st.map Prod.fst := fun h => hv_not (List.mem_cons_of_mem _ h)
    have hq_not_st : q ∉ st.map Prod.fst := nodupKeys_of_lookup_none_adv hlu
    have hnd : NodupKeys ((q, v) :: (v, q) :: st) := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hv_not_st, hv.1⟩⟩
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hv_ne_q.symm, hq_not_st⟩
    refine ⟨⟨hnd, fun p hp => ?_⟩, by simp, ?_, by simp [List.lookup]⟩
    · rcases List.mem_cons.mp hp with rfl | hp1
      · exact ⟨hv_ne_q.symm, List.mem_cons_of_mem _ List.mem_cons_self⟩
      · rcases List.mem_cons.mp hp1 with rfl | hp2
        · exact ⟨hv_ne_q, List.mem_cons_self⟩
        · obtain ⟨hne, hsym⟩ := hv.2 p hp2
          exact ⟨hne, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsym)⟩
    · intro q' a' hq'
      have hq'_mem : q' ∈ st.map Prod.fst :=
        List.mem_map.mpr ⟨(q', a'), mem_of_lookup_some_adv hq', rfl⟩
      have hq'_ne_q : q' ≠ q := fun h => by rw [h, hlu] at hq'; cases hq'
      have hq'_ne_v : q' ≠ v := fun h => hv_not_st (h ▸ hq'_mem)
      dsimp only [List.lookup]
      rw [beq_false_of_ne hq'_ne_q, beq_false_of_ne hq'_ne_v]
      exact hq'

private theorem lonelyAvoidSolAux (n : Nat)
    (st : List (Fin (2 * n + 1) × Fin (2 * n + 1))) (sol : Fin (2 * n + 1))
    (hv : NodupKeys st ∧ ∀ p ∈ st, p.1 ≠ p.2 ∧ (p.2, p.1) ∈ st)
    (hs : st.length + 2 ≤ 2 * n + 1) :
    ∃ f : Fin (2 * n + 1) → Fin (2 * n + 1),
      (∀ q a, st.lookup q = some a → f q = a) ∧ ¬ (lonelyProblem n).Verify f sol := by
  by_cases hlu : ∃ v, st.lookup sol = some v
  · obtain ⟨v, hv_lu⟩ := hlu
    let f : Fin (2 * n + 1) → Fin (2 * n + 1) := fun q => (st.lookup q).getD q
    refine ⟨f, fun q a hqa => by simp [f, hqa], fun hver => ?_⟩
    have hmem : (sol, v) ∈ st := mem_of_lookup_some_adv hv_lu
    obtain ⟨hne, hsym⟩ := hv.2 (sol, v) hmem
    have hvs : st.lookup v = some sol := lookup_eq_some_of_mem_adv hv.1 hsym
    have hfs : f sol = v := by simp [f, hv_lu]
    have hfv : f v = sol := by simp [f, hvs]
    have hpair : lonelyPaired f sol = true := by
      rw [lonelyPaired, decide_eq_true_eq, hfs, hfv]
      exact ⟨hne.symm, rfl⟩
    simp [lonelyProblem, hpair] at hver
  · have hnone : st.lookup sol = none := Option.eq_none_iff_forall_ne_some.mpr fun v hv' =>
      hlu ⟨v, hv'⟩
    have hlt : (sol :: st.map Prod.fst).length < 2 * n + 1 := by
      simp only [List.length_cons, List.length_map]; omega
    let v := freshFinAvoid (sol :: st.map Prod.fst) hlt
    have hv_not : v ∉ sol :: st.map Prod.fst := freshFinAvoid_not_mem _ _
    have hv_ne : v ≠ sol := fun h => hv_not (h ▸ List.mem_cons_self)
    have hv_st : v ∉ st.map Prod.fst := fun h => hv_not (List.mem_cons_of_mem _ h)
    let f : Fin (2 * n + 1) → Fin (2 * n + 1) := fun q =>
      if q = sol then v else if q = v then sol else (st.lookup q).getD q
    refine ⟨f, fun q a hqa => ?_, fun hver => ?_⟩
    · have hqm : q ∈ st.map Prod.fst :=
        List.mem_map.mpr ⟨(q, a), mem_of_lookup_some_adv hqa, rfl⟩
      have hqs : q ≠ sol := fun h => by rw [h, hnone] at hqa; cases hqa
      have hqv : q ≠ v := fun h => hv_st (h ▸ hqm)
      simp [f, hqs, hqv, hqa]
    · have hfs : f sol = v := by simp [f]
      have hfv : f v = sol := by simp [f, hv_ne]
      have hpair : lonelyPaired f sol = true := by
        rw [lonelyPaired, decide_eq_true_eq, hfs, hfv]
        exact ⟨hv_ne, rfl⟩
      simp [lonelyProblem, hpair] at hver

private def lonelyRepair (n : Nat)
    (st τ : List (Fin (2 * n + 1) × Fin (2 * n + 1))) :
    List (Fin (2 * n + 1) × Fin (2 * n + 1)) :=
  st.filter fun p => decide (p ∈ τ ∨ (p.2, p.1) ∈ τ)

private theorem lonelyRepair_spec (n qd : Nat)
    (st τ : List (Fin (2 * n + 1) × Fin (2 * n + 1)))
    (hv : NodupKeys st ∧ ∀ p ∈ st, p.1 ≠ p.2 ∧ (p.2, p.1) ∈ st)
    (_hndτ : NodupKeys τ) (hlen : τ.length ≤ qd)
    (hcon : ∀ p ∈ τ, st.lookup p.1 = some p.2) :
    (NodupKeys (lonelyRepair n st τ) ∧
      ∀ p ∈ lonelyRepair n st τ, p.1 ≠ p.2 ∧ (p.2, p.1) ∈ lonelyRepair n st τ) ∧
    (lonelyRepair n st τ).length ≤ 2 * qd ∧
    ∀ p ∈ τ, (lonelyRepair n st τ).lookup p.1 = some p.2 := by
  let st' := lonelyRepair n st τ
  have hnd' : NodupKeys st' := nodupKeys_filter_adv st _ hv.1
  have hval' : ∀ p ∈ st', p.1 ≠ p.2 ∧ (p.2, p.1) ∈ st' := fun p hp => by
    obtain ⟨hpst, hdec⟩ := List.mem_filter.mp hp
    obtain ⟨hne, hsym⟩ := hv.2 p hpst
    refine ⟨hne, List.mem_filter.mpr ⟨hsym, decide_eq_true ?_⟩⟩
    rcases of_decide_eq_true hdec with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hnodup' : st'.Nodup := by
    have hm : (st'.map Prod.fst).Nodup := hnd'
    exact hm.of_map Prod.fst
  have hsub : st' ⊆ τ ++ τ.map Prod.swap := fun p hp => by
    obtain ⟨_, hdec⟩ := List.mem_filter.mp hp
    rcases of_decide_eq_true hdec with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(p.2, p.1), h, rfl⟩)
  have hlen' : st'.length ≤ 2 * qd := by
    have hle := nodup_length_le_of_subset st' (τ ++ τ.map Prod.swap) hnodup' hsub
    rw [List.length_append, List.length_map] at hle
    omega
  have hcon' : ∀ p ∈ τ, st'.lookup p.1 = some p.2 := fun p hp => by
    have hpst : p ∈ st := mem_of_lookup_some_adv (hcon p hp)
    have hp' : p ∈ st' := List.mem_filter.mpr ⟨hpst, decide_eq_true (Or.inl hp)⟩
    exact lookup_eq_some_of_mem_adv hnd' hp'
  exact ⟨⟨hnd', hval'⟩, hlen', hcon'⟩

private noncomputable def lonelyAdvSpec (n qd sd : Nat)
    (hbound : 4 * qd + 2 * sd + 3 ≤ 2 * n + 1) :
    IterAdversarySpec (lonelyProblem n) (2 * qd) 2 qd sd where
  State := List (Fin (2 * n + 1) × Fin (2 * n + 1))
  ValidSt st := NodupKeys st ∧ ∀ p ∈ st, p.1 ≠ p.2 ∧ (p.2, p.1) ∈ st
  SizeLe st k := st.length ≤ k
  queryAnswer := lonelyQueryAns n
  initSt := []
  step := lonelyStep n
  repair := lonelyRepair n
  init_valid := ⟨List.nodup_nil, fun _ h => nomatch h⟩
  init_size := Nat.zero_le _
  size_mono hle h := le_trans h hle
  step_valid st q hv hs := (lonelyStep_spec n st q hv (by omega)).1
  step_size st q k hv hs hk := le_trans (lonelyStep_spec n st q hv (by omega)).2.1 (by omega)
  step_mono st q q' a' hv hs hq' := (lonelyStep_spec n st q hv (by omega)).2.2.1 q' a' hq'
  step_self st q hv hs := (lonelyStep_spec n st q hv (by omega)).2.2.2
  repair_spec st τ hv _ hndτ hlen hcon := lonelyRepair_spec n qd st τ hv hndτ hlen hcon
  avoidSol st sol hv hs := lonelyAvoidSolAux n st sol hv (by omega)

/-- **Morioka's Theorem (`Lonely ∉ PLS`, Arbitrary `M`):**
Every decision-tree reduction `QueryReduces qd sd (lonelyProblem n) (iterProblem M)` obeys
`2 * n + 1 ≤ 4 * qd + 2 * sd + 2`. -/
theorem lonely_not_queryRed_to_iter {n qd sd M : Nat}
    (r : QueryReduces qd sd (lonelyProblem n) (iterProblem M)) :
    2 * n + 1 ≤ 4 * qd + 2 * sd + 2 := by
  by_contra hlt
  let : DecidableEq (lonelyProblem n).Q := inferInstanceAs (DecidableEq (Fin (2 * n + 1)))
  let : DecidableEq (lonelyProblem n).Ans := inferInstanceAs (DecidableEq (Fin (2 * n + 1)))
  exact iter_adversary_contradiction (lonelyAdvSpec n qd sd (by omega)) r

/-- Unconditional black-box separation `Lonely ∉ InPLS` (`PPA ⊈ PLS`). -/
theorem lonely_not_in_pls : ¬ InPLS lonelyProblem := by
  intro ⟨c, k, hck⟩
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 4 (6 * c + 2) k (by omega)
  let n := max N₀ 8
  obtain ⟨M, _, ⟨r⟩⟩ := hck n
  have hle := lonely_not_queryRed_to_iter r
  have hlt := hN₀ n (le_max_left _ _)
  have hlog : 1 ≤ (Nat.log 2 (n + 2) + 1) ^ k := Nat.one_le_pow k _ (Nat.le_add_left 1 _)
  have hassoc : 6 * (c * (Nat.log 2 (n + 2) + 1) ^ k) =
      6 * c * (Nat.log 2 (n + 2) + 1) ^ k := by ring
  have hdiv : n / 4 ≤ n := Nat.div_le_self n 4
  have hmul : 6 * (c * (Nat.log 2 (n + 2) + 1) ^ k) + 2 ≤
      (6 * c + 2) * (Nat.log 2 (n + 2) + 1) ^ k := by
    have : 2 ≤ 2 * (Nat.log 2 (n + 2) + 1) ^ k := by omega
    calc 6 * (c * (Nat.log 2 (n + 2) + 1) ^ k) + 2
        ≤ 6 * c * (Nat.log 2 (n + 2) + 1) ^ k + 2 * (Nat.log 2 (n + 2) + 1) ^ k := by omega
      _ = (6 * c + 2) * (Nat.log 2 (n + 2) + 1) ^ k := by ring
  omega

/-! ### `EndOfLine` (`PPAD`) & `SinkOfLine` (`PPADS`) ⊈ `PLS` (`iterProblem M`) -/

private def revLookup {α β : Type} [DecidableEq β] : List (α × β) → β → Option α
  | [], _ => none
  | (a, b) :: rest, target => if b = target then some a else revLookup rest target

private theorem mem_of_revLookup_some {α β : Type} [DecidableEq β]
    {a : α} {b : β} : ∀ {l : List (α × β)}, revLookup l b = some a → (a, b) ∈ l
  | [], h => by simp [revLookup] at h
  | (x, y) :: rest, h => by
    dsimp only [revLookup] at h
    by_cases hy : y = b
    · subst hy; simp at h; subst h; exact List.mem_cons_self
    · simp only [hy, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_of_revLookup_some h)

private theorem revLookup_none_not_mem {α β : Type} [DecidableEq β]
    {b : β} : ∀ {l : List (α × β)}, revLookup l b = none → b ∉ l.map Prod.snd
  | [], _ => by simp
  | (x, y) :: rest, h => by
    dsimp only [revLookup] at h
    by_cases hy : y = b
    · simp only [hy, ↓reduceIte] at h; cases h
    · simp only [hy, ↓reduceIte] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm hy, revLookup_none_not_mem h⟩

private theorem revLookup_eq_some_of_mem {α β : Type} [DecidableEq β]
    {l : List (α × β)} (hnd : (l.map Prod.snd).Nodup) {a : α} {b : β} (hm : (a, b) ∈ l) :
    revLookup l b = some a := by
  induction l with
  | nil => cases hm
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    obtain ⟨hy_nin, hndR⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hm with h_eq | hrest
    · cases h_eq; simp [revLookup]
    · have hne : y ≠ b := fun h => hy_nin (h ▸ List.mem_map.mpr ⟨(a, b), hrest, rfl⟩)
      dsimp only [revLookup]
      simp only [hne, ↓reduceIte]
      exact ih hndR hrest

private structure EolSt (n : Nat) where
  edges : List (Fin (n + 1) × Fin (n + 1))
  iso : List (Fin (n + 1))
  fst_nodup : (edges.map Prod.fst).Nodup
  snd_nodup : (edges.map Prod.snd).Nodup
  no_zero_in : ∀ e ∈ edges, e.2 ≠ 0
  no_self : ∀ e ∈ edges, e.1 ≠ e.2
  no_orphan : ∀ e ∈ edges, e.1 = 0 ∨ e.1 ∈ edges.map Prod.snd
  zero_not_iso : (0 : Fin (n + 1)) ∉ iso
  iso_nodup : iso.Nodup
  disj_iso : ∀ v ∈ iso, v ∉ edges.map Prod.fst ∧ v ∉ edges.map Prod.snd

private def eolAnswer {n : Nat} (st : EolSt n) : Bool × Fin (n + 1) → Option (Fin (n + 1))
  | (false, q) => st.edges.lookup q
  | (true, q) => revLookup st.edges q

private def eolQueryAns {n : Nat} (st : EolSt n) (q : Bool × Fin (n + 1)) : Option (Option (Fin (n + 1))) :=
  if q.2 ∈ st.iso then some none
  else if q.1 = false then
    match st.edges.lookup q.2 with
    | some v => some (some v)
    | none => none
  else
    match revLookup st.edges q.2 with
    | some u => some (some u)
    | none => if q.2 = 0 then some none else none

private theorem eolQueryAns_false {n : Nat} (st : EolSt n) (q : Fin (n + 1)) :
    eolQueryAns st (false, q) =
      if q ∈ st.iso then some none
      else match st.edges.lookup q with | some v => some (some v) | none => none := rfl

private theorem eolQueryAns_true {n : Nat} (st : EolSt n) (q : Fin (n + 1)) :
    eolQueryAns st (true, q) =
      if q ∈ st.iso then some none
      else match revLookup st.edges q with
        | some u => some (some u)
        | none => if q = 0 then some none else none := rfl

private theorem list_filter_pos_neg_length {α : Type} [DecidableEq α]
    (xs ys : List α) :
    (xs.filter fun a => decide (a ∈ ys)).length +
      (xs.filter fun a => decide (a ∉ ys)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    by_cases ha : a ∈ ys
    · have h1 : (a :: rest).filter (fun z => decide (z ∈ ys)) =
          a :: rest.filter (fun z => decide (z ∈ ys)) := by simp [ha]
      have h2 : (a :: rest).filter (fun z => decide (z ∉ ys)) =
          rest.filter (fun z => decide (z ∉ ys)) := by simp [ha]
      rw [h1, h2]
      simp only [List.length_cons]
      omega
    · have h1 : (a :: rest).filter (fun z => decide (z ∈ ys)) =
          rest.filter (fun z => decide (z ∈ ys)) := by simp [ha]
      have h2 : (a :: rest).filter (fun z => decide (z ∉ ys)) =
          a :: rest.filter (fun z => decide (z ∉ ys)) := by simp [ha]
      rw [h1, h2]
      simp only [List.length_cons]
      omega

private theorem nodup_diff_length_eq {α : Type} [DecidableEq α]
    (xs ys : List α) (hxs : xs.Nodup) (hys : ys.Nodup) (hlen : xs.length = ys.length) :
    (xs.filter fun a => decide (a ∉ ys)).length = (ys.filter fun b => decide (b ∉ xs)).length := by
  let fx := xs.filter fun a => decide (a ∈ ys)
  let fy := ys.filter fun b => decide (b ∈ xs)
  have hfx_nd : fx.Nodup := hxs.filter _
  have hfy_nd : fy.Nodup := hys.filter _
  have hle1 : fx.length ≤ fy.length := by
    refine nodup_length_le_of_subset fx fy hfx_nd fun z hz => ?_
    obtain ⟨hzx, hzy⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨of_decide_eq_true hzy, decide_eq_true hzx⟩
  have hle2 : fy.length ≤ fx.length := by
    refine nodup_length_le_of_subset fy fx hfy_nd fun z hz => ?_
    obtain ⟨hzy, hzx⟩ := List.mem_filter.mp hz
    exact List.mem_filter.mpr ⟨of_decide_eq_true hzx, decide_eq_true hzy⟩
  have heq_f : fx.length = fy.length := Nat.le_antisymm hle1 hle2
  have hpart_x : fx.length + (xs.filter fun a => decide (a ∉ ys)).length = xs.length :=
    list_filter_pos_neg_length xs ys
  have hpart_y : fy.length + (ys.filter fun b => decide (b ∉ xs)).length = ys.length :=
    list_filter_pos_neg_length ys xs
  omega

private theorem list_length_filter_erase_one {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) {x₀ : α} (hx : x₀ ∈ xs) :
    (xs.filter fun a => decide (a ≠ x₀)).length + 1 = xs.length := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    obtain ⟨ha_nin, hndR⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hx with rfl | hrest
    · have hfilt : rest.filter (fun z => decide (z ≠ x₀)) = rest :=
        List.filter_eq_self.mpr fun z hz => decide_eq_true fun h => ha_nin (h ▸ hz)
      rw [List.filter_cons_of_neg (by simp), hfilt, List.length_cons]
    · have hne : a ≠ x₀ := fun h => ha_nin (h ▸ hrest)
      rw [List.filter_cons_of_pos (by simp [hne]), List.length_cons, List.length_cons]
      have := ih hndR hrest
      omega

private noncomputable def eolRepair (n _qd : Nat) (st : EolSt n)
    (τ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))) : EolSt n :=
  let iso' := st.iso.filter fun v => decide ((false, v) ∈ τ.map Prod.fst ∨ (true, v) ∈ τ.map Prod.fst)
  let keep := st.edges.filter fun e => decide (((false, e.1), some e.2) ∈ τ ∨ ((true, e.2), some e.1) ∈ τ)
  let ends := (keep.map Prod.snd).filter fun b => decide (b ∉ keep.map Prod.fst)
  let startsAll := (keep.map Prod.fst).filter fun a => decide (a ∉ keep.map Prod.snd)
  let closing :=
    if _h0 : (0 : Fin (n + 1)) ∈ keep.map Prod.fst then
      match ends with
      | [] => []
      | _ :: endsTail => endsTail.zip (startsAll.filter fun a => decide (a ≠ 0))
    else
      ends.zip startsAll
  let edges' := closing ++ keep
  have hkeep_sub : keep ⊆ st.edges := fun e he => (List.mem_filter.mp he).1
  have hkeep_sublist : keep.Sublist st.edges := List.filter_sublist
  have hkeep_fst_nd : (keep.map Prod.fst).Nodup :=
    (hkeep_sublist.map Prod.fst).nodup st.fst_nodup
  have hkeep_snd_nd : (keep.map Prod.snd).Nodup :=
    (hkeep_sublist.map Prod.snd).nodup st.snd_nodup
  have hends_nd : ends.Nodup := hkeep_snd_nd.filter _
  have hstartsAll_nd : startsAll.Nodup := hkeep_fst_nd.filter _
  have hlen_diff : startsAll.length = ends.length := by
    have hlen_fs : (keep.map Prod.fst).length = (keep.map Prod.snd).length := by simp
    exact nodup_diff_length_eq _ _ hkeep_fst_nd hkeep_snd_nd hlen_fs
  have hclosing_mem : ∀ p ∈ closing, p.1 ∈ ends ∧ p.2 ∈ startsAll ∧ p.2 ≠ 0 := by
    intro p hp
    dsimp only [closing] at hp
    split_ifs at hp with h0
    · cases he : ends with
      | nil => rw [he] at hp; cases hp
      | cons b0 bs =>
        rw [he] at hp
        have hmem := List.of_mem_zip hp
        obtain ⟨h2a, h2b⟩ := List.mem_filter.mp hmem.2
        exact ⟨List.mem_cons_of_mem _ hmem.1, h2a, of_decide_eq_true h2b⟩
    · have hmem := List.of_mem_zip hp
      have h2ne : p.2 ≠ 0 := fun hz => by
        obtain ⟨h2k, _⟩ := List.mem_filter.mp hmem.2
        exact h0 (hz ▸ h2k)
      exact ⟨hmem.1, hmem.2, h2ne⟩
  have hends_sub : ∀ b ∈ ends, b ∈ keep.map Prod.snd ∧ b ∉ keep.map Prod.fst := fun b hb =>
    ⟨(List.mem_filter.mp hb).1, of_decide_eq_true (List.mem_filter.mp hb).2⟩
  have hstarts_sub : ∀ a ∈ startsAll, a ∈ keep.map Prod.fst ∧ a ∉ keep.map Prod.snd := fun a ha =>
    ⟨(List.mem_filter.mp ha).1, of_decide_eq_true (List.mem_filter.mp ha).2⟩
  have hcl_fst_nd : (closing.map Prod.fst).Nodup := by
    dsimp only [closing]
    split_ifs with h0
    · cases he : ends with
      | nil => simp
      | cons b0 bs =>
        have hbs_nd : bs.Nodup := by
          have := hends_nd; rw [he] at this; exact (List.nodup_cons.mp this).2
        have hst0_len : (startsAll.filter fun a => decide (a ≠ 0)).length + 1 = ends.length := by
          refine list_length_filter_erase_one startsAll hstartsAll_nd ?_ |>.trans hlen_diff
          exact List.mem_filter.mpr ⟨h0, decide_eq_true fun h =>
            by obtain ⟨e, hek, he2⟩ := List.mem_map.mp h; exact st.no_zero_in e (hkeep_sub hek) he2⟩
        have hbs_len : bs.length = (startsAll.filter fun a => decide (a ≠ 0)).length := by
          rw [he, List.length_cons] at hst0_len; omega
        rw [List.map_fst_zip (by omega)]
        exact hbs_nd
    · rw [List.map_fst_zip (by omega)]
      exact hends_nd
  have hcl_snd_nd : (closing.map Prod.snd).Nodup := by
    dsimp only [closing]
    split_ifs with h0
    · cases he : ends with
      | nil => simp
      | cons b0 bs =>
        have hst0_nd : (startsAll.filter fun a => decide (a ≠ 0)).Nodup := hstartsAll_nd.filter _
        have hst0_len : (startsAll.filter fun a => decide (a ≠ 0)).length + 1 = ends.length := by
          refine list_length_filter_erase_one startsAll hstartsAll_nd ?_ |>.trans hlen_diff
          exact List.mem_filter.mpr ⟨h0, decide_eq_true fun h =>
            by obtain ⟨e, hek, he2⟩ := List.mem_map.mp h; exact st.no_zero_in e (hkeep_sub hek) he2⟩
        have hbs_len : bs.length = (startsAll.filter fun a => decide (a ≠ 0)).length := by
          rw [he, List.length_cons] at hst0_len; omega
        rw [List.map_snd_zip (by omega)]
        exact hst0_nd
    · rw [List.map_snd_zip (by omega)]
      exact hstartsAll_nd
  have hcl_len : ∀ a ∈ startsAll, a ≠ 0 → a ∈ closing.map Prod.snd := by
    intro a ha ha0
    dsimp only [closing]
    split_ifs with h0
    · cases he : ends with
      | nil =>
        exfalso
        have hlen1 : ends.length = 0 := by rw [he, List.length_nil]
        have ha_mem : (0 : Fin (n + 1)) ∈ startsAll := List.mem_filter.mpr
          ⟨h0, decide_eq_true fun h => by
            obtain ⟨e, hek, he2⟩ := List.mem_map.mp h; exact st.no_zero_in e (hkeep_sub hek) he2⟩
        have hpos := List.length_pos_of_mem ha_mem
        omega
      | cons b0 bs =>
        have hst0_len : (startsAll.filter fun x => decide (x ≠ 0)).length + 1 = ends.length := by
          refine list_length_filter_erase_one startsAll hstartsAll_nd ?_ |>.trans hlen_diff
          exact List.mem_filter.mpr ⟨h0, decide_eq_true fun h =>
            by obtain ⟨e, hek, he2⟩ := List.mem_map.mp h; exact st.no_zero_in e (hkeep_sub hek) he2⟩
        have hbs_len : bs.length = (startsAll.filter fun x => decide (x ≠ 0)).length := by
          rw [he, List.length_cons] at hst0_len; omega
        rw [List.map_snd_zip (by omega)]
        exact List.mem_filter.mpr ⟨ha, decide_eq_true ha0⟩
    · rw [List.map_snd_zip (by omega)]
      exact ha
  { edges := edges'
    iso := iso'
    fst_nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hcl_fst_nd, hkeep_fst_nd, fun x hx1 y hy2 => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx1
      have hne : p.1 ≠ y := fun heq => (hends_sub p.1 (hclosing_mem p hp).1).2 (heq ▸ hy2)
      exact hne
    snd_nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hcl_snd_nd, hkeep_snd_nd, fun x hx1 y hy2 => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx1
      have hne : p.2 ≠ y := fun heq => (hstarts_sub p.2 (hclosing_mem p hp).2.1).2 (heq ▸ hy2)
      exact hne
    no_zero_in := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact (hclosing_mem e h1).2.2
      · exact st.no_zero_in e (hkeep_sub h2)
    no_self := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · have h1m := (hends_sub e.1 (hclosing_mem e h1).1).2
        have h2m := (hstarts_sub e.2 (hclosing_mem e h1).2.1).1
        exact fun h => h1m (h ▸ h2m)
      · exact st.no_self e (hkeep_sub h2)
    no_orphan := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · right
        exact List.mem_map.mpr (by
          obtain ⟨e', he', hfe⟩ := List.mem_map.mp (hends_sub e.1 (hclosing_mem e h1).1).1
          exact ⟨e', List.mem_append_right _ he', hfe⟩)
      · by_cases he10 : e.1 = 0
        · exact Or.inl he10
        · right
          by_cases he1s : e.1 ∈ keep.map Prod.snd
          · obtain ⟨e', he', hfe⟩ := List.mem_map.mp he1s
            exact List.mem_map.mpr ⟨e', List.mem_append_right _ he', hfe⟩
          · have ha : e.1 ∈ startsAll := List.mem_filter.mpr
              ⟨List.mem_map.mpr ⟨e, h2, rfl⟩, decide_eq_true he1s⟩
            obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (hcl_len e.1 ha he10)
            exact List.mem_map.mpr ⟨p, List.mem_append_left _ hp, hpe⟩
    zero_not_iso := fun h => st.zero_not_iso (List.mem_filter.mp h).1
    iso_nodup := st.iso_nodup.filter _
    disj_iso := fun v hv => by
      have hv_st := (List.mem_filter.mp hv).1
      obtain ⟨hfst, hsnd⟩ := st.disj_iso v hv_st
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        rcases List.mem_append.mp he with h1 | h2
        · have he1 := (hends_sub e.1 (hclosing_mem e h1).1).1
          obtain ⟨e', he', hfe⟩ := List.mem_map.mp he1
          exact hsnd (List.mem_map.mpr ⟨e', hkeep_sub he', hfe⟩)
        · exact hfst (List.mem_map.mpr ⟨e, hkeep_sub h2, rfl⟩)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        rcases List.mem_append.mp he with h1 | h2
        · have he2 := (hstarts_sub e.2 (hclosing_mem e h1).2.1).1
          obtain ⟨e', he', hfe⟩ := List.mem_map.mp he2
          exact hfst (List.mem_map.mpr ⟨e', hkeep_sub he', hfe⟩)
        · exact hsnd (List.mem_map.mpr ⟨e, hkeep_sub h2, rfl⟩) }

private theorem eolRepair_size_le (n qd : Nat) (st : EolSt n)
    (τ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1))))
    (_hndτ : NodupKeys τ) (hlenτ : τ.length ≤ qd)
    (_hcon : ∀ p ∈ τ, eolQueryAns st p.1 = some p.2) :
    1 + (eolRepair n qd st τ).iso.length + (eolRepair n qd st τ).edges.length ≤ 3 * qd + 1 := by
  let iso' := st.iso.filter fun v => decide ((false, v) ∈ τ.map Prod.fst ∨ (true, v) ∈ τ.map Prod.fst)
  let keep := st.edges.filter fun e => decide (((false, e.1), some e.2) ∈ τ ∨ ((true, e.2), some e.1) ∈ τ)
  let ends := (keep.map Prod.snd).filter fun b => decide (b ∉ keep.map Prod.fst)
  let startsAll := (keep.map Prod.fst).filter fun a => decide (a ∉ keep.map Prod.snd)
  have hiso'_len : iso'.length ≤ qd := by
    have hnd_i : iso'.Nodup := st.iso_nodup.filter _
    let qs := τ.map (fun p => p.1.2)
    have hsub_i : iso' ⊆ qs := fun v hv => by
      obtain ⟨_, hdec⟩ := List.mem_filter.mp hv
      rcases of_decide_eq_true hdec with h | h <;>
        obtain ⟨p, hp, hpf⟩ := List.mem_map.mp h
      · exact List.mem_map.mpr ⟨p, hp, congrArg Prod.snd hpf⟩
      · exact List.mem_map.mpr ⟨p, hp, congrArg Prod.snd hpf⟩
    have hle := nodup_length_le_of_subset iso' qs hnd_i hsub_i
    rw [List.length_map] at hle
    exact le_trans hle hlenτ
  have hkeep_len : keep.length ≤ qd := by
    have hkeep_sub : keep ⊆ st.edges := fun e he => (List.mem_filter.mp he).1
    have hkeep_sublist : keep.Sublist st.edges := List.filter_sublist
    have hkeep_fst_nd : (keep.map Prod.fst).Nodup := (hkeep_sublist.map Prod.fst).nodup st.fst_nodup
    have hkeep_nd : keep.Nodup := hkeep_fst_nd.of_map Prod.fst
    let es := τ.filterMap fun p => match p with
      | ((false, u), some v) => some (u, v)
      | ((true, v), some u) => some (u, v)
      | _ => none
    have hsub_k : keep ⊆ es := fun e he => by
      obtain ⟨_, hdec⟩ := List.mem_filter.mp he
      rcases of_decide_eq_true hdec with h | h
      · exact List.mem_filterMap.mpr ⟨((false, e.1), some e.2), h, rfl⟩
      · exact List.mem_filterMap.mpr ⟨((true, e.2), some e.1), h, rfl⟩
    have hes_len : es.length ≤ τ.length := List.length_filterMap_le _ _
    have hle := nodup_length_le_of_subset keep es hkeep_nd hsub_k
    omega
  have hcl_len : (eolRepair n qd st τ).edges.length ≤ keep.length + keep.length := by
    dsimp only [eolRepair]
    rw [List.length_append]
    refine Nat.add_le_add_right ?_ keep.length
    change ((if _h0 : (0 : Fin (n + 1)) ∈ keep.map Prod.fst then
        match ends with
        | [] => []
        | _ :: endsTail => endsTail.zip (startsAll.filter fun a => decide (a ≠ 0))
        else ends.zip startsAll) :
        List (Fin (n + 1) × Fin (n + 1))).length ≤ keep.length
    split_ifs with h0
    · cases he : ends with
      | nil => simp
      | cons b0 bs =>
        rw [List.length_zip]
        have hle1 : bs.length ≤ ends.length := by rw [he, List.length_cons]; omega
        have hle2 : ends.length ≤ (keep.map Prod.snd).length := List.length_filter_le _ _
        rw [List.length_map] at hle2
        have hmin := Nat.min_le_left bs.length (startsAll.filter fun a => decide (a ≠ 0)).length
        omega
    · rw [List.length_zip]
      have hle2 : ends.length ≤ (keep.map Prod.snd).length := List.length_filter_le _ _
      rw [List.length_map] at hle2
      exact le_trans (Nat.min_le_left _ _) hle2
  change 1 + iso'.length + (eolRepair n qd st τ).edges.length ≤ 3 * qd + 1
  omega

private theorem eolRepair_consistent (n qd : Nat) (st : EolSt n)
    (τ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1))))
    (hcon : ∀ p ∈ τ, eolQueryAns st p.1 = some p.2) :
    ∀ p ∈ τ, eolQueryAns (eolRepair n qd st τ) p.1 = some p.2 := by
  intro ⟨⟨dir, q⟩, ans⟩ hp
  have hst := hcon _ hp
  cases dir
  · rw [eolQueryAns_false] at hst ⊢
    cases ans with
    | none =>
      by_cases hq_iso : q ∈ st.iso
      · have hq_iso' : q ∈ (eolRepair n qd st τ).iso :=
          List.mem_filter.mpr ⟨hq_iso, decide_eq_true (Or.inl (List.mem_map.mpr ⟨_, hp, rfl⟩))⟩
        simp only [hq_iso', ↓reduceIte]
      · simp only [hq_iso, ↓reduceIte] at hst
        cases hlu : st.edges.lookup q <;> rw [hlu] at hst <;> cases hst
    | some v =>
      by_cases hq_iso : q ∈ st.iso
      · simp only [hq_iso, ↓reduceIte] at hst; cases hst
      · simp only [hq_iso, ↓reduceIte] at hst
        cases hlu : st.edges.lookup q with
        | none => rw [hlu] at hst; cases hst
        | some w =>
          rw [hlu] at hst
          injection hst with hw'
          have hwv : w = v := Option.some.inj hw'
          subst hwv
          have he_mem : (q, w) ∈ st.edges := mem_of_lookup_some_adv hlu
          have hq_niso' : q ∉ (eolRepair n qd st τ).iso := fun h => hq_iso (List.mem_filter.mp h).1
          simp only [hq_niso', ↓reduceIte]
          have he_mem' : (q, w) ∈ (eolRepair n qd st τ).edges :=
            List.mem_append_right _ (List.mem_filter.mpr ⟨he_mem, decide_eq_true (Or.inl hp)⟩)
          rw [lookup_eq_some_of_mem_adv (eolRepair n qd st τ).fst_nodup he_mem']
  · rw [eolQueryAns_true] at hst ⊢
    cases ans with
    | none =>
      by_cases hq_iso : q ∈ st.iso
      · have hq_iso' : q ∈ (eolRepair n qd st τ).iso :=
          List.mem_filter.mpr ⟨hq_iso, decide_eq_true (Or.inr (List.mem_map.mpr ⟨_, hp, rfl⟩))⟩
        simp only [hq_iso', ↓reduceIte]
      · simp only [hq_iso, ↓reduceIte] at hst
        cases hlu : revLookup st.edges q with
        | some u => rw [hlu] at hst; cases hst
        | none =>
          rw [hlu] at hst
          by_cases hq0 : q = 0
          · subst hq0
            simp only [(eolRepair n qd st τ).zero_not_iso, ↓reduceIte]
            have hnone' : revLookup (eolRepair n qd st τ).edges 0 = none := by
              by_contra hne
              obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
              exact (eolRepair n qd st τ).no_zero_in (u, 0) (mem_of_revLookup_some hu) rfl
            simp [hnone']
          · simp [hq0] at hst
    | some u =>
      by_cases hq_iso : q ∈ st.iso
      · simp only [hq_iso, ↓reduceIte] at hst; cases hst
      · simp only [hq_iso, ↓reduceIte] at hst
        cases hlu : revLookup st.edges q with
        | none => rw [hlu] at hst; by_cases hq0 : q = 0 <;> simp [hq0] at hst
        | some w =>
          rw [hlu] at hst
          injection hst with hw'
          have hwu : w = u := Option.some.inj hw'
          subst hwu
          have he_mem : (w, q) ∈ st.edges := mem_of_revLookup_some hlu
          have hq_niso' : q ∉ (eolRepair n qd st τ).iso := fun h => hq_iso (List.mem_filter.mp h).1
          simp only [hq_niso', ↓reduceIte]
          have he_mem' : (w, q) ∈ (eolRepair n qd st τ).edges :=
            List.mem_append_right _ (List.mem_filter.mpr ⟨he_mem, decide_eq_true (Or.inr hp)⟩)
          rw [revLookup_eq_some_of_mem (eolRepair n qd st τ).snd_nodup he_mem']

private theorem lookup_none_of_not_mem_adv {α β : Type} [DecidableEq α]
    {a : α} : ∀ {l : List (α × β)}, a ∉ l.map Prod.fst → l.lookup a = none
  | [], _ => rfl
  | (k, v) :: rest, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    dsimp only [List.lookup]
    rw [beq_false_of_ne h.1]
    exact lookup_none_of_not_mem_adv h.2

private theorem revLookup_none_of_not_mem {α β : Type} [DecidableEq β]
    {b : β} : ∀ {l : List (α × β)}, b ∉ l.map Prod.snd → revLookup l b = none
  | [], _ => rfl
  | (x, y) :: rest, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    dsimp only [revLookup]
    simp only [Ne.symm h.1, ↓reduceIte]
    exact revLookup_none_of_not_mem h.2

private noncomputable def eolAddEdge {n : Nat} (st : EolSt n) (q : Fin (n + 1))
    (hq_iso : q ∉ st.iso) (hq_not_fst : q ∉ st.edges.map Prod.fst)
    (hq_or : q = 0 ∨ q ∈ st.edges.map Prod.snd)
    (hsz : (0 :: st.iso ++ st.edges.map Prod.snd).length < n + 1) :
    EolSt n × Fin (n + 1) :=
  let v := freshFinAvoid (0 :: st.iso ++ st.edges.map Prod.snd) hsz
  have hv_not : v ∉ 0 :: st.iso ++ st.edges.map Prod.snd := freshFinAvoid_not_mem _ _
  have hv0 : v ≠ 0 := fun h => hv_not (h ▸ List.mem_cons_self)
  have hv_iso : v ∉ st.iso := fun h => hv_not (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hv_snd : v ∉ st.edges.map Prod.snd :=
    fun h => hv_not (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  let st' : EolSt n :=
    { edges := (q, v) :: st.edges
      iso := st.iso
      fst_nodup := List.nodup_cons.mpr ⟨hq_not_fst, st.fst_nodup⟩
      snd_nodup := List.nodup_cons.mpr ⟨hv_snd, st.snd_nodup⟩
      no_zero_in := fun e he => by
        rcases List.mem_cons.mp he with rfl | hr
        · exact hv0
        · exact st.no_zero_in e hr
      no_self := fun e he => by
        rcases List.mem_cons.mp he with rfl | hr
        · intro hqv
          dsimp only at hqv
          rcases hq_or with rfl | hqs
          · exact hv0 hqv.symm
          · rw [hqv] at hqs; exact hv_snd hqs
        · exact st.no_self e hr
      no_orphan := fun e he => by
        rcases List.mem_cons.mp he with rfl | hr
        · rcases hq_or with h0 | hs
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_of_mem _ hs)
        · rcases st.no_orphan e hr with h0 | hs
          · exact Or.inl h0
          · exact Or.inr (List.mem_cons_of_mem _ hs)
      zero_not_iso := st.zero_not_iso
      iso_nodup := st.iso_nodup
      disj_iso := fun w hw => by
        obtain ⟨hf, hs⟩ := st.disj_iso w hw
        have hne_vq : w ≠ v := fun h => hv_iso (h ▸ hw)
        have hne_q : w ≠ q := fun h => hq_iso (h ▸ hw)
        exact ⟨by simp [hne_q, hf], by simp [hne_vq, hs]⟩ }
  (st', v)

private def eolAddIso {n : Nat} (st : EolSt n) (q : Fin (n + 1))
    (hq_iso : q ∉ st.iso) (hq0 : q ≠ 0) (hq_snd : q ∉ st.edges.map Prod.snd) :
    EolSt n :=
  have hq_fst : q ∉ st.edges.map Prod.fst := fun h => by
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp h
    rcases st.no_orphan e he with hz | hs
    · exact hq0 (hfe.symm.trans hz)
    · exact hq_snd (hfe ▸ hs)
  { edges := st.edges
    iso := q :: st.iso
    fst_nodup := st.fst_nodup
    snd_nodup := st.snd_nodup
    no_zero_in := st.no_zero_in
    no_self := st.no_self
    no_orphan := st.no_orphan
    zero_not_iso := by simp [hq0.symm, st.zero_not_iso]
    iso_nodup := List.nodup_cons.mpr ⟨hq_iso, st.iso_nodup⟩
    disj_iso := fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact ⟨hq_fst, hq_snd⟩
      · exact st.disj_iso w hwr }

private theorem eolAddEdge_spec {n : Nat} (st : EolSt n) (x : Fin (n + 1))
    (hx_iso : x ∉ st.iso) (hx_fst : x ∉ st.edges.map Prod.fst)
    (hx_or : x = 0 ∨ x ∈ st.edges.map Prod.snd)
    (hsz : (0 :: st.iso ++ st.edges.map Prod.snd).length < n + 1) :
    let r := eolAddEdge st x hx_iso hx_fst hx_or hsz
    1 + r.1.iso.length + r.1.edges.length = 1 + st.iso.length + st.edges.length + 1 ∧
    (∀ q' a', eolQueryAns st q' = some a' → eolQueryAns r.1 q' = some a') ∧
    eolQueryAns r.1 (false, x) = some (some r.2) := by
  let r := eolAddEdge st x hx_iso hx_fst hx_or hsz
  have hlen : 1 + r.1.iso.length + r.1.edges.length = 1 + st.iso.length + st.edges.length + 1 := by
    dsimp only [r, eolAddEdge]; simp only [List.length_cons]; omega
  have hv_not : r.2 ∉ 0 :: st.iso ++ st.edges.map Prod.snd :=
    freshFinAvoid_not_mem (0 :: st.iso ++ st.edges.map Prod.snd) hsz
  have hv0 : r.2 ≠ 0 := fun h => hv_not (h ▸ List.mem_cons_self)
  have hv_snd : r.2 ∉ st.edges.map Prod.snd :=
    fun h => hv_not (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hmono : ∀ q' a', eolQueryAns st q' = some a' → eolQueryAns r.1 q' = some a' := by
    intro ⟨dir, q'⟩ a' hq'
    have hiso_eq : r.1.iso = st.iso := rfl
    have hedges_eq : r.1.edges = (x, r.2) :: st.edges := rfl
    cases dir
    · rw [eolQueryAns_false] at hq' ⊢
      rw [hiso_eq]
      by_cases hq'_iso : q' ∈ st.iso
      · simp only [hq'_iso, ↓reduceIte] at hq' ⊢; exact hq'
      · simp only [hq'_iso, ↓reduceIte] at hq' ⊢
        rw [hedges_eq]
        cases hlu' : st.edges.lookup q' with
        | none => rw [hlu'] at hq'; cases hq'
        | some w =>
          rw [hlu'] at hq'
          have hmem : (q', w) ∈ st.edges := mem_of_lookup_some_adv hlu'
          have hne_qx : q' ≠ x := fun h => hx_fst (List.mem_map.mpr ⟨(q', w), hmem, h⟩)
          have hlu_r : ((x, r.2) :: st.edges).lookup q' = some w := by
            change (match (q' == x) with | true => some r.2 | false => st.edges.lookup q') = some w
            rw [beq_false_of_ne hne_qx, hlu']
          rw [hlu_r]; exact hq'
    · rw [eolQueryAns_true] at hq' ⊢
      rw [hiso_eq]
      by_cases hq'_iso : q' ∈ st.iso
      · simp only [hq'_iso, ↓reduceIte] at hq' ⊢; exact hq'
      · simp only [hq'_iso, ↓reduceIte] at hq' ⊢
        rw [hedges_eq]
        cases hlu' : revLookup st.edges q' with
        | none =>
          rw [hlu'] at hq'
          by_cases hq0 : q' = 0
          · subst hq0
            have ha' : none = a' := by
              simpa using hq'
            have hrev0 : revLookup ((x, r.2) :: st.edges) 0 = none := by
              dsimp only [revLookup]; simp only [hv0, ↓reduceIte, hlu']
            rw [hrev0, ← ha']
            simp
          · simp [hq0] at hq'
        | some u =>
          rw [hlu'] at hq'
          have hmem : (u, q') ∈ st.edges := mem_of_revLookup_some hlu'
          have hne_qv : r.2 ≠ q' := fun h => hv_snd (List.mem_map.mpr ⟨(u, q'), hmem, h.symm⟩)
          have hrev_r : revLookup ((x, r.2) :: st.edges) q' = some u := by
            dsimp only [revLookup]; simp only [hne_qv, ↓reduceIte, hlu']
          rw [hrev_r]; exact hq'
  have hself : eolQueryAns r.1 (false, x) = some (some r.2) := by
    dsimp only [eolQueryAns]
    have hiso_eq : r.1.iso = st.iso := rfl
    have hedges_eq : r.1.edges = (x, r.2) :: st.edges := rfl
    rw [hiso_eq, hedges_eq]
    simp [hx_iso, List.lookup]
  exact ⟨hlen, hmono, hself⟩

private theorem eolAddIso_spec {n : Nat} (st : EolSt n) (x : Fin (n + 1))
    (hx_iso : x ∉ st.iso) (hx0 : x ≠ 0) (hx_snd : x ∉ st.edges.map Prod.snd) (dir : Bool) :
    let st' := eolAddIso st x hx_iso hx0 hx_snd
    1 + st'.iso.length + st'.edges.length = 1 + st.iso.length + st.edges.length + 1 ∧
    (∀ q' a', eolQueryAns st q' = some a' → eolQueryAns st' q' = some a') ∧
    eolQueryAns st' (dir, x) = some none := by
  let st' := eolAddIso st x hx_iso hx0 hx_snd
  have hlen : 1 + st'.iso.length + st'.edges.length = 1 + st.iso.length + st.edges.length + 1 := by
    dsimp only [st', eolAddIso]; simp only [List.length_cons]; omega
  have hmono : ∀ q' a', eolQueryAns st q' = some a' → eolQueryAns st' q' = some a' := by
    intro ⟨d', q'⟩ a' hq'
    have hiso_eq : st'.iso = x :: st.iso := rfl
    have hedges_eq : st'.edges = st.edges := rfl
    by_cases hq'_iso : q' ∈ st.iso
    · cases d'
      · rw [eolQueryAns_false] at hq' ⊢
        simp only [hq'_iso, ↓reduceIte] at hq'
        rw [hiso_eq]
        simp only [List.mem_cons_of_mem _ hq'_iso, ↓reduceIte]
        exact hq'
      · rw [eolQueryAns_true] at hq' ⊢
        simp only [hq'_iso, ↓reduceIte] at hq'
        rw [hiso_eq]
        simp only [List.mem_cons_of_mem _ hq'_iso, ↓reduceIte]
        exact hq'
    · by_cases hqx : q' = x
      · subst hqx
        cases d'
        · rw [eolQueryAns_false] at hq'
          simp only [hq'_iso, ↓reduceIte] at hq'
          cases hlu' : st.edges.lookup q' with
          | none => rw [hlu'] at hq'; cases hq'
          | some w =>
            exfalso
            have hmem : (q', w) ∈ st.edges := mem_of_lookup_some_adv hlu'
            rcases st.no_orphan (q', w) hmem with hz | hs
            · exact hx0 hz
            · exact hx_snd hs
        · rw [eolQueryAns_true] at hq'
          simp only [hq'_iso, ↓reduceIte] at hq'
          cases hlu' : revLookup st.edges q' with
          | some u =>
            exfalso; exact hx_snd (List.mem_map.mpr ⟨(u, q'), mem_of_revLookup_some hlu', rfl⟩)
          | none => rw [hlu'] at hq'; simp [hx0] at hq'
      · have hq'_niso : q' ∉ st'.iso := by rw [hiso_eq]; simp [hqx, hq'_iso]
        cases d'
        · rw [eolQueryAns_false] at hq' ⊢
          simp only [hq'_iso, ↓reduceIte] at hq'
          simp only [hq'_niso, ↓reduceIte, hedges_eq]
          exact hq'
        · rw [eolQueryAns_true] at hq' ⊢
          simp only [hq'_iso, ↓reduceIte] at hq'
          simp only [hq'_niso, ↓reduceIte, hedges_eq]
          exact hq'
  have hself : eolQueryAns st' (dir, x) = some none := by
    dsimp only [eolQueryAns]
    have hiso_eq : st'.iso = x :: st.iso := rfl
    simp only [hiso_eq, List.mem_cons_self, ↓reduceIte]
  exact ⟨hlen, hmono, hself⟩

private noncomputable def eolStep {n : Nat}
    (st : EolSt n) : Bool × Fin (n + 1) → EolSt n × Option (Fin (n + 1))
  | (false, q) =>
    if hi : q ∈ st.iso then (st, none)
    else
      if hlu : st.edges.lookup q = none then
        if hq_or : q = 0 ∨ q ∈ st.edges.map Prod.snd then
          if hsz : (0 :: st.iso ++ st.edges.map Prod.snd).length < n + 1 then
            let res := eolAddEdge st q hi (nodupKeys_of_lookup_none_adv hlu) hq_or hsz
            (res.1, some res.2)
          else (st, none)
        else
          have hq0 : q ≠ 0 := fun h => hq_or (Or.inl h)
          have hq_snd : q ∉ st.edges.map Prod.snd := fun h => hq_or (Or.inr h)
          (eolAddIso st q hi hq0 hq_snd, none)
      else
        match st.edges.lookup q with
        | some v => (st, some v)
        | none => (st, none)
  | (true, q) =>
    if hi : q ∈ st.iso then (st, none)
    else
      if hlu : revLookup st.edges q = none then
        if hq0 : q = 0 then (st, none)
        else (eolAddIso st q hi hq0 (revLookup_none_not_mem hlu), none)
      else
        match revLookup st.edges q with
        | some u => (st, some u)
        | none => (st, none)

private theorem eolStep_spec {n : Nat} (st : EolSt n) (q : Bool × Fin (n + 1))
    (hsz_bound : 1 + st.iso.length + st.edges.length < n + 1) :
    1 + (eolStep st q).1.iso.length + (eolStep st q).1.edges.length ≤
      1 + st.iso.length + st.edges.length + 1 ∧
    (∀ q' a', eolQueryAns st q' = some a' → eolQueryAns (eolStep st q).1 q' = some a') ∧
    eolQueryAns (eolStep st q).1 q = some (eolStep st q).2 := by
  have hlen_lt : (0 :: st.iso ++ st.edges.map Prod.snd).length < n + 1 := by
    simp only [List.length_cons, List.length_append, List.length_map]
    omega
  rcases q with ⟨dir, q⟩
  cases dir
  · by_cases hi : q ∈ st.iso
    · have hst : eolStep st (false, q) = (st, none) := by simp [eolStep, hi]
      rw [hst]
      refine ⟨by dsimp only; omega, fun _ _ h => h, ?_⟩
      simp [eolQueryAns, hi]
    · cases hlu : st.edges.lookup q with
      | some v =>
        have hst : eolStep st (false, q) = (st, some v) := by
          simp [eolStep, hi, hlu]
        rw [hst]
        refine ⟨by dsimp only; omega, fun _ _ h => h, ?_⟩
        simp [eolQueryAns, hi, hlu]
      | none =>
        by_cases hq_or : q = 0 ∨ q ∈ st.edges.map Prod.snd
        · have hst : eolStep st (false, q) =
              let res := eolAddEdge st q hi (nodupKeys_of_lookup_none_adv hlu) hq_or hlen_lt
              (res.1, some res.2) := by
            simp only [eolStep, hi, hlu, hq_or, hlen_lt, ↓reduceDIte]
          rw [hst]
          have hs := eolAddEdge_spec st q hi (nodupKeys_of_lookup_none_adv hlu) hq_or hlen_lt
          exact ⟨by dsimp only; omega, hs.2.1, hs.2.2⟩
        · have hst : eolStep st (false, q) =
              (eolAddIso st q hi (fun h => hq_or (Or.inl h)) (fun h => hq_or (Or.inr h)), none) := by
            simp only [eolStep, hi, hlu, hq_or, ↓reduceDIte]
          rw [hst]
          have hs := eolAddIso_spec st q hi (fun h => hq_or (Or.inl h)) (fun h => hq_or (Or.inr h)) false
          exact ⟨by dsimp only; omega, hs.2.1, hs.2.2⟩
  · by_cases hi : q ∈ st.iso
    · have hst : eolStep st (true, q) = (st, none) := by simp [eolStep, hi]
      rw [hst]
      refine ⟨by dsimp only; omega, fun _ _ h => h, ?_⟩
      simp [eolQueryAns, hi]
    · cases hlu : revLookup st.edges q with
      | some u =>
        have hst : eolStep st (true, q) = (st, some u) := by
          simp [eolStep, hi, hlu]
        rw [hst]
        refine ⟨by dsimp only; omega, fun _ _ h => h, ?_⟩
        simp [eolQueryAns, hi, hlu]
      | none =>
        by_cases hq0 : q = 0
        · subst hq0
          have hst : eolStep st (true, 0) = (st, none) := by
            simp only [eolStep, hi, hlu, ↓reduceDIte]
          rw [hst]
          refine ⟨by dsimp only; omega, fun _ _ h => h, ?_⟩
          simp [eolQueryAns, hi, hlu]
        · have hst : eolStep st (true, q) =
              (eolAddIso st q hi hq0 (revLookup_none_not_mem hlu), none) := by
            simp only [eolStep, hi, hlu, hq0, ↓reduceDIte]
          rw [hst]
          have hs := eolAddIso_spec st q hi hq0 (revLookup_none_not_mem hlu) true
          exact ⟨by dsimp only; omega, hs.2.1, hs.2.2⟩

private def eolOracleOfSt {n : Nat} (st : EolSt n) :
    Bool × Fin (n + 1) → Option (Fin (n + 1))
  | (false, u) => st.edges.lookup u
  | (true, v) => revLookup st.edges v

private theorem eolOracleOfSt_agree {n : Nat} (st : EolSt n) :
    ∀ q a, eolQueryAns st q = some a → eolOracleOfSt st q = a := by
  intro ⟨dir, q⟩ a hq
  by_cases hi : q ∈ st.iso
  · have hqa : eolQueryAns st (dir, q) = some none := by simp [eolQueryAns, hi]
    rw [hqa] at hq
    injection hq with ha
    subst ha
    obtain ⟨hf, hs⟩ := st.disj_iso q hi
    cases dir
    · exact lookup_none_of_not_mem_adv hf
    · exact revLookup_none_of_not_mem hs
  · cases dir
    · dsimp only [eolOracleOfSt]
      cases hlu : st.edges.lookup q with
      | none =>
        have hqa : eolQueryAns st (false, q) = none := by simp [eolQueryAns, hi, hlu]
        rw [hqa] at hq; cases hq
      | some v =>
        have hqa : eolQueryAns st (false, q) = some (some v) := by simp [eolQueryAns, hi, hlu]
        rw [hqa] at hq; injection hq
    · dsimp only [eolOracleOfSt]
      cases hlu : revLookup st.edges q with
      | some u =>
        have hqa : eolQueryAns st (true, q) = some (some u) := by simp [eolQueryAns, hi, hlu]
        rw [hqa] at hq; injection hq
      | none =>
        by_cases hq0 : q = 0
        · subst hq0
          have hqa : eolQueryAns st (true, 0) = some none := by simp [eolQueryAns, hi, hlu]
          rw [hqa] at hq
          injection hq
        · have hqa : eolQueryAns st (true, q) = none := by simp [eolQueryAns, hi, hlu, hq0]
          rw [hqa] at hq; cases hq

private theorem eolOracleOfSt_lineEdge_iff {n : Nat} (st : EolSt n) (u v : Fin (n + 1)) :
    lineEdge (eolOracleOfSt st) u v = true ↔ (u, v) ∈ st.edges := by
  dsimp only [lineEdge]
  rw [decide_eq_true_eq]
  dsimp only [eolOracleOfSt]
  constructor
  · rintro ⟨_, hlu, _⟩
    exact mem_of_lookup_some_adv hlu
  · intro hm
    exact ⟨st.no_self (u, v) hm,
      lookup_eq_some_of_mem_adv st.fst_nodup hm,
      revLookup_eq_some_of_mem st.snd_nodup hm⟩

private theorem eolOracleOfSt_hasOut_iff {n : Nat} (st : EolSt n) (u : Fin (n + 1)) :
    lineHasOut (eolOracleOfSt st) u = true ↔ u ∈ st.edges.map Prod.fst := by
  rw [lineHasOut_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact List.mem_map.mpr ⟨(u, v), (eolOracleOfSt_lineEdge_iff st u v).mp hv, rfl⟩
  · intro hu
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp hu
    exact ⟨e.2, (eolOracleOfSt_lineEdge_iff st u e.2).mpr (hfe ▸ he)⟩

private theorem eolOracleOfSt_hasIn_iff {n : Nat} (st : EolSt n) (v : Fin (n + 1)) :
    lineHasIn (eolOracleOfSt st) v = true ↔ v ∈ st.edges.map Prod.snd := by
  rw [lineHasIn_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact List.mem_map.mpr ⟨(u, v), (eolOracleOfSt_lineEdge_iff st u v).mp hu, rfl⟩
  · intro hv
    obtain ⟨e, he, hfe⟩ := List.mem_map.mp hv
    exact ⟨e.1, (eolOracleOfSt_lineEdge_iff st e.1 v).mpr (hfe ▸ he)⟩

private theorem eolOracleOfSt_not_sol_of_active {n : Nat} (st : EolSt n) (sol : Fin (n + 1))
    (hsol_out : sol ∈ st.edges.map Prod.fst)
    (hsol_in_if : sol ≠ 0 → sol ∈ st.edges.map Prod.snd) :
    endOfLineVerify (eolOracleOfSt st) sol = false := by
  have ho : lineHasOut (eolOracleOfSt st) sol = true :=
    (eolOracleOfSt_hasOut_iff st sol).mpr hsol_out
  by_cases h0 : sol = 0
  · subst h0
    have hi : lineHasIn (eolOracleOfSt st) 0 = false := by
      cases hin : lineHasIn (eolOracleOfSt st) 0 with
      | false => rfl
      | true =>
        have hmem := (eolOracleOfSt_hasIn_iff st 0).mp hin
        obtain ⟨e, he, hfe⟩ := List.mem_map.mp hmem
        exact False.elim (st.no_zero_in e he hfe)
    simp [endOfLineVerify, hi, ho]
  · have hi : lineHasIn (eolOracleOfSt st) sol = true :=
      (eolOracleOfSt_hasIn_iff st sol).mpr (hsol_in_if h0)
    simp [endOfLineVerify, h0, hi, ho]

private noncomputable def eolAdvSpec (n qd sd : Nat)
    (hbound : 4 * qd + sd + 2 ≤ n) :
    IterAdversarySpec (endOfLineProblem n) (3 * qd + 1) 1 qd sd where
  State := EolSt n
  ValidSt _ := True
  SizeLe st k := 1 + st.iso.length + st.edges.length ≤ k
  queryAnswer st q := eolQueryAns st q
  initSt :=
    { edges := []
      iso := []
      fst_nodup := List.nodup_nil
      snd_nodup := List.nodup_nil
      no_zero_in := fun _ h => nomatch h
      no_self := fun _ h => nomatch h
      no_orphan := fun _ h => nomatch h
      zero_not_iso := by simp
      iso_nodup := List.nodup_nil
      disj_iso := fun _ h => nomatch h }
  step := eolStep
  repair := eolRepair n qd
  init_valid := trivial
  init_size := by simp only [List.length_nil]; omega
  size_mono hle h := le_trans h hle
  step_valid _ _ _ _ := trivial
  step_size st q k _ hs hk := by
    have hs_lt : 1 + st.iso.length + st.edges.length < n + 1 := by omega
    have hsp := (eolStep_spec st q hs_lt).1
    omega
  step_mono st q q' a' _ hs hq' := by
    have hs_lt : 1 + st.iso.length + st.edges.length < n + 1 := by omega
    exact (eolStep_spec st q hs_lt).2.1 q' a' hq'
  step_self st q _ hs := by
    have hs_lt : 1 + st.iso.length + st.edges.length < n + 1 := by omega
    exact (eolStep_spec st q hs_lt).2.2
  repair_spec st τ _ _ hndτ hlenτ hcon :=
    ⟨trivial, eolRepair_size_le n qd st τ hndτ hlenτ hcon,
      eolRepair_consistent n qd st τ hcon⟩
  avoidSol st (sol : Fin (n + 1)) _ hs := by
    by_cases hneed : sol ∉ st.edges.map Prod.fst ∧ (sol = 0 ∨ sol ∈ st.edges.map Prod.snd)
    · have hsz : (0 :: st.iso ++ st.edges.map Prod.snd).length < n + 1 := by
        simp only [List.length_cons, List.length_append, List.length_map]
        omega
      have hsol_iso : sol ∉ st.iso := fun h => by
        rcases hneed.2 with rfl | hms
        · exact st.zero_not_iso h
        · exact (st.disj_iso sol h).2 hms
      let r := eolAddEdge st sol hsol_iso hneed.1 hneed.2 hsz
      have hmono := (eolAddEdge_spec st sol hsol_iso hneed.1 hneed.2 hsz).2.1
      refine ⟨eolOracleOfSt r.1, fun q a hq => eolOracleOfSt_agree r.1 q a (hmono q a hq), ?_⟩
      change ¬ endOfLineVerify (eolOracleOfSt r.1) sol = true
      have hne_false := eolOracleOfSt_not_sol_of_active r.1 sol
        (show sol ∈ ((sol, r.2) :: st.edges).map Prod.fst from List.mem_cons_self)
        (fun hne => by
          rcases hneed.2 with rfl | hms
          · exact False.elim (hne rfl)
          · change sol ∈ ((sol, r.2) :: st.edges).map Prod.snd
            exact List.mem_cons_of_mem _ hms)
      rw [hne_false]
      simp
    · refine ⟨eolOracleOfSt st, fun q a hq => eolOracleOfSt_agree st q a hq, ?_⟩
      change ¬ endOfLineVerify (eolOracleOfSt st) sol = true
      by_cases h0 : sol = 0
      · subst h0
        have hfst : (0 : Fin (n + 1)) ∈ st.edges.map Prod.fst := by
          by_contra hnf
          exact hneed ⟨hnf, Or.inl rfl⟩
        rw [eolOracleOfSt_not_sol_of_active st 0 hfst (fun h => False.elim (h rfl))]
        simp
      · by_cases hsnd : sol ∈ st.edges.map Prod.snd
        · have hfst : sol ∈ st.edges.map Prod.fst := by
            by_contra hnf
            exact hneed ⟨hnf, Or.inr hsnd⟩
          rw [eolOracleOfSt_not_sol_of_active st sol hfst (fun _ => hsnd)]
          simp
        · have hnfst : sol ∉ st.edges.map Prod.fst := fun hf => by
            obtain ⟨e, he, hfe⟩ := List.mem_map.mp hf
            rcases st.no_orphan e he with hz | hs'
            · exact h0 (hfe.symm.trans hz)
            · exact hsnd (hfe ▸ hs')
          have hi : lineHasIn (eolOracleOfSt st) sol = false := by
            cases hin : lineHasIn (eolOracleOfSt st) sol with
            | false => rfl
            | true => exact False.elim (hsnd ((eolOracleOfSt_hasIn_iff st sol).mp hin))
          have ho : lineHasOut (eolOracleOfSt st) sol = false := by
            cases hout : lineHasOut (eolOracleOfSt st) sol with
            | false => rfl
            | true => exact False.elim (hnfst ((eolOracleOfSt_hasOut_iff st sol).mp hout))
          simp only [endOfLineVerify, h0, ↓reduceIte, hi, ho]
          decide

/-- **Morioka's Theorem (`EndOfLine ∉ PLS`, Arbitrary `M`):**
Every decision-tree reduction `QueryReduces qd sd (endOfLineProblem n) (iterProblem M)` obeys
`4 * qd + sd + 2 ≤ n → False`, i.e., `n < 4 * qd + sd + 2`. -/
theorem endOfLine_not_queryRed_to_iter {n qd sd M : Nat}
    (r : QueryReduces qd sd (endOfLineProblem n) (iterProblem M)) :
    n ≤ 4 * qd + sd + 1 := by
  by_contra hgt
  let : DecidableEq (endOfLineProblem n).Q := inferInstanceAs (DecidableEq (Bool × Fin (n + 1)))
  let : DecidableEq (endOfLineProblem n).Ans := inferInstanceAs (DecidableEq (Option (Fin (n + 1))))
  exact iter_adversary_contradiction (eolAdvSpec n qd sd (by omega)) r

private theorem pls_linear_not_in {P : Nat → QueryTFNPProblem}
    (hlb : ∀ {n qd sd M : Nat}, QueryReduces qd sd (P n) (iterProblem M) → n ≤ 4 * qd + sd + 1) :
    ¬ InPLS P := by
  intro ⟨c, k, hck⟩
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 2 (5 * c + 1) k (by omega)
  let n := max N₀ 8
  obtain ⟨M, _, ⟨r⟩⟩ := hck n
  have hle := hlb r
  have hlt := hN₀ n (le_max_left _ _)
  let L := (Nat.log 2 (n + 2) + 1) ^ k
  have hlog : 1 ≤ L := Nat.one_le_pow k _ (Nat.le_add_left 1 _)
  have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
  have hmul : 5 * (c * L) + 1 ≤ (5 * c + 1) * L := by
    calc 5 * (c * L) + 1
        ≤ 5 * c * L + 1 * L := by
          have : 1 ≤ 1 * L := by omega
          have : 5 * (c * L) = 5 * c * L := by ring
          omega
      _ = (5 * c + 1) * L := by ring
  change n ≤ 4 * (c * L) + c * L + 1 at hle
  change (5 * c + 1) * L < n / 2 at hlt
  omega

/-- Unconditional black-box separation `EndOfLine ∉ InPLS` (`PPAD ⊈ PLS`). -/
theorem endOfLine_not_in_pls : ¬ InPLS endOfLineProblem :=
  pls_linear_not_in endOfLine_not_queryRed_to_iter

/-- Direct identity reduction `EndOfLine n ≤ SinkOfLine n` in depth `(1, 0)`. -/
def endOfLine_reduces_to_sinkOfLine (n : Nat) :
    QueryReduces 1 0 (endOfLineProblem n) (sinkOfLineProblem n) where
  queryMap q := .branch q .leaf
  solMap s := .leaf s
  queryDepth _ _ := trivial
  solDepth _ := trivial
  sound x s hs := by
    dsimp only [endOfLineProblem, sinkOfLineProblem] at x s hs ⊢
    dsimp only [QueryDT.eval] at hs ⊢
    change sinkOfLineVerify (fun q => x q) s = true at hs
    by_cases h0 : s = 0
    · subst h0
      simp only [sinkOfLineVerify, ↓reduceIte] at hs
      simp only [endOfLineVerify, ↓reduceIte]
      exact hs
    · simp only [sinkOfLineVerify, h0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp [endOfLineVerify, h0, hs.1, hs.2]

/-- Every reduction `QueryReduces qd sd (sinkOfLineProblem n) (iterProblem M)` obeys
`n ≤ 4 * qd + sd + 1`. -/
theorem sinkOfLine_not_queryRed_to_iter {n qd sd M : Nat}
    (r : QueryReduces qd sd (sinkOfLineProblem n) (iterProblem M)) :
    n ≤ 4 * qd + sd + 1 := by
  let r' : QueryReduces qd sd (endOfLineProblem n) (iterProblem M) :=
    { queryMap := r.queryMap
      solMap := r.solMap
      queryDepth := r.queryDepth
      solDepth := r.solDepth
      sound := fun x s hs =>
        (endOfLine_reduces_to_sinkOfLine n).sound x ((r.solMap s).eval x) (r.sound x s hs) }
  exact endOfLine_not_queryRed_to_iter r'

/-- Unconditional black-box separation `SinkOfLine ∉ InPLS` (`PPADS ⊈ PLS`). -/
theorem sinkOfLine_not_in_pls : ¬ InPLS sinkOfLineProblem :=
  pls_linear_not_in sinkOfLine_not_queryRed_to_iter

/-! ## Section 2: Pyramid Pebbling (`PLS ⊈ PPA_p`, `PLS ⊈ PPA`, `PLS ⊈ PPAD`) -/

/-- Variable encoding for the `(h + 1) × (h + 1)` pyramid grid: node `(r, c)` maps to
`r * (h + 1) + c`. -/
def pyrVar (h : Nat) (r c : Fin (h + 1)) : Fin ((h + 1) * (h + 1)) :=
  ⟨r.val * (h + 1) + c.val, by
    have hr := r.isLt
    have hc := c.isLt
    calc r.val * (h + 1) + c.val
        < r.val * (h + 1) + (h + 1) := by omega
      _ = (r.val + 1) * (h + 1) := by ring
      _ ≤ (h + 1) * (h + 1) := Nat.mul_le_mul_right (h + 1) hr⟩

/-- Row and column decoding inverse to `pyrVar`. -/
def decodePyrVar (h : Nat) (v : Fin ((h + 1) * (h + 1))) : Fin (h + 1) × Fin (h + 1) :=
  (⟨v.val / (h + 1), Nat.div_lt_of_lt_mul v.isLt⟩,
   ⟨v.val % (h + 1), Nat.mod_lt _ (Nat.succ_pos h)⟩)

/-- `decodePyrVar` is a left inverse to `pyrVar`. -/
theorem decodePyrVar_pyrVar (h : Nat) (r c : Fin (h + 1)) :
    decodePyrVar h (pyrVar h r c) = (r, c) := by
  ext
  · dsimp only [decodePyrVar, pyrVar]
    rw [Nat.mul_comm r.val (h + 1), Nat.mul_add_div (Nat.succ_pos h), Nat.div_eq_of_lt c.isLt]
    simp
  · dsimp only [decodePyrVar, pyrVar]
    rw [Nat.mul_comm r.val (h + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]

/-- `pyrVar h` is jointly injective on `(r, c)`. -/
theorem pyrVar_inj (h : Nat) {r₁ c₁ r₂ c₂ : Fin (h + 1)}
    (heq : pyrVar h r₁ c₁ = pyrVar h r₂ c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hdec := congrArg (decodePyrVar h) heq
  rw [decodePyrVar_pyrVar, decodePyrVar_pyrVar] at hdec
  exact Prod.ext_iff.mp hdec

/-- Bottom-row unit clause `[x_{h, c}]` enforcing `a (h, c) = true`. -/
def pyrBottomClause (h : Nat) (c : Fin (h + 1)) : Clause ((h + 1) * (h + 1)) :=
  [⟨pyrVar h ⟨h, Nat.lt_succ_self h⟩ c, true⟩]

/-- Apex unit clause `[¬ x_{0, 0}]` enforcing `a (0, 0) = false`. -/
def pyrApexClause (h : Nat) : Clause ((h + 1) * (h + 1)) :=
  [⟨pyrVar h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩, false⟩]

/-- Width-`3` propagation clause `[¬ x_{r+1, c}, ¬ x_{r+1, c+1}, x_{r, c}]` for `r < h`, `c ≤ r`. -/
def pyrPropClause (h : Nat) (r : Fin h) (c : Fin (h + 1)) (hc : c.val ≤ r.val) :
    Clause ((h + 1) * (h + 1)) :=
  [⟨pyrVar h ⟨r.val + 1, by omega⟩ c, false⟩,
   ⟨pyrVar h ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩, false⟩,
   ⟨pyrVar h ⟨r.val, by omega⟩ c, true⟩]

/-- Width-`3` pyramid pebbling contradiction `pyrCNF h` on `(h + 1) * (h + 1)` variables. -/
def pyrCNF (h : Nat) : CNF ((h + 1) * (h + 1)) :=
  ((List.finRange (h + 1)).map (pyrBottomClause h)) ++
  [pyrApexClause h] ++
  ((List.finRange h).flatMap fun r =>
    (List.finRange (h + 1)).flatMap fun c =>
      if hc : c.val ≤ r.val then [pyrPropClause h r c hc] else [])

private theorem pyrBottomClause_mem (h : Nat) (c : Fin (h + 1)) :
    pyrBottomClause h c ∈ pyrCNF h :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩))

private theorem pyrApexClause_mem (h : Nat) : pyrApexClause h ∈ pyrCNF h :=
  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

private theorem pyrPropClause_mem (h : Nat) (r : Fin h) (c : Fin (h + 1)) (hc : c.val ≤ r.val) :
    pyrPropClause h r c hc ∈ pyrCNF h := by
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_finRange c, ?_⟩
  simp [hc]

private theorem list_foldl_max_length_le {V : Nat} (xs : List (Clause V)) (B init : Nat)
    (hi : init ≤ B) (hx : ∀ cl ∈ xs, cl.length ≤ B) :
    xs.foldl (fun m c => max m c.length) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hi
  | cons cl rest ih =>
    simp only [List.foldl_cons]
    exact ih (max init cl.length) (max_le hi (hx cl List.mem_cons_self))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-- Every clause of `pyrCNF h` has width at most `3`. -/
theorem pyrCNF_maxWidth_le_3 (h : Nat) : cnfMaxWidth (pyrCNF h) ≤ 3 := by
  dsimp only [cnfMaxWidth]
  refine list_foldl_max_length_le (pyrCNF h) 3 0 (by omega) ?_
  intro cl hcl
  dsimp only [pyrCNF] at hcl
  rcases List.mem_append.mp hcl with hba | hp
  · rcases List.mem_append.mp hba with hb | ha
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      simp [pyrBottomClause]
    · simp only [List.mem_singleton] at ha
      subst ha
      simp [pyrApexClause]
  · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hp
    obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hr
    by_cases hcr : c.val ≤ r.val
    · simp only [hcr, ↓reduceDIte, List.mem_singleton] at hc
      subst hc
      simp [pyrPropClause]
    · simp [hcr] at hc

private theorem pyrBottomClause_eval_true_iff (h : Nat) (c : Fin (h + 1))
    (a : Assignment ((h + 1) * (h + 1))) :
    (pyrBottomClause h c).eval a = true ↔ a (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c) = true := by
  simp [pyrBottomClause, Clause.eval, Lit.eval]

private theorem pyrApexClause_eval_true_iff (h : Nat)
    (a : Assignment ((h + 1) * (h + 1))) :
    (pyrApexClause h).eval a = true ↔ a (pyrVar h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩) = false := by
  simp [pyrApexClause, Clause.eval, Lit.eval]

private theorem pyrPropClause_eval_true_iff (h : Nat) (r : Fin h) (c : Fin (h + 1))
    (hc : c.val ≤ r.val) (a : Assignment ((h + 1) * (h + 1))) :
    (pyrPropClause h r c hc).eval a = true ↔
      (a (pyrVar h ⟨r.val + 1, by omega⟩ c) = false ∨
       a (pyrVar h ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩) = false ∨
       a (pyrVar h ⟨r.val, by omega⟩ c) = true) := by
  simp [pyrPropClause, Clause.eval, Lit.eval]

/-- Choice-free unsatisfiability of `pyrCNF h`: every assignment falsifies some clause. -/
theorem pyrCNF_unsat (h : Nat) : (pyrCNF h).Unsatisfiable := by
  intro a
  cases ha : (pyrCNF h).eval a with
  | false => rfl
  | true =>
    exfalso
    have hall : ∀ c ∈ pyrCNF h, c.eval a = true := (CNF.eval_eq_true_iff (pyrCNF h) a).mp ha
    have hrow : ∀ k : Nat, ∀ (r c : Fin (h + 1)), h - r.val = k → c.val ≤ r.val →
        a (pyrVar h r c) = true := by
      intro k
      induction k with
      | zero =>
        intro r c hr _
        have := r.isLt
        have hreq : r = ⟨h, Nat.lt_succ_self h⟩ := Fin.ext (by dsimp only; omega)
        subst hreq
        exact (pyrBottomClause_eval_true_iff h c a).mp (hall _ (pyrBottomClause_mem h c))
      | succ k ih =>
        intro r c hr hcr
        have hr_lt : r.val < h := by omega
        let r' : Fin h := ⟨r.val, hr_lt⟩
        have hprop := (pyrPropClause_eval_true_iff h r' c hcr a).mp (hall _ (pyrPropClause_mem h r' c hcr))
        have h1 : a (pyrVar h ⟨r.val + 1, by omega⟩ c) = true :=
          ih ⟨r.val + 1, by omega⟩ c (by dsimp; omega) (by dsimp; omega)
        have h2 : a (pyrVar h ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩) = true :=
          ih ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rcases hprop with h1f | h2f | hw
        · rw [h1] at h1f; cases h1f
        · rw [h2] at h2f; cases h2f
        · exact hw
    have hapex := (pyrApexClause_eval_true_iff h a).mp (hall _ (pyrApexClause_mem h))
    have h0 := hrow h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩ (by simp) (by simp)
    rw [h0] at hapex
    cases hapex

/-- Canonical `PLS`-hard CNF search problem `pyrSearchProblem h` derived from `pyrCNF h`. -/
def pyrSearchProblem (h : Nat) : QueryTFNPProblem :=
  cnfSearchProblem (pyrCNF h) (pyrCNF_unsat h)

private noncomputable def clauseFinIdx {V : Nat} (cnf : CNF V) (cl : Clause V) (hcl : cl ∈ cnf) :
    Fin cnf.length :=
  Classical.choose (show ∃ j : Fin cnf.length, cnf[j.val] = cl from by
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hcl
    exact ⟨⟨idx, hidx⟩, heq⟩)

private theorem clauseFinIdx_spec {V : Nat} (cnf : CNF V) (cl : Clause V) (hcl : cl ∈ cnf) :
    cnf[(clauseFinIdx cnf cl hcl).val] = cl :=
  Classical.choose_spec (show ∃ j : Fin cnf.length, cnf[j.val] = cl from by
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hcl
    exact ⟨⟨idx, hidx⟩, heq⟩)

private noncomputable def pyrIterQueryAt (h : Nat)
    (u : Fin ((h + 1) * (h + 1) + 1)) (v : Fin ((h + 1) * (h + 1))) (r c : Fin (h + 1)) :
    QueryDT (Fin ((h + 1) * (h + 1))) Bool (Fin ((h + 1) * (h + 1) + 1)) :=
  if hcr : c.val ≤ r.val then
    if hr : r.val < h then
      let c1 := pyrVar h ⟨r.val + 1, by omega⟩ c
      let c2 := pyrVar h ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
      .branch v fun bv =>
        if bv then .leaf u
        else .branch c1 fun b1 =>
          if !b1 then .leaf ⟨c1.val, by omega⟩
          else .branch c2 fun b2 =>
            if !b2 then .leaf ⟨c2.val, by omega⟩
            else .leaf u
    else .leaf u
  else .leaf u

private noncomputable def pyrIterQueryDT (h : Nat)
    (u : Fin ((h + 1) * (h + 1) + 1)) :
    QueryDT (Fin ((h + 1) * (h + 1))) Bool (Fin ((h + 1) * (h + 1) + 1)) :=
  if hu : u.val < (h + 1) * (h + 1) then
    let v : Fin ((h + 1) * (h + 1)) := ⟨u.val, hu⟩
    let rc := decodePyrVar h v
    pyrIterQueryAt h u v rc.1 rc.2
  else .leaf u

private noncomputable def pyrChildSol (h r' c' : Nat) (_hr'_le : r' ≤ h)
    (hc' : c' ≤ r') (hcr' : c' < h + 1) : Fin (pyrCNF h).length :=
  if hr_bot : r' = h then
    clauseFinIdx (pyrCNF h) (pyrBottomClause h ⟨c', hcr'⟩)
      (pyrBottomClause_mem h ⟨c', hcr'⟩)
  else
    let hr_lt : r' < h := by omega
    clauseFinIdx (pyrCNF h) (pyrPropClause h ⟨r', hr_lt⟩ ⟨c', hcr'⟩ hc')
      (pyrPropClause_mem h ⟨r', hr_lt⟩ ⟨c', hcr'⟩ hc')

private noncomputable def pyrIterSolAt (h : Nat)
    (u : Fin ((h + 1) * (h + 1) + 1)) (v : Fin ((h + 1) * (h + 1))) (r c : Fin (h + 1)) :
    QueryDT (Fin ((h + 1) * (h + 1))) Bool (Fin (pyrCNF h).length) :=
  let fallback := clauseFinIdx (pyrCNF h) (pyrApexClause h) (pyrApexClause_mem h)
  if hcr : c.val ≤ r.val then
    if hr : r.val < h then
      let c1 := pyrVar h ⟨r.val + 1, by omega⟩ c
      let c2 := pyrVar h ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
      let propCl := clauseFinIdx (pyrCNF h) (pyrPropClause h ⟨r.val, hr⟩ c hcr)
        (pyrPropClause_mem h ⟨r.val, hr⟩ c hcr)
      .branch v fun bv =>
        if bv then .leaf fallback
        else .branch c1 fun b1 =>
          if !b1 then
            .leaf (pyrChildSol h (r.val + 1) c.val (by omega) (by omega) c.isLt)
          else .branch c2 fun b2 =>
            if !b2 then
              .leaf (pyrChildSol h (r.val + 1) (c.val + 1) (by omega) (by omega) (by omega))
            else .leaf propCl
    else
      if _hz : u.val = 0 then
        .branch v fun bv =>
          if bv then .leaf fallback
          else .leaf (clauseFinIdx (pyrCNF h) (pyrBottomClause h ⟨0, Nat.zero_lt_succ h⟩)
            (pyrBottomClause_mem h ⟨0, Nat.zero_lt_succ h⟩))
      else .leaf fallback
  else .leaf fallback

private noncomputable def pyrIterSolDT (h : Nat)
    (u : Fin ((h + 1) * (h + 1) + 1)) :
    QueryDT (Fin ((h + 1) * (h + 1))) Bool (Fin (pyrCNF h).length) :=
  let fallback := clauseFinIdx (pyrCNF h) (pyrApexClause h) (pyrApexClause_mem h)
  if hu : u.val < (h + 1) * (h + 1) then
    let v : Fin ((h + 1) * (h + 1)) := ⟨u.val, hu⟩
    let rc := decodePyrVar h v
    pyrIterSolAt h u v rc.1 rc.2
  else .leaf fallback

private theorem pyrVar_val_lt_self_add (h : Nat) (r c : Fin (h + 1)) :
    (pyrVar h r c).val < (h + 1) * (h + 1) := (pyrVar h r c).isLt

private theorem pyrVar_lt_succ_row (h : Nat) {r₁ c₁ r₂ c₂ : Fin (h + 1)}
    (hr : r₁.val < r₂.val) : (pyrVar h r₁ c₁).val < (pyrVar h r₂ c₂).val := by
  dsimp only [pyrVar]
  have hc1 := c₁.isLt
  have hmul : (r₁.val + 1) * (h + 1) ≤ r₂.val * (h + 1) := Nat.mul_le_mul_right (h + 1) hr
  calc r₁.val * (h + 1) + c₁.val
      < r₁.val * (h + 1) + (h + 1) := by omega
    _ = (r₁.val + 1) * (h + 1) := by ring
    _ ≤ r₂.val * (h + 1) := hmul
    _ ≤ r₂.val * (h + 1) + c₂.val := by omega

private theorem pyrIterQueryDT_depth (h : Nat) (u : Fin ((h + 1) * (h + 1) + 1)) :
    (pyrIterQueryDT h u).DepthLe 3 := by
  simp only [pyrIterQueryDT, pyrIterQueryAt]
  split_ifs <;> try trivial
  intro bv; simp only; split_ifs <;> try trivial
  intro b1; simp only; split_ifs <;> try trivial
  intro b2; simp only; split_ifs <;> trivial

private theorem pyrIterSolDT_depth (h : Nat) (u : Fin ((h + 1) * (h + 1) + 1)) :
    (pyrIterSolDT h u).DepthLe 3 := by
  simp only [pyrIterSolDT, pyrIterSolAt]
  split_ifs <;> try trivial
  · intro bv; simp only; split_ifs <;> try trivial
    intro b1; simp only; split_ifs <;> try trivial
    intro b2; simp only; split_ifs <;> trivial
  · intro bv; simp only; split_ifs <;> trivial

private theorem pyrIter_leaf_falsified_aux (h : Nat) (a : Assignment ((h + 1) * (h + 1)))
    (r' c' : Nat) (hc' : c' ≤ r') (hcr' : c' < h + 1) (hr_le : r' ≤ h)
    (ha_false : a (pyrVar h ⟨r', by omega⟩ ⟨c', hcr'⟩) = false)
    (hstep_stop : r' = h ∨ ∀ hrlt : r' < h,
      a (pyrVar h ⟨r' + 1, by omega⟩ ⟨c', hcr'⟩) = true ∧
      a (pyrVar h ⟨r' + 1, by omega⟩ ⟨c' + 1, by omega⟩) = true) :
    let idx : Fin (pyrCNF h).length :=
      if hr_bot : r' = h then
        clauseFinIdx (pyrCNF h) (pyrBottomClause h ⟨c', hcr'⟩) (pyrBottomClause_mem h ⟨c', hcr'⟩)
      else
        let hr_lt : r' < h := by omega
        clauseFinIdx (pyrCNF h) (pyrPropClause h ⟨r', hr_lt⟩ ⟨c', hcr'⟩ hc')
          (pyrPropClause_mem h ⟨r', hr_lt⟩ ⟨c', hcr'⟩ hc')
    let cls := pyrCNF h
    (cls[idx.val]).eval a = false := by
  dsimp only
  by_cases hr_bot : r' = h
  · simp only [hr_bot, ↓reduceDIte, clauseFinIdx_spec]
    subst r'
    cases hc : (pyrBottomClause h ⟨c', hcr'⟩).eval a with
    | false => rfl
    | true =>
      have ht := (pyrBottomClause_eval_true_iff h ⟨c', hcr'⟩ a).mp hc
      rw [ht] at ha_false; cases ha_false
  · have hr_lt : r' < h := by omega
    simp only [hr_bot, ↓reduceDIte, clauseFinIdx_spec]
    rcases hstep_stop with rfl | hboth
    · exact False.elim (hr_bot rfl)
    · obtain ⟨h1t, h2t⟩ := hboth hr_lt
      cases hc : (pyrPropClause h ⟨r', hr_lt⟩ ⟨c', hcr'⟩ hc').eval a with
      | false => rfl
      | true =>
        have hp := (pyrPropClause_eval_true_iff h ⟨r', hr_lt⟩ ⟨c', hcr'⟩ hc' a).mp hc
        rcases hp with h1f | h2f | hwf
        · rw [h1t] at h1f; cases h1f
        · rw [h2t] at h2f; cases h2f
        · rw [ha_false] at hwf; cases hwf

/-- Constant-depth reduction `pyrSearchProblem h ≤ Iter ((h + 1) * (h + 1))` in depth `(3, 3)`. -/
noncomputable def pyr_reduces_to_iter (h : Nat) :
    QueryReduces 3 3 (pyrSearchProblem h) (iterProblem ((h + 1) * (h + 1))) where
  queryMap := pyrIterQueryDT h
  solMap := pyrIterSolDT h
  queryDepth := pyrIterQueryDT_depth h
  solDepth := pyrIterSolDT_depth h
  sound a s hs := by
    dsimp only [pyrSearchProblem, cnfSearchProblem, iterProblem, iterVerify] at a s hs ⊢
    simp only [decide_eq_true_eq] at hs
    let g : Fin ((h + 1) * (h + 1) + 1) → Fin ((h + 1) * (h + 1) + 1) := fun u =>
      (pyrIterQueryDT h u).eval a
    change (s = 0 ∧ g 0 = 0) ∨ (s < g s ∧ g (g s) ≤ g s) at hs
    have hfalse_stop : ∀ (r' c' : Nat) (hc' : c' ≤ r') (hcr' : c' < h + 1) (hr_le : r' ≤ h),
        let u' : Fin ((h + 1) * (h + 1) + 1) := ⟨(pyrVar h ⟨r', by omega⟩ ⟨c', hcr'⟩).val, by omega⟩
        a (pyrVar h ⟨r', by omega⟩ ⟨c', hcr'⟩) = false →
        g u' ≤ u' →
        r' = h ∨ ∀ hrlt : r' < h,
          a (pyrVar h ⟨r' + 1, by omega⟩ ⟨c', hcr'⟩) = true ∧
          a (pyrVar h ⟨r' + 1, by omega⟩ ⟨c' + 1, by omega⟩) = true := by
      intro r' c' hc' hcr' hr_le u' haf hgu
      by_cases hr_bot : r' = h
      · exact Or.inl hr_bot
      · right; intro hrlt
        have hu_lt : u'.val < (h + 1) * (h + 1) := (pyrVar h ⟨r', by omega⟩ ⟨c', hcr'⟩).isLt
        have hdec : decodePyrVar h ⟨u'.val, hu_lt⟩ = (⟨r', by omega⟩, ⟨c', hcr'⟩) :=
          decodePyrVar_pyrVar h ⟨r', by omega⟩ ⟨c', hcr'⟩
        have hg_unfold : g u' =
            (if a (pyrVar h ⟨r', by omega⟩ ⟨c', hcr'⟩) then u'
             else if !a (pyrVar h ⟨r' + 1, by omega⟩ ⟨c', hcr'⟩) then
               ⟨(pyrVar h ⟨r' + 1, by omega⟩ ⟨c', hcr'⟩).val, by omega⟩
             else if !a (pyrVar h ⟨r' + 1, by omega⟩ ⟨c' + 1, by omega⟩) then
               ⟨(pyrVar h ⟨r' + 1, by omega⟩ ⟨c' + 1, by omega⟩).val, by omega⟩
             else u') := by
          dsimp only [g, pyrIterQueryDT]
          simp only [hu_lt, ↓reduceDIte]
          rw [hdec]
          dsimp only [pyrIterQueryAt]
          simp only [hc', hrlt, ↓reduceDIte, QueryDT.eval]
          cases ha0 : a (pyrVar h ⟨r', by omega⟩ ⟨c', hcr'⟩)
          · simp only [Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
            cases ha1 : a (pyrVar h ⟨r' + 1, by omega⟩ ⟨c', hcr'⟩)
            · simp only [Bool.not_false, ↓reduceIte, QueryDT.eval]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
              cases ha2 : a (pyrVar h ⟨r' + 1, by omega⟩ ⟨c' + 1, by omega⟩) <;>
                simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
          · simp only [↓reduceIte, QueryDT.eval]
        rw [hg_unfold, haf] at hgu
        simp only [Bool.false_eq_true, ↓reduceIte] at hgu
        let c1 := pyrVar h ⟨r' + 1, by omega⟩ ⟨c', hcr'⟩
        let c2 := pyrVar h ⟨r' + 1, by omega⟩ ⟨c' + 1, by omega⟩
        have hlt1 : u'.val < c1.val := pyrVar_lt_succ_row h (by dsimp; omega)
        have hlt2 : u'.val < c2.val := pyrVar_lt_succ_row h (by dsimp; omega)
        cases h1 : a c1 with
        | false =>
          have hle1_fin :
              (⟨(pyrVar h ⟨r' + 1, by omega⟩ ⟨c', hcr'⟩).val, by omega⟩ :
                Fin ((h + 1) * (h + 1) + 1)) ≤ u' := by
            dsimp only [c1] at h1
            simpa [h1] using hgu
          have hle1 : c1.val ≤ u'.val := hle1_fin
          omega
        | true =>
          cases h2 : a c2 with
          | false =>
            have hle2_fin :
                (⟨(pyrVar h ⟨r' + 1, by omega⟩ ⟨c' + 1, by omega⟩).val, by omega⟩ :
                  Fin ((h + 1) * (h + 1) + 1)) ≤ u' := by
              dsimp only [c1, c2] at h1 h2
              simpa [h1, h2] using hgu
            have hle2 : c2.val ≤ u'.val := hle2_fin
            omega
          | true => exact ⟨rfl, rfl⟩
    rcases hs with ⟨rfl, hg0⟩ | ⟨hlt, hle⟩
    · have hz_lt : (0 : Fin ((h + 1) * (h + 1) + 1)).val < (h + 1) * (h + 1) := by positivity
      have h0eq : pyrVar h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩ = ⟨0, hz_lt⟩ := by
        ext; simp [pyrVar]
      have hdec0 : decodePyrVar h ⟨0, hz_lt⟩ =
          (⟨0, Nat.zero_lt_succ h⟩, ⟨0, Nat.zero_lt_succ h⟩) := by
        rw [← h0eq]; exact decodePyrVar_pyrVar h _ _
      by_cases hh0 : 0 < h
      · have hcr0 : (0 : Nat) ≤ 0 := Nat.le_refl 0
        have hstop := fun hf => hfalse_stop 0 0 hcr0 (Nat.zero_lt_succ h) (Nat.zero_le h) hf
        have hsol_eval : (pyrIterSolDT h 0).eval a =
            if a ⟨0, hz_lt⟩ then
              clauseFinIdx (pyrCNF h) (pyrApexClause h) (pyrApexClause_mem h)
            else if !a (pyrVar h ⟨1, by omega⟩ ⟨0, Nat.zero_lt_succ h⟩) then
              if hr_bot : 1 = h then
                clauseFinIdx (pyrCNF h) (pyrBottomClause h ⟨0, Nat.zero_lt_succ h⟩)
                  (pyrBottomClause_mem h ⟨0, Nat.zero_lt_succ h⟩)
              else
                clauseFinIdx (pyrCNF h) (pyrPropClause h ⟨1, by omega⟩ ⟨0, Nat.zero_lt_succ h⟩ (by simp))
                  (pyrPropClause_mem h ⟨1, by omega⟩ ⟨0, Nat.zero_lt_succ h⟩ (by simp))
            else if !a (pyrVar h ⟨1, by omega⟩ ⟨1, by omega⟩) then
              if hr_bot : 1 = h then
                clauseFinIdx (pyrCNF h) (pyrBottomClause h ⟨1, by omega⟩)
                  (pyrBottomClause_mem h ⟨1, by omega⟩)
              else
                clauseFinIdx (pyrCNF h) (pyrPropClause h ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp))
                  (pyrPropClause_mem h ⟨1, by omega⟩ ⟨1, by omega⟩ (by simp))
            else
              clauseFinIdx (pyrCNF h) (pyrPropClause h ⟨0, hh0⟩ ⟨0, Nat.zero_lt_succ h⟩ hcr0)
                (pyrPropClause_mem h ⟨0, hh0⟩ ⟨0, Nat.zero_lt_succ h⟩ hcr0) := by
          dsimp only [pyrIterSolDT]
          simp only [hz_lt, ↓reduceDIte]
          have hdec0' : decodePyrVar h ⟨(0 : Fin ((h + 1) * (h + 1) + 1)).val, hz_lt⟩ =
              (⟨0, Nat.zero_lt_succ h⟩, ⟨0, Nat.zero_lt_succ h⟩) := hdec0
          rw [hdec0']
          dsimp only [pyrIterSolAt, pyrChildSol]
          have hc0_le : (0 : Nat) ≤ 0 := Nat.le_refl 0
          simp only [hc0_le, hh0, ↓reduceDIte, QueryDT.eval]
          have h00_eq : (⟨(0 : Fin ((h + 1) * (h + 1) + 1)).val, hz_lt⟩ : Fin ((h + 1) * (h + 1))) =
              ⟨0, hz_lt⟩ := rfl
          rw [h00_eq]
          cases a ⟨0, hz_lt⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
            cases a (pyrVar h ⟨1, by omega⟩ ⟨0, Nat.zero_lt_succ h⟩)
            · simp only [Bool.not_false, ↓reduceIte, QueryDT.eval]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
              cases a (pyrVar h ⟨1, by omega⟩ ⟨1, by omega⟩)
              · simp only [Bool.not_false, ↓reduceIte, QueryDT.eval]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
          · simp only [↓reduceIte, QueryDT.eval]
        rw [hsol_eval]
        cases ha0 : a ⟨0, hz_lt⟩ with
        | true =>
          simp only [↓reduceIte, clauseFinIdx_spec]
          cases hc : (pyrApexClause h).eval a with
          | false => rfl
          | true =>
            have ht := (pyrApexClause_eval_true_iff h a).mp hc
            rw [h0eq, ha0] at ht; cases ht
        | false =>
          have hbot_stop : ∀ hrlt : 0 < h,
              a (pyrVar h ⟨1, by omega⟩ ⟨0, Nat.zero_lt_succ h⟩) = true ∧
              a (pyrVar h ⟨1, by omega⟩ ⟨1, by omega⟩) = true := by
            have h0stop := hstop (by rw [h0eq]; exact ha0) (by
              have hz_eq : (⟨(pyrVar h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩).val,
                  by omega⟩ : Fin ((h + 1) * (h + 1) + 1)) = 0 := Fin.ext (by simp [pyrVar])
              rw [hz_eq, hg0])
            rcases h0stop with h0eqh | hall
            · omega
            · exact hall
          obtain ⟨h1t, h2t⟩ := hbot_stop hh0
          simp only [Bool.false_eq_true, ↓reduceIte, h1t, h2t, Bool.not_true, clauseFinIdx_spec]
          cases hc : (pyrPropClause h ⟨0, hh0⟩ ⟨0, Nat.zero_lt_succ h⟩ hcr0).eval a with
          | false => rfl
          | true =>
            have hp := (pyrPropClause_eval_true_iff h ⟨0, hh0⟩ ⟨0, Nat.zero_lt_succ h⟩ hcr0 a).mp hc
            rcases hp with h1f | h2f | hwf
            · rw [h1t] at h1f; cases h1f
            · rw [h2t] at h2f; cases h2f
            · rw [h0eq, ha0] at hwf; cases hwf
      · have hh_eq0 : h = 0 := by omega
        subst hh_eq0
        have hsol0 : (pyrIterSolDT 0 0).eval a =
            if a ⟨0, hz_lt⟩ then
              clauseFinIdx (pyrCNF 0) (pyrApexClause 0) (pyrApexClause_mem 0)
            else
              clauseFinIdx (pyrCNF 0) (pyrBottomClause 0 ⟨0, Nat.zero_lt_succ 0⟩)
                (pyrBottomClause_mem 0 ⟨0, Nat.zero_lt_succ 0⟩) := by
          dsimp only [pyrIterSolDT]
          simp only [hz_lt, ↓reduceDIte]
          have hdec0' : decodePyrVar 0 ⟨(0 : Fin ((0 + 1) * (0 + 1) + 1)).val, hz_lt⟩ =
              (⟨0, Nat.zero_lt_succ 0⟩, ⟨0, Nat.zero_lt_succ 0⟩) := hdec0
          rw [hdec0']
          dsimp only [pyrIterSolAt]
          have hc0_le : (0 : Nat) ≤ 0 := Nat.le_refl 0
          have hr_not : ¬ (0 : Nat) < 0 := Nat.lt_irrefl 0
          simp only [hc0_le, hr_not, ↓reduceDIte, Fin.val_zero, QueryDT.eval]
          cases a ⟨0, hz_lt⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
        rw [hsol0]
        cases ha0 : a ⟨0, hz_lt⟩ with
        | true =>
          simp only [↓reduceIte, clauseFinIdx_spec]
          cases hc : (pyrApexClause 0).eval a with
          | false => rfl
          | true =>
            have ht := (pyrApexClause_eval_true_iff 0 a).mp hc
            rw [h0eq, ha0] at ht; cases ht
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, clauseFinIdx_spec]
          cases hc : (pyrBottomClause 0 ⟨0, Nat.zero_lt_succ 0⟩).eval a with
          | false => rfl
          | true =>
            have ht := (pyrBottomClause_eval_true_iff 0 ⟨0, Nat.zero_lt_succ 0⟩ a).mp hc
            rw [h0eq, ha0] at ht; cases ht
    · have hs_lt : s.val < (h + 1) * (h + 1) := by
        by_contra hnot
        have hg_self : g s = s := by
          dsimp only [g, pyrIterQueryDT, pyrIterQueryAt]
          simp only [hnot, ↓reduceDIte, QueryDT.eval]
        rw [hg_self] at hlt
        exact lt_irrefl s hlt
      let v : Fin ((h + 1) * (h + 1)) := ⟨s.val, hs_lt⟩
      let r := (decodePyrVar h v).1
      let c := (decodePyrVar h v).2
      have hcr : c.val ≤ r.val := by
        by_contra hnot
        have hg_self : g s = s := by
          dsimp only [g, pyrIterQueryDT, pyrIterQueryAt]
          have hnot' : ¬ (decodePyrVar h ⟨s.val, hs_lt⟩).2.val ≤ (decodePyrVar h ⟨s.val, hs_lt⟩).1.val :=
            hnot
          simp only [hs_lt, hnot', ↓reduceDIte, QueryDT.eval]
        rw [hg_self] at hlt
        exact lt_irrefl s hlt
      have hr : r.val < h := by
        by_contra hnot
        have hg_self : g s = s := by
          dsimp only [g, pyrIterQueryDT, pyrIterQueryAt]
          have hcr0 : (decodePyrVar h ⟨s.val, hs_lt⟩).2.val ≤ (decodePyrVar h ⟨s.val, hs_lt⟩).1.val :=
            hcr
          have hnot' : ¬ (decodePyrVar h ⟨s.val, hs_lt⟩).1.val < h := hnot
          simp only [hs_lt, hcr0, hnot', ↓reduceDIte, QueryDT.eval]
        rw [hg_self] at hlt
        exact lt_irrefl s hlt
      let c1 := pyrVar h ⟨r.val + 1, by omega⟩ c
      let c2 := pyrVar h ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
      have hcr' : (decodePyrVar h ⟨s.val, hs_lt⟩).2.val ≤ (decodePyrVar h ⟨s.val, hs_lt⟩).1.val := hcr
      have hr' : (decodePyrVar h ⟨s.val, hs_lt⟩).1.val < h := hr
      have ha_v : a v = false := by
        by_contra hnot
        have htrue : a v = true := Bool.eq_true_of_not_eq_false hnot
        have hg_self : g s = s := by
          dsimp only [g, pyrIterQueryDT, pyrIterQueryAt]
          simp only [hs_lt, hcr', hr', ↓reduceDIte, QueryDT.eval]
          dsimp only [v] at htrue
          rw [htrue]
          rfl
        rw [hg_self] at hlt
        exact lt_irrefl s hlt
      have hg_cases : (a c1 = false ∧ g s = ⟨c1.val, by omega⟩) ∨
          (a c1 = true ∧ a c2 = false ∧ g s = ⟨c2.val, by omega⟩) := by
        have hg_eq : g s =
            (if a v then s
             else if !a c1 then ⟨c1.val, by omega⟩
             else if !a c2 then ⟨c2.val, by omega⟩
             else s) := by
          dsimp only [g, pyrIterQueryDT, pyrIterQueryAt]
          simp only [hs_lt, hcr', hr', ↓reduceDIte, QueryDT.eval]
          cases a (⟨s.val, hs_lt⟩ : Fin ((h + 1) * (h + 1)))
          · simp only [Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
            cases a c1
            · simp only [Bool.not_false, ↓reduceIte, QueryDT.eval]
              exact Fin.ext rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
              cases a c2
              · simp only [Bool.not_false, ↓reduceIte, QueryDT.eval]
                exact Fin.ext rfl
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
          · simp only [↓reduceIte, QueryDT.eval]
        rw [hg_eq, ha_v] at hlt ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
        cases h1 : a c1 with
        | false => exact Or.inl ⟨rfl, Fin.ext rfl⟩
        | true =>
          cases h2 : a c2 with
          | false => exact Or.inr ⟨rfl, rfl, Fin.ext rfl⟩
          | true => simp [h1, h2] at hlt
      have hsol_eq : (pyrIterSolDT h s).eval a =
          if !a c1 then
            (if hr_bot : r.val + 1 = h then
              clauseFinIdx (pyrCNF h) (pyrBottomClause h ⟨c.val, c.isLt⟩)
                (pyrBottomClause_mem h ⟨c.val, c.isLt⟩)
             else
              let hr_lt : r.val + 1 < h := by omega
              clauseFinIdx (pyrCNF h)
                (pyrPropClause h ⟨r.val + 1, hr_lt⟩ ⟨c.val, c.isLt⟩ (Nat.le_trans hcr (Nat.le_succ _)))
                (pyrPropClause_mem h ⟨r.val + 1, hr_lt⟩ ⟨c.val, c.isLt⟩ (Nat.le_trans hcr (Nat.le_succ _))))
          else
            (if hr_bot : r.val + 1 = h then
              clauseFinIdx (pyrCNF h) (pyrBottomClause h ⟨c.val + 1, by omega⟩)
                (pyrBottomClause_mem h ⟨c.val + 1, by omega⟩)
             else
              let hr_lt : r.val + 1 < h := by omega
              clauseFinIdx (pyrCNF h)
                (pyrPropClause h ⟨r.val + 1, hr_lt⟩ ⟨c.val + 1, by omega⟩ (Nat.add_le_add_right hcr 1))
                (pyrPropClause_mem h ⟨r.val + 1, hr_lt⟩ ⟨c.val + 1, by omega⟩ (Nat.add_le_add_right hcr 1))) := by
        dsimp only [pyrIterSolDT, pyrIterSolAt, pyrChildSol]
        simp only [hs_lt, hcr', hr', ↓reduceDIte, QueryDT.eval]
        dsimp only [v] at ha_v
        rw [ha_v]
        simp only [Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
        cases h1 : a c1
        · dsimp only [v, r, c, c1] at h1 ⊢
          simp only [Bool.not_false, ↓reduceIte, QueryDT.eval]
        · dsimp only [v, r, c, c1, c2] at hg_cases h1 ⊢
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, QueryDT.eval]
          rcases hg_cases with ⟨h1f, _⟩ | ⟨_, h2f, _⟩
          · rw [h1] at h1f; cases h1f
          · simp only [h2f, Bool.not_false, ↓reduceIte, QueryDT.eval]
      rw [hsol_eq]
      rcases hg_cases with ⟨h1f, hgs⟩ | ⟨h1t, h2f, hgs⟩
      · simp only [h1f, Bool.not_false, ↓reduceIte]
        rw [hgs] at hle
        exact pyrIter_leaf_falsified_aux h a (r.val + 1) c.val (Nat.le_trans hcr (Nat.le_succ _))
          c.isLt (by omega) h1f
          (hfalse_stop (r.val + 1) c.val (Nat.le_trans hcr (Nat.le_succ _)) c.isLt (by omega) h1f hle)
      · simp only [h1t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hgs] at hle
        exact pyrIter_leaf_falsified_aux h a (r.val + 1) (c.val + 1) (Nat.add_le_add_right hcr 1)
          (by omega) (by omega) h2f
          (hfalse_stop (r.val + 1) (c.val + 1) (Nat.add_le_add_right hcr 1) (by omega) (by omega)
            h2f hle)

/-- `pyrSearchProblem` lies unconditionally in black-box `PLS` (`O(1)` query/solution depth). -/
theorem pyr_in_pls : InPLS pyrSearchProblem := by
  refine ⟨3, 1, fun h => ⟨(h + 1) * (h + 1), ?_, ⟨?_⟩⟩⟩
  · have hlt : h + 1 < 2 ^ (Nat.log 2 (h + 2) + 1) :=
      lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (h + 2)))
    have hmul : (h + 1) * (h + 1) ≤
        2 ^ (Nat.log 2 (h + 2) + 1) * 2 ^ (Nat.log 2 (h + 2) + 1) :=
      Nat.mul_le_mul (Nat.le_of_lt hlt) (Nat.le_of_lt hlt)
    rw [← Nat.pow_add] at hmul
    refine le_trans hmul (Nat.pow_le_pow_right (by omega) ?_)
    rw [Nat.pow_one]
    omega
  · have hlog1 : 1 ≤ Nat.log 2 (h + 2) + 1 := Nat.le_add_left 1 _
    have hmul : 3 ≤ 3 * (Nat.log 2 (h + 2) + 1) ^ 1 := by
      rw [Nat.pow_one]
      omega
    exact
      { queryMap := (pyr_reduces_to_iter h).queryMap
        solMap := (pyr_reduces_to_iter h).solMap
        queryDepth := fun q =>
          QueryDT.depthLe_mono hmul ((pyr_reduces_to_iter h).queryDepth q)
        solDepth := fun s =>
          QueryDT.depthLe_mono hmul ((pyr_reduces_to_iter h).solDepth s)
        sound := (pyr_reduces_to_iter h).sound }

private inductive PyrReachable (h D : Nat) : Finset (Fin ((h + 1) * (h + 1))) → Prop
  | empty : PyrReachable h D ∅
  | place_bottom {C : Finset (Fin ((h + 1) * (h + 1)))} (c : Fin (h + 1)) :
      PyrReachable h D C →
      (insert (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c) C).card ≤ D →
      PyrReachable h D (insert (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c) C)
  | place_prop {C : Finset (Fin ((h + 1) * (h + 1)))} (r : Fin h) (c : Fin (h + 1))
      (hc : c.val ≤ r.val) :
      PyrReachable h D C →
      pyrVar h ⟨r.val + 1, by omega⟩ c ∈ C →
      pyrVar h ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩ ∈ C →
      (insert (pyrVar h ⟨r.val, by omega⟩ c) C).card ≤ D →
      PyrReachable h D (insert (pyrVar h ⟨r.val, by omega⟩ c) C)
  | remove {C C' : Finset (Fin ((h + 1) * (h + 1)))} :
      C' ⊆ C → PyrReachable h D C → PyrReachable h D C'

private structure PyrPath (h : Nat) where
  col : Fin (h + 1) → Fin (h + 1)
  apex : col ⟨0, Nat.zero_lt_succ h⟩ = ⟨0, Nat.zero_lt_succ h⟩
  step : ∀ r : Fin h,
    (col ⟨r.val + 1, by omega⟩).val = (col ⟨r.val, by omega⟩).val ∨
    (col ⟨r.val + 1, by omega⟩).val = (col ⟨r.val, by omega⟩).val + 1

private def PyrCut (h : Nat) (C : Finset (Fin ((h + 1) * (h + 1)))) : Prop :=
  ∀ P : PyrPath h, ∃ r : Fin (h + 1), pyrVar h r (P.col r) ∈ C

private def pyrLeftPath (h : Nat) (P : PyrPath h) (c : Fin (h + 1)) : PyrPath h where
  col r := if (P.col r).val ≤ c.val then P.col r else c
  apex := by
    rw [P.apex]
    simp
  step r := by
    rcases P.step r with hsame | hinc
    · by_cases h1 : (P.col ⟨r.val, by omega⟩).val ≤ c.val
      · have h2 : (P.col ⟨r.val + 1, by omega⟩).val ≤ c.val := by omega
        exact Or.inl (by simp only [h1, h2, ↓reduceIte]; exact hsame)
      · have h2 : ¬ (P.col ⟨r.val + 1, by omega⟩).val ≤ c.val := by omega
        exact Or.inl (by simp only [h1, h2, ↓reduceIte])
    · by_cases h1 : (P.col ⟨r.val, by omega⟩).val ≤ c.val
      · by_cases h2 : (P.col ⟨r.val + 1, by omega⟩).val ≤ c.val
        · exact Or.inr (by simp only [h1, h2, ↓reduceIte]; exact hinc)
        · exact Or.inl (by simp only [h1, h2, ↓reduceIte]; omega)
      · have h2 : ¬ (P.col ⟨r.val + 1, by omega⟩).val ≤ c.val := by omega
        exact Or.inl (by simp only [h1, h2, ↓reduceIte])

private def pyrRightPath (h : Nat) (P : PyrPath h) (c : Fin (h + 1)) : PyrPath h where
  col r := ⟨max (c.val + r.val - h) (P.col r).val, by
    have hr := r.isLt; have hc := c.isLt; have hp := (P.col r).isLt; omega⟩
  apex := by
    ext
    dsimp only
    rw [congrArg Fin.val P.apex]
    have := c.isLt
    simp only [Nat.add_zero]
    omega
  step r := by
    dsimp only
    have hstep_a : c.val + (r.val + 1) - h = c.val + r.val - h ∨
        c.val + (r.val + 1) - h = (c.val + r.val - h) + 1 := by omega
    rcases hstep_a with ha0 | ha1 <;> rcases P.step r with hb0 | hb1 <;> omega

private theorem pyrReachable_cut_witness {h D : Nat} :
    ∀ {C : Finset (Fin ((h + 1) * (h + 1)))},
      PyrReachable h D C →
      PyrCut h C →
      ∃ C' : Finset (Fin ((h + 1) * (h + 1))),
        C'.card ≤ D ∧ PyrCut h C' ∧
        ∃ c₀ : Fin (h + 1), pyrVar h ⟨h, Nat.lt_succ_self h⟩ c₀ ∈ C' ∧
          ¬ PyrCut h (C'.erase (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c₀)) := by
  intro C hr
  induction hr with
  | empty =>
    intro hcut
    let P0 : PyrPath h :=
      { col := fun _ => ⟨0, Nat.zero_lt_succ h⟩
        apex := rfl
        step := fun _ => Or.inl rfl }
    obtain ⟨r, hr⟩ := hcut P0
    simp at hr
  | @place_bottom C c hrc hcard ih =>
    intro hcut
    by_cases hprev : PyrCut h C
    · exact ih hprev
    · refine ⟨insert (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c) C, hcard, hcut, c,
        Finset.mem_insert_self _ _, fun hcutE => hprev fun P => ?_⟩
      obtain ⟨r, hr⟩ := hcutE P
      exact ⟨r, (Finset.mem_insert.mp (Finset.erase_subset _ _ hr)).resolve_left
        (Finset.ne_of_mem_erase hr)⟩
  | @place_prop C r c hc hrc h1 h2 _ ih =>
    intro hcut
    refine ih fun P => ?_
    obtain ⟨r₀, hr₀⟩ := hcut P
    rcases Finset.mem_insert.mp hr₀ with heq | hmem
    · obtain ⟨hr_eq, hc_eq⟩ := pyrVar_inj h heq
      have hr_val : r₀.val = r.val := congrArg Fin.val hr_eq
      have hr0_col : P.col ⟨r.val, by omega⟩ = c := by
        have : (⟨r.val, by omega⟩ : Fin (h + 1)) = r₀ := Fin.ext hr_val.symm
        rw [this]; exact hc_eq
      rcases P.step r with hst | hst
      · refine ⟨⟨r.val + 1, by omega⟩, ?_⟩
        have hcol : P.col ⟨r.val + 1, by omega⟩ = c := Fin.ext (by
          have : (P.col ⟨r.val, by omega⟩).val = c.val := congrArg Fin.val hr0_col
          omega)
        rw [hcol]; exact h1
      · refine ⟨⟨r.val + 1, by omega⟩, ?_⟩
        have hcol : P.col ⟨r.val + 1, by omega⟩ = ⟨c.val + 1, by omega⟩ := Fin.ext (by
          dsimp only
          have : (P.col ⟨r.val, by omega⟩).val = c.val := congrArg Fin.val hr0_col
          omega)
        rw [hcol]; exact h2
    · exact ⟨r₀, hmem⟩
  | remove hsub hrc ih =>
    intro hcut
    exact ih fun P => let ⟨r, hr⟩ := hcut P; ⟨r, hsub hr⟩

private theorem pyrCut_card_ge {h : Nat} {C : Finset (Fin ((h + 1) * (h + 1)))}
    (hcut : PyrCut h C) {c₀ : Fin (h + 1)} (hb₀ : pyrVar h ⟨h, Nat.lt_succ_self h⟩ c₀ ∈ C)
    (hnot : ¬ PyrCut h (C.erase (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c₀))) :
    h + 1 ≤ C.card := by
  classical
  have hexP : ∃ P : PyrPath h, ∀ r : Fin (h + 1),
      pyrVar h r (P.col r) ∉ C.erase (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c₀) := by
    by_contra hnone
    push Not at hnone
    exact hnot hnone
  obtain ⟨P, hP⟩ := hexP
  have hPh : P.col ⟨h, Nat.lt_succ_self h⟩ = c₀ := by
    obtain ⟨r, hr⟩ := hcut P
    have heq : pyrVar h r (P.col r) = pyrVar h ⟨h, Nat.lt_succ_self h⟩ c₀ := by
      by_contra hne
      exact hP r (Finset.mem_erase.mpr ⟨hne, hr⟩)
    obtain ⟨hreq, hceq⟩ := pyrVar_inj h heq
    have : r = ⟨h, Nat.lt_succ_self h⟩ := hreq
    subst this
    exact hceq
  have hwit : ∀ c : Fin (h + 1), ∃ v ∈ C,
      let rc := decodePyrVar h v
      (c.val < c₀.val → rc.2 = c ∧ rc.2.val < (P.col rc.1).val) ∧
      (c = c₀ → v = pyrVar h ⟨h, Nat.lt_succ_self h⟩ c₀) ∧
      (c₀.val < c.val → h ≤ c.val + rc.1.val ∧ (P.col rc.1).val < c.val + rc.1.val - h ∧
        rc.2.val = c.val + rc.1.val - h) := by
    intro c
    rcases lt_trichotomy c.val c₀.val with hlt | heq | hgt
    · obtain ⟨r, hr⟩ := hcut (pyrLeftPath h P c)
      have hgtP : c.val < (P.col r).val := by
        by_contra hle
        have hle' : (P.col r).val ≤ c.val := Nat.le_of_not_lt hle
        have hcol : (pyrLeftPath h P c).col r = P.col r :=
          Fin.ext (by dsimp [pyrLeftPath]; simp only [hle', ↓reduceIte])
        rw [hcol] at hr
        have hne : pyrVar h r (P.col r) ≠ pyrVar h ⟨h, Nat.lt_succ_self h⟩ c₀ := by
          intro he
          obtain ⟨hreq, _⟩ := pyrVar_inj h he
          have : r = ⟨h, Nat.lt_succ_self h⟩ := hreq
          subst this
          rw [hPh] at hle'
          omega
        exact hP r (Finset.mem_erase.mpr ⟨hne, hr⟩)
      have hcol : (pyrLeftPath h P c).col r = c :=
        Fin.ext (by dsimp [pyrLeftPath]; simp only [Nat.not_le.mpr hgtP, ↓reduceIte])
      rw [hcol] at hr
      refine ⟨pyrVar h r c, hr, ?_, fun hcc0 => False.elim (by rw [hcc0] at hlt; omega),
        fun h0c => False.elim (by omega)⟩
      intro _
      rw [decodePyrVar_pyrVar]
      exact ⟨rfl, hgtP⟩
    · have hceq : c = c₀ := Fin.ext heq
      subst hceq
      refine ⟨pyrVar h ⟨h, Nat.lt_succ_self h⟩ c, hb₀,
        fun h1 => False.elim (Nat.lt_irrefl _ h1),
        fun _ => rfl,
        fun h2 => False.elim (Nat.lt_irrefl _ h2)⟩
    · obtain ⟨r, hr⟩ := hcut (pyrRightPath h P c)
      have hgtP : (P.col r).val < c.val + r.val - h := by
        by_contra hle
        have hle' : c.val + r.val - h ≤ (P.col r).val := Nat.le_of_not_lt hle
        have hcol : (pyrRightPath h P c).col r = P.col r := by
          ext; simp [pyrRightPath, Nat.max_eq_right hle']
        rw [hcol] at hr
        have hne : pyrVar h r (P.col r) ≠ pyrVar h ⟨h, Nat.lt_succ_self h⟩ c₀ := by
          intro he
          obtain ⟨hreq, _⟩ := pyrVar_inj h he
          have : r = ⟨h, Nat.lt_succ_self h⟩ := hreq
          subst this
          rw [hPh] at hle'
          dsimp only at hle'
          omega
        exact hP r (Finset.mem_erase.mpr ⟨hne, hr⟩)
      have hsum_ge : h ≤ c.val + r.val := by
        by_contra hlt_s
        have hz : c.val + r.val - h = 0 := by omega
        omega
      have hcol : (pyrRightPath h P c).col r = ⟨c.val + r.val - h, by
          have := c.isLt; have := r.isLt; omega⟩ := by
        ext; simp [pyrRightPath, Nat.max_eq_left (Nat.le_of_lt hgtP)]
      rw [hcol] at hr
      refine ⟨pyrVar h r ⟨c.val + r.val - h, by have := c.isLt; have := r.isLt; omega⟩,
        hr, fun hlt' => False.elim (by omega),
        fun hcc0 => False.elim (by rw [hcc0] at hgt; omega), fun _ => ?_⟩
      rw [decodePyrVar_pyrVar]
      exact ⟨hsum_ge, hgtP, rfl⟩
  let witness : Fin (h + 1) → Fin ((h + 1) * (h + 1)) := fun c => Classical.choose (hwit c)
  have hwit_mem : ∀ c, witness c ∈ C := fun c => (Classical.choose_spec (hwit c)).1
  have hwit_inj : Function.Injective witness := by
    intro c₁ c₂ heq
    have hs1 := (Classical.choose_spec (hwit c₁)).2
    have hs2 := (Classical.choose_spec (hwit c₂)).2
    have hcw : Classical.choose (hwit c₁) = Classical.choose (hwit c₂) := heq
    rw [hcw] at hs1
    let rc := decodePyrVar h (witness c₂)
    rcases lt_trichotomy c₁.val c₀.val with h1l | h1e | h1g <;>
      rcases lt_trichotomy c₂.val c₀.val with h2l | h2e | h2g
    · exact (hs1.1 h1l).1.symm.trans (hs2.1 h2l).1
    · have h2eq : c₂ = c₀ := Fin.ext h2e
      have hv2 := hs2.2.1 h2eq
      have hrc : rc = (⟨h, Nat.lt_succ_self h⟩, c₀) := by
        dsimp [rc, witness]; rw [hv2, decodePyrVar_pyrVar]
      have hlt' := (hs1.1 h1l).2
      dsimp only [rc, witness] at hrc
      rw [hrc] at hlt'
      dsimp at hlt'
      rw [hPh] at hlt'
      omega
    · have hlt1 := (hs1.1 h1l).2
      have hgt2 := (hs2.2.2 h2g).2.1
      have hcol2 := (hs2.2.2 h2g).2.2
      omega
    · have h1eq : c₁ = c₀ := Fin.ext h1e
      have hv1 := hs1.2.1 h1eq
      have hrc : rc = (⟨h, Nat.lt_succ_self h⟩, c₀) := by
        dsimp [rc, witness]; rw [hv1, decodePyrVar_pyrVar]
      have hlt' := (hs2.1 h2l).2
      dsimp only [rc, witness] at hrc
      rw [hrc] at hlt'
      dsimp at hlt'
      rw [hPh] at hlt'
      omega
    · exact (Fin.ext h1e).trans (Fin.ext h2e).symm
    · have h1eq : c₁ = c₀ := Fin.ext h1e
      have hv1 := hs1.2.1 h1eq
      have hrc : rc = (⟨h, Nat.lt_succ_self h⟩, c₀) := by
        dsimp [rc, witness]; rw [hv1, decodePyrVar_pyrVar]
      have hgt2 := (hs2.2.2 h2g).2.1
      have hcol2 := (hs2.2.2 h2g).2.2
      dsimp only [rc, witness] at hrc
      rw [hrc] at hgt2 hcol2
      dsimp at hgt2 hcol2
      rw [hPh] at hgt2
      omega
    · have hgt1 := (hs1.2.2 h1g).2.1
      have hcol1 := (hs1.2.2 h1g).2.2
      have hlt2 := (hs2.1 h2l).2
      omega
    · have h2eq : c₂ = c₀ := Fin.ext h2e
      have hv2 := hs2.2.1 h2eq
      have hrc : rc = (⟨h, Nat.lt_succ_self h⟩, c₀) := by
        dsimp [rc, witness]; rw [hv2, decodePyrVar_pyrVar]
      have hcol1 := (hs1.2.2 h1g).2.2
      dsimp only [rc, witness] at hrc
      rw [hrc] at hcol1
      dsimp at hcol1
      omega
    · have hs1g := hs1.2.2 h1g
      have hs2g := hs2.2.2 h2g
      exact Fin.ext (by omega)
  have hcard : (Finset.univ.image witness).card = h + 1 := by
    rw [Finset.card_image_of_injective Finset.univ hwit_inj, Finset.card_fin]
  have hsub : Finset.univ.image witness ⊆ C := fun v hv => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
    exact hwit_mem c
  calc h + 1 = (Finset.univ.image witness).card := hcard.symm
    _ ≤ C.card := Finset.card_le_card hsub

private theorem pyrReachable_apex_le {h D : Nat} {C : Finset (Fin ((h + 1) * (h + 1)))}
    (hr : PyrReachable h D C) (h0 : pyrVar h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩ ∈ C) :
    h + 1 ≤ D := by
  have hcut : PyrCut h C := fun P => ⟨⟨0, Nat.zero_lt_succ h⟩, by rw [P.apex]; exact h0⟩
  obtain ⟨C', hC'd, hC'cut, _, hb₀, hnot⟩ := pyrReachable_cut_witness hr hcut
  exact le_trans (pyrCut_card_ge hC'cut hb₀ hnot) hC'd

@[irreducible] private noncomputable def pyrWeight (h D : Nat) (F : Type) [CommRing F]
    (S : Finset (Fin ((h + 1) * (h + 1)))) : F :=
  letI := Classical.propDecidable
  if PyrReachable h D S then 1 else 0

private theorem pyrWeight_pos (h D : Nat) (F : Type) [CommRing F]
    {S : Finset (Fin ((h + 1) * (h + 1)))} (hr : PyrReachable h D S) :
    pyrWeight h D F S = 1 := by
  unfold pyrWeight
  simp [hr]

private theorem pyrWeight_neg (h D : Nat) (F : Type) [CommRing F]
    {S : Finset (Fin ((h + 1) * (h + 1)))} (hnr : ¬ PyrReachable h D S) :
    pyrWeight h D F S = 0 := by
  unfold pyrWeight
  simp [hnr]

@[irreducible] private noncomputable def pyrEval (h D : Nat) (F : Type) [CommRing F]
    (p : MvPolynomial (Fin ((h + 1) * (h + 1))) F) : F :=
  ∑ e ∈ p.support, p.coeff e * pyrWeight h D F e.support

private theorem pyrEval_eq_sum_subset (h D : Nat) (F : Type) [CommRing F]
    (p : MvPolynomial (Fin ((h + 1) * (h + 1))) F)
    {S : Finset (Fin ((h + 1) * (h + 1)) →₀ Nat)} (hsub : p.support ⊆ S) :
    pyrEval h D F p =
      ∑ e ∈ S, p.coeff e * pyrWeight h D F e.support := by
  unfold pyrEval
  apply Finset.sum_subset hsub
  intro e _ he
  have h0 : p.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
  rw [h0, zero_mul]

private theorem pyrEval_add (h D : Nat) (F : Type) [CommRing F]
    (p q : MvPolynomial (Fin ((h + 1) * (h + 1))) F) :
    pyrEval h D F (p + q) = pyrEval h D F p + pyrEval h D F q := by
  rw [pyrEval_eq_sum_subset h D F (p + q) MvPolynomial.support_add,
      pyrEval_eq_sum_subset h D F p Finset.subset_union_left,
      pyrEval_eq_sum_subset h D F q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]

private theorem pyrEval_sub (h D : Nat) (F : Type) [CommRing F]
    (p q : MvPolynomial (Fin ((h + 1) * (h + 1))) F) :
    pyrEval h D F (p - q) = pyrEval h D F p - pyrEval h D F q := by
  have h1 : pyrEval h D F ((p - q) + q) = pyrEval h D F p := by simp
  rw [pyrEval_add] at h1
  exact eq_sub_of_add_eq h1

private theorem pyrEval_one (h D : Nat) (F : Type) [CommRing F] :
    pyrEval h D F 1 = 1 := by
  have hsub : (1 : MvPolynomial (Fin ((h + 1) * (h + 1))) F).support ⊆ ({0} : Finset _) := by
    rw [MvPolynomial.one_def]
    exact MvPolynomial.support_monomial_subset
  rw [pyrEval_eq_sum_subset h D F 1 hsub, Finset.sum_singleton]
  simp [pyrWeight_pos h D F PyrReachable.empty]

private theorem pyrEval_zero (h D : Nat) (F : Type) [CommRing F] :
    pyrEval h D F 0 = 0 := by
  unfold pyrEval
  simp

private theorem pyrEval_monomial (h D : Nat) (F : Type) [CommRing F]
    (e : Fin ((h + 1) * (h + 1)) →₀ Nat) (c : F) :
    pyrEval h D F (MvPolynomial.monomial e c) = c * pyrWeight h D F e.support := by
  by_cases hc : c = 0
  · subst hc; simp [pyrEval_zero]
  · unfold pyrEval
    simp [hc, MvPolynomial.coeff_monomial]

private theorem support_card_le_totalDegree_monomial {V : Type*} {F : Type} [CommRing F]
    {q : MvPolynomial V F} {e : V →₀ Nat} (he : e ∈ q.support) :
    e.support.card ≤ q.totalDegree := by
  have h1 : e.support.card ≤ e.sum fun _ k => k := by
    rw [Finset.card_eq_sum_ones, Finsupp.sum]
    exact Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  exact le_trans h1 (MvPolynomial.le_totalDegree he)

private theorem support_add_single_one {V : Type*} [DecidableEq V] (e : V →₀ Nat) (v : V) :
    (e + Finsupp.single v 1).support = insert v e.support := by
  ext w
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
  by_cases hw : w = v
  · subst hw; simp [Finsupp.single_eq_same]
  · simp [hw]

private theorem support_add_single_two {V : Type*} [DecidableEq V] (e : V →₀ Nat) (v : V) :
    (e + Finsupp.single v 2).support = insert v e.support := by
  ext w
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
  by_cases hw : w = v
  · subst hw; simp [Finsupp.single_eq_same]
  · simp [hw]

private theorem pyrEval_mul_bool_zero (h D : Nat) (F : Type) [CommRing F]
    (q : MvPolynomial (Fin ((h + 1) * (h + 1))) F) (v : Fin ((h + 1) * (h + 1))) :
    pyrEval h D F (q * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 0 := by
  have hsum : q * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) =
      ∑ e ∈ q.support,
        (MvPolynomial.monomial (e + Finsupp.single v 2) (q.coeff e) -
         MvPolynomial.monomial (e + Finsupp.single v 1) (q.coeff e)) := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_sub, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one,
      two_nsmul, ← Finsupp.single_add]
  rw [hsum]
  induction q.support using Finset.induction with
  | empty => simp [pyrEval_zero]
  | @insert e s hes ih =>
    rw [Finset.sum_insert hes, pyrEval_add, ih, add_zero, pyrEval_sub,
      pyrEval_monomial, pyrEval_monomial, support_add_single_two, support_add_single_one, sub_self]

private theorem pyrEval_mul_bottom_zero (h D : Nat) (F : Type) [CommRing F]
    (q : MvPolynomial (Fin ((h + 1) * (h + 1))) F) (c : Fin (h + 1))
    (hdeg : q.totalDegree + 1 ≤ D) :
    pyrEval h D F (q * (1 - MvPolynomial.X (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c))) = 0 := by
  let b := pyrVar h ⟨h, Nat.lt_succ_self h⟩ c
  have hsum : q * (1 - MvPolynomial.X b) =
      ∑ e ∈ q.support,
        (MvPolynomial.monomial e (q.coeff e) -
         MvPolynomial.monomial (e + Finsupp.single b 1) (q.coeff e)) := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_sub, mul_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hsum]
  suffices hs : ∀ s : Finset (Fin ((h + 1) * (h + 1)) →₀ Nat),
      (∀ e ∈ s, e ∈ q.support) →
      pyrEval h D F (∑ e ∈ s,
        (MvPolynomial.monomial e (q.coeff e) -
         MvPolynomial.monomial (e + Finsupp.single b 1) (q.coeff e))) = 0 from
    hs q.support (fun _ h => h)
  intro s hs
  induction s using Finset.induction with
  | empty => simp [pyrEval_zero]
  | @insert e s' hes ih =>
    rw [Finset.sum_insert hes, pyrEval_add,
      ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)), add_zero,
      pyrEval_sub, pyrEval_monomial, pyrEval_monomial, support_add_single_one]
    have he_card : e.support.card ≤ D - 1 := by
      have := support_card_le_totalDegree_monomial (hs e (Finset.mem_insert_self _ _))
      omega
    have hins_card : (insert b e.support).card ≤ D :=
      Nat.le_trans (Finset.card_insert_le b e.support) (by omega)
    have hiff : PyrReachable h D e.support ↔ PyrReachable h D (insert b e.support) :=
      ⟨fun hr => PyrReachable.place_bottom c hr hins_card,
       fun hr => PyrReachable.remove (Finset.subset_insert _ _) hr⟩
    by_cases hreach : PyrReachable h D e.support
    · rw [pyrWeight_pos h D F hreach, pyrWeight_pos h D F (hiff.mp hreach), sub_self]
    · have hnr : ¬ PyrReachable h D (insert b e.support) := fun hr => hreach (hiff.mpr hr)
      rw [pyrWeight_neg h D F hreach, pyrWeight_neg h D F hnr, sub_self]

private theorem pyrEval_mul_apex_zero (h D : Nat) (F : Type) [CommRing F]
    (q : MvPolynomial (Fin ((h + 1) * (h + 1))) F) (hD : D ≤ h) (_hdeg : q.totalDegree + 1 ≤ D) :
    pyrEval h D F (q * MvPolynomial.X (pyrVar h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩)) = 0 := by
  let v0 := pyrVar h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩
  have hsum : q * MvPolynomial.X v0 =
      ∑ e ∈ q.support, MvPolynomial.monomial (e + Finsupp.single v0 1) (q.coeff e) := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hsum]
  induction q.support using Finset.induction with
  | empty => simp [pyrEval_zero]
  | @insert e s' hes ih =>
    rw [Finset.sum_insert hes, pyrEval_add, ih, add_zero, pyrEval_monomial, support_add_single_one]
    have hnr : ¬ PyrReachable h D (insert v0 e.support) := fun hr => by
      have hle := pyrReachable_apex_le hr (Finset.mem_insert_self _ _)
      omega
    simp [pyrWeight_neg h D F hnr]

private theorem pyrEval_mul_prop_zero (h D : Nat) (F : Type) [CommRing F]
    (q : MvPolynomial (Fin ((h + 1) * (h + 1))) F)
    (r : Fin h) (c : Fin (h + 1)) (hc : c.val ≤ r.val)
    (hdeg : q.totalDegree + 3 ≤ D) :
    let u := pyrVar h ⟨r.val + 1, by omega⟩ c
    let v := pyrVar h ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
    let w := pyrVar h ⟨r.val, by omega⟩ c
    pyrEval h D F (q * (MvPolynomial.X u * MvPolynomial.X v * (1 - MvPolynomial.X w))) = 0 := by
  intro u v w
  have hsum : q * (MvPolynomial.X u * MvPolynomial.X v * (1 - MvPolynomial.X w)) =
      ∑ e ∈ q.support,
        (MvPolynomial.monomial (e + Finsupp.single u 1 + Finsupp.single v 1) (q.coeff e) -
         MvPolynomial.monomial (e + Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)
           (q.coeff e)) := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_sub, mul_one, mul_sub]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc]
  rw [hsum]
  suffices hs : ∀ s : Finset (Fin ((h + 1) * (h + 1)) →₀ Nat),
      (∀ e ∈ s, e ∈ q.support) →
      pyrEval h D F (∑ e ∈ s,
        (MvPolynomial.monomial (e + Finsupp.single u 1 + Finsupp.single v 1) (q.coeff e) -
         MvPolynomial.monomial (e + Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1)
           (q.coeff e))) = 0 from
    hs q.support (fun _ h => h)
  intro s hs
  induction s using Finset.induction with
  | empty => simp [pyrEval_zero]
  | @insert e s' hes ih =>
    rw [Finset.sum_insert hes, pyrEval_add,
      ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)), add_zero,
      pyrEval_sub, pyrEval_monomial, pyrEval_monomial]
    simp only [support_add_single_one]
    let S₁ := insert v (insert u e.support)
    have he_card : e.support.card ≤ D - 3 := by
      have := support_card_le_totalDegree_monomial (hs e (Finset.mem_insert_self _ _))
      omega
    have hS1_card : S₁.card ≤ D - 1 := by
      have c1 := Finset.card_insert_le u e.support
      have c2 := Finset.card_insert_le v (insert u e.support)
      have hc2 : S₁.card ≤ (insert u e.support).card + 1 := c2
      omega
    have hS2_card : (insert w S₁).card ≤ D :=
      Nat.le_trans (Finset.card_insert_le w S₁) (by omega)
    have hiff : PyrReachable h D S₁ ↔ PyrReachable h D (insert w S₁) :=
      ⟨fun hr => PyrReachable.place_prop r c hc hr
         (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
         (Finset.mem_insert_self _ _) hS2_card,
       fun hr => PyrReachable.remove (Finset.subset_insert _ _) hr⟩
    by_cases hreach : PyrReachable h D S₁
    · simp [S₁, pyrWeight_pos h D F hreach, pyrWeight_pos h D F (hiff.mp hreach)]
    · have hnr : ¬ PyrReachable h D (insert w S₁) := fun hr => hreach (hiff.mpr hr)
      simp [S₁, pyrWeight_neg h D F hreach, pyrWeight_neg h D F hnr]

private theorem totalDegree_ge_one_of_X {V : Type*} [DecidableEq V] {F : Type}
    [CommRing F] [Nontrivial F] (v : V) :
    1 ≤ (MvPolynomial.X v : MvPolynomial V F).totalDegree := by
  have hmem : Finsupp.single v 1 ∈ (MvPolynomial.X v : MvPolynomial V F).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X]
    simp
  have hsum : (Finsupp.single v 1 : V →₀ Nat).sum (fun _ k => k) = 1 := by simp
  rw [← hsum]
  exact MvPolynomial.le_totalDegree hmem

private theorem mvPoly_coeff_sub {V : Type*} {F : Type} [CommRing F]
    (p q : MvPolynomial V F) (e : V →₀ Nat) :
    (p - q).coeff e = p.coeff e - q.coeff e := by
  have h : ((p - q) + q).coeff e = p.coeff e := by simp
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
  exact eq_sub_of_add_eq h

private theorem totalDegree_ge_one_of_one_sub_X {V : Type*} [DecidableEq V] {F : Type}
    [CommRing F] [Nontrivial F] (v : V) :
    1 ≤ (1 - MvPolynomial.X v : MvPolynomial V F).totalDegree := by
  have hmem : Finsupp.single v 1 ∈ (1 - MvPolynomial.X v : MvPolynomial V F).support := by
    rw [MvPolynomial.mem_support_iff, mvPoly_coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_X]
    have hne : (0 : V →₀ Nat) ≠ Finsupp.single v 1 := Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
    simp [hne]
  have hsum : (Finsupp.single v 1 : V →₀ Nat).sum (fun _ k => k) = 1 := by simp
  rw [← hsum]
  exact MvPolynomial.le_totalDegree hmem

private theorem totalDegree_ge_three_of_prop {V : Type*} [DecidableEq V] {F : Type}
    [CommRing F] [Nontrivial F] {u v w : V} (_huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    3 ≤ (MvPolynomial.X u * MvPolynomial.X v * (1 - MvPolynomial.X w) :
      MvPolynomial V F).totalDegree := by
  let e : V →₀ Nat := Finsupp.single u 1 + Finsupp.single v 1 + Finsupp.single w 1
  have hsum : e.sum (fun _ k => k) = 3 := by
    simp only [e]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  have hp : (MvPolynomial.X u * MvPolynomial.X v * (1 - MvPolynomial.X w) : MvPolynomial V F) =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 -
      MvPolynomial.monomial e 1 := by
    rw [mul_sub, mul_one]
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    rfl
  have hne : (Finsupp.single u 1 + Finsupp.single v 1) ≠ e := by
    intro h
    have hw := congrArg (fun f => f w) h
    simp [e, huw.symm, hvw.symm] at hw
  have hmem : e ∈ (MvPolynomial.X u * MvPolynomial.X v * (1 - MvPolynomial.X w) :
      MvPolynomial V F).support := by
    rw [hp, MvPolynomial.mem_support_iff, mvPoly_coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp [hne]
  exact hsum ▸ MvPolynomial.le_totalDegree hmem

private theorem pyr_ns_axTerm_zero (F : Type) [CommRing F] [Nontrivial F] (h : Nat)
    (π : NSProof F (cnfToPolySystem F (pyrCNF h))) (hD : π.degree ≤ h)
    (j : Fin (cnfToPolySystem F (pyrCNF h)).length) :
    pyrEval h π.degree F
      (SparsePoly.evalHom MvPolynomial.C
          (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) MvPolynomial.X *
        AlgCircuit.evalHom MvPolynomial.C
          ((cnfToPolySystem F (pyrCNF h)).get j) MvPolynomial.X) = 0 := by
  let q := sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))
  by_cases hq0 : q = 0
  · change pyrEval h π.degree F (q * ((cnfToPolySystem F (pyrCNF h)).get j).toMvPoly) = 0
    rw [hq0, zero_mul, pyrEval_zero]
  · have ha_mem : (cnfToPolySystem F (pyrCNF h)).get j ∈ cnfToPolySystem F (pyrCNF h) :=
      List.get_mem _ j
    obtain ⟨cl, hcl, hcl_eq⟩ := List.mem_map.mp ha_mem
    have ha_eq : ((cnfToPolySystem F (pyrCNF h)).get j).toMvPoly = (clauseToCircuit F cl).toMvPoly :=
      congrArg AlgCircuit.toMvPoly hcl_eq.symm
    have hnz_get : ∀ {x : AlgCircuit F ((h + 1) * (h + 1))},
        x = (cnfToPolySystem F (pyrCNF h)).get j → (clauseToCircuit F cl).toMvPoly ≠ 0 →
        x.toMvPoly ≠ 0 := by
      intro x hx hc; rw [hx, ha_eq]; exact hc
    let xs := cnfToPolySystem F (pyrCNF h)
    have hget' : xs.get j = xs[j.val]'j.isLt := by simp
    change pyrEval h π.degree F (q * (xs.get j).toMvPoly) = 0
    dsimp only [pyrCNF] at hcl
    rcases List.mem_append.mp hcl with hba | hp
    · rcases List.mem_append.mp hba with hb | ha'
      · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
        have hmv : (clauseToCircuit F (pyrBottomClause h c)).toMvPoly =
            1 - MvPolynomial.X (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c) := by
          dsimp only [AlgCircuit.toMvPoly]
          rw [evalHom_clauseToCircuit]
          simp [pyrBottomClause]
        have hnz : (clauseToCircuit F (pyrBottomClause h c)).toMvPoly ≠ 0 := by
          have hd := totalDegree_ge_one_of_one_sub_X (F := F) (pyrVar h ⟨h, Nat.lt_succ_self h⟩ c)
          rw [← hmv] at hd
          intro hz; rw [hz] at hd; simp at hd
        have hdeg := π.axDeg_le_degree j hq0 (hnz_get (by simp) hnz)
        have h1 : 1 ≤ (clauseToCircuit F (pyrBottomClause h c)).toMvPoly.totalDegree := by
          rw [hmv]; exact totalDegree_ge_one_of_one_sub_X _
        rw [ha_eq, hmv]
        exact pyrEval_mul_bottom_zero h π.degree F q c
          (by
            dsimp only [q]
            have hdeg' : (sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))).totalDegree +
                (xs.get j).toMvPoly.totalDegree ≤ π.degree := by
              rw [hget']; exact hdeg
            rw [ha_eq] at hdeg'
            omega)
      · simp only [List.mem_singleton] at ha'
        subst ha'
        have hmv : (clauseToCircuit F (pyrApexClause h)).toMvPoly =
            MvPolynomial.X (pyrVar h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩) := by
          dsimp only [AlgCircuit.toMvPoly]
          rw [evalHom_clauseToCircuit]
          simp [pyrApexClause]
        have hnz : (clauseToCircuit F (pyrApexClause h)).toMvPoly ≠ 0 := by
          have hd := totalDegree_ge_one_of_X (F := F)
            (pyrVar h ⟨0, Nat.zero_lt_succ h⟩ ⟨0, Nat.zero_lt_succ h⟩)
          rw [← hmv] at hd
          intro hz; rw [hz] at hd; simp at hd
        have hdeg := π.axDeg_le_degree j hq0 (hnz_get (by simp) hnz)
        have h1 : 1 ≤ (clauseToCircuit F (pyrApexClause h)).toMvPoly.totalDegree := by
          rw [hmv]; exact totalDegree_ge_one_of_X _
        rw [ha_eq, hmv]
        exact pyrEval_mul_apex_zero h π.degree F q hD
          (by
            dsimp only [q]
            have hdeg' : (sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))).totalDegree +
                (xs.get j).toMvPoly.totalDegree ≤ π.degree := by
              rw [hget']; exact hdeg
            rw [ha_eq] at hdeg'
            omega)
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp hp
      obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hr
      by_cases hcr : c.val ≤ r.val
      · simp only [hcr, ↓reduceDIte, List.mem_singleton] at hc
        subst hc
        let u := pyrVar h ⟨r.val + 1, by omega⟩ c
        let v := pyrVar h ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
        let w := pyrVar h ⟨r.val, by omega⟩ c
        have huv : u ≠ v := fun heq => by
          have := (pyrVar_inj h heq).2
          have := congrArg Fin.val this
          dsimp at this; omega
        have huw : u ≠ w := fun heq => by
          have := (pyrVar_inj h heq).1
          have := congrArg Fin.val this
          dsimp at this; omega
        have hvw : v ≠ w := fun heq => by
          have := (pyrVar_inj h heq).1
          have := congrArg Fin.val this
          dsimp at this; omega
        have hmv : (clauseToCircuit F (pyrPropClause h r c hcr)).toMvPoly =
            MvPolynomial.X u * MvPolynomial.X v * (1 - MvPolynomial.X w) := by
          dsimp only [AlgCircuit.toMvPoly]
          rw [evalHom_clauseToCircuit]
          simp [pyrPropClause, u, v, w, mul_assoc]
        have h3 : 3 ≤ (clauseToCircuit F (pyrPropClause h r c hcr)).toMvPoly.totalDegree := by
          rw [hmv]; exact totalDegree_ge_three_of_prop huv huw hvw
        have hnz : (clauseToCircuit F (pyrPropClause h r c hcr)).toMvPoly ≠ 0 := by
          intro hz; rw [hz] at h3; simp at h3
        have hdeg := π.axDeg_le_degree j hq0 (hnz_get (by simp) hnz)
        rw [ha_eq, hmv]
        exact pyrEval_mul_prop_zero h π.degree F q r c hcr
          (by
            dsimp only [q]
            have hdeg' : (sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))).totalDegree +
                (xs.get j).toMvPoly.totalDegree ≤ π.degree := by
              rw [hget']; exact hdeg
            rw [ha_eq] at hdeg'
            omega)
      · simp [hcr] at hc

private theorem pyr_ns_finish (F : Type) [CommRing F] [Nontrivial F] (h D : Nat)
    (axs : List (AlgCircuit F ((h + 1) * (h + 1))))
    (axPolys : List (SparsePoly F ((h + 1) * (h + 1))))
    (hlen : axPolys.length = axs.length)
    (boolPolys : Fin ((h + 1) * (h + 1)) → SparsePoly F ((h + 1) * (h + 1)))
    (hsum1 : ((List.finRange axs.length).map fun j =>
        SparsePoly.evalHom MvPolynomial.C (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) MvPolynomial.X *
          AlgCircuit.evalHom MvPolynomial.C (axs[j.val]'j.isLt) MvPolynomial.X).sum +
      ((List.finRange ((h + 1) * (h + 1))).map fun i =>
        SparsePoly.evalHom MvPolynomial.C (boolPolys i) MvPolynomial.X *
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum = 1)
    (hax : ∀ j : Fin axs.length, pyrEval h D F
        (SparsePoly.evalHom MvPolynomial.C (axPolys[j.val]'(by rw [hlen]; exact j.isLt)) MvPolynomial.X *
          AlgCircuit.evalHom MvPolynomial.C (axs[j.val]'j.isLt) MvPolynomial.X) = 0) :
    False := by
  have hsum := congrArg (pyrEval h D F) hsum1
  rw [pyrEval_one, pyrEval_add] at hsum
  have hmap_sum : ∀ {ι : Type 0} (xs : List ι) (f : ι → MvPolynomial (Fin ((h + 1) * (h + 1))) F),
      (∀ x ∈ xs, pyrEval h D F (f x) = 0) →
      pyrEval h D F (xs.map f).sum = 0 := by
    intro ι xs f hf
    induction xs with
    | nil => simp [pyrEval_zero]
    | cons x rest ih =>
      rw [List.map_cons, List.sum_cons, pyrEval_add,
        hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)), zero_add]
  have hcomb : ∀ {a b : F}, a + b = 1 → a = 0 → b = 0 → (0 : F) = 1 := fun hab ha hb => by
    rw [ha, hb] at hab
    simp only [zero_add] at hab
    exact hab
  refine zero_ne_one (hcomb hsum ?_ ?_)
  · exact hmap_sum _ _ (fun j _ => hax j)
  · exact hmap_sum _ _
      (fun i _ => pyrEval_mul_bool_zero h D F (SparsePoly.evalHom MvPolynomial.C (boolPolys i) MvPolynomial.X) i)

/-- **Arbitrary-Ring `Ω(h)` Nullstellensatz Degree Lower Bound on `pyrCNF h`:**
Over EVERY nontrivial commutative ring `F`, any Nullstellensatz refutation
`π : NSProof F (cnfToPolySystem F (pyrCNF h))` has formal degree at least `h + 1`. -/
theorem pyr_ns_degree_lower_bound (F : Type) [CommRing F] [Nontrivial F] (h : Nat)
    (π : NSProof F (cnfToPolySystem F (pyrCNF h))) :
    h + 1 ≤ π.degree := by
  by_contra hlt
  have hD : π.degree ≤ h := Nat.le_of_not_lt hlt
  let axs := cnfToPolySystem F (pyrCNF h)
  refine pyr_ns_finish F h π.degree axs π.axPolys π.axLen π.boolPolys
    (π.sum_eq_one MvPolynomial.C MvPolynomial.X) fun j => ?_
  have hget : axs.get j = axs[j.val]'j.isLt := by simp
  change pyrEval h π.degree F _ = 0
  rw [← hget]
  exact pyr_ns_axTerm_zero F h π hD j

/-- Every decision-tree reduction from `pyrSearchProblem h` to `modPCountProblem p m` for a prime
`p` obeys `h ≤ (p + 1) * qd + sd + 4`. -/
theorem pyr_not_queryRed_to_modPCount {p m h qd sd : Nat} (hp : Nat.Prime p)
    (r : QueryReduces qd sd (pyrSearchProblem h) (modPCountProblem p m hp.two_le)) :
    h ≤ (p + 1) * qd + sd + 4 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨π, hdeg⟩ := cnf_queryRed_to_modPCount_yields_ns_deg hp.two_le (pyrCNF_unsat h) r
  have hlb := pyr_ns_degree_lower_bound (ZMod p) h π
  have hmw := pyrCNF_maxWidth_le_3 h
  omega

/-- **Unconditional Black-Box Separation `pyrSearchProblem ∉ InPPAP p` (`PLS ⊈ PPA_p` for Every Prime `p`):** -/
theorem pyr_not_in_ppap {p : Nat} (hp : Nat.Prime p) :
    ¬ InPPAP p hp.two_le pyrSearchProblem := by
  intro ⟨c, k, hck⟩
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 2 ((p + 2) * c + 4) k (by omega)
  let h := max N₀ 8
  obtain ⟨m, _, ⟨r⟩⟩ := hck h
  have hle := pyr_not_queryRed_to_modPCount hp r
  have hlt := hN₀ h (le_max_left _ _)
  let L := (Nat.log 2 (h + 2) + 1) ^ k
  have hlog : 1 ≤ L := Nat.one_le_pow k _ (Nat.le_add_left 1 _)
  have hdiv : h / 2 ≤ h := Nat.div_le_self h 2
  have hmul : (p + 1) * (c * L) + c * L + 4 ≤ ((p + 2) * c + 4) * L := by
    have : 4 ≤ 4 * L := by omega
    calc (p + 1) * (c * L) + c * L + 4
        ≤ (p + 1) * c * L + c * L + 4 * L := by
          have : (p + 1) * (c * L) = (p + 1) * c * L := by ring
          omega
      _ = ((p + 2) * c + 4) * L := by ring
  change h ≤ (p + 1) * (c * L) + c * L + 4 at hle
  change ((p + 2) * c + 4) * L < h / 2 at hlt
  omega

/-- Unconditional black-box separation `pyrSearchProblem ∉ InPPA` (`PLS ⊈ PPA`). -/
theorem pyr_not_in_ppa : ¬ InPPA pyrSearchProblem := by
  intro hppa
  rw [ppa_eq_ppa2] at hppa
  exact pyr_not_in_ppap Nat.prime_two hppa

/-- Unconditional black-box separation `pyrSearchProblem ∉ InPPAD` (`PLS ⊈ PPAD`). -/
theorem pyr_not_in_ppad : ¬ InPPAD pyrSearchProblem :=
  fun hppad => pyr_not_in_ppa (ppad_subset_ppa hppad)

end PNP.BCEIPTFNP
