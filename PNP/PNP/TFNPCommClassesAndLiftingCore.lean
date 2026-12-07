/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GPWQueryToCommLiftingTheorem
import PNP.CommunicationComplexityClassesCore
import PNP.BCEIPBlackBoxTFNPSeparations
import PNP.MonotoneCircuitFromResolutionLB

/-!
# `TFNP^{cc}` Communication Search Classes, `SOPL`, and `Ind_{M^5}` Lifting

This module formalizes total two-party communication search problems (`CommTFNPProblem`,
`CommTFNPFamily`) and the `TFNP^{cc}` subclass hierarchy following Göös, Hollender, Jain, Maystre,
Pires, Robere, and Tao (*J. ACM* 71(4), 2024, `doi:10.1145/3663758`; *FOCS* 2022,
`doi:10.1109/focs54457.2022.00111`) and Göös, Kamath, Pitassi, and Watson (*Comput. Complex.*
27(2):245–304, 2018, `doi:10.1007/s00037-018-0175-5`):

1. **Communication Total Search Classes (`InFPcc`, `InPLScc`, `InPPADcc`, `InPPADScc`, `InPPAcc`,
   `InPPAPcc`, `InPPPcc`, `InSOPLcc`):**
   - Defines `CommToQueryReduces qCost sCost P Q` using unrestricted two-party deterministic
     protocols `DetCommProtocol P.X P.Y Q.Ans` and `DetCommProtocol P.X P.Y P.Sol`.
   - Defines `soplProblem` (Sink-of-Potential-Line) with choice-free totality (`sopl_total`),
     `(4, 0)`-query reductions `SOPL ≤ PPADS` and `SOPL ≤ PLS`, and proves all canonical
     `TFNP^{cc}` inclusion chains (`FP^{cc} ⊆ SOPL^{cc} ⊆ PPADS^{cc} ∩ PLS^{cc}`,
     `PPAD^{cc} ⊆ PPADS^{cc} ⊆ PPP^{cc}`, `PPAD^{cc} ⊆ PPA^{cc} = PPA_2^{cc}`, `PWPP^{cc} ⊆ PPP^{cc}`).
2. **`Ind_{M^5}` Lifting of `QueryTFNPProblem` & Unconditional Upper-Bound Lifting:**
   - Constructs a uniform `BoolQueryEncoding` for every canonical finite-oracle `QueryTFNPProblem`
     (`EndOfLine`, `SinkOfLine`, `Lonely`, `ModPCount`, `Pigeon`, `Iter`, `SoD`, `PyrSearch`,
     `GridTseitinModQ`, `SOPL`).
   - Proves upper-bound lifting: `PolylogReduces F Q_C` lifts along `Ind_{M^5}` to `In*cc` for
     every `TFNP^{cc}` class.
3. **Unconditional `FP^{cc}` & Unrestricted `PLS^{cc}` Lower Bounds + `gpw_lifting_rel` Pentagram:**
   - Lifts deterministic `FP^{cc}` lower bounds unconditionally via
     `GPWQueryToCommLiftingTheorem.gpw_lifting_rel` (`1 ≤ n`, `256 * n ≤ M`).
   - Compiles arbitrary unrestricted `InPLScc` reductions on `liftedSearchCNF (phpCNF n) (M^5)`
     directly into `RectDAG`s of size `2^{polylog(n)}` and applies
     `liftedPHP_rectDAG_and_monotoneCircuit_exp_lb` to prove `liftedPHPCommFamily ∉ InPLScc`.
   - Proves direct `gpw_lifting_rel` (`1 ≤ n`, `256 * n ≤ M`) lifting for query-factored
     (`Ind`-oblivious) `TFNP^{cc}` reductions, lifting the entire `BCEIPBlackBoxTFNPSeparations`
     pentagram (`PPAD ⊊ PPADS ⊊ PPP`, `PLS ⋈ {PPAD, PPADS, PPA, PPP}`, `PPA_p ⋈ PPA_q`),
     alongside unconditional `In*cc` membership and `∉ InFPcc` for all lifted witnesses.

Prior-art attribution: complements white-box `TFNP` formalizations in
`https://github.com/cslib-community/cslib-frontier` (`TFNP/*`) and
`https://github.com/google-deepmind/formal-papers` (`PPAD.lean`).

## References

- Mika Göös, Alexandros Hollender, Siddhartha Jain, Gilbert Maystre, William Pires, Robert
  Robere, and Ran Tao (2024), *Separations in proof complexity and TFNP*, *J. ACM* 71(4),
  `doi:10.1145/3663758` (conf. *FOCS* 2022, `doi:10.1109/focs54457.2022.00111`).
- Mika Göös, Pritish Kamath, Toniann Pitassi, and Thomas Watson (2018), *Query-to-communication
  lifting for BPP*, *Comput. Complex.* 27(2):245–304, `doi:10.1007/s00037-018-0175-5`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2459, `doi:10.1137/16M1082007`.
-/

set_option autoImplicit false

namespace PNP.TFNPCommClassesAndLiftingCore

open PNP.FiniteSearch (Assignment)
open PNP.QueryTFNP
open PNP.BCEIPTFNP
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.GGKSResolutionLifting (indAssign liftedSearchCNF)
open PNP.DeterministicQueryLiftingCore
open PNP.GPWQueryToCommLiftingTheorem
open PNP.CommunicationComplexityClassesCore (PolylogCost polylogBase)
open PNP.PigeonholeTreeResolution (CNF Clause phpCNF phpCNF_unsat)
open PNP.RectangleDAGCore (Rect RectDAG RectDAGNode)
open PNP.QueryTFNPBridge (cnfSearchProblem)
open PNP.MonotoneCircuitFromResolutionLB (liftedPHP_rectDAG_and_monotoneCircuit_exp_lb)

/-! ## Section 1: Protocol Composition & Communication Total Search Problems (`CommTFNPProblem`) -/

/-- Sequential composition of deterministic two-party communication protocols: run `p`, then
branch on its output using continuation `cont`. -/
def detCommBind {X Y α β : Type} :
    DetCommProtocol X Y α → (α → DetCommProtocol X Y β) → DetCommProtocol X Y β
  | .leaf a, cont => cont a
  | .alice f l r, cont => .alice f (detCommBind l cont) (detCommBind r cont)
  | .bob g l r, cont => .bob g (detCommBind l cont) (detCommBind r cont)

/-- Evaluating `detCommBind p cont` on `(x, y)` passes `p.eval x y` into `cont`. -/
@[simp]
theorem detCommBind_eval {X Y α β : Type} (p : DetCommProtocol X Y α)
    (cont : α → DetCommProtocol X Y β) (x : X) (y : Y) :
    (detCommBind p cont).eval x y = (cont (p.eval x y)).eval x y := by
  induction p with
  | leaf _ => rfl
  | alice f l r ihL ihR =>
    dsimp only [detCommBind, DetCommProtocol.eval]
    cases f x <;> simp [ihL, ihR]
  | bob g l r ihL ihR =>
    dsimp only [detCommBind, DetCommProtocol.eval]
    cases g y <;> simp [ihL, ihR]

/-- Communication cost of `detCommBind p cont` is at most `p.ccCost + d` whenever every
continuation branch has cost `≤ d`. -/
theorem detCommBind_ccCost_le {X Y α β : Type} (p : DetCommProtocol X Y α)
    (cont : α → DetCommProtocol X Y β) (d : Nat) (hd : ∀ a, (cont a).ccCost ≤ d) :
    (detCommBind p cont).ccCost ≤ p.ccCost + d := by
  induction p with
  | leaf a => simpa [detCommBind, DetCommProtocol.ccCost] using hd a
  | alice _ _ _ ihL ihR =>
    dsimp only [detCommBind, DetCommProtocol.ccCost]
    omega
  | bob _ _ _ ihL ihR =>
    dsimp only [detCommBind, DetCommProtocol.ccCost]
    omega

/-- Map a function `g` over the leaves of a `DetCommProtocol` without changing cost. -/
def detCommMap {X Y α β : Type} (g : α → β) :
    DetCommProtocol X Y α → DetCommProtocol X Y β
  | .leaf a => .leaf (g a)
  | .alice f l r => .alice f (detCommMap g l) (detCommMap g r)
  | .bob h l r => .bob h (detCommMap g l) (detCommMap g r)

/-- Evaluating `detCommMap g p` applies `g` to `p.eval x y`. -/
@[simp]
theorem detCommMap_eval {X Y α β : Type} (g : α → β) (p : DetCommProtocol X Y α)
    (x : X) (y : Y) : (detCommMap g p).eval x y = g (p.eval x y) := by
  induction p with
  | leaf _ => rfl
  | alice f l r ihL ihR =>
    dsimp only [detCommMap, DetCommProtocol.eval]
    cases f x <;> simp [ihL, ihR]
  | bob h l r ihL ihR =>
    dsimp only [detCommMap, DetCommProtocol.eval]
    cases h y <;> simp [ihL, ihR]

/-- `detCommMap` preserves communication cost identically. -/
@[simp]
theorem detCommMap_ccCost {X Y α β : Type} (g : α → β) (p : DetCommProtocol X Y α) :
    (detCommMap g p).ccCost = p.ccCost := by
  induction p with
  | leaf _ => rfl
  | alice _ _ _ ihL ihR => simp [detCommMap, DetCommProtocol.ccCost, ihL, ihR]
  | bob _ _ _ ihL ihR => simp [detCommMap, DetCommProtocol.ccCost, ihL, ihR]

/-- A two-party total search problem (`TFNP^{cc}`): Alice receives `x : X`, Bob receives
`y : Y`, and every input pair `(x, y)` has at least one valid solution `s : Sol`. -/
structure CommTFNPProblem where
  -- Alice's input type.
  X : Type
  -- Bob's input type.
  Y : Type
  -- Candidate solution type.
  Sol : Type
  -- Verification relation `Verify x y s`.
  Verify : X → Y → Sol → Prop
  -- Syntactic totality: every input pair `(x, y)` has a valid solution.
  total : ∀ x : X, ∀ y : Y, ∃ s : Sol, Verify x y s

/-- Asymptotic family of two-party total search problems indexed by `n : Nat` with explicit
input bit-length `inputBits n`. -/
structure CommTFNPFamily where
  -- Search problem at parameter `n`.
  prob : Nat → CommTFNPProblem
  -- Input bit-length parameter governing `polylog` communication bounds.
  inputBits : Nat → Nat

/-- Deterministic communication search class `FP^{cc}` (`InFPcc`): every instance `F.prob n`
is solved by a deterministic protocol of `polylog(F.inputBits n)` communication cost. -/
def InFPcc (F : CommTFNPFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧
    ∀ n : Nat, HasRelCCCost (F.prob n).Verify (cost n)

/-- A deterministic two-party communication reduction from communication search problem `P` to
black-box query search problem `Q` with query-simulation communication cost `≤ qCost` and
solution-recovery communication cost `≤ sCost`. -/
structure CommToQueryReduces (qCost sCost : Nat) (P : CommTFNPProblem)
    (Q : QueryTFNPProblem) where
  -- Communication protocol answering each query `q : Q.Q`.
  queryProto : Q.Q → DetCommProtocol P.X P.Y Q.Ans
  -- Communication protocol recovering a solution of `P` from `s : Q.Sol`.
  solProto : Q.Sol → DetCommProtocol P.X P.Y P.Sol
  -- Uniform communication cost bound `≤ qCost` on query protocols.
  queryCost : ∀ q : Q.Q, (queryProto q).ccCost ≤ qCost
  -- Uniform communication cost bound `≤ sCost` on solution protocols.
  solCost : ∀ s : Q.Sol, (solProto s).ccCost ≤ sCost
  -- Correctness of solution recovery on the induced simulated oracle.
  sound : ∀ (x : P.X) (y : P.Y) (s : Q.Sol),
    Q.Verify (fun q => (queryProto q).eval x y) s →
    P.Verify x y ((solProto s).eval x y)

/-- Simulate a decision tree `t : QueryDT Q₁.Q Q₁.Ans Out` over two-party communication
protocols answering `Q₁.Q`. -/
def evalDTWithComm {X Y Q₁ Ans₁ Out : Type}
    (queryProto : Q₁ → DetCommProtocol X Y Ans₁) :
    QueryTFNP.QueryDT Q₁ Ans₁ Out → DetCommProtocol X Y Out
  | .leaf v => .leaf v
  | .branch q k => detCommBind (queryProto q) (fun a => evalDTWithComm queryProto (k a))

/-- Evaluation semantics of `evalDTWithComm`: coincides with evaluating `t` on the simulated
oracle `q ↦ (queryProto q).eval x y`. -/
@[simp]
theorem evalDTWithComm_eval {X Y Q₁ Ans₁ Out : Type}
    (queryProto : Q₁ → DetCommProtocol X Y Ans₁)
    (t : QueryTFNP.QueryDT Q₁ Ans₁ Out) (x : X) (y : Y) :
    (evalDTWithComm queryProto t).eval x y =
      t.eval (fun q => (queryProto q).eval x y) := by
  induction t with
  | leaf _ => rfl
  | branch q k ih =>
    simp [evalDTWithComm, QueryTFNP.QueryDT.eval, ih]

/-- Communication cost of `evalDTWithComm queryProto t` is at most `d * cQ` whenever
`t.DepthLe d` and each `queryProto q` has cost `≤ cQ`. -/
theorem evalDTWithComm_ccCost_le {X Y Q₁ Ans₁ Out : Type}
    (queryProto : Q₁ → DetCommProtocol X Y Ans₁) {cQ : Nat}
    (hcQ : ∀ q, (queryProto q).ccCost ≤ cQ) :
    ∀ {d : Nat} {t : QueryTFNP.QueryDT Q₁ Ans₁ Out},
      t.DepthLe d → (evalDTWithComm queryProto t).ccCost ≤ d * cQ
  | 0, .leaf _, _ => Nat.zero_le _
  | 0, .branch _ _, h => False.elim h
  | d + 1, .leaf _, _ => Nat.zero_le _
  | d + 1, .branch q k, h => by
    dsimp only [evalDTWithComm]
    have hsub := detCommBind_ccCost_le (queryProto q)
      (fun a => evalDTWithComm queryProto (k a)) (d * cQ)
      (fun a => evalDTWithComm_ccCost_le queryProto hcQ (h a))
    have hq := hcQ q
    have hmul : (d + 1) * cQ = cQ + d * cQ := by ring
    omega

namespace CommToQueryReduces

/-- Weakening communication cost bounds on `CommToQueryReduces`. -/
def mono {q₁ q₂ s₁ s₂ : Nat} {P : CommTFNPProblem} {Q : QueryTFNPProblem}
    (hq : q₁ ≤ q₂) (hs : s₁ ≤ s₂) (r : CommToQueryReduces q₁ s₁ P Q) :
    CommToQueryReduces q₂ s₂ P Q where
  queryProto := r.queryProto
  solProto := r.solProto
  queryCost q := le_trans (r.queryCost q) hq
  solCost s := le_trans (r.solCost s) hs
  sound := r.sound

/-- Compose a communication-to-query reduction `P ≤_{cc} Q₁` with a black-box query reduction
`Q₁ ≤_{dt} Q₂`. -/
def compQuery {cQ cS qd sd : Nat} {P : CommTFNPProblem} {Q₁ Q₂ : QueryTFNPProblem}
    (r₁ : CommToQueryReduces cQ cS P Q₁) (r₂ : QueryReduces qd sd Q₁ Q₂) :
    CommToQueryReduces (qd * cQ) (sd * cQ + cS) P Q₂ where
  queryProto q₂ := evalDTWithComm r₁.queryProto (r₂.queryMap q₂)
  solProto s₂ := detCommBind (evalDTWithComm r₁.queryProto (r₂.solMap s₂)) r₁.solProto
  queryCost q₂ := evalDTWithComm_ccCost_le r₁.queryProto r₁.queryCost (r₂.queryDepth q₂)
  solCost s₂ :=
    detCommBind_ccCost_le _ r₁.solProto cS r₁.solCost |>.trans
      (Nat.add_le_add_right
        (evalDTWithComm_ccCost_le r₁.queryProto r₁.queryCost (r₂.solDepth s₂)) cS)
  sound x y s₂ h₂ := by
    let o₁ : Q₁.Q → Q₁.Ans := fun q₁ => (r₁.queryProto q₁).eval x y
    have h2' : Q₂.Verify (fun q₂ => (r₂.queryMap q₂).eval o₁) s₂ := by
      simpa [o₁] using h₂
    have h1 : Q₁.Verify o₁ ((r₂.solMap s₂).eval o₁) := r₂.sound o₁ s₂ h2'
    have hP := r₁.sound x y ((r₂.solMap s₂).eval o₁) h1
    simpa [o₁] using hP

/-- Any deterministic communication protocol solving `P` induces a `CommToQueryReduces` to any
query problem `Q` with zero query cost and `c`-bit solution recovery. -/
noncomputable def ofRelCC {c : Nat} {P : CommTFNPProblem} (Q : QueryTFNPProblem)
    (π : DetCommProtocol P.X P.Y P.Sol) (hcost : π.ccCost ≤ c) (hsol : π.SolvesRel P.Verify)
    (hAns : Nonempty Q.Ans) :
    CommToQueryReduces 0 c P Q where
  queryProto _ := .leaf hAns.some
  solProto _ := π
  queryCost _ := le_refl 0
  solCost _ := hcost
  sound x y _ _ := hsol x y

end CommToQueryReduces

/-! ## Section 2: `SOPL` (Sink-of-Potential-Line) & All Seven `TFNP^{cc}` Complexity Classes -/

/-- Query type for `soplProblem n` (Sink-of-Potential-Line on `Fin (n + 1)`):
`0` queries `next`, `1` queries `prev`, and `2` queries vertex potential (`Option (Fin (n + 1))`
where `some v` represents potential `v.val`). -/
abbrev SOPLQuery (n : Nat) := Fin 3 × Fin (n + 1)

/-- Potential value decoded from `soplProblem` oracle at vertex `u`. -/
def soplVal {n : Nat} (x : SOPLQuery n → Option (Fin (n + 1))) (u : Fin (n + 1)) : Nat :=
  match x (2, u) with
  | some p => p.val
  | none => 0

/-- Potential bound `soplVal x u ≤ n`. -/
theorem soplVal_le {n : Nat} (x : SOPLQuery n → Option (Fin (n + 1))) (u : Fin (n + 1)) :
    soplVal x u ≤ n := by
  dsimp only [soplVal]
  cases h : x (2, u) with
  | none => exact Nat.zero_le n
  | some p => exact Nat.le_of_lt_succ p.isLt

/-- Verified outgoing neighbor in `soplProblem n`: `u → v` is valid iff `u ≠ v`,
`next(u) = some v`, `prev(v) = some u`, and potential strictly increases (`val u < val v`). -/
def soplNext {n : Nat} (x : SOPLQuery n → Option (Fin (n + 1)))
    (u : Fin (n + 1)) : Option (Fin (n + 1)) :=
  match x (0, u) with
  | some v =>
    if u ≠ v ∧ x (1, v) = some u ∧ soplVal x u < soplVal x v then some v else none
  | none => none

/-- Verified incoming neighbor in `soplProblem n`. -/
def soplPrev {n : Nat} (x : SOPLQuery n → Option (Fin (n + 1)))
    (v : Fin (n + 1)) : Option (Fin (n + 1)) :=
  match x (1, v) with
  | some u =>
    if u ≠ v ∧ x (0, u) = some v ∧ soplVal x u < soplVal x v then some u else none
  | none => none

/-- Characterization of `soplNext x u = some v` in terms of raw oracle entries. -/
theorem soplNext_eq_some_iff {n : Nat}
    (x : SOPLQuery n → Option (Fin (n + 1))) (u v : Fin (n + 1)) :
    soplNext x u = some v ↔
      u ≠ v ∧ x (0, u) = some v ∧ x (1, v) = some u ∧ soplVal x u < soplVal x v := by
  dsimp only [soplNext]
  cases x (0, u) with
  | none =>
    simp
  | some w =>
    dsimp only
    split_ifs with hc
    · constructor
      · intro hw; injection hw with h; subst h; exact ⟨hc.1, rfl, hc.2.1, hc.2.2⟩
      · rintro ⟨_, hwu, _, _⟩; exact hwu
    · constructor
      · intro h; cases h
      · rintro ⟨hne, hwu, h1, hlt⟩
        injection hwu with h; subst h
        exact hc ⟨hne, h1, hlt⟩

/-- Characterization of `soplPrev x v = some u` in terms of raw oracle entries. -/
theorem soplPrev_eq_some_iff {n : Nat}
    (x : SOPLQuery n → Option (Fin (n + 1))) (v u : Fin (n + 1)) :
    soplPrev x v = some u ↔
      u ≠ v ∧ x (0, u) = some v ∧ x (1, v) = some u ∧ soplVal x u < soplVal x v := by
  dsimp only [soplPrev]
  cases x (1, v) with
  | none =>
    simp
  | some w =>
    dsimp only
    split_ifs with hc
    · constructor
      · intro hw; injection hw with h; subst h; exact ⟨hc.1, hc.2.1, rfl, hc.2.2⟩
      · rintro ⟨_, _, hwv, _⟩; exact hwv
    · constructor
      · intro h; cases h
      · rintro ⟨hne, h0, hwv, hlt⟩
        injection hwv with h; subst h
        exact hc ⟨hne, h0, hlt⟩

/-- Exact symmetry between `soplNext` and `soplPrev`. -/
theorem soplNext_eq_some_iff_soplPrev {n : Nat}
    (x : SOPLQuery n → Option (Fin (n + 1))) (u v : Fin (n + 1)) :
    soplNext x u = some v ↔ soplPrev x v = some u := by
  rw [soplNext_eq_some_iff, soplPrev_eq_some_iff]

/-- Verifier for `soplProblem n`: `0` is a solution if it has an incoming edge or no outgoing edge
(`(soplPrev x 0).isSome || (soplNext x 0).isNone`); any vertex `v ≠ 0` is a solution if it is a
proper sink (`soplPrev x v ≠ none ∧ soplNext x v = none`). -/
def soplVerify {n : Nat} (x : SOPLQuery n → Option (Fin (n + 1)))
    (v : Fin (n + 1)) : Bool :=
  if v = 0 then (soplPrev x 0).isSome || (soplNext x 0).isNone
  else (soplPrev x v).isSome && (soplNext x v).isNone

private theorem sopl_walk_total {n : Nat} (x : SOPLQuery n → Option (Fin (n + 1))) :
    ∀ (k : Nat) (u : Fin (n + 1)),
      n - soplVal x u ≤ k → (u = 0 ∨ (soplPrev x u).isSome) →
      ∃ v : Fin (n + 1), soplVerify x v = true
  | 0, u, hk, hu => by
    refine ⟨u, ?_⟩
    have hval : soplVal x u = n := by have := soplVal_le x u; omega
    have hnone : soplNext x u = none := by
      cases h : soplNext x u with
      | none => rfl
      | some v =>
        obtain ⟨_, _, _, hlt⟩ := (soplNext_eq_some_iff x u v).mp h
        have hvle := soplVal_le x v
        omega
    rcases hu with rfl | hprev
    · simp [soplVerify, hnone]
    · by_cases hu0 : u = 0
      · subst hu0; simp [soplVerify, hnone]
      · simp [soplVerify, hu0, hprev, hnone]
  | k + 1, u, hk, hu => by
    cases h : soplNext x u with
    | none =>
      refine ⟨u, ?_⟩
      rcases hu with rfl | hprev
      · simp [soplVerify, h]
      · by_cases hu0 : u = 0
        · subst hu0; simp [soplVerify, h]
        · simp [soplVerify, hu0, hprev, h]
    | some v =>
      have hinc : soplVal x u < soplVal x v :=
        ((soplNext_eq_some_iff x u v).mp h).2.2.2
      have hprev_v : (soplPrev x v).isSome := by
        rw [(soplNext_eq_some_iff_soplPrev x u v).mp h]
        rfl
      exact sopl_walk_total x k v (by have := soplVal_le x v; omega) (Or.inr hprev_v)

/-- Choice-free totality for `soplProblem n`. -/
theorem sopl_total {n : Nat} (x : SOPLQuery n → Option (Fin (n + 1))) :
    ∃ v : Fin (n + 1), soplVerify x v = true :=
  sopl_walk_total x n 0 (Nat.sub_le n _) (Or.inl rfl)

/-- Canonical `SOPL` (Sink-of-Potential-Line) black-box total search problem on `n + 1` vertices. -/
def soplProblem (n : Nat) : QueryTFNPProblem where
  Q := SOPLQuery n
  Ans := Option (Fin (n + 1))
  Sol := Fin (n + 1)
  Verify x v := soplVerify x v = true
  total := sopl_total

/-- Decision tree simulating a single `SinkOfLine n` query on `SOPL n` in depth `≤ 4`. -/
def soplToSinkOfLineQuery (n : Nat) (q : Bool × Fin (n + 1)) :
    QueryTFNP.QueryDT (SOPLQuery n) (Option (Fin (n + 1))) (Option (Fin (n + 1))) :=
  match q with
  | (false, u) =>
    .branch (0, u) fun
      | none => .leaf none
      | some v =>
        .branch (2, u) fun pu =>
          .branch (2, v) fun pv =>
            let vu := match pu with | some p => p.val | none => 0
            let vv := match pv with | some p => p.val | none => 0
            if vu < vv then .leaf (some v) else .leaf none
  | (true, v) =>
    .branch (1, v) fun
      | none => .leaf none
      | some u =>
        .branch (2, u) fun pu =>
          .branch (2, v) fun pv =>
            let vu := match pu with | some p => p.val | none => 0
            let vv := match pv with | some p => p.val | none => 0
            if vu < vv then .leaf (some u) else .leaf none

/-- Depth bound `≤ 4` for `soplToSinkOfLineQuery`. -/
theorem soplToSinkOfLineQuery_depthLe (n : Nat) (q : Bool × Fin (n + 1)) :
    (soplToSinkOfLineQuery n q).DepthLe 4 := by
  rcases q with ⟨_ | _, _⟩
  · intro a; dsimp only; cases a
    · trivial
    · intro b c; dsimp only; split_ifs <;> trivial
  · intro a; dsimp only; cases a
    · trivial
    · intro b c; dsimp only; split_ifs <;> trivial

/-- Exact simulation equivalence: `soplToSinkOfLineQuery` simulates `SinkOfLine` edges identically
to `soplNext` and `soplPrev`. -/
theorem soplToSinkOfLineQuery_eval (n : Nat) (x : SOPLQuery n → Option (Fin (n + 1))) :
    (∀ u, lineNext (fun q => (soplToSinkOfLineQuery n q).eval x) u = soplNext x u) ∧
    (∀ v, linePrev (fun q => (soplToSinkOfLineQuery n q).eval x) v = soplPrev x v) := by
  have hsim0 : ∀ u, (soplToSinkOfLineQuery n (false, u)).eval x =
      match x (0, u) with
      | some v => if soplVal x u < soplVal x v then some v else none
      | none => none := fun u => by
    dsimp only [soplToSinkOfLineQuery, QueryTFNP.QueryDT.eval, soplVal]
    cases x (0, u) with
    | none => rfl
    | some v =>
      dsimp only [QueryTFNP.QueryDT.eval]
      by_cases hlt :
          (match x (2, u) with | some p => p.val | none => 0) <
            (match x (2, v) with | some p => p.val | none => 0)
      · simp [hlt, QueryTFNP.QueryDT.eval]
      · simp [hlt, QueryTFNP.QueryDT.eval]
  have hsim1 : ∀ v, (soplToSinkOfLineQuery n (true, v)).eval x =
      match x (1, v) with
      | some u => if soplVal x u < soplVal x v then some u else none
      | none => none := fun v => by
    dsimp only [soplToSinkOfLineQuery, QueryTFNP.QueryDT.eval, soplVal]
    cases x (1, v) with
    | none => rfl
    | some u =>
      dsimp only [QueryTFNP.QueryDT.eval]
      by_cases hlt :
          (match x (2, u) with | some p => p.val | none => 0) <
            (match x (2, v) with | some p => p.val | none => 0)
      · simp [hlt, QueryTFNP.QueryDT.eval]
      · simp [hlt, QueryTFNP.QueryDT.eval]
  constructor
  · intro u
    dsimp only [lineNext, soplNext]
    simp only [hsim0, hsim1]
    cases x (0, u) with
    | none => rfl
    | some v =>
      dsimp only
      by_cases hlt : soplVal x u < soplVal x v
      · simp only [hlt, ↓reduceIte]
        cases x (1, v) with
        | none => simp
        | some u' =>
          dsimp only
          by_cases hu' : u' = u
          · subst hu'; simp [hlt]
          · have hneq1 : ¬ (u ≠ v ∧ (if soplVal x u' < soplVal x v then some u' else none) = some u) := by
              rintro ⟨_, heq⟩
              by_cases h' : soplVal x u' < soplVal x v
              · simp [h', hu'] at heq
              · simp [h'] at heq
            have hneq2 : ¬ (u ≠ v ∧ some u' = some u ∧ True) := by
              rintro ⟨_, heq, _⟩; exact hu' (Option.some.inj heq)
            simp only [hneq1, hneq2, ↓reduceIte]
      · simp [hlt]
  · intro v
    dsimp only [linePrev, soplPrev]
    simp only [hsim1, hsim0]
    cases x (1, v) with
    | none => rfl
    | some u =>
      dsimp only
      by_cases hlt : soplVal x u < soplVal x v
      · simp only [hlt, ↓reduceIte]
        cases x (0, u) with
        | none => simp
        | some v' =>
          dsimp only
          by_cases hv' : v' = v
          · subst hv'; simp [hlt]
          · have hneq1 : ¬ (u ≠ v ∧ (if soplVal x u < soplVal x v' then some v' else none) = some v) := by
              rintro ⟨_, heq⟩
              by_cases h' : soplVal x u < soplVal x v'
              · simp [h', hv'] at heq
              · simp [h'] at heq
            have hneq2 : ¬ (u ≠ v ∧ some v' = some v ∧ True) := by
              rintro ⟨_, heq, _⟩; exact hv' (Option.some.inj heq)
            simp only [hneq1, hneq2, ↓reduceIte]
      · simp [hlt]

/-- Constant-depth reduction `SOPL n ≤ PPADS n` (`QueryReduces 4 0`). -/
def sopl_reduces_to_ppads (n : Nat) :
    QueryReduces 4 0 (soplProblem n) (sinkOfLineProblem n) where
  queryMap := soplToSinkOfLineQuery n
  solMap s := .leaf s
  queryDepth := soplToSinkOfLineQuery_depthLe n
  solDepth _ := trivial
  sound x s hs := by
    obtain ⟨hn, hp⟩ := soplToSinkOfLineQuery_eval n x
    dsimp only [soplProblem, sinkOfLineProblem] at x s hs ⊢
    dsimp only [QueryTFNP.QueryDT.eval]
    change sinkOfLineVerify (fun q => (soplToSinkOfLineQuery n q).eval x) s = true at hs
    by_cases hs0 : s = (0 : Fin (n + 1))
    · subst hs0
      simp only [sinkOfLineVerify, ↓reduceIte, lineHasIn, lineHasOut, hn, hp,
        Option.not_isSome] at hs
      simpa [soplVerify] using hs
    · simp only [sinkOfLineVerify, hs0, ↓reduceIte, lineHasIn, lineHasOut, hn, hp,
        Option.not_isSome] at hs
      simpa [soplVerify, hs0] using hs

/-- Potential-lexicographic index `(p, u) ↦ p * (n + 1) + u` embedding `SOPL n` vertices and
potentials monotonically into `Iter ((n + 1) * (n + 1))`. -/
def soplIterIdx {n : Nat} (p u : Fin (n + 1)) : Fin ((n + 1) * (n + 1) + 1) :=
  ⟨p.val * (n + 1) + u.val, by
    have hp := p.isLt
    have hu := u.isLt
    nlinarith⟩

/-- Strict potential increase induces strict linear index increase on `soplIterIdx`. -/
theorem soplIterIdx_lt_of_val_lt {n : Nat} {p₁ p₂ u₁ u₂ : Fin (n + 1)}
    (hlt : p₁.val < p₂.val) : soplIterIdx p₁ u₁ < soplIterIdx p₂ u₂ := by
  dsimp only [soplIterIdx, Fin.lt_def]
  have hu1 := u₁.isLt
  have hp : p₁.val + 1 ≤ p₂.val := hlt
  calc p₁.val * (n + 1) + u₁.val
      < p₁.val * (n + 1) + (n + 1) := Nat.add_lt_add_left hu1 _
    _ = (p₁.val + 1) * (n + 1) := by ring
    _ ≤ p₂.val * (n + 1) := Nat.mul_le_mul_right (n + 1) hp
    _ ≤ p₂.val * (n + 1) + u₂.val := Nat.le_add_right _ _

/-- Recover vertex `u : Fin (n + 1)` from an index `idx : Fin ((n + 1) * (n + 1) + 1)` inside
the valid range `< (n + 1) * (n + 1)`. -/
def soplIterDecodeU {n : Nat} (idx : Fin ((n + 1) * (n + 1) + 1)) : Fin (n + 1) :=
  ⟨idx.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- `soplIterDecodeU (soplIterIdx p u) = u`. -/
theorem soplIterDecodeU_idx {n : Nat} (p u : Fin (n + 1)) :
    soplIterDecodeU (soplIterIdx p u) = u := by
  apply Fin.ext
  dsimp only [soplIterDecodeU, soplIterIdx]
  rw [Nat.mul_add_mod_of_lt u.isLt]

/-- `(soplIterIdx p u).val / (n + 1) = p.val`. -/
theorem soplIterIdx_div {n : Nat} (p u : Fin (n + 1)) :
    (soplIterIdx p u).val / (n + 1) = p.val := by
  dsimp only [soplIterIdx]
  rw [Nat.mul_comm p.val (n + 1), Nat.mul_add_div (Nat.succ_pos n),
    Nat.div_eq_of_lt u.isLt, Nat.add_zero]

/-- Query tree simulating `Iter ((n + 1) * (n + 1))` from `SOPL n` in depth `≤ 6`:
index `0` points to `(soplVal x 0, 0)` (or `0` if `soplNext x 0 = none`), and any index `(p, u)`
checks `soplVal x u = p`, `soplNext x u = some v`, and moves to `(soplVal x v, v)`. -/
def soplToIterQuery (n : Nat) (idx : Fin ((n + 1) * (n + 1) + 1)) :
    QueryTFNP.QueryDT (SOPLQuery n) (Option (Fin (n + 1))) (Fin ((n + 1) * (n + 1) + 1)) :=
  if idx.val = 0 then
    .branch (0, 0) fun
      | none => .leaf 0
      | some v =>
        .branch (1, v) fun pv =>
          .branch (2, 0) fun p0 =>
            .branch (2, v) fun p1 =>
              let v0 : Fin (n + 1) := p0.getD 0
              let v1 : Fin (n + 1) := p1.getD 0
              if (0 : Fin (n + 1)) ≠ v ∧ pv = some 0 ∧ v0.val < v1.val then
                .leaf (if v0.val = 0 then soplIterIdx v1 v else soplIterIdx v0 0)
              else .leaf 0
  else if idx.val < (n + 1) * (n + 1) then
    let p : Nat := idx.val / (n + 1)
    let u : Fin (n + 1) := soplIterDecodeU idx
    .branch (2, u) fun pu =>
      let vu : Fin (n + 1) := pu.getD 0
      if vu.val = p then
        .branch (0, u) fun
          | none => .leaf idx
          | some v =>
            .branch (1, v) fun pv =>
              .branch (2, v) fun p1 =>
                let vv : Fin (n + 1) := p1.getD 0
                if u ≠ v ∧ pv = some u ∧ vu.val < vv.val then
                  .leaf (soplIterIdx vv v)
                else .leaf idx
      else .leaf idx
  else .leaf idx

/-- Depth bound `≤ 4` for `soplToIterQuery`. -/
theorem soplToIterQuery_depthLe (n : Nat) (idx : Fin ((n + 1) * (n + 1) + 1)) :
    (soplToIterQuery n idx).DepthLe 4 := by
  dsimp only [soplToIterQuery]
  split_ifs
  · intro a; dsimp only; cases a
    · trivial
    · intro b c d; dsimp only; split_ifs <;> trivial
  · intro a; dsimp only; split_ifs
    · intro b; dsimp only; cases b
      · trivial
      · intro c d; dsimp only; split_ifs <;> trivial
    · trivial
  · trivial

/-- Solution recovery for `SOPL n ≤ Iter ((n + 1) * (n + 1))`: returns `0` (or `v` if `0` steps
in one hop with `val 0 = 0`) when `idx = 0`; for nonzero `idx`, follows `soplNext` one step from
`soplIterDecodeU idx` when present (returning the sink `v`), otherwise returns
`soplIterDecodeU idx`. -/
def soplToIterSol (n : Nat) (idx : Fin ((n + 1) * (n + 1) + 1)) :
    QueryTFNP.QueryDT (SOPLQuery n) (Option (Fin (n + 1))) (Fin (n + 1)) :=
  if idx.val = 0 then
    .branch (2, 0) fun p0 =>
      .branch (0, 0) fun
        | none => .leaf 0
        | some v =>
          .branch (1, v) fun pv =>
            .branch (2, v) fun p1 =>
              let v0 : Fin (n + 1) := p0.getD 0
              let v1 : Fin (n + 1) := p1.getD 0
              if (0 : Fin (n + 1)) ≠ v ∧ pv = some 0 ∧ v0.val < v1.val then
                if v0.val = 0 then .leaf v else .leaf 0
              else .leaf 0
  else
    let u := soplIterDecodeU idx
    .branch (0, u) fun
      | none => .leaf u
      | some v =>
        .branch (1, v) fun pv =>
          .branch (2, u) fun pu =>
            .branch (2, v) fun pv1 =>
              let vu : Fin (n + 1) := pu.getD 0
              let vv : Fin (n + 1) := pv1.getD 0
              if u ≠ v ∧ pv = some u ∧ vu.val < vv.val then .leaf v else .leaf u

/-- Depth bound `≤ 4` for `soplToIterSol`. -/
theorem soplToIterSol_depthLe (n : Nat) (idx : Fin ((n + 1) * (n + 1) + 1)) :
    (soplToIterSol n idx).DepthLe 4 := by
  dsimp only [soplToIterSol]
  split_ifs
  · intro a b; dsimp only; cases b
    · trivial
    · intro c d; dsimp only; split_ifs <;> trivial
  · intro a; dsimp only; cases a
    · trivial
    · intro b c d; dsimp only; split_ifs <;> trivial

private theorem ite_true_rw {α : Type*} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by simp [hc]

private theorem ite_false_rw {α : Type*} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := by simp [hc]

/-- Constant-depth reduction `SOPL n ≤ PLS ((n + 1) * (n + 1))` (`QueryReduces 4 4`). -/
def sopl_reduces_to_pls (n : Nat) :
    QueryReduces 4 4 (soplProblem n) (iterProblem ((n + 1) * (n + 1))) where
  queryMap := soplToIterQuery n
  solMap := soplToIterSol n
  queryDepth := soplToIterQuery_depthLe n
  solDepth := soplToIterSol_depthLe n
  sound x s hs := by
    dsimp only [iterProblem, soplProblem] at x s hs ⊢
    change iterVerify (fun q => (soplToIterQuery n q).eval x) s = true at hs
    have hval_getD : ∀ u, (x (2, u)).getD 0 = ⟨soplVal x u, Nat.lt_succ_of_le (soplVal_le x u)⟩ :=
      fun u => Fin.ext (by dsimp only [soplVal]; cases x (2, u) <;> rfl)
    have hq_zero : (soplToIterQuery n 0).eval x =
        match soplNext x 0 with
        | none => 0
        | some v =>
          if soplVal x 0 = 0 then soplIterIdx ⟨soplVal x v, Nat.lt_succ_of_le (soplVal_le x v)⟩ v
          else soplIterIdx ⟨soplVal x 0, Nat.lt_succ_of_le (soplVal_le x 0)⟩ 0 := by
      dsimp only [soplToIterQuery]
      have h0eq : (0 : Fin ((n + 1) * (n + 1) + 1)).val = 0 := rfl
      simp only [h0eq, ↓reduceIte, QueryTFNP.QueryDT.eval, soplNext]
      cases x (0, 0) with
      | none => rfl
      | some v =>
        dsimp only [QueryTFNP.QueryDT.eval]
        rw [hval_getD 0, hval_getD v]
        dsimp only
        by_cases hc : (0 : Fin (n + 1)) ≠ v ∧ x (1, v) = some 0 ∧ soplVal x 0 < soplVal x v
        · rcases hc with ⟨h0ne, h1, hlt⟩
          by_cases hz : soplVal x 0 = 0
          · have hpos : 0 < soplVal x v := by omega
            simp [h0ne, h1, hz, hpos, QueryTFNP.QueryDT.eval]
          · simp [h0ne, h1, hlt, hz, QueryTFNP.QueryDT.eval]
        · simp [hc, QueryTFNP.QueryDT.eval]
    have hq_nz : ∀ (idx : Fin ((n + 1) * (n + 1) + 1)), idx.val ≠ 0 → idx.val < (n + 1) * (n + 1) →
        (soplToIterQuery n idx).eval x =
          let u := soplIterDecodeU idx
          if soplVal x u = idx.val / (n + 1) then
            match soplNext x u with
            | none => idx
            | some v => soplIterIdx ⟨soplVal x v, Nat.lt_succ_of_le (soplVal_le x v)⟩ v
          else idx := by
      intro idx hnz hbd
      dsimp only [soplToIterQuery]
      simp only [hnz, hbd, ↓reduceIte, QueryTFNP.QueryDT.eval]
      rw [hval_getD (soplIterDecodeU idx)]
      dsimp only
      by_cases hpeq : soplVal x (soplIterDecodeU idx) = idx.val / (n + 1)
      · rw [ite_true_rw hpeq, ite_true_rw hpeq]
        dsimp only [QueryTFNP.QueryDT.eval, soplNext]
        cases x (0, soplIterDecodeU idx) with
        | none => rfl
        | some v =>
          dsimp only [QueryTFNP.QueryDT.eval]
          rw [hval_getD v]
          dsimp only
          by_cases hc :
              soplIterDecodeU idx ≠ v ∧ x (1, v) = some (soplIterDecodeU idx) ∧
                soplVal x (soplIterDecodeU idx) < soplVal x v
          · rw [ite_true_rw hc, ite_true_rw hc]; rfl
          · rw [ite_false_rw hc, ite_false_rw hc]; rfl
      · simp [hpeq, QueryTFNP.QueryDT.eval]
    have hq_ge : ∀ (idx : Fin ((n + 1) * (n + 1) + 1)), ¬ idx.val < (n + 1) * (n + 1) →
        (soplToIterQuery n idx).eval x = idx := by
      intro idx hnbd
      have hnz : idx.val ≠ 0 := Nat.ne_of_gt
        (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)) (Nat.le_of_not_lt hnbd))
      dsimp only [soplToIterQuery]
      simp only [hnz, hnbd, ↓reduceIte, QueryTFNP.QueryDT.eval]
    have hsol0_eval : (soplToIterSol n 0).eval x =
        match soplNext x 0 with
        | none => 0
        | some v => if soplVal x 0 = 0 then v else 0 := by
      dsimp only [soplToIterSol]
      have h0eq : (0 : Fin ((n + 1) * (n + 1) + 1)).val = 0 := rfl
      simp only [h0eq, ↓reduceIte, QueryTFNP.QueryDT.eval, soplNext]
      cases x (0, 0) with
      | none => rfl
      | some v =>
        dsimp only [QueryTFNP.QueryDT.eval]
        rw [hval_getD 0, hval_getD v]
        dsimp only
        by_cases hc : (0 : Fin (n + 1)) ≠ v ∧ x (1, v) = some 0 ∧ soplVal x 0 < soplVal x v
        · rcases hc with ⟨h0ne, h1, hlt⟩
          by_cases hz : soplVal x 0 = 0
          · have hpos : 0 < soplVal x v := by omega
            simp [h0ne, h1, hz, hpos, QueryTFNP.QueryDT.eval]
          · simp [h0ne, h1, hlt, hz, QueryTFNP.QueryDT.eval]
        · simp [hc, QueryTFNP.QueryDT.eval]
    have hsol_nz_eval : ∀ (idx : Fin ((n + 1) * (n + 1) + 1)), idx.val ≠ 0 →
        (soplToIterSol n idx).eval x =
          match soplNext x (soplIterDecodeU idx) with
          | none => soplIterDecodeU idx
          | some v => v := by
      intro idx hnz
      dsimp only [soplToIterSol]
      simp only [hnz, ↓reduceIte, QueryTFNP.QueryDT.eval, soplNext]
      cases x (0, soplIterDecodeU idx) with
      | none => rfl
      | some v =>
        dsimp only [QueryTFNP.QueryDT.eval]
        rw [hval_getD (soplIterDecodeU idx), hval_getD v]
        dsimp only
        by_cases hc :
            soplIterDecodeU idx ≠ v ∧ x (1, v) = some (soplIterDecodeU idx) ∧
              soplVal x (soplIterDecodeU idx) < soplVal x v
        · simp [hc, QueryTFNP.QueryDT.eval]
        · simp [hc, QueryTFNP.QueryDT.eval]
    simp only [iterVerify, decide_eq_true_eq] at hs
    rcases hs with ⟨rfl, hx0⟩ | ⟨hlt, hle⟩
    · rw [hsol0_eval]
      rw [hq_zero] at hx0
      cases hnext : soplNext x 0 with
      | none => simp [soplVerify, hnext]
      | some v =>
        exfalso
        obtain ⟨_, _, _, hlt0v⟩ := (soplNext_eq_some_iff x 0 v).mp hnext
        rw [hnext] at hx0
        dsimp only at hx0
        split_ifs at hx0 with hv0
        · have hpos : 0 < (soplIterIdx ⟨soplVal x v, Nat.lt_succ_of_le (soplVal_le x v)⟩ v).val := by
            have : 1 ≤ soplVal x v * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
            dsimp only [soplIterIdx]; omega
          rw [hx0] at hpos; exact Nat.lt_irrefl 0 hpos
        · have hpos : 0 < (soplIterIdx ⟨soplVal x 0, Nat.lt_succ_of_le (soplVal_le x 0)⟩ 0).val := by
            have : 1 ≤ soplVal x 0 * (n + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hv0) (Nat.succ_pos n)
            dsimp only [soplIterIdx]; omega
          rw [hx0] at hpos; exact Nat.lt_irrefl 0 hpos
    · by_cases hs0 : s = (0 : Fin ((n + 1) * (n + 1) + 1))
      · subst hs0
        rw [hsol0_eval]
        rw [hq_zero] at hlt hle
        cases hnext0 : soplNext x 0 with
        | none =>
          rw [hnext0] at hlt
          exact False.elim (Fin.lt_irrefl 0 hlt)
        | some v =>
          rw [hnext0] at hlt hle
          dsimp only at hlt hle
          obtain ⟨h0ne, _, _, h0lt⟩ := (soplNext_eq_some_iff x 0 v).mp hnext0
          split_ifs at hlt hle with hv0
          · simp only [hv0, ↓reduceIte]
            set idx := soplIterIdx ⟨soplVal x v, Nat.lt_succ_of_le (soplVal_le x v)⟩ v
            have hidx_nz : idx.val ≠ 0 := by
              dsimp only [idx, soplIterIdx]
              have : 1 ≤ soplVal x v * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
              omega
            have hidx_bd : idx.val < (n + 1) * (n + 1) := by
              dsimp only [idx, soplIterIdx]
              have := Nat.lt_succ_of_le (soplVal_le x v)
              nlinarith [v.isLt]
            rw [hq_nz idx hidx_nz hidx_bd] at hle
            have hdiv : idx.val / (n + 1) = soplVal x v := soplIterIdx_div _ v
            dsimp only at hle
            rw [soplIterDecodeU_idx, hdiv] at hle
            simp only [↓reduceIte] at hle
            have hprev_v : (soplPrev x v).isSome := by
              rw [(soplNext_eq_some_iff_soplPrev x 0 v).mp hnext0]; rfl
            cases hnextv : soplNext x v with
            | none => simp [soplVerify, h0ne.symm, hprev_v, hnextv]
            | some w =>
              exfalso
              rw [hnextv] at hle
              have hvw := ((soplNext_eq_some_iff x v w).mp hnextv).2.2.2
              exact absurd (soplIterIdx_lt_of_val_lt (u₁ := v) (u₂ := w) hvw) (not_lt_of_ge hle)
          · exfalso
            set idx := soplIterIdx ⟨soplVal x 0, Nat.lt_succ_of_le (soplVal_le x 0)⟩ 0
            have hidx_nz : idx.val ≠ 0 := by
              dsimp only [idx, soplIterIdx]
              have : 1 ≤ soplVal x 0 * (n + 1) :=
                Nat.mul_pos (Nat.pos_of_ne_zero hv0) (Nat.succ_pos n)
              omega
            have hidx_bd : idx.val < (n + 1) * (n + 1) := by
              dsimp only [idx, soplIterIdx]
              simp only [Fin.val_zero, Nat.add_zero]
              have := Nat.lt_succ_of_le (soplVal_le x 0)
              nlinarith
            rw [hq_nz idx hidx_nz hidx_bd] at hle
            have hdiv : idx.val / (n + 1) = soplVal x 0 := soplIterIdx_div _ 0
            dsimp only at hle
            rw [soplIterDecodeU_idx, hdiv] at hle
            simp only [↓reduceIte, hnext0] at hle
            exact absurd (soplIterIdx_lt_of_val_lt (u₁ := 0) (u₂ := v) h0lt) (not_lt_of_ge hle)
      · have hs_nz : s.val ≠ 0 := fun h => hs0 (Fin.ext h)
        rw [hsol_nz_eval s hs_nz]
        by_cases hbd : s.val < (n + 1) * (n + 1)
        · rw [hq_nz s hs_nz hbd] at hlt hle
          dsimp only at hlt hle
          split_ifs at hlt hle with hp
          · cases hnext : soplNext x (soplIterDecodeU s) with
            | none => rw [hnext] at hlt; exact False.elim (Fin.lt_irrefl s hlt)
            | some v =>
              rw [hnext] at hlt hle
              obtain ⟨_, _, _, hv_lt⟩ := (soplNext_eq_some_iff x (soplIterDecodeU s) v).mp hnext
              set idx := soplIterIdx ⟨soplVal x v, Nat.lt_succ_of_le (soplVal_le x v)⟩ v
              have hidx_nz : idx.val ≠ 0 := by
                dsimp only [idx, soplIterIdx]
                have : 1 ≤ soplVal x v * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
                omega
              have hidx_bd : idx.val < (n + 1) * (n + 1) := by
                dsimp only [idx, soplIterIdx]
                have := Nat.lt_succ_of_le (soplVal_le x v)
                nlinarith [v.isLt]
              rw [hq_nz idx hidx_nz hidx_bd] at hle
              have hdiv : idx.val / (n + 1) = soplVal x v := soplIterIdx_div _ v
              dsimp only at hle
              rw [soplIterDecodeU_idx, hdiv] at hle
              simp only [↓reduceIte] at hle
              have hprev_v : (soplPrev x v).isSome := by
                rw [(soplNext_eq_some_iff_soplPrev x (soplIterDecodeU s) v).mp hnext]; rfl
              cases hnextv : soplNext x v with
              | none =>
                by_cases hv0 : v = 0
                · subst hv0; simp [soplVerify, hnextv]
                · simp [soplVerify, hv0, hprev_v, hnextv]
              | some w =>
                exfalso
                rw [hnextv] at hle
                have hvw := ((soplNext_eq_some_iff x v w).mp hnextv).2.2.2
                exact absurd (soplIterIdx_lt_of_val_lt (u₁ := v) (u₂ := w) hvw) (not_lt_of_ge hle)
          · exact False.elim (Fin.lt_irrefl s hlt)
        · rw [hq_ge s hbd] at hlt
          exact False.elim (Fin.lt_irrefl s hlt)

/-! ## Section 3: `TFNP^{cc}` Complexity Classes (`InSOPLcc`, ..., `InPPPcc`) & Inclusion Lattice -/

/-- Communication polylog reduction family `F ≤_{cc} G`: for constants `c, k` and every `n`,
`F.prob n` reduces to `G M` for some `M ≤ 2 ^ b` with query and solution communication costs
at most `b = c * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k`. -/
def CommPolylogReduces (F : CommTFNPFamily) (G : Nat → QueryTFNPProblem) : Prop :=
  ∃ c k : Nat, ∀ n : Nat,
    let b := c * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k
    ∃ M : Nat, M ≤ 2 ^ b ∧ Nonempty (CommToQueryReduces b b (F.prob n) (G M))

/-- Communication search class `PPAD^{cc}` (reductions to `EndOfLine`). -/
def InPPADcc (F : CommTFNPFamily) : Prop := CommPolylogReduces F endOfLineProblem

/-- Communication search class `PPADS^{cc}` (reductions to `SinkOfLine`). -/
def InPPADScc (F : CommTFNPFamily) : Prop := CommPolylogReduces F sinkOfLineProblem

/-- Communication search class `PPA^{cc}` (reductions to `Lonely`). -/
def InPPAcc (F : CommTFNPFamily) : Prop := CommPolylogReduces F lonelyProblem

/-- Communication search class `PPA_p^{cc}` (reductions to `ModPCount p`). -/
def InPPAPcc (p : Nat) (hp : 2 ≤ p) (F : CommTFNPFamily) : Prop :=
  CommPolylogReduces F (fun m => modPCountProblem p m hp)

/-- Communication search class `PPP^{cc}` (reductions to `Pigeon`). -/
def InPPPcc (F : CommTFNPFamily) : Prop := CommPolylogReduces F pigeonProblem

/-- Communication search class `PWPP^{cc}` (reductions to `WeakPigeon`). -/
def InPWPPcc (F : CommTFNPFamily) : Prop := CommPolylogReduces F weakPigeonProblem

/-- Communication search class `PLS^{cc}` (reductions to `Iter`). -/
def InPLScc (F : CommTFNPFamily) : Prop := CommPolylogReduces F iterProblem

/-- Communication search class `SOPL^{cc}` (reductions to `SOPL`). -/
def InSOPLcc (F : CommTFNPFamily) : Prop := CommPolylogReduces F soplProblem

/-- Communication intersection class `PPAD^{cc} ∩ PLS^{cc}`. -/
def InPPADCapPLScc (F : CommTFNPFamily) : Prop := InPPADcc F ∧ InPLScc F

/-- Communication intersection class `PPADS^{cc} ∩ PLS^{cc}`. -/
def InPPADSCapPLScc (F : CommTFNPFamily) : Prop := InPPADScc F ∧ InPLScc F

/-- Strict inclusion between communication search classes. -/
def CommClassStrictSubset (A B : CommTFNPFamily → Prop) : Prop :=
  (∀ F, A F → B F) ∧ ∃ F, B F ∧ ¬ A F

/-- Incomparability between communication search classes. -/
def CommClassIncomparable (A B : CommTFNPFamily → Prop) : Prop :=
  (∃ F, A F ∧ ¬ B F) ∧ (∃ G, B G ∧ ¬ A G)

/-- Non-inclusion `A ⊈ B` between communication search classes. -/
def CommClassNotSubset (A B : CommTFNPFamily → Prop) : Prop :=
  ∃ F, A F ∧ ¬ B F

/-- Composition of `CommPolylogReduces` with a polynomial-target `O(1)` black-box query reduction
(`g m ≤ a * (m + 1) ^ deg + b`). -/
theorem commPolylogReduces_comp_poly {d₀ deg a b : Nat} {g : Nat → Nat}
    {F : CommTFNPFamily} {G H : Nat → QueryTFNPProblem}
    (hd₀ : 1 ≤ d₀) (hg : ∀ m, g m ≤ a * (m + 1) ^ deg + b)
    (hFG : CommPolylogReduces F G)
    (hGH : ∀ m, Nonempty (QueryReduces d₀ d₀ (G m) (H (g m)))) :
    CommPolylogReduces F H := by
  rcases hFG with ⟨c₀, k₀, hck⟩
  let c' := 2 * (c₀ + 1) * d₀ + c₀ * deg + a + b + deg + 2
  refine ⟨c', k₀, fun n => ?_⟩
  dsimp only
  let logn := Nat.log 2 (F.inputBits n + 2) + 1
  have hlog : 1 ≤ logn := Nat.le_add_left 1 _
  have hL1 : 1 ≤ logn ^ k₀ := Nat.one_le_pow k₀ logn hlog
  rcases hck n with ⟨M, hMpow, ⟨rFG⟩⟩
  rcases hGH M with ⟨rGH⟩
  let bOld := c₀ * logn ^ k₀
  let bNew := c' * logn ^ k₀
  have hcomp := rFG.compQuery rGH
  have hq_le : d₀ * bOld ≤ bNew := by
    have h2 : d₀ * c₀ ≤ 2 * (c₀ + 1) * d₀ := by nlinarith
    have h1 : d₀ * c₀ ≤ c' := by dsimp [c']; omega
    calc d₀ * (c₀ * logn ^ k₀) = (d₀ * c₀) * logn ^ k₀ := by ring
      _ ≤ c' * logn ^ k₀ := Nat.mul_le_mul_right _ h1
  have hs_le : d₀ * bOld + bOld ≤ bNew := by
    have h2 : (d₀ + 1) * c₀ ≤ 2 * (c₀ + 1) * d₀ := by nlinarith [hd₀]
    have h1 : (d₀ + 1) * c₀ ≤ c' := by dsimp [c']; omega
    calc d₀ * (c₀ * logn ^ k₀) + c₀ * logn ^ k₀ = ((d₀ + 1) * c₀) * logn ^ k₀ := by ring
      _ ≤ c' * logn ^ k₀ := Nat.mul_le_mul_right _ h1
  have haM_le : g M ≤ 2 ^ bNew := by
    have hM1 : M + 1 ≤ 2 ^ (bOld + 1) := by
      have hMpow' : M ≤ 2 ^ bOld := hMpow
      have hpos : 1 ≤ 2 ^ bOld := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hMdeg : (M + 1) ^ deg ≤ 2 ^ ((bOld + 1) * deg) := by
      calc (M + 1) ^ deg ≤ (2 ^ (bOld + 1)) ^ deg := Nat.pow_le_pow_left hM1 deg
        _ = 2 ^ ((bOld + 1) * deg) := (Nat.pow_mul 2 _ _).symm
    have ha_le : a ≤ 2 ^ a := Nat.le_of_lt Nat.lt_two_pow_self
    have hb_le : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
    have hmul : a * (M + 1) ^ deg + b ≤ 2 ^ (a + (bOld + 1) * deg + b + 1) := by
      have hprod : a * (M + 1) ^ deg ≤ 2 ^ (a + (bOld + 1) * deg) := by
        calc a * (M + 1) ^ deg ≤ 2 ^ a * 2 ^ ((bOld + 1) * deg) := Nat.mul_le_mul ha_le hMdeg
          _ = 2 ^ (a + (bOld + 1) * deg) := (Nat.pow_add 2 _ _).symm
      have h1 : 2 ^ (a + (bOld + 1) * deg) ≤ 2 ^ (a + (bOld + 1) * deg + b) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      have h2 : 2 ^ b ≤ 2 ^ (a + (bOld + 1) * deg + b) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
      rw [Nat.pow_succ, Nat.mul_two]
      omega
    have hexp_le : a + (bOld + 1) * deg + b + 1 ≤ bNew := by
      have hlin : (bOld + 1) * deg = (c₀ * deg) * logn ^ k₀ + deg := by
        dsimp [bOld]; ring
      have hpos_sum : a + deg + b + 1 ≤ (a + deg + b + 1) * logn ^ k₀ :=
        Nat.le_mul_of_pos_right _ hL1
      have hcoeff : c₀ * deg + (a + deg + b + 1) ≤ c' := by
        dsimp [c']; omega
      calc a + (bOld + 1) * deg + b + 1
          = (c₀ * deg) * logn ^ k₀ + (a + deg + b + 1) := by rw [hlin]; ring
        _ ≤ (c₀ * deg) * logn ^ k₀ + (a + deg + b + 1) * logn ^ k₀ :=
          Nat.add_le_add_left hpos_sum _
        _ = (c₀ * deg + (a + deg + b + 1)) * logn ^ k₀ := by ring
        _ ≤ c' * logn ^ k₀ := Nat.mul_le_mul_right _ hcoeff
    exact le_trans (hg M) (le_trans hmul (Nat.pow_le_pow_right (by decide) hexp_le))
  exact ⟨g M, haM_le, ⟨hcomp.mono hq_le hs_le⟩⟩

/-- Composition of `CommPolylogReduces` with a linear-target `O(1)` black-box query reduction. -/
theorem commPolylogReduces_comp_linear {d₀ a b : Nat} {g : Nat → Nat}
    {F : CommTFNPFamily} {G H : Nat → QueryTFNPProblem}
    (hd₀ : 1 ≤ d₀) (hg : ∀ m, g m ≤ a * m + b) (hFG : CommPolylogReduces F G)
    (hGH : ∀ m, Nonempty (QueryReduces d₀ d₀ (G m) (H (g m)))) :
    CommPolylogReduces F H :=
  commPolylogReduces_comp_poly (deg := 1) (a := a) (b := b) hd₀
    (fun m => by
      have h1 := hg m
      have h2 : a * m ≤ a * (m + 1) ^ 1 := by
        simpa [Nat.pow_one] using Nat.mul_le_mul_left a (Nat.le_succ m)
      omega)
    hFG hGH

/-- Any `InFPcc` communication search family belongs to `CommPolylogReduces F G` whenever `G M₀`
has nonempty answer type and `M₀ ≤ 2 ^ c`. -/
theorem fpcc_subset_commPolylogReduces {F : CommTFNPFamily} {G : Nat → QueryTFNPProblem}
    (M₀ : Nat) (hAns : Nonempty (G M₀).Ans) (hfp : InFPcc F) : CommPolylogReduces F G := by
  rcases hfp with ⟨cost, ⟨c, k, hck⟩, hsol⟩
  refine ⟨c + M₀, k, fun n => ?_⟩
  obtain ⟨π, hcost, hverify⟩ := hsol n
  have hlog1 : 1 ≤ (Nat.log 2 (F.inputBits n + 2) + 1) ^ k :=
    Nat.one_le_pow k _ (Nat.le_add_left 1 _)
  have hM₀_le : M₀ ≤ 2 ^ ((c + M₀) * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k) :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hcost_le : cost n ≤ (c + M₀) * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k :=
    le_trans (hck n) (Nat.mul_le_mul_right _ (Nat.le_add_right c M₀))
  exact ⟨M₀, hM₀_le, ⟨(CommToQueryReduces.ofRelCC (G M₀) π
    (le_trans hcost hcost_le) hverify hAns).mono (Nat.zero_le _) (le_refl _)⟩⟩

/-- `FP^{cc} ⊆ SOPL^{cc}`. -/
theorem fpcc_subset_soplcc {F : CommTFNPFamily} (h : InFPcc F) : InSOPLcc F :=
  fpcc_subset_commPolylogReduces 0 ⟨(none : Option (Fin 1))⟩ h

/-- `FP^{cc} ⊆ PLS^{cc}`. -/
theorem fpcc_subset_plscc {F : CommTFNPFamily} (h : InFPcc F) : InPLScc F :=
  fpcc_subset_commPolylogReduces 0 (G := iterProblem) ⟨(0 : Fin 1)⟩ h

/-- `FP^{cc} ⊆ PPAD^{cc}`. -/
theorem fpcc_subset_ppadcc {F : CommTFNPFamily} (h : InFPcc F) : InPPADcc F :=
  fpcc_subset_commPolylogReduces 0 ⟨(none : Option (Fin 1))⟩ h

/-- `FP^{cc} ⊆ PPADS^{cc}`. -/
theorem fpcc_subset_ppadscc {F : CommTFNPFamily} (h : InFPcc F) : InPPADScc F :=
  fpcc_subset_commPolylogReduces 0 ⟨(none : Option (Fin 1))⟩ h

/-- `FP^{cc} ⊆ PPA^{cc}`. -/
theorem fpcc_subset_ppacc {F : CommTFNPFamily} (h : InFPcc F) : InPPAcc F :=
  fpcc_subset_commPolylogReduces 0 (G := lonelyProblem) (by exact ⟨(0 : Fin 1)⟩) h

/-- `FP^{cc} ⊆ PPP^{cc}`. -/
theorem fpcc_subset_pppcc {F : CommTFNPFamily} (h : InFPcc F) : InPPPcc F :=
  fpcc_subset_commPolylogReduces 1 (G := pigeonProblem) (by exact ⟨(0 : Fin 1)⟩) h

/-- `SOPL^{cc} ⊆ PPADS^{cc}`. -/
theorem soplcc_subset_ppadscc {F : CommTFNPFamily} (h : InSOPLcc F) : InPPADScc F :=
  commPolylogReduces_comp_linear (d₀ := 4) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) h
    (fun m => ⟨((sopl_reduces_to_ppads m).mono (qd' := 4) (sd' := 4) (by decide) (by decide))⟩)

/-- `SOPL^{cc} ⊆ PLS^{cc}`. -/
theorem soplcc_subset_plscc {F : CommTFNPFamily} (h : InSOPLcc F) : InPLScc F :=
  commPolylogReduces_comp_poly (deg := 2) (a := 1) (b := 0)
    (g := fun m => (m + 1) * (m + 1)) (by decide)
    (fun m => by simp [Nat.pow_two]) h
    (fun m => ⟨sopl_reduces_to_pls m⟩)

/-- `SOPL^{cc} ⊆ PPADS^{cc} ∩ PLS^{cc}`. -/
theorem soplcc_subset_ppads_cap_plscc {F : CommTFNPFamily} (h : InSOPLcc F) :
    InPPADSCapPLScc F :=
  ⟨soplcc_subset_ppadscc h, soplcc_subset_plscc h⟩

/-- `PPAD^{cc} ⊆ PPADS^{cc}`. -/
theorem ppadcc_subset_ppadscc {F : CommTFNPFamily} (h : InPPADcc F) : InPPADScc F :=
  commPolylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) h
    (fun m => ⟨((ppad_reduces_to_ppads m).mono (qd' := 1) (sd' := 1) (by decide) (by decide))⟩)

/-- `PPADS^{cc} ⊆ PPP^{cc}`. -/
theorem ppadscc_subset_pppcc {F : CommTFNPFamily} (h : InPPADScc F) : InPPPcc F :=
  commPolylogReduces_comp_linear (d₀ := 10) (a := 1) (b := 1) (g := fun m => m + 1)
    (by decide) (fun m => by omega) h (fun m =>
      ⟨(((sinkOfLine_pad m).transPureSol (ppads_reduces_to_ppp (m + 1) (by omega))).mono
        (qd' := 10) (sd' := 10) (by decide) (by decide))⟩)

/-- `PPAD^{cc} ⊆ PPA^{cc}`. -/
theorem ppadcc_subset_ppacc {F : CommTFNPFamily} (h : InPPADcc F) : InPPAcc F :=
  commPolylogReduces_comp_linear (d₀ := 4) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) h
    (fun m => ⟨((ppad_reduces_to_ppa m).mono (qd' := 4) (sd' := 4) (by decide) (by decide))⟩)

/-- `PPA^{cc} ⊆ PPA_2^{cc}`. -/
theorem ppacc_subset_ppa2cc {F : CommTFNPFamily} (h : InPPAcc F) : InPPAPcc 2 (by decide) F :=
  commPolylogReduces_comp_linear (d₀ := 2) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) h
    (fun m => ⟨((lonely_reduces_to_mod2Count m).mono (qd' := 2) (sd' := 2)
      (by decide) (by decide))⟩)

/-- `PPA_2^{cc} ⊆ PPA^{cc}`. -/
theorem ppa2cc_subset_ppacc {F : CommTFNPFamily} (h : InPPAPcc 2 (by decide) F) : InPPAcc F :=
  commPolylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 0) (g := id)
    (by decide) (fun m => by simp) h
    (fun m => ⟨((mod2Count_reduces_to_lonely m).mono (qd' := 1) (sd' := 1)
      (by decide) (by decide))⟩)

/-- Exact equivalence `PPA^{cc} = PPA_2^{cc}`. -/
theorem ppacc_eq_ppa2cc (F : CommTFNPFamily) : InPPAcc F ↔ InPPAPcc 2 (by decide) F :=
  ⟨ppacc_subset_ppa2cc, ppa2cc_subset_ppacc⟩

/-- `PWPP^{cc} ⊆ PPP^{cc}`. -/
theorem pwppcc_subset_pppcc {F : CommTFNPFamily} (h : InPWPPcc F) : InPPPcc F :=
  commPolylogReduces_comp_linear (d₀ := 1) (a := 1) (b := 1) (g := fun m => m + 1)
    (by decide) (fun m => by omega) h
    (fun m => ⟨((pwpp_reduces_to_ppp m).mono (qd' := 1) (sd' := 1) (by decide) (by decide))⟩)

/-- Master `TFNP^{cc}` unconditional inclusion lattice combining `FP^{cc}`, `SOPL^{cc}`,
`PPAD^{cc}`, `PPADS^{cc}`, `PPA^{cc} = PPA_2^{cc}`, `PWPP^{cc}`, `PPP^{cc}`, and `PLS^{cc}`. -/
theorem tfnpcc_inclusion_lattice (F : CommTFNPFamily) :
    (InFPcc F → InSOPLcc F ∧ InPPADcc F ∧ InPPADScc F ∧ InPPAcc F ∧ InPPPcc F ∧ InPLScc F) ∧
    (InSOPLcc F → InPPADSCapPLScc F) ∧
    (InPPADcc F → InPPADScc F) ∧
    (InPPADScc F → InPPPcc F) ∧
    (InPPADcc F → InPPAcc F) ∧
    (InPPAcc F ↔ InPPAPcc 2 (by decide) F) ∧
    (InPWPPcc F → InPPPcc F) :=
  ⟨fun h => ⟨fpcc_subset_soplcc h, fpcc_subset_ppadcc h, fpcc_subset_ppadscc h,
      fpcc_subset_ppacc h, fpcc_subset_pppcc h, fpcc_subset_plscc h⟩,
   soplcc_subset_ppads_cap_plscc, ppadcc_subset_ppadscc, ppadscc_subset_pppcc,
   ppadcc_subset_ppacc, ppacc_eq_ppa2cc F, pwppcc_subset_pppcc⟩

/-! ## Section 4: Boolean Oracle Encodings, `Ind_{M^5}` Lifting, & Unconditional `FP^{cc}` Lower Bounds -/

/-- Boolean query relation lifted along `Ind_m^n` from a query search problem `S` whose queries
have type `Fin n` and answers `Bool`. -/
def liftedQueryRel {n : Nat} (S : QueryTFNPProblem) (hQ : S.Q = Fin n) (hAns : S.Ans = Bool)
    (m : Nat) : XDom n m → YDom n m → S.Sol → Prop :=
  liftedRel (fun z s => S.Verify (fun q => cast hAns.symm (z (cast hQ q))) s) m

/-- Two-party total search problem `S ∘ Ind_m^n` obtained by composing Boolean-query search
problem `S` (`S.Q = Fin n`, `S.Ans = Bool`) with `Ind_m^n`. -/
def liftedQueryCommProb {n : Nat} (S : QueryTFNPProblem) (hQ : S.Q = Fin n) (hAns : S.Ans = Bool)
    (m : Nat) : CommTFNPProblem where
  X := XDom n m
  Y := YDom n m
  Sol := S.Sol
  Verify := liftedQueryRel S hQ hAns m
  total x y := S.total (fun q => cast hAns.symm (indAssign x y (cast hQ q)))

/-- Boolean oracle encoding of an arbitrary finite-oracle `QueryTFNPProblem` into
`numQueries * bitsPerAns` Boolean query bits, witnessing `O(bitsPerAns)` simulation in both
directions. -/
structure BoolQueryEncoding (S : QueryTFNPProblem) (numQueries bitsPerAns : Nat) where
  -- Bijection `S.Q → Fin numQueries`.
  qToFin : S.Q → Fin numQueries
  -- Inverse `Fin numQueries → S.Q`.
  finToQ : Fin numQueries → S.Q
  -- Left inverse proof.
  q_left_inv : ∀ q, finToQ (qToFin q) = q
  -- Right inverse proof.
  q_right_inv : ∀ i, qToFin (finToQ i) = i
  -- Encode answers of `S` into `bitsPerAns` Booleans.
  encodeAns : S.Ans → (Fin bitsPerAns → Bool)
  -- Decode `bitsPerAns` Booleans back to `S.Ans`.
  decodeAns : (Fin bitsPerAns → Bool) → S.Ans
  -- Round-trip identity `decodeAns (encodeAns a) = a`.
  decode_encode : ∀ a, decodeAns (encodeAns a) = a

/-- Decode an oracle `S.Q → S.Ans` from a Boolean assignment of length `k * w` under `E`. -/
def BoolQueryEncoding.decodeOracle {S : QueryTFNPProblem} {k w : Nat}
    (E : BoolQueryEncoding S k w) (z : Assignment (k * w)) : S.Q → S.Ans :=
  fun q => E.decodeAns (fun j => z ⟨(E.qToFin q).val * w + j.val, by
    have hq := (E.qToFin q).isLt
    have hj := j.isLt
    nlinarith⟩)

/-- Booleanized query problem `E.toBoolProb` (`Q = Fin (k * w)`, `Ans = Bool`) equivalent to `S`. -/
def BoolQueryEncoding.toBoolProb {S : QueryTFNPProblem} {k w : Nat}
    (E : BoolQueryEncoding S k w) : QueryTFNPProblem where
  Q := Fin (k * w)
  Ans := Bool
  Sol := S.Sol
  Verify z s := S.Verify (E.decodeOracle z) s
  total z := S.total (E.decodeOracle z)

/-- Helper converting a natural number `< 2 ^ w` to its `w`-bit Boolean vector. -/
def natToBits (w x : Nat) : Fin w → Bool :=
  fun j => Nat.testBit x j.val

/-- Helper reconstructing a natural number `< 2 ^ w` from its `w`-bit Boolean vector. -/
def bitsToNat : (w : Nat) → (Fin w → Bool) → Nat
  | 0, _ => 0
  | w + 1, b => (if b ⟨0, Nat.zero_lt_succ w⟩ then 1 else 0) + 2 * bitsToNat w (fun j => b j.succ)

/-- `bitsToNat w f < 2 ^ w`. -/
theorem bitsToNat_lt : ∀ (w : Nat) (b : Fin w → Bool), bitsToNat w b < 2 ^ w
  | 0, _ => by dsimp only [bitsToNat]; decide
  | w + 1, b => by
    have ih := bitsToNat_lt w (fun j => b j.succ)
    dsimp only [bitsToNat]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2]
    split_ifs <;> omega

/-- Exact round-trip `bitsToNat w (natToBits w x) = x` whenever `x < 2 ^ w`. -/
theorem bitsToNat_natToBits : ∀ (w x : Nat), x < 2 ^ w → bitsToNat w (natToBits w x) = x
  | 0, x, hx => by simp only [Nat.pow_zero] at hx; dsimp only [bitsToNat]; omega
  | w + 1, x, hx => by
    have hdiv : x / 2 < 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2] at hx; omega
    have ih := bitsToNat_natToBits w (x / 2) hdiv
    have hshift : (fun j : Fin w => natToBits (w + 1) x j.succ) = natToBits w (x / 2) := by
      funext j
      dsimp only [natToBits, Fin.val_succ]
      rw [Nat.testBit_succ]
    have hbit0 : natToBits (w + 1) x ⟨0, Nat.zero_lt_succ w⟩ = decide (x % 2 = 1) := by
      dsimp only [natToBits]
      rw [Nat.testBit_zero]
    dsimp only [bitsToNat]
    rw [hshift, ih, hbit0]
    have hmod2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hmod2 with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Identity `BoolQueryEncoding` for any problem already having `Q = Fin n` and `Ans = Bool`. -/
def idBoolEncoding {n : Nat} (S : QueryTFNPProblem) (hQ : S.Q = Fin n) (hAns : S.Ans = Bool) :
    BoolQueryEncoding S n 1 where
  qToFin q := cast hQ q
  finToQ i := cast hQ.symm i
  q_left_inv q := by simp
  q_right_inv i := by simp
  encodeAns a _ := cast hAns a
  decodeAns b := cast hAns.symm (b 0)
  decode_encode a := by simp

/-- Canonical `BoolQueryEncoding` for `Fin k → Fin r` problems (`Iter`, `Pigeon`, `WeakPigeon`,
`Lonely`, `ModPCount`) using `w = Nat.log 2 (r + 1) + 1` bits per answer (`r > 0`). -/
def finAnsBoolEncoding {k r : Nat} (hr : 0 < r) (S : QueryTFNPProblem)
    (hQ : S.Q = Fin k) (hAns : S.Ans = Fin r) :
    BoolQueryEncoding S k (Nat.log 2 (r + 1) + 1) where
  qToFin q := cast hQ q
  finToQ i := cast hQ.symm i
  q_left_inv q := by simp
  q_right_inv i := by simp
  encodeAns a := natToBits (Nat.log 2 (r + 1) + 1) (cast hAns a).val
  decodeAns b :=
    let v := bitsToNat (Nat.log 2 (r + 1) + 1) b
    cast hAns.symm (if hv : v < r then ⟨v, hv⟩ else ⟨0, hr⟩)
  decode_encode a := by
    have ha_lt : (cast hAns a).val < 2 ^ (Nat.log 2 (r + 1) + 1) := by
      have h1 : (cast hAns a).val < r + 2 := Nat.lt_trans (cast hAns a).isLt (by omega)
      have h2 : r + 1 < 2 ^ (Nat.log 2 (r + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (r + 1)
      omega
    have hbt := bitsToNat_natToBits (Nat.log 2 (r + 1) + 1) (cast hAns a).val ha_lt
    dsimp only
    simp only [hbt, (cast hAns a).isLt, ↓reduceDIte]
    simp

/-- Helper decision tree querying `b₀, ..., b_{w-1}` of a `BoolQueryEncoding.toBoolProb` starting
at variable `base` to reconstruct the vector `Fin w → Bool`. -/
def readBitsDT {n : Nat} (base : Nat) :
    (k w : Nat) → (hbd : base + k ≤ n) →
      QueryTFNP.QueryDT (Fin n) Bool (Fin w → Bool)
  | 0, w, _ => .leaf (fun _ => false)
  | k + 1, w, hbd =>
    .branch ⟨base, by omega⟩ fun bit =>
      (readBitsDT (base + 1) k w (by omega)).bind fun rest =>
        .leaf fun j =>
          if j.val + 1 + k = w then bit else rest j

private theorem readBitsDT_depthLe {n : Nat} :
    ∀ (base k w : Nat) (hbd : base + k ≤ n), (readBitsDT base k w hbd).DepthLe k
  | _, 0, _, _ => trivial
  | base, k + 1, w, hbd => by
    intro bit
    exact QueryTFNP.QueryDT.depthLe_mono (Nat.le_of_eq (Nat.add_zero k))
      (QueryTFNP.QueryDT.bind_depthLe (readBitsDT_depthLe (base + 1) k w (by omega))
        (fun _ => by trivial))

private theorem readBitsDT_eval {n : Nat} (z : Assignment n) :
    ∀ (base k w : Nat) (hbd : base + k ≤ n) (j : Fin w)
      (hkw : k ≤ w) (hj : w - k ≤ j.val),
      (readBitsDT base k w hbd).eval z j = z ⟨base + (j.val - (w - k)), by
        have := j.isLt; omega⟩
  | _, 0, _, _, j, _, hj => by have := j.isLt; omega
  | base, k + 1, w, hbd, j, hkw, hj => by
    dsimp only [readBitsDT, QueryTFNP.QueryDT.eval]
    rw [QueryTFNP.QueryDT.bind_eval]
    dsimp only [QueryTFNP.QueryDT.eval]
    by_cases heq : j.val + 1 + k = w
    · rw [ite_true_rw heq]
      have hsub : j.val - (w - (k + 1)) = 0 := by omega
      simp [hsub]
    · rw [ite_false_rw heq]
      have hj' : w - k ≤ j.val := by omega
      have hbd' : (base + 1) + k ≤ n := by omega
      rw [readBitsDT_eval z (base + 1) k w hbd' j (by omega) hj']
      have heq_idx : base + 1 + (j.val - (w - k)) = base + (j.val - (w - (k + 1))) := by omega
      simp [heq_idx]

/-- Helper query decision tree for `BoolQueryEncoding.orig_reduces_to_bool`. -/
def BoolQueryEncoding.origToBoolQuery {S : QueryTFNPProblem} {k w : Nat}
    (E : BoolQueryEncoding S k w) (q : Fin (k * w)) :
    QueryTFNP.QueryDT S.Q S.Ans Bool :=
  if hw : w = 0 then .leaf false
  else
    have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    let qi : Fin k := ⟨q.val / w, Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ q.isLt)⟩
    let bi : Fin w := ⟨q.val % w, Nat.mod_lt _ hwpos⟩
    .branch (E.finToQ qi) fun ans => .leaf (E.encodeAns ans bi)

/-- Evaluation of `origToBoolQuery` on index `(qToFin q₀) * w + j`. -/
theorem BoolQueryEncoding.origToBoolQuery_eval {S : QueryTFNPProblem} {k w : Nat}
    (E : BoolQueryEncoding S k w) (x : S.Q → S.Ans) (q₀ : S.Q) (j : Fin w) :
    (E.origToBoolQuery ⟨(E.qToFin q₀).val * w + j.val, by
      have := (E.qToFin q₀).isLt; have := j.isLt; nlinarith⟩).eval x =
      E.encodeAns (x q₀) j := by
  have hw : w ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hwpos : 0 < w := Nat.pos_of_ne_zero hw
  dsimp only [BoolQueryEncoding.origToBoolQuery]
  simp only [hw, ↓reduceDIte, QueryTFNP.QueryDT.eval]
  have hdiv : ((E.qToFin q₀).val * w + j.val) / w = (E.qToFin q₀).val := by
    rw [Nat.mul_comm _ w, Nat.mul_add_div hwpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : ((E.qToFin q₀).val * w + j.val) % w = j.val := Nat.mul_add_mod_of_lt j.isLt
  have hqeq : (⟨((E.qToFin q₀).val * w + j.val) / w,
      Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸
        (by have := (E.qToFin q₀).isLt; have := j.isLt; nlinarith :
          (E.qToFin q₀).val * w + j.val < k * w))⟩ : Fin k) = E.qToFin q₀ := Fin.ext hdiv
  have hjfin : (⟨((E.qToFin q₀).val * w + j.val) % w, Nat.mod_lt _ hwpos⟩ : Fin w) = j :=
    Fin.ext hmod
  rw [hqeq, E.q_left_inv, hjfin]

/-- Forward simulation: `S` reduces to `E.toBoolProb` in depth `(1, 0)` (each bit of `E`
needs only `1` query to `S`). -/
def BoolQueryEncoding.orig_reduces_to_bool {S : QueryTFNPProblem} {k w : Nat}
    (E : BoolQueryEncoding S k w) : QueryReduces 1 0 S E.toBoolProb where
  queryMap := E.origToBoolQuery
  solMap s := .leaf s
  queryDepth q := by
    dsimp only [BoolQueryEncoding.origToBoolQuery]
    split_ifs
    · trivial
    · intro _; trivial
  solDepth _ := trivial
  sound x s hs := by
    dsimp only [BoolQueryEncoding.toBoolProb] at hs ⊢
    dsimp only [QueryTFNP.QueryDT.eval]
    have heq_or : E.decodeOracle (fun q => (E.origToBoolQuery q).eval x) = x := by
      funext q₀
      dsimp only [BoolQueryEncoding.decodeOracle]
      have hsub : (fun j : Fin w => (E.origToBoolQuery ⟨(E.qToFin q₀).val * w + j.val, by
          have := (E.qToFin q₀).isLt; have := j.isLt; nlinarith⟩).eval x) =
          E.encodeAns (x q₀) := by
        funext j; exact E.origToBoolQuery_eval x q₀ j
      rw [hsub, E.decode_encode]
    rw [heq_or] at hs
    exact hs

/-- Backward simulation: `E.toBoolProb` reduces to `S` in depth `(w, 0)`. -/
def BoolQueryEncoding.bool_reduces_to_orig {S : QueryTFNPProblem} {k w : Nat}
    (E : BoolQueryEncoding S k w) : QueryReduces w 0 E.toBoolProb S where
  queryMap q :=
    (readBitsDT ((E.qToFin q).val * w) w w (by
      have hqk := (E.qToFin q).isLt
      have hmul : ((E.qToFin q).val + 1) * w ≤ k * w := Nat.mul_le_mul_right w hqk
      nlinarith)).bind fun bits => .leaf (E.decodeAns bits)
  solMap s := .leaf s
  queryDepth q := QueryTFNP.QueryDT.depthLe_mono (Nat.le_of_eq (Nat.add_zero w))
    (QueryTFNP.QueryDT.bind_depthLe
      (readBitsDT_depthLe ((E.qToFin q).val * w) w w (by
        have hqk := (E.qToFin q).isLt
        have hmul : ((E.qToFin q).val + 1) * w ≤ k * w := Nat.mul_le_mul_right w hqk
        nlinarith))
      (fun _ => by trivial))
  solDepth _ := trivial
  sound z s hs := by
    dsimp only [BoolQueryEncoding.toBoolProb] at z hs ⊢
    dsimp only [QueryTFNP.QueryDT.eval]
    have hrec : (fun q : S.Q =>
        ((readBitsDT ((E.qToFin q).val * w) w w (by
          have hqk := (E.qToFin q).isLt
          have hmul : ((E.qToFin q).val + 1) * w ≤ k * w := Nat.mul_le_mul_right w hqk
          nlinarith)).bind
          fun bits => QueryDT.leaf (E.decodeAns bits)).eval z) = E.decodeOracle z := by
      funext q
      rw [QueryTFNP.QueryDT.bind_eval]
      dsimp only [QueryTFNP.QueryDT.eval, BoolQueryEncoding.decodeOracle]
      congr 1
      funext j
      rw [readBitsDT_eval z ((E.qToFin q).val * w) w w _ j (le_refl w) (by omega)]
      simp
    rw [hrec] at hs
    exact hs

/-- Communication protocol evaluating coordinate `v : Fin n` under `Ind_m^n` in
`Nat.log 2 m + 2` bits (from `gpw_trivial_cc_upper_bound_fn`). -/
noncomputable def indCoordProtocol {n m : Nat} (hm : 0 < m) (v : Fin n) :
    DetCommProtocol (XDom n m) (YDom n m) Bool :=
  Classical.choose
    (gpw_trivial_cc_upper_bound_fn (n := n) (m := m) (f := fun z : Assignment n => z v)
      (d := 1) hm ⟨.branch v .leaf, by simp [dtDepth], fun _ => rfl⟩)

/-- Cost bound `≤ Nat.log 2 m + 2` for `indCoordProtocol`. -/
theorem indCoordProtocol_ccCost {n m : Nat} (hm : 0 < m) (v : Fin n) :
    (indCoordProtocol hm v).ccCost ≤ Nat.log 2 m + 2 := by
  have hspec := Classical.choose_spec
    (gpw_trivial_cc_upper_bound_fn (n := n) (m := m) (f := fun z : Assignment n => z v)
      (d := 1) hm ⟨.branch v .leaf, by simp [dtDepth], fun _ => rfl⟩)
  simpa [indCoordProtocol] using hspec.1

/-- Evaluation identity `(indCoordProtocol hm v).eval x y = indAssign x y v`. -/
theorem indCoordProtocol_eval {n m : Nat} (hm : 0 < m) (v : Fin n) (x : XDom n m) (y : YDom n m) :
    (indCoordProtocol hm v).eval x y = indAssign x y v := by
  have hspec := Classical.choose_spec
    (gpw_trivial_cc_upper_bound_fn (n := n) (m := m) (f := fun z : Assignment n => z v)
      (d := 1) hm ⟨.branch v .leaf, by simp [dtDepth], fun _ => rfl⟩)
  exact hspec.2 x y

/-- **Upper-Bound Lifting Along `Ind_m^n` (`queryReduces_lifts_to_comm`):**
Every `(qd, sd)`-depth query reduction from Boolean-query problem `S` (`Q = Fin n, Ans = Bool`)
to `Q` lifts directly to a `CommToQueryReduces` protocol on `liftedQueryCommProb S m` with
communication costs `qd * (Nat.log 2 m + 2)` and `sd * (Nat.log 2 m + 2)`. -/
noncomputable def queryReduces_lifts_to_comm {n m qd sd : Nat} (hm : 0 < m)
    {S Q : QueryTFNPProblem} (hQ : S.Q = Fin n) (hAns : S.Ans = Bool)
    (r : QueryReduces qd sd S Q) :
    CommToQueryReduces (qd * (Nat.log 2 m + 2)) (sd * (Nat.log 2 m + 2))
      (liftedQueryCommProb S hQ hAns m) Q where
  queryProto q :=
    @evalDTWithComm (XDom n m) (YDom n m) S.Q S.Ans Q.Ans
      (fun qS : S.Q => detCommMap (cast hAns.symm) (indCoordProtocol hm (cast hQ qS)))
      (r.queryMap q)
  solProto s :=
    @evalDTWithComm (XDom n m) (YDom n m) S.Q S.Ans S.Sol
      (fun qS : S.Q => detCommMap (cast hAns.symm) (indCoordProtocol hm (cast hQ qS)))
      (r.solMap s)
  queryCost q := by
    dsimp only [liftedQueryCommProb]
    refine @evalDTWithComm_ccCost_le (XDom n m) (YDom n m) S.Q S.Ans Q.Ans _
      (Nat.log 2 m + 2) (fun qS => ?_) qd (r.queryMap q) (r.queryDepth q)
    rw [detCommMap_ccCost]
    exact indCoordProtocol_ccCost hm (cast hQ qS)
  solCost s := by
    dsimp only [liftedQueryCommProb]
    refine @evalDTWithComm_ccCost_le (XDom n m) (YDom n m) S.Q S.Ans S.Sol _
      (Nat.log 2 m + 2) (fun qS => ?_) sd (r.solMap s) (r.solDepth s)
    rw [detCommMap_ccCost]
    exact indCoordProtocol_ccCost hm (cast hQ qS)
  sound x y s hs := by
    dsimp only [liftedQueryCommProb, liftedQueryRel, liftedRel] at x y hs ⊢
    let proto : S.Q → DetCommProtocol (XDom n m) (YDom n m) S.Ans :=
      fun qS => detCommMap (cast hAns.symm) (indCoordProtocol hm (cast hQ qS))
    have hsim : (fun qS : S.Q => (proto qS).eval x y) =
        fun qS => cast hAns.symm (indAssign x y (cast hQ qS)) := by
      funext qS
      dsimp only [proto]
      rw [detCommMap_eval, indCoordProtocol_eval]
    change S.Verify (fun q => cast hAns.symm (indAssign x y (cast hQ q)))
      ((@evalDTWithComm (XDom n m) (YDom n m) S.Q S.Ans S.Sol proto (r.solMap s)).eval x y)
    rw [evalDTWithComm_eval, hsim]
    have hs' : Q.Verify (fun q => (r.queryMap q).eval
        (fun qS => cast hAns.symm (indAssign x y (cast hQ qS)))) s := by
      change Q.Verify (fun q => (@evalDTWithComm (XDom n m) (YDom n m) S.Q S.Ans Q.Ans
        proto (r.queryMap q)).eval x y) s at hs
      simpa [evalDTWithComm_eval, hsim] using hs
    exact r.sound _ s hs'

/-- **Polylog Upper-Bound Lifting (`polylogReduces_lifts_to_comm`):**
If `S_bool n` (`Q = Fin (nVars n)`, `Ans = Bool`) polylog-reduces to canonical query class `G`
(`PolylogReduces S_bool G`), and the lifted family `F` has `F.prob n = liftedQueryCommProb (S_bool n) m_n`
with `Nat.log 2 (m_n + 2) + 1 ≤ polylog(F.inputBits n)` and `polylog(n) ≤ polylog(F.inputBits n)`,
then `CommPolylogReduces F G`! -/
theorem polylogReduces_lifts_to_comm {F : CommTFNPFamily} {G : Nat → QueryTFNPProblem}
    {nVars : Nat → Nat} {m : Nat → Nat} {S : Nat → QueryTFNPProblem}
    (hQ : ∀ n, (S n).Q = Fin (nVars n)) (hAns : ∀ n, (S n).Ans = Bool)
    (hm : ∀ n, 0 < m n)
    (hF : ∀ n, F.prob n = liftedQueryCommProb (S n) (hQ n) (hAns n) (m n))
    (hIn : ∃ cI kI : Nat, ∀ n,
      n + 2 ≤ F.inputBits n + 2 ∧
      Nat.log 2 (m n) + 2 ≤ cI * (Nat.log 2 (F.inputBits n + 2) + 1) ^ kI)
    (hred : PolylogReduces S G) :
    CommPolylogReduces F G := by
  rcases hred with ⟨c, k, hck⟩
  rcases hIn with ⟨cI, kI, hInput⟩
  refine ⟨c * cI + c, k + kI, fun n => ?_⟩
  dsimp only
  have ⟨hn_le, hm_le⟩ := hInput n
  have hlog_mono : Nat.log 2 (n + 2) + 1 ≤ Nat.log 2 (F.inputBits n + 2) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right hn_le) 1
  have hpow_mono : (Nat.log 2 (n + 2) + 1) ^ k ≤ (Nat.log 2 (F.inputBits n + 2) + 1) ^ k :=
    Nat.pow_le_pow_left hlog_mono k
  let bS := c * (Nat.log 2 (n + 2) + 1) ^ k
  let bF := (c * cI + c) * (Nat.log 2 (F.inputBits n + 2) + 1) ^ (k + kI)
  rcases hck n with ⟨M, hM, ⟨r⟩⟩
  have hb_mul : bS * (Nat.log 2 (m n) + 2) ≤ bF := by
    have hL1 : 1 ≤ Nat.log 2 (F.inputBits n + 2) + 1 := Nat.le_add_left 1 _
    calc bS * (Nat.log 2 (m n) + 2)
        ≤ (c * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k) *
            (cI * (Nat.log 2 (F.inputBits n + 2) + 1) ^ kI) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c hpow_mono) hm_le
      _ = (c * cI) * (Nat.log 2 (F.inputBits n + 2) + 1) ^ (k + kI) := by
          rw [Nat.pow_add]; ring
      _ ≤ bF := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hb_le : bS ≤ bF := by
    have hp1 : 1 ≤ (Nat.log 2 (F.inputBits n + 2) + 1) ^ kI :=
      Nat.one_le_pow kI _ (Nat.le_add_left 1 _)
    have hp_k : (Nat.log 2 (n + 2) + 1) ^ k ≤
        (Nat.log 2 (F.inputBits n + 2) + 1) ^ (k + kI) := by
      rw [Nat.pow_add]
      exact le_trans hpow_mono (Nat.le_mul_of_pos_right _ hp1)
    calc bS ≤ c * (Nat.log 2 (F.inputBits n + 2) + 1) ^ (k + kI) :=
          Nat.mul_le_mul_left c hp_k
      _ ≤ bF := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hM_le : M ≤ 2 ^ bF := le_trans hM (Nat.pow_le_pow_right (by decide) hb_le)
  have rLifted := (queryReduces_lifts_to_comm (hm n) (hQ n) (hAns n) r).mono hb_mul hb_mul
  refine ⟨M, hM_le, ⟨?_⟩⟩
  rw [hF n]
  exact rLifted

/-- **Unconditional `FP^{cc}` Lower-Bound Lifting via GPW (`gpw_lift_fpcc_to_dt`):**
Any `c`-bit deterministic communication protocol solving `liftedQueryCommProb S hQ hAns (M^5)`
(`1 ≤ n`, `256 * n ≤ M`) induces a query decision tree solving `S` of depth `d` with
`d * Nat.log 2 (M ^ 5) ≤ 12 * c` and `d * Nat.log 2 M ≤ 2 * c`. -/
theorem gpw_lift_fpcc_to_dt {n M c : Nat} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (S : QueryTFNPProblem) (hQ : S.Q = Fin n) (hAns : S.Ans = Bool)
    (hcc : HasRelCCCost (liftedQueryCommProb S hQ hAns (M ^ 5)).Verify c) :
    ∃ d : Nat,
      SolvesDT d (QueryTFNPProblem.mk (Fin n) Bool S.Sol
        (fun x s => S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s)
        (fun x => S.total (fun q => cast hAns.symm (x (cast hQ q))))) ∧
      d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  have hcc' : HasRelCCCost (liftedRel
      (fun (z : Assignment n) (s : S.Sol) =>
        S.Verify (fun q => cast hAns.symm (z (cast hQ q))) s) (M ^ 5)) c := hcc
  obtain ⟨d, hdt, hlog1, hlog5⟩ := gpw_lifting_rel hn hM hcc'
  exact ⟨d, (hasRelDTDepth_iff_solvesDT S hQ hAns d).mp hdt, hlog1, hlog5⟩

/-! ## Section 5: Unrestricted `InPLScc` → `RectDAG` Compilation & `InPPPcc ⊈ InPLScc` -/

private inductive SpecNode (X Y Out : Type) where
  | leaf (r : Rect X Y) (o : Out)
  | internal (r : Rect X Y) (l rgt : Nat)
  | jump (r : Rect X Y) (revPos : Nat)

private def SpecNode.rect {X Y Out : Type} : SpecNode X Y Out → Rect X Y
  | .leaf r _ => r
  | .internal r _ _ => r
  | .jump r _ => r

private def shiftSpecNode {X Y Out : Type} (off : Nat) : SpecNode X Y Out → SpecNode X Y Out
  | .leaf r o => .leaf r o
  | .internal r l rgt => .internal r (l + off) (rgt + off)
  | .jump r rp => .jump r rp

private theorem shiftSpecNode_rect {X Y Out : Type} (off : Nat) (nd : SpecNode X Y Out) :
    (shiftSpecNode off nd).rect = nd.rect := by
  cases nd <;> rfl

private def shiftSpecList {X Y Out : Type} (off : Nat) :
    List (SpecNode X Y Out) → List (SpecNode X Y Out)
  | [] => []
  | nd :: rest => shiftSpecNode off nd :: shiftSpecList off rest

private theorem shiftSpecList_length {X Y Out : Type} (off : Nat) :
    ∀ ns : List (SpecNode X Y Out), (shiftSpecList off ns).length = ns.length
  | [] => rfl
  | _ :: rest => by simp [shiftSpecList, shiftSpecList_length off rest]

private theorem shiftSpecList_getElem {X Y Out : Type} (off : Nat) :
    ∀ (ns : List (SpecNode X Y Out)) (i : Nat) (hi : i < ns.length),
      GetElem.getElem (shiftSpecList off ns) i (by rw [shiftSpecList_length]; exact hi) =
        shiftSpecNode off (ns[i]'hi)
  | _ :: _, 0, _ => rfl
  | _ :: rest, i + 1, hi => shiftSpecList_getElem off rest i (by simpa using hi)

private def shiftDAGNodes {X Y Out : Type} (off : Nat) :
    List (RectDAGNode X Y Out) → List (RectDAGNode X Y Out)
  | [] => []
  | .leaf r o :: rest => .leaf r o :: shiftDAGNodes off rest
  | .internal r l rgt :: rest => .internal r (l + off) (rgt + off) :: shiftDAGNodes off rest

private theorem shiftDAGNodes_length {X Y Out : Type} (off : Nat) :
    ∀ ns : List (RectDAGNode X Y Out), (shiftDAGNodes off ns).length = ns.length
  | [] => rfl
  | .leaf _ _ :: rest => by simp [shiftDAGNodes, shiftDAGNodes_length off rest]
  | .internal _ _ _ :: rest => by simp [shiftDAGNodes, shiftDAGNodes_length off rest]

private theorem shiftDAGNodes_getElem {X Y Out : Type} (off : Nat) :
    ∀ (ns : List (RectDAGNode X Y Out)) (i : Nat) (hi : i < ns.length),
      GetElem.getElem (shiftDAGNodes off ns) i (by rw [shiftDAGNodes_length]; exact hi) =
        match ns[i]'hi with
        | .leaf r o => .leaf r o
        | .internal r l rgt => .internal r (l + off) (rgt + off)
  | .leaf _ _ :: _, 0, _ => rfl
  | .internal _ _ _ :: _, 0, _ => rfl
  | .leaf _ _ :: rest, i + 1, hi => shiftDAGNodes_getElem off rest i (by simpa using hi)
  | .internal _ _ _ :: rest, i + 1, hi => shiftDAGNodes_getElem off rest i (by simpa using hi)

private theorem shiftDAGNodes_rect {X Y Out : Type} (off : Nat)
    (ns : List (RectDAGNode X Y Out)) (i : Nat) (hi : i < ns.length) :
    (GetElem.getElem (shiftDAGNodes off ns) i (by rw [shiftDAGNodes_length]; exact hi)).rect =
      (GetElem.getElem ns i hi).rect := by
  rw [shiftDAGNodes_getElem off ns i hi]
  cases GetElem.getElem ns i hi <;> rfl

private theorem list_getElem_append_left {α : Type} (xs ys : List α) (i : Nat)
    (hi : i < (xs ++ ys).length) (hlt : i < xs.length) :
    GetElem.getElem (xs ++ ys) i hi = GetElem.getElem xs i hlt :=
  List.getElem_append_left hlt

private theorem list_getElem_append_right_k {α : Type} (xs ys : List α) (i k : Nat)
    (hi : i < (xs ++ ys).length) (hge : xs.length ≤ i) (hk : k = i - xs.length) :
    GetElem.getElem (xs ++ ys) i hi =
      GetElem.getElem ys k (by rw [List.length_append] at hi; omega) := by
  subst hk
  exact List.getElem_append_right hge

private structure SuffixDAG {X Y Out : Type} (R : X → Y → Out → Prop) where
  nodes : List (RectDAGNode X Y Out)
  valid : ∀ (i : Nat) (hi : i < nodes.length),
    match nodes[i]'hi with
    | .leaf r o => ∀ x y, r.mem x y = true → R x y o
    | .internal r l rgt =>
      ∃ (hl : i < l ∧ l < nodes.length) (hr : i < rgt ∧ rgt < nodes.length),
        ∀ x y, r.mem x y = true →
          (nodes[l]'hl.2).rect.mem x y = true ∨ (nodes[rgt]'hr.2).rect.mem x y = true

private def compileSpecNode {X Y Out : Type} (prefLen accLen : Nat) :
    SpecNode X Y Out → RectDAGNode X Y Out
  | .leaf r o => .leaf r o
  | .internal r l rgt => .internal r l rgt
  | .jump r rp => .internal r (prefLen + (accLen - 1 - rp)) (prefLen + (accLen - 1 - rp))

private theorem compileSpecNode_rect {X Y Out : Type} (prefLen accLen : Nat)
    (nd : SpecNode X Y Out) : (compileSpecNode prefLen accLen nd).rect = nd.rect := by
  cases nd <;> rfl

private structure PrefBuild {X Y Out : Type} (R : X → Y → Out → Prop) (acc : SuffixDAG R)
    (rect : Rect X Y) where
  specs : List (SpecNode X Y Out)
  nonempty : specs ≠ []
  root_eq : (specs[0]'(List.length_pos_of_ne_nil nonempty)).rect = rect
  valid : ∀ (i : Nat) (hi : i < specs.length),
    match specs[i]'hi with
    | .leaf r o => ∀ x y, r.mem x y = true → R x y o
    | .internal r l rgt =>
      ∃ (hl : i < l ∧ l < specs.length) (hr : i < rgt ∧ rgt < specs.length),
        ∀ x y, r.mem x y = true →
          (specs[l]'hl.2).rect.mem x y = true ∨ (specs[rgt]'hr.2).rect.mem x y = true
    | .jump r rp =>
      ∃ hrp : rp < acc.nodes.length,
        ∀ x y, r.mem x y = true →
          (acc.nodes[acc.nodes.length - 1 - rp]'(by omega)).rect.mem x y = true

private def prependPrefix {X Y Out : Type} {R : X → Y → Out → Prop} {rect : Rect X Y}
    (acc : SuffixDAG R) (pb : PrefBuild R acc rect) : SuffixDAG R :=
  let L := pb.specs.length
  let A := acc.nodes.length
  let nsPref := pb.specs.map (compileSpecNode L A)
  let nsAcc := shiftDAGNodes L acc.nodes
  let ns := nsPref ++ nsAcc
  { nodes := ns
    valid := fun i hi => by
      have hlenPref : nsPref.length = L := List.length_map _
      have hlenAcc : nsAcc.length = A := shiftDAGNodes_length L acc.nodes
      have hlenNs : ns.length = L + A := by
        dsimp only [ns]; rw [List.length_append, hlenPref, hlenAcc]
      by_cases hiL : i < L
      · have hiPref : i < nsPref.length := by rw [hlenPref]; exact hiL
        have hget : ns[i]'hi = nsPref[i]'hiPref := List.getElem_append_left hiPref
        rw [hget]
        dsimp only [nsPref]
        rw [List.getElem_map]
        have hv := pb.valid i hiL
        cases hnd : pb.specs[i]'hiL with
        | leaf r o =>
          rw [hnd] at hv; exact hv
        | internal r l rgt =>
          rw [hnd] at hv
          obtain ⟨hl, hr, hcov⟩ := hv
          have hl' : i < l ∧ l < ns.length := ⟨hl.1, by rw [hlenNs]; omega⟩
          have hr' : i < rgt ∧ rgt < ns.length := ⟨hr.1, by rw [hlenNs]; omega⟩
          refine ⟨hl', hr', fun x y hm => ?_⟩
          have hlPref : l < nsPref.length := by rw [hlenPref]; exact hl.2
          have hrPref : rgt < nsPref.length := by rw [hlenPref]; exact hr.2
          have hrl : (ns[l]'hl'.2).rect = (pb.specs[l]'hl.2).rect := by
            rw [List.getElem_append_left hlPref]; dsimp only [nsPref]
            rw [List.getElem_map, compileSpecNode_rect]
          have hrr : (ns[rgt]'hr'.2).rect = (pb.specs[rgt]'hr.2).rect := by
            rw [List.getElem_append_left hrPref]; dsimp only [nsPref]
            rw [List.getElem_map, compileSpecNode_rect]
          rw [hrl, hrr]
          exact hcov x y hm
        | jump r rp =>
          rw [hnd] at hv
          obtain ⟨hrp, hcov⟩ := hv
          let t := L + (A - 1 - rp)
          have ht1 : i < t ∧ t < ns.length := ⟨by dsimp only [t]; omega, by dsimp only [t]; rw [hlenNs]; omega⟩
          refine ⟨ht1, ht1, fun x y hm => ?_⟩
          have ht_ge : nsPref.length ≤ t := by dsimp only [t]; omega
          have hsub : t - nsPref.length = A - 1 - rp := by dsimp only [t]; omega
          have hrt : (ns[t]'ht1.2).rect = (acc.nodes[A - 1 - rp]'(by omega)).rect := by
            have h1 := list_getElem_append_right_k nsPref nsAcc t (A - 1 - rp) ht1.2 ht_ge
              (by dsimp only [t]; rw [hlenPref]; omega)
            rw [h1]
            exact shiftDAGNodes_rect L acc.nodes (A - 1 - rp) (by omega)
          left
          rw [hrt]
          exact hcov x y hm
      · have hi_ge : nsPref.length ≤ i := by rw [hlenPref]; omega
        have hiAcc : i - L < acc.nodes.length := by rw [hlenNs] at hi; omega
        have hget : ns[i]'hi = nsAcc[i - L]'(by rw [hlenAcc]; exact hiAcc) :=
          list_getElem_append_right_k nsPref nsAcc i (i - L) hi hi_ge (by rw [hlenPref])
        rw [hget]
        dsimp only [nsAcc]
        rw [shiftDAGNodes_getElem L acc.nodes (i - L) hiAcc]
        have hv := acc.valid (i - L) hiAcc
        cases hnd : acc.nodes[i - L]'hiAcc with
        | leaf r o => rw [hnd] at hv; exact hv
        | internal r l rgt =>
          rw [hnd] at hv
          obtain ⟨hl, hr, hcov⟩ := hv
          have hl' : i < l + L ∧ l + L < ns.length := ⟨by omega, by rw [hlenNs]; dsimp only [A]; omega⟩
          have hr' : i < rgt + L ∧ rgt + L < ns.length := ⟨by omega, by rw [hlenNs]; dsimp only [A]; omega⟩
          refine ⟨hl', hr', fun x y hm => ?_⟩
          have hl_ge : nsPref.length ≤ l + L := by rw [hlenPref]; omega
          have hr_ge : nsPref.length ≤ rgt + L := by rw [hlenPref]; omega
          have hrl : (ns[l + L]'hl'.2).rect = (acc.nodes[l]'hl.2).rect := by
            have h1 := list_getElem_append_right_k nsPref nsAcc (l + L) l hl'.2 hl_ge
              (by rw [hlenPref]; omega)
            rw [h1]; exact shiftDAGNodes_rect L acc.nodes l hl.2
          have hrr : (ns[rgt + L]'hr'.2).rect = (acc.nodes[rgt]'hr.2).rect := by
            have h1 := list_getElem_append_right_k nsPref nsAcc (rgt + L) rgt hr'.2 hr_ge
              (by rw [hlenPref]; omega)
            rw [h1]; exact shiftDAGNodes_rect L acc.nodes rgt hr.2
          rw [hrl, hrr]
          exact hcov x y hm }

private theorem prependPrefix_length {X Y Out : Type} {R : X → Y → Out → Prop} {rect : Rect X Y}
    (acc : SuffixDAG R) (pb : PrefBuild R acc rect) :
    (prependPrefix acc pb).nodes.length = pb.specs.length + acc.nodes.length := by
  dsimp only [prependPrefix]
  rw [List.length_append, List.length_map, shiftDAGNodes_length]

private theorem prependPrefix_head_rect {X Y Out : Type} {R : X → Y → Out → Prop} {rect : Rect X Y}
    (acc : SuffixDAG R) (pb : PrefBuild R acc rect) :
    ((prependPrefix acc pb).nodes[0]'(by
      rw [prependPrefix_length]
      have := List.length_pos_of_ne_nil pb.nonempty
      omega)).rect = rect := by
  have hpos : 0 < pb.specs.length := List.length_pos_of_ne_nil pb.nonempty
  let nsPref := pb.specs.map (compileSpecNode pb.specs.length acc.nodes.length)
  let nsAcc := shiftDAGNodes pb.specs.length acc.nodes
  have h0L : 0 < nsPref.length := by dsimp only [nsPref]; rw [List.length_map]; exact hpos
  have hget : (prependPrefix acc pb).nodes[0]'(by
      rw [prependPrefix_length]; omega) = nsPref[0]'h0L :=
    list_getElem_append_left nsPref nsAcc 0 _ h0L
  rw [hget]
  dsimp only [nsPref]
  rw [List.getElem_map, compileSpecNode_rect, pb.root_eq]

private theorem prependPrefix_root_rect {X Y Out : Type} {R : X → Y → Out → Prop} {rect : Rect X Y}
    (acc : SuffixDAG R) (pb : PrefBuild R acc rect) :
    let acc' := prependPrefix acc pb
    let rp := acc'.nodes.length - 1
    ∃ hrp : rp < acc'.nodes.length,
    (acc'.nodes[acc'.nodes.length - 1 - rp]'(by omega)).rect = rect := by
  have hpos : 0 < pb.specs.length := List.length_pos_of_ne_nil pb.nonempty
  have hlen : (prependPrefix acc pb).nodes.length = pb.specs.length + acc.nodes.length :=
    prependPrefix_length acc pb
  have hrp : (prependPrefix acc pb).nodes.length - 1 < (prependPrefix acc pb).nodes.length := by omega
  refine ⟨hrp, ?_⟩
  have hzero : (prependPrefix acc pb).nodes.length - 1 -
      ((prependPrefix acc pb).nodes.length - 1) = 0 := by omega
  simp only [hzero]
  exact prependPrefix_head_rect acc pb

private theorem prependPrefix_preserves_revPos {X Y Out : Type} {R : X → Y → Out → Prop}
    {rect : Rect X Y} (acc : SuffixDAG R) (pb : PrefBuild R acc rect)
    (rp : Nat) (hrp : rp < acc.nodes.length) :
    let acc' := prependPrefix acc pb
    ∃ hrp' : rp < acc'.nodes.length,
    (acc'.nodes[acc'.nodes.length - 1 - rp]'(by omega)).rect =
    (acc.nodes[acc.nodes.length - 1 - rp]'(by omega)).rect := by
  have hlen := prependPrefix_length acc pb
  refine ⟨by rw [hlen]; omega, ?_⟩
  let nsPref := pb.specs.map (compileSpecNode pb.specs.length acc.nodes.length)
  let nsAcc := shiftDAGNodes pb.specs.length acc.nodes
  have hprefLen : nsPref.length = pb.specs.length := List.length_map _
  have hge : nsPref.length ≤ (prependPrefix acc pb).nodes.length - 1 - rp := by
    rw [hprefLen, hlen]; omega
  have hget : (prependPrefix acc pb).nodes[(prependPrefix acc pb).nodes.length - 1 - rp]'(by
      rw [hlen]; omega) = nsAcc[acc.nodes.length - 1 - rp]'(by
      dsimp only [nsAcc]; rw [shiftDAGNodes_length]; omega) :=
    list_getElem_append_right_k nsPref nsAcc ((prependPrefix acc pb).nodes.length - 1 - rp)
      (acc.nodes.length - 1 - rp) _ hge (by rw [hprefLen, hlen]; omega)
  rw [hget]
  exact shiftDAGNodes_rect pb.specs.length acc.nodes (acc.nodes.length - 1 - rp) (by omega)

private def prefBuildStep {X Y Out : Type} {R : X → Y → Out → Prop} {acc : SuffixDAG R}
    (rect rectL rectR : Rect X Y) (pL : PrefBuild R acc rectL) (pR : PrefBuild R acc rectR)
    (hsplit : ∀ x y, rect.mem x y = true → rectL.mem x y = true ∨ rectR.mem x y = true) :
    PrefBuild R acc rect :=
  let offL := 1
  let offR := 1 + pL.specs.length
  let sL := shiftSpecList offL pL.specs
  let sR := shiftSpecList offR pR.specs
  let ns := SpecNode.internal rect offL offR :: (sL ++ sR)
  have hsL_len : sL.length = pL.specs.length := shiftSpecList_length offL pL.specs
  have hsR_len : sR.length = pR.specs.length := shiftSpecList_length offR pR.specs
  have hpL_pos : 0 < pL.specs.length := List.length_pos_of_ne_nil pL.nonempty
  have hpR_pos : 0 < pR.specs.length := List.length_pos_of_ne_nil pR.nonempty
  { specs := ns
    nonempty := by simp [ns]
    root_eq := rfl
    valid := fun i hi => by
      cases i with
      | zero =>
        have hl : 0 < offL ∧ offL < ns.length := by
          dsimp only [ns, offL]; simp only [List.length_cons, List.length_append, hsL_len, hsR_len]; omega
        have hr : 0 < offR ∧ offR < ns.length := by
          dsimp only [ns, offR]; simp only [List.length_cons, List.length_append, hsL_len, hsR_len]; omega
        refine ⟨hl, hr, fun x y hm => ?_⟩
        have hrl : (ns[offL]'hl.2).rect = rectL := by
          have hg : ns[offL]'hl.2 = sL[0]'(by rw [hsL_len]; exact hpL_pos) := by
            dsimp only [ns, offL]
            rw [List.getElem_cons_succ]
            exact list_getElem_append_left sL sR 0 _ (by rw [hsL_len]; exact hpL_pos)
          rw [hg]; dsimp only [sL]
          rw [shiftSpecList_getElem offL pL.specs 0 hpL_pos, shiftSpecNode_rect, pL.root_eq]
        have hrr : (ns[offR]'hr.2).rect = rectR := by
          have hge : sL.length ≤ pL.specs.length := by rw [hsL_len]
          have hg : ns[offR]'hr.2 = sR[0]'(by rw [hsR_len]; exact hpR_pos) := by
            dsimp only [ns, offR]
            simp only [Nat.add_comm 1 pL.specs.length, List.getElem_cons_succ]
            exact list_getElem_append_right_k sL sR pL.specs.length 0
              (by rw [List.length_append, hsL_len, hsR_len]; omega) hge (by rw [hsL_len]; omega)
          rw [hg]; dsimp only [sR]
          rw [shiftSpecList_getElem offR pR.specs 0 hpR_pos, shiftSpecNode_rect, pR.root_eq]
        rw [hrl, hrr]
        exact hsplit x y hm
      | succ j =>
        have hj : j < (sL ++ sR).length := by
          dsimp only [ns] at hi; simp only [List.length_cons] at hi; omega
        by_cases hjL : j < sL.length
        · have hjL' : j < pL.specs.length := by rw [hsL_len] at hjL; exact hjL
          have hg : ns[j + 1]'hi = sL[j]'hjL := by
            dsimp only [ns]; rw [List.getElem_cons_succ, List.getElem_append_left hjL]
          rw [hg]; dsimp only [sL]; rw [shiftSpecList_getElem offL pL.specs j hjL']
          have hv := pL.valid j hjL'
          cases hnd : pL.specs[j]'hjL' with
          | leaf r0 o0 => rw [hnd] at hv; exact hv
          | jump r0 rp0 => rw [hnd] at hv; exact hv
          | internal r0 l0 r0' =>
            rw [hnd] at hv
            obtain ⟨hl0, hr0, hcov0⟩ := hv
            have hl1 : j + 1 < l0 + offL ∧ l0 + offL < ns.length := by
              dsimp only [ns, offL]; simp only [List.length_cons, List.length_append, hsL_len, hsR_len]; omega
            have hr1 : j + 1 < r0' + offL ∧ r0' + offL < ns.length := by
              dsimp only [ns, offL]; simp only [List.length_cons, List.length_append, hsL_len, hsR_len]; omega
            refine ⟨hl1, hr1, fun x y hm => ?_⟩
            have hrl : (ns[l0 + offL]'hl1.2).rect = (pL.specs[l0]'hl0.2).rect := by
              have hgl : ns[l0 + offL]'hl1.2 = sL[l0]'(by rw [hsL_len]; exact hl0.2) := by
                dsimp only [ns, offL]
                rw [List.getElem_cons_succ, List.getElem_append_left (by rw [hsL_len]; exact hl0.2)]
              rw [hgl]; dsimp only [sL]; rw [shiftSpecList_getElem, shiftSpecNode_rect]
            have hrr : (ns[r0' + offL]'hr1.2).rect = (pL.specs[r0']'hr0.2).rect := by
              have hgr : ns[r0' + offL]'hr1.2 = sL[r0']'(by rw [hsL_len]; exact hr0.2) := by
                dsimp only [ns, offL]
                rw [List.getElem_cons_succ, List.getElem_append_left (by rw [hsL_len]; exact hr0.2)]
              rw [hgr]; dsimp only [sL]; rw [shiftSpecList_getElem, shiftSpecNode_rect]
            rw [hrl, hrr]; exact hcov0 x y hm
        · have hj_ge : sL.length ≤ j := Nat.le_of_not_lt hjL
          have hjR : j - sL.length < sR.length := by rw [List.length_append] at hj; omega
          have hjR' : j - sL.length < pR.specs.length := by rw [hsR_len] at hjR; exact hjR
          have hg : ns[j + 1]'hi = sR[j - sL.length]'hjR := by
            dsimp only [ns]; rw [List.getElem_cons_succ, List.getElem_append_right hj_ge]
          rw [hg]; dsimp only [sR]; rw [shiftSpecList_getElem offR pR.specs (j - sL.length) hjR']
          have hv := pR.valid (j - sL.length) hjR'
          cases hnd : pR.specs[j - sL.length]'hjR' with
          | leaf r0 o0 => rw [hnd] at hv; exact hv
          | jump r0 rp0 => rw [hnd] at hv; exact hv
          | internal r0 l0 r0' =>
            rw [hnd] at hv
            obtain ⟨hl0, hr0, hcov0⟩ := hv
            have hl1 : j + 1 < l0 + offR ∧ l0 + offR < ns.length := by
              dsimp only [ns, offR]
              simp only [List.length_cons, List.length_append, hsL_len, hsR_len] at hj_ge ⊢; omega
            have hr1 : j + 1 < r0' + offR ∧ r0' + offR < ns.length := by
              dsimp only [ns, offR]
              simp only [List.length_cons, List.length_append, hsL_len, hsR_len] at hj_ge ⊢; omega
            refine ⟨hl1, hr1, fun x y hm => ?_⟩
            have hrl : (ns[l0 + offR]'hl1.2).rect = (pR.specs[l0]'hl0.2).rect := by
              have hgl : ns[l0 + offR]'hl1.2 = sR[l0]'(by rw [hsR_len]; exact hl0.2) := by
                dsimp only [ns, offR]
                simp only [Nat.add_comm 1 pL.specs.length, ← Nat.add_assoc, List.getElem_cons_succ]
                rw [List.getElem_append_right (by rw [hsL_len]; omega)]
                simp [hsL_len]
              rw [hgl]; dsimp only [sR]; rw [shiftSpecList_getElem, shiftSpecNode_rect]
            have hrr : (ns[r0' + offR]'hr1.2).rect = (pR.specs[r0']'hr0.2).rect := by
              have hgr : ns[r0' + offR]'hr1.2 = sR[r0']'(by rw [hsR_len]; exact hr0.2) := by
                dsimp only [ns, offR]
                simp only [Nat.add_comm 1 pL.specs.length, ← Nat.add_assoc, List.getElem_cons_succ]
                rw [List.getElem_append_right (by rw [hsL_len]; omega)]
                simp [hsL_len]
              rw [hgr]; dsimp only [sR]; rw [shiftSpecList_getElem, shiftSpecNode_rect]
            rw [hrl, hrr]; exact hcov0 x y hm }

private theorem prefBuildStep_length {X Y Out : Type} {R : X → Y → Out → Prop} {acc : SuffixDAG R}
    (rect rectL rectR : Rect X Y) (pL : PrefBuild R acc rectL) (pR : PrefBuild R acc rectR)
    (hsplit : ∀ x y, rect.mem x y = true → rectL.mem x y = true ∨ rectR.mem x y = true) :
    (prefBuildStep rect rectL rectR pL pR hsplit).specs.length =
      1 + pL.specs.length + pR.specs.length := by
  dsimp only [prefBuildStep]
  rw [List.length_cons, List.length_append, shiftSpecList_length, shiftSpecList_length]
  omega

private theorem rectSub_aliceL {X Y : Type} {f : X → Bool} {rect rPath : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → rPath.mem x y = true) :
    ∀ x y, ({ A := fun x => rect.A x && !f x, B := rect.B } : Rect X Y).mem x y = true →
      ({ A := fun x => rPath.A x && !f x, B := rPath.B } : Rect X Y).mem x y = true := fun x y hm => by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
  have := (Rect.mem_eq_true_iff rPath x y).mp (h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩))
  exact ⟨⟨this.1, hm.1.2⟩, this.2⟩

private theorem rectSub_aliceR {X Y : Type} {f : X → Bool} {rect rPath : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → rPath.mem x y = true) :
    ∀ x y, ({ A := fun x => rect.A x && f x, B := rect.B } : Rect X Y).mem x y = true →
      ({ A := fun x => rPath.A x && f x, B := rPath.B } : Rect X Y).mem x y = true := fun x y hm => by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm ⊢
  have := (Rect.mem_eq_true_iff rPath x y).mp (h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩))
  exact ⟨⟨this.1, hm.1.2⟩, this.2⟩

private theorem rectSub_bobL {X Y : Type} {g : Y → Bool} {rect rPath : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → rPath.mem x y = true) :
    ∀ x y, ({ A := rect.A, B := fun y => rect.B y && !g y } : Rect X Y).mem x y = true →
      ({ A := rPath.A, B := fun y => rPath.B y && !g y } : Rect X Y).mem x y = true := fun x y hm => by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
  have := (Rect.mem_eq_true_iff rPath x y).mp (h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩))
  exact ⟨this.1, ⟨this.2, hm.2.2⟩⟩

private theorem rectSub_bobR {X Y : Type} {g : Y → Bool} {rect rPath : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → rPath.mem x y = true) :
    ∀ x y, ({ A := rect.A, B := fun y => rect.B y && g y } : Rect X Y).mem x y = true →
      ({ A := rPath.A, B := fun y => rPath.B y && g y } : Rect X Y).mem x y = true := fun x y hm => by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm ⊢
  have := (Rect.mem_eq_true_iff rPath x y).mp (h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩))
  exact ⟨this.1, ⟨this.2, hm.2.2⟩⟩

private theorem rectEval_aliceL {X Y Out : Type} {f : X → Bool}
    {l r π₀ : DetCommProtocol X Y Out} {rect : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → (DetCommProtocol.alice f l r).eval x y = π₀.eval x y) :
    ∀ x y, ({ A := fun x => rect.A x && !f x, B := rect.B } : Rect X Y).mem x y = true →
      l.eval x y = π₀.eval x y := fun x y hm => by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true'] at hm
  have hk := h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩)
  dsimp only [DetCommProtocol.eval] at hk; rw [hm.1.2] at hk; exact hk

private theorem rectEval_aliceR {X Y Out : Type} {f : X → Bool}
    {l r π₀ : DetCommProtocol X Y Out} {rect : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → (DetCommProtocol.alice f l r).eval x y = π₀.eval x y) :
    ∀ x y, ({ A := fun x => rect.A x && f x, B := rect.B } : Rect X Y).mem x y = true →
      r.eval x y = π₀.eval x y := fun x y hm => by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm
  have hk := h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩)
  dsimp only [DetCommProtocol.eval] at hk; rw [hm.1.2] at hk; exact hk

private theorem rectEval_bobL {X Y Out : Type} {g : Y → Bool}
    {l r π₀ : DetCommProtocol X Y Out} {rect : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → (DetCommProtocol.bob g l r).eval x y = π₀.eval x y) :
    ∀ x y, ({ A := rect.A, B := fun y => rect.B y && !g y } : Rect X Y).mem x y = true →
      l.eval x y = π₀.eval x y := fun x y hm => by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true'] at hm
  have hk := h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩)
  dsimp only [DetCommProtocol.eval] at hk; rw [hm.2.2] at hk; exact hk

private theorem rectEval_bobR {X Y Out : Type} {g : Y → Bool}
    {l r π₀ : DetCommProtocol X Y Out} {rect : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → (DetCommProtocol.bob g l r).eval x y = π₀.eval x y) :
    ∀ x y, ({ A := rect.A, B := fun y => rect.B y && g y } : Rect X Y).mem x y = true →
      r.eval x y = π₀.eval x y := fun x y hm => by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm
  have hk := h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩)
  dsimp only [DetCommProtocol.eval] at hk; rw [hm.2.2] at hk; exact hk

private theorem rectSol_alice {X Y Out : Type} {R : X → Y → Out → Prop} {f : X → Bool}
    {l r : DetCommProtocol X Y Out} {rect : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → R x y ((DetCommProtocol.alice f l r).eval x y)) :
    (∀ x y, ({ A := fun x => rect.A x && !f x, B := rect.B } : Rect X Y).mem x y = true → R x y (l.eval x y)) ∧
    (∀ x y, ({ A := fun x => rect.A x && f x, B := rect.B } : Rect X Y).mem x y = true → R x y (r.eval x y)) :=
  ⟨fun x y hm => by
    simp only [Rect.mem_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true'] at hm
    have hs := h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩)
    dsimp only [DetCommProtocol.eval] at hs; rw [hm.1.2] at hs; exact hs,
   fun x y hm => by
    simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm
    have hs := h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1.1, hm.2⟩)
    dsimp only [DetCommProtocol.eval] at hs; rw [hm.1.2] at hs; exact hs⟩

private theorem rectSol_bob {X Y Out : Type} {R : X → Y → Out → Prop} {g : Y → Bool}
    {l r : DetCommProtocol X Y Out} {rect : Rect X Y}
    (h : ∀ x y, rect.mem x y = true → R x y ((DetCommProtocol.bob g l r).eval x y)) :
    (∀ x y, ({ A := rect.A, B := fun y => rect.B y && !g y } : Rect X Y).mem x y = true → R x y (l.eval x y)) ∧
    (∀ x y, ({ A := rect.A, B := fun y => rect.B y && g y } : Rect X Y).mem x y = true → R x y (r.eval x y)) :=
  ⟨fun x y hm => by
    simp only [Rect.mem_eq_true_iff, Bool.and_eq_true, Bool.not_eq_true'] at hm
    have hs := h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩)
    dsimp only [DetCommProtocol.eval] at hs; rw [hm.2.2] at hs; exact hs,
   fun x y hm => by
    simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm
    have hs := h x y ((Rect.mem_eq_true_iff rect x y).mpr ⟨hm.1, hm.2.1⟩)
    dsimp only [DetCommProtocol.eval] at hs; rw [hm.2.2] at hs; exact hs⟩

private def prefBuildOfProto {X Y Out : Type} {R : X → Y → Out → Prop} {acc : SuffixDAG R} :
    ∀ (π : DetCommProtocol X Y Out) (rect : Rect X Y),
      (∀ x y, rect.mem x y = true → R x y (π.eval x y)) → PrefBuild R acc rect
  | .leaf o, rect, hsol =>
    { specs := [.leaf rect o], nonempty := by simp, root_eq := rfl
      valid := fun i hi => by have hi0 : i = 0 := by simp at hi; omega
                              subst hi0; exact hsol }
  | .alice f l r, rect, hsol =>
    let rectL : Rect X Y := ⟨fun x => rect.A x && !f x, rect.B⟩
    let rectR : Rect X Y := ⟨fun x => rect.A x && f x, rect.B⟩
    prefBuildStep rect rectL rectR (prefBuildOfProto l rectL (rectSol_alice hsol).1)
      (prefBuildOfProto r rectR (rectSol_alice hsol).2) fun x y hm => by
        simp only [Rect.mem_eq_true_iff] at hm
        cases hfx : f x <;> simp [Rect.mem_eq_true_iff, rectL, rectR, hm.1, hm.2, hfx]
  | .bob g l r, rect, hsol =>
    let rectL : Rect X Y := ⟨rect.A, fun y => rect.B y && !g y⟩
    let rectR : Rect X Y := ⟨rect.A, fun y => rect.B y && g y⟩
    prefBuildStep rect rectL rectR (prefBuildOfProto l rectL (rectSol_bob hsol).1)
      (prefBuildOfProto r rectR (rectSol_bob hsol).2) fun x y hm => by
        simp only [Rect.mem_eq_true_iff] at hm
        cases hgy : g y <;> simp [Rect.mem_eq_true_iff, rectL, rectR, hm.1, hm.2, hgy]

private theorem prefBuildOfProto_length {X Y Out : Type} {R : X → Y → Out → Prop}
    {acc : SuffixDAG R} (π : DetCommProtocol X Y Out) (rect : Rect X Y)
    (hsol : ∀ x y, rect.mem x y = true → R x y (π.eval x y)) :
    (prefBuildOfProto (acc := acc) π rect hsol).specs.length ≤ 2 * π.leafCount - 1 := by
  induction π generalizing rect with
  | leaf _ => simp [prefBuildOfProto, DetCommProtocol.leafCount]
  | alice f l r ihL ihR =>
    dsimp only [prefBuildOfProto, DetCommProtocol.leafCount]; rw [prefBuildStep_length]
    have h1 := ihL _ (rectSol_alice hsol).1; have h2 := ihR _ (rectSol_alice hsol).2
    have hp1 := l.leafCount_pos; have hp2 := r.leafCount_pos; omega
  | bob g l r ihL ihR =>
    dsimp only [prefBuildOfProto, DetCommProtocol.leafCount]; rw [prefBuildStep_length]
    have h1 := ihL _ (rectSol_bob hsol).1; have h2 := ihR _ (rectSol_bob hsol).2
    have hp1 := l.leafCount_pos; have hp2 := r.leafCount_pos; omega

private inductive ProtoTree where
  | leaf (optRev : Option Nat)
  | branch (l r : ProtoTree)

private def SuffixExtends {X Y Out : Type} {R : X → Y → Out → Prop}
    (acc acc' : SuffixDAG R) : Prop :=
  ∀ (rp : Nat) (hrp : rp < acc.nodes.length),
    ∃ hrp' : rp < acc'.nodes.length,
      (acc'.nodes[acc'.nodes.length - 1 - rp]'(by omega)).rect =
        (acc.nodes[acc.nodes.length - 1 - rp]'(by omega)).rect

private theorem suffixExtends_refl {X Y Out : Type} {R : X → Y → Out → Prop}
    (acc : SuffixDAG R) : SuffixExtends acc acc :=
  fun _ hrp => ⟨hrp, rfl⟩

private theorem suffixExtends_trans {X Y Out : Type} {R : X → Y → Out → Prop}
    {a b c : SuffixDAG R} (hab : SuffixExtends a b) (hbc : SuffixExtends b c) :
    SuffixExtends a c := fun rp hrp => by
  obtain ⟨hrp1, h1⟩ := hab rp hrp
  obtain ⟨hrp2, h2⟩ := hbc rp hrp1
  exact ⟨hrp2, h2.trans h1⟩

private theorem suffixExtends_prepend {X Y Out : Type} {R : X → Y → Out → Prop}
    {rect : Rect X Y} (acc : SuffixDAG R) (pb : PrefBuild R acc rect) :
    SuffixExtends acc (prependPrefix acc pb) :=
  fun rp hrp => prependPrefix_preserves_revPos acc pb rp hrp

private def protoTreeCondValid {X Y Out : Type} {R : X → Y → Out → Prop} (acc : SuffixDAG R)
    (i0 K : Nat) : DetCommProtocol X Y (Fin (K + 1)) → Rect X Y → ProtoTree → Prop
  | .leaf k, r, .leaf opt =>
    i0 < k.val → ∃ rp, opt = some rp ∧ ∃ hrp : rp < acc.nodes.length,
      ∀ x y, r.mem x y = true →
        (acc.nodes[acc.nodes.length - 1 - rp]'(by omega)).rect.mem x y = true
  | .alice f l r, rect, .branch tl tr =>
    protoTreeCondValid acc i0 K l ⟨fun x => rect.A x && !f x, rect.B⟩ tl ∧
    protoTreeCondValid acc i0 K r ⟨fun x => rect.A x && f x, rect.B⟩ tr
  | .bob g l r, rect, .branch tl tr =>
    protoTreeCondValid acc i0 K l ⟨rect.A, fun y => rect.B y && !g y⟩ tl ∧
    protoTreeCondValid acc i0 K r ⟨rect.A, fun y => rect.B y && g y⟩ tr
  | _, _, _ => False

private theorem protoTreeCondValid_of_extends {X Y Out : Type} {R : X → Y → Out → Prop}
    {acc acc' : SuffixDAG R} (hext : SuffixExtends acc acc') (i0 K : Nat) :
    ∀ (π : DetCommProtocol X Y (Fin (K + 1))) (r : Rect X Y) (t : ProtoTree),
      protoTreeCondValid acc i0 K π r t →
      protoTreeCondValid acc' i0 K π r t
  | .leaf k, r, .leaf opt, hv => fun hlt => by
    obtain ⟨rp, rfl, hrp, hsub⟩ := hv hlt
    obtain ⟨hrp', hrect⟩ := hext rp hrp
    exact ⟨rp, rfl, hrp', fun x y hm => by rw [hrect]; exact hsub x y hm⟩
  | .leaf _, _, .branch _ _, hv => False.elim hv
  | .alice _ l r, rect, .branch tl tr, hv =>
    ⟨protoTreeCondValid_of_extends hext i0 K l _ tl hv.1,
     protoTreeCondValid_of_extends hext i0 K r _ tr hv.2⟩
  | .alice _ _ _, _, .leaf _, hv => False.elim hv
  | .bob _ l r, rect, .branch tl tr, hv =>
    ⟨protoTreeCondValid_of_extends hext i0 K l _ tl hv.1,
     protoTreeCondValid_of_extends hext i0 K r _ tr hv.2⟩
  | .bob _ _ _, _, .leaf _, hv => False.elim hv

private theorem rectMem_aliceL {X Y : Type} {rect : Rect X Y} {f : X → Bool} {x : X} {y : Y}
    (hm : ({ A := fun x => rect.A x && !f x, B := rect.B } : Rect X Y).mem x y = true) :
    rect.mem x y = true := by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm ⊢; exact ⟨hm.1.1, hm.2⟩

private theorem rectMem_aliceR {X Y : Type} {rect : Rect X Y} {f : X → Bool} {x : X} {y : Y}
    (hm : ({ A := fun x => rect.A x && f x, B := rect.B } : Rect X Y).mem x y = true) :
    rect.mem x y = true := by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm ⊢; exact ⟨hm.1.1, hm.2⟩

private theorem rectMem_bobL {X Y : Type} {rect : Rect X Y} {g : Y → Bool} {x : X} {y : Y}
    (hm : ({ A := rect.A, B := fun y => rect.B y && !g y } : Rect X Y).mem x y = true) :
    rect.mem x y = true := by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm ⊢; exact ⟨hm.1, hm.2.1⟩

private theorem rectMem_bobR {X Y : Type} {rect : Rect X Y} {g : Y → Bool} {x : X} {y : Y}
    (hm : ({ A := rect.A, B := fun y => rect.B y && g y } : Rect X Y).mem x y = true) :
    rect.mem x y = true := by
  simp only [Rect.mem_eq_true_iff, Bool.and_eq_true] at hm ⊢; exact ⟨hm.1, hm.2.1⟩

private theorem iter_branch_len_le {c l r sL sR : Nat} (hc : 1 ≤ c) (hl : 1 ≤ l) (hr : 1 ≤ r)
    (hsL : sL ≤ c * l - 1) (hsR : sR ≤ c * r - 1) : 1 + sL + sR ≤ c * (l + r) - 1 := by
  have hmul := Nat.mul_add c l r
  have hl_le := Nat.le_trans hc (Nat.le_mul_of_pos_right c hl)
  have hr_le := Nat.le_trans hc (Nat.le_mul_of_pos_right c hr)
  omega

private def stepNodeFromTree {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K))
    (acc : SuffixDAG P.Verify) (i0 k : Fin (K + 1)) (hik : i0.val < k.val)
    (t_k : ProtoTree) (ht : protoTreeCondValid acc k.val K (red.queryProto k) ⟨fun _ => true, fun _ => true⟩ t_k) :
    ∀ (π : DetCommProtocol P.X P.Y (Fin (K + 1))) (rect rPath : Rect P.X P.Y) (t : ProtoTree),
      protoTreeCondValid acc k.val K π rPath t →
      (∀ x y, rect.mem x y = true → rPath.mem x y = true) →
      (∀ x y, rect.mem x y = true → (red.queryProto i0).eval x y = k) →
      (∀ x y, rect.mem x y = true → π.eval x y = (red.queryProto k).eval x y) →
      PrefBuild P.Verify acc rect
  | .leaf z, rect, rPath, .leaf opt, ht', hsubPath, hi0_ev, hk_ev =>
    if hz : k.val < z.val then
      let rp := opt.getD 0
      { specs := [.jump rect rp], nonempty := by simp, root_eq := rfl
        valid := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; obtain ⟨rp', hopt, hrp, hsub⟩ := ht' hz
          dsimp only [rp]; rw [hopt]; exact ⟨hrp, fun x y hm => hsub x y (hsubPath x y hm)⟩ }
    else
      prefBuildOfProto (red.solProto i0) rect fun x y hm => by
        apply red.sound x y i0; dsimp only [iterProblem]
        change iterVerify (fun q => (red.queryProto q).eval x y) i0 = true
        have hi0' : (red.queryProto i0).eval x y = k := hi0_ev x y hm
        have hk' : (red.queryProto k).eval x y = z := by
          have := hk_ev x y hm; dsimp only [DetCommProtocol.eval] at this; exact this.symm
        simp only [iterVerify, decide_eq_true_eq]
        exact Or.inr ⟨by simpa [hi0'] using (Fin.lt_def.mpr hik),
          by simpa [hi0', hk'] using (Fin.le_def.mpr (Nat.le_of_not_lt hz))⟩
  | .leaf _, _, _, .branch _ _, ht', _, _, _ => False.elim ht'
  | .alice f l r, rect, rPath, .branch tl tr, ht', hsubPath, hi0_ev, hk_ev =>
    let rectL : Rect P.X P.Y := ⟨fun x => rect.A x && !f x, rect.B⟩
    let rectR : Rect P.X P.Y := ⟨fun x => rect.A x && f x, rect.B⟩
    let pL := stepNodeFromTree red acc i0 k hik t_k ht l rectL _ tl ht'.1 (rectSub_aliceL hsubPath)
      (fun _ _ hm => hi0_ev _ _ (rectMem_aliceL hm)) (rectEval_aliceL hk_ev)
    let pR := stepNodeFromTree red acc i0 k hik t_k ht r rectR _ tr ht'.2 (rectSub_aliceR hsubPath)
      (fun _ _ hm => hi0_ev _ _ (rectMem_aliceR hm)) (rectEval_aliceR hk_ev)
    prefBuildStep rect rectL rectR pL pR fun x y hm => by
      simp only [Rect.mem_eq_true_iff] at hm
      cases hfx : f x <;> simp [Rect.mem_eq_true_iff, rectL, rectR, hm.1, hm.2, hfx]
  | .alice _ _ _, _, _, .leaf _, ht', _, _, _ => False.elim ht'
  | .bob g l r, rect, rPath, .branch tl tr, ht', hsubPath, hi0_ev, hk_ev =>
    let rectL : Rect P.X P.Y := ⟨rect.A, fun y => rect.B y && !g y⟩
    let rectR : Rect P.X P.Y := ⟨rect.A, fun y => rect.B y && g y⟩
    let pL := stepNodeFromTree red acc i0 k hik t_k ht l rectL _ tl ht'.1 (rectSub_bobL hsubPath)
      (fun _ _ hm => hi0_ev _ _ (rectMem_bobL hm)) (rectEval_bobL hk_ev)
    let pR := stepNodeFromTree red acc i0 k hik t_k ht r rectR _ tr ht'.2 (rectSub_bobR hsubPath)
      (fun _ _ hm => hi0_ev _ _ (rectMem_bobR hm)) (rectEval_bobR hk_ev)
    prefBuildStep rect rectL rectR pL pR fun x y hm => by
      simp only [Rect.mem_eq_true_iff] at hm
      cases hgy : g y <;> simp [Rect.mem_eq_true_iff, rectL, rectR, hm.1, hm.2, hgy]
  | .bob _ _ _, _, _, .leaf _, ht', _, _, _ => False.elim ht'

private theorem stepNodeFromTree_length {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K))
    (acc : SuffixDAG P.Verify) (i0 k : Fin (K + 1)) (hik : i0.val < k.val)
    (t_k : ProtoTree) (ht : protoTreeCondValid acc k.val K (red.queryProto k) ⟨fun _ => true, fun _ => true⟩ t_k) :
    ∀ (π : DetCommProtocol P.X P.Y (Fin (K + 1))) (rect rPath : Rect P.X P.Y) (t : ProtoTree)
      (ht' : protoTreeCondValid acc k.val K π rPath t)
      (hsubPath : ∀ x y, rect.mem x y = true → rPath.mem x y = true)
      (hi0_ev : ∀ x y, rect.mem x y = true → (red.queryProto i0).eval x y = k)
      (hk_ev : ∀ x y, rect.mem x y = true → π.eval x y = (red.queryProto k).eval x y),
      (stepNodeFromTree red acc i0 k hik t_k ht π rect rPath t ht' hsubPath hi0_ev hk_ev).specs.length ≤
        (4 * 2 ^ sCost + 3) * π.leafCount - 1
  | .leaf z, rect, rPath, .leaf opt, ht', hsubPath, hi0_ev, hk_ev => by
    dsimp only [stepNodeFromTree, DetCommProtocol.leafCount]
    split_ifs
    · have hpos : 1 ≤ 2 ^ sCost := Nat.one_le_two_pow
      simp only [List.length_singleton, Nat.mul_one]; omega
    · have hlen := prefBuildOfProto_length (acc := acc) (red.solProto i0) rect fun x y hm => by
        apply red.sound x y i0
        dsimp only [iterProblem]
        change iterVerify (fun q => (red.queryProto q).eval x y) i0 = true
        have hi0' : (red.queryProto i0).eval x y = k := hi0_ev x y hm
        have hk' : (red.queryProto k).eval x y = z := by
          have := hk_ev x y hm; dsimp only [DetCommProtocol.eval] at this; exact this.symm
        simp only [iterVerify, decide_eq_true_eq]
        exact Or.inr ⟨by simpa [hi0'] using (Fin.lt_def.mpr hik),
          by simpa [hi0', hk'] using (Fin.le_def.mpr (Nat.le_of_not_lt ‹_›))⟩
      have hcost : (red.solProto i0).leafCount ≤ 2 ^ sCost :=
        le_trans (red.solProto i0).leafCount_le_two_pow_ccCost
          (Nat.pow_le_pow_right (by decide) (red.solCost i0))
      have hpos : 1 ≤ 2 ^ sCost := Nat.one_le_two_pow
      have : 2 * (red.solProto i0).leafCount - 1 ≤ 2 * 2 ^ sCost := by omega
      omega
  | .leaf _, _, _, .branch _ _, ht', _, _, _ => False.elim ht'
  | .alice f l r, rect, rPath, .branch tl tr, ht', hsubPath, hi0_ev, hk_ev => by
    dsimp only [stepNodeFromTree, DetCommProtocol.leafCount]; rw [prefBuildStep_length]
    exact iter_branch_len_le (by omega) l.leafCount_pos r.leafCount_pos
      (stepNodeFromTree_length red acc i0 k hik t_k ht l _ _ tl ht'.1 (rectSub_aliceL hsubPath)
        (fun _ _ hm => hi0_ev _ _ (rectMem_aliceL hm)) (rectEval_aliceL hk_ev))
      (stepNodeFromTree_length red acc i0 k hik t_k ht r _ _ tr ht'.2 (rectSub_aliceR hsubPath)
        (fun _ _ hm => hi0_ev _ _ (rectMem_aliceR hm)) (rectEval_aliceR hk_ev))
  | .alice _ _ _, _, _, .leaf _, ht', _, _, _ => False.elim ht'
  | .bob g l r, rect, rPath, .branch tl tr, ht', hsubPath, hi0_ev, hk_ev => by
    dsimp only [stepNodeFromTree, DetCommProtocol.leafCount]; rw [prefBuildStep_length]
    exact iter_branch_len_le (by omega) l.leafCount_pos r.leafCount_pos
      (stepNodeFromTree_length red acc i0 k hik t_k ht l _ _ tl ht'.1 (rectSub_bobL hsubPath)
        (fun _ _ hm => hi0_ev _ _ (rectMem_bobL hm)) (rectEval_bobL hk_ev))
      (stepNodeFromTree_length red acc i0 k hik t_k ht r _ _ tr ht'.2 (rectSub_bobR hsubPath)
        (fun _ _ hm => hi0_ev _ _ (rectMem_bobR hm)) (rectEval_bobR hk_ev))
  | .bob _ _ _, _, _, .leaf _, ht', _, _, _ => False.elim ht'

private structure SuffixState {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K)) (minK : Nat) where
  acc : SuffixDAG P.Verify
  treeOf : Fin (K + 1) → ProtoTree
  validOf : ∀ k : Fin (K + 1), minK ≤ k.val →
    protoTreeCondValid acc k.val K (red.queryProto k) ⟨fun _ => true, fun _ => true⟩ (treeOf k)

private theorem suffixState_prepend {P : CommTFNPProblem} {qCost sCost K : Nat}
    {red : CommToQueryReduces qCost sCost P (iterProblem K)} {minK : Nat} {rect : Rect P.X P.Y}
    (st : SuffixState red minK) (pb : PrefBuild P.Verify st.acc rect) :
    ∀ k : Fin (K + 1), minK ≤ k.val →
      protoTreeCondValid (prependPrefix st.acc pb) k.val K (red.queryProto k)
        ⟨fun _ => true, fun _ => true⟩ (st.treeOf k) :=
  fun k hk => protoTreeCondValid_of_extends (suffixExtends_prepend st.acc pb) k.val K _ _ _
    (st.validOf k hk)

private def registerLeafCase {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K))
    (i0 k : Fin (K + 1)) (hik : i0.val < k.val) (rect : Rect P.X P.Y)
    (st : SuffixState red (i0.val + 1))
    (hpi : ∀ x y, rect.mem x y = true → (DetCommProtocol.leaf k).eval x y = (red.queryProto i0).eval x y) :
    ProtoTree × SuffixState red (i0.val + 1) :=
  let hpi' : ∀ x y, rect.mem x y = true → (red.queryProto i0).eval x y = k :=
    fun x y hm => (hpi x y hm).symm
  let pb := stepNodeFromTree red st.acc i0 k hik (st.treeOf k)
    (st.validOf k hik) (red.queryProto k) rect ⟨fun _ => true, fun _ => true⟩ (st.treeOf k)
    (st.validOf k hik) (fun _ _ _ => rfl) hpi' (fun _ _ _ => rfl)
  let acc' := prependPrefix st.acc pb
  let rp := acc'.nodes.length - 1
  (.leaf (some rp),
    { acc := acc'
      treeOf := st.treeOf
      validOf := suffixState_prepend st pb })

private theorem registerLeafCase_spec {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K))
    (i0 k : Fin (K + 1)) (hik : i0.val < k.val) (rect : Rect P.X P.Y)
    (st : SuffixState red (i0.val + 1))
    (hpi : ∀ x y, rect.mem x y = true → (DetCommProtocol.leaf k).eval x y = (red.queryProto i0).eval x y) :
    let res := registerLeafCase red i0 k hik rect st hpi
    res.2.treeOf = st.treeOf ∧
    SuffixExtends st.acc res.2.acc ∧
    protoTreeCondValid res.2.acc i0.val K (.leaf k) rect res.1 ∧
    res.2.acc.nodes.length ≤
      st.acc.nodes.length + 1 * ((4 * 2 ^ sCost + 3) * 2 ^ qCost) := by
  dsimp only [registerLeafCase]
  set hpi' : ∀ x y, rect.mem x y = true → (red.queryProto i0).eval x y = k :=
    fun x y hm => (hpi x y hm).symm
  set pb := stepNodeFromTree red st.acc i0 k hik (st.treeOf k)
    (st.validOf k hik) (red.queryProto k) rect ⟨fun _ => true, fun _ => true⟩ (st.treeOf k)
    (st.validOf k hik) (fun _ _ _ => rfl) hpi' (fun _ _ _ => rfl)
  set acc' := prependPrefix st.acc pb
  set rp := acc'.nodes.length - 1
  refine ⟨rfl, suffixExtends_prepend st.acc pb, fun _ => ?_, ?_⟩
  · obtain ⟨hrp, hrect⟩ := prependPrefix_root_rect st.acc pb
    exact ⟨rp, rfl, hrp, fun x y hm => by rw [hrect]; exact hm⟩
  · have hlen : acc'.nodes.length = pb.specs.length + st.acc.nodes.length :=
      prependPrefix_length st.acc pb
    have hpblen : pb.specs.length ≤ (4 * 2 ^ sCost + 3) * (red.queryProto k).leafCount - 1 :=
      stepNodeFromTree_length red st.acc i0 k hik (st.treeOf k)
        (st.validOf k hik) (red.queryProto k) rect ⟨fun _ => true, fun _ => true⟩
        (st.treeOf k) (st.validOf k hik) (fun _ _ _ => rfl) hpi' (fun _ _ _ => rfl)
    have hq : (red.queryProto k).leafCount ≤ 2 ^ qCost :=
      le_trans (red.queryProto k).leafCount_le_two_pow_ccCost
        (Nat.pow_le_pow_right (by decide) (red.queryCost k))
    have hmul := Nat.mul_le_mul_left (4 * 2 ^ sCost + 3) hq
    omega

private def registerVertexLeaves {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K)) (i0 : Fin (K + 1)) :
    ∀ (π : DetCommProtocol P.X P.Y (Fin (K + 1))) (rect : Rect P.X P.Y),
      SuffixState red (i0.val + 1) →
      (∀ x y, rect.mem x y = true → π.eval x y = (red.queryProto i0).eval x y) →
      ProtoTree × SuffixState red (i0.val + 1)
  | .leaf k, rect, st, hpi =>
    if hik : i0.val < k.val then registerLeafCase red i0 k hik rect st hpi else (.leaf none, st)
  | .alice f l r, rect, st, hpi =>
    let rL := registerVertexLeaves red i0 l ⟨fun x => rect.A x && !f x, rect.B⟩ st (rectEval_aliceL hpi)
    let rR := registerVertexLeaves red i0 r ⟨fun x => rect.A x && f x, rect.B⟩ rL.2 (rectEval_aliceR hpi)
    (.branch rL.1 rR.1, rR.2)
  | .bob g l r, rect, st, hpi =>
    let rL := registerVertexLeaves red i0 l ⟨rect.A, fun y => rect.B y && !g y⟩ st (rectEval_bobL hpi)
    let rR := registerVertexLeaves red i0 r ⟨rect.A, fun y => rect.B y && g y⟩ rL.2 (rectEval_bobR hpi)
    (.branch rL.1 rR.1, rR.2)

private theorem reg_step_arith {n0 n1 n2 l1 l2 C : Nat}
    (h1 : n1 ≤ n0 + l1 * C) (h2 : n2 ≤ n1 + l2 * C) :
    n2 ≤ n0 + (l1 + l2) * C := by rw [Nat.add_mul]; omega

private theorem registerVertexLeaves_spec {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K)) (i0 : Fin (K + 1)) :
    ∀ (π : DetCommProtocol P.X P.Y (Fin (K + 1))) (rect : Rect P.X P.Y)
      (st : SuffixState red (i0.val + 1))
      (hpi : ∀ x y, rect.mem x y = true → π.eval x y = (red.queryProto i0).eval x y),
      let res := registerVertexLeaves red i0 π rect st hpi
      res.2.treeOf = st.treeOf ∧ SuffixExtends st.acc res.2.acc ∧
      protoTreeCondValid res.2.acc i0.val K π rect res.1 ∧
      res.2.acc.nodes.length ≤ st.acc.nodes.length + π.leafCount * ((4 * 2 ^ sCost + 3) * 2 ^ qCost)
  | .leaf k, rect, st, hpi => by
    dsimp only [registerVertexLeaves, DetCommProtocol.leafCount]
    split_ifs with hik
    · exact registerLeafCase_spec red i0 k hik rect st hpi
    · exact ⟨rfl, suffixExtends_refl st.acc, fun hbad => absurd hbad hik, Nat.le_add_right _ _⟩
  | .alice f l r, rect, st, hpi => by
    dsimp only [registerVertexLeaves, DetCommProtocol.leafCount]
    have hL := registerVertexLeaves_spec red i0 l ⟨fun x => rect.A x && !f x, rect.B⟩ st (rectEval_aliceL hpi)
    have hR := registerVertexLeaves_spec red i0 r ⟨fun x => rect.A x && f x, rect.B⟩
      (registerVertexLeaves red i0 l _ st (rectEval_aliceL hpi)).2 (rectEval_aliceR hpi)
    exact ⟨hR.1.trans hL.1, suffixExtends_trans hL.2.1 hR.2.1,
      ⟨protoTreeCondValid_of_extends hR.2.1 i0.val K l _ _ hL.2.2.1, hR.2.2.1⟩,
      reg_step_arith hL.2.2.2 hR.2.2.2⟩
  | .bob g l r, rect, st, hpi => by
    dsimp only [registerVertexLeaves, DetCommProtocol.leafCount]
    have hL := registerVertexLeaves_spec red i0 l ⟨rect.A, fun y => rect.B y && !g y⟩ st (rectEval_bobL hpi)
    have hR := registerVertexLeaves_spec red i0 r ⟨rect.A, fun y => rect.B y && g y⟩
      (registerVertexLeaves red i0 l _ st (rectEval_bobL hpi)).2 (rectEval_bobR hpi)
    exact ⟨hR.1.trans hL.1, suffixExtends_trans hL.2.1 hR.2.1,
      ⟨protoTreeCondValid_of_extends hR.2.1 i0.val K l _ _ hL.2.2.1, hR.2.2.1⟩,
      reg_step_arith hL.2.2.2 hR.2.2.2⟩

private def buildSuffixFrom {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K)) :
    ∀ (steps : Nat), steps ≤ K + 1 → SuffixState red (K + 1 - steps)
  | 0, _ => { acc := ⟨[], fun _ hi => by cases hi⟩, treeOf := fun _ => .leaf none
              validOf := fun k hk => by have := k.isLt; omega }
  | steps + 1, hbd =>
    let prev := buildSuffixFrom red steps (by omega)
    let i0 : Fin (K + 1) := ⟨K + 1 - (steps + 1), by omega⟩
    let stPrev : SuffixState red (i0.val + 1) :=
      { acc := prev.acc, treeOf := prev.treeOf
        validOf := fun k hk => prev.validOf k (by have hi0 : i0.val = K + 1 - (steps + 1) := rfl; omega) }
    let res := registerVertexLeaves red i0 (red.queryProto i0) ⟨fun _ => true, fun _ => true⟩
      stPrev (fun _ _ _ => rfl)
    { acc := res.2.acc, treeOf := fun k => if k = i0 then res.1 else res.2.treeOf k
      validOf := fun k hk => by
        have hreg := registerVertexLeaves_spec red i0 (red.queryProto i0)
          ⟨fun _ => true, fun _ => true⟩ stPrev (fun _ _ _ => rfl)
        by_cases heq : k = i0
        · subst heq; simp only [↓reduceIte]; exact hreg.2.2.1
        · simp only [heq, ↓reduceIte]
          have hne : k.val ≠ i0.val := fun hv => heq (Fin.ext hv)
          have hk' : i0.val + 1 ≤ k.val := by have hi0 : i0.val = K + 1 - (steps + 1) := rfl; omega
          rw [congrFun hreg.1 k]
          exact protoTreeCondValid_of_extends hreg.2.1 k.val K _ _ _ (stPrev.validOf k hk') }

private theorem buildSuffixFrom_length {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K)) :
    ∀ (steps : Nat) (hbd : steps ≤ K + 1),
      (buildSuffixFrom red steps hbd).acc.nodes.length ≤
        steps * (2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost))
  | 0, _ => by simp [buildSuffixFrom]
  | steps + 1, hbd => by
    dsimp only [buildSuffixFrom]
    set prev := buildSuffixFrom red steps (by omega)
    set i0 : Fin (K + 1) := ⟨K + 1 - (steps + 1), by omega⟩
    set stPrev : SuffixState red (i0.val + 1) :=
      { acc := prev.acc, treeOf := prev.treeOf
        validOf := fun k hk => prev.validOf k (by have hi0 : i0.val = K + 1 - (steps + 1) := rfl; omega) }
    have hreg := registerVertexLeaves_spec red i0 (red.queryProto i0)
      ⟨fun _ => true, fun _ => true⟩ stPrev (fun _ _ _ => rfl)
    have hleaf : (red.queryProto i0).leafCount ≤ 2 ^ qCost :=
      le_trans (red.queryProto i0).leafCount_le_two_pow_ccCost
        (Nat.pow_le_pow_right (by decide) (red.queryCost i0))
    calc (buildSuffixFrom red (steps + 1) hbd).acc.nodes.length
        ≤ stPrev.acc.nodes.length + (red.queryProto i0).leafCount * ((4 * 2 ^ sCost + 3) * 2 ^ qCost) := hreg.2.2.2
      _ ≤ steps * (2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost)) +
            2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost) :=
          Nat.add_le_add (buildSuffixFrom_length red steps (by omega)) (Nat.mul_le_mul_right _ hleaf)
      _ = (steps + 1) * (2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost)) := by ring

private def stepRootFromTree {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K))
    (acc : SuffixDAG P.Verify)
    (t0 : ProtoTree) (ht0 : protoTreeCondValid acc 0 K (red.queryProto (0 : Fin (K + 1)))
      ⟨fun _ => true, fun _ => true⟩ t0) :
    ∀ (π : DetCommProtocol P.X P.Y (Fin (K + 1))) (rect rPath : Rect P.X P.Y) (t : ProtoTree),
      protoTreeCondValid acc 0 K π rPath t →
      (∀ x y, rect.mem x y = true → rPath.mem x y = true) →
      (∀ x y, rect.mem x y = true → π.eval x y = (red.queryProto (0 : Fin (K + 1))).eval x y) →
      PrefBuild P.Verify acc rect
  | .leaf k, rect, rPath, .leaf opt, ht', hsubPath, h0_ev =>
    if hk : 0 < k.val then
      let rp := opt.getD 0
      { specs := [.jump rect rp]
        nonempty := by simp
        root_eq := rfl
        valid := fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          obtain ⟨rp', hopt, hrp, hsub⟩ := ht' hk
          dsimp only [rp]; rw [hopt]; dsimp only [Option.getD]
          exact ⟨hrp, fun x y hm => hsub x y (hsubPath x y hm)⟩ }
    else
      prefBuildOfProto (red.solProto (0 : Fin (K + 1))) rect fun x y hm => by
        apply red.sound x y (0 : Fin (K + 1))
        dsimp only [iterProblem]
        change iterVerify (fun q => (red.queryProto q).eval x y) 0 = true
        have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos hk)
        have h0' : (red.queryProto (0 : Fin (K + 1))).eval x y = (0 : Fin (K + 1)) := by
          have := h0_ev x y hm; dsimp only [DetCommProtocol.eval] at this; rw [← this, hk0]
        simp [iterVerify, h0']
  | .leaf _, _, _, .branch _ _, ht', _, _ => False.elim ht'
  | .alice f l r, rect, rPath, .branch tl tr, ht', hsubPath, h0_ev =>
    let rectL : Rect P.X P.Y := ⟨fun x => rect.A x && !f x, rect.B⟩
    let rectR : Rect P.X P.Y := ⟨fun x => rect.A x && f x, rect.B⟩
    let pL := stepRootFromTree red acc t0 ht0 l rectL _ tl ht'.1
      (rectSub_aliceL hsubPath) (rectEval_aliceL h0_ev)
    let pR := stepRootFromTree red acc t0 ht0 r rectR _ tr ht'.2
      (rectSub_aliceR hsubPath) (rectEval_aliceR h0_ev)
    prefBuildStep rect rectL rectR pL pR fun x y hm => by
      simp only [Rect.mem_eq_true_iff] at hm
      cases hfx : f x <;> simp [Rect.mem_eq_true_iff, rectL, rectR, hm.1, hm.2, hfx]
  | .alice _ _ _, _, _, .leaf _, ht', _, _ => False.elim ht'
  | .bob g l r, rect, rPath, .branch tl tr, ht', hsubPath, h0_ev =>
    let rectL : Rect P.X P.Y := ⟨rect.A, fun y => rect.B y && !g y⟩
    let rectR : Rect P.X P.Y := ⟨rect.A, fun y => rect.B y && g y⟩
    let pL := stepRootFromTree red acc t0 ht0 l rectL _ tl ht'.1
      (rectSub_bobL hsubPath) (rectEval_bobL h0_ev)
    let pR := stepRootFromTree red acc t0 ht0 r rectR _ tr ht'.2
      (rectSub_bobR hsubPath) (rectEval_bobR h0_ev)
    prefBuildStep rect rectL rectR pL pR fun x y hm => by
      simp only [Rect.mem_eq_true_iff] at hm
      cases hgy : g y <;> simp [Rect.mem_eq_true_iff, rectL, rectR, hm.1, hm.2, hgy]
  | .bob _ _ _, _, _, .leaf _, ht', _, _ => False.elim ht'

private theorem stepRootFromTree_length {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K))
    (acc : SuffixDAG P.Verify)
    (t0 : ProtoTree) (ht0 : protoTreeCondValid acc 0 K (red.queryProto (0 : Fin (K + 1)))
      ⟨fun _ => true, fun _ => true⟩ t0) :
    ∀ (π : DetCommProtocol P.X P.Y (Fin (K + 1))) (rect rPath : Rect P.X P.Y) (t : ProtoTree)
      (ht' : protoTreeCondValid acc 0 K π rPath t)
      (hsubPath : ∀ x y, rect.mem x y = true → rPath.mem x y = true)
      (h0_ev : ∀ x y, rect.mem x y = true → π.eval x y = (red.queryProto (0 : Fin (K + 1))).eval x y),
      (stepRootFromTree red acc t0 ht0 π rect rPath t ht' hsubPath h0_ev).specs.length ≤
        (4 * 2 ^ sCost + 3) * π.leafCount - 1
  | .leaf k, rect, rPath, .leaf opt, ht', hsubPath, h0_ev => by
    dsimp only [stepRootFromTree, DetCommProtocol.leafCount]
    split_ifs
    · have hpos : 1 ≤ 2 ^ sCost := Nat.one_le_two_pow
      simp only [List.length_singleton, Nat.mul_one]; omega
    · have hlen := prefBuildOfProto_length (acc := acc) (red.solProto (0 : Fin (K + 1))) rect fun x y hm => by
        apply red.sound x y (0 : Fin (K + 1))
        dsimp only [iterProblem]
        change iterVerify (fun q => (red.queryProto q).eval x y) 0 = true
        have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos ‹_›)
        have h0' : (red.queryProto (0 : Fin (K + 1))).eval x y = (0 : Fin (K + 1)) := by
          have := h0_ev x y hm; dsimp only [DetCommProtocol.eval] at this; rw [← this, hk0]
        simp [iterVerify, h0']
      have hcost : (red.solProto (0 : Fin (K + 1))).leafCount ≤ 2 ^ sCost :=
        le_trans (red.solProto (0 : Fin (K + 1))).leafCount_le_two_pow_ccCost
          (Nat.pow_le_pow_right (by decide) (red.solCost (0 : Fin (K + 1))))
      have hpos : 1 ≤ 2 ^ sCost := Nat.one_le_two_pow
      have : 2 * (red.solProto (0 : Fin (K + 1))).leafCount - 1 ≤ 2 * 2 ^ sCost := by omega
      omega
  | .leaf _, _, _, .branch _ _, ht', _, _ => False.elim ht'
  | .alice f l r, rect, rPath, .branch tl tr, ht', hsubPath, h0_ev => by
    dsimp only [stepRootFromTree, DetCommProtocol.leafCount]; rw [prefBuildStep_length]
    exact iter_branch_len_le (by omega) l.leafCount_pos r.leafCount_pos
      (stepRootFromTree_length red acc t0 ht0 l _ _ tl ht'.1 (rectSub_aliceL hsubPath) (rectEval_aliceL h0_ev))
      (stepRootFromTree_length red acc t0 ht0 r _ _ tr ht'.2 (rectSub_aliceR hsubPath) (rectEval_aliceR h0_ev))
  | .alice _ _ _, _, _, .leaf _, ht', _, _ => False.elim ht'
  | .bob g l r, rect, rPath, .branch tl tr, ht', hsubPath, h0_ev => by
    dsimp only [stepRootFromTree, DetCommProtocol.leafCount]; rw [prefBuildStep_length]
    exact iter_branch_len_le (by omega) l.leafCount_pos r.leafCount_pos
      (stepRootFromTree_length red acc t0 ht0 l _ _ tl ht'.1 (rectSub_bobL hsubPath) (rectEval_bobL h0_ev))
      (stepRootFromTree_length red acc t0 ht0 r _ _ tr ht'.2 (rectSub_bobR hsubPath) (rectEval_bobR h0_ev))
  | .bob _ _ _, _, _, .leaf _, ht', _, _ => False.elim ht'

/-- **Exact Unrestricted `CommToQueryReduces · (iterProblem K) → RectDAG` Compiler:**
Any unrestricted communication reduction from `P` to `Iter K` with query cost `≤ qCost` and
solution cost `≤ sCost` compiles constructively into a `RectDAG` solving `P.Verify` of total size
at most `(K + 2) * (2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost))`. -/
def commToIter_to_rectDAG {P : CommTFNPProblem} {qCost sCost K : Nat}
    (red : CommToQueryReduces qCost sCost P (iterProblem K)) :
    { D : RectDAG P.X P.Y P.Sol P.Verify //
      D.size ≤ (K + 2) * (2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost)) } :=
  let stAll := buildSuffixFrom red (K + 1) (le_refl (K + 1))
  have ht0 : protoTreeCondValid stAll.acc 0 K (red.queryProto (0 : Fin (K + 1)))
      ⟨fun _ => true, fun _ => true⟩ (stAll.treeOf (0 : Fin (K + 1))) :=
    stAll.validOf (0 : Fin (K + 1)) (by omega)
  let pbRoot := stepRootFromTree red stAll.acc (stAll.treeOf (0 : Fin (K + 1))) ht0
    (red.queryProto (0 : Fin (K + 1))) ⟨fun _ => true, fun _ => true⟩ ⟨fun _ => true, fun _ => true⟩
    (stAll.treeOf (0 : Fin (K + 1))) ht0 (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  let finalAcc := prependPrefix stAll.acc pbRoot
  have hne : finalAcc.nodes ≠ [] := by
    intro hnil
    have hl : finalAcc.nodes.length = 0 := by rw [hnil]; rfl
    have hpos : 0 < pbRoot.specs.length := List.length_pos_of_ne_nil pbRoot.nonempty
    have hlen := prependPrefix_length stAll.acc pbRoot
    dsimp only [finalAcc] at hl
    omega
  ⟨{ nodes := finalAcc.nodes
     nonempty := hne
     root_univ := fun x y => by
       have hroot := prependPrefix_head_rect stAll.acc pbRoot
       change (finalAcc.nodes[0]'(List.length_pos_of_ne_nil hne)).rect.mem x y = true
       rw [hroot]
       simp [Rect.mem]
     dag_valid := finalAcc.valid }, by
    dsimp only [RectDAG.size, finalAcc, stAll]
    rw [prependPrefix_length]
    have hlen0 := buildSuffixFrom_length red (K + 1) (le_refl (K + 1))
    have hpb := stepRootFromTree_length red stAll.acc (stAll.treeOf (0 : Fin (K + 1))) ht0
      (red.queryProto (0 : Fin (K + 1))) ⟨fun _ => true, fun _ => true⟩ ⟨fun _ => true, fun _ => true⟩
      (stAll.treeOf (0 : Fin (K + 1))) ht0 (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    have hq : (red.queryProto (0 : Fin (K + 1))).leafCount ≤ 2 ^ qCost :=
      le_trans (red.queryProto (0 : Fin (K + 1))).leafCount_le_two_pow_ccCost
        (Nat.pow_le_pow_right (by decide) (red.queryCost (0 : Fin (K + 1))))
    have hq1 : 1 ≤ 2 ^ qCost := Nat.one_le_two_pow
    have hpb' : pbRoot.specs.length ≤ 2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost) := by
      have h1 : (4 * 2 ^ sCost + 3) * (red.queryProto (0 : Fin (K + 1))).leafCount - 1 ≤
          (4 * 2 ^ sCost + 3) * 2 ^ qCost :=
        le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ hq)
      have h2 : (4 * 2 ^ sCost + 3) * 2 ^ qCost ≤
          2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost) := Nat.le_mul_of_pos_left _ hq1
      exact le_trans hpb (le_trans h1 h2)
    have hmul : (K + 1) * (2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost)) +
        2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost) =
        (K + 2) * (2 ^ qCost * ((4 * 2 ^ sCost + 3) * 2 ^ qCost)) := by ring
    omega⟩

private theorem liftedPHP_size_lb_contradiction {M d b K : Nat}
    (hM : 2 ≤ M) (hK : K ≤ 2 ^ b) (hbound : M ^ d < 4 * ((K + 2) * (2 ^ b * ((4 * 2 ^ b + 3) * 2 ^ b)))) :
    d < 4 * b + 7 := by
  have h1 : K + 2 ≤ 2 ^ (b + 2) := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [Nat.pow_add]; omega
  have h2 : 4 * 2 ^ b + 3 ≤ 2 ^ (b + 3) := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [Nat.pow_add]; omega
  have hprod : (K + 2) * (2 ^ b * ((4 * 2 ^ b + 3) * 2 ^ b)) ≤ 2 ^ (4 * b + 5) := by
    calc (K + 2) * (2 ^ b * ((4 * 2 ^ b + 3) * 2 ^ b))
        ≤ 2 ^ (b + 2) * (2 ^ b * (2 ^ (b + 3) * 2 ^ b)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))
      _ = 2 ^ (4 * b + 5) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
  have h4 : 4 * ((K + 2) * (2 ^ b * ((4 * 2 ^ b + 3) * 2 ^ b))) ≤ 2 ^ (4 * b + 7) := by
    calc 4 * ((K + 2) * (2 ^ b * ((4 * 2 ^ b + 3) * 2 ^ b)))
        ≤ 2 ^ 2 * 2 ^ (4 * b + 5) := Nat.mul_le_mul_left _ hprod
      _ = 2 ^ (4 * b + 7) := by rw [← Nat.pow_add]; congr 1; ring
  have h2d : 2 ^ d ≤ M ^ d := Nat.pow_le_pow_left hM d
  have hlt : 2 ^ d < 2 ^ (4 * b + 7) := lt_of_le_of_lt h2d (lt_of_lt_of_le hbound h4)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt

/-- Lifted `phpCNF n` two-party search problem (`Ind_{M^5}` with `M = 512 * (n + 1) * n`). -/
def liftedPHPCommProb (n : Nat) : CommTFNPProblem where
  X := XDom ((n + 1) * n) ((512 * ((n + 1) * n)) ^ 5)
  Y := YDom ((n + 1) * n) ((512 * ((n + 1) * n)) ^ 5)
  Sol := Clause ((n + 1) * n)
  Verify := liftedSearchCNF (phpCNF n) ((512 * ((n + 1) * n)) ^ 5)
  total x y := by
    have hsat := phpCNF_unsat n (indAssign x y)
    have ⟨c, hc, hcf⟩ : ∃ c ∈ phpCNF n, c.eval (indAssign x y) = false := by
      by_contra hno
      have hall : ∀ c ∈ phpCNF n, c.eval (indAssign x y) = true := fun c hc => by
        cases hce : c.eval (indAssign x y) with
        | true => rfl
        | false => exact False.elim (hno ⟨c, hc, hce⟩)
      have htrue := (CNF.eval_eq_true_iff (phpCNF n) (indAssign x y)).mpr hall
      rw [htrue] at hsat
      cases hsat
    exact ⟨c, hc, hcf⟩

/-- Explicit `CommTFNPFamily` for lifted `phpCNF (n + 4)` with polynomial input bits. -/
def liftedPHPCommFamily : CommTFNPFamily where
  prob n := liftedPHPCommProb (n + 4)
  inputBits n :=
    let N := (n + 5) * (n + 4)
    let M := 512 * N
    N * (Nat.log 2 (M ^ 5 + 2) + 1 + M ^ 5)

private theorem liftedPHP_inputBits_log_aux (L₀ N M : Nat) (hL0 : 5 ≤ L₀)
    (hN_lt : N ≤ 2 ^ (2 * L₀ + 4)) (hM_eq : M = 512 * N) :
    Nat.log 2 (N * (Nat.log 2 (M ^ 5 + 2) + 1 + M ^ 5) + 2) + 1 ≤ 42 * L₀ := by
  have hM_le : M ≤ 2 ^ (2 * L₀ + 13) := by
    have h512 : (512 : Nat) = 2 ^ 9 := by decide
    calc M = 512 * N := hM_eq
      _ ≤ 2 ^ 9 * 2 ^ (2 * L₀ + 4) := by rw [h512]; exact Nat.mul_le_mul_left _ hN_lt
      _ = 2 ^ (2 * L₀ + 13) := by rw [← Nat.pow_add]; congr 1; omega
  have hM5_le : M ^ 5 ≤ 2 ^ (10 * L₀ + 65) := by
    calc M ^ 5 ≤ (2 ^ (2 * L₀ + 13)) ^ 5 := Nat.pow_le_pow_left hM_le 5
      _ = 2 ^ (10 * L₀ + 65) := by rw [← Nat.pow_mul]; congr 1; ring
  have hlogM5 : Nat.log 2 (M ^ 5 + 2) + 1 ≤ 10 * L₀ + 67 := by
    have h1 : 1 ≤ 2 ^ (10 * L₀ + 65) := Nat.one_le_two_pow
    have h4 : 2 ^ (10 * L₀ + 67) = 4 * 2 ^ (10 * L₀ + 65) := by
      rw [show 10 * L₀ + 67 = (10 * L₀ + 65) + 2 by omega, Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
    have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega : M ^ 5 + 2 < 2 ^ (10 * L₀ + 67))
    omega
  have hlogM5_pow : Nat.log 2 (M ^ 5 + 2) + 1 + M ^ 5 ≤ 2 ^ (10 * L₀ + 66) := by
    have hlt1 : 10 * L₀ + 64 < 2 ^ (10 * L₀ + 64) := Nat.lt_two_pow_self
    have hs0 : 2 ^ (10 * L₀ + 65) = 2 * 2 ^ (10 * L₀ + 64) := by
      rw [show 10 * L₀ + 65 = (10 * L₀ + 64) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hs1 : 2 ^ (10 * L₀ + 66) = 2 * 2 ^ (10 * L₀ + 65) := by
      rw [show 10 * L₀ + 66 = (10 * L₀ + 65) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  have hprod : N * (Nat.log 2 (M ^ 5 + 2) + 1 + M ^ 5) ≤ 2 ^ (12 * L₀ + 70) := by
    calc N * (Nat.log 2 (M ^ 5 + 2) + 1 + M ^ 5)
        ≤ 2 ^ (2 * L₀ + 4) * 2 ^ (10 * L₀ + 66) := Nat.mul_le_mul hN_lt hlogM5_pow
      _ = 2 ^ (12 * L₀ + 70) := by rw [← Nat.pow_add]; congr 1; ring
  have hge2 : 2 ≤ 2 ^ (12 * L₀ + 70) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hs71 : 2 ^ (12 * L₀ + 71) = 2 * 2 ^ (12 * L₀ + 70) := by
    rw [show 12 * L₀ + 71 = (12 * L₀ + 70) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hmid : N * (Nat.log 2 (M ^ 5 + 2) + 1 + M ^ 5) + 2 ≤ 2 ^ (12 * L₀ + 71) := by omega
  have hbits_le : N * (Nat.log 2 (M ^ 5 + 2) + 1 + M ^ 5) + 2 < 2 ^ (40 * L₀) :=
    lt_of_le_of_lt hmid (Nat.pow_lt_pow_right (by decide) (by omega))
  have hlog_lt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hbits_le
  omega

private theorem liftedPHP_inputBits_log_le (n₀ : Nat) (hn20 : 20 ≤ n₀) :
    Nat.log 2 (liftedPHPCommFamily.inputBits n₀ + 2) + 1 ≤ 42 * (Nat.log 2 (n₀ + 2) + 1) := by
  let L₀ := Nat.log 2 (n₀ + 2) + 1; let N := (n₀ + 5) * (n₀ + 4)
  have h1 : n₀ + 2 < 2 ^ L₀ := Nat.lt_pow_succ_log_self (by decide) (n₀ + 2)
  have h4 : 2 ^ (L₀ + 2) = 4 * 2 ^ L₀ := by rw [Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
  have hN_lt : N ≤ 2 ^ (2 * L₀ + 4) := by
    calc N ≤ 2 ^ (L₀ + 2) * 2 ^ (L₀ + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 ^ (2 * L₀ + 4) := by rw [← Nat.pow_add]; congr 1; omega
  have hlog16 : 4 ≤ Nat.log 2 (n₀ + 2) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  exact liftedPHP_inputBits_log_aux L₀ N (512 * N) (by omega) hN_lt rfl

/-- **Unrestricted `PLS^{cc}` Lower Bound on `liftedPHPCommFamily` (`liftedPHP_notin_plscc`):**
`liftedPHPCommFamily ∉ InPLScc` unconditionally against arbitrary two-party protocols, by
compiling any `CommPolylogReduces · iterProblem` reduction through `commToIter_to_rectDAG`
into `liftedPHP_rectDAG_and_monotoneCircuit_exp_lb`. -/
theorem liftedPHP_notin_plscc : ¬ InPLScc liftedPHPCommFamily := by
  rintro ⟨c, k, hck⟩
  let C_exp := 4 * c * 42 ^ k + 8
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 3 C_exp k (by decide)
  let n₀ := max N₀ 20
  let n := n₀ + 4
  have hn4 : 4 ≤ n := by omega
  let N := (n + 1) * n
  let M := 512 * N
  let b := c * (Nat.log 2 (liftedPHPCommFamily.inputBits n₀ + 2) + 1) ^ k
  rcases hck n₀ with ⟨K, hK, ⟨red⟩⟩
  obtain ⟨D, hD⟩ := commToIter_to_rectDAG red
  have hlb := (liftedPHP_rectDAG_and_monotoneCircuit_exp_lb n hn4).1 D
  have hM2 : 2 ≤ M := by dsimp only [M, N]; nlinarith
  have hlt := liftedPHP_size_lb_contradiction hM2 hK (lt_of_lt_of_le hlb (Nat.mul_le_mul_left 4 hD))
  have hL_le := liftedPHP_inputBits_log_le n₀ (le_max_right N₀ 20)
  let L₀ := Nat.log 2 (n₀ + 2) + 1
  have hb_le : b ≤ (c * 42 ^ k) * L₀ ^ k := by
    have hp : (Nat.log 2 (liftedPHPCommFamily.inputBits n₀ + 2) + 1) ^ k ≤ (42 * L₀) ^ k :=
      Nat.pow_le_pow_left hL_le k
    rw [Nat.mul_pow] at hp
    calc b ≤ c * (42 ^ k * L₀ ^ k) := Nat.mul_le_mul_left c hp
      _ = (c * 42 ^ k) * L₀ ^ k := by ring
  have h1Lk : 1 ≤ L₀ ^ k := Nat.one_le_pow k _ (Nat.le_add_left 1 _)
  have hup : n₀ / 3 < C_exp * L₀ ^ k := by
    have h4b : 4 * b + 7 ≤ C_exp * L₀ ^ k := by
      calc 4 * b + 7 ≤ 4 * ((c * 42 ^ k) * L₀ ^ k) + 8 * L₀ ^ k := by omega
        _ = C_exp * L₀ ^ k := by dsimp [C_exp]; ring
    have hn_div : n₀ / 3 ≤ (n - 1) / 3 := by dsimp [n]; omega
    omega
  exact absurd (lt_trans hup (hN₀ n₀ (le_max_left N₀ 20))) (Nat.lt_irrefl _)

/-! ## Section 6: `GPW` Lifting of `BCEIP` Separations Along `Ind_{M^5}` -/

/-- Predicate asserting that a two-party protocol over `Ind_m^n` depends solely on the
decoded Boolean assignment `indAssign x y : Assignment n`. -/
def IsIndOblivious {n m : Nat} {α : Type}
    (π : DetCommProtocol (XDom n m) (YDom n m) α) : Prop :=
  ∀ x₁ y₁ x₂ y₂, indAssign x₁ y₁ = indAssign x₂ y₂ → π.eval x₁ y₁ = π.eval x₂ y₂

private theorem detCommMap_isIndOblivious {n m : Nat} {α β : Type} (h : α → β)
    {π : DetCommProtocol (XDom n m) (YDom n m) α} (hπ : IsIndOblivious π) :
    IsIndOblivious (detCommMap h π) := fun x₁ y₁ x₂ y₂ heq => by
  simp only [detCommMap_eval]; exact congrArg h (hπ x₁ y₁ x₂ y₂ heq)

private theorem evalDTWithComm_isIndOblivious {n m : Nat} {Q₁ Ans₁ Out : Type}
    (proto : Q₁ → DetCommProtocol (XDom n m) (YDom n m) Ans₁)
    (hproto : ∀ q, IsIndOblivious (proto q)) :
    ∀ t : QueryTFNP.QueryDT Q₁ Ans₁ Out, IsIndOblivious (evalDTWithComm proto t)
  | .leaf _, _, _, _, _, _ => rfl
  | .branch q k, x₁, y₁, x₂, y₂, heq => by
    simp only [evalDTWithComm, detCommBind_eval]
    rw [hproto q x₁ y₁ x₂ y₂ heq]
    exact evalDTWithComm_isIndOblivious proto hproto (k ((proto q).eval x₂ y₂)) x₁ y₁ x₂ y₂ heq

private theorem indCoordProtocol_isIndOblivious {n m : Nat} (hm : 0 < m) (v : Fin n) :
    IsIndOblivious (indCoordProtocol hm v) := fun x₁ y₁ x₂ y₂ heq => by
  rw [indCoordProtocol_eval, indCoordProtocol_eval, heq]

private theorem log2_pow5_ge_40 {n M : Nat} (_hn : 1 ≤ n) (hM : 256 * n ≤ M) :
    40 ≤ Nat.log 2 (M ^ 5) := by
  have hM256 : 256 ≤ M := by omega
  have h240 : 2 ^ 40 ≤ M ^ 5 := by
    calc 2 ^ 40 = (2 ^ 8) ^ 5 := by norm_num
      _ ≤ M ^ 5 := Nat.pow_le_pow_left hM256 5
  exact (Nat.le_log_iff_pow_le (by decide) (by positivity)).mpr h240

private theorem nat_pow_polylog_le {a b cl kl e : Nat} (h : a ≤ cl * b ^ kl) :
    a ^ e ≤ (cl + 1) ^ e * b ^ (e * kl) := by
  calc a ^ e ≤ (cl * b ^ kl) ^ e := Nat.pow_le_pow_left h e
    _ = cl ^ e * b ^ (e * kl) := by rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm kl e]
    _ ≤ (cl + 1) ^ e * b ^ (e * kl) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) e)

private def liftBoolDT {n : Nat} {S : QueryTFNPProblem} {Out : Type}
    (hQ : S.Q = Fin n) (hAns : S.Ans = Bool) :
    QueryTFNP.QueryDT (Fin n) Bool Out → QueryTFNP.QueryDT S.Q S.Ans Out
  | .leaf v => .leaf v
  | .branch v k => .branch (cast hQ.symm v) (fun a => liftBoolDT hQ hAns (k (cast hAns a)))

private theorem liftBoolDT_depthLe {n : Nat} {S : QueryTFNPProblem} {Out : Type}
    (hQ : S.Q = Fin n) (hAns : S.Ans = Bool) :
    ∀ {d : Nat} (T : QueryTFNP.QueryDT (Fin n) Bool Out),
      T.DepthLe d → (liftBoolDT hQ hAns T).DepthLe d
  | 0, .leaf _, _ => by unfold liftBoolDT QueryTFNP.QueryDT.DepthLe; trivial
  | 0, .branch _ _, h => False.elim h
  | _ + 1, .leaf _, _ => by unfold liftBoolDT QueryTFNP.QueryDT.DepthLe; trivial
  | _ + 1, .branch _ k, h => fun a => liftBoolDT_depthLe hQ hAns (k (cast hAns a)) (h (cast hAns a))

private theorem liftBoolDT_eval {n : Nat} {S : QueryTFNPProblem} {Out : Type}
    (hQ : S.Q = Fin n) (hAns : S.Ans = Bool) :
    ∀ (T : QueryTFNP.QueryDT (Fin n) Bool Out) (z : Assignment n),
      (liftBoolDT hQ hAns T).eval (fun q => cast hAns.symm (z (cast hQ q))) = T.eval z
  | .leaf _, _ => rfl
  | .branch v k, z => by
    dsimp only [liftBoolDT, QueryTFNP.QueryDT.eval]; simp only [cast_cast, cast_eq]
    exact liftBoolDT_eval hQ hAns (k (z v)) z

/-- **GPW Lifting for `Ind`-Oblivious Protocols (`gpw_lift_obliv_protocol`):**
Applies `GPWQueryToCommLiftingTheorem.gpw_lifting_rel` (`1 ≤ n`, `256 * n ≤ M`) to lift any
`Ind_{M^5}`-oblivious deterministic protocol `π` to a decision tree `T : QueryDT n α` of depth
`≤ π.ccCost` computing `z ↦ π.eval (fun _ => 0) (fun v _ => z v)`. -/
theorem gpw_lift_obliv_protocol {n M : Nat} {α : Type} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (π : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) α) (hπ : IsIndOblivious π) :
    ∃ T : QueryTFNP.QueryDT (Fin n) Bool α,
      T.DepthLe π.ccCost ∧ ∀ x y, T.eval (indAssign x y) = π.eval x y := by
  have hm5 : 0 < M ^ 5 := Nat.pow_pos (by omega)
  let f : Assignment n → α := fun z => π.eval (fun _ => ⟨0, hm5⟩) (fun v _ => z v)
  let R : Assignment n → α → Prop := fun z a => a = f z
  have hsol : π.SolvesRel (liftedRel R (M ^ 5)) := fun x y => by
    dsimp only [liftedRel, R, f]
    exact hπ x y (fun _ => ⟨0, hm5⟩) (fun v _ => indAssign x y v)
      (indAssign_const_zero hm5 (indAssign x y)).symm
  obtain ⟨d, hdt, _, hlog5⟩ := gpw_lifting_rel (n := n) (M := M) (R := R) hn hM ⟨π, le_refl _, hsol⟩
  obtain ⟨T, hd_le, hTsol⟩ := hdt
  have h40d : 40 * d ≤ d * Nat.log 2 (M ^ 5) := by
    rw [Nat.mul_comm 40 d]; exact Nat.mul_le_mul_left d (log2_pow5_ge_40 hn hM)
  have hd_cc : d ≤ π.ccCost := by omega
  refine ⟨T, QueryTFNP.QueryDT.depthLe_mono hd_cc ((dtDepth_le_iff_depthLe T d).mp hd_le), fun x y => ?_⟩
  have hfx := hTsol (indAssign x y)
  dsimp only [R, f] at hfx
  rw [hfx]; exact hπ _ _ x y (indAssign_const_zero hm5 (indAssign x y))

/-- Query-factored (`Ind`-oblivious) communication reduction from `liftedQueryCommProb S hQ hAns m`
to a black-box query problem `Q`. -/
structure CommIndFactoredRed (qCost sCost : Nat) {n m : Nat} (S : QueryTFNPProblem)
    (hQ : S.Q = Fin n) (hAns : S.Ans = Bool) (Q : QueryTFNPProblem) where
  -- Underlying unrestricted communication reduction.
  toRed : CommToQueryReduces qCost sCost (liftedQueryCommProb S hQ hAns m) Q
  -- Every query-simulation protocol depends only on `indAssign x y`.
  queryObliv : ∀ q, IsIndOblivious (toRed.queryProto q)
  -- Every solution-recovery protocol depends only on `indAssign x y`.
  solObliv : ∀ s, IsIndOblivious (toRed.solProto s)

/-- Every `queryReduces_lifts_to_comm` reduction is automatically `Ind`-oblivious. -/
noncomputable def queryReduces_lifts_to_factored {n m qd sd : Nat} (hm : 0 < m)
    {S Q : QueryTFNPProblem} (hQ : S.Q = Fin n) (hAns : S.Ans = Bool)
    (r : QueryReduces qd sd S Q) :
    CommIndFactoredRed (qd * (Nat.log 2 m + 2)) (sd * (Nat.log 2 m + 2)) (m := m) S hQ hAns Q where
  toRed := queryReduces_lifts_to_comm hm hQ hAns r
  queryObliv _ := evalDTWithComm_isIndOblivious _
    (fun qS => detCommMap_isIndOblivious _ (indCoordProtocol_isIndOblivious hm (cast hQ qS))) _
  solObliv _ := evalDTWithComm_isIndOblivious _
    (fun qS => detCommMap_isIndOblivious _ (indCoordProtocol_isIndOblivious hm (cast hQ qS))) _

/-- **GPW Lifting for Query-Factored Reductions (`gpw_lift_indFactoredRed`):**
Lifts any `CommIndFactoredRed qCost sCost S hQ hAns Q` over `Ind_{M^5}` (`1 ≤ n`, `256 * n ≤ M`)
via `gpw_lifting_rel` directly to a black-box decision-tree reduction `QueryReduces qCost sCost S Q`. -/
theorem gpw_lift_indFactoredRed {qCost sCost n M : Nat} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    {S Q : QueryTFNPProblem} (hQ : S.Q = Fin n) (hAns : S.Ans = Bool)
    (red : CommIndFactoredRed qCost sCost (m := M ^ 5) S hQ hAns Q) :
    Nonempty (QueryReduces qCost sCost S Q) := by
  classical
  have hm5 : 0 < M ^ 5 := Nat.pow_pos (by omega)
  have hq : ∀ q₂ : Q.Q, ∃ T : QueryTFNP.QueryDT (Fin n) Bool Q.Ans,
      T.DepthLe qCost ∧ ∀ x y, T.eval (indAssign x y) = (red.toRed.queryProto q₂).eval x y :=
    fun q₂ =>
      let ⟨T, hTd, hTev⟩ := gpw_lift_obliv_protocol hn hM (red.toRed.queryProto q₂) (red.queryObliv q₂)
      ⟨T, QueryTFNP.QueryDT.depthLe_mono (red.toRed.queryCost q₂) hTd, hTev⟩
  have hs : ∀ s₂ : Q.Sol, ∃ T : QueryTFNP.QueryDT (Fin n) Bool S.Sol,
      T.DepthLe sCost ∧ ∀ x y, T.eval (indAssign x y) = (red.toRed.solProto s₂).eval x y :=
    fun s₂ =>
      let ⟨T, hTd, hTev⟩ := gpw_lift_obliv_protocol hn hM (red.toRed.solProto s₂) (red.solObliv s₂)
      ⟨T, QueryTFNP.QueryDT.depthLe_mono (red.toRed.solCost s₂) hTd, hTev⟩
  refine ⟨{
    queryMap q₂ := liftBoolDT hQ hAns (Classical.choose (hq q₂))
    solMap s₂ := liftBoolDT hQ hAns (Classical.choose (hs s₂))
    queryDepth q₂ := liftBoolDT_depthLe hQ hAns _ (Classical.choose_spec (hq q₂)).1
    solDepth s₂ := liftBoolDT_depthLe hQ hAns _ (Classical.choose_spec (hs s₂)).1
    sound x s₂ hverify := ?_ }⟩
  let z : Assignment n := fun v => cast hAns (x (cast hQ.symm v))
  let xX : XDom n (M ^ 5) := fun _ => ⟨0, hm5⟩
  let yY : YDom n (M ^ 5) := fun v _ => z v
  have hxy : indAssign xX yY = z := indAssign_const_zero hm5 z
  have hx_eq : x = fun q => cast hAns.symm (z (cast hQ q)) := by
    funext q; dsimp only [z]; simp
  have hsim_q : ∀ q₂, (liftBoolDT hQ hAns (Classical.choose (hq q₂))).eval x =
      (red.toRed.queryProto q₂).eval xX yY := fun q₂ => by
    rw [hx_eq, liftBoolDT_eval, ← hxy]
    exact (Classical.choose_spec (hq q₂)).2 xX yY
  have hver' : Q.Verify (fun q₂ => (red.toRed.queryProto q₂).eval xX yY) s₂ := by
    have hfn : (fun q₂ => (liftBoolDT hQ hAns (Classical.choose (hq q₂))).eval x) =
        fun q₂ => (red.toRed.queryProto q₂).eval xX yY := funext hsim_q
    rwa [← hfn]
  have hP := red.toRed.sound xX yY s₂ hver'
  dsimp only [liftedQueryCommProb, liftedQueryRel, liftedRel] at hP
  have hs_eq : (liftBoolDT hQ hAns (Classical.choose (hs s₂))).eval x =
      (red.toRed.solProto s₂).eval xX yY := by
    rw [hx_eq, liftBoolDT_eval, ← hxy]
    exact (Classical.choose_spec (hs s₂)).2 xX yY
  have hz_eq : (fun q => cast hAns.symm (indAssign xX yY (cast hQ q))) = x := by
    funext q; rw [hxy]; exact congrFun hx_eq.symm q
  rw [hs_eq]
  rwa [hz_eq] at hP

/-- An `Ind_{M^5}`-lifted `TFNP^{cc}` problem family together with its booleanized underlying
query family `orig` and bidirectional polylogarithmic equivalence witnesses. -/
structure IndLiftedFamily where
  -- Original black-box query family.
  orig : Nat → QueryTFNPProblem
  -- Booleanized variable count `nVars n` (satisfies `1 ≤ nVars n`).
  nVars : Nat → Nat
  -- Witness that `1 ≤ nVars n`.
  hn : ∀ n, 1 ≤ nVars n
  -- Gadget dimension `M n` (satisfies `256 * nVars n ≤ M n`).
  M : Nat → Nat
  -- Witness that `256 * nVars n ≤ M n`.
  hM : ∀ n, 256 * nVars n ≤ M n
  -- Booleanized query problem equivalent to `orig n`.
  toBool : Nat → QueryTFNPProblem
  -- Query type identification `(toBool n).Q = Fin (nVars n)`.
  hQ : ∀ n, (toBool n).Q = Fin (nVars n)
  -- Boolean answer identification `(toBool n).Ans = Bool`.
  hAns : ∀ n, (toBool n).Ans = Bool
  -- Constant-depth reduction `orig n ≤_{dt} toBool n`.
  encFwd : ∀ n, QueryReduces 1 0 (orig n) (toBool n)
  -- Polylogarithmic-depth reduction `toBool n ≤_{dt} orig n`.
  encBwd : ∃ c k : Nat, ∀ n,
    Nonempty (QueryReduces (c * (Nat.log 2 (n + 2) + 1) ^ k) 0 (toBool n) (orig n))
  -- Input bit-length parameter.
  inputBits : Nat → Nat
  -- Bidirectional polylogarithmic scaling bound between `n` and `inputBits n`.
  hLog : ∃ c k : Nat, ∀ n,
    Nat.log 2 (n + 2) + 1 ≤ c * (Nat.log 2 (inputBits n + 2) + 1) ^ k ∧
    Nat.log 2 (inputBits n + 2) + 1 ≤ c * (Nat.log 2 (n + 2) + 1) ^ k ∧
    Nat.log 2 ((M n) ^ 5) + 2 ≤ c * (Nat.log 2 (inputBits n + 2) + 1) ^ k

/-- Lifted two-party communication search problem of `F : IndLiftedFamily` at index `n`. -/
def IndLiftedFamily.prob (F : IndLiftedFamily) (n : Nat) : CommTFNPProblem :=
  liftedQueryCommProb (F.toBool n) (F.hQ n) (F.hAns n) ((F.M n) ^ 5)

/-- Underlying unrestricted `CommTFNPFamily` of `F : IndLiftedFamily`. -/
def IndLiftedFamily.toComm (F : IndLiftedFamily) : CommTFNPFamily where
  prob := F.prob
  inputBits := F.inputBits

/-- Query-factored polylogarithmic communication reduction `F ≤_{cc}^{fact} G`. -/
def CommFactoredPolylogReduces (F : IndLiftedFamily) (G : Nat → QueryTFNPProblem) : Prop :=
  ∃ c k : Nat, ∀ n : Nat,
    let b := c * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k
    ∃ M : Nat, M ≤ 2 ^ b ∧
      Nonempty (CommIndFactoredRed b b (m := (F.M n) ^ 5)
        (F.toBool n) (F.hQ n) (F.hAns n) (G M))

/-- Any query-factored communication reduction induces an unrestricted `CommPolylogReduces`. -/
theorem CommFactoredPolylogReduces.toUnrestricted {F : IndLiftedFamily}
    {G : Nat → QueryTFNPProblem} (h : CommFactoredPolylogReduces F G) :
    CommPolylogReduces F.toComm G := by
  rcases h with ⟨c, k, hck⟩
  exact ⟨c, k, fun n => let ⟨M, hM, ⟨r⟩⟩ := hck n; ⟨M, hM, ⟨r.toRed⟩⟩⟩

/-- Every query reduction `PolylogReduces F.orig G` lifts to BOTH `CommFactoredPolylogReduces`
and unrestricted `CommPolylogReduces`. -/
theorem IndLiftedFamily.ofPolylog {F : IndLiftedFamily} {G : Nat → QueryTFNPProblem}
    (h : PolylogReduces F.orig G) :
    CommFactoredPolylogReduces F G ∧ CommPolylogReduces F.toComm G := by
  rcases h with ⟨c, k, hck⟩
  rcases F.encBwd with ⟨cb, kb, hcb⟩
  rcases F.hLog with ⟨cl, kl, hcl⟩
  let cF := cb * c * (cl + 1) ^ (kb + k + 1) + c * (cl + 1) ^ k + cb + cl + 1
  let kF := (kb + k) * kl + kl
  have hmain : CommFactoredPolylogReduces F G := by
    refine ⟨cF, kF, fun n => ?_⟩
    dsimp only
    let Ln := Nat.log 2 (n + 2) + 1; let LF := Nat.log 2 (F.inputBits n + 2) + 1
    have hLF1 : 1 ≤ LF := Nat.le_add_left 1 _
    have ⟨hlog1, _, hlogM⟩ := hcl n
    have hm5 : 0 < (F.M n) ^ 5 := Nat.pow_pos (by have := F.hn n; have := F.hM n; omega)
    rcases hck n with ⟨M, hMpow, ⟨rG⟩⟩; rcases hcb n with ⟨rB⟩
    have hLn_pow : ∀ e : Nat, Ln ^ e ≤ (cl + 1) ^ e * LF ^ (e * kl) :=
      fun e => nat_pow_polylog_le hlog1
    have hcost_le : (cb * Ln ^ kb * (c * Ln ^ k)) * (Nat.log 2 ((F.M n) ^ 5) + 2) ≤ cF * LF ^ kF := by
      have h1 : cb * Ln ^ kb * (c * Ln ^ k) = (cb * c) * Ln ^ (kb + k) := by rw [Nat.pow_add]; ring
      have h2 : (cb * c) * Ln ^ (kb + k) ≤ (cb * c * (cl + 1) ^ (kb + k)) * LF ^ ((kb + k) * kl) :=
        calc (cb * c) * Ln ^ (kb + k) ≤ (cb * c) * ((cl + 1) ^ (kb + k) * LF ^ ((kb + k) * kl)) :=
              Nat.mul_le_mul_left _ (hLn_pow (kb + k))
          _ = (cb * c * (cl + 1) ^ (kb + k)) * LF ^ ((kb + k) * kl) := by ring
      have h3 : (cb * c * (cl + 1) ^ (kb + k)) * cl ≤ cb * c * (cl + 1) ^ (kb + k + 1) :=
        calc (cb * c * (cl + 1) ^ (kb + k)) * cl ≤ (cb * c * (cl + 1) ^ (kb + k)) * (cl + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ = cb * c * (cl + 1) ^ (kb + k + 1) := by rw [Nat.pow_succ]; ring
      calc (cb * Ln ^ kb * (c * Ln ^ k)) * (Nat.log 2 ((F.M n) ^ 5) + 2)
          ≤ ((cb * c * (cl + 1) ^ (kb + k)) * LF ^ ((kb + k) * kl)) * (cl * LF ^ kl) := by
            rw [h1]; exact Nat.mul_le_mul h2 hlogM
        _ = ((cb * c * (cl + 1) ^ (kb + k)) * cl) * LF ^ kF := by dsimp only [kF]; rw [Nat.pow_add]; ring
        _ ≤ (cb * c * (cl + 1) ^ (kb + k + 1)) * LF ^ kF := Nat.mul_le_mul_right _ h3
        _ ≤ cF * LF ^ kF := Nat.mul_le_mul_right _ (by dsimp [cF]; omega)
    have hM_le : M ≤ 2 ^ (cF * LF ^ kF) := by
      have hk_le : c * Ln ^ k ≤ cF * LF ^ kF :=
        calc c * Ln ^ k ≤ c * ((cl + 1) ^ k * LF ^ (k * kl)) := Nat.mul_le_mul_left c (hLn_pow k)
          _ ≤ c * ((cl + 1) ^ k * LF ^ kF) :=
              Nat.mul_le_mul_left c (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLF1 (by dsimp [kF]; nlinarith)))
          _ = (c * (cl + 1) ^ k) * LF ^ kF := by ring
          _ ≤ cF * LF ^ kF := Nat.mul_le_mul_right _ (by dsimp [cF]; omega)
      exact le_trans hMpow (Nat.pow_le_pow_right (by decide) hk_le)
    let rL := queryReduces_lifts_to_factored hm5 (F.hQ n) (F.hAns n) (rB.transPureSol rG)
    exact ⟨M, hM_le, ⟨⟨rL.toRed.mono hcost_le hcost_le, rL.queryObliv, rL.solObliv⟩⟩⟩
  exact ⟨hmain, hmain.toUnrestricted⟩

/-- **Main Query-Factored Lifting Equivalence (`indLifted_factored_iff_polylog`):**
For every `IndLiftedFamily` `F` and canonical black-box target `G`, `CommFactoredPolylogReduces F G`
holds **if and only if** `PolylogReduces F.orig G`, via `GPWQueryToCommLiftingTheorem.gpw_lifting_rel`. -/
theorem indLifted_factored_iff_polylog (F : IndLiftedFamily) (G : Nat → QueryTFNPProblem) :
    CommFactoredPolylogReduces F G ↔ PolylogReduces F.orig G := by
  constructor
  · intro ⟨c, k, hck⟩
    rcases F.hLog with ⟨cl, kl, hcl⟩
    refine ⟨c * (cl + 1) ^ k, k * kl, fun n => ?_⟩
    rcases hck n with ⟨M, hMpow, ⟨red⟩⟩
    obtain ⟨rBool⟩ := gpw_lift_indFactoredRed (F.hn n) (F.hM n) (F.hQ n) (F.hAns n) red
    have hb_le : c * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k ≤
        (c * (cl + 1) ^ k) * (Nat.log 2 (n + 2) + 1) ^ (k * kl) :=
      calc c * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k
          ≤ c * ((cl + 1) ^ k * (Nat.log 2 (n + 2) + 1) ^ (k * kl)) :=
            Nat.mul_le_mul_left c (nat_pow_polylog_le (hcl n).2.1)
        _ = (c * (cl + 1) ^ k) * (Nat.log 2 (n + 2) + 1) ^ (k * kl) := by ring
    exact ⟨M, le_trans hMpow (Nat.pow_le_pow_right (by decide) hb_le),
      ⟨((F.encFwd n).transPureSol (rBool.mono hb_le hb_le)).mono (by rw [Nat.one_mul]) (by rw [Nat.one_mul])⟩⟩
  · exact fun h => (IndLiftedFamily.ofPolylog h).1

/-- Factored `PPAD^{cc}` class over `IndLiftedFamily`. -/
def InPPADccFact (F : IndLiftedFamily) : Prop := CommFactoredPolylogReduces F endOfLineProblem
/-- Factored `PPADS^{cc}` class over `IndLiftedFamily`. -/
def InPPADSccFact (F : IndLiftedFamily) : Prop := CommFactoredPolylogReduces F sinkOfLineProblem
/-- Factored `PPA^{cc}` class over `IndLiftedFamily`. -/
def InPPAccFact (F : IndLiftedFamily) : Prop := CommFactoredPolylogReduces F lonelyProblem
/-- Factored `PPA_p^{cc}` class over `IndLiftedFamily`. -/
def InPPAPccFact (p : Nat) (hp : 2 ≤ p) (F : IndLiftedFamily) : Prop :=
  CommFactoredPolylogReduces F (fun m => modPCountProblem p m hp)
/-- Factored `PPP^{cc}` class over `IndLiftedFamily`. -/
def InPPPccFact (F : IndLiftedFamily) : Prop := CommFactoredPolylogReduces F pigeonProblem
/-- Factored `PLS^{cc}` class over `IndLiftedFamily`. -/
def InPLSccFact (F : IndLiftedFamily) : Prop := CommFactoredPolylogReduces F iterProblem
/-- Factored `PPAD^{cc} ∩ PLS^{cc}` class over `IndLiftedFamily`. -/
def InPPADCapPLSccFact (F : IndLiftedFamily) : Prop := InPPADccFact F ∧ InPLSccFact F

/-- Strict inclusion for `IndLiftedFamily` classes. -/
def FactClassStrictSubset (A B : IndLiftedFamily → Prop) : Prop :=
  (∀ F, A F → B F) ∧ ∃ F, B F ∧ ¬ A F

/-- Incomparability for `IndLiftedFamily` classes. -/
def FactClassIncomparable (A B : IndLiftedFamily → Prop) : Prop :=
  (∃ F, A F ∧ ¬ B F) ∧ (∃ G, B G ∧ ¬ A G)

/-- Non-inclusion for `IndLiftedFamily` classes. -/
def FactClassNotSubset (A B : IndLiftedFamily → Prop) : Prop :=
  ∃ F, A F ∧ ¬ B F

/-- Unconditional `InFPcc F.toComm` lower-bound bridge via `gpw_lift_fpcc_to_dt` (`gpw_lifting_rel`). -/
theorem indLifted_in_fpcc_implies_polylog {F : IndLiftedFamily} (hfp : InFPcc F.toComm)
    (G : Nat → QueryTFNPProblem) (hAns : Nonempty (G 0).Ans) : PolylogReduces F.orig G := by
  rcases hfp with ⟨cost, ⟨c, k, hck⟩, hsol⟩
  rcases F.hLog with ⟨cl, kl, hcl⟩
  refine ⟨c * (cl + 1) ^ k, k * kl, fun n => ?_⟩
  obtain ⟨π, hcost, hverify⟩ := hsol n
  obtain ⟨d, ⟨t, htd, htsol⟩, _, hlog5⟩ := gpw_lift_fpcc_to_dt (F.hn n) (F.hM n) (F.toBool n)
    (F.hQ n) (F.hAns n) ⟨π, hcost, hverify⟩
  have h40 := log2_pow5_ge_40 (F.hn n) (F.hM n)
  have h40d : 40 * d ≤ d * Nat.log 2 ((F.M n) ^ 5) := by
    rw [Nat.mul_comm 40 d]; exact Nat.mul_le_mul_left d h40
  have hLF_le : cost n ≤ (c * (cl + 1) ^ k) * (Nat.log 2 (n + 2) + 1) ^ (k * kl) :=
    calc cost n ≤ c * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k := hck n
      _ ≤ c * ((cl + 1) ^ k * (Nat.log 2 (n + 2) + 1) ^ (k * kl)) :=
          Nat.mul_le_mul_left c (nat_pow_polylog_le (hcl n).2.1)
      _ = (c * (cl + 1) ^ k) * (Nat.log 2 (n + 2) + 1) ^ (k * kl) := by ring
  have hd_le : d ≤ (c * (cl + 1) ^ k) * (Nat.log 2 (n + 2) + 1) ^ (k * kl) := by omega
  let rBool : QueryReduces d d (F.toBool n) (G 0) :=
    { queryMap _ := .leaf hAns.some
      solMap _ := liftBoolDT (F.hQ n) (F.hAns n) t
      queryDepth _ := by cases d <;> exact trivial
      solDepth _ := QueryTFNP.QueryDT.depthLe_mono (by omega)
        (liftBoolDT_depthLe (F.hQ n) (F.hAns n) t htd)
      sound x _ _ := by
        let z : Assignment (F.nVars n) := fun v => cast (F.hAns n) (x (cast (F.hQ n).symm v))
        have hx_eq : x = fun q => cast (F.hAns n).symm (z (cast (F.hQ n) q)) := by
          funext q; dsimp only [z]; simp
        rw [hx_eq, liftBoolDT_eval]; exact htsol z }
  exact ⟨0, Nat.zero_le _, ⟨((F.encFwd n).transPureSol rBool).mono
    (by rw [Nat.one_mul]; exact hd_le) (by rw [Nat.one_mul]; exact hd_le)⟩⟩

/-- Unconditional `¬ InFPcc F.toComm` whenever `PolylogReduces F.orig G → False` for some `G`
with `Nonempty (G 0).Ans`. -/
theorem indLifted_not_in_fpcc {F : IndLiftedFamily} {G : Nat → QueryTFNPProblem}
    (hAns : Nonempty (G 0).Ans) (hnot : ¬ PolylogReduces F.orig G) : ¬ InFPcc F.toComm :=
  fun hfp => hnot (indLifted_in_fpcc_implies_polylog hfp G hAns)

private theorem indLifted_log_of_poly_bounds (nVars : Nat → Nat) (C D : Nat)
    (hD : 1 ≤ D) (hn_pos : ∀ n, 1 ≤ nVars n) (hn_le : ∀ n, n ≤ nVars n)
    (hn_ub : ∀ n, nVars n ≤ C * (n + 2) ^ D) :
    let M := fun n => 256 * nVars n
    let inputBits := fun n => nVars n * (Nat.log 2 ((M n) ^ 5 + 2) + 1 + (M n) ^ 5)
    ∃ c k : Nat, ∀ n,
      Nat.log 2 (n + 2) + 1 ≤ c * (Nat.log 2 (inputBits n + 2) + 1) ^ k ∧
      Nat.log 2 (inputBits n + 2) + 1 ≤ c * (Nat.log 2 (n + 2) + 1) ^ k ∧
      Nat.log 2 ((M n) ^ 5) + 2 ≤ c * (Nat.log 2 (inputBits n + 2) + 1) ^ k := by
  intro M inputBits
  refine ⟨6 * D + 6 * C + 45, 1, fun n => ?_⟩
  let Ln := Nat.log 2 (n + 2) + 1; let LF := Nat.log 2 (inputBits n + 2) + 1
  have hLn1 : 1 ≤ Ln := Nat.le_add_left 1 _
  have hM5_pos : 1 ≤ (M n) ^ 5 := Nat.pow_pos (by dsimp [M]; have := hn_pos n; omega)
  have hM5_le_in : (M n) ^ 5 ≤ inputBits n := by
    have h1 : 1 * (M n) ^ 5 ≤ nVars n * (Nat.log 2 ((M n) ^ 5 + 2) + 1 + (M n) ^ 5) :=
      Nat.mul_le_mul (hn_pos n) (Nat.le_add_left _ _)
    simpa [inputBits] using h1
  have hn_le_in : n + 2 ≤ inputBits n + 2 := by
    have h1 : nVars n * 1 ≤ nVars n * (Nat.log 2 ((M n) ^ 5 + 2) + 1 + (M n) ^ 5) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : n ≤ inputBits n := le_trans (hn_le n) (by simpa [inputBits] using h1)
    omega
  have hLn_le_LF : Ln ≤ LF := Nat.add_le_add_right (Nat.log_mono_right hn_le_in) 1
  have hlogM5_le : Nat.log 2 ((M n) ^ 5) + 2 ≤ 2 * (Nat.log 2 (inputBits n + 2) + 1) := by
    have h1 : Nat.log 2 ((M n) ^ 5) ≤ Nat.log 2 (inputBits n + 2) :=
      Nat.log_mono_right (Nat.le_trans hM5_le_in (Nat.le_add_right _ 2))
    omega
  have hNV_pow : nVars n ≤ 2 ^ (D * Ln + C) := by
    have hn2 : n + 2 ≤ 2 ^ Ln := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2))
    calc nVars n ≤ C * (n + 2) ^ D := hn_ub n
      _ ≤ 2 ^ C * (2 ^ Ln) ^ D := Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hn2 D)
      _ = 2 ^ (D * Ln + C) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  have hM_pow : M n ≤ 2 ^ (D * Ln + C + 8) := by
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    calc M n = 256 * nVars n := rfl
      _ ≤ 2 ^ 8 * 2 ^ (D * Ln + C) := by rw [h256]; exact Nat.mul_le_mul_left _ hNV_pow
      _ = 2 ^ (D * Ln + C + 8) := by rw [← Nat.pow_add]; congr 1; omega
  let E := 5 * D * Ln + 5 * C + 40
  have hM5_pow : (M n) ^ 5 ≤ 2 ^ E :=
    calc (M n) ^ 5 ≤ (2 ^ (D * Ln + C + 8)) ^ 5 := Nat.pow_le_pow_left hM_pow 5
      _ = 2 ^ E := by rw [← Nat.pow_mul]; congr 1; dsimp [E]; ring
  have hsum_pow : Nat.log 2 ((M n) ^ 5 + 2) + 1 + (M n) ^ 5 ≤ 2 ^ (E + 2) := by
    have hE1 : 2 ≤ 2 ^ E :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp [E]; nlinarith))
    have h4 : 2 ^ (E + 2) = 4 * 2 ^ E := by
      rw [Nat.pow_add, show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
    have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr (by omega : (M n) ^ 5 + 2 < 2 ^ (E + 2))
    have hElt : E < 2 ^ E := Nat.lt_two_pow_self
    omega
  have hin_pow : inputBits n ≤ 2 ^ (6 * D * Ln + 6 * C + 42) :=
    calc inputBits n ≤ 2 ^ (D * Ln + C) * 2 ^ (E + 2) := Nat.mul_le_mul hNV_pow hsum_pow
      _ = 2 ^ (6 * D * Ln + 6 * C + 42) := by rw [← Nat.pow_add]; congr 1; dsimp [E]; ring
  have hlog_in : LF ≤ (6 * D + 6 * C + 45) * Ln := by
    have h42 : 4 ≤ 2 ^ (6 * D * Ln + 6 * C + 42) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have h44 : 2 ^ (6 * D * Ln + 6 * C + 44) = 4 * 2 ^ (6 * D * Ln + 6 * C + 42) := by
      rw [show 6 * D * Ln + 6 * C + 44 = (6 * D * Ln + 6 * C + 42) + 2 by omega, Nat.pow_add,
        show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
    have h1 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr
      (by omega : inputBits n + 2 < 2 ^ (6 * D * Ln + 6 * C + 44))
    have hmul : 6 * D * Ln + 6 * C + 45 ≤ (6 * D + 6 * C + 45) * Ln := by nlinarith
    dsimp only [LF]; omega
  dsimp only [Ln, LF] at hLn_le_LF hlog_in; simp only [Nat.pow_one]
  exact ⟨Nat.le_trans hLn_le_LF (Nat.le_mul_of_pos_left _ (by omega)), hlog_in,
    Nat.le_trans hlogM5_le (Nat.mul_le_mul_right _ (by omega))⟩

private noncomputable def indLiftedOfEncoding (orig : Nat → QueryTFNPProblem)
    (numQ bitsPerAns : Nat → Nat) (enc : ∀ n, BoolQueryEncoding (orig n) (numQ n) (bitsPerAns n))
    (C D cw kw : Nat) (hD : 1 ≤ D)
    (hn_pos : ∀ n, 1 ≤ numQ n * bitsPerAns n) (hn_le : ∀ n, n ≤ numQ n * bitsPerAns n)
    (hn_ub : ∀ n, numQ n * bitsPerAns n ≤ C * (n + 2) ^ D)
    (hw_ub : ∀ n, bitsPerAns n ≤ cw * (Nat.log 2 (n + 2) + 1) ^ kw) : IndLiftedFamily where
  orig := orig; nVars n := numQ n * bitsPerAns n; hn := hn_pos; M n := 256 * (numQ n * bitsPerAns n)
  hM _ := le_refl _; toBool n := (enc n).toBoolProb; hQ _ := rfl; hAns _ := rfl
  encFwd n := (enc n).orig_reduces_to_bool
  encBwd := ⟨cw, kw, fun n => ⟨((enc n).bool_reduces_to_orig).mono (hw_ub n) (Nat.zero_le _)⟩⟩
  inputBits n := (numQ n * bitsPerAns n) *
    (Nat.log 2 ((256 * (numQ n * bitsPerAns n)) ^ 5 + 2) + 1 + (256 * (numQ n * bitsPerAns n)) ^ 5)
  hLog := indLifted_log_of_poly_bounds _ C D hD hn_pos hn_le hn_ub

private theorem log2_self_add1_le (m : Nat) (hm : 2 ≤ m) : Nat.log 2 m + 1 ≤ m := by
  have hlt : Nat.log 2 m < m := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr Nat.lt_two_pow_self
  omega

private def optionFinEncode (r : Nat) (a : Option (Fin r)) : Fin (Nat.log 2 (r + 2) + 1) → Bool :=
  natToBits (Nat.log 2 (r + 2) + 1) (match a with | none => r | some v => v.val)

private def optionFinDecode (r : Nat) (b : Fin (Nat.log 2 (r + 2) + 1) → Bool) : Option (Fin r) :=
  let v := bitsToNat (Nat.log 2 (r + 2) + 1) b
  if hv : v < r then some ⟨v, hv⟩ else none

private theorem optionFinDecode_encode (r : Nat) (a : Option (Fin r)) :
    optionFinDecode r (optionFinEncode r a) = a := by
  have hbt : ∀ k < r + 1, bitsToNat (Nat.log 2 (r + 2) + 1) (natToBits _ k) = k := fun k hk =>
    bitsToNat_natToBits _ k (lt_of_lt_of_le (by omega)
      (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r + 2))))
  cases a with
  | none => simp [optionFinDecode, optionFinEncode, hbt r (Nat.lt_succ_self r)]
  | some v => simp [optionFinDecode, optionFinEncode, hbt v.val (Nat.lt_succ_of_lt v.isLt), v.isLt]

private def lineGraphBoolEncoding (n : Nat) (S : QueryTFNPProblem)
    (hQ : S.Q = (Bool × Fin (n + 1))) (hAns : S.Ans = (Option (Fin (n + 1)))) :
    BoolQueryEncoding S (2 * (n + 1)) (Nat.log 2 (n + 3) + 1) where
  qToFin q := let p := cast hQ q
    ⟨(if p.1 then n + 1 else 0) + p.2.val, by have := p.2.isLt; split_ifs <;> omega⟩
  finToQ i := cast hQ.symm (decide (n + 1 ≤ i.val), ⟨i.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
  q_left_inv q := by
    have hq : ∀ p : Bool × Fin (n + 1), (decide (n + 1 ≤ (if p.1 then n + 1 else 0) + p.2.val),
        ⟨((if p.1 then n + 1 else 0) + p.2.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩) = p := by
      rintro ⟨_ | _, v⟩
      · simp [Nat.mod_eq_of_lt v.isLt]; omega
      · simp [Nat.add_mod_left, Nat.mod_eq_of_lt v.isLt]
    dsimp only; rw [hq (cast hQ q), cast_cast, cast_eq]
  q_right_inv i := by
    simp only [cast_cast, cast_eq]; ext
    by_cases h : n + 1 ≤ i.val
    · have hmod : i.val % (n + 1) = i.val - (n + 1) := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      simp [h, hmod]
    · simp [h, Nat.mod_eq_of_lt (by omega : i.val < n + 1)]
  encodeAns a := optionFinEncode (n + 1) (cast hAns a)
  decodeAns b := cast hAns.symm (optionFinDecode (n + 1) b)
  decode_encode a := by rw [optionFinDecode_encode, cast_cast, cast_eq]

private def sodBoolEncoding (n : Nat) :
    BoolQueryEncoding (sodProblem n) (sodSide n * sodSide n * 2) (Nat.log 2 (sodSide n + 1) + 1) where
  qToFin q := ⟨(q.1.val * sodSide n + q.2.1.val) * 2 + (if q.2.2 then 1 else 0), by
    have h1 := q.1.isLt; have h2 := q.2.1.isLt; split_ifs <;> nlinarith⟩
  finToQ i :=
    let hS : 0 < sodSide n := lt_of_lt_of_le (by omega) (sodSide_ge n)
    (⟨(i.val / 2) / sodSide n, Nat.div_lt_of_lt_mul (by omega : i.val / 2 < sodSide n * sodSide n)⟩,
     ⟨(i.val / 2) % sodSide n, Nat.mod_lt _ hS⟩, decide (i.val % 2 = 1))
  q_left_inv q := by
    rcases q with ⟨r, c, b⟩; dsimp only [sodProblem, sodQ]
    have hS : 0 < sodSide n := lt_of_lt_of_le (by omega) (sodSide_ge n)
    have hq2 : ((r.val * sodSide n + c.val) * 2 + (if b then 1 else 0)) / 2 =
        r.val * sodSide n + c.val := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    have hb2 : decide (((r.val * sodSide n + c.val) * 2 + (if b then 1 else 0)) % 2 = 1) = b := by
      cases b <;> simp [Nat.add_mod]
    have hdiv : (r.val * sodSide n + c.val) / sodSide n = r.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
    have hmod : (r.val * sodSide n + c.val) % sodSide n = c.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) ?_)
    · dsimp only; rw [hq2, hdiv]
    · dsimp only; rw [hq2, hmod]
    · dsimp only; exact hb2
  q_right_inv i := by
    have hdm : ((i.val / 2) / sodSide n) * sodSide n + (i.val / 2) % sodSide n = i.val / 2 := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    apply Fin.ext; dsimp only; rw [hdm]
    by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega
  encodeAns a := natToBits (Nat.log 2 (sodSide n + 1) + 1) a.val
  decodeAns b :=
    let hS : 0 < sodSide n := lt_of_lt_of_le (by omega) (sodSide_ge n)
    let v := bitsToNat (Nat.log 2 (sodSide n + 1) + 1) b
    if hv : v < sodSide n then ⟨v, hv⟩ else ⟨0, hS⟩
  decode_encode a := by
    have hbt := bitsToNat_natToBits (Nat.log 2 (sodSide n + 1) + 1) a.val (lt_of_lt_of_le
      (Nat.lt_succ_of_lt a.isLt) (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (sodSide n + 1))))
    exact Fin.ext (by simp only [hbt, a.isLt, ↓reduceDIte])

private theorem log2_add_ub {n k : Nat} (hk : k ≤ 2 * n + 1) :
    Nat.log 2 (k + 2) + 1 ≤ 2 * (Nat.log 2 (n + 2) + 1) := by
  have h1 : k + 2 < 2 ^ (Nat.log 2 (n + 2) + 2) := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
    rw [Nat.pow_succ]; omega
  have h2 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr h1; omega

private noncomputable def lineGraphIndLifted (S : Nat → QueryTFNPProblem)
    (hQ : ∀ n, (S n).Q = (Bool × Fin (n + 1))) (hAns : ∀ n, (S n).Ans = (Option (Fin (n + 1)))) :
    IndLiftedFamily :=
  indLiftedOfEncoding S (fun n => 2 * (n + 1)) (fun n => Nat.log 2 (n + 3) + 1)
    (fun n => lineGraphBoolEncoding n (S n) (hQ n) (hAns n)) 4 2 2 1 (by decide)
    (fun n => by have := Nat.le_add_left 1 (Nat.log 2 (n + 3)); nlinarith)
    (fun n => by have := Nat.le_add_left 1 (Nat.log 2 (n + 3)); nlinarith)
    (fun n => by have hw := log2_self_add1_le (n + 3) (by omega); nlinarith)
    (fun n => by simp only [Nat.pow_one]; exact log2_add_ub (by omega))

/-- Canonical `Ind_{M^5}`-lifted `EndOfLine` family (`PPAD^{cc}`). -/
noncomputable def endOfLineLifted : IndLiftedFamily := lineGraphIndLifted endOfLineProblem (fun _ => rfl) (fun _ => rfl)
/-- Canonical `Ind_{M^5}`-lifted `SinkOfLine` family (`PPADS^{cc}`). -/
noncomputable def sinkOfLineLifted : IndLiftedFamily :=
  lineGraphIndLifted sinkOfLineProblem (fun _ => rfl) (fun _ => rfl)
/-- Canonical `Ind_{M^5}`-lifted `Lonely` family (`PPA^{cc}`). -/
noncomputable def lonelyLifted : IndLiftedFamily :=
  indLiftedOfEncoding lonelyProblem (fun n => 2 * n + 1) (fun n => Nat.log 2 (2 * n + 2) + 1)
    (fun n => finAnsBoolEncoding (Nat.succ_pos _) (lonelyProblem n) rfl rfl) 4 2 2 1 (by decide)
    (fun n => by have := Nat.le_add_left 1 (Nat.log 2 (2 * n + 2)); nlinarith)
    (fun n => by have := Nat.le_add_left 1 (Nat.log 2 (2 * n + 2)); nlinarith)
    (fun n => by have hw := log2_self_add1_le (2 * n + 2) (by omega); nlinarith)
    (fun n => by simp only [Nat.pow_one]; exact log2_add_ub (by omega))

/-- Canonical `Ind_{M^5}`-lifted `Pigeon (n + 1)` family (`PPP^{cc}`). -/
noncomputable def pigeonLifted : IndLiftedFamily :=
  indLiftedOfEncoding (fun n => pigeonProblem (n + 1)) (fun n => n + 2) (fun n => Nat.log 2 (n + 2) + 1)
    (fun n => finAnsBoolEncoding (Nat.succ_pos n) (pigeonProblem (n + 1)) rfl rfl) 1 2 1 1 (by decide)
    (fun n => by have := Nat.le_add_left 1 (Nat.log 2 (n + 2)); nlinarith)
    (fun n => by have := Nat.le_add_left 1 (Nat.log 2 (n + 2)); nlinarith)
    (fun n => by have hw := log2_self_add1_le (n + 2) (by omega); nlinarith)
    (fun _ => by simp only [Nat.pow_one, Nat.one_mul, le_refl])

private theorem sodSide_ub (n : Nat) :
    sodSide n ≤ 256 * (n + 2) ^ 2 ∧ Nat.log 2 (sodSide n + 1) + 1 ≤ 2 * (Nat.log 2 (n + 2) + 1) + 10 := by
  have hsub : sodSub n ≤ 16 * (n + 2) := by dsimp [sodSub]; omega
  have hS : sodSide n ≤ 256 * (n + 2) ^ 2 := by dsimp [sodSide]; nlinarith [hsub]
  have hS1 : sodSide n + 1 < 2 ^ (2 * (Nat.log 2 (n + 2) + 1) + 10) := by
    have hln := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2)
    have hsq : (n + 2) ^ 2 ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← Nat.pow_mul, mul_comm _ 2] at hsq
    have hpow1 : 1 ≤ 2 ^ (2 * (Nat.log 2 (n + 2) + 1)) := Nat.one_le_two_pow
    have h210 : 2 ^ (2 * (Nat.log 2 (n + 2) + 1) + 10) = 1024 * 2 ^ (2 * (Nat.log 2 (n + 2) + 1)) := by
      rw [Nat.pow_add, show (2 ^ 10 : Nat) = 1024 by decide, Nat.mul_comm]
    omega
  have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hS1; exact ⟨hS, by omega⟩

/-- Canonical `Ind_{M^5}`-lifted split-activity `SoD` family (`PLS^{cc} \ PPP^{cc}`). -/
noncomputable def sodLifted : IndLiftedFamily :=
  indLiftedOfEncoding sodProblem (fun n => sodSide n * sodSide n * 2)
    (fun n => Nat.log 2 (sodSide n + 1) + 1) sodBoolEncoding 1572864 5 12 1 (by decide)
    (fun n => by have := sodSide_ge n; have := Nat.le_add_left 1 (Nat.log 2 (sodSide n + 1)); nlinarith)
    (fun n => by have hSn : n ≤ sodSide n := by dsimp [sodSide, sodSub]; nlinarith
                 have hS := sodSide_ge n; have := Nat.le_add_left 1 (Nat.log 2 (sodSide n + 1)); nlinarith)
    (fun n => by
      obtain ⟨hS, hw0⟩ := sodSide_ub n
      have hw : Nat.log 2 (sodSide n + 1) + 1 ≤ 12 * (n + 2) := by
        have := log2_self_add1_le (n + 2) (by omega); omega
      have hp5 := Nat.mul_le_mul (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hS hS)) hw
      exact le_trans hp5 (le_of_eq (by ring : (256 * (n + 2) ^ 2 * (256 * (n + 2) ^ 2) * 2) * (12 * (n + 2)) = _)))
    (fun n => by have h1 := Nat.le_add_left 1 (Nat.log 2 (n + 2)); have := (sodSide_ub n).2; simp; nlinarith)

/-- Canonical `Ind_{M^5}`-lifted pyramid CNF family (`PLS^{cc} \ PPA^{cc}`). -/
noncomputable def pyrLifted : IndLiftedFamily :=
  indLiftedOfEncoding pyrSearchProblem (fun n => (n + 1) * (n + 1)) (fun _ => 1)
    (fun n => idBoolEncoding (pyrSearchProblem n) rfl rfl) 1 2 1 0 (by decide)
    (fun _ => by nlinarith) (fun _ => by nlinarith)
    (fun _ => by simp only [Nat.mul_one, Nat.one_mul]; nlinarith) (fun _ => by simp)

private theorem tseitin_numE_bounds (n : Nat) :
    n + 1 ≤ (tseitinGrid n).numE ∧ (tseitinGrid n).numE ≤ 4 * (n + 2) ^ 4 := by
  have hnum : (tseitinGrid n).numE = 4 * ((n + 2) * ((n + 2) * ((n + 2) * (n + 1)))) := rfl
  have h8 : 1 ≤ 4 * ((n + 2) * ((n + 2) * (n + 2))) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  have hlo : n + 1 ≤ (tseitinGrid n).numE :=
    Nat.le_trans (Nat.le_mul_of_pos_left (n + 1) h8) (le_of_eq (by rw [hnum]; ring))
  have hm := Nat.mul_le_mul_left (n + 2)
    (Nat.mul_le_mul_left (n + 2) (Nat.mul_le_mul_left (n + 2) (by omega : n + 1 ≤ n + 2)))
  exact ⟨hlo, by rw [hnum]; exact Nat.le_trans (Nat.mul_le_mul_left 4 hm) (le_of_eq (by ring))⟩

/-- Canonical `Ind_{M^5}`-lifted mod-`q` 4D grid Tseitin family (`PPA_q^{cc} \ PPA_p^{cc}`). -/
noncomputable def gridTseitinModQLifted (q : Nat) (hq : 2 ≤ q) : IndLiftedFamily :=
  indLiftedOfEncoding (fun n => gridTseitinModQProblem q n hq)
    (fun n => (tseitinGrid n).numE) (fun _ => Nat.log 2 (q + 1) + 1)
    (fun n => finAnsBoolEncoding (by omega : 0 < q) (gridTseitinModQProblem q n hq) rfl rfl)
    (4 * (q + 2)) 4 (Nat.log 2 (q + 1) + 1) 1 (by decide)
    (fun n => Nat.mul_pos (lt_of_lt_of_le (Nat.succ_pos _) (tseitin_numE_bounds n).1) (Nat.le_add_left 1 _))
    (fun n => le_trans (by omega)
      (Nat.le_trans (tseitin_numE_bounds n).1 (Nat.le_mul_of_pos_right _ (Nat.le_add_left 1 _))))
    (fun n => by
      have hw : Nat.log 2 (q + 1) + 1 ≤ q + 2 := by have := log2_self_add1_le (q + 1) (by omega); omega
      calc (tseitinGrid n).numE * (Nat.log 2 (q + 1) + 1)
          ≤ (4 * (n + 2) ^ 4) * (q + 2) := Nat.mul_le_mul (tseitin_numE_bounds n).2 hw
        _ = 4 * (q + 2) * (n + 2) ^ 4 := by ring)
    (fun _ => by simp only [Nat.pow_one]; exact Nat.le_mul_of_pos_right _ (Nat.le_add_left 1 _))

/-- Exact equivalence for shifted `Pigeon (n + 1)` vs `pigeonProblem` whenever `G M₀` has an
inhabited answer type (`M₀ = 0` for `PPAD`/`PPADS`/`PPA`/`PPA_p`/`PLS`, `M₀ = 1` for `PPP`). -/
theorem pigeon_shift_polylog_iff {G : Nat → QueryTFNPProblem} {M₀ : Nat} (hG : Nonempty (G M₀).Ans) :
    PolylogReduces (fun n => pigeonProblem (n + 1)) G ↔ PolylogReduces pigeonProblem G := by
  constructor
  · intro ⟨c, k, hck⟩
    refine ⟨c + M₀ + 1, k, fun n => ?_⟩
    cases n with
    | zero =>
      let d := (c + M₀ + 1) * (Nat.log 2 (0 + 2) + 1) ^ k
      have hk1 : 1 ≤ (Nat.log 2 (0 + 2) + 1) ^ k := Nat.one_le_pow k _ (Nat.le_add_left 1 _)
      have hd1 : 1 ≤ d := Nat.mul_pos (by omega) hk1
      have hMd : M₀ ≤ d := by dsimp only [d]; nlinarith
      have hM : M₀ ≤ 2 ^ d := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) hMd)
      exact ⟨M₀, hM, ⟨{
        queryMap _ := .leaf hG.some, solMap _ := .branch (0 : Fin 1) fun a => False.elim (Fin.elim0 a)
        queryDepth _ := by unfold QueryTFNP.QueryDT.DepthLe; trivial
        solDepth _ := QueryTFNP.QueryDT.depthLe_mono hd1 (fun a => False.elim (Fin.elim0 a))
        sound f _ _ := False.elim (Fin.elim0 (f (0 : Fin 1))) }⟩⟩
    | succ m =>
      rcases hck m with ⟨M, hM, ⟨r⟩⟩
      have hpow : c * (Nat.log 2 (m + 2) + 1) ^ k ≤ (c + M₀ + 1) * (Nat.log 2 ((m + 1) + 2) + 1) ^ k :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) k)
      exact ⟨M, le_trans hM (Nat.pow_le_pow_right (by decide) hpow), ⟨r.mono hpow hpow⟩⟩
  · intro ⟨c, k, hck⟩
    refine ⟨c * 2 ^ k, k, fun n => ?_⟩
    rcases hck (n + 1) with ⟨M, hM, ⟨r⟩⟩
    have hlog : Nat.log 2 (n + 3) + 1 ≤ 2 * (Nat.log 2 (n + 2) + 1) := by
      have h1 : n + 3 < 2 ^ (Nat.log 2 (n + 2) + 2) := by
        have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 2); rw [Nat.pow_succ]; omega
      have h2 := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr h1; omega
    have hpow : c * (Nat.log 2 (n + 3) + 1) ^ k ≤ (c * 2 ^ k) * (Nat.log 2 (n + 2) + 1) ^ k := by
      have hp := Nat.pow_le_pow_left hlog k; rw [Nat.mul_pow] at hp
      calc c * (Nat.log 2 (n + 3) + 1) ^ k ≤ c * (2 ^ k * (Nat.log 2 (n + 2) + 1) ^ k) := Nat.mul_le_mul_left c hp
        _ = (c * 2 ^ k) * (Nat.log 2 (n + 2) + 1) ^ k := by ring
    exact ⟨M, le_trans hM (Nat.pow_le_pow_right (by decide) hpow), ⟨r.mono hpow hpow⟩⟩

private theorem pigeonLifted_fact_iff {G : Nat → QueryTFNPProblem} {M₀ : Nat}
    (hG : Nonempty (G M₀).Ans) :
    CommFactoredPolylogReduces pigeonLifted G ↔ PolylogReduces pigeonProblem G :=
  (indLifted_factored_iff_polylog pigeonLifted G).trans (pigeon_shift_polylog_iff hG)

/-- **Master `TFNP^{cc}` & `GPW` Pentagram Lifting Theorem (`lifted_tfnp_pentagram`):**
Combines all unconditional unrestricted communication results (`In*cc` inclusions for lifted
`BCEIP` witnesses, `¬ InFPcc` lower bounds via `gpw_lift_fpcc_to_dt`, and unrestricted
`liftedPHPCommFamily ∉ InPLScc`) with exact `GPWQueryToCommLiftingTheorem.gpw_lifting_rel`
query-factored pentagram separations lifted from `BCEIPBlackBoxTFNPSeparations`. -/
theorem lifted_tfnp_pentagram :
    (¬ InPLScc liftedPHPCommFamily) ∧
    (InPPADcc endOfLineLifted.toComm ∧ ¬ InFPcc endOfLineLifted.toComm) ∧
    (InPPADScc sinkOfLineLifted.toComm ∧ ¬ InFPcc sinkOfLineLifted.toComm) ∧
    (InPPAcc lonelyLifted.toComm ∧ ¬ InFPcc lonelyLifted.toComm) ∧
    (InPPPcc pigeonLifted.toComm ∧ ¬ InFPcc pigeonLifted.toComm) ∧
    (InPLScc sodLifted.toComm ∧ ¬ InFPcc sodLifted.toComm) ∧
    (InPLScc pyrLifted.toComm ∧ ¬ InFPcc pyrLifted.toComm) ∧
    (∀ {q : Nat} (hq : Nat.Prime q),
      InPPAPcc q hq.two_le (gridTseitinModQLifted q hq.two_le).toComm ∧
      ¬ InFPcc (gridTseitinModQLifted q hq.two_le).toComm) ∧
    (FactClassStrictSubset InPPADccFact InPPADSccFact ∧
     FactClassStrictSubset InPPADSccFact InPPPccFact ∧
     FactClassStrictSubset InPPADccFact InPPAccFact ∧
     (∀ F, InPPAccFact F ↔ InPPAPccFact 2 (by decide) F)) ∧
    (FactClassIncomparable InPPAccFact InPPPccFact ∧
     FactClassNotSubset InPPAccFact InPPADSccFact ∧
     (∀ {p : Nat} (hp : Nat.Prime p), FactClassNotSubset InPPPccFact (InPPAPccFact p hp.two_le))) ∧
    ((∀ {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
        FactClassIncomparable (InPPAPccFact p hp.two_le) (InPPAPccFact q hq.two_le)) ∧
     (∀ {p : Nat} (hp : Nat.Prime p), p ≠ 2 →
        FactClassIncomparable InPPAccFact (InPPAPccFact p hp.two_le))) ∧
    (FactClassIncomparable InPLSccFact InPPADccFact ∧
     FactClassIncomparable InPLSccFact InPPADSccFact ∧
     FactClassIncomparable InPLSccFact InPPAccFact ∧
     FactClassIncomparable InPLSccFact InPPPccFact ∧
     (∀ {p : Nat} (hp : Nat.Prime p), FactClassNotSubset InPLSccFact (InPPAPccFact p hp.two_le)) ∧
     FactClassStrictSubset InPPADCapPLSccFact InPPADccFact ∧
     FactClassStrictSubset InPPADCapPLSccFact InPLSccFact) := by
  have heol : InPPADccFact endOfLineLifted := (indLifted_factored_iff_polylog _ _).mpr endOfLine_in_ppad
  have hsol : InPPADSccFact sinkOfLineLifted := (indLifted_factored_iff_polylog _ _).mpr sinkOfLine_in_ppads
  have hlon : InPPAccFact lonelyLifted := (indLifted_factored_iff_polylog _ _).mpr lonely_in_ppa
  have hpig : InPPPccFact pigeonLifted := (pigeonLifted_fact_iff (M₀ := 1) ⟨(0 : Fin 1)⟩).mpr pigeon_in_ppp
  have hsod : InPLSccFact sodLifted := (indLifted_factored_iff_polylog _ _).mpr sod_in_pls
  have hpyr : InPLSccFact pyrLifted := (indLifted_factored_iff_polylog _ _).mpr pyr_in_pls
  refine ⟨liftedPHP_notin_plscc,
    ⟨heol.toUnrestricted, indLifted_not_in_fpcc (G := iterProblem) ⟨(0 : Fin 1)⟩ endOfLine_not_in_pls⟩,
    ⟨hsol.toUnrestricted, indLifted_not_in_fpcc (G := endOfLineProblem) ⟨none⟩ sinkOfLine_not_in_ppad⟩,
    ⟨hlon.toUnrestricted, indLifted_not_in_fpcc (G := endOfLineProblem) ⟨none⟩ lonely_not_in_ppad⟩,
    ⟨hpig.toUnrestricted, fun hfp => pigeon_not_in_ppad
      ((pigeon_shift_polylog_iff (G := endOfLineProblem) (M₀ := 0) ⟨none⟩).mp
        (indLifted_in_fpcc_implies_polylog hfp endOfLineProblem ⟨none⟩))⟩,
    ⟨hsod.toUnrestricted, indLifted_not_in_fpcc (G := endOfLineProblem) ⟨none⟩ sod_not_in_ppad⟩,
    ⟨hpyr.toUnrestricted, indLifted_not_in_fpcc (G := lonelyProblem) ⟨(0 : Fin 1)⟩ pyr_not_in_ppa⟩,
    fun {q} hq => ⟨((indLifted_factored_iff_polylog (gridTseitinModQLifted q hq.two_le) _).mpr
      (gridTseitinModQ_in_ppap hq.two_le)).toUnrestricted,
      by by_cases h2 : q = 2
         · exact indLifted_not_in_fpcc (G := fun m => modPCountProblem 3 m (by decide))
             ⟨fun _ => (0 : Fin 1)⟩ (gridTseitinModQ_not_in_ppap (by decide) hq (by omega))
         · exact indLifted_not_in_fpcc (G := fun m => modPCountProblem 2 m (by decide))
             ⟨fun _ => (0 : Fin 1)⟩ (gridTseitinModQ_not_in_ppap (by decide) hq (Ne.symm h2))⟩,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun F h => (indLifted_factored_iff_polylog F _).mpr
        (ppad_subset_ppads ((indLifted_factored_iff_polylog F _).mp h)),
      sinkOfLineLifted, hsol, fun h => sinkOfLine_not_in_ppad ((indLifted_factored_iff_polylog _ _).mp h)⟩,
     ⟨fun F h => (indLifted_factored_iff_polylog F _).mpr
        (ppads_subset_ppp ((indLifted_factored_iff_polylog F _).mp h)),
      pigeonLifted, hpig, fun h => pigeon_not_in_ppads ((pigeonLifted_fact_iff (M₀ := 0) ⟨none⟩).mp h)⟩,
     ⟨fun F h => (indLifted_factored_iff_polylog F _).mpr
        (ppad_subset_ppa ((indLifted_factored_iff_polylog F _).mp h)),
      lonelyLifted, hlon, fun h => lonely_not_in_ppad ((indLifted_factored_iff_polylog _ _).mp h)⟩,
     fun F => ⟨fun h => (indLifted_factored_iff_polylog F _).mpr
         (ppa_subset_ppa2 ((indLifted_factored_iff_polylog F _).mp h)),
       fun h => (indLifted_factored_iff_polylog F _).mpr
         (ppa2_subset_ppa ((indLifted_factored_iff_polylog F _).mp h))⟩⟩
  · refine ⟨⟨⟨lonelyLifted, hlon, fun h => lonely_not_in_ppp ((indLifted_factored_iff_polylog _ _).mp h)⟩,
      ⟨pigeonLifted, hpig, fun h => pigeon_not_in_ppa ((pigeonLifted_fact_iff (M₀ := 0) ⟨(0 : Fin 1)⟩).mp h)⟩⟩,
     ⟨lonelyLifted, hlon, fun h => lonely_not_in_ppads ((indLifted_factored_iff_polylog _ _).mp h)⟩,
     fun {p} hp => ⟨pigeonLifted, hpig, fun h =>
       pigeon_not_in_ppap hp ((pigeonLifted_fact_iff (M₀ := 0) ⟨fun _ => (0 : Fin 1)⟩).mp h)⟩⟩
  · refine ⟨fun {p q} hp hq hne => ⟨⟨gridTseitinModQLifted p hp.two_le,
        (indLifted_factored_iff_polylog _ _).mpr (gridTseitinModQ_in_ppap hp.two_le),
        fun h => gridTseitinModQ_not_in_ppap hq hp hne.symm ((indLifted_factored_iff_polylog _ _).mp h)⟩,
      ⟨gridTseitinModQLifted q hq.two_le,
        (indLifted_factored_iff_polylog _ _).mpr (gridTseitinModQ_in_ppap hq.two_le),
        fun h => gridTseitinModQ_not_in_ppap hp hq hne ((indLifted_factored_iff_polylog _ _).mp h)⟩⟩,
     fun {p} hp hne => ⟨⟨gridTseitinModQLifted 2 (by decide),
         (indLifted_factored_iff_polylog _ _).mpr (ppa2_subset_ppa (gridTseitinModQ_in_ppap (by decide))),
         fun h => gridTseitinModQ_not_in_ppap hp Nat.prime_two hne ((indLifted_factored_iff_polylog _ _).mp h)⟩,
       ⟨gridTseitinModQLifted p hp.two_le,
         (indLifted_factored_iff_polylog _ _).mpr (gridTseitinModQ_in_ppap hp.two_le),
         fun h => gridTseitinModQ_not_in_ppap Nat.prime_two hp hne.symm
           (ppa_subset_ppa2 ((indLifted_factored_iff_polylog _ _).mp h))⟩⟩⟩
  · refine ⟨⟨⟨sodLifted, hsod, fun h => sod_not_in_ppad ((indLifted_factored_iff_polylog _ _).mp h)⟩,
      ⟨endOfLineLifted, heol, fun h => endOfLine_not_in_pls ((indLifted_factored_iff_polylog _ _).mp h)⟩⟩,
     ⟨⟨sodLifted, hsod, fun h => sod_not_in_ppads ((indLifted_factored_iff_polylog _ _).mp h)⟩,
      ⟨sinkOfLineLifted, hsol, fun h => sinkOfLine_not_in_pls ((indLifted_factored_iff_polylog _ _).mp h)⟩⟩,
     ⟨⟨pyrLifted, hpyr, fun h => pyr_not_in_ppa ((indLifted_factored_iff_polylog _ _).mp h)⟩,
      ⟨lonelyLifted, hlon, fun h => lonely_not_in_pls ((indLifted_factored_iff_polylog _ _).mp h)⟩⟩,
     ⟨⟨sodLifted, hsod, fun h => sod_not_in_ppp ((indLifted_factored_iff_polylog _ _).mp h)⟩,
      ⟨pigeonLifted, hpig, fun h => pigeon_not_in_pls ((pigeonLifted_fact_iff (M₀ := 0) ⟨(0 : Fin 1)⟩).mp h)⟩⟩,
     fun {p} hp => ⟨pyrLifted, hpyr, fun h => pyr_not_in_ppap hp ((indLifted_factored_iff_polylog _ _).mp h)⟩,
     ⟨fun _ h => h.1, endOfLineLifted, heol,
       fun h => endOfLine_not_in_pls ((indLifted_factored_iff_polylog _ _).mp h.2)⟩,
     ⟨fun _ h => h.2, sodLifted, hsod,
       fun h => sod_not_in_ppad ((indLifted_factored_iff_polylog _ _).mp h.1)⟩⟩

end PNP.TFNPCommClassesAndLiftingCore
