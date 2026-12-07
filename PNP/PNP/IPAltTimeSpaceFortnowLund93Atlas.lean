/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FL93SharpnessAndWitnessTheorem
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import Mathlib.Data.Fintype.Sigma

/-!
# Fortnow–Lund (1993) Unified Atlas: Interactive Proofs and Alternating Time–Space Complexity

This module assembles the unified Atlas for Lance Fortnow and Carsten Lund,
*Interactive proof systems and alternating time–space complexity*,
*Theoretical Computer Science* 113(1):55–73, 1993 (`doi:10.1016/0304-3975(93)90210-k`),
uniting the `ATISP(T, S) ⊆ IP(poly(T), O(S + log T))` theorem, the `NC ⊆ IP(polylog, O(log n))`
corollary, the optimal-prover `IP(T, S)` upper bound and alternating simulation, three sharpness
contrasts, five kernel-checked `decide` witnesses, and five bridges to live public `PNP` modules.

## Five Live Public `PNP` Bridges

1. **`PNP.CKSAPTimeEqPSPACETheorem` (`fl93_bridge_cks_aptime_pspace_alogspace`):**
   - Compiles every `BinaryAltMachine m D` directly into a `PNP.CKSAlternatingTMCore.ATM (Cfg m D)`
     with exact depth-`t` evaluation identity (`toCKSATM_eval_eq_val`), uniting Fortnow–Lund's
     `ATISP(T, S) ⊆ IP(poly(T), O(S + log T))` and `ipSimATM` with CKS's `APTIME = PSPACE` and
     `ALOGSPACE = P` simulations.

2. **`PNP.SelfReduciblePSPACE` (`fl93_bridge_self_reducible_tqbf`):**
   - Compiles every prenex quantified Boolean formula `⟨qs, f⟩` (`PNP.SelfReduciblePSPACE.evalQBF`)
     into a concrete `BinaryAltMachine` (`qbfFL93Machine qs f`) with exact evaluation agreement
     (`qbfFL93Machine_val_eq_evalQBF`), yielding a concrete Fortnow–Lund `ZMod p` random-line
     public-coin interactive proof with completeness `1` and soundness `≤ 1 / 3` for every `QBF`
     instance (linked directly to `qbfATM_eval`).

3. **`PNP.MerlinArthurProofSystemsAndCollapse` (`fl93_bridge_merlin_arthur_am`):**
   - Embeds every polynomially bounded Arthur–Merlin proof system (`InBM_AM L`) into a concrete
     `2`-round `StreamingPublicCoinVerifier` (`amToStreamingVerifier`) whose exact optimal-prover
     acceptance probability `optAccProb` satisfies `≥ 2 / 3` on `L x = true` and `≤ 1 / 3` on
     `L x = false`, placing `InBM_AM` inside `IPTimeSpace` alongside the Boppana–Håstad–Zachos
     collapse `pBounded_maProofSystem_implies_ph_collapse_sigma2`.

4. **`PNP.FiniteAutomata` (`fl93_bridge_finite_automata_regular`):**
   - Compiles any finite `DFA Bool Q` (in particular `PNP.FiniteAutomata.compile words` and
     `PNP.FiniteAutomata.diagonalDFA run p`) into a concrete step-by-step `BinaryAltMachine`
     running in depth `|x|` with `O(1)` DFA state bits plus `O(log |x|)` input-head bits, placing
     regular languages inside `PerfectCompletenessIPTimeSpace (poly n) (O(log n))`.

5. **`PNP.GrandBarrierSynthesis` (`fl93_bridge_grand_barrier_synthesis`):**
   - Unites Fortnow–Lund (1993) with the choice-free active-variable SAT equivalence and Shannon
     non-uniform circuit lower bound from `unconditional_constructive_separations_choice_free` and
     the four-barrier synthesis `four_barrier_and_escape_route_synthesis` (isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the
     unified atlas theorem).
-/

set_option autoImplicit false

namespace PNP.IPAltTimeSpaceFortnowLund93Atlas

open scoped BigOperators
open Finset
open PNP.FL93PublicCoinIPAndAltSpaceCore
open PNP.FL93ATISPToIPAndUpperBoundCore
open PNP.FL93SharpnessAndWitnessTheorem

/-! ## Bridge 1: `PNP.CKSAPTimeEqPSPACETheorem` (`AP = PSPACE` & `ASPACE(log n) = P`) -/

/-- Converts an `AltMode` into the corresponding `PNP.CKSAlternatingTMCore.Mode`. -/
def altModeToCKS : AltMode → PNP.CKSAlternatingTMCore.Mode
  | .exist => .exist
  | .univ => .univ
  | .acc => .acc
  | .rej => .rej

/-- Compiles any `BinaryAltMachine m D` into a `PNP.CKSAlternatingTMCore.ATM (Cfg m D)`. -/
def toCKSATM {m D : ℕ} (M : BinaryAltMachine m D) :
    PNP.CKSAlternatingTMCore.ATM (Cfg m D) where
  mode c := altModeToCKS (M.mode c)
  next c := [M.leftSucc c, M.rightSucc c]

/-- Exact depth-`t` semantic agreement between `BinaryAltMachine.val` and `CKS.ATM.eval`. -/
theorem toCKSATM_eval_eq_val {m D : ℕ} (M : BinaryAltMachine m D) :
    ∀ (t : ℕ) (c : Cfg m D), (toCKSATM M).eval t c = M.val t c
  | 0, c => by
    cases hm : M.mode c <;>
      simp [PNP.CKSAlternatingTMCore.ATM.eval, BinaryAltMachine.val, toCKSATM, altModeToCKS, hm]
  | t + 1, c => by
    have hmode : (toCKSATM M).mode c = altModeToCKS (M.mode c) := rfl
    have hnext : (toCKSATM M).next c = [M.leftSucc c, M.rightSucc c] := rfl
    simp only [PNP.CKSAlternatingTMCore.ATM.eval, BinaryAltMachine.val, hmode, hnext]
    cases M.mode c <;> simp [altModeToCKS, toCKSATM_eval_eq_val M t]

/-- **Bridge 1 (`fl93_bridge_cks_aptime_pspace_alogspace`):**
Unites Fortnow–Lund's `BinaryAltMachine` / `ATISP(T, S) ⊆ IP(poly(T), O(S + log T))` and `ipSimATM`
alternating simulation with Chandra–Kozen–Stockmeyer's `APTIME = PSPACE` and `ALOGSPACE = P`
simulations from `PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem fl93_bridge_cks_aptime_pspace_alogspace :
    (∀ {m D : ℕ} (M : BinaryAltMachine m D) (t : ℕ) (c : Cfg m D),
      (toCKSATM M).eval t c = M.val t c) ∧
    (∀ {T S : ℕ → ℕ} {L : List Bool → Bool} {a : ℕ},
      (∀ n, S n ≤ (T n + 2) ^ a) → ATISP T S L →
        ∃ C_t e_t C_s : ℕ,
          PerfectCompletenessIPTimeSpace
            (fun n => C_t * (T n + 2) ^ e_t)
            (fun n => C_s * (S n + Nat.log 2 (T n + 2) + 1)) L) ∧
    (∀ {L : List Bool → Bool}, P_ATISP L →
      ∃ C_t e_t C_s : ℕ,
        PerfectCompletenessIPTimeSpace
          (fun n => C_t * (n + 2) ^ e_t)
          (fun n => C_s * (Nat.log 2 (n + 2) + 1)) L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
            (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
              d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.ALOGSPACE L →
      ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (c b : ℕ), ∀ x : List Bool,
        (L x = true ↔ M.init ∈ PNP.CKSAlternatingTimeVsSpaceCore.labels (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c))
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card) ∧
        (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
            (c * Nat.log 2 x.length + c)).card ≤
          Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
            ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
        PNP.CKSAlternatingTimeVsSpaceCore.fixpointTests (M.toATM x)
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
          (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card *
            (PNP.CKSAlternatingTimeVsSpaceCore.cfgSet (Q := Q) (Γ := Γ) x.length
              (c * Nat.log 2 x.length + c)).card * (b + 1)) :=
  ⟨fun M t c => toCKSATM_eval_eq_val M t c,
   fun hST hAT => fl93_atisp_subset_public_coin_ip hST hAT,
   fun hP => fl93_p_atisp_subset_ip_poly_logspace hP,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1,
   PNP.CKSAPTimeEqPSPACETheorem.alogspace_p_simulations.1⟩

/-! ## Bridge 2: `PNP.SelfReduciblePSPACE` (`TQBF` Arithmetized Line-Reduction IP) -/

/-- Decodes a `Cfg (n + 1) (n + 2)` configuration's variable slots `1..n` into a Boolean assignment
`Fin n → Bool` (treating coordinate value `1` as `true` and `0` as `false`). -/
def qbfCfgAssign {n : ℕ} (c : Cfg (n + 1) (n + 2)) : PNP.FiniteSearch.Assignment n :=
  fun j => decide ((c j.succ).val = 1)

/-- Advances a `QBF` configuration by assigning variable `idx` to `bit` (`0` or `1`) and
incrementing the quantifier depth counter in coordinate `0`. -/
def qbfCfgStep {n : ℕ} (c : Cfg (n + 1) (n + 2)) (bit : Bool) : Cfg (n + 1) (n + 2) :=
  let idx := (c 0).val
  if h : idx < n then
    fun i =>
      if i.val = 0 then ⟨idx + 1, by omega⟩
      else if i.val = idx + 1 then (if bit then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      else c i
  else c

/-- Concrete Fortnow–Lund `BinaryAltMachine` deciding the prenex `QBF` instance `⟨qs, f⟩`:
coordinate `0` stores the quantifier index `0..qs.length` and coordinates `1..qs.length` store the
chosen Boolean variable assignments. -/
def qbfFL93Machine (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    BinaryAltMachine (qs.length + 1) (qs.length + 2) where
  mode c :=
    let idx := (c 0).val
    if h : idx < qs.length then
      if qs[idx] then .exist else .univ
    else
      if f.eval (qbfCfgAssign c) then .acc else .rej
  leftSucc c := qbfCfgStep c false
  rightSucc c := qbfCfgStep c true
  init := fun _ => ⟨0, by omega⟩

/-- Cast-free helper evaluating the last `rem` quantifiers of `qs` on `f : Formula qs.length`
starting from an assignment vector `a : Fin qs.length → Bool` whose first `qs.length - rem`
coordinates are already fixed. -/
def evalQBFAt (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    ℕ → (Fin qs.length → Bool) → Bool
  | 0, a => f.eval a
  | rem + 1, a =>
    let k := qs.length - (rem + 1)
    if hk : k < qs.length then
      let b0 := evalQBFAt qs f rem (Function.update a ⟨k, hk⟩ false)
      let b1 := evalQBFAt qs f rem (Function.update a ⟨k, hk⟩ true)
      if qs[k] then b0 || b1 else b0 && b1
    else f.eval a

/-- `evalQBFAt` agrees with `PNP.SelfReduciblePSPACE.evalQBF` on any suffix `suf` matching
`qs.drop (qs.length - rem)` and any restricted formula `f' : Formula suf.length`. -/
theorem evalQBFAt_eq_evalQBF (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    ∀ (suf : List Bool) (hsuf : suf = qs.drop (qs.length - suf.length))
      (f' : PNP.FiniteSearch.Formula suf.length) (a : Fin qs.length → Bool),
      (∀ tail : Fin suf.length → Bool,
        f'.eval tail =
          f.eval (fun j =>
            if h : j.val < qs.length - suf.length then a j
            else tail ⟨j.val - (qs.length - suf.length), by
              have hlen : suf.length ≤ qs.length := by
                have := congrArg List.length hsuf; simp at this; omega
              omega⟩)) →
      evalQBFAt qs f suf.length a = PNP.SelfReduciblePSPACE.evalQBF suf f' := by
  intro suf
  induction suf with
  | nil =>
    intro _ f' a hEq
    simp only [List.length_nil, evalQBFAt, PNP.SelfReduciblePSPACE.evalQBF]
    rw [hEq Fin.elim0]
    congr 1
    funext j
    simp
  | cons q suf ih =>
    intro hsuf f' a hEq
    have hlen_le : suf.length + 1 ≤ qs.length := by
      have := congrArg List.length hsuf
      simp only [List.length_cons, List.length_drop] at this
      omega
    set k := qs.length - (suf.length + 1)
    have hk : k < qs.length := by omega
    have hq_eq : qs[k] = q := by
      have hdrop := List.drop_eq_getElem_cons hk
      have hcons : q :: suf = qs[k] :: qs.drop (k + 1) := by
        simpa [List.length_cons, k] using hsuf.trans hdrop
      exact (List.cons.inj hcons).1.symm
    have hsuf' : suf = qs.drop (qs.length - suf.length) := by
      have hdrop := List.drop_eq_getElem_cons hk
      have hcons : q :: suf = qs[k] :: qs.drop (k + 1) := by
        simpa [List.length_cons, k] using hsuf.trans hdrop
      have htail := (List.cons.inj hcons).2
      simpa [show qs.length - suf.length = k + 1 by omega] using htail
    have hbranch : ∀ b : Bool,
        evalQBFAt qs f suf.length (Function.update a ⟨k, hk⟩ b) =
          PNP.SelfReduciblePSPACE.evalQBF suf (f'.restrict b) := by
      intro b
      refine ih hsuf' (f'.restrict b) (Function.update a ⟨k, hk⟩ b) fun tail => ?_
      rw [PNP.FiniteSearch.Formula.eval_restrict, hEq]
      congr 1
      funext j
      simp only [List.length_cons]
      by_cases hjk : j.val < qs.length - (suf.length + 1)
      · have hjk1 : j.val < qs.length - suf.length := by omega
        have hne : j ≠ ⟨k, hk⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp [k] at hv; omega
        simp [hjk, hjk1, Function.update_of_ne hne]
      · by_cases hjeq : j.val = k
        · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjeq
          subst hj_eq
          have hnot0 : ¬ k < qs.length - (suf.length + 1) := by dsimp [k]; omega
          have hlt1 : k < qs.length - suf.length := by dsimp [k]; omega
          simp only [hnot0, hlt1, dite_false, dite_true, Function.update_self]
          have hidx : (⟨k - (qs.length - (suf.length + 1)), by dsimp [k]; omega⟩ :
              Fin (suf.length + 1)) = 0 := Fin.ext (by dsimp [k]; omega)
          rw [hidx]
          rfl
        · have hnot1 : ¬ j.val < qs.length - suf.length := by omega
          simp only [hjk, hnot1, dite_false]
          have hidx :
              (⟨j.val - (qs.length - (suf.length + 1)), by omega⟩ : Fin (suf.length + 1)) =
                Fin.succ ⟨j.val - (qs.length - suf.length), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx]
          rfl
    have hk' : qs.length - (suf.length + 1) < qs.length := hk
    simp only [List.length_cons, evalQBFAt, hk', dite_true]
    change (if qs[k] then
        evalQBFAt qs f suf.length (Function.update a ⟨k, hk⟩ false) ||
          evalQBFAt qs f suf.length (Function.update a ⟨k, hk⟩ true)
      else
        evalQBFAt qs f suf.length (Function.update a ⟨k, hk⟩ false) &&
          evalQBFAt qs f suf.length (Function.update a ⟨k, hk⟩ true)) =
      PNP.SelfReduciblePSPACE.evalQBF (q :: suf) f'
    rw [hq_eq, hbranch false, hbranch true]
    cases q <;> rfl

/-- Exact evaluation invariant connecting `qbfFL93Machine` to `evalQBFAt`. -/
theorem qbfFL93Machine_val_eq_evalQBFAt (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    ∀ (rem : ℕ) (_hrem : rem ≤ qs.length) (c : Cfg (qs.length + 1) (qs.length + 2)),
      (c 0).val = qs.length - rem →
      (qbfFL93Machine qs f).val rem c = evalQBFAt qs f rem (qbfCfgAssign c) := by
  intro rem
  induction rem with
  | zero =>
    intro _ c hc0
    have hnot : ¬ (c 0).val < qs.length := by omega
    simp only [BinaryAltMachine.val, qbfFL93Machine, hnot, dite_false, evalQBFAt]
    cases f.eval (qbfCfgAssign c) <;> rfl
  | succ rem ih =>
    intro hrem c hc0
    set k := qs.length - (rem + 1)
    have hk : k < qs.length := by omega
    have hassign : ∀ b : Bool,
        qbfCfgAssign (qbfCfgStep c b) = Function.update (qbfCfgAssign c) ⟨k, hk⟩ b := by
      intro b
      funext j
      simp only [qbfCfgAssign, qbfCfgStep, hc0, hk, dite_true]
      have hne0 : ¬ j.succ.val = 0 := by simp
      by_cases hj : j = ⟨k, hk⟩
      · subst hj
        have hjeq : (⟨k, hk⟩ : Fin qs.length).succ.val = k + 1 := rfl
        simp only [hjeq, ite_true, Function.update_self]
        cases b <;> rfl
      · have hnek : ¬ j.succ.val = k + 1 := by
          intro h
          simp only [Fin.val_succ] at h
          exact hj (Fin.ext (by dsimp; omega))
        simp only [hne0, hnek, ite_false, Function.update_of_ne hj]
        rfl
    have hc0' : ∀ b : Bool, (qbfCfgStep c b 0).val = qs.length - rem := by
      intro b
      simp only [qbfCfgStep, hc0, hk, dite_true, Fin.val_zero, ite_true]
      omega
    have hmode : (qbfFL93Machine qs f).mode c = if qs[k] then .exist else .univ := by
      simp [qbfFL93Machine, hc0, hk]
    have hL : (qbfFL93Machine qs f).leftSucc c = qbfCfgStep c false := rfl
    have hR : (qbfFL93Machine qs f).rightSucc c = qbfCfgStep c true := rfl
    have hk' : qs.length - (rem + 1) < qs.length := hk
    simp only [BinaryAltMachine.val, hmode, hL, hR, evalQBFAt, hk', dite_true]
    rw [ih (by omega) (qbfCfgStep c false) (hc0' false), hassign false,
      ih (by omega) (qbfCfgStep c true) (hc0' true), hassign true]
    cases qs[k] <;> simp [k]

/-- **Exact `QBF` Alternating Compilation:** `(qbfFL93Machine qs f).val qs.length init` equals
`PNP.SelfReduciblePSPACE.evalQBF qs f`. -/
theorem qbfFL93Machine_val_eq_evalQBF (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    (qbfFL93Machine qs f).val qs.length (qbfFL93Machine qs f).init =
      PNP.SelfReduciblePSPACE.evalQBF qs f := by
  rw [qbfFL93Machine_val_eq_evalQBFAt qs f qs.length le_rfl (qbfFL93Machine qs f).init
    (by simp [qbfFL93Machine])]
  refine evalQBFAt_eq_evalQBF qs f qs (by simp) f (qbfCfgAssign (qbfFL93Machine qs f).init) ?_
  intro tail
  congr 1
  funext j
  simp

/-- **Bridge 2 (`fl93_bridge_self_reducible_tqbf`):**
Every prenex `QBF` instance `⟨qs, f⟩` (`PNP.SelfReduciblePSPACE.evalQBF`) compiles to
`qbfFL93Machine qs f`, agrees with CKS's `qbfATM_eval`, and admits an explicit Fortnow–Lund
`ZMod p` random-line streaming public-coin interactive proof with completeness `1` and soundness
`≤ 1 / 3`. -/
theorem fl93_bridge_self_reducible_tqbf (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    (qbfFL93Machine qs f).val qs.length (qbfFL93Machine qs f).init =
      PNP.SelfReduciblePSPACE.evalQBF qs f ∧
    PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
      PNP.SelfReduciblePSPACE.evalQBF qs f ∧
    ∃ (p : ℕ) (_ : Fact p.Prime),
      let hD : 0 < qs.length + 2 := by omega
      let V := fl93Verifier hD (qbfFL93Machine qs f) qs.length p
      (PNP.SelfReduciblePSPACE.evalQBF qs f = true →
        ∃ P, accProb V P = 1) ∧
      (PNP.SelfReduciblePSPACE.evalQBF qs f = false →
        ∀ P, accProb V P ≤ (1 : ℚ) / 3) := by
  refine ⟨qbfFL93Machine_val_eq_evalQBF qs f,
    PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval qs f, ?_⟩
  obtain ⟨p, hp, hDp, _, hsound⟩ :=
    fl93_exists_prime_soundness (qs.length + 1) (qs.length + 2) qs.length
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨p, inferInstance, ?_, ?_⟩
  · intro htrue
    refine ⟨fl93HonestProver (by omega) (qbfFL93Machine qs f) qs.length, ?_⟩
    exact fl93_completeness (by omega) hDp (qbfFL93Machine qs f) qs.length
      ((qbfFL93Machine_val_eq_evalQBF qs f).trans htrue)
  · intro hfalse P
    exact le_trans
      (fl93_soundness (by omega) hDp (qbfFL93Machine qs f) qs.length
        ((qbfFL93Machine_val_eq_evalQBF qs f).trans hfalse) P)
      hsound

/-! ## Bridge 3: `PNP.MerlinArthurProofSystemsAndCollapse` (`AM ⊆ IP`) -/

/-- Finite type of Boolean words of length at most `W`. -/
abbrev BoundedWord (W : ℕ) := Σ l : Fin (W + 1), Fin l.val → Bool

/-- Decodes a `BoundedWord W` to a `List Bool` of length `≤ W`. -/
def BoundedWord.toWord {W : ℕ} (w : BoundedWord W) : PNP.BinaryMachine.Word :=
  List.ofFn w.2

/-- Every `w : BoundedWord W` has `w.toWord.length ≤ W`. -/
theorem BoundedWord.toWord_length_le {W : ℕ} (w : BoundedWord W) : w.toWord.length ≤ W := by
  simp only [toWord, List.length_ofFn]
  exact Nat.lt_succ_iff.mp w.1.isLt

/-- Encodes any `Word` of length `≤ W` as a `BoundedWord W`. -/
def wordToBounded {W : ℕ} (π : PNP.BinaryMachine.Word) (h : π.length ≤ W) : BoundedWord W :=
  ⟨⟨π.length, Nat.lt_succ_of_le h⟩, fun i => π[i]⟩

/-- Roundtrip decoding for `wordToBounded`. -/
theorem BoundedWord.toWord_wordToBounded {W : ℕ} (π : PNP.BinaryMachine.Word) (h : π.length ≤ W) :
    (wordToBounded π h).toWord = π := by
  simp [toWord, wordToBounded]

/-- Streaming `2`-round public-coin verifier embedding a 1-round `AMProofSystem A` on input `x`
with Merlin witness length bound `W`:
- Round 0: Arthur draws public coins `r : Fin (A.rLen x) → Bool` and stores them in state;
- Round 1: Merlin sends witness `π : BoundedWord W` and the verifier checks `A.accepts x r π`. -/
def amToStreamingVerifier {L : PNP.BinaryMachine.Word → Bool}
    (A : PNP.MerlinArthurProofSystems.AMProofSystem L)
    (x : PNP.BinaryMachine.Word) (W : ℕ) :
    StreamingPublicCoinVerifier
      (Bool × (Fin (A.rLen x) → Bool))
      (BoundedWord W)
      (Fin (A.rLen x) → Bool) where
  rounds := 2
  initState := (false, fun _ => false)
  step rIdx s msg coin :=
    if rIdx = 0 then (false, coin)
    else (A.accepts x (List.ofFn s.2) msg.toWord, s.2)
  finalAccept s := s.1
  spaceBits := A.rLen x + 1
  timeSteps := 2 + A.c * (x.length + A.rLen x + W + 4) ^ A.k

/-- Exact cardinality bound for the `AM` streaming verifier state space. -/
theorem card_amVerifierState_le {L : PNP.BinaryMachine.Word → Bool}
    (A : PNP.MerlinArthurProofSystems.AMProofSystem L)
    (x : PNP.BinaryMachine.Word) (W : ℕ) :
    Fintype.card (Bool × (Fin (A.rLen x) → Bool)) ≤ 2 ^ (amToStreamingVerifier A x W).spaceBits := by
  simp only [amToStreamingVerifier, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_succ']

/-- Helper: counting predicate over `Fin m → Bool` equals filtering `wordsOfLen m`. -/
theorem card_finBool_filter_eq_wordsOfLen (m : ℕ) (P : PNP.BinaryMachine.Word → Bool) :
    (Finset.univ.filter fun r : Fin m → Bool => P (List.ofFn r) = true).card =
      ((PNP.ConstructiveKarpLipton.wordsOfLen m).filter P).length := by
  have hnodup := PNP.ConstructiveKarpLipton.wordsOfLen_nodup m
  have htoFinset :
      ((PNP.ConstructiveKarpLipton.wordsOfLen m).filter P).length =
        ((PNP.ConstructiveKarpLipton.wordsOfLen m).toFinset.filter (fun w => P w = true)).card := by
    rw [← List.toFinset_card_of_nodup (hnodup.filter P)]
    congr 1
    ext w
    simp
  rw [htoFinset]
  symm
  refine Finset.card_bij (fun w _ => fun i : Fin m =>
      if h : i.val < w.length then w[i.val] else false) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, List.mem_toFinset,
      PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff] at hw ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hofFn : List.ofFn (fun i : Fin m => if h : i.val < w.length then w[i.val] else false) = w := by
      refine List.ext_getElem ?_ ?_
      · simp [hw.1]
      · intro i hi1 hi2
        simp [hi2]
    rw [hofFn]
    exact hw.2
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_filter, List.mem_toFinset,
      PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff] at hw₁ hw₂
    refine List.ext_getElem (hw₁.1.trans hw₂.1.symm) fun i hi1 hi2 => ?_
    have hi : i < m := by omega
    have hval := congrFun heq ⟨i, hi⟩
    simp only [hi1, hi2, dite_true] at hval
    exact hval
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨List.ofFn r, ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset,
        PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff, List.length_ofFn]
      exact ⟨trivial, hr⟩
    · funext i
      simp

/-- Exact optimal-prover acceptance probability of `amToStreamingVerifier A x W`:
equals the fraction of coins `r ∈ wordsOfLen (A.rLen x)` admitting a proof `π` of length `≤ W`. -/
theorem optAccProb_amToStreamingVerifier {L : PNP.BinaryMachine.Word → Bool}
    (A : PNP.MerlinArthurProofSystems.AMProofSystem L)
    (x : PNP.BinaryMachine.Word) (W : ℕ) :
    letI : DecidablePred (fun r => ∃ π : PNP.BinaryMachine.Word,
      π.length ≤ W ∧ A.accepts x r π = true) := Classical.decPred _
    optAccProb (amToStreamingVerifier A x W) =
      (((PNP.ConstructiveKarpLipton.wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ π : PNP.BinaryMachine.Word, π.length ≤ W ∧ A.accepts x r π = true)).length : ℚ) /
        (2 : ℚ) ^ (A.rLen x) := by
  classical
  set V := amToStreamingVerifier A x W
  set C := Fintype.card (Fin (A.rLen x) → Bool)
  have hC : C = 2 ^ A.rLen x := by simp [C]
  have hround1 : ∀ r : Fin (A.rLen x) → Bool,
      optAccNum V 1 (false, r) =
        if ∃ π : PNP.BinaryMachine.Word, π.length ≤ W ∧ A.accepts x (List.ofFn r) π = true then
          C
        else 0 := by
    intro r
    simp only [optAccNum, V, amToStreamingVerifier]
    have hstep1 : ∀ w : BoundedWord W,
        ∑ _c : Fin (A.rLen x) → Bool,
          (if A.accepts x (List.ofFn r) w.toWord = true then 1 else 0) =
        if A.accepts x (List.ofFn r) w.toWord = true then C else 0 := by
      intro w
      split_ifs <;> simp [C]
    simp_rw [show (2 - 1 : ℕ) = 1 from rfl, show (1 = 0) = False from by decide, ite_false, hstep1]
    split_ifs with hex
    · obtain ⟨π, hlen, hacc⟩ := hex
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro w _
        split_ifs <;> omega
      · have hle := Finset.le_sup'
          (f := fun w : BoundedWord W =>
            if A.accepts x (List.ofFn r) w.toWord = true then C else 0)
          (Finset.mem_univ (wordToBounded π hlen))
        simp only [BoundedWord.toWord_wordToBounded, hacc, ite_true] at hle
        exact hle
    · apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro w _
        have hfalse : ¬ A.accepts x (List.ofFn r) w.toWord = true := fun h =>
          hex ⟨w.toWord, w.toWord_length_le, h⟩
        simp [hfalse]
      · exact Nat.zero_le _
  have hround0 :
      optAccNum V 2 (false, fun _ => false) =
        C * ((PNP.ConstructiveKarpLipton.wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ π : PNP.BinaryMachine.Word,
            π.length ≤ W ∧ A.accepts x r π = true)).length := by
    have hsup :
        optAccNum V 2 (false, fun _ => false) =
          ∑ r : Fin (A.rLen x) → Bool, optAccNum V 1 (false, r) := by
      change Finset.univ.sup' Finset.univ_nonempty
          (fun _w : BoundedWord W =>
            ∑ r : Fin (A.rLen x) → Bool,
              optAccNum V 1 (V.step (V.rounds - 2) (false, fun _ => false) _w r)) =
        ∑ r : Fin (A.rLen x) → Bool, optAccNum V 1 (false, r)
      have hconst : ∀ w : BoundedWord W,
          (∑ r : Fin (A.rLen x) → Bool,
            optAccNum V 1 (V.step (V.rounds - 2) (false, fun _ => false) w r)) =
          ∑ r : Fin (A.rLen x) → Bool, optAccNum V 1 (false, r) := by
        intro _; rfl
      simp_rw [hconst]
      exact Finset.sup'_const _ _
    rw [hsup]
    simp_rw [hround1]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hfilt := card_finBool_filter_eq_wordsOfLen (A.rLen x)
      (fun r => decide (∃ π : PNP.BinaryMachine.Word, π.length ≤ W ∧ A.accepts x r π = true))
    simpa only [decide_eq_true_eq] using hfilt
  rw [optAccProb_eq_div]
  change (optAccNum V 2 (false, fun _ => false) : ℚ) / (C : ℚ) ^ 2 = _
  rw [hround0, Nat.cast_mul, hC]
  have h2pos : (2 : ℚ) ^ A.rLen x ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Bridge 3 (`fl93_bridge_merlin_arthur_am`):**
Every language in `PNP.MerlinArthurProofSystems.InBM_AM` embeds verbatim into a concrete `2`-round
`StreamingPublicCoinVerifier` with completeness `≥ 2 / 3` and soundness `≤ 1 / 3` (inside
`IPTimeSpace`), united with the Boppana–Håstad–Zachos Polynomial Hierarchy collapse
`pBounded_maProofSystem_implies_ph_collapse_sigma2`. -/
theorem fl93_bridge_merlin_arthur_am :
    (∀ {L : PNP.BinaryMachine.Word → Bool},
      PNP.MerlinArthurProofSystems.InBM_AM L →
        ∃ (A : PNP.MerlinArthurProofSystems.AMProofSystem L) (cw kw : ℕ),
          ∀ x : PNP.BinaryMachine.Word,
            let W := cw * (x.length + 1) ^ kw
            let V := amToStreamingVerifier A x W
            V.rounds ≤ V.timeSteps ∧
            Fintype.card (Bool × (Fin (A.rLen x) → Bool)) ≤ 2 ^ V.spaceBits ∧
            (L x = true → ∃ P, (2 : ℚ) / 3 ≤ accProb V P) ∧
            (L x = false → ∀ P, accProb V P ≤ (1 : ℚ) / 3)) ∧
    ((∃ M : PNP.MerlinArthurProofSystems.MAProofSystem
        PNP.OptimalProofSystems.unSatWord,
        PNP.MerlinArthurProofSystems.PolyBoundedMAProofs M) →
      (∀ L : PNP.BinaryMachine.Word → Bool,
        PNP.SecondOrderPHHierarchy.InBM_PH L →
          PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
      (∀ (m : ℕ) (L : PNP.BinaryMachine.Word → Bool),
        PNP.SecondOrderPHHierarchy.InBM_PiP m L →
          PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
      (∀ L : PNP.BinaryMachine.Word → Bool,
        PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L ↔
          PNP.SecondOrderPHHierarchy.InBM_PiP 2 L) ∧
      ((∀ L : PNP.BinaryMachine.Word → Bool,
        PNP.BogdanovTrevisanAMDerandCore.InCoNP L →
          PNP.BogdanovTrevisanAMDerandCore.InNPPoly L) ∧
        PNP.BogdanovTrevisanAMDerandCore.InCoNPPoly PNP.SATCertificate.satWord)) := by
  refine ⟨?_, fun hMA =>
    PNP.MerlinArthurProofSystems.pBounded_maProofSystem_implies_ph_collapse_sigma2 hMA⟩
  intro L hAM
  classical
  obtain ⟨A, cw, kw, hpoly⟩ := hAM
  refine ⟨A, cw, kw, fun x => ?_⟩
  set W := cw * (x.length + 1) ^ kw
  set V := amToStreamingVerifier A x W
  refine ⟨by simp [amToStreamingVerifier], card_amVerifierState_le A x W, ?_, ?_⟩
  · intro hx
    obtain ⟨P, hP⟩ := exists_optimal_prover V
    refine ⟨P, ?_⟩
    rw [hP, optAccProb_amToStreamingVerifier]
    have hcomp := hpoly x hx
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ A.rLen x := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 3) h2pos]
    have hcast :
        ((2 * 2 ^ A.rLen x : ℕ) : ℚ) ≤
          ((3 * ((PNP.ConstructiveKarpLipton.wordsOfLen (A.rLen x)).filter fun r =>
            decide (∃ π : PNP.BinaryMachine.Word,
              π.length ≤ W ∧ A.accepts x r π = true)).length : ℕ) : ℚ) :=
      Nat.cast_le.mpr hcomp
    push_cast at hcast
    linarith
  · intro hx P
    refine le_trans (accProb_le_optAccProb V P) ?_
    rw [optAccProb_amToStreamingVerifier]
    have hsound := A.sound x hx
    have hmono :
        ((PNP.ConstructiveKarpLipton.wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ π : PNP.BinaryMachine.Word,
            π.length ≤ W ∧ A.accepts x r π = true)).length ≤
        ((PNP.ConstructiveKarpLipton.wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ π : PNP.BinaryMachine.Word,
            PNP.BinaryMachine.evaluate A.prog
              (PNP.HeytingRefutationLattice.pairWord
                (PNP.HeytingRefutationLattice.pairWord x r) π)
              (A.c * ((PNP.HeytingRefutationLattice.pairWord
                (PNP.HeytingRefutationLattice.pairWord x r) π).length + 1) ^ A.k) =
              some true)).length := by
      have hlen_mono :
          ∀ (xs : List PNP.BinaryMachine.Word) (p q : PNP.BinaryMachine.Word → Bool),
            (∀ a ∈ xs, p a = true → q a = true) → (xs.filter p).length ≤ (xs.filter q).length := by
        intro xs p q himp
        induction xs with
        | nil => simp
        | cons a as ih =>
          have iha := ih fun b hb => himp b (List.mem_cons_of_mem _ hb)
          cases hp : p a <;> cases hq : q a <;> simp [hp, hq]
          · omega
          · omega
          · exact absurd (himp a List.mem_cons_self hp) (by simp [hq])
          · omega
      refine hlen_mono _ _ _ fun r _ hr => ?_
      simp only [decide_eq_true_eq] at hr ⊢
      obtain ⟨π, _, hacc⟩ := hr
      refine ⟨π, ?_⟩
      simpa [PNP.MerlinArthurProofSystems.AMProofSystem.accepts] using hacc
    have hbound :
        3 * ((PNP.ConstructiveKarpLipton.wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ π : PNP.BinaryMachine.Word,
            π.length ≤ W ∧ A.accepts x r π = true)).length ≤ 2 ^ A.rLen x := by
      have := Nat.mul_le_mul_left 3 hmono
      exact le_trans this hsound
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ A.rLen x := by positivity
    rw [div_le_div_iff₀ h2pos (by norm_num : (0 : ℚ) < 3)]
    have hcast :
        ((3 * ((PNP.ConstructiveKarpLipton.wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ π : PNP.BinaryMachine.Word,
            π.length ≤ W ∧ A.accepts x r π = true)).length : ℕ) : ℚ) ≤
          ((2 ^ A.rLen x : ℕ) : ℚ) :=
      Nat.cast_le.mpr hbound
    push_cast at hcast
    linarith

/-! ## Bridge 4: `PNP.FiniteAutomata` (Regular Languages in `ATISP` & `IP(poly, O(log n))`) -/

/-- Encodes a natural number `v < 2 ^ b` into `b` binary coordinates `Cfg b 2`. -/
def natToBits (b v : ℕ) : Cfg b 2 :=
  fun i => ⟨(v / 2 ^ i.val) % 2, Nat.mod_lt _ (by omega)⟩

/-- Decodes `b` binary coordinates `Cfg b 2` back into a natural number `< 2 ^ b`. -/
def bitsToNatCfg {b : ℕ} (c : Cfg b 2) : ℕ :=
  bitsToNat b (fun i => (c i).val)

/-- Binary roundtrip for `natToBits` and `bitsToNatCfg` on numbers `< 2 ^ b`. -/
theorem bitsToNatCfg_natToBits : ∀ (b v : ℕ), v < 2 ^ b → bitsToNatCfg (natToBits b v) = v
  | 0, v, hv => by simp [bitsToNatCfg, bitsToNat]; omega
  | b + 1, v, hv => by
    simp only [bitsToNatCfg, bitsToNat, natToBits, Fin.val_zero, pow_zero, Nat.div_one]
    have hrec : bitsToNat b (fun j : Fin b => (v / 2 ^ j.succ.val) % 2) = v / 2 := by
      have heq : (fun j : Fin b => (v / 2 ^ j.succ.val) % 2) =
          (fun j : Fin b => ((v / 2) / 2 ^ j.val) % 2) := by
        funext j
        simp only [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      rw [heq]
      exact bitsToNatCfg_natToBits b (v / 2) (by rw [pow_succ'] at hv; omega)
    rw [hrec]
    omega

/-- Concrete step-by-step `BinaryAltMachine` simulating a finite `DFA Bool Q` on input `x` in
depth `x.length` using `Nat.clog 2 (|Q| * (|x| + 1) + 1)` bits (`O(1)` DFA state bits +
`O(log |x|)` input-head bits). -/
noncomputable def dfaToBinaryAltMachine {Q : Type} [Fintype Q] [Nonempty Q]
    (D : DFA Bool Q) (x : List Bool) :
    BinaryAltMachine (Nat.clog 2 (Fintype.card Q * (x.length + 1) + 1)) 2 :=
  letI : DecidablePred (· ∈ D.accept) := Classical.decPred _
  let eQ := Fintype.equivFin Q
  let b := Nat.clog 2 (Fintype.card Q * (x.length + 1) + 1)
  let N := x.length + 1
  let enc (q : Q) (pos : ℕ) : Cfg b 2 := natToBits b ((eQ q).val * N + pos)
  let decQ (c : Cfg b 2) : Q :=
    let idx := bitsToNatCfg c / N
    if h : idx < Fintype.card Q then eQ.symm ⟨idx, h⟩ else D.start
  let decPos (c : Cfg b 2) : ℕ := bitsToNatCfg c % N
  let stepCfg (c : Cfg b 2) : Cfg b 2 :=
    let pos := decPos c
    if h : pos < x.length then
      enc (D.step (decQ c) x[pos]) (pos + 1)
    else c
  { mode := fun c =>
      if decPos c < x.length then .exist
      else if decQ c ∈ D.accept then .acc else .rej
    leftSucc := stepCfg
    rightSucc := stepCfg
    init := enc D.start 0 }

/-- Step-by-step halting and semantic agreement for `dfaToBinaryAltMachine D x`. -/
theorem dfaToBinaryAltMachine_spec {Q : Type} [Fintype Q] [Nonempty Q]
    (D : DFA Bool Q) (x : List Bool) :
    letI : DecidablePred (· ∈ D.accepts) := Classical.decPred _
    (dfaToBinaryAltMachine D x).HaltsIn x.length (dfaToBinaryAltMachine D x).init ∧
    (dfaToBinaryAltMachine D x).val x.length (dfaToBinaryAltMachine D x).init =
      decide (x ∈ D.accepts) := by
  classical
  let enc (q : Q) (pos : ℕ) : Cfg (Nat.clog 2 (Fintype.card Q * (x.length + 1) + 1)) 2 :=
    natToBits (Nat.clog 2 (Fintype.card Q * (x.length + 1) + 1))
      ((Fintype.equivFin Q q).val * (x.length + 1) + pos)
  have hdec : ∀ (q : Q) (pos : ℕ), pos ≤ x.length →
      bitsToNatCfg (enc q pos) = (Fintype.equivFin Q q).val * (x.length + 1) + pos := by
    intro q pos hpos
    refine bitsToNatCfg_natToBits (Nat.clog 2 (Fintype.card Q * (x.length + 1) + 1)) _ ?_
    have hq_lt : (Fintype.equivFin Q q).val < Fintype.card Q := (Fintype.equivFin Q q).isLt
    have hlt : (Fintype.equivFin Q q).val * (x.length + 1) + pos <
        Fintype.card Q * (x.length + 1) + 1 := by
      have h1 : (Fintype.equivFin Q q).val + 1 ≤ Fintype.card Q := hq_lt
      have h2 : ((Fintype.equivFin Q q).val + 1) * (x.length + 1) ≤
          Fintype.card Q * (x.length + 1) :=
        Nat.mul_le_mul_right (x.length + 1) h1
      rw [Nat.add_mul, one_mul] at h2
      omega
    exact lt_of_lt_of_le hlt (Nat.le_pow_clog (by omega) _)
  have hdiv : ∀ (q : Q) (pos : ℕ), pos ≤ x.length →
      ((Fintype.equivFin Q q).val * (x.length + 1) + pos) / (x.length + 1) =
        (Fintype.equivFin Q q).val ∧
      ((Fintype.equivFin Q q).val * (x.length + 1) + pos) % (x.length + 1) = pos := by
    intro q pos hpos
    have hpos_lt : pos < x.length + 1 := by omega
    constructor
    · rw [Nat.mul_comm _ (x.length + 1), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hpos_lt, add_zero]
    · rw [Nat.mul_comm _ (x.length + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hpos_lt]
  have hq_eq : ∀ q : Q,
      (if h : (Fintype.equivFin Q q).val < Fintype.card Q then
        (Fintype.equivFin Q).symm ⟨(Fintype.equivFin Q q).val, h⟩
      else D.start) = q := by
    intro q
    simp only [(Fintype.equivFin Q q).isLt, dite_true, Fin.eta]
    exact (Fintype.equivFin Q).symm_apply_apply q
  have hind : ∀ (rem : ℕ) (_hrem : rem ≤ x.length) (q : Q),
      (dfaToBinaryAltMachine D x).HaltsIn rem (enc q (x.length - rem)) ∧
      (dfaToBinaryAltMachine D x).val rem (enc q (x.length - rem)) =
        decide (D.evalFrom q (x.drop (x.length - rem)) ∈ D.accept) := by
    intro rem
    induction rem with
    | zero =>
      intro _ q
      have hpos : x.length - 0 ≤ x.length := by omega
      have hb := hdec q (x.length - 0) hpos
      obtain ⟨hd, hm⟩ := hdiv q (x.length - 0) hpos
      have hnot : ¬ x.length - 0 < x.length := by omega
      have hmode : (dfaToBinaryAltMachine D x).mode (enc q (x.length - 0)) =
          if q ∈ D.accept then .acc else .rej := by
        simp only [dfaToBinaryAltMachine, hb, hm, hnot, ite_false, hd, hq_eq q]
      constructor
      · simp only [BinaryAltMachine.HaltsIn, hmode]
        by_cases hacc : q ∈ D.accept <;> simp [hacc]
      · simp only [BinaryAltMachine.val]
        rw [hmode]
        simp only [Nat.sub_zero, List.drop_length, DFA.evalFrom_nil]
        by_cases hacc : q ∈ D.accept <;> simp [hacc]
    | succ rem ih =>
      intro hrem q
      set pos := x.length - (rem + 1)
      have hpos_lt : pos < x.length := by omega
      have hpos_le : pos ≤ x.length := by omega
      have hb := hdec q pos hpos_le
      obtain ⟨hd, hm⟩ := hdiv q pos hpos_le
      have hmode : (dfaToBinaryAltMachine D x).mode (enc q pos) = .exist := by
        simp [dfaToBinaryAltMachine, hb, hm, hpos_lt]
      have hsucc : (dfaToBinaryAltMachine D x).leftSucc (enc q pos) =
          enc (D.step q x[pos]) (x.length - rem) := by
        have hpos1 : pos + 1 = x.length - rem := by omega
        simp only [dfaToBinaryAltMachine, hb, hm, hpos_lt, dite_true, hd, hq_eq q, hpos1]
        rfl
      have hsuccR : (dfaToBinaryAltMachine D x).rightSucc (enc q pos) =
          enc (D.step q x[pos]) (x.length - rem) := hsucc
      obtain ⟨hH', hV'⟩ := ih (by omega) (D.step q x[pos])
      constructor
      · refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · rw [hsucc]; exact hH'
        · rw [hsuccR]; exact hH'
      · simp only [BinaryAltMachine.val, hmode, hsucc, hsuccR, Bool.or_self, hV']
        have hdrop : x.drop pos = x[pos] :: x.drop (x.length - rem) := by
          have := List.drop_eq_getElem_cons hpos_lt
          simpa [show pos + 1 = x.length - rem by omega] using this
        rw [hdrop, DFA.evalFrom_cons]
  have hmain := hind x.length le_rfl D.start
  have hinit : enc D.start (x.length - x.length) = (dfaToBinaryAltMachine D x).init := by
    simp [enc, dfaToBinaryAltMachine]
  rw [hinit] at hmain
  simpa only [Nat.sub_self, List.drop_zero, DFA.mem_accepts, DFA.eval] using hmain

/-- Every finite `DFA Bool Q` language belongs to `ATISP` in time `n` and configuration space
`O(1) + O(log n)` (`Nat.clog 2 (|Q| * (n + 1) + 1)` bits), and hence admits a
perfect-completeness streaming public-coin interactive proof in `IP(poly(n), O(log n))`. -/
theorem dfa_in_ip_poly_logspace {Q : Type} [Fintype Q] [Nonempty Q]
    (D : DFA Bool Q) :
    letI : DecidablePred (· ∈ D.accepts) := Classical.decPred _
    let L : List Bool → Bool := fun x => decide (x ∈ D.accepts)
    ATISP (fun n => n) (fun n => Nat.clog 2 (Fintype.card Q * (n + 1) + 1)) L ∧
    ∃ C_t e_t C_s : ℕ,
      PerfectCompletenessIPTimeSpace
        (fun n => C_t * (n + 2) ^ e_t)
        (fun n => C_s * (Nat.log 2 (n + 2) + 1))
        L := by
  classical
  let L : List Bool → Bool := fun x => decide (x ∈ D.accepts)
  have hAT : ATISP (fun n => n) (fun n => Nat.clog 2 (Fintype.card Q * (n + 1) + 1)) L := by
    intro x
    exact ⟨dfaToBinaryAltMachine D x, dfaToBinaryAltMachine_spec D x⟩
  refine ⟨hAT, ?_⟩
  have hST : ∀ n, Nat.clog 2 (Fintype.card Q * (n + 1) + 1) ≤ (n + 2) ^ (Fintype.card Q + 2) := by
    intro n
    have hclog_le : Nat.clog 2 (Fintype.card Q * (n + 1) + 1) ≤
        Fintype.card Q * (n + 1) + 1 :=
      Nat.clog_le_of_le_pow (le_of_lt Nat.lt_two_pow_self)
    have hpow_ge : Fintype.card Q * (n + 1) + 1 ≤ (n + 2) ^ (Fintype.card Q + 2) := by
      have h1 : Fintype.card Q + 1 ≤ 2 ^ (Fintype.card Q + 1) := le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ (Fintype.card Q + 1) ≤ (n + 2) ^ (Fintype.card Q + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have h3 : (Fintype.card Q + 1) * (n + 2) ≤ (n + 2) ^ (Fintype.card Q + 2) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right (n + 2) (le_trans h1 h2)
      nlinarith
    exact le_trans hclog_le hpow_ge
  obtain ⟨Ct, et, Cs, hIP⟩ := fl93_atisp_subset_public_coin_ip hST hAT
  refine ⟨Ct, et, Cs * (Nat.clog 2 (Fintype.card Q + 1) + 5), fun x => ?_⟩
  obtain ⟨St, Msg, Coin, hSt, hM, hMn, hC, hCn, V, hr, ht, hcard, hs, hcomp, hsnd⟩ := hIP x
  refine ⟨St, Msg, Coin, hSt, hM, hMn, hC, hCn, V, hr, ht, hcard, ?_, hcomp, hsnd⟩
  set L2 := Nat.log 2 (x.length + 2)
  have hclog_bound :
      Nat.clog 2 (Fintype.card Q * (x.length + 1) + 1) ≤
        Nat.clog 2 (Fintype.card Q + 1) + L2 + 2 := by
    have h1 : Fintype.card Q * (x.length + 1) + 1 ≤ (Fintype.card Q + 1) * (x.length + 2) := by
      nlinarith
    calc Nat.clog 2 (Fintype.card Q * (x.length + 1) + 1)
        ≤ Nat.clog 2 ((Fintype.card Q + 1) * (x.length + 2)) := Nat.clog_mono_right 2 h1
      _ ≤ Nat.clog 2 (Fintype.card Q + 1) + Nat.clog 2 (x.length + 2) := clog_mul_le _ _
      _ ≤ Nat.clog 2 (Fintype.card Q + 1) + (L2 + 1) :=
          Nat.add_le_add_left (clog_le_log_add_one (x.length + 2)) _
      _ ≤ Nat.clog 2 (Fintype.card Q + 1) + L2 + 2 := by omega
  have hsum :
      Nat.clog 2 (Fintype.card Q * (x.length + 1) + 1) + L2 + 1 ≤
        (Nat.clog 2 (Fintype.card Q + 1) + 5) * (L2 + 1) := by
    nlinarith
  exact le_trans hs (by
    calc Cs * (Nat.clog 2 (Fintype.card Q * (x.length + 1) + 1) + L2 + 1)
        ≤ Cs * ((Nat.clog 2 (Fintype.card Q + 1) + 5) * (L2 + 1)) := Nat.mul_le_mul_left Cs hsum
      _ = Cs * (Nat.clog 2 (Fintype.card Q + 1) + 5) * (L2 + 1) := by ring)

/-- **Bridge 4 (`fl93_bridge_finite_automata_regular`):**
Places every finite DFA language — and specifically `PNP.FiniteAutomata.compile words` and
`PNP.FiniteAutomata.diagonalDFA run p` — inside `ATISP(n, O(1) + O(log n))` and
`PerfectCompletenessIPTimeSpace (poly n) (O(log n))`. -/
theorem fl93_bridge_finite_automata_regular :
    (∀ (words : List (List Bool)),
      ∃ C_t e_t C_s : ℕ,
        PerfectCompletenessIPTimeSpace
          (fun n => C_t * (n + 2) ^ e_t)
          (fun n => C_s * (Nat.log 2 (n + 2) + 1))
          (fun x => decide (x ∈ words))) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      ∃ C_t e_t C_s : ℕ,
        PerfectCompletenessIPTimeSpace
          (fun n => C_t * (n + 2) ^ e_t)
          (fun n => C_s * (Nat.log 2 (n + 2) + 1))
          (PNP.FiniteDiagonal.language run p)) := by
  classical
  constructor
  · intro words
    have hne : Nonempty (PNP.FiniteAutomata.ListState words) := ⟨(PNP.FiniteAutomata.compile words).start⟩
    obtain ⟨_, Ct, et, Cs, hIP⟩ := dfa_in_ip_poly_logspace (PNP.FiniteAutomata.compile words)
    refine ⟨Ct, et, Cs, fun x => ?_⟩
    have heq : decide (x ∈ (PNP.FiniteAutomata.compile words).accepts) = decide (x ∈ words) :=
      Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        exact PNP.FiniteAutomata.compile_accepts words x)
    simpa only [heq] using hIP x
  · intro run p
    have hne : Nonempty (PNP.FiniteAutomata.ListState
        ((PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode)) :=
      ⟨(PNP.FiniteAutomata.diagonalDFA run p).start⟩
    obtain ⟨_, Ct, et, Cs, hIP⟩ := dfa_in_ip_poly_logspace (PNP.FiniteAutomata.diagonalDFA run p)
    refine ⟨Ct, et, Cs, fun x => ?_⟩
    have heq : decide (x ∈ (PNP.FiniteAutomata.diagonalDFA run p).accepts) =
        PNP.FiniteDiagonal.language run p x :=
      Bool.eq_iff_iff.mpr (by
        simp only [decide_eq_true_eq]
        exact PNP.FiniteAutomata.diagonalDFA_accepts run p x)
    simpa only [heq] using hIP x

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Peano Consistency Isolated Strictly Here & Atlas) -/

/-- **Bridge 5 (`fl93_bridge_grand_barrier_synthesis`):**
Unites Fortnow–Lund (1993)'s `ATISP(T, S) ⊆ IP(poly(T), O(S + log T))` and optimal-prover `IP`
upper bound with the constructive SAT equivalence and Shannon circuit lower bound from
`unconditional_constructive_separations_choice_free` and the four-barrier synthesis
`four_barrier_and_escape_route_synthesis` (isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and the
unified atlas). -/
theorem fl93_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Fortnow–Lund Flagship Theorem 1 (`ATISP ⊆ IP` & `NC ⊆ IP(polylog, O(log n))`):
    (∀ {T S : ℕ → ℕ} {L : List Bool → Bool} {a : ℕ},
      (∀ n, S n ≤ (T n + 2) ^ a) → ATISP T S L →
        ∃ C_t e_t C_s : ℕ,
          PerfectCompletenessIPTimeSpace
            (fun n => C_t * (T n + 2) ^ e_t)
            (fun n => C_s * (S n + Nat.log 2 (T n + 2) + 1)) L) ∧
    (∀ {L : List Bool → Bool}, NC_ATISP L →
      ∃ C_t e_t C_s : ℕ,
        PerfectCompletenessIPTimeSpace
          (fun n => C_t * ((Nat.log 2 (n + 2)) ^ e_t + 2) ^ e_t)
          (fun n => C_s * (Nat.log 2 (n + 2) + 1)) L) ∧
    -- (2) Choice-free SAT equivalence & Shannon non-uniform circuit lower bound:
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-barrier synthesis (relativization, natural proofs, indirect diag, Williams/Kt):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : PNP.BinaryMachine.Word,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hST hAT => fl93_atisp_subset_public_coin_ip hST hAT,
    fun hNC => fl93_nc_subset_ip_polylog_logspace hNC,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨hfb.1.1, hfb.2.1.1, hfb.2.2.1.2.2, hfb.2.2.2.1⟩⟩

/-! ## Unified Fortnow–Lund (1993) Atlas Theorem -/

/-- **Unified Fortnow–Lund (1993) Atlas (`fortnow_lund_1993_ip_alt_timespace_atlas`):**
Master capstone theorem uniting:
1. Flagship Theorem 1 (`ATISP(T, S) ⊆ IP(poly(T), O(S + log T))` + `NC`, `P`, `PSPACE` corollaries);
2. Flagship Theorem 2 (optimal-prover `optAccProb`, deterministic DP `DTIME(2^{O(T)}) ∩ DSPACE(poly)`
   bound, and exact alternating simulation `ipSimATM`);
3. All three sharpness contrasts (unlinearized `2^t` degree blowup, small-field soundness breakdown,
   and `Ω(log T)` step-counter space lower bound);
4. All five executable `decide` witnesses (`ZMod 7` random line, `ZMod 11` `Val_2` completeness,
   `ZMod 2` soundness collapse, `2`-round `optAccProb = 3/4`, and `6`-bit block-packing roundtrip);
5. All five live public `PNP` bridges (`CKS`, `SelfReduciblePSPACE`, `MerlinArthur`, `FiniteAutomata`,
   and `GrandBarrierSynthesis`). -/
theorem fortnow_lund_1993_ip_alt_timespace_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Flagship Theorem 1: `ATISP(T, S) ⊆ IP(poly(T), O(S + log T))` & `NC`, `P`, `PSPACE`:
    ((∀ {T S : ℕ → ℕ} {L : List Bool → Bool} {a : ℕ},
        (∀ n, S n ≤ (T n + 2) ^ a) → ATISP T S L →
          ∃ C_t e_t C_s : ℕ,
            PerfectCompletenessIPTimeSpace
              (fun n => C_t * (T n + 2) ^ e_t)
              (fun n => C_s * (S n + Nat.log 2 (T n + 2) + 1)) L) ∧
      (∀ {L : List Bool → Bool}, NC_ATISP L →
        ∃ C_t e_t C_s : ℕ,
          PerfectCompletenessIPTimeSpace
            (fun n => C_t * ((Nat.log 2 (n + 2)) ^ e_t + 2) ^ e_t)
            (fun n => C_s * (Nat.log 2 (n + 2) + 1)) L) ∧
      (∀ {L : List Bool → Bool}, P_ATISP L →
        ∃ C_t e_t C_s : ℕ,
          PerfectCompletenessIPTimeSpace
            (fun n => C_t * (n + 2) ^ e_t)
            (fun n => C_s * (Nat.log 2 (n + 2) + 1)) L) ∧
      (∀ {L : List Bool → Bool}, PSPACE_ATISP L →
        ∃ C_t e_t C_s e_s : ℕ,
          PerfectCompletenessIPTimeSpace
            (fun n => C_t * 2 ^ (e_t * ((n + 1) ^ e_t + e_t)))
            (fun n => C_s * ((n + 1) ^ e_s + 1)) L)) ∧
    -- (2) Flagship Theorem 2: Optimal-prover optimality, DP upper bound & alternating simulation:
    (∀ {State Msg Coin : Type} [Fintype Msg] [Nonempty Msg] [Fintype Coin] [Nonempty Coin]
        (V : StreamingPublicCoinVerifier State Msg Coin),
      (∀ P : Prover Msg Coin, accProb V P ≤ optAccProb V) ∧
      (∃ P : Prover Msg Coin, accProb V P = optAccProb V) ∧
      ((2 : ℚ) / 3 ≤ optAccProb V ↔
        2 * (Fintype.card Coin) ^ V.rounds ≤ 3 * optAccNum V V.rounds V.initState) ∧
      optAccWork V V.rounds ≤ (Fintype.card Msg * Fintype.card Coin + 1) ^ V.rounds ∧
      ((ipSimATM V).eval (ipSimDepth (Fintype.card Coin) V.rounds)
          (.eval V.rounds V.initState ((2 * (Fintype.card Coin) ^ V.rounds + 2) / 3)) = true ↔
        (2 : ℚ) / 3 ≤ optAccProb V)) ∧
    -- (3) Three Sharpness Contrasts:
    ((∀ c k : ℕ,
        ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
          ∀ (p : ℕ) [Fact p.Prime], p ≤ c * (t + 1) ^ k →
            (1 : ℚ) < ((iterSquarePoly t (Polynomial.X : Polynomial (ZMod p))).natDegree : ℚ) /
              (p : ℚ)) ∧
      (coeffsToPoly zmod2CheatingCoeffs ≠ 0 ∧
        accProb (zeroTestVerifier 2 2) (fun _ => zmod2CheatingCoeffs) = 1) ∧
      (∀ {State : Type} [Fintype State] (δ : State → State) (s₀ : State)
          (accept : State → Bool) (spaceBits t : ℕ),
        Fintype.card State ≤ 2 ^ spaceBits →
        (∀ t' : ℕ, t' < t → accept (runAuto δ s₀ t') ≠ accept (runAuto δ s₀ t)) →
        t ≤ Fintype.card State ∧ Nat.clog 2 t ≤ spaceBits)) ∧
    -- (4) Five Executable `decide` Witnesses (plus rational probability corollaries):
    (((Finset.univ.filter fun r : ZMod 7 =>
          evalCoeffs zmod7CheatLineCoeffs r =
            zmod7BilinearPred (linePt zmod7LeftPt zmod7RightPt r)).card ≤ 2) ∧
      accProb witnessVal2ZMod11Verifier witnessVal2HonestProver = 1 ∧
      (∀ x : ZMod 2, x ^ 2 - x = 0) ∧
      optAccProb witnessTwoRoundVerifier = (3 : ℚ) / 4 ∧
      unpackBits 6 2 (by omega) (packBits 6 2 witnessSixBitCfg) = witnessSixBitCfg) ∧
    -- (5) Five Live Public `PNP` Bridges (`CKS`, `SelfReduciblePSPACE`, `AM`, `DFA`, `GrandBarrier`):
    ((∀ {m D : ℕ} (M : BinaryAltMachine m D) (t : ℕ) (c : Cfg m D),
        (toCKSATM M).eval t c = M.val t c) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        (qbfFL93Machine qs f).val qs.length (qbfFL93Machine qs f).init =
          PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
      (∀ {L : PNP.BinaryMachine.Word → Bool},
        PNP.MerlinArthurProofSystems.InBM_AM L →
          ∃ (A : PNP.MerlinArthurProofSystems.AMProofSystem L) (cw kw : ℕ),
            ∀ x : PNP.BinaryMachine.Word,
              let V := amToStreamingVerifier A x (cw * (x.length + 1) ^ kw)
              (L x = true → ∃ P, (2 : ℚ) / 3 ≤ accProb V P) ∧
              (L x = false → ∀ P, accProb V P ≤ (1 : ℚ) / 3)) ∧
      (∀ (words : List (List Bool)),
        ∃ C_t e_t C_s : ℕ,
          PerfectCompletenessIPTimeSpace
            (fun n => C_t * (n + 2) ^ e_t)
            (fun n => C_s * (Nat.log 2 (n + 2) + 1))
            (fun x => decide (x ∈ words))) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (FFL.FirstOrder.Arithmetic.Peano ⊬
          PNP.OracleCounterexample.counterexampleWordwiseEqBstar))) := by
  have hB1 := fl93_bridge_cks_aptime_pspace_alogspace
  have hB3 := fl93_bridge_merlin_arthur_am
  have hB4 := fl93_bridge_finite_automata_regular
  have hB5 := fl93_bridge_grand_barrier_synthesis
  refine ⟨⟨fun hST hAT => fl93_atisp_subset_public_coin_ip hST hAT,
      fun hNC => fl93_nc_subset_ip_polylog_logspace hNC,
      fun hP => fl93_p_atisp_subset_ip_poly_logspace hP,
      fun hPS => fl93_pspace_atisp_subset_ip_exp_poly hPS⟩,
    fun V => fl93_ip_timespace_upper_bound V,
    ⟨fun c k => (fl93_unlinearized_degree_blowup c k).2.1,
      fl93_small_field_soundness_failure.2.1,
      fun δ s₀ acc sb t hc hd =>
        let h := fl93_step_counter_space_lower_bound δ s₀ acc sb t hc hd
        ⟨h.1, h.2.1⟩⟩,
    ⟨fl93_witness_zmod7_random_line.2.2.2.2,
      fl93_witness_val2_zmod11_prob_one,
      fl93_witness_zmod2_soundness_breakdown.1,
      fl93_witness_optAccProb_two_round_prob.1,
      fl93_witness_bit_packing_roundtrip.2⟩,
    ⟨hB1.1,
      fun qs f => qbfFL93Machine_val_eq_evalQBF qs f,
      fun hAM => by
        obtain ⟨A, cw, kw, h⟩ := hB3.1 hAM
        exact ⟨A, cw, kw, fun x => ⟨(h x).2.2.1, (h x).2.2.2⟩⟩,
      hB4.1,
      ⟨hB5.2.2.1.2, hB5.2.2.2.1.2.2.2.2.2.2⟩⟩⟩

end PNP.IPAltTimeSpaceFortnowLund93Atlas
