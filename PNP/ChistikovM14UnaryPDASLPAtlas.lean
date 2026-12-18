/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ChistikovM14UnaryPDASLPCore
import PNP.ChistikovM14DPNormalizationCore
import PNP.ChistikovM14TranslationTheorem
import PNP.ChistikovM14DecisionReductionsTheorem
import PNP.ChistikovM14UniversalityAndBoundsTheorem

/-!
# Unary Pushdown Automata and Straight-Line Programs: Master Atlas (Chistikov & Majumdar 2014)

Pure Core Lean 4 atlas (`0` direct external library imports) unifying the complete formalization
of Dmitry Chistikov and Rupak Majumdar, *"Unary Pushdown Automata and Straight-Line Programs"*
(*ICALP 2014*, Part II, LNCS 8573, pp. 146-157, `doi:10.1007/978-3-662-43951-7_13`; full 24-page
proof version `arXiv:1403.0509v1`, 2014), integrating all five core and theorem modules:

1. **Module 1 (`PNP.ChistikovM14UnaryPDASLPCore`):** `UnaryPDA`, `IsUDPDA`, normal-form `NormUDPDA`,
   `Claim 1` linear-size normalization (`<= 4 * m + 1`), non-empty `RootedSLP` and nullable
   `OptVar` wrappers, `IndicatorPair`, `Lemma 1` single-SLP UDPDA with non-final transitionless
   exit `qdone` (`[E5]`), and `Lemma 2` indicator-pair-to-UDPDA compilation (`[E3, P2-2]`).
2. **Module 2a (`PNP.ChistikovM14DPNormalizationCore`):** Transcript homomorphism `h3 o h2 o h1`,
   `Lemma 3` sentinel and junction compilation (`[E1]`), stack-opaque / edge runs, and DP status
   potential invariants (`<= 4 * n + 3`, `[E2]`).
3. **Module 2b (`PNP.ChistikovM14TranslationTheorem`):** `Lemma 4` DP rules `(R1)-(R4)` and bottom
   handling (`<= 6 * |Q| + 3`), `Theorem 1` bidirectional linear `UDPDA <-> IndicatorPair`
   translation (`<= 384 * m + 220`), `Section 7` exponential DFA bound (`<= 2^(384 * m + 221)`),
   linear CNF CFG bound (`<= 768 * m + 444`), and exponential succinctness separation on `{a^(2^k)}`.
4. **Module 3a (`PNP.ChistikovM14DecisionReductionsTheorem`):** `Proposition 1` finite-depth binary
   `ATM`-to-`UDPDA` emptiness/universality reductions (`[P2-1]`), `Theorem 2` compressed membership
   `<->` `SLPQuery` (`[E3]`), and `Theorem 3` `Nat.gcd` reduction to 3 `RootedSLP Bool` equalities.
5. **Module 3b (`PNP.ChistikovM14UniversalityAndBoundsTheorem`):** Self-contained Lohrey-word
   `Theorem 4` (`SubsetSum -> not CompSLPBin`, `[P2-3]`) and `CompSLPOrder R` dichotomy,
   `Proposition 2` partial-word matching, `Theorem 5` `UDPDA` inclusion hardness and exponential
   small-witness bound (`[E5]`), `Lemma 5` `GenSubsetSum -> IntExpr` universality (`[E4]`),
   `Theorem 6` `UnaryPDA` universality, and `Corollary 1` equivalence/inclusion corollaries.
6. **Module 4 (`PNP.ChistikovM14UnaryPDASLPAtlas`):** Constructive negative-control and defect
   witnesses `[ChistikovM14-E1..E5]` and `[ChistikovM14-P2-1..P2-3]`, plus `ChistikovM14PaperBundle`
   and `chistikovM14_master_atlas`.
-/

set_option autoImplicit false

namespace PNP.ChistikovM14UnaryPDASLPAtlas

open PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
open PNP.RS59FiniteAutomataCore
open PNP.CS63DyckAndCFGCore
open PNP.CKSAlternatingTMCore
open PNP.ChistikovM14UnaryPDASLPCore
open PNP.ChistikovM14DPNormalizationCore
open PNP.ChistikovM14TranslationTheorem
open PNP.ChistikovM14DecisionReductionsTheorem
open PNP.ChistikovM14UniversalityAndBoundsTheorem

/-! ## Section 1: Transcript, SLP, and Reduction Defect Controls (`[ChistikovM14-E1..E5]`) -/

/-- Transcript SLP encoding `0 |-> [.f]`, `1 |-> [.a]` for the `[ChistikovM14-E1]` missing-sentinel
witness `L = {eps}`. -/
def e1MissingSentinelSLP : SLP HistSym :=
  (SLP.pushTerm (SLP.pushTerm (SLP.empty HistSym) .f).1 .a).1

/-- Transcript SLP encoding `0 |-> [.f]`, `1 |-> [.a]`, `2 |-> [.f, .a]` for the `[ChistikovM14-E1]`
Junction Case 1 (`f` prefix + `a` suffix) witness. -/
def e1JunctionCase1SLP : SLP HistSym :=
  (SLP.pushConcat e1MissingSentinelSLP 0 1 (by decide) (by decide)).1

private theorem countA_repeat_fa (n : Nat) :
    countA (ChistikovM14DPNormalizationCore.repeatList [HistSym.f, HistSym.a] n) = n := by
  rw [countA_repeatList]
  have h1 : countA [HistSym.f, HistSym.a] = 1 := rfl
  rw [h1, Nat.mul_one]

private theorem hasFAtCount_repeat_fa (n : Nat) :
    HasFAtCount (ChistikovM14DPNormalizationCore.repeatList [HistSym.f, HistSym.a] (n + 1)) n := by
  refine Exists.intro (ChistikovM14DPNormalizationCore.repeatList [HistSym.f, HistSym.a] n)
    (Exists.intro [HistSym.a] (And.intro ?_ (countA_repeat_fa n)))
  rw [ChistikovM14DPNormalizationCore.repeatList, List.append_assoc]
  rfl

private theorem mem_repeat_a_ne_f :
    forall m : Nat, Not (Membership.mem (ChistikovM14DPNormalizationCore.repeatList [HistSym.a] m) HistSym.f)
  | 0, h => by cases h
  | k + 1, h => by
    change Membership.mem (ChistikovM14DPNormalizationCore.repeatList [HistSym.a] k ++ [HistSym.a])
      HistSym.f at h
    rcases List.mem_append.mp h with hl | hr
    . exact mem_repeat_a_ne_f k hl
    . cases List.mem_singleton.mp hr

/-- **Erratum `[ChistikovM14-E1]` Controls (`Lemma 3`):**
1. Reuses `e1_sentinel_refutation_witness` (`applyH1` non-associativity and epsilon-loop `([a], [f])`).
2. Missing sentinel `a` on `L = {eps}` (`pref = [f], loop = [a]`): literal `evalMix (applyH1 [f, a])`
   yields `[false]` (losing `c_0 = 1`), whereas repaired `lemma3_trans_to_char` accepts `0` and
   rejects all `n >= 1`.
3. Missing `a^{-1}` in Junction Case 1 on `(pref = eps, loop = [f, a])`: literal `(f^{-1} T'') ++ [1]`
   yields `[MixSym.a, MixSym.b1]` (`[false, true]`, failing at `0`), whereas repaired
   `lemma3_trans_to_char` accepts every `n : Nat` (`1^omega`). -/
theorem chistikovM14_e1_controls :
    (let G0 : SLP HistSym := (SLP.pushTerm (SLP.pushTerm (SLP.empty HistSym) .a).1 .f).1
     let ip0 := (lemma3_trans_to_char G0 (some 0) (some 1) (by decide) (by decide)).1
     Not (ip0.Accepts 0) /\ ip0.Accepts 1 /\ Not (ip0.Accepts 2) /\
     Ne (applyH1 ([HistSym.a, HistSym.f] ++ [HistSym.a]))
       ((applyH1 [HistSym.a, HistSym.f]).dropLast ++ [MixSym.b1] ++ (applyH1 [HistSym.a]).tail)) /\
    (evalMix (applyH1 [HistSym.f, HistSym.a]) = [false] /\
     let ip1 := (lemma3_trans_to_char e1MissingSentinelSLP (some 0) (some 1) (by decide) (by decide)).1
     ip1.Accepts 0 /\ forall n : Nat, 1 <= n -> Not (ip1.Accepts n)) /\
    (evalMix [MixSym.a, MixSym.b1] = [false, true] /\
     let ip2 := (lemma3_trans_to_char e1JunctionCase1SLP none (some 2) trivial (by decide)).1
     forall n : Nat, ip2.Accepts n) := by
  refine And.intro e1_sentinel_refutation_witness (And.intro (And.intro rfl ?_) (And.intro rfl ?_))
  . dsimp only
    have hsp := (lemma3_trans_to_char e1MissingSentinelSLP (some 0) (some 1) (by decide) (by decide)).2.2
    have h0f : OptVar.eval e1MissingSentinelSLP (some 0) = [HistSym.f] := rfl
    have h1a : OptVar.eval e1MissingSentinelSLP (some 1) = [HistSym.a] := rfl
    refine And.intro ((hsp 0).mpr (Exists.intro 0 (Exists.intro [] (Exists.intro [] (And.intro rfl rfl)))))
      (fun n hn ha => ?_)
    have hspw := (hsp n).mp ha
    cases hspw with | intro m hmw =>
    cases hmw with | intro u hmw =>
    cases hmw with | intro v hmw =>
    have heq := hmw.1
    have hcu := hmw.2
    rw [h0f, h1a] at heq
    cases u with
    | nil =>
      have hcz : countA ([] : List HistSym) = 0 := rfl
      rw [hcz] at hcu
      omega
    | cons x xs =>
      simp only [List.cons_append, List.nil_append] at heq
      have htail : ChistikovM14DPNormalizationCore.repeatList [HistSym.a] m = xs ++ [HistSym.f] ++ v :=
        (List.cons.inj heq).2
      have hfmem : Membership.mem (ChistikovM14DPNormalizationCore.repeatList [HistSym.a] m) HistSym.f := by
        rw [htail]
        exact List.mem_append_left v (List.mem_append_right xs List.mem_cons_self)
      exact mem_repeat_a_ne_f m hfmem
  . dsimp only
    intro n
    have hsp := (lemma3_trans_to_char e1JunctionCase1SLP none (some 2) trivial (by decide)).2.2
    have hn_eval : OptVar.eval e1JunctionCase1SLP none = [] := rfl
    have h2_eval : OptVar.eval e1JunctionCase1SLP (some 2) = [HistSym.f, HistSym.a] := rfl
    refine (hsp n).mpr (Exists.intro (n + 1) ?_)
    rw [hn_eval, h2_eval, List.nil_append]
    exact hasFAtCount_repeat_fa n

/-- Single-state `.pop` `NormUDPDA` accepting only `eps` (`[ChistikovM14-E2]` witness). -/
def e2PopNormPDA : NormUDPDA (Fin 1) Bool where
  bot := false
  start := 0
  accept := fun _ => true
  kind := fun _ => .pop
  readsA := fun _ => false
  transInt := fun q => q
  transPush := fun q => (q, true)
  transPop := fun q _ => q
  push_ne_bot := fun _ _ => by simp

private theorem e2PopNormPDA_readCount_zero (c : Prod (Fin 1) (List Bool)) :
    forall k : Nat, e2PopNormPDA.readCount c k = 0
  | 0 => rfl
  | k + 1 => by
    unfold NormUDPDA.readCount
    have hr : e2PopNormPDA.readsA c.1 = false := rfl
    rw [hr]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    exact e2PopNormPDA_readCount_zero (e2PopNormPDA.step c) k

/-- **Erratum `[ChistikovM14-E2]` Controls (`OptVar` Empty-String Elimination):**
1. On `e2PopNormPDA`, `(dpInitState e2PopNormPDA).status 0 = .exit 0 none`, where `OptVar.eval
   dpInitSLP none = []` and `DPStatus.Valid` holds, while every rule variable in any `SLP HistSym`
   has length `>= 1`.
2. `optConcat dpInitSLP none (some 0)` preserves `size = 3` and evaluates to `[HistSym.f]`.
3. `lemma4_norm_udpda_to_trans e2PopNormPDA` yields valid `(G, pref, loop)` of size `<= 9`
   matching `e2PopNormPDA.Accepts 0` and `Not (e2PopNormPDA.Accepts 1)`. -/
theorem chistikovM14_e2_controls :
    ((dpInitState e2PopNormPDA).status 0 = .exit 0 none /\
     OptVar.eval dpInitSLP none = [] /\
     DPStatus.Valid e2PopNormPDA dpInitSLP 0 (.exit 0 none) /\
     (optConcat dpInitSLP none (some 0) trivial (by decide)).1.size = 3 /\
     OptVar.eval (optConcat dpInitSLP none (some 0) trivial (by decide)).1
       (optConcat dpInitSLP none (some 0) trivial (by decide)).2 = [HistSym.f] /\
     (forall (G : SLP HistSym) (i : Nat), i < G.size -> 1 <= (G.evalVar i).length)) /\
    (Exists (fun G : SLP HistSym => Exists (fun pref : OptVar => Exists (fun loop : OptVar =>
      G.size <= 9 /\ OptVar.Valid G pref /\ OptVar.Valid G loop /\
      (forall n : Nat, e2PopNormPDA.Accepts n <->
        Exists (fun m : Nat =>
          HasFAtCount
            (OptVar.eval G pref ++ ChistikovM14DPNormalizationCore.repeatList (OptVar.eval G loop) m) n))))) /\
     e2PopNormPDA.Accepts 0 /\ Not (e2PopNormPDA.Accepts 1)) := by
  refine And.intro (And.intro rfl (And.intro rfl (And.intro ((dpInitState e2PopNormPDA).valid 0)
    (And.intro rfl (And.intro rfl ?_))))) ?_
  . intro G i hi
    rw [G.evalVar_length_eq_varLen i]
    exact G.varLen_pos hi
  . refine And.intro ?_ (And.intro ?_ ?_)
    . cases lemma4_norm_udpda_to_trans e2PopNormPDA with | intro G hG =>
      cases hG with | intro pref hP =>
      cases hP with | intro loop hL =>
      exact Exists.intro G (Exists.intro pref (Exists.intro loop (And.intro (by simpa using hL.1)
        (And.intro hL.2.1 (And.intro hL.2.2.1 hL.2.2.2)))))
    . exact Exists.intro 0 (And.intro (e2PopNormPDA_readCount_zero _ 0) rfl)
    . intro h
      cases h with
      | intro k hk =>
        rw [e2PopNormPDA_readCount_zero] at hk
        cases hk.1

private def boolPairSLP : SLP Bool :=
  let g0 := (SLP.empty Bool).pushTerm true
  let g1 := g0.1.pushTerm false
  (g1.1.pushConcat 0 1 (by decide) (by decide)).1

private def boolPairRootedSLP : RootedSLP Bool where
  slp := boolPairSLP
  root := 2
  root_lt := by decide

/-- Unrolled periodic `IndicatorPair` `(P' = [true, false], P'' = [true, false])` repairing the
empty-prefix `(eps, [true, false])` representation (`[ChistikovM14-E3]`). -/
def e3PeriodicIP : IndicatorPair where
  pref := boolPairRootedSLP
  loop := boolPairRootedSLP

/-- Unit-prefix `IndicatorPair` `(P' = [true], P'' = [false])` witnessing the `n < |P'|` vs
`|P'| <= n` boundary (`[ChistikovM14-E3]`). -/
def e3UnitPrefIP : IndicatorPair where
  pref := unitBoolRootedSLP true
  loop := unitBoolRootedSLP false

/-- **Erratum `[ChistikovM14-E3]` Controls (`Lemma 2` & `Theorem 2` Empty-Prefix / `Nat` Subtraction):**
1. For `P' = []`, naive `Nat` boundary `0 <= ([] : List Bool).length - 1` holds (`True`) with
   `[][0]? = none`, whereas strict `0 < ([] : List Bool).length` fails (`False`).
2. Unrolled `e3PeriodicIP` has `1 <= e3PeriodicIP.pref.eval.length`, size `6`, accepts `{2k}`,
   and satisfies `ipQueryHeavyPath e3PeriodicIP n = true <-> n % 2 = 0` for all `n`.
3. `e3UnitPrefIP` separates the `n < 1` and `1 <= n` branches in `ipQueryHeavyPath` and
   `theorem2_slp_query_to_udpda (unitBoolRootedSLP true)` accepts `0` and rejects `1`. -/
theorem chistikovM14_e3_controls :
    ((0 <= ([] : List Bool).length - 1) /\ Not (0 < ([] : List Bool).length) /\ ([] : List Bool)[0]? = none) /\
    (1 <= e3PeriodicIP.pref.eval.length /\ e3PeriodicIP.size = 6 /\
     e3PeriodicIP.Accepts 0 /\ Not (e3PeriodicIP.Accepts 1) /\
     e3PeriodicIP.Accepts 2 /\ Not (e3PeriodicIP.Accepts 3) /\
     forall n : Nat, ipQueryHeavyPath e3PeriodicIP n = true <-> n % 2 = 0) /\
    (ipQueryHeavyPath e3UnitPrefIP 0 = true /\ ipQueryHeavyPath e3UnitPrefIP 1 = false /\
     ipQueryHeavyPath e3UnitPrefIP 2 = false /\
     Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
       Exists (fun A : UnaryPDA Q (Option Bool) =>
         IsUDPDA A /\ pdaSize A <= 117 /\ A.Accepts 0 /\ Not (A.Accepts 1)))))) := by
  refine And.intro (And.intro (by decide) (And.intro (by decide) rfl)) (And.intro ?_ ?_)
  . have hlen : e3PeriodicIP.pref.eval = [true, false] := rfl
    have hloop : e3PeriodicIP.loop.eval = [true, false] := rfl
    have hq : forall n : Nat, ipQueryHeavyPath e3PeriodicIP n = true <-> n % 2 = 0 := by
      intro n
      rw [ipQueryHeavyPath_eq_true_iff]
      unfold IndicatorPair.Accepts IndicatorPair.charAt
      rw [hlen, hloop]
      change (if n < 2 then ([true, false] : List Bool)[n]!
        else ([true, false] : List Bool)[(n - 2) % 2]!) = true <-> n % 2 = 0
      by_cases hn : n < 2
      . rcases n with _ | _ | k
        . simp
        . simp
        . omega
      . have hmod : (n - 2) % 2 = n % 2 := by omega
        simp only [hn, ite_false, hmod]
        have hmodlt : n % 2 < 2 := Nat.mod_lt n (by decide)
        cases hm : n % 2 with
        | zero => simp
        | succ k =>
          have hk : k = 0 := by omega
          subst hk
          simp
    refine And.intro e3PeriodicIP.pref.length_pos (And.intro rfl
      (And.intro (by unfold IndicatorPair.Accepts; decide)
        (And.intro (by unfold IndicatorPair.Accepts; decide)
          (And.intro (by unfold IndicatorPair.Accepts; decide)
            (And.intro (by unfold IndicatorPair.Accepts; decide) hq)))))
  . refine And.intro rfl (And.intro rfl (And.intro rfl ?_))
    cases theorem2_slp_query_to_udpda (unitBoolRootedSLP true) with | intro Q hQ =>
    cases hQ with | intro hF hQ =>
    cases hQ with | intro hD hQ =>
    cases hQ with | intro A hA =>
    have hdet := hA.1; have hsz := hA.2.1; have hacc := hA.2.2
    have hsz1 : (unitBoolRootedSLP true).size = 1 := rfl
    have h0 : SLPQuery (unitBoolRootedSLP true) 0 := And.intro (by decide) rfl
    refine Exists.intro Q (Exists.intro hF (Exists.intro hD (Exists.intro A
      (And.intro hdet (And.intro (by omega) (And.intro ((hacc 0).mpr h0) (fun h => ?_)))))))
    have hq := (hacc 1).mp h
    have hlt := hq.1
    change 1 < ([true] : List Bool).length at hlt
    simp at hlt

/-- Zero-target `GenSubsetSumInstance` (`u = [2], v = [2], target = 0`) refuting literal
`[0, t - 1]` subtraction in `Lemma 5` (`[ChistikovM14-E4]`). -/
def e4ZeroTargetInst : GenSubsetSumInstance where
  u := [2]
  v := [2]
  target := 0

/-- Non-constant `.iter` expression separating `evalSet` from scalar `evalSetScalar` (`[ChistikovM14-E4]`). -/
def e4IterNonConst : IntExpr :=
  IntExpr.iter (IntExpr.union (IntExpr.const 2) (IntExpr.const 3))

/-- Doubled union expression verifying `S(E * 2) = S(E + E)` rather than `{2 * s}` (`[ChistikovM14-E4]`). -/
def e4DoubleUnion : IntExpr :=
  IntExpr.double (IntExpr.union (IntExpr.const 1) (IntExpr.const 2))

private theorem list_sum_mod5 (l : List Nat) (hl : forall x : Nat, Membership.mem l x -> x = 5) :
    l.sum % 5 = 0 := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    have hz : z = 5 := hl z List.mem_cons_self
    have hzs : zs.sum % 5 = 0 := ih (fun x hx => hl x (List.mem_cons_of_mem z hx))
    rw [List.sum_cons, hz]
    omega

private theorem intRangeZero1_le {x : Nat} (hx : (intRangeZero 1).evalSet x) : x <= 1 := by
  rw [intRangeZero] at hx
  cases hx with
  | inl h0 =>
    have h0' : x = 0 := h0
    omega
  | inr h1 =>
    have h1' : x = 1 := h1
    omega

private theorem intRangeZero3_le {x : Nat} (hx : (intRangeZero 3).evalSet x) : x <= 3 := by
  rw [intRangeZero] at hx
  cases hx with | intro s1 hx1 => cases hx1 with | intro s2 hx2 =>
  have hs1 := hx2.1
  have hs2 := hx2.2.1
  have hsum := hx2.2.2
  cases hs1 with | intro a ha1 => cases ha1 with | intro b ha2 =>
  have ha1' := intRangeZero1_le ha2.1
  have hb1' := intRangeZero1_le ha2.2.1
  have hs2' : s2 = 0 \/ s2 = 1 := hs2
  omega

private theorem badRem5_0_bounds {s2 : Nat} (hs2 : (badRemExpr 5 0 (by decide)).evalSet s2) :
    1 <= s2 /\ s2 <= 4 := by
  unfold badRemExpr at hs2
  simp only [ite_true] at hs2
  unfold intRange at hs2
  dsimp only [IntExpr.evalSet] at hs2
  cases hs2 with | intro a hs2' => cases hs2' with | intro b hb =>
  have ha1 : a = 1 := hb.1
  have hb3 := intRangeZero3_le hb.2.1
  have hab := hb.2.2
  omega

/-- **Erratum `[ChistikovM14-E4]` Controls (`Lemma 5` & `IntExpr` Semantics):**
1. On `e4ZeroTargetInst`, `Not (GenSubsetSumHolds e4ZeroTargetInst)` (`y = [true]` gives sum `>= 2`),
   `genSSModulo e4ZeroTargetInst = 5`, naive `intRange 0 (0 - 1)` accepts `0`, whereas repaired
   `badRemExpr 5 0 _` rejects `0`, and `genSSExpr e4ZeroTargetInst` rejects `5` (non-universal).
2. `e4IterNonConst.ConstIterOnly = false`, `e4IterNonConst.evalSet 5` holds (`2 + 3 = 5`), yet
   `Not (e4IterNonConst.evalSetScalar 5)`.
3. `e4DoubleUnion.evalSet 3` holds (`1 + 2 = 3`, matching `E + E`) while no `s` satisfies `3 = 2 * s`.
4. `(genSSExpr e4ZeroTargetInst).ConstIterOnly = true`, so `evalSet` and `evalSetScalar` coincide. -/
theorem chistikovM14_e4_controls :
    (Not (GenSubsetSumHolds e4ZeroTargetInst) /\ genSSModulo e4ZeroTargetInst = 5 /\
     (IntExpr.union (intRange 0 (0 - 1)) (intRange 1 4)).evalSet 0 /\
     Not ((badRemExpr 5 0 (by decide)).evalSet 0) /\
     Not ((genSSExpr e4ZeroTargetInst).evalSet 5) /\
     Not ((genSSExpr e4ZeroTargetInst).IsUniversal)) /\
    (e4IterNonConst.ConstIterOnly = false /\ e4IterNonConst.evalSet 5 /\
     Not (e4IterNonConst.evalSetScalar 5)) /\
    (e4DoubleUnion.evalSet 3 /\
     (IntExpr.add (.union (.const 1) (.const 2)) (.union (.const 1) (.const 2))).evalSet 3 /\
     Not (Exists (fun s : Nat => (IntExpr.union (.const 1) (.const 2)).evalSet s /\ 3 = 2 * s))) /\
    ((genSSExpr e4ZeroTargetInst).ConstIterOnly = true /\
     forall n : Nat, (genSSExpr e4ZeroTargetInst).evalSet n <->
       (genSSExpr e4ZeroTargetInst).evalSetScalar n) := by
  have hnot_gss : Not (GenSubsetSumHolds e4ZeroTargetInst) := by
    intro h
    cases h [true] rfl with | intro x hx =>
    have hv : innerProd [true] e4ZeroTargetInst.v = 2 := rfl
    have ht : e4ZeroTargetInst.target = 0 := rfl
    have hsum := hx.2
    rw [hv, ht] at hsum
    omega
  have hnot_univ : Not ((genSSExpr e4ZeroTargetInst).IsUniversal) := fun hu =>
    hnot_gss ((lemma5_genSubsetSum_to_intExpr_univ e4ZeroTargetInst).1.mp hu)
  have hnot_5 : Not ((genSSExpr e4ZeroTargetInst).evalSet 5) := by
    intro h5
    have hhi : Not ((IntExpr.add (IntExpr.const (2 ^ e4ZeroTargetInst.v.length * genSSModulo e4ZeroTargetInst))
        (IntExpr.iter (IntExpr.const 1))).evalSet 5) := by
      intro hhi0
      cases hhi0 with | intro s1 hhi1 => cases hhi1 with | intro s2 hhi2 =>
      have hs1 := hhi2.1
      have hsum := hhi2.2.2
      have hm : genSSModulo e4ZeroTargetInst = 5 := rfl
      rw [hm] at hs1
      change s1 = 2 ^ 1 * 5 at hs1
      omega
    have hrem : Not ((IntExpr.add (IntExpr.iter (IntExpr.const (genSSModulo e4ZeroTargetInst)))
        (badRemExpr (genSSModulo e4ZeroTargetInst) e4ZeroTargetInst.target (by decide))).evalSet 5) := by
      intro hrem0
      cases hrem0 with | intro s1 hrem1 => cases hrem1 with | intro s2 hrem2 =>
      have hs1 := hrem2.1
      have hs2 := hrem2.2.1
      have hsum := hrem2.2.2
      cases hs1 with | intro xs hxs =>
      have hmod0 : xs.sum % 5 = 0 := list_sum_mod5 xs hxs.1
      have hseq : s1 = xs.sum := hxs.2
      have ht : e4ZeroTargetInst.target = 0 := rfl
      have hm : genSSModulo e4ZeroTargetInst = 5 := rfl
      have hs2' : (badRemExpr 5 0 (by decide)).evalSet s2 := hs2
      have hb : 1 <= s2 /\ s2 <= 4 := badRem5_0_bounds hs2'
      omega
    cases h5 with
    | inl h5l =>
      cases h5l with
      | inl hhi5 => exact hhi hhi5
      | inr hrem5 => exact hrem hrem5
    | inr hee5 =>
      cases hee5 with | intro sv hee1 => cases hee1 with | intro su hee2 =>
      have hsv := hee2.1; have hsu := hee2.2.1; have hsum := hee2.2.2
      cases hsv with | intro a1 hsv1 => cases hsv1 with | intro b1 hsv2 =>
      have ha1 := hsv2.1; have hb1v : b1 = 0 := hsv2.2.1; have hab1 := hsv2.2.2
      have ha1v : a1 = 0 \/ a1 = 7 := ha1
      cases hsu with | intro c1 hsu1 => cases hsu1 with | intro d1 hsu2 =>
      have hc1 := hsu2.1; have hd1v : d1 = 0 := hsu2.2.1; have hcd1 := hsu2.2.2
      have hc1v : c1 = 0 \/ c1 = 2 := hc1
      omega
  refine And.intro (And.intro hnot_gss (And.intro rfl (And.intro ?_ (And.intro ?_
    (And.intro hnot_5 hnot_univ))))) (And.intro (And.intro rfl (And.intro ?_ ?_))
    (And.intro (And.intro ?_ (And.intro ?_ ?_))
      (And.intro (genSSExpr_constIterOnly e4ZeroTargetInst)
        (intExpr_evalSet_eq_scalar_of_constIterOnly (genSSExpr e4ZeroTargetInst)
          (genSSExpr_constIterOnly e4ZeroTargetInst)))))
  . exact Or.inl (Exists.intro 0 (Exists.intro 0 (And.intro rfl (And.intro (by rw [intRangeZero]; rfl) rfl))))
  . intro h0
    have hb := badRem5_0_bounds h0
    omega
  . refine Exists.intro [2, 3] (And.intro ?_ rfl)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    . exact Or.inl rfl
    . rw [List.mem_singleton.mp hx']
      exact Or.inr rfl
  . intro hsc
    cases hsc with | intro k hsc1 => cases hsc1 with | intro s hsc2 =>
    have hks := hsc2.2
    cases hsc2.1 with
    | inl h2 =>
      have : s = 2 := h2
      subst this
      omega
    | inr h3 =>
      have : s = 3 := h3
      subst this
      omega
  . exact Exists.intro 1 (Exists.intro 2 (And.intro (Or.inl rfl) (And.intro (Or.inr rfl) rfl)))
  . exact Exists.intro 1 (Exists.intro 2 (And.intro (Or.inl rfl) (And.intro (Or.inr rfl) rfl)))
  . intro hmul0
    cases hmul0 with | intro s hmul1 =>
    have hmul := hmul1.2
    cases hmul1.1 with
    | inl h1 => have : s = 1 := h1; subst this; omega
    | inr h2 => have : s = 2 := h2; subst this; omega

/-- **Erratum `[ChistikovM14-E5]` Controls (`Lemma 1` Sink & `Theorem 5` Inclusion Direction):**
1. On single-bit `unitBoolRootedSLP true` (`[true]`), `lemma1_slp_to_pda` yields a `UDPDA` `A` of size
   `<= 30` with non-final transitionless `qdone` (`A.accept qdone = false`, zero outgoing moves)
   accepting `a^1` (`A.Accepts 1`, rejecting `0` and `2`), repairing the paper's sink overwrite.
2. On `P1 = [true]` and `P2 = [false]`, compiling `(P_i, [false])` yields `A1, A2` with
   `Not (A1.LangSubset A2)` witnessed by `0 in L(A1) \ L(A2)` while `L(A2) \ L(A1)` is empty. -/
theorem chistikovM14_e5_controls :
    (Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun A : UnaryPDA Q (Option Bool) => Exists (fun qdone : Q =>
        IsUDPDA A /\ pdaSize A <= 30 /\
        A.accept qdone = false /\
        (forall stk b c2, ValidStack A.bot stk -> Not (A.Step (qdone, stk) b c2)) /\
        A.Steps (A.start, [A.bot]) 1 (qdone, [A.bot]) /\
        Not (A.Accepts 0) /\ A.Accepts 1 /\ Not (A.Accepts 2))))))) /\
    (Exists (fun Q1 : Type => Exists (fun (_ : Fintype Q1) => Exists (fun (_ : DecidableEq Q1) =>
      Exists (fun A1 : UnaryPDA Q1 (Option Bool) =>
      Exists (fun Q2 : Type => Exists (fun (_ : Fintype Q2) => Exists (fun (_ : DecidableEq Q2) =>
      Exists (fun A2 : UnaryPDA Q2 (Option Bool) =>
        IsUDPDA A1 /\ IsUDPDA A2 /\
        Not (A1.LangSubset A2) /\
        (A1.Accepts 0 /\ Not (A2.Accepts 0)) /\
        (forall n : Nat, Not (A2.Accepts n /\ Not (A1.Accepts n)))))))))))) := by
  constructor
  . cases lemma1_slp_to_pda (unitBoolRootedSLP true) with | intro Q hQ =>
    cases hQ with | intro hF hQ =>
    cases hQ with | intro hD hQ =>
    cases hQ with | intro A hQ =>
    cases hQ with | intro qdone hR =>
    have hdet := hR.1; have hsz := hR.2.1; have haccq := hR.2.2.2.1
    have hno := hR.2.2.2.2.1; have hst := hR.2.2.2.2.2.1; have hlang := hR.2.2.2.2.2.2
    have hlen : (unitBoolRootedSLP true).eval.length = 1 := rfl
    have hsz1 : (unitBoolRootedSLP true).size = 1 := rfl
    refine Exists.intro Q (Exists.intro hF (Exists.intro hD (Exists.intro A (Exists.intro qdone
      (And.intro hdet (And.intro (by omega) (And.intro haccq (And.intro hno (And.intro (by rw [hlen] at hst; exact hst)
        (And.intro ?_ (And.intro ((hlang 1).mpr (And.intro (Nat.le_refl 1) (And.intro (Nat.le_refl 1) rfl)))
          ?_)))))))))))
    . intro h0
      have := (hlang 0).mp h0
      omega
    . intro h2
      have := (hlang 2).mp h2
      rw [hlen] at this
      omega
  . cases lemma2_ip_to_udpda { pref := unitBoolRootedSLP true, loop := unitBoolRootedSLP false } with
    | intro Q1 h1 => cases h1 with | intro hF1 h1 => cases h1 with | intro hD1 h1 =>
    cases h1 with | intro A1 h1 =>
    cases lemma2_ip_to_udpda { pref := unitBoolRootedSLP false, loop := unitBoolRootedSLP false } with
    | intro Q2 h2 => cases h2 with | intro hF2 h2 => cases h2 with | intro hD2 h2 =>
    cases h2 with | intro A2 h2 =>
    have hdet1 := h1.1; have hacc1 := h1.2.2
    have hdet2 := h2.1; have hacc2 := h2.2.2
    have ha10 : A1.Accepts 0 := (hacc1 0).mpr rfl
    have hnot_a2 : forall n : Nat, Not (A2.Accepts n) := by
      intro n ha
      have hc := (hacc2 n).mp ha
      unfold IndicatorPair.Accepts IndicatorPair.charAt at hc
      have hlen : (unitBoolRootedSLP false).eval = [false] := rfl
      simp only [hlen, List.length_singleton] at hc
      by_cases hn : n < 1
      . simp [hn] at hc
      . simp [hn] at hc
    have hnot_sub : Not (A1.LangSubset A2) := fun hs => hnot_a2 0 (hs 0 ha10)
    exact Exists.intro Q1 (Exists.intro hF1 (Exists.intro hD1 (Exists.intro A1
      (Exists.intro Q2 (Exists.intro hF2 (Exists.intro hD2 (Exists.intro A2
        (And.intro hdet1 (And.intro hdet2 (And.intro hnot_sub
          (And.intro (And.intro ha10 (hnot_a2 0)) (fun n h => hnot_a2 n h.1))))))))))))

/-! ## Section 2: Cold Phase-2 Falsification Controls (`[ChistikovM14-P2-1..P2-3]`) -/

/-- Existential-accepting `ATM (Fin 3)` (`0 = .exist -> [1 (.rej), 2 (.acc)]`) witnessing the
`[ChistikovM14-P2-1]` existential-accept stack-pop repair. -/
def p21ExistAcceptATM : ATM (Fin 3) where
  mode
    | 0 => .exist
    | 1 => .rej
    | 2 => .acc
  next
    | 0 => [1, 2]
    | 1 => []
    | 2 => []

/-- Existential-rejecting `ATM (Fin 2)` (`0 = .exist -> [1 (.rej), 1 (.rej)]`) witnessing the
`[ChistikovM14-P2-1]` existential-reject right-child stack-pop repair. -/
def p21ExistRejectATM : ATM (Fin 2) where
  mode
    | 0 => .exist
    | 1 => .rej
  next
    | 0 => [1, 1]
    | 1 => []

/-- Cyclic `ATM Unit` (`() = .exist -> [()]`) verifying that finite-depth compilation in
`prop1_atm_to_udpda` terminates cleanly on cyclic configuration graphs (`[ChistikovM14-P2-1]`). -/
def p21CyclicATM : ATM Unit where
  mode _ := .exist
  next _ := [()]

private theorem p21CyclicATM_eval (t : Nat) : p21CyclicATM.eval t () = false := by
  induction t with
  | zero => rfl
  | succ k ih =>
    unfold ATM.eval
    change List.any [()] (p21CyclicATM.eval k) = false
    rw [List.any_cons, List.any_nil, ih]
    rfl

/-- **Cold-P2 Control `[ChistikovM14-P2-1]` (`Proposition 1` DFS Stack Pops & Cyclic Compilation):**
1. Existential-accept backtrack pops stack `(some (nd, true))` cleanly (`L215-216` repair).
2. Existential-reject right-child completion pops stack cleanly instead of looping (`L228-229` repair).
3. `prop1_atm_to_udpda` compiles `p21ExistAcceptATM` (`Not A_emp.IsEmpty`, `A_univ.IsUniversal`),
   `p21ExistRejectATM` (`A_emp.IsEmpty`, `Not A_univ.IsUniversal`), and cyclic `p21CyclicATM`
   (`A_emp.IsEmpty`, `Not A_univ.IsUniversal` for every depth `T`). -/
theorem chistikovM14_p2_1_controls :
    (prop1Step? p21ExistAcceptATM 1 .acc
      (some ((0, Fin.mk 1 (by decide), Fin.mk 0 (by decide)), true)) = some (false, .acc, [])) /\
    (prop1Step? p21ExistRejectATM 1 .rej
      (some ((0, Fin.mk 1 (by decide), Fin.mk 0 (by decide)), true)) = some (false, .rej, [])) /\
    (Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun Gamma : Type => Exists (fun (_ : Fintype Gamma) => Exists (fun (_ : DecidableEq Gamma) =>
        Exists (fun A_emp : UnaryPDA Q Gamma => Exists (fun A_univ : UnaryPDA Q Gamma =>
          IsUDPDA A_emp /\ IsUDPDA A_univ /\ Not A_emp.IsEmpty /\ A_univ.IsUniversal))))))))) /\
    (Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun Gamma : Type => Exists (fun (_ : Fintype Gamma) => Exists (fun (_ : DecidableEq Gamma) =>
        Exists (fun A_emp : UnaryPDA Q Gamma => Exists (fun A_univ : UnaryPDA Q Gamma =>
          IsUDPDA A_emp /\ IsUDPDA A_univ /\ A_emp.IsEmpty /\ Not A_univ.IsUniversal))))))))) /\
    (forall T : Nat, Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun Gamma : Type => Exists (fun (_ : Fintype Gamma) => Exists (fun (_ : DecidableEq Gamma) =>
        Exists (fun A_emp : UnaryPDA Q Gamma => Exists (fun A_univ : UnaryPDA Q Gamma =>
          IsUDPDA A_emp /\ IsUDPDA A_univ /\
          pdaSize A_emp <= (Fintype.card Unit * ((T + 1) * (maxNextLen p21CyclicATM + 1)) + 4) *
            (2 * (Fintype.card Unit * ((T + 1) * (maxNextLen p21CyclicATM + 1))) + 1) /\
          A_emp.IsEmpty /\ Not A_univ.IsUniversal))))))))) := by
  refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro ?_ ?_)))
  . cases prop1_atm_to_udpda p21ExistAcceptATM 1 0 with | intro Q h =>
    cases h with | intro hF h => cases h with | intro hD h =>
    cases h with | intro G h => cases h with | intro hFG h => cases h with | intro hDG h =>
    cases h with | intro A_emp h => cases h with | intro A_univ h =>
    have hd1 := h.1; have hd2 := h.2.1; have hemp := h.2.2.2.2.1; have huniv := h.2.2.2.2.2.1
    have hev : p21ExistAcceptATM.eval 1 0 = true := rfl
    exact Exists.intro Q (Exists.intro hF (Exists.intro hD (Exists.intro G (Exists.intro hFG
      (Exists.intro hDG (Exists.intro A_emp (Exists.intro A_univ
        (And.intro hd1 (And.intro hd2 (And.intro (hemp.mpr hev) (huniv.mpr hev)))))))))))
  . cases prop1_atm_to_udpda p21ExistRejectATM 1 0 with | intro Q h =>
    cases h with | intro hF h => cases h with | intro hD h =>
    cases h with | intro G h => cases h with | intro hFG h => cases h with | intro hDG h =>
    cases h with | intro A_emp h => cases h with | intro A_univ h =>
    have hd1 := h.1; have hd2 := h.2.1; have hemp := h.2.2.2.2.1; have huniv := h.2.2.2.2.2.1
    have hev : p21ExistRejectATM.eval 1 0 = false := rfl
    refine Exists.intro Q (Exists.intro hF (Exists.intro hD (Exists.intro G (Exists.intro hFG
      (Exists.intro hDG (Exists.intro A_emp (Exists.intro A_univ
        (And.intro hd1 (And.intro hd2 (And.intro ?_ ?_))))))))))
    . intro n hacc
      have ht := hemp.mp (fun he => he n hacc)
      rw [hev] at ht
      cases ht
    . intro hu
      have ht := huniv.mp hu
      rw [hev] at ht
      cases ht
  . intro T
    cases prop1_atm_to_udpda p21CyclicATM T () with | intro Q h =>
    cases h with | intro hF h => cases h with | intro hD h =>
    cases h with | intro G h => cases h with | intro hFG h => cases h with | intro hDG h =>
    cases h with | intro A_emp h => cases h with | intro A_univ h =>
    have hd1 := h.1; have hd2 := h.2.1; have hsz1 := h.2.2.1
    have hemp := h.2.2.2.2.1; have huniv := h.2.2.2.2.2.1
    have hev := p21CyclicATM_eval T
    refine Exists.intro Q (Exists.intro hF (Exists.intro hD (Exists.intro G (Exists.intro hFG
      (Exists.intro hDG (Exists.intro A_emp (Exists.intro A_univ
        (And.intro hd1 (And.intro hd2 (And.intro hsz1 (And.intro ?_ ?_)))))))))))
    . intro n hacc
      have ht := hemp.mp (fun he => he n hacc)
      rw [hev] at ht
      cases ht
    . intro hu
      have ht := huniv.mp hu
      rw [hev] at ht
      cases ht

/-- Length-1 prefix indicator pair `([true], [false])` witnessing the `[ChistikovM14-P2-2]`
`Lemma 2` fresh-`q_init` repair (accepting `1 0 0 0 ...` rather than corrupted `1 1 1 1 ...`). -/
def p22UnitPrefIP : IndicatorPair :=
  e3UnitPrefIP

/-- **Cold-P2 Control `[ChistikovM14-P2-2]` (`Lemma 2` `|P'| = 1` Prefix & `Lemma 1` Sink):**
1. `p22UnitPrefIP` has `|P'| = 1` and `|P''| = 1`, and `lemma2_ip_to_udpda p22UnitPrefIP` produces a
   `UDPDA` `A` (`pdaSize A <= 117`) accepting `a^0` and rejecting every `a^n` for `1 <= n`.
2. `lemma1_slp_to_pda (unitBoolRootedSLP false)` yields `A'` (`pdaSize A' <= 30`) with
   non-final transitionless `qdone` (`A'.accept qdone = false`, zero transitions leaving `qdone`)
   and empty language. -/
theorem chistikovM14_p2_2_controls :
    (p22UnitPrefIP.pref.eval.length = 1 /\ p22UnitPrefIP.loop.eval.length = 1) /\
    (Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun A : UnaryPDA Q (Option Bool) =>
        IsUDPDA A /\ pdaSize A <= 117 /\
        A.Accepts 0 /\ forall n : Nat, 1 <= n -> Not (A.Accepts n)))))) /\
    (Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun A : UnaryPDA Q (Option Bool) => Exists (fun qdone : Q =>
        IsUDPDA A /\ pdaSize A <= 30 /\
        A.accept qdone = false /\
        (forall stk b c2, ValidStack A.bot stk -> Not (A.Step (qdone, stk) b c2)) /\
        forall n : Nat, Not (A.Accepts n))))))) := by
  refine And.intro (And.intro rfl rfl) (And.intro ?_ ?_)
  . cases lemma2_ip_to_udpda p22UnitPrefIP with | intro Q hQ =>
    cases hQ with | intro hF hQ => cases hQ with | intro hD hQ =>
    cases hQ with | intro A hA =>
    have hdet := hA.1; have hsz := hA.2.1; have hacc := hA.2.2
    have hszip : p22UnitPrefIP.size = 2 := rfl
    refine Exists.intro Q (Exists.intro hF (Exists.intro hD (Exists.intro A
      (And.intro hdet (And.intro (by omega) (And.intro ((hacc 0).mpr rfl) (fun n hn ha => ?_)))))))
    have hc := (hacc n).mp ha
    unfold IndicatorPair.Accepts IndicatorPair.charAt at hc
    have hlenP : p22UnitPrefIP.pref.eval.length = 1 := rfl
    have hnot : Not (n < p22UnitPrefIP.pref.eval.length) := by omega
    simp only [hnot, ite_false] at hc
    have hloop : p22UnitPrefIP.loop.eval = [false] := rfl
    rw [hloop, List.length_singleton, Nat.mod_one] at hc
    cases hc
  . cases lemma1_slp_to_pda (unitBoolRootedSLP false) with | intro Q hQ =>
    cases hQ with | intro hF hQ => cases hQ with | intro hD hQ =>
    cases hQ with | intro A hQ => cases hQ with | intro qdone hR =>
    have hdet := hR.1; have hsz := hR.2.1; have haccq := hR.2.2.2.1
    have hno := hR.2.2.2.2.1; have hlang := hR.2.2.2.2.2.2
    have hsz1 : (unitBoolRootedSLP false).size = 1 := rfl
    have hev : (unitBoolRootedSLP false).eval = [false] := rfl
    have hlen1 : ([false] : List Bool).length = 1 := rfl
    refine Exists.intro Q (Exists.intro hF (Exists.intro hD (Exists.intro A (Exists.intro qdone
      (And.intro hdet (And.intro (by omega) (And.intro haccq (And.intro hno (fun n ha => ?_)))))))))
    have hln := (hlang n).mp ha
    have hn1 := hln.1; have hn2 := hln.2.1; have hbit := hln.2.2
    rw [hev, hlen1] at hn2
    rw [hev] at hbit
    have hn1' : n = 1 := by omega
    subst hn1'
    cases hbit

/-- Over-sum `SubsetSumInstance` (`target = 5 > 3 = sum weights`) witnessing the `[ChistikovM14-P2-3]`
`t <= w.sum` guard in `lohreyCompSLPPair`. -/
def p23OverSumInst : SubsetSumInstance where
  weights := [1, 2]
  target := 5

/-- Trailing-zero YES-instance (`weights = [2, 0], target = 2`) exercising `gap = 0` in `lohreyList`
and `lohreyCompSLPPair` (`[ChistikovM14-P2-3]`). -/
def p23TrailingZeroYes : SubsetSumInstance where
  weights := [2, 0]
  target := 2

/-- Trailing-zero NO-instance (`weights = [2, 0], target = 1`) exercising `gap = 0` with `CompSLPBin`
true (`[ChistikovM14-P2-3]`). -/
def p23TrailingZeroNo : SubsetSumInstance where
  weights := [2, 0]
  target := 1

/-- **Cold-P2 Control `[ChistikovM14-P2-3]` (`Theorem 4` `t <= s` Guard & `gap = 0` Trailing Zeros):**
1. For `p23OverSumInst`, `target > weights.sum`, `Not (SubsetSumHolds p23OverSumInst)`, and
   `CompSLPBin` holds cleanly on the guarded trivial pair.
2. For `p23TrailingZeroYes`, `SubsetSumHolds` holds (`[true, false]`), the Lohrey pair handles
   `gap = 0` cleanly with aligned length `12`, and `Not (CompSLPBin pair.1 pair.2)`.
3. For `p23TrailingZeroNo`, `Not (SubsetSumHolds)` and `CompSLPBin` holds. -/
theorem chistikovM14_p2_3_controls :
    (p23OverSumInst.weights.sum < p23OverSumInst.target /\
     Not (SubsetSumHolds p23OverSumInst) /\
     CompSLPBin (lohreyCompSLPPair p23OverSumInst).1 (lohreyCompSLPPair p23OverSumInst).2) /\
    (SubsetSumHolds p23TrailingZeroYes /\
     (lohreyList 2 [true] 0 [2, 0]).length = 12 /\
     (lohreyCompSLPPair p23TrailingZeroYes).1.eval.length = 12 /\
     (lohreyCompSLPPair p23TrailingZeroYes).2.eval.length = 12 /\
     Not (CompSLPBin (lohreyCompSLPPair p23TrailingZeroYes).1
       (lohreyCompSLPPair p23TrailingZeroYes).2)) /\
    (Not (SubsetSumHolds p23TrailingZeroNo) /\
     CompSLPBin (lohreyCompSLPPair p23TrailingZeroNo).1
       (lohreyCompSLPPair p23TrailingZeroNo).2) := by
  have h1 := theorem4_compSLPBin_hard_of_subsetSum p23OverSumInst
  have hss1 : Not (SubsetSumHolds p23OverSumInst) := by
    intro h
    cases h with | intro x hx =>
    have hle := innerProd_le_sum x p23OverSumInst.weights
    have hs : p23OverSumInst.weights.sum = 3 := rfl
    have ht : p23OverSumInst.target = 5 := rfl
    have hsum := hx.2
    omega
  have hc1 : CompSLPBin (lohreyCompSLPPair p23OverSumInst).1 (lohreyCompSLPPair p23OverSumInst).2 :=
    Classical.byContradiction (fun hnot => hss1 (h1.2.2.2.mpr hnot))
  have h2 := theorem4_compSLPBin_hard_of_subsetSum p23TrailingZeroYes
  have hss2 : SubsetSumHolds p23TrailingZeroYes := Exists.intro [true, false] (And.intro rfl rfl)
  have hl2_len : (lohreyList 2 [true] 0 [2, 0]).length = 12 := rfl
  have hp2_len1 : (lohreyCompSLPPair p23TrailingZeroYes).1.eval.length = 12 := by decide
  have hp2_len2 : (lohreyCompSLPPair p23TrailingZeroYes).2.eval.length = 12 := by
    rw [<- h2.1, hp2_len1]
  have hnot_c2 : Not (CompSLPBin (lohreyCompSLPPair p23TrailingZeroYes).1
      (lohreyCompSLPPair p23TrailingZeroYes).2) :=
    h2.2.2.2.mp hss2
  have h3 := theorem4_compSLPBin_hard_of_subsetSum p23TrailingZeroNo
  have hss3 : Not (SubsetSumHolds p23TrailingZeroNo) := by
    intro h
    cases h with | intro x hx' =>
    have hx := hx'.1; have hsum := hx'.2
    cases x with
    | nil => cases hx
    | cons b0 xs =>
      cases xs with
      | nil => cases hx
      | cons b1 ys =>
        cases ys with
        | nil => cases b0 <;> cases b1 <;> cases hsum
        | cons _ _ => cases hx
  have hc3 : CompSLPBin (lohreyCompSLPPair p23TrailingZeroNo).1 (lohreyCompSLPPair p23TrailingZeroNo).2 :=
    Classical.byContradiction (fun hnot => hss3 (h3.2.2.2.mpr hnot))
  exact And.intro (And.intro (by decide) (And.intro hss1 hc1))
    (And.intro (And.intro hss2 (And.intro hl2_len (And.intro hp2_len1 (And.intro hp2_len2 hnot_c2))))
      (And.intro hss3 hc3))

/-! ## Section 3: Master Paper Bundle and Atlas Theorem -/

/-- Master certification bundle unifying the complete Chistikov and Majumdar (2014) formalization
across `Claim 1`, `Lemmas 1-5`, `Propositions 1-2`, `Theorems 1-6`, `Corollary 1`, `Section 7`
automata/CFG bounds and exponential separation, and `[ChistikovM14-E1..E5]` / `[P2-1..P2-3]`
adversarial controls. -/
structure ChistikovM14PaperBundle : Prop where
  -- Section 4.2 Claim 1: linear-size UDPDA normal form (`<= 4 * m + 1`).
  sec4_claim1_normalize :
    forall (Q Gamma : Type) [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
      (A : UnaryPDA Q Gamma), IsUDPDA A ->
      Exists (fun Q' : Type => Exists (fun (_ : Fintype Q') => Exists (fun (_ : DecidableEq Q') =>
        Exists (fun N : NormUDPDA Q' Gamma =>
          Fintype.card Q' <= 4 * pdaSize A + 1 /\ N.bot = A.bot /\
          (forall n, N.Accepts n <-> A.Accepts n)))))
  -- Section 4.3 Lemma 1: single-SLP UDPDA (`<= 27 * |P| + 3`) with non-final transitionless `qdone`.
  sec4_lemma1_slp_to_pda :
    forall P : RootedSLP Bool,
      Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
        Exists (fun A : UnaryPDA Q (Option Bool) => Exists (fun qdone : Q =>
          IsUDPDA A /\ pdaSize A <= 27 * P.size + 3 /\
          A.bot = none /\ A.accept qdone = false /\
          (forall stk b c2, ValidStack A.bot stk -> Not (A.Step (qdone, stk) b c2)) /\
          A.Steps (A.start, [A.bot]) P.eval.length (qdone, [A.bot]) /\
          (forall n : Nat, A.Accepts n <->
            (1 <= n /\ n <= P.eval.length /\ P.eval[n - 1]! = true)))))))
  -- Section 4.3 Lemma 2: indicator-pair-to-UDPDA compilation (`<= 54 * m + 9`).
  sec4_lemma2_ip_to_udpda :
    forall ip : IndicatorPair,
      Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
        Exists (fun A : UnaryPDA Q (Option Bool) =>
          IsUDPDA A /\ pdaSize A <= 54 * ip.size + 9 /\
          (forall n : Nat, A.Accepts n <-> ip.Accepts n)))))
  -- Section 4.2 Lemma 3: transcript-to-indicator-pair compilation (`<= 16 * |G| + 76`).
  sec4_lemma3_trans_to_char :
    forall (G : SLP HistSym) (pref loop : OptVar),
      OptVar.Valid G pref -> OptVar.Valid G loop ->
      Exists (fun ip : IndicatorPair =>
        ip.size <= 16 * G.size + 76 /\
        forall n : Nat, ip.Accepts n <->
          Exists (fun m : Nat =>
            HasFAtCount (OptVar.eval G pref ++ ChistikovM14DPNormalizationCore.repeatList (OptVar.eval G loop) m) n))
  -- Section 4.2 Lemma 4: DP compilation of normal-form UDPDA to transcript SLPs (`<= 6 * |Q| + 3`).
  sec4_lemma4_norm_to_trans :
    forall (Q Gamma : Type) [Fintype Q] [DecidableEq Q] (N : NormUDPDA Q Gamma),
      Exists (fun G : SLP HistSym => Exists (fun pref : OptVar => Exists (fun loop : OptVar =>
        G.size <= 6 * Fintype.card Q + 3 /\ OptVar.Valid G pref /\ OptVar.Valid G loop /\
        forall n : Nat, N.Accepts n <->
          Exists (fun m : Nat =>
            HasFAtCount (OptVar.eval G pref ++ ChistikovM14DPNormalizationCore.repeatList (OptVar.eval G loop) m) n))))
  -- Section 4 Theorem 1 (Part 1 and Full Bidirectional Translation).
  sec4_theorem1_translation :
    forall (Q Gamma : Type) [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
      (A : UnaryPDA Q Gamma), IsUDPDA A ->
      Exists (fun ip : IndicatorPair =>
        ip.size <= 384 * pdaSize A + 220 /\
        (forall n : Nat, ip.Accepts n <-> A.Accepts n) /\
        Exists (fun Q2 : Type => Exists (fun (_ : Fintype Q2) => Exists (fun (_ : DecidableEq Q2) =>
          Exists (fun A2 : UnaryPDA Q2 (Option Bool) =>
            IsUDPDA A2 /\ pdaSize A2 <= 20736 * pdaSize A + 11889 /\
            forall n : Nat, A2.Accepts n <-> A.Accepts n)))))
  -- Section 2 Proposition 1: finite-depth ATM and TapeATM reductions to UDPDA emptiness/universality.
  sec2_prop1_atm :
    (forall (C : Type) [Fintype C] [DecidableEq C] (M : ATM C) (T : Nat) (c0 : C),
      Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
        Exists (fun Gamma : Type => Exists (fun (_ : Fintype Gamma) => Exists (fun (_ : DecidableEq Gamma) =>
          Exists (fun A_emp : UnaryPDA Q Gamma => Exists (fun A_univ : UnaryPDA Q Gamma =>
            IsUDPDA A_emp /\ IsUDPDA A_univ /\
            pdaSize A_emp <= (Fintype.card C * ((T + 1) * (maxNextLen M + 1)) + 4) *
              (2 * (Fintype.card C * ((T + 1) * (maxNextLen M + 1))) + 1) /\
            pdaSize A_univ <= (Fintype.card C * ((T + 1) * (maxNextLen M + 1)) + 4) *
              (2 * (Fintype.card C * ((T + 1) * (maxNextLen M + 1))) + 1) /\
            (Not A_emp.IsEmpty <-> M.eval T c0 = true) /\
            (A_univ.IsUniversal <-> M.eval T c0 = true) /\
            (M.HaltsIn T c0 ->
              (Not A_emp.IsEmpty <-> M.Accepts c0) /\
              (A_univ.IsUniversal <-> M.Accepts c0))))))))))) /\
    (forall (Q Gamma : Type) [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
        (M : TapeATM Q Gamma) (T : Nat -> Nat) (L : List Bool -> Bool),
      M.DecidesInTime T L ->
      forall x : List Bool,
        let K := T x.length
        let C := Prod Q (Prod (Fin (x.length + 1)) (Prod (Fin (K + 2)) (Fin (K + 2) -> Gamma)))
        Exists (fun M' : ATM C => Exists (fun c0 : C =>
          (M'.eval K c0 = L x) /\ (M'.HaltsIn K c0) /\
          (Exists (fun Q' : Type => Exists (fun (_ : Fintype Q') => Exists (fun (_ : DecidableEq Q') =>
            Exists (fun Gamma' : Type => Exists (fun (_ : Fintype Gamma') => Exists (fun (_ : DecidableEq Gamma') =>
              Exists (fun A_emp : UnaryPDA Q' Gamma' => Exists (fun A_univ : UnaryPDA Q' Gamma' =>
                IsUDPDA A_emp /\ IsUDPDA A_univ /\
                (Not A_emp.IsEmpty <-> L x = true) /\
                (A_univ.IsUniversal <-> L x = true)))))))))))))
  -- Section 5.1 Theorem 2: UDPDA-Compressed-Membership <-> SLP-Query.
  sec5_theorem2_compressed_membership :
    (forall (Q Gamma : Type) [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
        (A : UnaryPDA Q Gamma), IsUDPDA A ->
      Exists (fun ip : IndicatorPair =>
        ip.size <= 384 * pdaSize A + 220 /\
        forall n : Nat, A.Accepts n <-> ipQueryHeavyPath ip n = true)) /\
    (forall P : RootedSLP Bool,
      Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
        Exists (fun A : UnaryPDA Q (Option Bool) =>
          IsUDPDA A /\ pdaSize A <= 54 * P.size + 63 /\
          forall n : Nat, A.Accepts n <-> P.slp.heavyPathAccess P.root n = some true)))))
  -- Section 5.1 Theorem 3: UDPDA equivalence, emptiness, and universality via 3 SLP equations.
  sec5_theorem3_equivalence_emptiness_universality :
    (forall (Q1 G1 Q2 G2 : Type) [Fintype Q1] [DecidableEq Q1] [Fintype G1] [DecidableEq G1]
        [Fintype Q2] [DecidableEq Q2] [Fintype G2] [DecidableEq G2]
        (A1 : UnaryPDA Q1 G1), IsUDPDA A1 -> forall (A2 : UnaryPDA Q2 G2), IsUDPDA A2 ->
      Exists (fun T : SLPEqTriple =>
        T.totalSize <= 3840 * (pdaSize A1 + pdaSize A2) + 4403 /\ (A1.LangEq A2 <-> T.Holds))) /\
    (forall (Q Gamma : Type) [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
        (A : UnaryPDA Q Gamma), IsUDPDA A ->
      Exists (fun Te : SLPEqTriple =>
        Te.totalSize <= 3840 * pdaSize A + 2223 /\ (A.IsEmpty <-> Te.Holds)) /\
      Exists (fun Tu : SLPEqTriple =>
        Tu.totalSize <= 3840 * pdaSize A + 2223 /\ (A.IsUniversal <-> Tu.Holds)))
  -- Section 5.2 & 7 Theorem 4, Proposition 2, and Theorem 5.
  sec5_theorem4_prop2_theorem5 :
    (forall inst : SubsetSumInstance,
      let pair := lohreyCompSLPPair inst
      pair.1.eval.length = pair.2.eval.length /\
      pair.1.size <= 2 + inst.weights.length * (2 * (Nat.log 2 (2 * inst.weights.sum + 1) + 1) + 2) /\
      pair.2.size <= 4 * (Nat.log 2 (inst.weights.sum + 1) + 1) + 2 * inst.weights.length + 8 /\
      (SubsetSumHolds inst <-> Not (CompSLPBin pair.1 pair.2))) /\
    (forall (Sigma : Type) (R : Sigma -> Sigma -> Bool),
      ((forall x, R x x = true) ->
       (forall x y, R x y = true -> R y x = true -> x = y) ->
       forall a b : Sigma, Not (a = b) -> R a b = true ->
       forall P1 P2 : RootedSLP Bool,
         let Q1 := rootedSLPMap (fun flag => if flag then b else a) P1
         let Q2 := rootedSLPMap (fun flag => if flag then b else a) P2
         Q1.size = P1.size /\ Q2.size = P2.size /\
         Q1.eval.length = Q1.eval.length /\ (CompSLPBin P1 P2 <-> CompSLPOrder R Q1 Q2)) /\
      ((forall x y : Sigma, R x y = true <-> x = y) ->
       forall P1 P2 : RootedSLP Sigma, CompSLPOrder R P1 P2 <-> P1.eval = P2.eval)) /\
    (forall P1 P2 : RootedSLP Bool,
      let Q1 := rootedSLPMap (fun flag => if flag then PWMSym.a else PWMSym.qmark) P1
      let Q2 := rootedSLPMap (fun flag => if flag then PWMSym.qmark else PWMSym.b) P2
      Q1.size = P1.size /\ Q2.size = P2.size /\ (CompSLPBin P1 P2 <-> PartialWordMatch Q1 Q2)) /\
    (forall P1 P2 : RootedSLP Bool, P1.eval.length = P2.eval.length ->
      Exists (fun Q1 : Type => Exists (fun (_ : Fintype Q1) => Exists (fun (_ : DecidableEq Q1) =>
      Exists (fun A1 : UnaryPDA Q1 (Option Bool) =>
      Exists (fun Q2 : Type => Exists (fun (_ : Fintype Q2) => Exists (fun (_ : DecidableEq Q2) =>
      Exists (fun A2 : UnaryPDA Q2 (Option Bool) =>
        IsUDPDA A1 /\ IsUDPDA A2 /\ pdaSize A1 <= 54 * P1.size + 63 /\ pdaSize A2 <= 54 * P2.size + 63 /\
        (A1.LangSubset A2 <-> CompSLPBin P1 P2) /\
        (Not (A1.LangSubset A2) <-> Exists (fun n : Nat => A1.Accepts n /\ Not (A2.Accepts n)))))))))))) /\
    (forall (Q1 G1 Q2 G2 : Type) [Fintype Q1] [DecidableEq Q1] [Fintype G1] [DecidableEq G1]
        [Fintype Q2] [DecidableEq Q2] [Fintype G2] [DecidableEq G2]
        (A1 : UnaryPDA Q1 G1), IsUDPDA A1 -> forall (A2 : UnaryPDA Q2 G2), IsUDPDA A2 ->
      Not (A1.LangSubset A2) ->
      Exists (fun n : Nat => n < 2 ^ (384 * (pdaSize A1 + pdaSize A2) + 442) /\
        A1.Accepts n /\ Not (A2.Accepts n)))
  -- Section 6 Lemma 5, Theorem 6, and Corollary 1.
  sec6_lemma5_theorem6_corollary1 :
    (forall inst : GenSubsetSumInstance,
      ((genSSExpr inst).IsUniversal <-> GenSubsetSumHolds inst) /\
      ((forall n : Nat, (genSSExpr inst).evalSetScalar n) <-> GenSubsetSumHolds inst)) /\
    (forall E : IntExpr, E.ConstIterOnly = true ->
      forall n : Nat, E.evalSet n <-> E.evalSetScalar n) /\
    (forall E : IntExpr,
      Exists (fun N : Type => Exists (fun (_ : Fintype N) => Exists (fun (_ : DecidableEq N) =>
      Exists (fun A : UnaryPDA (Fin 3) (Option (CS63DyckAndCFGCore.Symbol Unit N)) =>
        pdaSize A <= 12 * E.size + 6 /\ (A.IsUniversal <-> E.IsUniversal)))))) /\
    (forall inst : GenSubsetSumInstance,
      Exists (fun N : Type => Exists (fun (_ : Fintype N) => Exists (fun (_ : DecidableEq N) =>
      Exists (fun A : UnaryPDA (Fin 3) (Option (CS63DyckAndCFGCore.Symbol Unit N)) =>
        pdaSize A <= 12 * (genSSExpr inst).size + 6 /\ (A.IsUniversal <-> GenSubsetSumHolds inst)))))) /\
    ((forall (Q G : Type) (A : UnaryPDA Q G),
        (A.IsUniversal <-> A.LangEq universalUnaryPDA) /\
        (A.IsUniversal <-> universalUnaryPDA.LangSubset A)) /\
      (forall (N : Type) (G : CS63CFG Unit N),
        ((forall n : Nat, Membership.mem G.lang (List.replicate n ())) <->
          (forall n : Nat, Membership.mem G.lang (List.replicate n ()) <->
            Membership.mem universalUnaryCFG.lang (List.replicate n ()))) /\
        ((forall n : Nat, Membership.mem G.lang (List.replicate n ())) <->
          (forall n : Nat, Membership.mem universalUnaryCFG.lang (List.replicate n ()) ->
            Membership.mem G.lang (List.replicate n ())))) /\
      (forall E : IntExpr,
        (E.IsUniversal <-> (forall n : Nat, E.evalSet n <-> (IntExpr.iter (IntExpr.const 1)).evalSet n)) /\
        (E.IsUniversal <-> (forall n : Nat, (IntExpr.iter (IntExpr.const 1)).evalSet n -> E.evalSet n))))
  -- Section 7 unary regularity DFA bound, linear CNF CFG bound, and exponential separation.
  sec7_regularity_cfg_and_separation :
    (forall (Q Gamma : Type) [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
        (A : UnaryPDA Q Gamma), IsUDPDA A ->
      Exists (fun Q' : Type => Exists (fun (_ : Fintype Q') => Exists (fun D : RS59DFA Q' Unit =>
        Fintype.card Q' <= 2 ^ (384 * pdaSize A + 221) /\
        forall n : Nat, D.accepts (List.replicate n ()) <-> A.Accepts n)))) /\
    (forall (Q Gamma : Type) [Fintype Q] [DecidableEq Q] [Fintype Gamma] [DecidableEq Gamma]
        (A : UnaryPDA Q Gamma), IsUDPDA A ->
      Exists (fun N : Type => Exists (fun (_ : Fintype N) => Exists (fun G : CS63CFG Unit N =>
        IsCNF G /\ Fintype.card N <= 768 * pdaSize A + 444 /\
        forall w : List Unit, Membership.mem G.lang w <->
          Exists (fun n : Nat => w = List.replicate n () /\ A.Accepts n))))) /\
    (forall k : Nat,
      Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
        Exists (fun A : UnaryPDA Q (Option Bool) =>
          IsUDPDA A /\ pdaSize A <= 54 * k + 225 /\ (forall n : Nat, A.Accepts n <-> n = 2 ^ k))))) /\
      (forall (Q' : Type) [Fintype Q'] (D : RS59DFA Q' Unit),
        (forall n : Nat, D.accepts (List.replicate n ()) <-> n = 2 ^ k) ->
        2 ^ k + 2 <= Fintype.card Q'))
  -- Negative controls and falsification witnesses (`[ChistikovM14-E1..E5]` & `[P2-1..P2-3]`).
  negative_controls_e1_to_e5 :
    (let G0 : SLP HistSym := (SLP.pushTerm (SLP.pushTerm (SLP.empty HistSym) .a).1 .f).1
     let ip0 := (lemma3_trans_to_char G0 (some 0) (some 1) (by decide) (by decide)).1
     Not (ip0.Accepts 0) /\ ip0.Accepts 1 /\ Not (ip0.Accepts 2)) /\
    ((dpInitState e2PopNormPDA).status 0 = .exit 0 none /\ OptVar.eval dpInitSLP none = []) /\
    (ipQueryHeavyPath e3PeriodicIP 0 = true /\ ipQueryHeavyPath e3PeriodicIP 1 = false) /\
    (Not (GenSubsetSumHolds e4ZeroTargetInst) /\ Not ((badRemExpr 5 0 (by decide)).evalSet 0) /\
     e4IterNonConst.evalSet 5 /\ Not (e4IterNonConst.evalSetScalar 5)) /\
    (Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun A : UnaryPDA Q (Option Bool) => Exists (fun qdone : Q =>
        IsUDPDA A /\ A.accept qdone = false /\ A.Accepts 1 /\ Not (A.Accepts 0)))))))
  negative_controls_p2_1_to_3 :
    (prop1Step? p21ExistAcceptATM 1 .acc
      (some ((0, Fin.mk 1 (by decide), Fin.mk 0 (by decide)), true)) = some (false, .acc, [])) /\
    (prop1Step? p21ExistRejectATM 1 .rej
      (some ((0, Fin.mk 1 (by decide), Fin.mk 0 (by decide)), true)) = some (false, .rej, [])) /\
    (Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
      Exists (fun A : UnaryPDA Q (Option Bool) =>
        IsUDPDA A /\ A.Accepts 0 /\ forall n : Nat, 1 <= n -> Not (A.Accepts n)))))) /\
    (Not (SubsetSumHolds p23OverSumInst) /\
     CompSLPBin (lohreyCompSLPPair p23OverSumInst).1 (lohreyCompSLPPair p23OverSumInst).2 /\
     SubsetSumHolds p23TrailingZeroYes /\
     Not (CompSLPBin (lohreyCompSLPPair p23TrailingZeroYes).1
       (lohreyCompSLPPair p23TrailingZeroYes).2))

/-- **Master Atlas Certificate (`chistikovM14_master_atlas`):**
Certifies the complete pure-Core Lean 4 formalization of Chistikov and Majumdar (2014) across all six
modules (`M1`, `M2a`, `M2b`, `M3a`, `M3b`, `M4`), covering bidirectional linear translation
`UDPDA <-> IndicatorPair`, `Section 7` DFA/CFG bounds and exponential succinctness separation,
decision-problem reductions (`Prop. 1`, `Thms. 2-6`, `Prop. 2`, `Lem. 5`, `Cor. 1`), and all
`[ChistikovM14-E1..E5]` / `[ChistikovM14-P2-1..P2-3]` controls. -/
theorem chistikovM14_master_atlas : ChistikovM14PaperBundle where
  sec4_claim1_normalize := fun Q Gamma _ _ _ _ A hdet => claim1_normalize_udpda A hdet
  sec4_lemma1_slp_to_pda := fun P => lemma1_slp_to_pda P
  sec4_lemma2_ip_to_udpda := fun ip => lemma2_ip_to_udpda ip
  sec4_lemma3_trans_to_char := fun G pref loop hp hl =>
    let res := lemma3_trans_to_char G pref loop hp hl
    Exists.intro res.1 res.2
  sec4_lemma4_norm_to_trans := fun Q Gamma _ _ N => lemma4_norm_udpda_to_trans N
  sec4_theorem1_translation := fun Q Gamma _ _ _ _ A hdet => theorem1_translation A hdet
  sec2_prop1_atm := And.intro (fun C _ _ M T c0 => prop1_atm_to_udpda M T c0)
    (fun Q Gamma _ _ _ _ M T L hdec x => prop1_tapeATM_to_udpda M T L hdec x)
  sec5_theorem2_compressed_membership := theorem2_compressed_membership
  sec5_theorem3_equivalence_emptiness_universality :=
    And.intro (fun Q1 G1 Q2 G2 _ _ _ _ _ _ _ _ A1 hd1 A2 hd2 => theorem3_udpda_equivalence A1 hd1 A2 hd2)
      (fun Q Gamma _ _ _ _ A hdet => theorem3_udpda_emptiness_and_universality A hdet)
  sec5_theorem4_prop2_theorem5 :=
    And.intro (fun inst => theorem4_compSLPBin_hard_of_subsetSum inst)
      (And.intro (fun Sigma R => theorem4_compSLPOrder_dichotomy R)
        (And.intro (fun P1 P2 => proposition2_partialWordMatch_hard P1 P2)
          (And.intro (fun P1 P2 hlen => theorem5_udpda_inclusion_hard P1 P2 hlen)
            (fun Q1 G1 Q2 G2 _ _ _ _ _ _ _ _ A1 hd1 A2 hd2 hnot =>
              theorem5_udpda_inclusion_small_witness A1 hd1 A2 hd2 hnot))))
  sec6_lemma5_theorem6_corollary1 :=
    And.intro (fun inst => lemma5_genSubsetSum_to_intExpr_univ inst)
      (And.intro (fun E hc => intExpr_evalSet_eq_scalar_of_constIterOnly E hc)
        (And.intro (fun E => theorem6_intExpr_to_unaryPDA_univ E)
          (And.intro (fun inst => theorem6_genSubsetSum_to_unaryPDA_univ inst)
            corollary1_unpda_cfg_intexpr_equiv_incl)))
  sec7_regularity_cfg_and_separation :=
    And.intro (fun Q Gamma _ _ _ _ A hdet => udpda_to_dfa_exp A hdet)
      (And.intro (fun Q Gamma _ _ _ _ A hdet => udpda_to_cfg_linear A hdet)
        (fun k => exponential_separation_pow2 k))
  negative_controls_e1_to_e5 := by
    have he1 : (let G0 : SLP HistSym := (SLP.pushTerm (SLP.pushTerm (SLP.empty HistSym) .a).1 .f).1
        let ip0 := (lemma3_trans_to_char G0 (some 0) (some 1) (by decide) (by decide)).1
        Not (ip0.Accepts 0) /\ ip0.Accepts 1 /\ Not (ip0.Accepts 2)) :=
      And.intro chistikovM14_e1_controls.1.1
        (And.intro chistikovM14_e1_controls.1.2.1 chistikovM14_e1_controls.1.2.2.1)
    have he2 : (dpInitState e2PopNormPDA).status 0 = .exit 0 none /\ OptVar.eval dpInitSLP none = [] :=
      And.intro chistikovM14_e2_controls.1.1 chistikovM14_e2_controls.1.2.1
    have he3 : ipQueryHeavyPath e3PeriodicIP 0 = true /\ ipQueryHeavyPath e3PeriodicIP 1 = false := by
      refine And.intro ((chistikovM14_e3_controls.2.1.2.2.2.2.2.2 0).mpr rfl) ?_
      cases h : ipQueryHeavyPath e3PeriodicIP 1
      . rfl
      . have hf := (chistikovM14_e3_controls.2.1.2.2.2.2.2.2 1).mp h
        cases hf
    have he4 : Not (GenSubsetSumHolds e4ZeroTargetInst) /\ Not ((badRemExpr 5 0 (by decide)).evalSet 0) /\
        e4IterNonConst.evalSet 5 /\ Not (e4IterNonConst.evalSetScalar 5) :=
      And.intro chistikovM14_e4_controls.1.1
        (And.intro chistikovM14_e4_controls.1.2.2.2.1
          (And.intro chistikovM14_e4_controls.2.1.2.1 chistikovM14_e4_controls.2.1.2.2))
    have he5 : Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
        Exists (fun A : UnaryPDA Q (Option Bool) => Exists (fun qdone : Q =>
          IsUDPDA A /\ A.accept qdone = false /\ A.Accepts 1 /\ Not (A.Accepts 0)))))) := by
      cases chistikovM14_e5_controls.1 with | intro Q h =>
      cases h with | intro hF h => cases h with | intro hD h =>
      cases h with | intro A h => cases h with | intro qdone hR =>
      exact Exists.intro Q (Exists.intro hF (Exists.intro hD (Exists.intro A
        (Exists.intro qdone (And.intro hR.1 (And.intro hR.2.2.1
          (And.intro hR.2.2.2.2.2.2.1 hR.2.2.2.2.2.1)))))))
    exact And.intro he1 (And.intro he2 (And.intro he3 (And.intro he4 he5)))
  negative_controls_p2_1_to_3 := by
    have hp2 : Exists (fun Q : Type => Exists (fun (_ : Fintype Q) => Exists (fun (_ : DecidableEq Q) =>
        Exists (fun A : UnaryPDA Q (Option Bool) =>
          IsUDPDA A /\ A.Accepts 0 /\ forall n : Nat, 1 <= n -> Not (A.Accepts n))))) := by
      cases chistikovM14_p2_2_controls.2.1 with | intro Q h =>
      cases h with | intro hF h => cases h with | intro hD h =>
      cases h with | intro A hA =>
      exact Exists.intro Q (Exists.intro hF (Exists.intro hD (Exists.intro A
        (And.intro hA.1 (And.intro hA.2.2.1 hA.2.2.2)))))
    exact And.intro chistikovM14_p2_1_controls.1
      (And.intro chistikovM14_p2_1_controls.2.1
        (And.intro hp2
          (And.intro chistikovM14_p2_3_controls.1.2.1
            (And.intro chistikovM14_p2_3_controls.1.2.2
              (And.intro chistikovM14_p2_3_controls.2.1.1 chistikovM14_p2_3_controls.2.1.2.2.2.2)))))

end PNP.ChistikovM14UnaryPDASLPAtlas
