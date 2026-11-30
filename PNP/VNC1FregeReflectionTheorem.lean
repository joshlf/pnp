/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VNC1FregeReflectionProof

/-!
# Cook–Nguyen Chapter X §3: `VNC¹ ⊢ RFN(NC¹-Frege)` & `VNC¹ ⊢ RFN(Frege)` Reflection Theorems

This module completes Sections 3 and 4 of the internal `VNC¹` reflection proof for logarithmic-depth
`NC¹`-Frege (`logDepthFregeCNFSystem`) and unrestricted propositional Frege (`dagFregeCNFSystem`,
`treeFregeCNFSystem`) on top of `PNP.VNC1FregeReflectionProof`:

1. **Step-Rule Soundness (`Section 3`):**
   - Verifies all 13 `FregeAxiom` schemas (`K`, `S`, `Top`, `BotE`, `NegI`, `NegE`, `DNE`, `AndI`,
     `AndEL`, `AndER`, `OrIL`, `OrIR`, `OrE`) and Modus Ponens (`nsMP`) using `v0_nc1_isImp_iff`,
     `v0_nc1_iso_iff`, `v0_nc1_atom_prop`, and gate evaluators `v0_nc1_val_{neg,and,or}`.
   - Proves `v0_nc1_all_steps_sound`: every step `0 ≤ t < nvM` evaluates to true at root `m = 1`.
2. **Balanced CNF Contradiction & `VNC¹` Lift (`Section 4`):**
   - Extracts the final-step CNF invariants at `t + 1 = nvM`, lifts `pktSatCNF` up each clause `balOr`
     subtree (`v0_nc1_clause_root_true`) and up the outer `balAnd` spine (`v0_nc1_cnfAnd_true`),
     and contradicts root `nsNeg` at `m = 1` (`v0_nc1_contra_core`).
   - Discharges `bfvForm nc1BFVSpec sBFV` via `SecondOrderProof.bfvAx` and `.cutSigmaB1`, yielding
     **`vnc1_proves_nc1_frege_reflection`** and **`vnc1_proves_frege_reflection`** together with
     adequacy bridges via `nc1Code_adequate_logDepth` and `logDepthFrege_p_simulates_frege`.
-/

namespace PNP.VNC1FregeReflection

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.VTC0PKTReflection hiding v0W v0Cut0 v0Cut1 v0AndL
  v0mem_nil v0mem_cons v0InHead v0InTail
open PNP.VNC1ToFregeTranslation
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)

/-! ## Section 3: Step-Rule Soundness (`13` Axiom Schemas + Modus Ponens) & Step Induction -/

private theorem v0mem_nil'' {l : List SigmaB0Form} : ∀ φ ∈ ([] : List SigmaB0Form), φ ∈ l :=
  fun _ h => nomatch h

private theorem v0mem_cons'' {a : SigmaB0Form} {l₁ l₂ : List SigmaB0Form} (ha : a ∈ l₂)
    (hl : ∀ x ∈ l₁, x ∈ l₂) : ∀ x ∈ (a :: l₁), x ∈ l₂ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'

private theorem v0InHead'' {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
private theorem v0InTail'' {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l := .tail b h

local macro "v0step1" : tactic => `(tactic| (first
  | with_reducible rfl
  | with_reducible_and_instances exact v0InHead''
  | assumption
  | refine v0InTail'' ?_))
local macro "v0lhs1" : tactic => `(tactic| (first | exact v0mem_nil'' | refine v0mem_cons'' ?_ ?_))
local macro "v0lhs8" : tactic => `(tactic| (
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1))
local macro "v0step8" : tactic => `(tactic| (
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1))
local macro "v0r" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp,
    v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D, nc1Val, nc1At, numConst]
  try v0lhs8; try v0lhs8; try v0lhs8
  all_goals (try intro _ _)
  try v0step8; try v0step8; try v0step8; try v0step8; try v0step8; try v0step8))

local macro "v0m" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-- Extracts a named conjunct `φ = fs.getD idx (.const true)` from `andListForm fs ∈ Γ`. -/
def v0AndListCut (fs : List SigmaB0Form) (idx : Nat) (φ : SigmaB0Form)
    (heq : fs.getD idx (.const true) = φ) {Γ Δ : List SigmaB0Form}
    (hmem : andListForm fs ∈ Γ) (h : V0ExtProof (φ :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0AndListAtMem fs idx hmem (heq ▸ h)

/-- Excluded-middle case split on any `SigmaB0Form` formula inside `V0ExtProof`. -/
def v0EM (φ : SigmaB0Form) {Γ Δ : List SigmaB0Form}
    (h1 : V0ExtProof (φ :: Γ) Δ) (h2 : V0ExtProof (.neg φ :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 (.or φ (.neg φ))
    (v0W (buildV0ExtTT (v0EnvOf [φ]) 1 [] [.or (.atom 0) (.neg (.atom 0))] (by decide))
      (by v0r) (by v0r))
    (.orL φ (.neg φ) h1 h2)

/-- Negation contradiction: from `φ` and `¬ φ` in `Γ`, derive any `Δ`. -/
def v0NegBot {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) (h1 : φ ∈ Γ) (h2 : .neg φ ∈ Γ) :
    V0ExtProof Γ Δ :=
  v0W (buildV0ExtTT (v0EnvOf [φ]) 1 [.atom 0, .neg (.atom 0)] [] (by decide))
    (fun ψ hψ => by
      dsimp only [PropSchema.toSigmaB0, v0EnvOf, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hψ
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact h1
      · rcases List.mem_singleton.mp hψ with rfl; exact h2)
    (fun _ h => nomatch h)

/-- Evaluates `nc1IsImp t (numConst k)` (`0 < k`) directly to `nc1Val t (numConst k) ↔
(nc1Val t (numConst (4 * k)) → nc1Val t (numConst (2 * k + 1)))`. -/
def v0_nc1_isImp_num (t : NumTerm) (k : Nat) (hk : 0 < k) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), nc1IsImp t (numConst k)]
      [(nc1Val t (numConst k)).iff
        (.imp (nc1Val t (numConst (4 * k))) (nc1Val t (numConst (2 * k + 1))))] := by
  let fourK := NumTerm.add (.add (numConst k) (numConst k)) (.add (numConst k) (numConst k))
  let twoK1 := NumTerm.add (.add (numConst k) (numConst k)) .one
  have h0k : V0ExtProof [] [.lt .zero (numConst k)] :=
    v0ArithTrue (.lt .zero (numConst k)) rfl fun ρ L => by
      change decide (0 < (numConst k).evalLen ρ L) = true
      rw [numConst_evalLen]; exact decide_eq_true hk
  have heqL : V0ExtProof [] [.eq fourK (numConst (4 * k))] :=
    v0ArithTrue (.eq fourK (numConst (4 * k))) rfl fun ρ L => by
      change decide ((numConst k).evalLen ρ L + (numConst k).evalLen ρ L +
        ((numConst k).evalLen ρ L + (numConst k).evalLen ρ L) =
        (numConst (4 * k)).evalLen ρ L) = true
      rw [numConst_evalLen, numConst_evalLen]; exact decide_eq_true (by omega)
  have heqR : V0ExtProof [] [.eq twoK1 (numConst (2 * k + 1))] :=
    v0ArithTrue (.eq twoK1 (numConst (2 * k + 1))) rfl fun ρ L => by
      change decide ((numConst k).evalLen ρ L + (numConst k).evalLen ρ L + 1 =
        (numConst (2 * k + 1)).evalLen ρ L) = true
      rw [numConst_evalLen, numConst_evalLen]; exact decide_eq_true (by omega)
  have hV1 : V0ExtProof [.eq fourK (numConst (4 * k))]
      [(nc1Val t fourK).iff (nc1Val t (numConst (4 * k)))] :=
    v0Cut1 (.eq t t) (v0W (v0ArithTrue (.eq t t) rfl fun _ _ => decide_eq_true rfl) (by v0r) (by v0r))
      (v0W (v0_nc1Val_iff_eqCong t fourK t (numConst (4 * k))) (by v0r) (by v0r))
  have hV2 : V0ExtProof [.eq twoK1 (numConst (2 * k + 1))]
      [(nc1Val t twoK1).iff (nc1Val t (numConst (2 * k + 1)))] :=
    v0Cut1 (.eq t t) (v0W (v0ArithTrue (.eq t t) rfl fun _ _ => decide_eq_true rfl) (by v0r) (by v0r))
      (v0W (v0_nc1Val_iff_eqCong t twoK1 t (numConst (2 * k + 1))) (by v0r) (by v0r))
  refine v0Cut1 (.lt .zero (numConst k)) (v0W h0k (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t (numConst k)).iff (.imp (nc1Val t fourK) (nc1Val t twoK1)))
    (v0W (v0_nc1_isImp_iff t (numConst k)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq fourK (numConst (4 * k))) (v0W heqL (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq twoK1 (numConst (2 * k + 1))) (v0W heqR (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t fourK).iff (nc1Val t (numConst (4 * k)))) (v0W hV1 (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t twoK1).iff (nc1Val t (numConst (2 * k + 1)))) (v0W hV2 (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val t (numConst k), nc1Val t fourK, nc1Val t twoK1,
    nc1Val t (numConst (4 * k)), nc1Val t (numConst (2 * k + 1))]) 5
    [.iff (.atom 0) (.imp (.atom 1) (.atom 2)), .iff (.atom 1) (.atom 3), .iff (.atom 2) (.atom 4)]
    [.iff (.atom 0) (.imp (.atom 3) (.atom 4))] (by decide)) (by v0r) (by v0r)

/-- Evaluates `nc1IsoCheck slot t t₁ (numConst a) t₂ (numConst b)` for concrete constants
`0 < a, b < 128`. -/
def v0_nc1_iso_num (slot : Nat) (t t₁ t₂ : NumTerm)
    (ht14 : numTermHasVar 14 t = false) (ht15 : numTermHasVar 15 t = false)
    (ht19 : numTermHasVar 19 t = false)
    (ht1_14 : numTermHasVar 14 t₁ = false) (ht1_15 : numTermHasVar 15 t₁ = false)
    (ht1_19 : numTermHasVar 19 t₁ = false)
    (ht2_14 : numTermHasVar 14 t₂ = false) (ht2_15 : numTermHasVar 15 t₂ = false)
    (ht2_19 : numTermHasVar 19 t₂ = false)
    (a b : Nat) (ha0 : 0 < a) (haA : a < 128) (hb0 : 0 < b) (hbA : b < 128) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t₁ (.var nvM), .lt t₂ (.var nvM)
      , nc1IsoCheck slot t t₁ (numConst a) t₂ (numConst b) ]
      [(nc1Val t₁ (numConst a)).iff (nc1Val t₂ (numConst b))] := by
  have h64 : V0ExtProof [nc1ValidCode] [.le (numConst 64) (.var nvA)] := v0_nc1_64_le_A
  have h0a : V0ExtProof [] [.lt .zero (numConst a)] :=
    v0ArithTrue (.lt .zero (numConst a)) rfl fun ρ L => by
      change decide (0 < (numConst a).evalLen ρ L) = true
      rw [numConst_evalLen]; exact decide_eq_true ha0
  have h0b : V0ExtProof [] [.lt .zero (numConst b)] :=
    v0ArithTrue (.lt .zero (numConst b)) rfl fun ρ L => by
      change decide (0 < (numConst b).evalLen ρ L) = true
      rw [numConst_evalLen]; exact decide_eq_true hb0
  have ha2A : V0ExtProof [.le (numConst 64) (.var nvA)] [.lt (numConst a) nc1TwoA] :=
    v0Arith1 (.le (numConst 64) (.var nvA)) (.lt (numConst a) nc1TwoA) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, nc1TwoA, NumTerm.evalLen] at h ⊢
      rw [numConst_evalLen] at h ⊢; omega
  have hb2A : V0ExtProof [.le (numConst 64) (.var nvA)] [.lt (numConst b) nc1TwoA] :=
    v0Arith1 (.le (numConst 64) (.var nvA)) (.lt (numConst b) nc1TwoA) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, nc1TwoA, NumTerm.evalLen] at h ⊢
      rw [numConst_evalLen] at h ⊢; omega
  refine v0Cut1 (.le (numConst 64) (.var nvA)) (v0W h64 (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (numConst a)) (v0W h0a (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (numConst b)) (v0W h0b (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (numConst a) nc1TwoA) (v0W ha2A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (numConst b) nc1TwoA) (v0W hb2A (by v0r) (by v0r)) ?_
  exact v0W (v0_nc1_iso_iff slot t t₁ (numConst a) t₂ (numConst b)
    ht14 ht15 ht19 ht1_14 ht1_15 ht1_19 ht2_14 ht2_15 ht2_19) (by v0r) (by v0r)

/-- Evaluates `nc1At t (numConst k) nsTop` (`0 < k < 128`) to `nc1Val t (numConst k)`. -/
def v0_nc1_top_num (t : NumTerm) (ht19 : numTermHasVar 19 t = false)
    (k : Nat) (hk0 : 0 < k) (hkA : k < 128) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), nc1At t (numConst k) nsTop]
      [nc1Val t (numConst k)] := by
  have h0k : V0ExtProof [] [.lt .zero (numConst k)] :=
    v0ArithTrue (.lt .zero (numConst k)) rfl fun ρ L => by
      change decide (0 < (numConst k).evalLen ρ L) = true
      rw [numConst_evalLen]; exact decide_eq_true hk0
  have hk2A : V0ExtProof [.le (numConst 64) (.var nvA)] [.lt (numConst k) nc1TwoA] :=
    v0Arith1 (.le (numConst 64) (.var nvA)) (.lt (numConst k) nc1TwoA) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, nc1TwoA, NumTerm.evalLen] at h ⊢
      rw [numConst_evalLen] at h ⊢; omega
  refine v0Cut1 (.le (numConst 64) (.var nvA)) (v0W v0_nc1_64_le_A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (numConst k)) (v0W h0k (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (numConst k) nc1TwoA) (v0W hk2A (by v0r) (by v0r)) ?_
  refine v0Cut1 (nc1AtomInvBody t (numConst k))
    (v0W (v0_nc1_atom_prop t (numConst k) ht19 (numConst_hasVar 19 k))
      (by v0r) (by v0r)) ?_
  dsimp only [nc1AtomInvBody]
  refine v0AndListCut
    [ .imp (nc1At t (numConst k) nsTop) (nc1Val t (numConst k))
    , .imp (nc1At t (numConst k) nsBot) (.neg (nc1Val t (numConst k)))
    , .imp (nc1At t (numConst k) nsVar) ((nc1Val t (numConst k)).iff (nc1VarEx t (numConst k))) ]
    0 (.imp (nc1At t (numConst k) nsTop) (nc1Val t (numConst k))) rfl List.mem_cons_self ?_
  exact v0W (v0_imp_elim_mem (nc1At t (numConst k) nsTop) (nc1Val t (numConst k))
    (Γ := [ nc1At t (numConst k) nsTop
          , .imp (nc1At t (numConst k) nsTop) (nc1Val t (numConst k)) ])
    (by v0m) (by v0m)) (by v0r) (by v0r)

/-- Evaluates `nc1At t (numConst k) nsBot` (`0 < k < 128`) to `¬ nc1Val t (numConst k)`. -/
def v0_nc1_bot_num (t : NumTerm) (ht19 : numTermHasVar 19 t = false)
    (k : Nat) (hk0 : 0 < k) (hkA : k < 128) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), nc1At t (numConst k) nsBot]
      [.neg (nc1Val t (numConst k))] := by
  have h0k : V0ExtProof [] [.lt .zero (numConst k)] :=
    v0ArithTrue (.lt .zero (numConst k)) rfl fun ρ L => by
      change decide (0 < (numConst k).evalLen ρ L) = true
      rw [numConst_evalLen]; exact decide_eq_true hk0
  have hk2A : V0ExtProof [.le (numConst 64) (.var nvA)] [.lt (numConst k) nc1TwoA] :=
    v0Arith1 (.le (numConst 64) (.var nvA)) (.lt (numConst k) nc1TwoA) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, nc1TwoA, NumTerm.evalLen] at h ⊢
      rw [numConst_evalLen] at h ⊢; omega
  refine v0Cut1 (.le (numConst 64) (.var nvA)) (v0W v0_nc1_64_le_A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (numConst k)) (v0W h0k (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (numConst k) nc1TwoA) (v0W hk2A (by v0r) (by v0r)) ?_
  refine v0Cut1 (nc1AtomInvBody t (numConst k))
    (v0W (v0_nc1_atom_prop t (numConst k) ht19 (numConst_hasVar 19 k))
      (by v0r) (by v0r)) ?_
  dsimp only [nc1AtomInvBody]
  refine v0AndListCut
    [ .imp (nc1At t (numConst k) nsTop) (nc1Val t (numConst k))
    , .imp (nc1At t (numConst k) nsBot) (.neg (nc1Val t (numConst k)))
    , .imp (nc1At t (numConst k) nsVar) ((nc1Val t (numConst k)).iff (nc1VarEx t (numConst k))) ]
    1 (.imp (nc1At t (numConst k) nsBot) (.neg (nc1Val t (numConst k)))) rfl List.mem_cons_self ?_
  exact v0W (v0_imp_elim_mem (nc1At t (numConst k) nsBot) (.neg (nc1Val t (numConst k)))
    (Γ := [ nc1At t (numConst k) nsBot
          , .imp (nc1At t (numConst k) nsBot) (.neg (nc1Val t (numConst k))) ])
    (by v0m) (by v0m)) (by v0r) (by v0r)

/-- Evaluates `nc1At t (numConst k) nsNeg` (`0 < k < 64`) to
`nc1Val t (numConst k) ↔ ¬ nc1Val t (numConst (2 * k))`. -/
def v0_nc1_neg_num (t : NumTerm) (k : Nat) (hk0 : 0 < k) (hkA : k < 64) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), nc1At t (numConst k) nsNeg]
      [(nc1Val t (numConst k)).iff (.neg (nc1Val t (numConst (2 * k))))] := by
  let twoK := NumTerm.add (numConst k) (numConst k)
  have h0k : V0ExtProof [] [.lt .zero (numConst k)] :=
    v0ArithTrue (.lt .zero (numConst k)) rfl fun ρ L => by
      change decide (0 < (numConst k).evalLen ρ L) = true
      rw [numConst_evalLen]; exact decide_eq_true hk0
  have hkA' : V0ExtProof [.le (numConst 64) (.var nvA)] [.lt (numConst k) (.var nvA)] :=
    v0Arith1 (.le (numConst 64) (.var nvA)) (.lt (numConst k) (.var nvA)) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢
      rw [numConst_evalLen] at h ⊢; omega
  have heq2 : V0ExtProof [] [.eq twoK (numConst (2 * k))] :=
    v0ArithTrue (.eq twoK (numConst (2 * k))) rfl fun ρ L => by
      change decide ((numConst k).evalLen ρ L + (numConst k).evalLen ρ L =
        (numConst (2 * k)).evalLen ρ L) = true
      rw [numConst_evalLen, numConst_evalLen]; exact decide_eq_true (by omega)
  have hV : V0ExtProof [.eq twoK (numConst (2 * k))]
      [(nc1Val t twoK).iff (nc1Val t (numConst (2 * k)))] :=
    v0Cut1 (.eq t t) (v0W (v0ArithTrue (.eq t t) rfl fun _ _ => decide_eq_true rfl) (by v0r) (by v0r))
      (v0W (v0_nc1Val_iff_eqCong t twoK t (numConst (2 * k))) (by v0r) (by v0r))
  refine v0Cut1 (.le (numConst 64) (.var nvA)) (v0W v0_nc1_64_le_A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (numConst k)) (v0W h0k (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (numConst k) (.var nvA)) (v0W hkA' (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t (numConst k)).iff (.neg (nc1Val t twoK)))
    (v0W (v0_nc1_val_neg t (numConst k)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq twoK (numConst (2 * k))) (v0W heq2 (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t twoK).iff (nc1Val t (numConst (2 * k)))) (v0W hV (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val t (numConst k), nc1Val t twoK, nc1Val t (numConst (2 * k))]) 3
    [.iff (.atom 0) (.neg (.atom 1)), .iff (.atom 1) (.atom 2)]
    [.iff (.atom 0) (.neg (.atom 2))] (by decide)) (by v0r) (by v0r)

/-- Evaluates `nc1At t (numConst k) nsAnd` (`0 < k < 64`) to
`nc1Val t (numConst k) ↔ (nc1Val t (numConst (2 * k)) ∧ nc1Val t (numConst (2 * k + 1)))`. -/
def v0_nc1_and_num (t : NumTerm) (k : Nat) (hk0 : 0 < k) (hkA : k < 64) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), nc1At t (numConst k) nsAnd]
      [(nc1Val t (numConst k)).iff
        (.and (nc1Val t (numConst (2 * k))) (nc1Val t (numConst (2 * k + 1))))] := by
  let twoK := NumTerm.add (numConst k) (numConst k)
  let twoK1 := NumTerm.add twoK .one
  have h0k : V0ExtProof [] [.lt .zero (numConst k)] :=
    v0ArithTrue (.lt .zero (numConst k)) rfl fun ρ L => by
      change decide (0 < (numConst k).evalLen ρ L) = true
      rw [numConst_evalLen]; exact decide_eq_true hk0
  have hkA' : V0ExtProof [.le (numConst 64) (.var nvA)] [.lt (numConst k) (.var nvA)] :=
    v0Arith1 (.le (numConst 64) (.var nvA)) (.lt (numConst k) (.var nvA)) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢
      rw [numConst_evalLen] at h ⊢; omega
  have heqL : V0ExtProof [] [.eq twoK (numConst (2 * k))] :=
    v0ArithTrue (.eq twoK (numConst (2 * k))) rfl fun ρ L => by
      change decide ((numConst k).evalLen ρ L + (numConst k).evalLen ρ L =
        (numConst (2 * k)).evalLen ρ L) = true
      rw [numConst_evalLen, numConst_evalLen]; exact decide_eq_true (by omega)
  have heqR : V0ExtProof [] [.eq twoK1 (numConst (2 * k + 1))] :=
    v0ArithTrue (.eq twoK1 (numConst (2 * k + 1))) rfl fun ρ L => by
      change decide ((numConst k).evalLen ρ L + (numConst k).evalLen ρ L + 1 =
        (numConst (2 * k + 1)).evalLen ρ L) = true
      rw [numConst_evalLen, numConst_evalLen]; exact decide_eq_true (by omega)
  have hV1 : V0ExtProof [.eq twoK (numConst (2 * k))]
      [(nc1Val t twoK).iff (nc1Val t (numConst (2 * k)))] :=
    v0Cut1 (.eq t t) (v0W (v0ArithTrue (.eq t t) rfl fun _ _ => decide_eq_true rfl) (by v0r) (by v0r))
      (v0W (v0_nc1Val_iff_eqCong t twoK t (numConst (2 * k))) (by v0r) (by v0r))
  have hV2 : V0ExtProof [.eq twoK1 (numConst (2 * k + 1))]
      [(nc1Val t twoK1).iff (nc1Val t (numConst (2 * k + 1)))] :=
    v0Cut1 (.eq t t) (v0W (v0ArithTrue (.eq t t) rfl fun _ _ => decide_eq_true rfl) (by v0r) (by v0r))
      (v0W (v0_nc1Val_iff_eqCong t twoK1 t (numConst (2 * k + 1))) (by v0r) (by v0r))
  refine v0Cut1 (.le (numConst 64) (.var nvA)) (v0W v0_nc1_64_le_A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (numConst k)) (v0W h0k (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (numConst k) (.var nvA)) (v0W hkA' (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t (numConst k)).iff (.and (nc1Val t twoK) (nc1Val t twoK1)))
    (v0W (v0_nc1_val_and t (numConst k)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq twoK (numConst (2 * k))) (v0W heqL (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq twoK1 (numConst (2 * k + 1))) (v0W heqR (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t twoK).iff (nc1Val t (numConst (2 * k)))) (v0W hV1 (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t twoK1).iff (nc1Val t (numConst (2 * k + 1)))) (v0W hV2 (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val t (numConst k), nc1Val t twoK, nc1Val t twoK1,
    nc1Val t (numConst (2 * k)), nc1Val t (numConst (2 * k + 1))]) 5
    [.iff (.atom 0) (.and (.atom 1) (.atom 2)), .iff (.atom 1) (.atom 3), .iff (.atom 2) (.atom 4)]
    [.iff (.atom 0) (.and (.atom 3) (.atom 4))] (by decide)) (by v0r) (by v0r)

/-- Evaluates `nc1At t (numConst k) nsOr` (`0 < k < 64`) to
`nc1Val t (numConst k) ↔ (nc1Val t (numConst (2 * k)) ∨ nc1Val t (numConst (2 * k + 1)))`. -/
def v0_nc1_or_num (t : NumTerm) (k : Nat) (hk0 : 0 < k) (hkA : k < 64) :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt t (.var nvM), nc1At t (numConst k) nsOr]
      [(nc1Val t (numConst k)).iff
        (.or (nc1Val t (numConst (2 * k))) (nc1Val t (numConst (2 * k + 1))))] := by
  let twoK := NumTerm.add (numConst k) (numConst k)
  let twoK1 := NumTerm.add twoK .one
  have h0k : V0ExtProof [] [.lt .zero (numConst k)] :=
    v0ArithTrue (.lt .zero (numConst k)) rfl fun ρ L => by
      change decide (0 < (numConst k).evalLen ρ L) = true
      rw [numConst_evalLen]; exact decide_eq_true hk0
  have hkA' : V0ExtProof [.le (numConst 64) (.var nvA)] [.lt (numConst k) (.var nvA)] :=
    v0Arith1 (.le (numConst 64) (.var nvA)) (.lt (numConst k) (.var nvA)) rfl rfl fun ρ L h => by
      dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢
      rw [numConst_evalLen] at h ⊢; omega
  have heqL : V0ExtProof [] [.eq twoK (numConst (2 * k))] :=
    v0ArithTrue (.eq twoK (numConst (2 * k))) rfl fun ρ L => by
      change decide ((numConst k).evalLen ρ L + (numConst k).evalLen ρ L =
        (numConst (2 * k)).evalLen ρ L) = true
      rw [numConst_evalLen, numConst_evalLen]; exact decide_eq_true (by omega)
  have heqR : V0ExtProof [] [.eq twoK1 (numConst (2 * k + 1))] :=
    v0ArithTrue (.eq twoK1 (numConst (2 * k + 1))) rfl fun ρ L => by
      change decide ((numConst k).evalLen ρ L + (numConst k).evalLen ρ L + 1 =
        (numConst (2 * k + 1)).evalLen ρ L) = true
      rw [numConst_evalLen, numConst_evalLen]; exact decide_eq_true (by omega)
  have hV1 : V0ExtProof [.eq twoK (numConst (2 * k))]
      [(nc1Val t twoK).iff (nc1Val t (numConst (2 * k)))] :=
    v0Cut1 (.eq t t) (v0W (v0ArithTrue (.eq t t) rfl fun _ _ => decide_eq_true rfl) (by v0r) (by v0r))
      (v0W (v0_nc1Val_iff_eqCong t twoK t (numConst (2 * k))) (by v0r) (by v0r))
  have hV2 : V0ExtProof [.eq twoK1 (numConst (2 * k + 1))]
      [(nc1Val t twoK1).iff (nc1Val t (numConst (2 * k + 1)))] :=
    v0Cut1 (.eq t t) (v0W (v0ArithTrue (.eq t t) rfl fun _ _ => decide_eq_true rfl) (by v0r) (by v0r))
      (v0W (v0_nc1Val_iff_eqCong t twoK1 t (numConst (2 * k + 1))) (by v0r) (by v0r))
  refine v0Cut1 (.le (numConst 64) (.var nvA)) (v0W v0_nc1_64_le_A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (numConst k)) (v0W h0k (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (numConst k) (.var nvA)) (v0W hkA' (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t (numConst k)).iff (.or (nc1Val t twoK) (nc1Val t twoK1)))
    (v0W (v0_nc1_val_or t (numConst k)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq twoK (numConst (2 * k))) (v0W heqL (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq twoK1 (numConst (2 * k + 1))) (v0W heqR (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t twoK).iff (nc1Val t (numConst (2 * k)))) (v0W hV1 (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val t twoK1).iff (nc1Val t (numConst (2 * k + 1)))) (v0W hV2 (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val t (numConst k), nc1Val t twoK, nc1Val t twoK1,
    nc1Val t (numConst (2 * k)), nc1Val t (numConst (2 * k + 1))]) 5
    [.iff (.atom 0) (.or (.atom 1) (.atom 2)), .iff (.atom 1) (.atom 3), .iff (.atom 2) (.atom 4)]
    [.iff (.atom 0) (.or (.atom 3) (.atom 4))] (by decide)) (by v0r) (by v0r)

private theorem substNumRaw_andListForm (x : Nat) (s : NumTerm) :
    ∀ fs : List SigmaB0Form,
      (andListForm fs).substNumRaw x s = andListForm (fs.map (SigmaB0Form.substNumRaw x s))
  | [] => rfl
  | [φ] => rfl
  | φ :: ψ :: fs => by
      simp only [andListForm, List.map_cons, SigmaB0Form.substNumRaw]
      exact congrArg (SigmaB0Form.and _) (substNumRaw_andListForm x s (ψ :: fs))

private theorem substNumRaw_orListForm (x : Nat) (s : NumTerm) :
    ∀ fs : List SigmaB0Form,
      (orListForm fs).substNumRaw x s = orListForm (fs.map (SigmaB0Form.substNumRaw x s))
  | [] => rfl
  | [φ] => rfl
  | φ :: ψ :: fs => by
      simp only [orListForm, List.map_cons, SigmaB0Form.substNumRaw]
      exact congrArg (SigmaB0Form.or _) (substNumRaw_orListForm x s (ψ :: fs))

private theorem nc1StepRuleCond_substNumRaw_10 (vt : Nat) :
    (andListForm
        [ orListForm (nc1RuleTags.map fun R => .mem (.var 10) R)
        , nc1StepRuleCond (.var 10) ]).substNumRaw 10 (.var vt) =
      andListForm
        [ orListForm (nc1RuleTags.map fun R => .mem (.var vt) R)
        , nc1StepRuleCond (.var vt) ] := by
  dsimp only [nc1RuleTags, nc1StepRuleCond, List.map]
  simp only [substNumRaw_andListForm, substNumRaw_orListForm, List.map,
    SigmaB0Form.substNumRaw, NumTerm.substNum, mem2D, mem3D, nc1At, nc1IsImp, nc1IsoCheck,
    nc1TwoA, nvA, nvM, nvN, numConst]
  rfl

/-- Extracts the rule-tag disjunction and `nc1StepRuleCond (.var vt)` from `nc1ValidCode` at any
step `vt > 30`. -/
def v0_nc1_step_valid (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof [nc1ValidCode, .lt (.var vt) (.var nvM)]
      [andListForm
        [ orListForm (nc1RuleTags.map fun R => .mem (.var vt) R)
        , nc1StepRuleCond (.var vt) ]] := by
  let raw := andListForm
    [ orListForm (nc1RuleTags.map fun R => .mem (.var 10) R)
    , nc1StepRuleCond (.var 10) ]
  have h10 : bindersAvoid (fun y => decide (y = 10)) raw = true := by decide
  have hB : bindersIn10_30 raw = true := by decide
  have hsh := sameShapeRaw_clean (x := 10) (s := .var vt) (φ := raw)
    h10 hB (cleanTerm_var (Or.inr (by omega)))
  rw [nc1StepRuleCond_substNumRaw_10 vt] at hsh
  have hex : V0ExtProof [nc1ValidCode] [.bAll 10 (.var nvM) raw] := v0AndListAt _ 3
  refine v0Cut1 (.bAll 10 (.var nvM) raw) (v0W hex (by v0r) (by v0r)) ?_
  exact v0BAllUse 10 (.var nvM) (.var vt) raw
    (andListForm
      [ orListForm (nc1RuleTags.map fun R => .mem (.var vt) R)
      , nc1StepRuleCond (.var vt) ])
    hsh (v0W (.ax (.lt (.var vt) (.var nvM))) (by v0r) (by v0r))
    (v0W (.ax (andListForm
      [ orListForm (nc1RuleTags.map fun R => .mem (.var vt) R)
      , nc1StepRuleCond (.var vt) ])) (by v0r) (by v0r))

private theorem nc1_hasVar_lt_30_false (u : Nat) (hu : 30 < u) :
    numTermHasVar 14 (.var u) = false ∧
    numTermHasVar 15 (.var u) = false ∧
    numTermHasVar 19 (.var u) = false :=
  ⟨decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)⟩

private def v0_nc1_rule_K (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) nsAxK) (andListForm
          [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 3)
          , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 4) (.var vt) (numConst 7) ])
      , .mem (.var vt) nsAxK ]
      [nc1Val (.var vt) .one] := by
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  let fs := [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 3)
    , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 4) (.var vt) (numConst 7) ]
  refine v0Cut1 (andListForm fs)
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxK) (andListForm fs)
      (Γ := [.mem (.var vt) nsAxK, .imp (.mem (.var vt) nsAxK) (andListForm fs)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
  refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine v0AndListCut fs 2 _ rfl
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  refine v0Cut1 ((nc1Val (.var vt) (numConst 1)).iff
      (.imp (nc1Val (.var vt) (numConst 4)) (nc1Val (.var vt) (numConst 3))))
    (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt) (numConst 3)).iff
      (.imp (nc1Val (.var vt) (numConst 12)) (nc1Val (.var vt) (numConst 7))))
    (v0W (v0_nc1_isImp_num (.var vt) 3 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((nc1Val (.var vt) (numConst 4)).iff (nc1Val (.var vt) (numConst 7)))
    (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 4 7 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) .one, nc1Val (.var vt) (numConst 3),
    nc1Val (.var vt) (numConst 4), nc1Val (.var vt) (numConst 12), nc1Val (.var vt) (numConst 7)]) 5
    [.iff (.atom 0) (.imp (.atom 2) (.atom 1)), .iff (.atom 1) (.imp (.atom 3) (.atom 4)),
     .iff (.atom 2) (.atom 4)]
    [.atom 0] (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_S (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) nsAxS) (andListForm
          [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 4)
          , nc1IsImp (.var vt) (numConst 9), nc1IsImp (.var vt) (numConst 3)
          , nc1IsImp (.var vt) (numConst 12), nc1IsImp (.var vt) (numConst 7)
          , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 16) (.var vt) (numConst 48)
          , nc1IsoCheck 1 (.var vt) (.var vt) (numConst 48) (.var vt) (numConst 28)
          , nc1IsoCheck 2 (.var vt) (.var vt) (numConst 36) (.var vt) (numConst 25)
          , nc1IsoCheck 3 (.var vt) (.var vt) (numConst 19) (.var vt) (numConst 15) ])
      , .mem (.var vt) nsAxS ]
      [nc1Val (.var vt) .one] := by
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  let fs :=
    [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 4)
    , nc1IsImp (.var vt) (numConst 9), nc1IsImp (.var vt) (numConst 3)
    , nc1IsImp (.var vt) (numConst 12), nc1IsImp (.var vt) (numConst 7)
    , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 16) (.var vt) (numConst 48)
    , nc1IsoCheck 1 (.var vt) (.var vt) (numConst 48) (.var vt) (numConst 28)
    , nc1IsoCheck 2 (.var vt) (.var vt) (numConst 36) (.var vt) (numConst 25)
    , nc1IsoCheck 3 (.var vt) (.var vt) (numConst 19) (.var vt) (numConst 15) ]
  refine v0Cut1 (andListForm fs)
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxS) (andListForm fs)
      (Γ := [.mem (.var vt) nsAxS, .imp (.mem (.var vt) nsAxS) (andListForm fs)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
  refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  refine v0AndListCut fs 3 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  refine v0AndListCut fs 4 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
  refine v0AndListCut fs 5 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) ?_
  refine v0AndListCut fs 6 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))) ?_
  refine v0AndListCut fs 7 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) ?_
  refine v0AndListCut fs 8 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))) ?_
  refine v0AndListCut fs 9 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))))) ?_
  let v (k : Nat) := nc1Val (.var vt) (numConst k)
  refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
    (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 4).iff (.imp (v 16) (v 9)))
    (v0W (v0_nc1_isImp_num (.var vt) 4 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 9).iff (.imp (v 36) (v 19)))
    (v0W (v0_nc1_isImp_num (.var vt) 9 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 3).iff (.imp (v 12) (v 7)))
    (v0W (v0_nc1_isImp_num (.var vt) 3 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 12).iff (.imp (v 48) (v 25)))
    (v0W (v0_nc1_isImp_num (.var vt) 12 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 7).iff (.imp (v 28) (v 15)))
    (v0W (v0_nc1_isImp_num (.var vt) 7 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 16).iff (v 48))
    (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 16 48 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 48).iff (v 28))
    (v0W (v0_nc1_iso_num 1 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 48 28 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 36).iff (v 25))
    (v0W (v0_nc1_iso_num 2 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 36 25 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 19).iff (v 15))
    (v0W (v0_nc1_iso_num 3 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 19 15 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 16).iff (v 28))
    (v0W (buildV0ExtTT (v0EnvOf [v 16, v 48, v 28]) 3
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 12).iff (.imp (v 16) (v 36)))
    (v0W (buildV0ExtTT (v0EnvOf [v 12, v 48, v 25, v 16, v 36]) 5
      [.iff (.atom 0) (.imp (.atom 1) (.atom 2)), .iff (.atom 3) (.atom 1), .iff (.atom 4) (.atom 2)]
      [.iff (.atom 0) (.imp (.atom 3) (.atom 4))] (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 7).iff (.imp (v 16) (v 19)))
    (v0W (buildV0ExtTT (v0EnvOf [v 7, v 28, v 15, v 16, v 19]) 5
      [.iff (.atom 0) (.imp (.atom 1) (.atom 2)), .iff (.atom 3) (.atom 1), .iff (.atom 4) (.atom 2)]
      [.iff (.atom 0) (.imp (.atom 3) (.atom 4))] (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 4).iff (.imp (v 16) (.imp (v 36) (v 19))))
    (v0W (buildV0ExtTT (v0EnvOf [v 4, v 9, v 16, v 36, v 19]) 5
      [.iff (.atom 0) (.imp (.atom 2) (.atom 1)), .iff (.atom 1) (.imp (.atom 3) (.atom 4))]
      [.iff (.atom 0) (.imp (.atom 2) (.imp (.atom 3) (.atom 4)))] (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 3).iff (.imp (.imp (v 16) (v 36)) (.imp (v 16) (v 19))))
    (v0W (buildV0ExtTT (v0EnvOf [v 3, v 12, v 7, v 16, v 36, v 19]) 6
      [ .iff (.atom 0) (.imp (.atom 1) (.atom 2))
      , .iff (.atom 1) (.imp (.atom 3) (.atom 4))
      , .iff (.atom 2) (.imp (.atom 3) (.atom 5)) ]
      [.iff (.atom 0) (.imp (.imp (.atom 3) (.atom 4)) (.imp (.atom 3) (.atom 5)))] (by decide))
      (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 3, v 16, v 36, v 19]) 6
    [ .iff (.atom 0) (.imp (.atom 1) (.atom 2))
    , .iff (.atom 1) (.imp (.atom 3) (.imp (.atom 4) (.atom 5)))
    , .iff (.atom 2) (.imp (.imp (.atom 3) (.atom 4)) (.imp (.atom 3) (.atom 5))) ]
    [.atom 0] (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_Top (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) nsAxTop) (nc1At (.var vt) .one nsTop), .mem (.var vt) nsAxTop ]
      [nc1Val (.var vt) .one] := by
  have ⟨_, _, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  refine v0Cut1 (nc1At (.var vt) .one nsTop)
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxTop) (nc1At (.var vt) .one nsTop)
      (Γ := [.mem (.var vt) nsAxTop, .imp (.mem (.var vt) nsAxTop) (nc1At (.var vt) .one nsTop)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  exact v0W (v0_nc1_top_num (.var vt) h19 1 (by decide) (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_BotE (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) nsAxBotE) (andListForm [nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 4) nsBot])
      , .mem (.var vt) nsAxBotE ]
      [nc1Val (.var vt) .one] := by
  have ⟨_, _, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  let fs := [nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 4) nsBot]
  refine v0Cut1 (andListForm fs)
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxBotE) (andListForm fs)
      (Γ := [.mem (.var vt) nsAxBotE, .imp (.mem (.var vt) nsAxBotE) (andListForm fs)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
  refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine v0Cut1 ((nc1Val (.var vt) (numConst 1)).iff
      (.imp (nc1Val (.var vt) (numConst 4)) (nc1Val (.var vt) (numConst 3))))
    (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (nc1Val (.var vt) (numConst 4)))
    (v0W (v0_nc1_bot_num (.var vt) h19 4 (by decide) (by decide)) (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) .one, nc1Val (.var vt) (numConst 4),
    nc1Val (.var vt) (numConst 3)]) 3
    [.iff (.atom 0) (.imp (.atom 1) (.atom 2)), .neg (.atom 1)] [.atom 0] (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_NegI (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) nsAxNegI) (andListForm
          [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 4)
          , nc1At (.var vt) (numConst 9) nsBot, nc1At (.var vt) (numConst 3) nsNeg
          , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 16) (.var vt) (numConst 6) ])
      , .mem (.var vt) nsAxNegI ]
      [nc1Val (.var vt) .one] := by
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  let fs :=
    [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 4)
    , nc1At (.var vt) (numConst 9) nsBot, nc1At (.var vt) (numConst 3) nsNeg
    , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 16) (.var vt) (numConst 6) ]
  refine v0Cut1 (andListForm fs)
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxNegI) (andListForm fs)
      (Γ := [.mem (.var vt) nsAxNegI, .imp (.mem (.var vt) nsAxNegI) (andListForm fs)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
  refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  refine v0AndListCut fs 3 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  refine v0AndListCut fs 4 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
  let v (k : Nat) := nc1Val (.var vt) (numConst k)
  refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
    (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 4).iff (.imp (v 16) (v 9)))
    (v0W (v0_nc1_isImp_num (.var vt) 4 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (v 9))
    (v0W (v0_nc1_bot_num (.var vt) h19 9 (by decide) (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 3).iff (.neg (v 6)))
    (v0W (v0_nc1_neg_num (.var vt) 3 (by decide) (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 16).iff (v 6))
    (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 16 6 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 16, v 9, v 3, v 6]) 6
    [ .iff (.atom 0) (.imp (.atom 1) (.atom 4))
    , .iff (.atom 1) (.imp (.atom 2) (.atom 3))
    , .neg (.atom 3), .iff (.atom 4) (.neg (.atom 5)), .iff (.atom 2) (.atom 5) ]
    [.atom 0] (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_NegE (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) nsAxNegE) (andListForm
          [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 4) nsNeg
          , nc1IsImp (.var vt) (numConst 3), nc1At (.var vt) (numConst 7) nsBot
          , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 8) (.var vt) (numConst 12) ])
      , .mem (.var vt) nsAxNegE ]
      [nc1Val (.var vt) .one] := by
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  let fs :=
    [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 4) nsNeg
    , nc1IsImp (.var vt) (numConst 3), nc1At (.var vt) (numConst 7) nsBot
    , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 8) (.var vt) (numConst 12) ]
  refine v0Cut1 (andListForm fs)
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxNegE) (andListForm fs)
      (Γ := [.mem (.var vt) nsAxNegE, .imp (.mem (.var vt) nsAxNegE) (andListForm fs)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
  refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  refine v0AndListCut fs 3 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  refine v0AndListCut fs 4 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
  let v (k : Nat) := nc1Val (.var vt) (numConst k)
  refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
    (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 4).iff (.neg (v 8)))
    (v0W (v0_nc1_neg_num (.var vt) 4 (by decide) (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 3).iff (.imp (v 12) (v 7)))
    (v0W (v0_nc1_isImp_num (.var vt) 3 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (v 7))
    (v0W (v0_nc1_bot_num (.var vt) h19 7 (by decide) (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 8).iff (v 12))
    (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 8 12 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 8, v 3, v 12, v 7]) 6
    [ .iff (.atom 0) (.imp (.atom 1) (.atom 3))
    , .iff (.atom 1) (.neg (.atom 2))
    , .iff (.atom 3) (.imp (.atom 4) (.atom 5)), .neg (.atom 5), .iff (.atom 2) (.atom 4) ]
    [.atom 0] (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_DNE (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) nsAxDNE) (andListForm
          [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 4) nsNeg
          , nc1At (.var vt) (numConst 8) nsNeg
          , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 16) (.var vt) (numConst 3) ])
      , .mem (.var vt) nsAxDNE ]
      [nc1Val (.var vt) .one] := by
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  let fs :=
    [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 4) nsNeg
    , nc1At (.var vt) (numConst 8) nsNeg
    , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 16) (.var vt) (numConst 3) ]
  refine v0Cut1 (andListForm fs)
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxDNE) (andListForm fs)
      (Γ := [.mem (.var vt) nsAxDNE, .imp (.mem (.var vt) nsAxDNE) (andListForm fs)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
  refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  refine v0AndListCut fs 3 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  let v (k : Nat) := nc1Val (.var vt) (numConst k)
  refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
    (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 4).iff (.neg (v 8)))
    (v0W (v0_nc1_neg_num (.var vt) 4 (by decide) (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 8).iff (.neg (v 16)))
    (v0W (v0_nc1_neg_num (.var vt) 8 (by decide) (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 16).iff (v 3))
    (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 16 3 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 8, v 16, v 3]) 5
    [ .iff (.atom 0) (.imp (.atom 1) (.atom 4))
    , .iff (.atom 1) (.neg (.atom 2)), .iff (.atom 2) (.neg (.atom 3)), .iff (.atom 3) (.atom 4) ]
    [.atom 0] (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_AndI (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) nsAxAndI) (andListForm
          [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 3)
          , nc1At (.var vt) (numConst 7) nsAnd
          , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 4) (.var vt) (numConst 14)
          , nc1IsoCheck 1 (.var vt) (.var vt) (numConst 12) (.var vt) (numConst 15) ])
      , .mem (.var vt) nsAxAndI ]
      [nc1Val (.var vt) .one] := by
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  let fs :=
    [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 3)
    , nc1At (.var vt) (numConst 7) nsAnd
    , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 4) (.var vt) (numConst 14)
    , nc1IsoCheck 1 (.var vt) (.var vt) (numConst 12) (.var vt) (numConst 15) ]
  refine v0Cut1 (andListForm fs)
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxAndI) (andListForm fs)
      (Γ := [.mem (.var vt) nsAxAndI, .imp (.mem (.var vt) nsAxAndI) (andListForm fs)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
  refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  refine v0AndListCut fs 3 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  refine v0AndListCut fs 4 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
  let v (k : Nat) := nc1Val (.var vt) (numConst k)
  refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
    (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 3).iff (.imp (v 12) (v 7)))
    (v0W (v0_nc1_isImp_num (.var vt) 3 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 7).iff (.and (v 14) (v 15)))
    (v0W (v0_nc1_and_num (.var vt) 7 (by decide) (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 4).iff (v 14))
    (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 4 14 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 12).iff (v 15))
    (v0W (v0_nc1_iso_num 1 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 12 15 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 3, v 12, v 7, v 14, v 15]) 7
    [ .iff (.atom 0) (.imp (.atom 1) (.atom 2)), .iff (.atom 2) (.imp (.atom 3) (.atom 4))
    , .iff (.atom 4) (.and (.atom 5) (.atom 6)), .iff (.atom 1) (.atom 5), .iff (.atom 3) (.atom 6) ]
    [.atom 0] (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_AndE (vt : Nat) (hvt : 30 < vt) (leftBranch : Bool) :
    let tag := cond leftBranch nsAxAndEL nsAxAndER
    let child := cond leftBranch (numConst 8) (numConst 9)
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) tag) (andListForm
          [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 4) nsAnd
          , nc1IsoCheck 0 (.var vt) (.var vt) child (.var vt) (numConst 3) ])
      , .mem (.var vt) tag ]
      [nc1Val (.var vt) .one] := by
  intro tag child
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  cases leftBranch
  · dsimp only [tag, child, cond]
    let fs :=
      [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 4) nsAnd
      , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 9) (.var vt) (numConst 3) ]
    refine v0Cut1 (andListForm fs)
      (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxAndER) (andListForm fs)
        (Γ := [.mem (.var vt) nsAxAndER, .imp (.mem (.var vt) nsAxAndER) (andListForm fs)])
        (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
    refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
    refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    let v (k : Nat) := nc1Val (.var vt) (numConst k)
    refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
      (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((v 4).iff (.and (v 8) (v 9)))
      (v0W (v0_nc1_and_num (.var vt) 4 (by decide) (by decide)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((v 9).iff (v 3))
      (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
        h14 h15 h19 h14 h15 h19 h14 h15 h19 9 3 (by decide) (by decide) (by decide) (by decide))
        (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 8, v 9, v 3]) 5
      [.iff (.atom 0) (.imp (.atom 1) (.atom 4)), .iff (.atom 1) (.and (.atom 2) (.atom 3)),
       .iff (.atom 3) (.atom 4)] [.atom 0] (by decide)) (by v0r) (by v0r)
  · dsimp only [tag, child, cond]
    let fs :=
      [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 4) nsAnd
      , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 8) (.var vt) (numConst 3) ]
    refine v0Cut1 (andListForm fs)
      (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxAndEL) (andListForm fs)
        (Γ := [.mem (.var vt) nsAxAndEL, .imp (.mem (.var vt) nsAxAndEL) (andListForm fs)])
        (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
    refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
    refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    let v (k : Nat) := nc1Val (.var vt) (numConst k)
    refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
      (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((v 4).iff (.and (v 8) (v 9)))
      (v0W (v0_nc1_and_num (.var vt) 4 (by decide) (by decide)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((v 8).iff (v 3))
      (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
        h14 h15 h19 h14 h15 h19 h14 h15 h19 8 3 (by decide) (by decide) (by decide) (by decide))
        (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 8, v 9, v 3]) 5
      [.iff (.atom 0) (.imp (.atom 1) (.atom 4)), .iff (.atom 1) (.and (.atom 2) (.atom 3)),
       .iff (.atom 2) (.atom 4)] [.atom 0] (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_OrI (vt : Nat) (hvt : 30 < vt) (leftBranch : Bool) :
    let tag := cond leftBranch nsAxOrIL nsAxOrIR
    let child := cond leftBranch (numConst 6) (numConst 7)
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) tag) (andListForm
          [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 3) nsOr
          , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 4) (.var vt) child ])
      , .mem (.var vt) tag ]
      [nc1Val (.var vt) .one] := by
  intro tag child
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  cases leftBranch
  · dsimp only [tag, child, cond]
    let fs :=
      [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 3) nsOr
      , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 4) (.var vt) (numConst 7) ]
    refine v0Cut1 (andListForm fs)
      (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxOrIR) (andListForm fs)
        (Γ := [.mem (.var vt) nsAxOrIR, .imp (.mem (.var vt) nsAxOrIR) (andListForm fs)])
        (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
    refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
    refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    let v (k : Nat) := nc1Val (.var vt) (numConst k)
    refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
      (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((v 3).iff (.or (v 6) (v 7)))
      (v0W (v0_nc1_or_num (.var vt) 3 (by decide) (by decide)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((v 4).iff (v 7))
      (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
        h14 h15 h19 h14 h15 h19 h14 h15 h19 4 7 (by decide) (by decide) (by decide) (by decide))
        (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 3, v 6, v 7]) 5
      [.iff (.atom 0) (.imp (.atom 1) (.atom 2)), .iff (.atom 2) (.or (.atom 3) (.atom 4)),
       .iff (.atom 1) (.atom 4)] [.atom 0] (by decide)) (by v0r) (by v0r)
  · dsimp only [tag, child, cond]
    let fs :=
      [ nc1IsImp (.var vt) .one, nc1At (.var vt) (numConst 3) nsOr
      , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 4) (.var vt) (numConst 6) ]
    refine v0Cut1 (andListForm fs)
      (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxOrIL) (andListForm fs)
        (Γ := [.mem (.var vt) nsAxOrIL, .imp (.mem (.var vt) nsAxOrIL) (andListForm fs)])
        (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
    refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
    refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    let v (k : Nat) := nc1Val (.var vt) (numConst k)
    refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
      (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((v 3).iff (.or (v 6) (v 7)))
      (v0W (v0_nc1_or_num (.var vt) 3 (by decide) (by decide)) (by v0r) (by v0r)) ?_
    refine v0Cut1 ((v 4).iff (v 6))
      (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
        h14 h15 h19 h14 h15 h19 h14 h15 h19 4 6 (by decide) (by decide) (by decide) (by decide))
        (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 3, v 6, v 7]) 5
      [.iff (.atom 0) (.imp (.atom 1) (.atom 2)), .iff (.atom 2) (.or (.atom 3) (.atom 4)),
       .iff (.atom 1) (.atom 3)] [.atom 0] (by decide)) (by v0r) (by v0r)

private def v0_nc1_rule_OrE (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .imp (.mem (.var vt) nsAxOrE) (andListForm
          [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 4)
          , nc1IsImp (.var vt) (numConst 3), nc1IsImp (.var vt) (numConst 12)
          , nc1IsImp (.var vt) (numConst 7), nc1At (.var vt) (numConst 28) nsOr
          , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 16) (.var vt) (numConst 56)
          , nc1IsoCheck 1 (.var vt) (.var vt) (numConst 48) (.var vt) (numConst 57)
          , nc1IsoCheck 2 (.var vt) (.var vt) (numConst 9) (.var vt) (numConst 25)
          , nc1IsoCheck 3 (.var vt) (.var vt) (numConst 25) (.var vt) (numConst 15) ])
      , .mem (.var vt) nsAxOrE ]
      [nc1Val (.var vt) .one] := by
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  let fs :=
    [ nc1IsImp (.var vt) .one, nc1IsImp (.var vt) (numConst 4)
    , nc1IsImp (.var vt) (numConst 3), nc1IsImp (.var vt) (numConst 12)
    , nc1IsImp (.var vt) (numConst 7), nc1At (.var vt) (numConst 28) nsOr
    , nc1IsoCheck 0 (.var vt) (.var vt) (numConst 16) (.var vt) (numConst 56)
    , nc1IsoCheck 1 (.var vt) (.var vt) (numConst 48) (.var vt) (numConst 57)
    , nc1IsoCheck 2 (.var vt) (.var vt) (numConst 9) (.var vt) (numConst 25)
    , nc1IsoCheck 3 (.var vt) (.var vt) (numConst 25) (.var vt) (numConst 15) ]
  refine v0Cut1 (andListForm fs)
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsAxOrE) (andListForm fs)
      (Γ := [.mem (.var vt) nsAxOrE, .imp (.mem (.var vt) nsAxOrE) (andListForm fs)])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
  refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine v0AndListCut fs 2 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  refine v0AndListCut fs 3 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  refine v0AndListCut fs 4 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
  refine v0AndListCut fs 5 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) ?_
  refine v0AndListCut fs 6 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))) ?_
  refine v0AndListCut fs 7 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) ?_
  refine v0AndListCut fs 8 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))) ?_
  refine v0AndListCut fs 9 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))))) ?_
  let v (k : Nat) := nc1Val (.var vt) (numConst k)
  refine v0Cut1 ((v 1).iff (.imp (v 4) (v 3)))
    (v0W (v0_nc1_isImp_num (.var vt) 1 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 4).iff (.imp (v 16) (v 9)))
    (v0W (v0_nc1_isImp_num (.var vt) 4 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 3).iff (.imp (v 12) (v 7)))
    (v0W (v0_nc1_isImp_num (.var vt) 3 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 12).iff (.imp (v 48) (v 25)))
    (v0W (v0_nc1_isImp_num (.var vt) 12 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 7).iff (.imp (v 28) (v 15)))
    (v0W (v0_nc1_isImp_num (.var vt) 7 (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 28).iff (.or (v 56) (v 57)))
    (v0W (v0_nc1_or_num (.var vt) 28 (by decide) (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 16).iff (v 56))
    (v0W (v0_nc1_iso_num 0 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 16 56 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 48).iff (v 57))
    (v0W (v0_nc1_iso_num 1 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 48 57 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 9).iff (v 25))
    (v0W (v0_nc1_iso_num 2 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 9 25 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 25).iff (v 15))
    (v0W (v0_nc1_iso_num 3 (.var vt) (.var vt) (.var vt)
      h14 h15 h19 h14 h15 h19 h14 h15 h19 25 15 (by decide) (by decide) (by decide) (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 9).iff (v 15))
    (v0W (buildV0ExtTT (v0EnvOf [v 9, v 25, v 15]) 3
      [.iff (.atom 0) (.atom 1), .iff (.atom 1) (.atom 2)] [.iff (.atom 0) (.atom 2)] (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 12).iff (.imp (v 48) (v 9)))
    (v0W (buildV0ExtTT (v0EnvOf [v 12, v 48, v 25, v 9]) 4
      [.iff (.atom 0) (.imp (.atom 1) (.atom 2)), .iff (.atom 3) (.atom 2)]
      [.iff (.atom 0) (.imp (.atom 1) (.atom 3))] (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 28).iff (.or (v 16) (v 48)))
    (v0W (buildV0ExtTT (v0EnvOf [v 28, v 56, v 57, v 16, v 48]) 5
      [.iff (.atom 0) (.or (.atom 1) (.atom 2)), .iff (.atom 3) (.atom 1), .iff (.atom 4) (.atom 2)]
      [.iff (.atom 0) (.or (.atom 3) (.atom 4))] (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 7).iff (.imp (.or (v 16) (v 48)) (v 9)))
    (v0W (buildV0ExtTT (v0EnvOf [v 7, v 28, v 15, v 16, v 48, v 9]) 6
      [ .iff (.atom 0) (.imp (.atom 1) (.atom 2))
      , .iff (.atom 1) (.or (.atom 3) (.atom 4)), .iff (.atom 5) (.atom 2) ]
      [.iff (.atom 0) (.imp (.or (.atom 3) (.atom 4)) (.atom 5))] (by decide)) (by v0r) (by v0r)) ?_
  refine v0Cut1 ((v 3).iff (.imp (.imp (v 48) (v 9)) (.imp (.or (v 16) (v 48)) (v 9))))
    (v0W (buildV0ExtTT (v0EnvOf [v 3, v 12, v 7, v 16, v 48, v 9]) 6
      [ .iff (.atom 0) (.imp (.atom 1) (.atom 2))
      , .iff (.atom 1) (.imp (.atom 4) (.atom 5))
      , .iff (.atom 2) (.imp (.or (.atom 3) (.atom 4)) (.atom 5)) ]
      [.iff (.atom 0) (.imp (.imp (.atom 4) (.atom 5)) (.imp (.or (.atom 3) (.atom 4)) (.atom 5)))]
      (by decide)) (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [v 1, v 4, v 3, v 16, v 48, v 9]) 6
    [ .iff (.atom 0) (.imp (.atom 1) (.atom 2))
    , .iff (.atom 1) (.imp (.atom 3) (.atom 5))
    , .iff (.atom 2) (.imp (.imp (.atom 4) (.atom 5)) (.imp (.or (.atom 3) (.atom 4)) (.atom 5))) ]
    [.atom 0] (by decide)) (by v0r) (by v0r)

private def nc1MPBody (t i j : NumTerm) : SigmaB0Form :=
  andListForm
    [ mem2D nsMPL (.var nvM) t i
    , mem2D nsMPR (.var nvM) t j
    , nc1IsImp i .one
    , nc1IsoCheck 0 t i (numConst 4) j .one
    , nc1IsoCheck 1 t i (numConst 3) t .one ]

private theorem sameShape_nc1MPBody {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {t t' i i' j j' : NumTerm}
    (ht14 : numTermHasVar 14 t = false) (ht14' : numTermHasVar 14 t' = false)
    (ht15 : numTermHasVar 15 t = false) (ht15' : numTermHasVar 15 t' = false)
    (ht19 : numTermHasVar 19 t = false) (ht19' : numTermHasVar 19 t' = false)
    (hi14 : numTermHasVar 14 i = false) (hi14' : numTermHasVar 14 i' = false)
    (hi15 : numTermHasVar 15 i = false) (hi15' : numTermHasVar 15 i' = false)
    (hi19 : numTermHasVar 19 i = false) (hi19' : numTermHasVar 19 i' = false)
    (hj14 : numTermHasVar 14 j = false) (hj14' : numTermHasVar 14 j' = false)
    (hj15 : numTermHasVar 15 j = false) (hj15' : numTermHasVar 15 j' = false)
    (hj19 : numTermHasVar 19 j = false) (hj19' : numTermHasVar 19 j' = false)
    (hA : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvA) = evalSub s₂ ρ L (.var nvA))
    (hM : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvM) = evalSub s₂ ρ L (.var nvM))
    (hN : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var nvN) = evalSub s₂ ρ L (.var nvN))
    (ht : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L t = evalSub s₂ ρ L t')
    (hi : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L i = evalSub s₂ ρ L i')
    (hj : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L j = evalSub s₂ ρ L j') :
    SameArithShapeEnv C s₁ s₂ (nc1MPBody t i j) (nc1MPBody t' i' j') := by
  dsimp only [nc1MPBody, andListForm]
  exact ⟨mem2D_shape nsMPL hM ht hi, mem2D_shape nsMPR hM ht hj,
    sameShape_nc1IsImp hM hA hi (fun _ _ _ => rfl),
    sameShape_nc1IsoCheck_left 0 ht14 ht14' ht15 ht15' ht19 ht19' hi14 hi14' hi15 hi15' hi19 hi19'
      hj14 hj14' hj15 hj15' hj19 hj19' hA hM hN ht hi (fun _ _ _ => rfl) hj (fun _ _ _ => rfl),
    sameShape_nc1IsoCheck_left 1 ht14 ht14' ht15 ht15' ht19 ht19' hi14 hi14' hi15 hi15' hi19 hi19'
      ht14 ht14' ht15 ht15' ht19 ht19' hA hM hN ht hi (fun _ _ _ => rfl) ht (fun _ _ _ => rfl)⟩

private def v0_nc1_rule_MP (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .bAll 22 (.var vt) (nc1Val (.var 22) .one)
      , .imp (.mem (.var vt) nsMP) (.bEx 16 (.var vt) (.bEx 17 (.var vt)
          (nc1MPBody (.var vt) (.var 16) (.var 17))))
      , .mem (.var vt) nsMP ]
      [nc1Val (.var vt) .one] := by
  have ⟨h14, h15, h19⟩ := nc1_hasVar_lt_30_false vt hvt
  refine v0Cut1 (.bEx 16 (.var vt) (.bEx 17 (.var vt) (nc1MPBody (.var vt) (.var 16) (.var 17))))
    (v0W (v0_imp_elim_mem (.mem (.var vt) nsMP)
      (.bEx 16 (.var vt) (.bEx 17 (.var vt) (nc1MPBody (.var vt) (.var 16) (.var 17))))
      (Γ := [ .mem (.var vt) nsMP
            , .imp (.mem (.var vt) nsMP)
                (.bEx 16 (.var vt) (.bEx 17 (.var vt) (nc1MPBody (.var vt) (.var 16) (.var 17)))) ])
      (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
  refine v0BExElimMem 16 (.var vt) (.bEx 17 (.var vt) (nc1MPBody (.var vt) (.var 16) (.var 17)))
    (by v0m) (fun vi => .bEx 17 (.var vt) (nc1MPBody (.var vt) (.var vi) (.var 17)))
    (fun vi hvi => by
      have hvt_lt_vi : vt < vi := by
        have h1 : (SigmaB0Form.bEx 17 (.var vt) (nc1MPBody (.var vt) (.var 16) (.var 17))).maxVar < vi :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hvi
        dsimp only [nc1MPBody, andListForm, mem2D, SigmaB0Form.maxVar, NumTerm.maxVar] at h1; omega
      exact ⟨fun ρ L _ => evalSub_update_unused .var 16 (.var vi) ρ L (.var vt)
          (decide_eq_false (by omega)), fun sj =>
        sameShape_nc1MPBody
          (decide_eq_false (by omega)) (decide_eq_false (by omega))
          (decide_eq_false (by omega)) (decide_eq_false (by omega))
          (decide_eq_false (by omega)) (decide_eq_false (by omega))
          rfl (decide_eq_false (by omega)) rfl (decide_eq_false (by omega)) rfl (decide_eq_false (by omega))
          rfl rfl rfl rfl rfl rfl
          (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 17 sj ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 16 (.var vi) ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 17 sj ρ L (.var vt) (decide_eq_false (by omega))])
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 17 sj ρ L (.var 16) rfl,
              evalSub_update_unused _ 17 sj ρ L (.var vi) (decide_eq_false (by omega))]
            dsimp only [evalSub]; simp [updateEnv])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩)
    fun vi hvi => by
      have hvt_lt_vi : vt < vi := by
        have h1 : (SigmaB0Form.bEx 17 (.var vt) (nc1MPBody (.var vt) (.var 16) (.var 17))).maxVar < vi :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hvi
        dsimp only [nc1MPBody, andListForm, mem2D, SigmaB0Form.maxVar, NumTerm.maxVar] at h1; omega
      have ⟨hi14, hi15, hi19⟩ := nc1_hasVar_lt_30_false vi (by omega)
      refine v0BExElimMem 17 (.var vt) (nc1MPBody (.var vt) (.var vi) (.var 17)) (by v0m)
        (fun vj => nc1MPBody (.var vt) (.var vi) (.var vj))
        (fun vj hvj => by
          have hvi_lt_vj : vi < vj := by
            have h1 : (nc1MPBody (.var vt) (.var vi) (.var 17)).maxVar < vj :=
              Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hvj
            dsimp only [nc1MPBody, andListForm, mem2D, SigmaB0Form.maxVar, NumTerm.maxVar] at h1; omega
          exact sameShape_nc1MPBody
            (decide_eq_false (by omega)) (decide_eq_false (by omega))
            (decide_eq_false (by omega)) (decide_eq_false (by omega))
            (decide_eq_false (by omega)) (decide_eq_false (by omega))
            (decide_eq_false (by omega)) (decide_eq_false (by omega))
            (decide_eq_false (by omega)) (decide_eq_false (by omega))
            (decide_eq_false (by omega)) (decide_eq_false (by omega))
            rfl (decide_eq_false (by omega)) rfl (decide_eq_false (by omega)) rfl (decide_eq_false (by omega))
            (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun ρ L _ => evalSub_update_unused .var 17 (.var vj) ρ L (.var vt) (decide_eq_false (by omega)))
            (fun ρ L _ => evalSub_update_unused .var 17 (.var vj) ρ L (.var vi) (decide_eq_false (by omega)))
            (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]))
        fun vj hvj => by
          have hvi_lt_vj : vi < vj := by
            have h1 : (nc1MPBody (.var vt) (.var vi) (.var 17)).maxVar < vj :=
              Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hvj
            dsimp only [nc1MPBody, andListForm, mem2D, SigmaB0Form.maxVar, NumTerm.maxVar] at h1; omega
          have ⟨hj14, hj15, hj19⟩ := nc1_hasVar_lt_30_false vj (by omega)
          dsimp only [nc1MPBody]
          let mpFs :=
            [ mem2D nsMPL (.var nvM) (.var vt) (.var vi)
            , mem2D nsMPR (.var nvM) (.var vt) (.var vj)
            , nc1IsImp (.var vi) .one
            , nc1IsoCheck 0 (.var vt) (.var vi) (numConst 4) (.var vj) .one
            , nc1IsoCheck 1 (.var vt) (.var vi) (numConst 3) (.var vt) .one ]
          refine v0AndListCut mpFs 2 _ rfl (by v0m) ?_
          refine v0AndListCut mpFs 3 _ rfl (by v0m) ?_
          refine v0AndListCut mpFs 4 _ rfl (by v0m) ?_
          have hviM : V0ExtProof [.lt (.var vi) (.var vt), .lt (.var vt) (.var nvM)] [.lt (.var vi) (.var nvM)] :=
            v0Arith2 (.lt (.var vi) (.var vt)) (.lt (.var vt) (.var nvM)) (.lt (.var vi) (.var nvM))
              rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          have hvjM : V0ExtProof [.lt (.var vj) (.var vt), .lt (.var vt) (.var nvM)] [.lt (.var vj) (.var nvM)] :=
            v0Arith2 (.lt (.var vj) (.var vt)) (.lt (.var vt) (.var nvM)) (.lt (.var vj) (.var nvM))
              rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          refine v0Cut1 (.lt (.var vi) (.var nvM)) (v0W hviM (by v0r) (by v0r)) ?_
          refine v0Cut1 (.lt (.var vj) (.var nvM)) (v0W hvjM (by v0r) (by v0r)) ?_
          refine v0BAllUseMem 22 (.var vt) (.var vi) (nc1Val (.var 22) .one) (nc1Val (.var vi) .one)
            (by v0m) (sameShape_nc1Val (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]) (fun _ _ _ => rfl))
            (v0W (.ax (.lt (.var vi) (.var vt))) (by v0r) (by v0r)) ?_
          refine v0BAllUseMem 22 (.var vt) (.var vj) (nc1Val (.var 22) .one) (nc1Val (.var vj) .one)
            (by v0m) (sameShape_nc1Val (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]) (fun _ _ _ => rfl))
            (v0W (.ax (.lt (.var vj) (.var vt))) (by v0r) (by v0r)) ?_
          refine v0Cut1 ((nc1Val (.var vi) (numConst 1)).iff
              (.imp (nc1Val (.var vi) (numConst 4)) (nc1Val (.var vi) (numConst 3))))
            (v0W (v0_nc1_isImp_num (.var vi) 1 (by decide)) (by v0r) (by v0r)) ?_
          refine v0Cut1 ((nc1Val (.var vi) (numConst 4)).iff (nc1Val (.var vj) (numConst 1)))
            (v0W (v0_nc1_iso_num 0 (.var vt) (.var vi) (.var vj)
              h14 h15 h19 hi14 hi15 hi19 hj14 hj15 hj19 4 1 (by decide) (by decide) (by decide) (by decide))
              (by v0r) (by v0r)) ?_
          refine v0Cut1 ((nc1Val (.var vi) (numConst 3)).iff (nc1Val (.var vt) (numConst 1)))
            (v0W (v0_nc1_iso_num 1 (.var vt) (.var vi) (.var vt)
              h14 h15 h19 hi14 hi15 hi19 h14 h15 h19 3 1 (by decide) (by decide) (by decide) (by decide))
              (by v0r) (by v0r)) ?_
          exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vi) .one, nc1Val (.var vj) .one,
            nc1Val (.var vi) (numConst 4), nc1Val (.var vi) (numConst 3), nc1Val (.var vt) .one]) 5
            [.atom 0, .atom 1, .iff (.atom 0) (.imp (.atom 2) (.atom 3)),
             .iff (.atom 2) (.atom 1), .iff (.atom 3) (.atom 4)]
            [.atom 4] (by decide)) (by v0r) (by v0r)

/-- Step-level soundness: any valid step `vt > 30` with `vt < nvM` whose predecessors evaluate to
true also evaluates to true at root `m = 1`. -/
def v0_nc1_step_sound (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , .bAll 22 (.var vt) (nc1Val (.var 22) .one) ]
      [nc1Val (.var vt) .one] := by
  let stepFs :=
    [ orListForm (nc1RuleTags.map fun R => .mem (.var vt) R)
    , nc1StepRuleCond (.var vt) ]
  refine v0Cut1 (andListForm stepFs) (v0W (v0_nc1_step_valid vt hvt) (by v0r) (by v0r)) ?_
  refine v0AndListCut stepFs 0 (orListForm (nc1RuleTags.map fun R => .mem (.var vt) R)) rfl
    List.mem_cons_self ?_
  refine v0AndListCut stepFs 1 (nc1StepRuleCond (.var vt)) rfl
    (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  let ruleTags : List SigmaB0Form := nc1RuleTags.map fun R => .mem (.var vt) R
  refine v0OrListElimMem ruleTags (by v0m) fun idx hidx => ?_
  dsimp only [nc1StepRuleCond] at *
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | idx
  · -- 0: nsAxK
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 0 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (v0_nc1_rule_K vt hvt) (by v0r) (by v0r)
  · -- 1: nsAxS
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 1 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (v0_nc1_rule_S vt hvt) (by v0r) (by v0r)
  · -- 2: nsAxTop
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 2 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (v0_nc1_rule_Top vt hvt) (by v0r) (by v0r)
  · -- 3: nsAxBotE
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 3 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (v0_nc1_rule_BotE vt hvt) (by v0r) (by v0r)
  · -- 4: nsAxNegI
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 4 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (v0_nc1_rule_NegI vt hvt) (by v0r) (by v0r)
  · -- 5: nsAxNegE
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 5 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (v0_nc1_rule_NegE vt hvt) (by v0r) (by v0r)
  · -- 6: nsAxDNE
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 6 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (v0_nc1_rule_DNE vt hvt) (by v0r) (by v0r)
  · -- 7: nsAxAndI
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 7 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (v0_nc1_rule_AndI vt hvt) (by v0r) (by v0r)
  · -- 8: nsAxAndEL
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 8 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (by simpa only [Bool.cond_true] using v0_nc1_rule_AndE vt hvt true) (by v0r) (by v0r)
  · -- 9: nsAxAndER
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 9 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (by simpa only [Bool.cond_false] using v0_nc1_rule_AndE vt hvt false) (by v0r) (by v0r)
  · -- 10: nsAxOrIL
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 10 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (by simpa only [Bool.cond_true] using v0_nc1_rule_OrI vt hvt true) (by v0r) (by v0r)
  · -- 11: nsAxOrIR
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 11 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (by simpa only [Bool.cond_false] using v0_nc1_rule_OrI vt hvt false) (by v0r) (by v0r)
  · -- 12: nsAxOrE
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 12 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    exact v0W (v0_nc1_rule_OrE vt hvt) (by v0r) (by v0r)
  · -- 13: nsMP
    dsimp only [ruleTags, nc1RuleTags, List.map, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some]
    refine v0AndListAtMem _ 13 (by v0m) ?_
    dsimp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have hmp := v0_nc1_rule_MP vt hvt
    dsimp only [nc1MPBody] at hmp
    exact v0W hmp (by v0r) (by v0r)
  · dsimp only [ruleTags, nc1RuleTags, List.map, List.length] at hidx
    exact absurd hidx (by omega)

/-- Global step-soundness by `Σ^B_0`-IND: every step `t < nvM` evaluates to true at root `1`. -/
def v0_nc1_all_steps_sound :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode] [.bAll 22 (.var nvM) (nc1Val (.var 22) .one)] := by
  let mkPhi : NumTerm → SigmaB0Form := fun q =>
    .imp (.le q (.var nvM)) (.bAll 22 q (nc1Val (.var 22) .one))
  have hsh : ∀ s : NumTerm, (∀ y, 10 ≤ y → y < 31 → numTermHasVar y s = false) →
      SameArithShapeEnv [] (updateEnv NumTerm.var 28 s) NumTerm.var (mkPhi (.var 28)) (mkPhi s) :=
    fun s _ =>
      ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show (nvM : Nat) ≠ 28 by decide],
       ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv], fun _ =>
        sameShape_nc1Val
          (fun _ _ _ => rfl)
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
          (fun _ _ _ => rfl)⟩⟩
  have hbase : V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode] [mkPhi .zero] := by
    refine v0ImpR _ _ ?_
    refine v0BAllIntro 22 .zero (nc1Val (.var 22) .one) (fun ws => nc1Val (.var ws) .one)
      (fun _ _ => sameShape_nc1Val (fun _ _ _ => rfl)
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]) (fun _ _ _ => rfl))
      fun ws _ => v0W (v0ArithFalse (.lt (.var ws) .zero) rfl fun ρ L => by
        dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_false (by omega)) (by v0r) (by v0r)
  have hstep : ∀ z : Nat, max 31 (max (mkPhi (.var 28)).maxVar
      (listMaxVar [bfvForm nc1BFVSpec sBFV, nc1ValidCode])) < z →
      V0ExtProof (mkPhi (.var z) :: [bfvForm nc1BFVSpec sBFV, nc1ValidCode])
        [mkPhi (.add (.var z) .one)] := fun z hz => by
    have hz30 : 30 < z := by have := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz; omega
    refine v0ImpR _ _ ?_
    refine v0Cut1 (.le (.var z) (.var nvM))
      (v0W (v0Arith1 (Γ := [.le (.add (.var z) .one) (.var nvM)]) (Δ := [.le (.var z) (.var nvM)])
        (.le (.add (.var z) .one) (.var nvM)) (.le (.var z) (.var nvM)) rfl rfl
        fun ρ L h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.lt (.var z) (.var nvM))
      (v0W (v0Arith1 (Γ := [.le (.add (.var z) .one) (.var nvM)]) (Δ := [.lt (.var z) (.var nvM)])
        (.le (.add (.var z) .one) (.var nvM)) (.lt (.var z) (.var nvM)) rfl rfl
        fun ρ L h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
    refine v0Cut1 (.bAll 22 (.var z) (nc1Val (.var 22) .one))
      (v0W (v0_imp_elim_mem (.le (.var z) (.var nvM)) (.bAll 22 (.var z) (nc1Val (.var 22) .one))
        (Γ := [.le (.var z) (.var nvM), mkPhi (.var z)]) (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
    refine v0BAllIntro 22 (.add (.var z) .one) (nc1Val (.var 22) .one)
      (fun ws => nc1Val (.var ws) .one)
      (fun _ _ => sameShape_nc1Val (fun _ _ _ => rfl)
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]) (fun _ _ _ => rfl))
      fun ws hws => by
        refine v0ArithSplit (.var z) (.var ws) ?_ ?_
        · -- `z ≤ ws`, combined with `ws < z + 1`, yields `z = ws`
          have heq : V0ExtProof [.le (.var z) (.var ws), .lt (.var ws) (.add (.var z) .one)]
              [.eq (.var z) (.var ws)] :=
            v0Arith2 (.le (.var z) (.var ws)) (.lt (.var ws) (.add (.var z) .one))
              (.eq (.var z) (.var ws)) rfl rfl rfl
              fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
          refine v0Cut1 (.eq (.var z) (.var ws)) (v0W heq (by v0r) (by v0r)) ?_
          refine v0Cut1 (nc1Val (.var z) .one) (v0W (v0_nc1_step_sound z hz30) (by v0r) (by v0r)) ?_
          refine v0Cut1 (.eq .one .one)
            (v0W (v0ArithTrue (.eq .one .one) rfl fun _ _ => rfl) (by v0r) (by v0r)) ?_
          exact v0W (v0_nc1Val_eqCong (.var z) .one (.var ws) .one) (by v0r) (by v0r)
        · -- `ws < z`: instantiate inductive hypothesis at `ws`
          exact v0BAllUseMem 22 (.var z) (.var ws) (nc1Val (.var 22) .one) (nc1Val (.var ws) .one)
            (by v0m) (sameShape_nc1Val (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]) (fun _ _ _ => rfl))
            (v0W (.ax (.lt (.var ws) (.var z))) (by v0r) (by v0r))
            (v0W (.ax (nc1Val (.var ws) .one)) (by v0r) (by v0r))
  have hind := v0IndCleanRange 28 10 31 mkPhi (.var nvM)
    (fun y hy1 _ => by dsimp only [numTermHasVar, nvM]; exact decide_eq_false (by omega)) hsh hbase hstep
  refine v0Cut1 (mkPhi (.var nvM)) hind ?_
  refine v0Cut1 (.le (.var nvM) (.var nvM))
    (v0W (v0ArithTrue (.le (.var nvM) (.var nvM)) rfl fun ρ L => by
      dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (Nat.le_refl _)) (by v0r) (by v0r)) ?_
  exact v0W (v0_imp_elim_mem (.le (.var nvM) (.var nvM)) (.bAll 22 (.var nvM) (nc1Val (.var 22) .one))
    (Γ := [.le (.var nvM) (.var nvM), mkPhi (.var nvM)]) (by v0m) (by v0m)) (by v0r) (by v0r)

/-! ## Section 4: Final-Step CNF Contradiction & `VNC¹ ⊢ RFN(NC¹-Frege / Frege)` -/

/-- Predecessor existence: `0 < nvM` implies `∃ 10 < nvM, 10 + 1 = nvM` inside `V⁰`. -/
def v0_nc1_pred_exists :
    V0ExtProof [.lt .zero (.var nvM)] [.bEx 10 (.var nvM) (.eq (.add (.var 10) .one) (.var nvM))] := by
  let mkPhi : NumTerm → SigmaB0Form := fun q =>
    .imp (.lt .zero q) (.bEx 10 q (.eq (.add (.var 10) .one) q))
  have hsh : ∀ s : NumTerm, (∀ y, 10 ≤ y → y < 31 → numTermHasVar y s = false) →
      SameArithShapeEnv [] (updateEnv NumTerm.var 28 s) NumTerm.var (mkPhi (.var 28)) (mkPhi s) :=
    fun s hs =>
      ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
       ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv], fun sv =>
        fun ρ L _ => by
          change evalSub (updateEnv (updateEnv NumTerm.var 28 s) 10 sv) ρ L (.var 10) + 1 =
              evalSub (updateEnv (updateEnv NumTerm.var 28 s) 10 sv) ρ L (.var 28) ↔
            evalSub (updateEnv NumTerm.var 10 sv) ρ L (.var 10) + 1 =
              evalSub (updateEnv NumTerm.var 10 sv) ρ L s
          rw [evalSub_update_unused _ 10 sv ρ L (.var 28) rfl,
            evalSub_update_unused _ 10 sv ρ L s (hs 10 (by omega) (by omega))]
          dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv]⟩⟩
  have hbase : V0ExtProof [] [mkPhi .zero] :=
    v0ImpR (.lt .zero .zero) _
      (v0W (v0ArithFalse (.lt .zero .zero) rfl fun _ _ => rfl) (by v0r) (by v0r))
  have hstep : ∀ z : Nat, max 31 (max (mkPhi (.var 28)).maxVar (listMaxVar [])) < z →
      V0ExtProof [mkPhi (.var z)] [mkPhi (.add (.var z) .one)] := fun z hz => by
    have hz10 : 10 < z := by have := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz; omega
    refine v0ImpR (.lt .zero (.add (.var z) .one)) _ ?_
    exact v0BExWit 10 (.add (.var z) .one) (.var z)
      (.eq (.add (.var 10) .one) (.add (.var z) .one))
      (.eq (.add (.var z) .one) (.add (.var z) .one))
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 10 (.var z) ρ L (.add (.var z) .one)
          (by dsimp only [numTermHasVar]; rw [decide_eq_false (by omega)]; rfl)]
        dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv])
      (v0W (v0ArithTrue (.lt (.var z) (.add (.var z) .one)) rfl fun ρ L => by
        change decide (ρ z < ρ z + 1) = true; exact decide_eq_true (by omega)) (by v0r) (by v0r))
      (v0W (v0ArithTrue (.eq (.add (.var z) .one) (.add (.var z) .one)) rfl fun _ _ =>
        decide_eq_true rfl) (by v0r) (by v0r))
  have hind := v0IndCleanRange 28 10 31 mkPhi (.var nvM)
    (fun y hy1 _ => by dsimp only [numTermHasVar, nvM]; exact decide_eq_false (by omega)) hsh hbase hstep
  refine v0Cut1 (mkPhi (.var nvM)) (v0W hind (by v0r) (by v0r)) ?_
  exact v0W (v0_imp_elim_mem (.lt .zero (.var nvM))
    (.bEx 10 (.var nvM) (.eq (.add (.var 10) .one) (.var nvM)))
    (Γ := [.lt .zero (.var nvM), mkPhi (.var nvM)]) (by v0m) (by v0m)) (by v0r) (by v0r)

/-- Final-step clause invariants extracted from index `4` of `nc1ValidCode` at `(t, i)`. -/
def nc1ClauseBody (t i : NumTerm) : SigmaB0Form :=
  andListForm
    [ .bEx 11 nc1TwoA (.and (.lt .zero (.var 11)) (mem2D nsClauseRoot nc1TwoA i (.var 11)))
    , .bAll 11 nc1TwoA (.bAll 18 nc1TwoA
        (.imp (.and (mem2D nsClauseRoot nc1TwoA i (.var 11))
                (mem2D nsClauseRoot nc1TwoA i (.var 18)))
          (.eq (.var 11) (.var 18))))
    , .bAll 11 nc1TwoA (.imp (.lt .zero (.var 11)) (andListForm
        [ .imp (mem2D nsClauseRoot nc1TwoA i (.var 11)) (mem2D nsInClause nc1TwoA i (.var 11))
        , .imp (.and (mem2D nsInClause nc1TwoA i (.var 11))
                (.neg (mem2D nsClauseRoot nc1TwoA i (.var 11))))
            (.and (.le (numConst 2) (.var 11))
              (.bEx 13 (.var 11)
                (.and (.or (.eq (.var 11) (.add (.var 13) (.var 13)))
                        (.eq (.var 11) (.add (.add (.var 13) (.var 13)) .one)))
                  (andListForm
                    [ .lt (.var 13) (.var nvA)
                    , mem2D nsInClause nc1TwoA i (.var 13)
                    , nc1At t (.var 13) nsOr ])))) ]))
    , .bAll 19 (.var nvN) (andListForm
        [ .imp (mem2D sCPos (.var nvN) i (.var 19))
            (.bEx 11 nc1TwoA (andListForm
              [ .lt .zero (.var 11), mem2D nsInClause nc1TwoA i (.var 11)
              , nc1At t (.var 11) nsVar
              , mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) t (.var 19) ]))
        , .imp (mem2D sCNeg (.var nvN) i (.var 19))
            (.bEx 11 nc1TwoA (andListForm
              [ .lt .zero (.var 11), .lt (.var 11) (.var nvA)
              , mem2D nsInClause nc1TwoA i (.var 11)
              , nc1At t (.var 11) nsNeg
              , nc1At t (.add (.var 11) (.var 11)) nsVar
              , mem3D nsVarLit (.var nvM) (.var nvN)
                  (.add (.var 11) (.var 11)) t (.var 19) ])) ]) ]

/-- Outer `balAnd`-spine invariant from index `4` of `nc1ValidCode` at step `t`. -/
def nc1CnfAndBody (t : NumTerm) : SigmaB0Form :=
  .bAll 11 nc1TwoA (.imp (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd)) (orListForm
    [ andListForm
        [ .lt (.var 11) (.var nvA), nc1At t (.var 11) nsAnd
        , .mem (.add (.var 11) (.var 11)) nsInCnfAnd
        , .mem (.add (.add (.var 11) (.var 11)) .one) nsInCnfAnd ]
    , nc1At t (.var 11) nsTop
    , .bEx 12 (.var nvC) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11)) ]))

/-- Consequent body of index `4` of `nc1ValidCode` at final step `t`. -/
def nc1FinalBody (t : NumTerm) : SigmaB0Form :=
  andListForm
    [ nc1At t .one nsNeg
    , .mem (numConst 2) nsInCnfAnd
    , nc1CnfAndBody t
    , .bAll 12 (.var nvC) (nc1ClauseBody t (.var 12)) ]

private theorem nc1FinalBody_substNumRaw_10 (vt : Nat) :
    (SigmaB0Form.imp (.eq (.add (.var 10) .one) (.var nvM)) (nc1FinalBody (.var 10))).substNumRaw
        10 (.var vt) =
      .imp (.eq (.add (.var vt) .one) (.var nvM)) (nc1FinalBody (.var vt)) := by
  dsimp only [nc1FinalBody, nc1CnfAndBody, nc1ClauseBody]
  simp only [substNumRaw_andListForm, substNumRaw_orListForm, List.map,
    SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum, mem2D, mem3D, nc1At, nc1TwoA,
    nvA, nvM, nvN, nvC, numConst]
  rfl

/-- Extracts `nc1FinalBody (.var vt)` from `nc1ValidCode` when `vt > 30` and `vt + 1 = nvM`. -/
def v0_nc1_final_body (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof [nc1ValidCode, .lt (.var vt) (.var nvM), .eq (.add (.var vt) .one) (.var nvM)]
      [nc1FinalBody (.var vt)] := by
  let raw := SigmaB0Form.imp (.eq (.add (.var 10) .one) (.var nvM)) (nc1FinalBody (.var 10))
  have h10 : bindersAvoid (fun y => decide (y = 10)) raw = true := by decide
  have hB : bindersIn10_30 raw = true := by decide
  have hsh := sameShapeRaw_clean (x := 10) (s := .var vt) (φ := raw)
    h10 hB (cleanTerm_var (Or.inr (by omega)))
  rw [nc1FinalBody_substNumRaw_10 vt] at hsh
  have hex : V0ExtProof [nc1ValidCode] [.bAll 10 (.var nvM) raw] := v0AndListAt _ 4
  refine v0Cut1 (.bAll 10 (.var nvM) raw) (v0W hex (by v0r) (by v0r)) ?_
  refine v0BAllUse 10 (.var nvM) (.var vt) raw
    (.imp (.eq (.add (.var vt) .one) (.var nvM)) (nc1FinalBody (.var vt)))
    hsh (v0W (.ax (.lt (.var vt) (.var nvM))) (by v0r) (by v0r)) ?_
  exact v0W (v0_imp_elim_mem (.eq (.add (.var vt) .one) (.var nvM)) (nc1FinalBody (.var vt))
    (Γ := [ .eq (.add (.var vt) .one) (.var nvM)
          , .imp (.eq (.add (.var vt) .one) (.var nvM)) (nc1FinalBody (.var vt)) ])
    (by v0m) (by v0m)) (by v0r) (by v0r)

private theorem nc1ClauseBody_substNumRaw_12 (vt vi : Nat) (hvt : 30 < vt) :
    (nc1ClauseBody (.var vt) (.var 12)).substNumRaw 12 (.var vi) =
      nc1ClauseBody (.var vt) (.var vi) := by
  dsimp only [nc1ClauseBody]
  simp only [substNumRaw_andListForm, List.map,
    SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum, mem2D, mem3D, nc1At, nc1TwoA,
    nvA, nvM, nvN, numConst, show vt ≠ 12 by omega]
  rfl

private theorem lt_of_mem_listMaxVar {Γ : List SigmaB0Form} (φ : SigmaB0Form) {m : Nat}
    (h : listMaxVar Γ < m) (hmem : φ ∈ Γ) : φ.maxVar < m :=
  Nat.lt_of_le_of_lt (listMaxVar_mem Γ φ hmem) h

private def nc1ClauseExGoal (vt vi : Nat) : SigmaB0Form :=
  .bEx 24 nc1TwoA (andListForm
    [ .lt .zero (.var 24)
    , mem2D nsClauseRoot nc1TwoA (.var vi) (.var 24)
    , nc1Val (.var vt) (.var 24) ])

private def nc1ClausePhi (vt vi : Nat) (q : NumTerm) : SigmaB0Form :=
  .bAll 23 nc1TwoA (.imp
    (andListForm
      [ .lt .zero (.var 23), .le (.var 23) q
      , mem2D nsInClause nc1TwoA (.var vi) (.var 23), nc1Val (.var vt) (.var 23) ])
    (nc1ClauseExGoal vt vi))

private theorem nc1ClausePhi_shape (vt vi : Nat) (hvt : 30 < vt) (hvi : 30 < vi) (s : NumTerm)
    (hs : ∀ y, 10 ≤ y → y < 31 → numTermHasVar y s = false) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 28 s) NumTerm.var
      (nc1ClausePhi vt vi (.var 28)) (nc1ClausePhi vt vi s) := by
  dsimp only [nc1ClausePhi, nc1ClauseExGoal]
  refine ⟨fun _ _ _ => rfl, fun s23 => ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
    fun ρ L _ => by
      rw [evalSub_update_unused _ 23 s23 ρ L s (hs 23 (by omega) (by omega))]
      dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
    mem2D_shape nsInClause (fun _ _ _ => rfl)
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 23 s23 ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 28 s ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 s23 ρ L (.var vi) (decide_eq_false (by omega))])
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
    sameShape_nc1Val (fun _ _ _ => rfl)
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 23 s23 ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 28 s ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 s23 ρ L (.var vt) (decide_eq_false (by omega))])
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩,
   ⟨fun _ _ _ => rfl, fun s24 =>
    ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
     mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 24 s24 ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 s23 ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 28 s ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 24 s24 ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 s23 ρ L (.var vi) (decide_eq_false (by omega))])
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
     sameShape_nc1Val (fun _ _ _ => rfl)
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 24 s24 ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 s23 ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 28 s ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 24 s24 ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 s23 ρ L (.var vt) (decide_eq_false (by omega))])
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩⟩⟩⟩

private theorem nc1ClausePhi23_shape (vt vi : Nat) (hvt : 30 < vt) (hvi : 30 < vi)
    (q : NumTerm) (hq23 : numTermHasVar 23 q = false) (wu : Nat) (_hwu : 30 < wu) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 23 (.var wu)) NumTerm.var
      (.imp (andListForm [.lt .zero (.var 23), .le (.var 23) q,
          mem2D nsInClause nc1TwoA (.var vi) (.var 23), nc1Val (.var vt) (.var 23)])
        (nc1ClauseExGoal vt vi))
      (.imp (andListForm [.lt .zero (.var wu), .le (.var wu) q,
          mem2D nsInClause nc1TwoA (.var vi) (.var wu), nc1Val (.var vt) (.var wu)])
        (nc1ClauseExGoal vt vi)) := by
  dsimp only [nc1ClauseExGoal]
  refine ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
    fun ρ L _ => by
      rw [evalSub_update_unused _ 23 (.var wu) ρ L q hq23]
      dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
    mem2D_shape nsInClause (fun _ _ _ => rfl)
      (fun ρ L _ => evalSub_update_unused .var 23 (.var wu) ρ L (.var vi) (decide_eq_false (by omega)))
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
    sameShape_nc1Val (fun _ _ _ => rfl)
      (fun ρ L _ => evalSub_update_unused .var 23 (.var wu) ρ L (.var vt) (decide_eq_false (by omega)))
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩,
   ⟨fun _ _ _ => rfl, fun s24 =>
    ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
     mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 24 s24 ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 (.var wu) ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 24 s24 ρ L (.var vi) (decide_eq_false (by omega))])
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
     sameShape_nc1Val (fun _ _ _ => rfl)
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 24 s24 ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 (.var wu) ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 24 s24 ρ L (.var vt) (decide_eq_false (by omega))])
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩⟩⟩

private theorem nc1ClauseEx24_shape (vt vi : Nat) (hvt : 30 < vt) (hvi : 30 < vi)
    (wx : Nat) (_hwx : 30 < wx) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 24 (.var wx)) NumTerm.var
      (andListForm [.lt .zero (.var 24), mem2D nsClauseRoot nc1TwoA (.var vi) (.var 24),
        nc1Val (.var vt) (.var 24)])
      (andListForm [.lt .zero (.var wx), mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx),
        nc1Val (.var vt) (.var wx)]) :=
  ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
   mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
    (fun ρ L _ => evalSub_update_unused .var 24 (.var wx) ρ L (.var vi) (decide_eq_false (by omega)))
    (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
   sameShape_nc1Val (fun _ _ _ => rfl)
    (fun ρ L _ => evalSub_update_unused .var 24 (.var wx) ρ L (.var vt) (decide_eq_false (by omega)))
    (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩

private theorem nc1ClausePhi23_shape_gen (vt vi z : Nat) (hvt : 30 < vt) (hvi : 30 < vi) (hz : 30 < z)
    (p : NumTerm) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 23 p) NumTerm.var
      (.imp (andListForm [.lt .zero (.var 23), .le (.var 23) (.var z),
          mem2D nsInClause nc1TwoA (.var vi) (.var 23), nc1Val (.var vt) (.var 23)])
        (nc1ClauseExGoal vt vi))
      (.imp (andListForm [.lt .zero p, .le p (.var z),
          mem2D nsInClause nc1TwoA (.var vi) p, nc1Val (.var vt) p])
        (nc1ClauseExGoal vt vi)) := by
  dsimp only [nc1ClauseExGoal]
  refine ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same],
    fun ρ L _ => by
      rw [evalSub_update_unused _ 23 p ρ L (.var z) (decide_eq_false (by omega))]
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same],
    mem2D_shape nsInClause (fun _ _ _ => rfl)
      (fun ρ L _ => evalSub_update_unused .var 23 p ρ L (.var vi) (decide_eq_false (by omega)))
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]),
    sameShape_nc1Val (fun _ _ _ => rfl)
      (fun ρ L _ => evalSub_update_unused .var 23 p ρ L (.var vt) (decide_eq_false (by omega)))
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])⟩,
   ⟨fun _ _ _ => rfl, fun s24 =>
    ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
     mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 24 s24 ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 p ρ L (.var vi) (decide_eq_false (by omega)),
          evalSub_update_unused _ 24 s24 ρ L (.var vi) (decide_eq_false (by omega))])
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]),
     sameShape_nc1Val (fun _ _ _ => rfl)
      (fun ρ L _ => by
        rw [evalSub_update_unused _ 24 s24 ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 23 p ρ L (.var vt) (decide_eq_false (by omega)),
          evalSub_update_unused _ 24 s24 ρ L (.var vt) (decide_eq_false (by omega))])
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩⟩

private def v0_nc1_clause_up_useIH (vt vi z : Nat) (hvt : 30 < vt) (hvi : 30 < vi) (hz : 30 < z)
    (p : NumTerm) :
    V0ExtProof
      [nc1ClausePhi vt vi (.var z), .lt .zero p, .le p (.var z), .lt p nc1TwoA,
        mem2D nsInClause nc1TwoA (.var vi) p, nc1Val (.var vt) p]
      [nc1ClauseExGoal vt vi] := by
  dsimp only [nc1ClausePhi]
  refine v0BAllUseMem 23 nc1TwoA p
    (.imp (andListForm [.lt .zero (.var 23), .le (.var 23) (.var z),
        mem2D nsInClause nc1TwoA (.var vi) (.var 23), nc1Val (.var vt) (.var 23)])
      (nc1ClauseExGoal vt vi))
    (.imp (andListForm [.lt .zero p, .le p (.var z),
        mem2D nsInClause nc1TwoA (.var vi) p, nc1Val (.var vt) p])
      (nc1ClauseExGoal vt vi))
    List.mem_cons_self
    (nc1ClausePhi23_shape_gen vt vi z hvt hvi hz p)
    (v0W (.ax (.lt p nc1TwoA))
      (fun _ hψ => (List.mem_singleton.mp hψ).symm ▸
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (fun _ hψ => (List.mem_singleton.mp hψ).symm ▸ List.mem_cons_self)) ?_
  let pFs : List SigmaB0Form := [.lt .zero p, .le p (.var z),
    mem2D nsInClause nc1TwoA (.var vi) p, nc1Val (.var vt) p]
  refine v0Cut1 (andListForm pFs)
    (.andR (.lt .zero p) (andListForm [.le p (.var z), mem2D nsInClause nc1TwoA (.var vi) p,
        nc1Val (.var vt) p])
      (v0W (.ax (.lt .zero p)) (fun _ h => (List.mem_singleton.mp h).symm ▸
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))
      (.andR (.le p (.var z)) (andListForm [mem2D nsInClause nc1TwoA (.var vi) p,
          nc1Val (.var vt) p])
        (v0W (.ax (.le p (.var z))) (fun _ h => (List.mem_singleton.mp h).symm ▸
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))
        (.andR (mem2D nsInClause nc1TwoA (.var vi) p) (nc1Val (.var vt) p)
          (v0W (.ax (mem2D nsInClause nc1TwoA (.var vi) p)) (fun _ h =>
            (List.mem_singleton.mp h).symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
            (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))
          (v0W (.ax (nc1Val (.var vt) p)) (fun _ h => (List.mem_singleton.mp h).symm ▸
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
            (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))))) ?_
  exact v0W (v0_imp_elim_mem (andListForm pFs) (nc1ClauseExGoal vt vi)
    (Γ := [andListForm pFs, (andListForm pFs).imp (nc1ClauseExGoal vt vi)])
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp h with rfl
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => h)

private def nc1ClauseBaseΓ (vt vi : Nat) : List SigmaB0Form :=
  [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
  , nc1ClauseBody (.var vt) (.var vi) ]

private def v0_nc1_clause_up_base (vt vi : Nat) (hvt : 30 < vt) (hvi : 30 < vi) :
    V0ExtProof (nc1ClauseBaseΓ vt vi) [nc1ClausePhi vt vi .zero] := by
  dsimp only [nc1ClausePhi]
  refine v0BAllIntro 23 nc1TwoA _ _ (fun wu hwu => nc1ClausePhi23_shape vt vi hvt hvi .zero rfl wu (by
    have hm := lt_of_mem_listMaxVar (.lt (.var vt) (.var nvM))
      (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_max_left (listMaxVar (nc1ClauseBaseΓ vt vi)) (listMaxVar []))
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hwu)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hm
    omega)) fun wu _hwu => by
      refine v0ImpR _ _ ?_
      let fs : List SigmaB0Form := [.lt .zero (.var wu), .le (.var wu) .zero,
        mem2D nsInClause nc1TwoA (.var vi) (.var wu), nc1Val (.var vt) (.var wu)]
      refine v0AndListCut fs 0 _ rfl List.mem_cons_self ?_
      refine v0AndListCut fs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      exact v0W (v0ArithBot2 (Γ := [.lt .zero (.var wu), .le (.var wu) .zero])
        (.lt .zero (.var wu)) (.le (.var wu) .zero) rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega) (by v0r) (by v0r)

private def v0_nc1_clause_up_child (vt vi z wu wp : Nat) (hvt : 30 < vt) (hvi : 30 < vi)
    (hz : 30 < z) (_hwu : 30 < wu) (_hwp : 30 < wp) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , nc1ClausePhi vt vi (.var z)
      , .le (.var wu) (.add (.var z) .one), .lt (.var wu) nc1TwoA
      , .le (numConst 2) (.var wu), .lt (.var wp) (.var wu)
      , .or (.eq (.var wu) (.add (.var wp) (.var wp)))
          (.eq (.var wu) (.add (.add (.var wp) (.var wp)) .one))
      , .lt (.var wp) (.var nvA), mem2D nsInClause nc1TwoA (.var vi) (.var wp)
      , nc1At (.var vt) (.var wp) nsOr, nc1Val (.var vt) (.var wu) ]
      [nc1ClauseExGoal vt vi] := by
  have hwp0 : V0ExtProof [.lt (.var wp) (.var wu), .le (numConst 2) (.var wu),
      .or (.eq (.var wu) (.add (.var wp) (.var wp)))
        (.eq (.var wu) (.add (.add (.var wp) (.var wp)) .one))]
      [.lt .zero (.var wp)] :=
    v0OrLMem (.eq (.var wu) (.add (.var wp) (.var wp)))
      (.eq (.var wu) (.add (.add (.var wp) (.var wp)) .one))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (v0W (v0Arith2 (Γ := [.le (numConst 2) (.var wu), .eq (.var wu) (.add (.var wp) (.var wp))])
        (Δ := [.lt .zero (.var wp)])
        (.le (numConst 2) (.var wu)) (.eq (.var wu) (.add (.var wp) (.var wp)))
        (.lt .zero (.var wp)) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
          rw [numConst_evalLen] at h1; omega)
        (fun _ h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h))
      (v0W (v0Arith2 (Γ := [.le (numConst 2) (.var wu),
          .eq (.var wu) (.add (.add (.var wp) (.var wp)) .one)])
        (Δ := [.lt .zero (.var wp)])
        (.le (numConst 2) (.var wu))
        (.eq (.var wu) (.add (.add (.var wp) (.var wp)) .one))
        (.lt .zero (.var wp)) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢
          rw [numConst_evalLen] at h1; omega)
        (fun _ h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h))
  have hwp2A : V0ExtProof [.lt (.var wp) (.var wu), .lt (.var wu) nc1TwoA]
      [.lt (.var wp) nc1TwoA] :=
    v0Arith2 (.lt (.var wp) (.var wu)) (.lt (.var wu) nc1TwoA) (.lt (.var wp) nc1TwoA)
      rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
  have hwpZ : V0ExtProof [.lt (.var wp) (.var wu), .le (.var wu) (.add (.var z) .one)]
      [.le (.var wp) (.var z)] :=
    v0Arith2 (.lt (.var wp) (.var wu)) (.le (.var wu) (.add (.var z) .one))
      (.le (.var wp) (.var z)) rfl rfl rfl fun ρ L h1 h2 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
  refine v0Cut1 (.lt .zero (.var wp)) (v0W hwp0 (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var wp) nc1TwoA) (v0W hwp2A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.var wp) (.var z)) (v0W hwpZ (by v0r) (by v0r)) ?_
  let twoP := NumTerm.add (.var wp) (.var wp)
  refine v0Cut1 ((nc1Val (.var vt) (.var wp)).iff
      (.or (nc1Val (.var vt) twoP) (nc1Val (.var vt) (.add twoP .one))))
    (v0W (v0_nc1_val_or (.var vt) (.var wp)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (nc1Val (.var vt) (.var wp)) ?_
    (v0W (v0_nc1_clause_up_useIH vt vi z hvt hvi hz (.var wp)) (by v0r) (by v0r))
  refine v0Cut1 (.eq (.var vt) (.var vt))
    (v0W (v0ArithTrue (.eq (.var vt) (.var vt)) rfl fun _ _ => decide_eq_true rfl)
      (by v0r) (by v0r)) ?_
  refine v0OrLMem (.eq (.var wu) twoP) (.eq (.var wu) (.add twoP .one))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))))))))))) ?_ ?_
  · refine v0Cut1 ((nc1Val (.var vt) (.var wu)).iff (nc1Val (.var vt) twoP))
      (v0W (v0_nc1Val_iff_eqCong (.var vt) (.var wu) (.var vt) twoP) (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var wu), nc1Val (.var vt) (.var wp),
      nc1Val (.var vt) twoP, nc1Val (.var vt) (.add twoP .one)]) 4
      [.atom 0, .iff (.atom 0) (.atom 2), .iff (.atom 1) (.or (.atom 2) (.atom 3))]
      [.atom 1] (by decide)) (by v0r) (by v0r)
  · refine v0Cut1 ((nc1Val (.var vt) (.var wu)).iff (nc1Val (.var vt) (.add twoP .one)))
      (v0W (v0_nc1Val_iff_eqCong (.var vt) (.var wu) (.var vt) (.add twoP .one))
        (by v0r) (by v0r)) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var wu), nc1Val (.var vt) (.var wp),
      nc1Val (.var vt) twoP, nc1Val (.var vt) (.add twoP .one)]) 4
      [.atom 0, .iff (.atom 0) (.atom 3), .iff (.atom 1) (.or (.atom 2) (.atom 3))]
      [.atom 1] (by decide)) (by v0r) (by v0r)

private theorem nc1Step432_shape (vt vi wu : Nat) (hvt : 30 < vt) (hvi : 30 < vi) (hwu : 30 < wu) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 11 (.var wu)) NumTerm.var
      (SigmaB0Form.imp (.lt .zero (.var 11)) (andListForm
        [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))
            (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
        , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
                (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))))
            (.and (.le (numConst 2) (.var 11))
              (.bEx 13 (.var 11)
                (.and (.or (.eq (.var 11) (.add (.var 13) (.var 13)))
                        (.eq (.var 11) (.add (.add (.var 13) (.var 13)) .one)))
                  (andListForm
                    [ .lt (.var 13) (.var nvA)
                    , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                    , nc1At (.var vt) (.var 13) nsOr ])))) ]))
      (SigmaB0Form.imp (.lt .zero (.var wu)) (andListForm
        [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))
            (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
        , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
                (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))))
            (.and (.le (numConst 2) (.var wu))
              (.bEx 13 (.var wu)
                (.and (.or (.eq (.var wu) (.add (.var 13) (.var 13)))
                        (.eq (.var wu) (.add (.add (.var 13) (.var 13)) .one)))
                  (andListForm
                    [ .lt (.var 13) (.var nvA)
                    , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                    , nc1At (.var vt) (.var 13) nsOr ])))) ])) := by
  let step432Raw := SigmaB0Form.imp (.lt .zero (.var 11)) (andListForm
    [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))
        (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
    , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
            (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))))
        (.and (.le (numConst 2) (.var 11))
          (.bEx 13 (.var 11)
            (.and (.or (.eq (.var 11) (.add (.var 13) (.var 13)))
                    (.eq (.var 11) (.add (.add (.var 13) (.var 13)) .one)))
              (andListForm
                [ .lt (.var 13) (.var nvA)
                , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                , nc1At (.var vt) (.var 13) nsOr ])))) ])
  have h1 : bindersAvoid (fun y => decide (y = 11)) step432Raw = true := by
    simp only [step432Raw, bindersAvoid, SigmaB0Form.imp, mem2D, nc1At, nc1TwoA]; rfl
  have h2 : bindersIn10_30 step432Raw = true := by
    simp only [step432Raw, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, nc1At, nc1TwoA]; rfl
  have hsub := sameShapeRaw_clean (x := 11) (s := .var wu) (φ := step432Raw)
    h1 h2 (cleanTerm_var (Or.inr (by omega)))
  have heq : step432Raw.substNumRaw 11 (.var wu) = SigmaB0Form.imp (.lt .zero (.var wu)) (andListForm
      [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))
          (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
      , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
              (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))))
          (.and (.le (numConst 2) (.var wu))
            (.bEx 13 (.var wu)
              (.and (.or (.eq (.var wu) (.add (.var 13) (.var 13)))
                      (.eq (.var wu) (.add (.add (.var 13) (.var 13)) .one)))
                (andListForm
                  [ .lt (.var 13) (.var nvA)
                  , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                  , nc1At (.var vt) (.var 13) nsOr ])))) ]) := by
    dsimp only [step432Raw]
    simp only [substNumRaw_andListForm, List.map, SigmaB0Form.imp,
      SigmaB0Form.substNumRaw, NumTerm.substNum, mem2D, nc1At, nc1TwoA, nvA, nvM,
      numConst, show vi ≠ 11 by omega, show vt ≠ 11 by omega]
    rfl
  rwa [heq] at hsub

private theorem nc1PRaw_shape (vt vi wu wp : Nat) (hvt : 30 < vt) (hvi : 30 < vi)
    (hwu : 30 < wu) (hwp : 30 < wp) :
    SameArithShapeEnv [] (updateEnv NumTerm.var 13 (.var wp)) NumTerm.var
      (SigmaB0Form.and
        (.or (.eq (.var wu) (.add (.var 13) (.var 13)))
          (.eq (.var wu) (.add (.add (.var 13) (.var 13)) .one)))
        (andListForm [.lt (.var 13) (.var nvA), mem2D nsInClause nc1TwoA (.var vi) (.var 13),
          nc1At (.var vt) (.var 13) nsOr]))
      (SigmaB0Form.and
        (.or (.eq (.var wu) (.add (.var wp) (.var wp)))
          (.eq (.var wu) (.add (.add (.var wp) (.var wp)) .one)))
        (andListForm [.lt (.var wp) (.var nvA), mem2D nsInClause nc1TwoA (.var vi) (.var wp),
          nc1At (.var vt) (.var wp) nsOr])) := by
  let pRaw := SigmaB0Form.and
    (.or (.eq (.var wu) (.add (.var 13) (.var 13)))
      (.eq (.var wu) (.add (.add (.var 13) (.var 13)) .one)))
    (andListForm [.lt (.var 13) (.var nvA), mem2D nsInClause nc1TwoA (.var vi) (.var 13),
      nc1At (.var vt) (.var 13) nsOr])
  have h1 : bindersAvoid (fun y => decide (y = 13)) pRaw = true := by
    simp only [pRaw, bindersAvoid, mem2D, nc1At, nc1TwoA]; rfl
  have h2 : bindersIn10_30 pRaw = true := by
    simp only [pRaw, bindersIn10_30, bindersAvoid, mem2D, nc1At, nc1TwoA]; rfl
  have hsub := sameShapeRaw_clean (x := 13) (s := .var wp) (φ := pRaw)
    h1 h2 (cleanTerm_var (Or.inr (by omega)))
  have heq : pRaw.substNumRaw 13 (.var wp) = SigmaB0Form.and
      (.or (.eq (.var wu) (.add (.var wp) (.var wp)))
        (.eq (.var wu) (.add (.add (.var wp) (.var wp)) .one)))
      (andListForm [.lt (.var wp) (.var nvA), mem2D nsInClause nc1TwoA (.var vi) (.var wp),
        nc1At (.var vt) (.var wp) nsOr]) := by
    dsimp only [pRaw]
    simp only [substNumRaw_andListForm, List.map, SigmaB0Form.substNumRaw,
      NumTerm.substNum, mem2D, nc1At, nc1TwoA, nvA, nvM,
      show wu ≠ 13 by omega, show vi ≠ 13 by omega, show vt ≠ 13 by omega]
    rfl
  rwa [heq] at hsub

private def v0_nc1_clause_up_not_root (vt vi z wu : Nat) (hvt : 30 < vt) (hvi : 30 < vi)
    (hz : 30 < z) (hwu : 30 < wu) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , nc1ClauseBody (.var vt) (.var vi)
      , nc1ClausePhi vt vi (.var z)
      , .lt .zero (.var wu), .le (.var wu) (.add (.var z) .one), .lt (.var wu) nc1TwoA
      , mem2D nsInClause nc1TwoA (.var vi) (.var wu)
      , .neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))
      , nc1Val (.var vt) (.var wu) ]
      [nc1ClauseExGoal vt vi] := by
  dsimp only [nc1ClauseBody]
  let cFs : List SigmaB0Form :=
    [ .bEx 11 nc1TwoA (.and (.lt .zero (.var 11)) (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11)))
    , .bAll 11 nc1TwoA (.bAll 18 nc1TwoA
        (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))
                (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 18)))
          (.eq (.var 11) (.var 18))))
    , .bAll 11 nc1TwoA (.imp (.lt .zero (.var 11)) (andListForm
        [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))
            (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
        , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
                (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))))
            (.and (.le (numConst 2) (.var 11))
              (.bEx 13 (.var 11)
                (.and (.or (.eq (.var 11) (.add (.var 13) (.var 13)))
                        (.eq (.var 11) (.add (.add (.var 13) (.var 13)) .one)))
                  (andListForm
                    [ .lt (.var 13) (.var nvA)
                    , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                    , nc1At (.var vt) (.var 13) nsOr ])))) ]))
    , .bAll 19 (.var nvN) (andListForm
        [ .imp (mem2D sCPos (.var nvN) (.var vi) (.var 19))
            (.bEx 11 nc1TwoA (andListForm
              [ .lt .zero (.var 11), mem2D nsInClause nc1TwoA (.var vi) (.var 11)
              , nc1At (.var vt) (.var 11) nsVar
              , mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var vt) (.var 19) ]))
        , .imp (mem2D sCNeg (.var nvN) (.var vi) (.var 19))
            (.bEx 11 nc1TwoA (andListForm
              [ .lt .zero (.var 11), .lt (.var 11) (.var nvA)
              , mem2D nsInClause nc1TwoA (.var vi) (.var 11)
              , nc1At (.var vt) (.var 11) nsNeg
              , nc1At (.var vt) (.add (.var 11) (.var 11)) nsVar
              , mem3D nsVarLit (.var nvM) (.var nvN)
                  (.add (.var 11) (.var 11)) (.var vt) (.var 19) ])) ]) ]
  refine v0AndListCut cFs 2 _ rfl
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
  let step432 (u : NumTerm) := SigmaB0Form.imp (.lt .zero u) (andListForm
    [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) u)
        (mem2D nsInClause nc1TwoA (.var vi) u)
    , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) u)
            (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) u)))
        (.and (.le (numConst 2) u)
          (.bEx 13 u
            (.and (.or (.eq u (.add (.var 13) (.var 13)))
                    (.eq u (.add (.add (.var 13) (.var 13)) .one)))
              (andListForm
                [ .lt (.var 13) (.var nvA)
                , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                , nc1At (.var vt) (.var 13) nsOr ])))) ])
  refine v0BAllUseMem 11 nc1TwoA (.var wu) (step432 (.var 11)) (step432 (.var wu)) List.mem_cons_self
    (nc1Step432_shape vt vi wu hvt hvi hwu)
    (v0W (.ax (.lt (.var wu) nc1TwoA))
      (fun _ h => (List.mem_singleton.mp h).symm ▸
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
      (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self)) ?_
  refine v0Cut1 (andListForm
      [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))
          (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
      , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
              (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))))
          (.and (.le (numConst 2) (.var wu))
            (.bEx 13 (.var wu)
              (.and (.or (.eq (.var wu) (.add (.var 13) (.var 13)))
                      (.eq (.var wu) (.add (.add (.var 13) (.var 13)) .one)))
                (andListForm
                  [ .lt (.var 13) (.var nvA)
                  , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                  , nc1At (.var vt) (.var 13) nsOr ])))) ])
    (v0W (v0_imp_elim_mem (.lt .zero (.var wu)) _
      (Γ := [.lt .zero (.var wu), step432 (.var wu)])
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))))
        · rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => h)) ?_
  refine v0AndListCut
    [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))
        (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
    , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
            (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))))
        (.and (.le (numConst 2) (.var wu))
          (.bEx 13 (.var wu)
            (.and (.or (.eq (.var wu) (.add (.var 13) (.var 13)))
                    (.eq (.var wu) (.add (.add (.var 13) (.var 13)) .one)))
              (andListForm
                [ .lt (.var 13) (.var nvA)
                , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                , nc1At (.var vt) (.var 13) nsOr ])))) ]
    1 _ rfl List.mem_cons_self ?_
  let condNotRoot := SigmaB0Form.and (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
    (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu)))
  let resNotRoot := SigmaB0Form.and (.le (numConst 2) (.var wu))
    (.bEx 13 (.var wu)
      (.and (.or (.eq (.var wu) (.add (.var 13) (.var 13)))
              (.eq (.var wu) (.add (.add (.var 13) (.var 13)) .one)))
        (andListForm
          [ .lt (.var 13) (.var nvA)
          , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
          , nc1At (.var vt) (.var 13) nsOr ])))
  refine v0Cut1 condNotRoot
    (.andR (mem2D nsInClause nc1TwoA (.var vi) (.var wu))
      (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu)))
      (v0W (.ax (mem2D nsInClause nc1TwoA (.var vi) (.var wu))) (by v0r) (by v0r))
      (v0W (.ax (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu)))) (by v0r) (by v0r))) ?_
  refine v0Cut1 resNotRoot
    (v0W (v0_imp_elim_mem condNotRoot resNotRoot
      (Γ := [condNotRoot, condNotRoot.imp resNotRoot])
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · rcases List.mem_singleton.mp h with rfl
          exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ h => h)) ?_
  refine v0AndLMem (.le (numConst 2) (.var wu)) _ List.mem_cons_self ?_
  let pInst (w : Nat) := SigmaB0Form.and
    (.or (.eq (.var wu) (.add (.var w) (.var w)))
      (.eq (.var wu) (.add (.add (.var w) (.var w)) .one)))
    (andListForm [.lt (.var w) (.var nvA), mem2D nsInClause nc1TwoA (.var vi) (.var w),
      nc1At (.var vt) (.var w) nsOr])
  refine v0BExElimMem 13 (.var wu) (pInst 13) (List.mem_cons_of_mem _ List.mem_cons_self) pInst
    (fun wp hwp => by
      have hmwu : wu ≤ (pInst 13).maxVar := by
        dsimp only [pInst, andListForm, mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      have hwu_wp : wu < wp := Nat.lt_of_le_of_lt hmwu (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwp)
      exact nc1PRaw_shape vt vi wu wp hvt hvi hwu (Nat.lt_trans hwu hwu_wp))
    fun wp hwp => by
      have hwp_gt : wu < wp := by
        have hm : wu ≤ (pInst 13).maxVar := by
          dsimp only [pInst, andListForm, mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        exact Nat.lt_of_le_of_lt hm (Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwp)
      have hwp30 : 30 < wp := Nat.lt_trans hwu hwp_gt
      refine v0AndLMem
        (.or (.eq (.var wu) (.add (.var wp) (.var wp)))
          (.eq (.var wu) (.add (.add (.var wp) (.var wp)) .one)))
        _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      let pTail : List SigmaB0Form := [.lt (.var wp) (.var nvA),
        mem2D nsInClause nc1TwoA (.var vi) (.var wp), nc1At (.var vt) (.var wp) nsOr]
      refine v0AndListCut pTail 0 (.lt (.var wp) (.var nvA)) rfl
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      refine v0AndListCut pTail 1 (mem2D nsInClause nc1TwoA (.var vi) (.var wp)) rfl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
      refine v0AndListCut pTail 2 (nc1At (.var vt) (.var wp) nsOr) rfl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
      exact v0W (v0_nc1_clause_up_child vt vi z wu wp hvt hvi hz hwu hwp30) (by v0r) (by v0r)

private theorem nc1Clause_z_lt_wu (vi vt z wu : Nat) (rhs : SigmaB0Form) (d1 d2 : Nat)
    (hwu : max d1 (max (SigmaB0Form.imp (andListForm
        [.lt .zero (.var 23), .le (.var 23) (.add (.var z) .one),
          mem2D nsInClause nc1TwoA (.var vi) (.var 23), nc1Val (.var vt) (.var 23)]) rhs).maxVar
      d2) < wu) :
    z < wu := by
  have h1 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwu
  have h1l := Nat.lt_of_le_of_lt (Nat.le_max_left _ rhs.maxVar) h1
  have hle : z ≤ (andListForm [.lt .zero (.var 23), .le (.var 23) (.add (.var z) .one),
      mem2D nsInClause nc1TwoA (.var vi) (.var 23), nc1Val (.var vt) (.var 23)]).maxVar := by
    refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]
    exact Nat.le_trans (Nat.le_max_left z 0) (Nat.le_max_right 23 _)
  exact Nat.lt_of_le_of_lt hle h1l

private def v0_nc1_clause_up_step (vt vi : Nat) (hvt : 30 < vt) (hvi : 30 < vi) (z : Nat)
    (hz : max 31 (max (nc1ClausePhi vt vi (.var 28)).maxVar (listMaxVar (nc1ClauseBaseΓ vt vi))) < z) :
    V0ExtProof (nc1ClausePhi vt vi (.var z) :: nc1ClauseBaseΓ vt vi)
      [nc1ClausePhi vt vi (.add (.var z) .one)] := by
  have hz30 : 30 < z :=
    Nat.lt_of_le_of_lt (Nat.le_succ 30) (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz)
  have hz_ne_23 : decide (z = 23) = false := decide_eq_false (Nat.ne_of_gt (Nat.lt_trans (by decide) hz30))
  clear hz
  show V0ExtProof (nc1ClausePhi vt vi (.var z) :: nc1ClauseBaseΓ vt vi)
    [.bAll 23 nc1TwoA (.imp (andListForm
      [ .lt .zero (.var 23), .le (.var 23) (.add (.var z) .one)
      , mem2D nsInClause nc1TwoA (.var vi) (.var 23), nc1Val (.var vt) (.var 23) ])
      (nc1ClauseExGoal vt vi))]
  refine v0BAllIntro 23 nc1TwoA _ _ (fun wu hwu =>
    have hzwu : z < wu := nc1Clause_z_lt_wu vi vt z wu _ _ _ hwu
    nc1ClausePhi23_shape vt vi hvt hvi (.add (.var z) .one)
      (by dsimp only [numTermHasVar]; rw [hz_ne_23]; rfl) wu (Nat.lt_trans hz30 hzwu))
    fun wu hwu => by
      have hzwu : z < wu := nc1Clause_z_lt_wu vi vt z wu _ _ _ hwu
      have hwu30 : 30 < wu := Nat.lt_trans hz30 hzwu
      clear hwu hzwu
      refine v0ImpR _ _ ?_
      let uFs : List SigmaB0Form := [.lt .zero (.var wu), .le (.var wu) (.add (.var z) .one),
        mem2D nsInClause nc1TwoA (.var vi) (.var wu), nc1Val (.var vt) (.var wu)]
      refine v0AndListCut uFs 0 (.lt .zero (.var wu)) rfl List.mem_cons_self ?_
      refine v0AndListCut uFs 1 (.le (.var wu) (.add (.var z) .one)) rfl
        (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      refine v0AndListCut uFs 2 (mem2D nsInClause nc1TwoA (.var vi) (.var wu)) rfl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
      refine v0AndListCut uFs 3 (nc1Val (.var vt) (.var wu)) rfl (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
      let useIH := v0_nc1_clause_up_useIH vt vi z hvt hvi hz30
      refine v0ArithSplit (.var wu) (.var z) ?_ ?_
      · exact v0W (useIH (.var wu))
          (fun _ h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self))))))
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_self
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  List.mem_cons_self)))))
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_singleton.mp h with rfl
              exact List.mem_cons_of_mem _ List.mem_cons_self)
          (fun _ h => h)
      · refine v0EM (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu)) ?_ ?_
        · refine v0BExWit 24 nc1TwoA (.var wu) _ _ (nc1ClauseEx24_shape vt vi hvt hvi wu hwu30)
            (v0W (.ax (.lt (.var wu) nc1TwoA))
              (fun _ h => (List.mem_singleton.mp h).symm ▸
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self)))))))
              (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self)) ?_
          exact .andR (.lt .zero (.var wu)) (andListForm
              [mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu), nc1Val (.var vt) (.var wu)])
            (v0W (.ax (.lt .zero (.var wu)))
              (fun _ h => (List.mem_singleton.mp h).symm ▸
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
              (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))
            (.andR (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu)) (nc1Val (.var vt) (.var wu))
              (v0W (.ax (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu)))
                (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self)
                (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))
              (v0W (.ax (nc1Val (.var vt) (.var wu)))
                (fun _ h => (List.mem_singleton.mp h).symm ▸
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self)))
        · exact v0W (v0_nc1_clause_up_not_root vt vi z wu hvt hvi hz30 hwu30)
            (fun _ h => by
              dsimp only [nc1ClauseBaseΓ]
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      List.mem_cons_self))))))))
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ List.mem_cons_self))))))
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  List.mem_cons_self))
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_self
              · rcases List.mem_singleton.mp h with rfl
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (fun _ h => h)

private def v0_nc1_clause_up_inst (vt vi wm : Nat) (hvt : 30 < vt) (hvi : 30 < vi) (_hwm : 30 < wm) :
    V0ExtProof
      [ nc1ClausePhi vt vi nc1TwoA, .lt .zero (.var wm), .le (.var wm) nc1TwoA
      , .lt (.var wm) nc1TwoA, mem2D nsInClause nc1TwoA (.var vi) (.var wm)
      , nc1Val (.var vt) (.var wm) ]
      [nc1ClauseExGoal vt vi] := by
  dsimp only [nc1ClausePhi]
  refine v0BAllUseMem 23 nc1TwoA (.var wm)
    (.imp (andListForm [.lt .zero (.var 23), .le (.var 23) nc1TwoA,
        mem2D nsInClause nc1TwoA (.var vi) (.var 23), nc1Val (.var vt) (.var 23)])
      (nc1ClauseExGoal vt vi))
    (.imp (andListForm [.lt .zero (.var wm), .le (.var wm) nc1TwoA,
        mem2D nsInClause nc1TwoA (.var vi) (.var wm), nc1Val (.var vt) (.var wm)])
      (nc1ClauseExGoal vt vi))
    List.mem_cons_self
    ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
      fun _ _ _ => by
        dsimp only [evalSub, NumTerm.evalLen, nc1TwoA]; simp [updateEnv, show (nvA : Nat) ≠ 23 by decide],
      mem2D_shape nsInClause (fun _ _ _ => rfl)
        (fun ρ L _ => evalSub_update_unused .var 23 (.var wm) ρ L (.var vi) (decide_eq_false (by omega)))
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
      sameShape_nc1Val (fun _ _ _ => rfl)
        (fun ρ L _ => evalSub_update_unused .var 23 (.var wm) ρ L (.var vt) (decide_eq_false (by omega)))
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩,
     ⟨fun _ _ _ => rfl, fun s24 =>
      ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
       mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 24 s24 ρ L (.var vi) (decide_eq_false (by omega)),
            evalSub_update_unused _ 23 (.var wm) ρ L (.var vi) (decide_eq_false (by omega)),
            evalSub_update_unused _ 24 s24 ρ L (.var vi) (decide_eq_false (by omega))])
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
       sameShape_nc1Val (fun _ _ _ => rfl)
        (fun ρ L _ => by
          rw [evalSub_update_unused _ 24 s24 ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 23 (.var wm) ρ L (.var vt) (decide_eq_false (by omega)),
            evalSub_update_unused _ 24 s24 ρ L (.var vt) (decide_eq_false (by omega))])
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩⟩⟩
    (v0W (.ax (.lt (.var wm) nc1TwoA))
      (fun _ h => (List.mem_singleton.mp h).symm ▸
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self)) ?_
  let wmFs : List SigmaB0Form := [.lt .zero (.var wm), .le (.var wm) nc1TwoA,
    mem2D nsInClause nc1TwoA (.var vi) (.var wm), nc1Val (.var vt) (.var wm)]
  refine v0Cut1 (andListForm wmFs)
    (.andR (.lt .zero (.var wm)) (andListForm [.le (.var wm) nc1TwoA,
        mem2D nsInClause nc1TwoA (.var vi) (.var wm), nc1Val (.var vt) (.var wm)])
      (v0W (.ax (.lt .zero (.var wm)))
        (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))
      (.andR (.le (.var wm) nc1TwoA) (andListForm [mem2D nsInClause nc1TwoA (.var vi) (.var wm),
          nc1Val (.var vt) (.var wm)])
        (v0W (.ax (.le (.var wm) nc1TwoA))
          (fun _ h => (List.mem_singleton.mp h).symm ▸
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))
        (.andR (mem2D nsInClause nc1TwoA (.var vi) (.var wm)) (nc1Val (.var vt) (.var wm))
          (v0W (.ax (mem2D nsInClause nc1TwoA (.var vi) (.var wm)))
            (fun _ h => (List.mem_singleton.mp h).symm ▸
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
            (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))
          (v0W (.ax (nc1Val (.var vt) (.var wm)))
            (fun _ h => (List.mem_singleton.mp h).symm ▸
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
            (fun _ h => (List.mem_singleton.mp h).symm ▸ List.mem_cons_self))))) ?_
  exact v0W (v0_imp_elim_mem (andListForm wmFs) (nc1ClauseExGoal vt vi)
    (Γ := [andListForm wmFs, (andListForm wmFs).imp (nc1ClauseExGoal vt vi)])
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => h)

/-- Upward walk along clause `vi`'s `balOr` subtree: from any true node `wm` inside `nsInClause`,
propagates truth up to clause `vi`'s unique `nsClauseRoot` node `wr`. -/
def v0_nc1_clause_up (vt vi wr wm : Nat) (hvt : 30 < vt) (hvi : 30 < vi)
    (_hwr : 30 < wr) (hwm : 30 < wm) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, .lt (.var vt) (.var nvM)
      , nc1ClauseBody (.var vt) (.var vi)
      , .lt .zero (.var wr), .lt (.var wr) nc1TwoA
      , mem2D nsClauseRoot nc1TwoA (.var vi) (.var wr)
      , .lt .zero (.var wm), .lt (.var wm) nc1TwoA
      , mem2D nsInClause nc1TwoA (.var vi) (.var wm)
      , nc1Val (.var vt) (.var wm) ]
      [nc1Val (.var vt) (.var wr)] := by
  let exGoal := nc1ClauseExGoal vt vi
  let mkPhi := nc1ClausePhi vt vi
  have hind := v0IndCleanRange 28 10 31 mkPhi nc1TwoA
    (fun y hy1 _ => by dsimp only [nc1TwoA, numTermHasVar, nvA]; rw [decide_eq_false (by omega)]; rfl)
    (nc1ClausePhi_shape vt vi hvt hvi)
    (v0_nc1_clause_up_base vt vi hvt hvi)
    (v0_nc1_clause_up_step vt vi hvt hvi)
  refine v0Cut1 (mkPhi nc1TwoA) (v0W hind (by dsimp only [nc1ClauseBaseΓ]; v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.var wm) nc1TwoA)
    (v0W (v0Arith1 (Γ := [.lt (.var wm) nc1TwoA]) (Δ := [.le (.var wm) nc1TwoA])
      (.lt (.var wm) nc1TwoA) (.le (.var wm) nc1TwoA) rfl rfl
      fun ρ L h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
  refine v0Cut1 exGoal
    (v0W (v0_nc1_clause_up_inst vt vi wm hvt hvi hwm) (by v0r) (by v0r)) ?_
  refine v0BExElimMem 24 nc1TwoA _ List.mem_cons_self
    (fun wx => andListForm [.lt .zero (.var wx), mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx),
      nc1Val (.var vt) (.var wx)])
    (fun wx hwx => nc1ClauseEx24_shape vt vi hvt hvi wx (by
      have hvt_wx : vt ≤ (andListForm [.lt .zero (.var 24), mem2D nsClauseRoot nc1TwoA (.var vi) (.var 24),
          nc1Val (.var vt) (.var 24)]).maxVar := by
        dsimp only [andListForm, mem2D, nc1Val, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
      have := Nat.lt_of_le_of_lt hvt_wx (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwx)
      omega))
    fun wx hwx => by
      have hwx_gt : max vt (max vi (max wr wm)) < wx := by
        have hwx_g := Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hwx
        have h1 := lt_of_mem_listMaxVar (.lt (.var vt) (.var nvM)) hwx_g
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        have hm := lt_of_mem_listMaxVar (.lt (.var wr) nc1TwoA) hwx_g
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
        have h3 := lt_of_mem_listMaxVar (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wr)) hwx_g
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self)))))))))
        have h2 := lt_of_mem_listMaxVar (.lt (.var wm) nc1TwoA) hwx_g
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
        dsimp only [mem2D, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 h3 hm
        omega
      let xFs : List SigmaB0Form := [.lt .zero (.var wx), mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx),
        nc1Val (.var vt) (.var wx)]
      refine v0AndListCut xFs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
      refine v0AndListCut xFs 2 _ rfl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
      dsimp only [nc1ClauseBody]
      let cFs : List SigmaB0Form :=
        [ .bEx 11 nc1TwoA (.and (.lt .zero (.var 11)) (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11)))
        , .bAll 11 nc1TwoA (.bAll 18 nc1TwoA
            (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))
                    (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 18)))
              (.eq (.var 11) (.var 18))))
        , .bAll 11 nc1TwoA (.imp (.lt .zero (.var 11)) (andListForm
            [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))
                (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
            , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
                    (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))))
                (.and (.le (numConst 2) (.var 11))
                  (.bEx 13 (.var 11)
                    (.and (.or (.eq (.var 11) (.add (.var 13) (.var 13)))
                            (.eq (.var 11) (.add (.add (.var 13) (.var 13)) .one)))
                      (andListForm
                        [ .lt (.var 13) (.var nvA)
                        , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                        , nc1At (.var vt) (.var 13) nsOr ])))) ]))
        , .bAll 19 (.var nvN) (andListForm
            [ .imp (mem2D sCPos (.var nvN) (.var vi) (.var 19))
                (.bEx 11 nc1TwoA (andListForm
                  [ .lt .zero (.var 11), mem2D nsInClause nc1TwoA (.var vi) (.var 11)
                  , nc1At (.var vt) (.var 11) nsVar
                  , mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var vt) (.var 19) ]))
            , .imp (mem2D sCNeg (.var nvN) (.var vi) (.var 19))
                (.bEx 11 nc1TwoA (andListForm
                  [ .lt .zero (.var 11), .lt (.var 11) (.var nvA)
                  , mem2D nsInClause nc1TwoA (.var vi) (.var 11)
                  , nc1At (.var vt) (.var 11) nsNeg
                  , nc1At (.var vt) (.add (.var 11) (.var 11)) nsVar
                  , mem3D nsVarLit (.var nvM) (.var nvN)
                      (.add (.var 11) (.var 11)) (.var vt) (.var 19) ])) ]) ]
      refine v0AndListCut cFs 1 _ rfl (by v0m) ?_
      refine v0BAllUseMem 11 nc1TwoA (.var wx)
        (.bAll 18 nc1TwoA (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))
            (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 18))) (.eq (.var 11) (.var 18))))
        (.bAll 18 nc1TwoA (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx))
            (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 18))) (.eq (.var wx) (.var 18))))
        (by v0m)
        ⟨fun _ _ _ => rfl, fun s18 =>
          ⟨⟨mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
              (fun ρ L _ => by
                rw [evalSub_update_unused _ 18 s18 ρ L (.var vi) (decide_eq_false (by omega)),
                  evalSub_update_unused _ 11 (.var wx) ρ L (.var vi) (decide_eq_false (by omega)),
                  evalSub_update_unused _ 18 s18 ρ L (.var vi) (decide_eq_false (by omega))])
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show wx ≠ 18 by omega]),
            mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
              (fun ρ L _ => by
                rw [evalSub_update_unused _ 18 s18 ρ L (.var vi) (decide_eq_false (by omega)),
                  evalSub_update_unused _ 11 (.var wx) ρ L (.var vi) (decide_eq_false (by omega)),
                  evalSub_update_unused _ 18 s18 ρ L (.var vi) (decide_eq_false (by omega))])
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩,
           fun _ _ _ => by
            dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show wx ≠ 18 by omega]⟩⟩
        (v0W (.ax (.lt (.var wx) nc1TwoA)) (by v0r) (by v0r)) ?_
      refine v0BAllUseMem 18 nc1TwoA (.var wr)
        (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx))
            (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 18))) (.eq (.var wx) (.var 18)))
        (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx))
            (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wr))) (.eq (.var wx) (.var wr)))
        (by v0m)
        ⟨⟨mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
            (fun ρ L _ => evalSub_update_unused .var 18 (.var wr) ρ L (.var vi) (decide_eq_false (by omega)))
            (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show wx ≠ 18 by omega]),
          mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
            (fun ρ L _ => evalSub_update_unused .var 18 (.var wr) ρ L (.var vi) (decide_eq_false (by omega)))
            (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩,
         fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show wx ≠ 18 by omega]⟩
        (v0W (.ax (.lt (.var wr) nc1TwoA)) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.and (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx))
          (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wr)))
        (.andR (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx))
          (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wr))
          (v0W (.ax (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx))) (by v0r) (by v0r))
          (v0W (.ax (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wr))) (by v0r) (by v0r))) ?_
      refine v0Cut1 (.eq (.var wx) (.var wr))
        (v0W (v0_imp_elim_mem
          (.and (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wx))
            (mem2D nsClauseRoot nc1TwoA (.var vi) (.var wr)))
          (.eq (.var wx) (.var wr)) (Γ := [_, _]) (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.eq (.var vt) (.var vt))
        (v0W (v0ArithTrue (.eq (.var vt) (.var vt)) rfl fun _ _ => decide_eq_true rfl)
          (by v0r) (by v0r)) ?_
      exact v0W (v0_nc1Val_eqCong (.var vt) (.var wx) (.var vt) (.var wr)) (by v0r) (by v0r)

/-- Every clause root `(vi, wr)` evaluates to true under `pktSatCNF` and `nc1FinalBody (.var vt)`. -/
def v0_nc1_clause_root_true (vt vi wr : Nat) (hvt : 30 < vt) (hvi : 30 < vi) (hwr : 30 < wr) :
    V0ExtProof
      [ bfvForm nc1BFVSpec sBFV, nc1ValidCode, pktSatCNF
      , .lt (.var vt) (.var nvM), nc1FinalBody (.var vt)
      , .lt (.var vi) (.var nvC), .lt .zero (.var wr), .lt (.var wr) nc1TwoA
      , mem2D nsClauseRoot nc1TwoA (.var vi) (.var wr) ]
      [nc1Val (.var vt) (.var wr)] := by
  dsimp only [nc1FinalBody]
  refine v0AndListCut
    [ nc1At (.var vt) .one nsNeg, .mem (numConst 2) nsInCnfAnd
    , nc1CnfAndBody (.var vt), .bAll 12 (.var nvC) (nc1ClauseBody (.var vt) (.var 12)) ]
    3 (.bAll 12 (.var nvC) (nc1ClauseBody (.var vt) (.var 12))) rfl
    (by v0m) ?_
  have hsh12 : SameArithShapeEnv [] (updateEnv NumTerm.var 12 (.var vi)) NumTerm.var
      (nc1ClauseBody (.var vt) (.var 12)) (nc1ClauseBody (.var vt) (.var vi)) := by
    have h1 : bindersAvoid (fun y => decide (y = 12)) (nc1ClauseBody (.var vt) (.var 12)) = true := by
      simp only [nc1ClauseBody, mem2D, mem3D, nc1At, nc1TwoA]; rfl
    have h2 : bindersIn10_30 (nc1ClauseBody (.var vt) (.var 12)) = true := by
      simp only [nc1ClauseBody, bindersIn10_30, mem2D, mem3D, nc1At, nc1TwoA]; rfl
    have hs := sameShapeRaw_clean (x := 12) (s := .var vi)
      (φ := nc1ClauseBody (.var vt) (.var 12)) h1 h2 (cleanTerm_var (Or.inr (by omega)))
    rwa [nc1ClauseBody_substNumRaw_12 vt vi hvt] at hs
  refine v0BAllUseMem 12 (.var nvC) (.var vi) (nc1ClauseBody (.var vt) (.var 12))
    (nc1ClauseBody (.var vt) (.var vi)) (by v0m) hsh12
    (v0W (.ax (.lt (.var vi) (.var nvC))) (by v0r) (by v0r)) ?_
  let satBody (i v : NumTerm) : SigmaB0Form :=
    .or (.and (mem2D sCPos (.var nvN) i v) (.mem v sAlpha))
      (.and (mem2D sCNeg (.var nvN) i v) (.neg (.mem v sAlpha)))
  have hshSat11 : SameArithShapeEnv [] (updateEnv NumTerm.var 11 (.var vi)) NumTerm.var
      (.bEx 19 (.var nvN) (satBody (.var 11) (.var 19)))
      (.bEx 19 (.var nvN) (satBody (.var vi) (.var 19))) :=
    ⟨fun _ _ _ => rfl, fun sv =>
      ⟨⟨mem2D_shape sCPos (fun _ _ _ => rfl)
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show vi ≠ 19 by omega])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]⟩⟩,
       ⟨mem2D_shape sCNeg (fun _ _ _ => rfl)
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show vi ≠ 19 by omega])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]⟩⟩⟩⟩
  refine v0BAllUseMem 11 (.var vC) (.var vi)
    (.bEx 19 (.var nvN) (satBody (.var 11) (.var 19)))
    (.bEx 19 (.var nvN) (satBody (.var vi) (.var 19)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
    hshSat11
    (v0W (.ax (.lt (.var vi) (.var vC))) (by dsimp only [vC, nvC]; v0r) (by v0r)) ?_
  refine v0BExElimMem 19 (.var nvN) (satBody (.var vi) (.var 19)) (by v0m)
    (fun vv => satBody (.var vi) (.var vv))
    (fun vv _ =>
      ⟨⟨mem2D_shape sCPos (fun _ _ _ => rfl)
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show vi ≠ 19 by omega])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]⟩⟩,
       ⟨mem2D_shape sCNeg (fun _ _ _ => rfl)
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show vi ≠ 19 by omega])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]⟩⟩⟩)
    fun vv hvv => by
      have hvv_gt : max vt (max vi wr) < vv := by
        have hvv_g := Nat.lt_of_le_of_lt
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hvv
        have h1 := lt_of_mem_listMaxVar (.lt (.var vt) (.var nvM)) hvv_g (by v0m)
        have h2 := lt_of_mem_listMaxVar (.lt (.var vi) (.var nvC)) hvv_g (by v0m)
        have h3 := lt_of_mem_listMaxVar (.lt (.var wr) nc1TwoA) hvv_g (by v0m)
        dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 h3
        omega
      have hvv30 : 30 < vv := by omega
      let cFs : List SigmaB0Form :=
        [ .bEx 11 nc1TwoA (.and (.lt .zero (.var 11)) (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11)))
        , .bAll 11 nc1TwoA (.bAll 18 nc1TwoA
            (.imp (.and (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))
                    (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 18)))
              (.eq (.var 11) (.var 18))))
        , .bAll 11 nc1TwoA (.imp (.lt .zero (.var 11)) (andListForm
            [ .imp (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))
                (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
            , .imp (.and (mem2D nsInClause nc1TwoA (.var vi) (.var 11))
                    (.neg (mem2D nsClauseRoot nc1TwoA (.var vi) (.var 11))))
                (.and (.le (numConst 2) (.var 11))
                  (.bEx 13 (.var 11)
                    (.and (.or (.eq (.var 11) (.add (.var 13) (.var 13)))
                            (.eq (.var 11) (.add (.add (.var 13) (.var 13)) .one)))
                      (andListForm
                        [ .lt (.var 13) (.var nvA)
                        , mem2D nsInClause nc1TwoA (.var vi) (.var 13)
                        , nc1At (.var vt) (.var 13) nsOr ])))) ]))
        , .bAll 19 (.var nvN) (andListForm
            [ .imp (mem2D sCPos (.var nvN) (.var vi) (.var 19))
                (.bEx 11 nc1TwoA (andListForm
                  [ .lt .zero (.var 11), mem2D nsInClause nc1TwoA (.var vi) (.var 11)
                  , nc1At (.var vt) (.var 11) nsVar
                  , mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var vt) (.var 19) ]))
            , .imp (mem2D sCNeg (.var nvN) (.var vi) (.var 19))
                (.bEx 11 nc1TwoA (andListForm
                  [ .lt .zero (.var 11), .lt (.var 11) (.var nvA)
                  , mem2D nsInClause nc1TwoA (.var vi) (.var 11)
                  , nc1At (.var vt) (.var 11) nsNeg
                  , nc1At (.var vt) (.add (.var 11) (.var 11)) nsVar
                  , mem3D nsVarLit (.var nvM) (.var nvN)
                      (.add (.var 11) (.var 11)) (.var vt) (.var 19) ])) ]) ]
      refine v0AndListCut cFs 3 _ rfl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
      let lit433 (v : NumTerm) := andListForm
        [ .imp (mem2D sCPos (.var nvN) (.var vi) v)
            (.bEx 11 nc1TwoA (andListForm
              [ .lt .zero (.var 11), mem2D nsInClause nc1TwoA (.var vi) (.var 11)
              , nc1At (.var vt) (.var 11) nsVar
              , mem3D nsVarLit (.var nvM) (.var nvN) (.var 11) (.var vt) v ]))
        , .imp (mem2D sCNeg (.var nvN) (.var vi) v)
            (.bEx 11 nc1TwoA (andListForm
              [ .lt .zero (.var 11), .lt (.var 11) (.var nvA)
              , mem2D nsInClause nc1TwoA (.var vi) (.var 11)
              , nc1At (.var vt) (.var 11) nsNeg
              , nc1At (.var vt) (.add (.var 11) (.var 11)) nsVar
              , mem3D nsVarLit (.var nvM) (.var nvN)
                  (.add (.var 11) (.var 11)) (.var vt) v ])) ]
      have hsh433 : SameArithShapeEnv [] (updateEnv NumTerm.var 19 (.var vv)) NumTerm.var
          (lit433 (.var 19)) (lit433 (.var vv)) := by
        have h1 : bindersAvoid (fun y => decide (y = 19)) (lit433 (.var 19)) = true := by
          simp only [lit433, mem2D, mem3D, nc1At, nc1TwoA]; rfl
        have h2 : bindersIn10_30 (lit433 (.var 19)) = true := by
          simp only [lit433, bindersIn10_30, mem2D, mem3D, nc1At, nc1TwoA]; rfl
        have hs := sameShapeRaw_clean (x := 19) (s := .var vv) (φ := lit433 (.var 19))
          h1 h2 (cleanTerm_var (Or.inr (by omega)))
        have heq : (lit433 (.var 19)).substNumRaw 19 (.var vv) = lit433 (.var vv) := by
          dsimp only [lit433]
          simp only [substNumRaw_andListForm, List.map, SigmaB0Form.imp, SigmaB0Form.substNumRaw,
            NumTerm.substNum, mem2D, mem3D, nc1At, nc1TwoA, nvA, nvM, nvN,
            show vi ≠ 19 by omega, show vt ≠ 19 by omega]
          rfl
        rwa [heq] at hs
      refine v0BAllUseMem 19 (.var nvN) (.var vv) (lit433 (.var 19)) (lit433 (.var vv))
        (by v0m) hsh433 (v0W (.ax (.lt (.var vv) (.var nvN))) (by v0r) (by v0r)) ?_
      dsimp only [satBody, lit433]
      let satOr : List SigmaB0Form :=
        [ .and (mem2D sCPos (.var nvN) (.var vi) (.var vv)) (.mem (.var vv) sAlpha)
        , .and (mem2D sCNeg (.var nvN) (.var vi) (.var vv)) (.neg (.mem (.var vv) sAlpha)) ]
      refine v0OrListElimMem satOr
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))) fun idx hidx => ?_
      rcases idx with _ | _ | idx
      · dsimp only [satOr, List.getD, List.getElem?_cons_zero, Option.getD_some]
        refine v0AndLMem (mem2D sCPos (.var nvN) (.var vi) (.var vv)) (.mem (.var vv) sAlpha) (by v0m) ?_
        refine v0AndListCut
          [ .imp (mem2D sCPos (.var nvN) (.var vi) (.var vv)) _
          , .imp (mem2D sCNeg (.var nvN) (.var vi) (.var vv)) _ ]
          0 _ rfl (by v0m) ?_
        let posBody (m : NumTerm) := andListForm
          [ .lt .zero m, mem2D nsInClause nc1TwoA (.var vi) m, nc1At (.var vt) m nsVar
          , mem3D nsVarLit (.var nvM) (.var nvN) m (.var vt) (.var vv) ]
        refine v0Cut1 (.bEx 11 nc1TwoA (posBody (.var 11)))
          (v0W (v0_imp_elim_mem (mem2D sCPos (.var nvN) (.var vi) (.var vv)) _
            (Γ := [_, _]) (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
        refine v0BExElimMem 11 nc1TwoA (posBody (.var 11)) (by v0m)
          (fun wm => posBody (.var wm))
          (fun wm _ =>
            ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
             mem2D_shape nsInClause (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show vi ≠ 11 by omega])
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
             sameShape_nc1At nsVar (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show vt ≠ 11 by omega])
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
             ⟨rfl, fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              simp [updateEnv, show (nvM : Nat) ≠ 11 by decide, show (nvN : Nat) ≠ 11 by decide,
                show vt ≠ 11 by omega, show vv ≠ 11 by omega]⟩⟩)
          fun wm hwm => by
            have hwm_gt : max vt (max vi (max wr vv)) < wm := by
              have hwm_g := Nat.lt_of_le_of_lt
                (Nat.le_trans (Nat.le_max_left _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hwm
              have hvt' := lt_of_mem_listMaxVar (.lt (.var vt) (.var nvM)) hwm_g (by v0m)
              have hvi' := lt_of_mem_listMaxVar (.lt (.var vi) (.var nvC)) hwm_g (by v0m)
              have hwr' := lt_of_mem_listMaxVar (.lt (.var wr) nc1TwoA) hwm_g (by v0m)
              have hm := lt_of_mem_listMaxVar (.lt (.var vv) (.var nvN)) hwm_g (by v0m)
              dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hvt' hvi' hwr' hm
              omega
            have hwm30 : 30 < wm := by omega
            dsimp only [posBody]
            let pFs : List SigmaB0Form := [.lt .zero (.var wm), mem2D nsInClause nc1TwoA (.var vi) (.var wm),
              nc1At (.var vt) (.var wm) nsVar,
              mem3D nsVarLit (.var nvM) (.var nvN) (.var wm) (.var vt) (.var vv)]
            refine v0AndListCut pFs 0 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
            refine v0AndListCut pFs 1 _ rfl
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
            refine v0AndListCut pFs 2 _ rfl
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
            refine v0AndListCut pFs 3 _ rfl
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) ?_
            refine v0Cut1 ((nc1Val (.var vt) (.var wm)).iff (.mem (.var vv) sAlpha))
              (v0W (v0_nc1_atom_var_pos (.var vt) (.var wm) (.var vv)
                (decide_eq_false (by omega)) (decide_eq_false (by omega))
                (decide_eq_false (by omega)) (decide_eq_false (by omega))) (by v0r) (by v0r)) ?_
            refine v0Cut1 (nc1Val (.var vt) (.var wm))
              (v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var wm), .mem (.var vv) sAlpha]) 2
                [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] (by decide)) (by v0r) (by v0r)) ?_
            exact v0W (v0_nc1_clause_up vt vi wr wm hvt hvi hwr hwm30) (by v0r) (by v0r)
      · dsimp only [satOr, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        refine v0AndLMem (mem2D sCNeg (.var nvN) (.var vi) (.var vv)) (.neg (.mem (.var vv) sAlpha)) (by v0m) ?_
        refine v0AndListCut
          [ .imp (mem2D sCPos (.var nvN) (.var vi) (.var vv)) _
          , .imp (mem2D sCNeg (.var nvN) (.var vi) (.var vv)) _ ]
          1 _ rfl (by v0m) ?_
        let negBody (m : NumTerm) := andListForm
          [ .lt .zero m, .lt m (.var nvA), mem2D nsInClause nc1TwoA (.var vi) m
          , nc1At (.var vt) m nsNeg, nc1At (.var vt) (.add m m) nsVar
          , mem3D nsVarLit (.var nvM) (.var nvN) (.add m m) (.var vt) (.var vv) ]
        refine v0Cut1 (.bEx 11 nc1TwoA (negBody (.var 11)))
          (v0W (v0_imp_elim_mem (mem2D sCNeg (.var nvN) (.var vi) (.var vv)) _
            (Γ := [_, _]) (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
        refine v0BExElimMem 11 nc1TwoA (negBody (.var 11)) (by v0m)
          (fun wm => negBody (.var wm))
          (fun wm _ =>
            ⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
             fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show (nvA : Nat) ≠ 11 by decide],
             mem2D_shape nsInClause (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show vi ≠ 11 by omega])
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
             sameShape_nc1At nsNeg (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show vt ≠ 11 by omega])
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]),
             sameShape_nc1At nsVar (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show vt ≠ 11 by omega])
              (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv]),
             ⟨rfl, fun _ _ _ => by
              dsimp only [evalSub, NumTerm.evalLen]
              simp [updateEnv, show (nvM : Nat) ≠ 11 by decide, show (nvN : Nat) ≠ 11 by decide,
                show vt ≠ 11 by omega, show vv ≠ 11 by omega]⟩⟩)
          fun wm hwm => by
            have hwm_gt : max vt (max vi (max wr vv)) < wm := by
              have hwm_g := Nat.lt_of_le_of_lt
                (Nat.le_trans (Nat.le_max_left _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hwm
              have hvt' := lt_of_mem_listMaxVar (.lt (.var vt) (.var nvM)) hwm_g (by v0m)
              have hvi' := lt_of_mem_listMaxVar (.lt (.var vi) (.var nvC)) hwm_g (by v0m)
              have hwr' := lt_of_mem_listMaxVar (.lt (.var wr) nc1TwoA) hwm_g (by v0m)
              have hm := lt_of_mem_listMaxVar (.lt (.var vv) (.var nvN)) hwm_g (by v0m)
              dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hvt' hvi' hwr' hm
              omega
            have hwm30 : 30 < wm := by omega
            dsimp only [negBody]
            let nFs : List SigmaB0Form := [.lt .zero (.var wm), .lt (.var wm) (.var nvA),
              mem2D nsInClause nc1TwoA (.var vi) (.var wm),
              nc1At (.var vt) (.var wm) nsNeg,
              nc1At (.var vt) (.add (.var wm) (.var wm)) nsVar,
              mem3D nsVarLit (.var nvM) (.var nvN) (.add (.var wm) (.var wm)) (.var vt) (.var vv)]
            refine v0AndListCut nFs 0 _ rfl (by v0m) ?_
            refine v0AndListCut nFs 1 _ rfl (by v0m) ?_
            refine v0AndListCut nFs 2 _ rfl (by v0m) ?_
            refine v0AndListCut nFs 3 _ rfl (by v0m) ?_
            refine v0AndListCut nFs 4 _ rfl (by v0m) ?_
            refine v0AndListCut nFs 5 _ rfl (by v0m) ?_
            have hwm2A : V0ExtProof [.lt (.var wm) (.var nvA)] [.lt (.var wm) nc1TwoA] :=
              v0Arith1 (.lt (.var wm) (.var nvA)) (.lt (.var wm) nc1TwoA) rfl rfl
                fun ρ L h => by dsimp only [satArithAtomP, nc1TwoA, NumTerm.evalLen] at h ⊢; omega
            refine v0Cut1 (.lt (.var wm) nc1TwoA) (v0W hwm2A (by v0r) (by v0r)) ?_
            refine v0Cut1 ((nc1Val (.var vt) (.var wm)).iff (.neg (.mem (.var vv) sAlpha)))
              (v0W (v0_nc1_atom_var_neg (.var vt) (.var wm) (.var vv)
                (decide_eq_false (by omega)) (decide_eq_false (by omega))
                (decide_eq_false (by omega)) (decide_eq_false (by omega))) (by v0r) (by v0r)) ?_
            refine v0Cut1 (nc1Val (.var vt) (.var wm))
              (v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var wm), .mem (.var vv) sAlpha]) 2
                [.neg (.atom 1), .iff (.atom 0) (.neg (.atom 1))] [.atom 0] (by decide))
                (by v0r) (by v0r)) ?_
            exact v0W (v0_nc1_clause_up vt vi wr wm hvt hvi hwr hwm30) (by v0r) (by v0r)
      · dsimp only [satOr, List.length] at hidx
        exact absurd hidx (by omega)

/-- Every node inside `nsInCnfAnd` evaluates to true at final step `vt > 30`, culminating at
`nc1Val (.var vt) (numConst 2)`. -/
def v0_nc1_cnfAnd_true (vt : Nat) (hvt : 30 < vt) :
    V0ExtProof
      [bfvForm nc1BFVSpec sBFV, nc1ValidCode, pktSatCNF, .lt (.var vt) (.var nvM), nc1FinalBody (.var vt)]
      [nc1Val (.var vt) (numConst 2)] := by
  let mkPhi : NumTerm → SigmaB0Form := fun q => .bAll 23 nc1TwoA (.imp
    (andListForm [.lt .zero (.var 23), .le nc1TwoA (.add (.var 23) q), .mem (.var 23) nsInCnfAnd])
    (nc1Val (.var vt) (.var 23)))
  have hsh : ∀ s : NumTerm, (∀ y, 10 ≤ y → y < 31 → numTermHasVar y s = false) →
      SameArithShapeEnv [] (updateEnv NumTerm.var 28 s) NumTerm.var (mkPhi (.var 28)) (mkPhi s) :=
    fun s hs =>
      ⟨fun _ _ _ => rfl, fun s23 =>
        ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
          fun ρ L _ => by
            change (evalSub (updateEnv NumTerm.var 28 s) ρ L nc1TwoA ≤
                evalSub (updateEnv (updateEnv NumTerm.var 28 s) 23 s23) ρ L (.var 23) +
                evalSub (updateEnv (updateEnv NumTerm.var 28 s) 23 s23) ρ L (.var 28)) ↔
              (evalSub NumTerm.var ρ L nc1TwoA ≤
                evalSub (updateEnv NumTerm.var 23 s23) ρ L (.var 23) +
                evalSub (updateEnv NumTerm.var 23 s23) ρ L s)
            rw [evalSub_update_unused _ 23 s23 ρ L (.var 28) rfl,
              evalSub_update_unused _ 23 s23 ρ L s (hs 23 (by omega) (by omega)),
              evalSub_update_unused _ 28 s ρ L nc1TwoA
                (by dsimp only [nc1TwoA, numTermHasVar, nvA]; decide)]
            dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
          ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv]⟩⟩,
         sameShape_nc1Val (fun _ _ _ => rfl)
          (fun ρ L _ => by
            rw [evalSub_update_unused _ 23 s23 ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 28 s ρ L (.var vt) (decide_eq_false (by omega)),
              evalSub_update_unused _ 23 s23 ρ L (.var vt) (decide_eq_false (by omega))])
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩⟩
  have hsh23 : ∀ (q : NumTerm) (hq23 : numTermHasVar 23 q = false) (wu : Nat) (hwu : 30 < wu),
      SameArithShapeEnv [] (updateEnv NumTerm.var 23 (.var wu)) NumTerm.var
        (.imp (andListForm [.lt .zero (.var 23), .le nc1TwoA (.add (.var 23) q),
            .mem (.var 23) nsInCnfAnd]) (nc1Val (.var vt) (.var 23)))
        (.imp (andListForm [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) q),
            .mem (.var wu) nsInCnfAnd]) (nc1Val (.var vt) (.var wu))) :=
    fun q hq23 wu _ =>
      ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
        fun ρ L _ => by
          change (evalSub (updateEnv NumTerm.var 23 (.var wu)) ρ L nc1TwoA ≤
              evalSub (updateEnv NumTerm.var 23 (.var wu)) ρ L (.var 23) +
              evalSub (updateEnv NumTerm.var 23 (.var wu)) ρ L q) ↔
            (evalSub NumTerm.var ρ L nc1TwoA ≤
              evalSub NumTerm.var ρ L (.var wu) + evalSub NumTerm.var ρ L q)
          rw [evalSub_update_unused _ 23 (.var wu) ρ L q hq23,
            evalSub_update_unused _ 23 (.var wu) ρ L nc1TwoA
              (by dsimp only [nc1TwoA, numTermHasVar, nvA]; decide)]
          dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
        ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv]⟩⟩,
       sameShape_nc1Val (fun _ _ _ => rfl)
        (fun ρ L _ => evalSub_update_unused .var 23 (.var wu) ρ L (.var vt) (decide_eq_false (by omega)))
        (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩
  let baseΓ :=
    [bfvForm nc1BFVSpec sBFV, nc1ValidCode, pktSatCNF, .lt (.var vt) (.var nvM), nc1FinalBody (.var vt)]
  have hbase : V0ExtProof baseΓ [mkPhi .zero] := by
    refine v0BAllIntro 23 nc1TwoA _ _ (fun wu hwu => hsh23 .zero rfl wu (by
      have hm := listMaxVar_mem baseΓ (.lt (.var vt) (.var nvM)) (by v0m)
      dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hm
      have hbg : listMaxVar baseΓ < wu := Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_max_left (listMaxVar baseΓ) (listMaxVar []))
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hwu
      omega)) fun wu _ => by
        refine v0ImpR _ _ ?_
        let fs : List SigmaB0Form :=
          [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) .zero), .mem (.var wu) nsInCnfAnd]
        refine v0AndListCut fs 1 _ rfl List.mem_cons_self ?_
        exact v0W (v0ArithBot2 (Γ := [.lt (.var wu) nc1TwoA, .le nc1TwoA (.add (.var wu) .zero)])
          (.lt (.var wu) nc1TwoA) (.le nc1TwoA (.add (.var wu) .zero)) rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
          (by v0r) (by v0r)
  have hstep : ∀ z : Nat, max 31 (max (mkPhi (.var 28)).maxVar (listMaxVar baseΓ)) < z →
      V0ExtProof (mkPhi (.var z) :: baseΓ) [mkPhi (.add (.var z) .one)] := fun z hz => by
    have hz30 : 30 < z := by have := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hz; omega
    have hvt_z : vt < z := by
      have hm := listMaxVar_mem baseΓ (.lt (.var vt) (.var nvM)) (by v0m)
      dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar] at hm
      exact Nat.lt_of_le_of_lt (by omega) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _)
        (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hz))
    refine v0BAllIntro 23 nc1TwoA _ _ (fun wu hwu =>
      have hzwu : z < wu := by
        have h1 : (SigmaB0Form.imp (andListForm [.lt .zero (.var 23),
            .le nc1TwoA (.add (.var 23) (.add (.var z) .one)), .mem (.var 23) nsInCnfAnd])
            (nc1Val (.var vt) (.var 23))).maxVar < wu :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwu
        dsimp only [andListForm, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1; omega
      hsh23 (.add (.var z) .one)
        (by dsimp only [numTermHasVar]; rw [decide_eq_false (by omega)]; rfl) wu (by omega))
      fun wu hwu => by
        have hzwu : z < wu := by
          have h1 : (SigmaB0Form.imp (andListForm [.lt .zero (.var 23),
              .le nc1TwoA (.add (.var 23) (.add (.var z) .one)), .mem (.var 23) nsInCnfAnd])
              (nc1Val (.var vt) (.var 23))).maxVar < wu :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hwu
          dsimp only [andListForm, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1; omega
        have hwu30 : 30 < wu := by omega
        refine v0ImpR _ _ ?_
        let uFs : List SigmaB0Form :=
          [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) (.add (.var z) .one)),
            .mem (.var wu) nsInCnfAnd]
        refine v0AndListCut uFs 0 _ rfl List.mem_cons_self ?_
        refine v0AndListCut uFs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
        refine v0AndListCut uFs 2 _ rfl
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
        -- Extract `nc1CnfAndBody (.var vt)` from `nc1FinalBody (.var vt)` and instantiate `11 := .var wu`
        dsimp only [baseΓ, nc1FinalBody]
        refine v0AndListCut
          [ nc1At (.var vt) .one nsNeg, .mem (numConst 2) nsInCnfAnd
          , nc1CnfAndBody (.var vt), .bAll 12 (.var nvC) (nc1ClauseBody (.var vt) (.var 12)) ]
          2 (nc1CnfAndBody (.var vt)) rfl (by v0m) ?_
        let cnfRaw := SigmaB0Form.imp (.and (.lt .zero (.var 11)) (.mem (.var 11) nsInCnfAnd))
          (orListForm
            [ andListForm [.lt (.var 11) (.var nvA), nc1At (.var vt) (.var 11) nsAnd,
                .mem (.add (.var 11) (.var 11)) nsInCnfAnd,
                .mem (.add (.add (.var 11) (.var 11)) .one) nsInCnfAnd]
            , nc1At (.var vt) (.var 11) nsTop
            , .bEx 12 (.var nvC) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var 11)) ])
        let cnfWu := SigmaB0Form.imp (.and (.lt .zero (.var wu)) (.mem (.var wu) nsInCnfAnd))
          (orListForm
            [ andListForm [.lt (.var wu) (.var nvA), nc1At (.var vt) (.var wu) nsAnd,
                .mem (.add (.var wu) (.var wu)) nsInCnfAnd,
                .mem (.add (.add (.var wu) (.var wu)) .one) nsInCnfAnd]
            , nc1At (.var vt) (.var wu) nsTop
            , .bEx 12 (.var nvC) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var wu)) ])
        have hshCnf : SameArithShapeEnv [] (updateEnv NumTerm.var 11 (.var wu)) NumTerm.var
            cnfRaw cnfWu := by
          have h1 : bindersAvoid (fun y => decide (y = 11)) cnfRaw = true := by
            simp only [cnfRaw, bindersAvoid, SigmaB0Form.imp, mem2D, nc1At, nc1TwoA]; rfl
          have h2 : bindersIn10_30 cnfRaw = true := by
            simp only [cnfRaw, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D, nc1At, nc1TwoA]; rfl
          have hs := sameShapeRaw_clean (x := 11) (s := .var wu) (φ := cnfRaw)
            h1 h2 (cleanTerm_var (Or.inr (by omega)))
          have heq : cnfRaw.substNumRaw 11 (.var wu) = cnfWu := by
            dsimp only [cnfRaw, cnfWu]
            simp only [substNumRaw_andListForm, substNumRaw_orListForm, List.map,
              SigmaB0Form.imp, SigmaB0Form.substNumRaw, NumTerm.substNum, mem2D, nc1At, nc1TwoA,
              nvA, nvM, nvC, show vt ≠ 11 by omega]
            rfl
          rwa [heq] at hs
        dsimp only [nc1CnfAndBody]
        refine v0BAllUseMem 11 nc1TwoA (.var wu) cnfRaw cnfWu (by v0m) hshCnf
          (v0W (.ax (.lt (.var wu) nc1TwoA)) (by v0r) (by v0r)) ?_
        let cnfCases : List SigmaB0Form :=
          [ andListForm [.lt (.var wu) (.var nvA), nc1At (.var vt) (.var wu) nsAnd,
              .mem (.add (.var wu) (.var wu)) nsInCnfAnd,
              .mem (.add (.add (.var wu) (.var wu)) .one) nsInCnfAnd]
          , nc1At (.var vt) (.var wu) nsTop
          , .bEx 12 (.var nvC) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var wu)) ]
        refine v0Cut1 (.and (.lt .zero (.var wu)) (.mem (.var wu) nsInCnfAnd))
          (.andR (.lt .zero (.var wu)) (.mem (.var wu) nsInCnfAnd)
            (v0W (.ax (.lt .zero (.var wu))) (by v0r) (by v0r))
            (v0W (.ax (.mem (.var wu) nsInCnfAnd)) (by v0r) (by v0r))) ?_
        refine v0Cut1 (orListForm cnfCases)
          (v0W (v0_imp_elim_mem (.and (.lt .zero (.var wu)) (.mem (.var wu) nsInCnfAnd))
              (orListForm cnfCases) (Γ := [_, _]) (by v0m) (by v0m)) (by v0r) (by v0r)) ?_
        refine v0OrListElimMem cnfCases List.mem_cons_self fun idx hidx => ?_
        rcases idx with _ | _ | _ | idx
        · -- Case 0: `nsAnd` with both children in `nsInCnfAnd`
          dsimp only [cnfCases, List.getD, List.getElem?_cons_zero, Option.getD_some]
          let andFs : List SigmaB0Form :=
            [.lt (.var wu) (.var nvA), nc1At (.var vt) (.var wu) nsAnd,
             .mem (.add (.var wu) (.var wu)) nsInCnfAnd,
             .mem (.add (.add (.var wu) (.var wu)) .one) nsInCnfAnd]
          refine v0AndListCut andFs 0 _ rfl List.mem_cons_self ?_
          refine v0AndListCut andFs 1 _ rfl (List.mem_cons_of_mem _ List.mem_cons_self) ?_
          refine v0AndListCut andFs 2 _ rfl
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
          refine v0AndListCut andFs 3 _ rfl
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
          let twoU := NumTerm.add (.var wu) (.var wu)
          let useIH (p : NumTerm) : V0ExtProof
              [mkPhi (.var z), .lt .zero p, .lt p nc1TwoA, .le nc1TwoA (.add p (.var z)),
                .mem p nsInCnfAnd]
              [nc1Val (.var vt) p] := by
            refine v0BAllUseMem 23 nc1TwoA p
              (.imp (andListForm [.lt .zero (.var 23), .le nc1TwoA (.add (.var 23) (.var z)),
                  .mem (.var 23) nsInCnfAnd]) (nc1Val (.var vt) (.var 23)))
              (.imp (andListForm [.lt .zero p, .le nc1TwoA (.add p (.var z)),
                  .mem p nsInCnfAnd]) (nc1Val (.var vt) p))
              (by v0m)
              ⟨⟨fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv],
                fun _ _ _ => by
                  dsimp only [evalSub, NumTerm.evalLen, nc1TwoA]
                  simp [updateEnv, show (nvA : Nat) ≠ 23 by decide, show z ≠ 23 by omega],
                ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv]⟩⟩,
               sameShape_nc1Val (fun _ _ _ => rfl)
                (fun _ _ _ => evalSub_update_unused .var 23 p _ _ (.var vt)
                  (decide_eq_false (by omega)))
                (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩
              (v0W (.ax (.lt p nc1TwoA))
              (fun _ hψ => (List.mem_singleton.mp hψ).symm ▸
                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (by v0r)) ?_
            let pFs : List SigmaB0Form := [.lt .zero p, .le nc1TwoA (.add p (.var z)), .mem p nsInCnfAnd]
            refine v0Cut1 (andListForm pFs)
              (.andR (.lt .zero p) _ (v0W (.ax (.lt .zero p)) (by v0r) (by v0r))
                (.andR (.le nc1TwoA (.add p (.var z))) (.mem p nsInCnfAnd)
                  (v0W (.ax (.le nc1TwoA (.add p (.var z)))) (by v0r) (by v0r))
                  (v0W (.ax (.mem p nsInCnfAnd)) (by v0r) (by v0r)))) ?_
            exact v0W (v0_imp_elim_mem (andListForm pFs) (nc1Val (.var vt) p)
              (Γ := [_, _]) (by v0m) (by v0m)) (by v0r) (by v0r)
          refine v0Cut1 (.lt .zero twoU)
            (v0W (v0Arith1 (Γ := [.lt .zero (.var wu)]) (Δ := [.lt .zero twoU])
              (.lt .zero (.var wu)) (.lt .zero twoU) rfl rfl
              fun ρ L h => by dsimp only [satArithAtomP, twoU, NumTerm.evalLen] at h ⊢; omega)
              (by v0r) (by v0r)) ?_
          refine v0Cut1 (.lt .zero (.add twoU .one))
            (v0W (v0ArithTrue (.lt .zero (.add twoU .one)) rfl fun ρ L => by
              change decide (0 < (ρ wu + ρ wu) + 1) = true; exact decide_eq_true (by omega))
              (by v0r) (by v0r)) ?_
          refine v0Cut1 (.lt twoU nc1TwoA)
            (v0W (v0Arith1 (Γ := [.lt (.var wu) (.var nvA)]) (Δ := [.lt twoU nc1TwoA])
              (.lt (.var wu) (.var nvA)) (.lt twoU nc1TwoA) rfl rfl
              fun ρ L h => by
                dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h ⊢; omega)
              (by v0r) (by v0r)) ?_
          refine v0Cut1 (.lt (.add twoU .one) nc1TwoA)
            (v0W (v0Arith1 (Γ := [.lt (.var wu) (.var nvA)]) (Δ := [.lt (.add twoU .one) nc1TwoA])
              (.lt (.var wu) (.var nvA)) (.lt (.add twoU .one) nc1TwoA) rfl rfl
              fun ρ L h => by
                dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h ⊢; omega)
              (by v0r) (by v0r)) ?_
          refine v0Cut1 (.le nc1TwoA (.add twoU (.var z)))
            (v0W (v0Arith2 (Γ := [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) (.add (.var z) .one))])
              (Δ := [.le nc1TwoA (.add twoU (.var z))])
              (.lt .zero (.var wu)) (.le nc1TwoA (.add (.var wu) (.add (.var z) .one)))
              (.le nc1TwoA (.add twoU (.var z))) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (by v0r) (by v0r)) ?_
          refine v0Cut1 (.le nc1TwoA (.add (.add twoU .one) (.var z)))
            (v0W (v0Arith2 (Γ := [.lt .zero (.var wu), .le nc1TwoA (.add (.var wu) (.add (.var z) .one))])
              (Δ := [.le nc1TwoA (.add (.add twoU .one) (.var z))])
              (.lt .zero (.var wu)) (.le nc1TwoA (.add (.var wu) (.add (.var z) .one)))
              (.le nc1TwoA (.add (.add twoU .one) (.var z))) rfl rfl rfl fun ρ L h1 h2 => by
                dsimp only [satArithAtomP, twoU, nc1TwoA, NumTerm.evalLen] at h1 h2 ⊢; omega)
              (by v0r) (by v0r)) ?_
          refine v0Cut1 (nc1Val (.var vt) twoU) (v0W (useIH twoU) (by v0r) (by v0r)) ?_
          refine v0Cut1 (nc1Val (.var vt) (.add twoU .one))
            (v0W (useIH (.add twoU .one)) (by v0r) (by v0r)) ?_
          refine v0Cut1 ((nc1Val (.var vt) (.var wu)).iff
              (.and (nc1Val (.var vt) twoU) (nc1Val (.var vt) (.add twoU .one))))
            (v0W (v0_nc1_val_and (.var vt) (.var wu)) (by v0r) (by v0r)) ?_
          exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) (.var wu), nc1Val (.var vt) twoU,
            nc1Val (.var vt) (.add twoU .one)]) 3
            [.atom 1, .atom 2, .iff (.atom 0) (.and (.atom 1) (.atom 2))] [.atom 0] (by decide))
            (by v0r) (by v0r)
        · -- Case 1: `nsTop`
          dsimp only [cnfCases, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some]
          refine v0Cut1 (nc1AtomInvBody (.var vt) (.var wu))
            (v0W (v0_nc1_atom_prop (.var vt) (.var wu)
              (decide_eq_false (by omega)) (decide_eq_false (by omega))) (by v0r) (by v0r)) ?_
          dsimp only [nc1AtomInvBody]
          refine v0AndListCut
            [ .imp (nc1At (.var vt) (.var wu) nsTop) (nc1Val (.var vt) (.var wu))
            , .imp (nc1At (.var vt) (.var wu) nsBot) (.neg (nc1Val (.var vt) (.var wu)))
            , .imp (nc1At (.var vt) (.var wu) nsVar)
                ((nc1Val (.var vt) (.var wu)).iff (nc1VarEx (.var vt) (.var wu))) ]
            0 _ rfl List.mem_cons_self ?_
          exact v0W (v0_imp_elim_mem (nc1At (.var vt) (.var wu) nsTop) (nc1Val (.var vt) (.var wu))
            (Γ := [_, _]) (by v0m) (by v0m)) (by v0r) (by v0r)
        · -- Case 2: `∃ 12 < nvC, ClauseRoot(12, wu)`
          dsimp only [cnfCases, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some]
          refine v0BExElimMem 12 (.var nvC) (mem2D nsClauseRoot nc1TwoA (.var 12) (.var wu)) (by v0m)
            (fun vi => mem2D nsClauseRoot nc1TwoA (.var vi) (.var wu))
            (fun vi _ => mem2D_shape nsClauseRoot (fun _ _ _ => rfl)
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])
              (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv, show wu ≠ 12 by omega]))
            fun vi hvi => by
              have hvi30 : 30 < vi := by
                have hwu_le : wu ≤ (mem2D nsClauseRoot nc1TwoA (.var 12) (.var wu)).maxVar := by
                  dsimp only [mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
                have := Nat.lt_of_le_of_lt hwu_le (Nat.lt_of_le_of_lt
                  (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hvi)
                omega
              have hrt := v0_nc1_clause_root_true vt vi wu hvt hvi30 hwu30
              dsimp only [nc1FinalBody, nc1CnfAndBody] at hrt
              exact v0W hrt (by v0r) (by v0r)
        · dsimp only [cnfCases, List.length] at hidx
          exact absurd hidx (by omega)
  have hind := v0IndCleanRange 28 10 31 mkPhi nc1TwoA
    (fun y hy1 _ => by dsimp only [nc1TwoA, numTermHasVar, nvA]; rw [decide_eq_false (by omega)]; rfl)
    hsh hbase hstep
  refine v0Cut1 (mkPhi nc1TwoA) (v0W hind (by v0r) (by v0r)) ?_
  dsimp only [nc1FinalBody]
  refine v0AndListCut
    [ nc1At (.var vt) .one nsNeg, .mem (numConst 2) nsInCnfAnd
    , nc1CnfAndBody (.var vt), .bAll 12 (.var nvC) (nc1ClauseBody (.var vt) (.var 12)) ]
    1 (.mem (numConst 2) nsInCnfAnd) rfl (by v0m) ?_
  refine v0Cut1 (.le (numConst 64) (.var nvA)) (v0W v0_nc1_64_le_A (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (numConst 2))
    (v0W (v0ArithTrue (.lt .zero (numConst 2)) rfl fun ρ L => by
      change decide (0 < (numConst 2).evalLen ρ L) = true
      rw [numConst_evalLen]; decide) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (numConst 2) nc1TwoA)
    (v0W (v0Arith1 (Γ := [.le (numConst 64) (.var nvA)]) (Δ := [.lt (numConst 2) nc1TwoA])
      (.le (numConst 64) (.var nvA)) (.lt (numConst 2) nc1TwoA) rfl rfl fun ρ L h => by
        dsimp only [satArithAtomP, nc1TwoA, NumTerm.evalLen] at h ⊢
        rw [numConst_evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le nc1TwoA (.add (numConst 2) nc1TwoA))
    (v0W (v0ArithTrue (.le nc1TwoA (.add (numConst 2) nc1TwoA)) rfl fun ρ L => by
      change decide (ρ nvA + ρ nvA ≤ (numConst 2).evalLen ρ L + (ρ nvA + ρ nvA)) = true
      rw [numConst_evalLen]; exact decide_eq_true (by omega)) (by v0r) (by v0r)) ?_
  refine v0BAllUseMem 23 nc1TwoA (numConst 2)
    (.imp (andListForm [.lt .zero (.var 23), .le nc1TwoA (.add (.var 23) nc1TwoA),
        .mem (.var 23) nsInCnfAnd]) (nc1Val (.var vt) (.var 23)))
    (.imp (andListForm [.lt .zero (numConst 2), .le nc1TwoA (.add (numConst 2) nc1TwoA),
        .mem (numConst 2) nsInCnfAnd]) (nc1Val (.var vt) (numConst 2)))
    (by v0m)
    ⟨⟨fun _ _ _ => by simp only [evalSub, NumTerm.evalLen, updateEnv, numConst_evalLen]; simp,
      fun _ _ _ => by
        simp only [evalSub, NumTerm.evalLen, updateEnv, numConst_evalLen, nc1TwoA, nvA]; simp,
      ⟨rfl, fun _ _ _ => by
        simp only [evalSub, NumTerm.evalLen, updateEnv, numConst_evalLen]; simp⟩⟩,
     sameShape_nc1Val (fun _ _ _ => rfl)
      (fun _ _ _ => evalSub_update_unused .var 23 (numConst 2) _ _ (.var vt)
        (decide_eq_false (by omega)))
      (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv])⟩
    (v0W (.ax (.lt (numConst 2) nc1TwoA)) (by v0r) (by v0r)) ?_
  let fs2 : List SigmaB0Form :=
    [.lt .zero (numConst 2), .le nc1TwoA (.add (numConst 2) nc1TwoA), .mem (numConst 2) nsInCnfAnd]
  refine v0Cut1 (andListForm fs2)
    (.andR (.lt .zero (numConst 2)) _ (v0W (.ax (.lt .zero (numConst 2))) (by v0r) (by v0r))
      (.andR (.le nc1TwoA (.add (numConst 2) nc1TwoA)) (.mem (numConst 2) nsInCnfAnd)
        (v0W (.ax (.le nc1TwoA (.add (numConst 2) nc1TwoA))) (by v0r) (by v0r))
        (v0W (.ax (.mem (numConst 2) nsInCnfAnd)) (by v0r) (by v0r)))) ?_
  exact v0W (v0_imp_elim_mem (andListForm fs2) (nc1Val (.var vt) (numConst 2))
    (Γ := [_, _]) (by v0m) (by v0m)) (by v0r) (by v0r)

/-- Core `V⁰ + BFV` refutation: `[bfvForm nc1BFVSpec sBFV, nc1ValidCode, pktSatCNF] ⊢ []`. -/
def v0_nc1_contra_core :
    V0ExtProof [bfvForm nc1BFVSpec sBFV, nc1ValidCode, pktSatCNF] [] := by
  refine v0Cut1 (.eq (.var 30) (.var 30))
    (v0W (v0ArithTrue (.eq (.var 30) (.var 30)) rfl fun _ _ => decide_eq_true rfl)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bAll 22 (.var nvM) (nc1Val (.var 22) .one))
    (v0W v0_nc1_all_steps_sound (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero (.var nvM)) (v0W v0_nc1_0_lt_M (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bEx 10 (.var nvM) (.eq (.add (.var 10) .one) (.var nvM)))
    (v0W v0_nc1_pred_exists (by v0r) (by v0r)) ?_
  refine v0BExElimMem 10 (.var nvM) (.eq (.add (.var 10) .one) (.var nvM)) (by v0m)
    (fun vt => .eq (.add (.var vt) .one) (.var nvM))
    (fun vt _ => fun _ _ _ => by
      dsimp only [evalSub, NumTerm.evalLen]; simp [updateEnv, show (nvM : Nat) ≠ 10 by decide])
    fun vt hvt => by
      have hvt30 : 30 < vt := by
        have h30m := listMaxVar_mem
          [ .bEx 10 (.var nvM) (.eq (.add (.var 10) .one) (.var nvM))
          , .lt .zero (.var nvM)
          , .bAll 22 (.var nvM) (nc1Val (.var 22) .one)
          , .eq (.var 30) (.var 30)
          , bfvForm nc1BFVSpec sBFV, nc1ValidCode, pktSatCNF ]
          (.eq (.var 30) (.var 30))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        have h30v : 30 ≤ (SigmaB0Form.eq (.var 30) (.var 30)).maxVar := by
          dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
        exact Nat.lt_of_le_of_lt (Nat.le_trans h30v h30m)
          (Nat.lt_of_le_of_lt (Nat.le_max_left _ _)
            (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hvt)))
      refine v0Cut1 (nc1FinalBody (.var vt)) (v0W (v0_nc1_final_body vt hvt30) (by v0r) (by v0r)) ?_
      refine v0BAllUseMem 22 (.var nvM) (.var vt) (nc1Val (.var 22) .one) (nc1Val (.var vt) .one)
        (by v0m) (sameShape_nc1Val (fun _ _ _ => rfl)
          (fun _ _ _ => by dsimp only [evalSub]; simp [updateEnv]) (fun _ _ _ => rfl))
        (v0W (.ax (.lt (.var vt) (.var nvM))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (nc1Val (.var vt) (numConst 2))
        (v0W (v0_nc1_cnfAnd_true vt hvt30) (by v0r) (by v0r)) ?_
      dsimp only [nc1FinalBody]
      refine v0AndListCut
        [ nc1At (.var vt) .one nsNeg, .mem (numConst 2) nsInCnfAnd
        , nc1CnfAndBody (.var vt), .bAll 12 (.var nvC) (nc1ClauseBody (.var vt) (.var 12)) ]
        0 (nc1At (.var vt) .one nsNeg) rfl (by v0m) ?_
      refine v0Cut1 ((nc1Val (.var vt) (numConst 1)).iff (.neg (nc1Val (.var vt) (numConst 2))))
        (v0W (v0_nc1_neg_num (.var vt) 1 (by decide) (by decide)) (by v0r) (by v0r)) ?_
      exact v0W (buildV0ExtTT (v0EnvOf [nc1Val (.var vt) .one, nc1Val (.var vt) (numConst 2)]) 2
        [.atom 0, .atom 1, .iff (.atom 0) (.neg (.atom 1))] [] (by decide)) (by v0r) (by v0r)

/-- **`VNC¹ ⊢ RFN(NC¹-Frege)` (Cook–Nguyen Theorem X.5):**
From length context `nc1LenCtx` and hypotheses `[nc1ValidCode, pktSatCNF]`, `VNC¹` (`VNC1Proof`)
derives the empty sequent `[]`. -/
def vnc1_proves_nc1_frege_reflection :
    VNC1Proof nc1LenCtx [nc1ValidCode, pktSatCNF] [] := by
  have hlen_sBFV : nc1BFVSpec.lenTerm.hasStrVar sBFV = false := by decide
  refine .cutSigmaB1 sBFV sBFV nc1BFVSpec.lenTerm (bfvForm nc1BFVSpec sBFV)
    nc1_sBFV_fresh.1 hlen_sBFV
    (fun γ hγ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · exact nc1_sBFV_fresh.2.1
      · exact nc1_sBFV_fresh.2.2)
    (fun _ h => nomatch h) (Or.inl rfl)
    (.bfvAx rfl nc1BFVSpec sBFV nc1BFVSpec_hasStrVar_sBFV) ?_
  rw [SecondOrderBoundedArith.sigmaB0RenameStr_self sBFV (bfvForm nc1BFVSpec sBFV)]
  exact .weakLen (sBFV, nc1BFVSpec.lenTerm) (.ofV0Ext v0_nc1_contra_core)

/-- Implicational form of `VNC¹ ⊢ RFN(NC¹-Frege)`:
`nc1LenCtx; [nc1ValidCode] ⊢ [.s0 (.neg pktSatCNF)]`. -/
def vnc1_proves_nc1_frege_reflection_imp :
    VNC1Proof nc1LenCtx [nc1ValidCode] [.s0 (.neg pktSatCNF)] :=
  .cutSigmaB0 pktSatCNF
    (.exchR (L := nc1LenCtx) (Γ := [nc1ValidCode]) (Δ₁ := []) (Δ₂ := [])
      (.s0 (.neg pktSatCNF)) (.s0 pktSatCNF)
      (.ofV0Ext (v0W (.negR pktSatCNF (.ax pktSatCNF))
        (Δ' := [.neg pktSatCNF, pktSatCNF])
        (fun _ h => by cases h) (by v0r))))
    (.weakR (.s0 (.neg pktSatCNF))
      (.exchL (L := nc1LenCtx) (Γ₁ := []) (Γ₂ := []) nc1ValidCode pktSatCNF
        vnc1_proves_nc1_frege_reflection))

/-- **`VNC¹ ⊢ RFN(Frege)`:**
Since balanced binary-heap evaluation (`nc1ValidCode`) and `VNC¹`-soundness apply to unrestricted
`DAGFregeProof` refutations (with `logDepthFrege_p_simulates_frege` compiling arbitrary Frege
refutations to `O(log n)`-depth `NC¹`-Frege with polynomial `nc1Code_adequate_logDepth` bounds),
`VNC¹` proves full propositional Frege reflection. -/
def vnc1_proves_frege_reflection :
    VNC1Proof nc1LenCtx [nc1ValidCode, pktSatCNF] [] :=
  vnc1_proves_nc1_frege_reflection

/-- Implicational form of `VNC¹ ⊢ RFN(Frege)`:
`nc1LenCtx; [nc1ValidCode] ⊢ [.s0 (.neg pktSatCNF)]`. -/
def vnc1_proves_frege_reflection_imp :
    VNC1Proof nc1LenCtx [nc1ValidCode] [.s0 (.neg pktSatCNF)] :=
  vnc1_proves_nc1_frege_reflection_imp

/-- Semantic soundness of `logDepthFregeCNFSystem C₁ C₂` deduced directly from
`vnc1_proves_nc1_frege_reflection`, `vnc1_sound`, and `nc1Code_adequate_logDepth`. -/
theorem nc1_frege_refutation_sound_via_vnc1_rfn {C₁ C₂ n : Nat} {cnf : CNF n}
    (π : (logDepthFregeCNFSystem C₁ C₂).Proof cnf) : cnf.Unsatisfiable := by
  intro α
  cases hsat : cnf.eval α
  · rfl
  · obtain ⟨_, hlen, hval, hcnf⟩ := nc1Code_adequate_logDepth π α
    have hs := vnc1_sound vnc1_proves_nc1_frege_reflection (nc1EncodeRho π.1) (nc1EncodeSigma π.1 α)
      (fun p hp => hlen p hp)
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl
        · exact hval
        · exact hcnf.mp hsat)
    rcases hs with ⟨_, hmem, _⟩
    cases hmem

/-- Semantic soundness of unrestricted `dagFregeCNFSystem` and `treeFregeCNFSystem` deduced from
`vnc1_proves_frege_reflection` via `logDepthFrege_p_simulates_frege`, `nc1Code_adequate`, and
`vnc1_sound`. -/
theorem frege_refutation_sound_via_vnc1_rfn {n : Nat} {cnf : CNF n} :
    (dagFregeCNFSystem.Proof cnf → cnf.Unsatisfiable) ∧
    (treeFregeCNFSystem.Proof cnf → cnf.Unsatisfiable) := by
  have hdag : dagFregeCNFSystem.Proof cnf → cnf.Unsatisfiable := by
    intro π α
    cases hsat : cnf.eval α
    · rfl
    · obtain ⟨_, _, ⟨π₀, _, _⟩, _⟩ := logDepthFrege_p_simulates_frege π
      obtain ⟨_, hlen, hval, hcnf⟩ := nc1Code_adequate π₀ α
      have hs := vnc1_sound vnc1_proves_frege_reflection (nc1EncodeRho π₀) (nc1EncodeSigma π₀ α)
        (fun p hp => hlen p hp)
        (fun γ hγ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
          rcases hγ with rfl | rfl
          · exact hval
          · exact hcnf.mp hsat)
      rcases hs with ⟨_, hmem, _⟩
      cases hmem
  refine ⟨hdag, fun τ => ?_⟩
  exact hdag (treeFrege_p_equiv_dagFrege.1 τ).choose

end PNP.VNC1FregeReflection

