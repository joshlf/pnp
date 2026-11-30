/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0PKTStepSoundness

/-!
# Cook–Nguyen Chapter X §2–3: `VTC⁰ ⊢ RFN_d(PKT)` Step Soundness & Reflection

This module completes the internal `VTC⁰` soundness proof for depth-`d` `PKT` refutations
(`vtc0_proves_pkt_reflection`) on top of `PNP.VTC0PKTStepSoundness`:

1. **Grid & Gate Extraction Helpers (`v0_pkt_ceGrid_iff_chId`, `v0_pkt_nonNeg_semNode_at`):**
   Connects child-evaluation grid membership `mem2D CE pktStride u k` directly to `nodeVal V c`
   whenever `sChAct(u, k)` and `sChId(u, k, c)` hold, and packages `nonNeg_semNode` projections.
2. **Threshold `ThCons` Counting Invariance (`v0_pkt_thGe_of_neg_chAct_thK`, `v0_pkt_thCons_eval_cases`):**
   Proves the `VTC⁰` counting contradiction when a threshold gate has an inactive child slot before its
   threshold rank, proves shifted-slice count equations for `rPktStepThBody`, and derives the
   semantic disjunctions needed by `ThConsL` and `ThConsR`.
3. **Rule-by-Rule Step Soundness & Final Contradiction (`vtc0_proves_pkt_reflection`):**
   Handles all 16 `PKT` rules, inducts across steps `0 ≤ t < vM`, contradicts the empty final sequent,
   and connects to concrete `PKTRefutation` instances via `pktCode_adequate`.
-/

namespace PNP.VTC0PKTReflection

open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.TC0Frege
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.VTC0ToTC0FregeTranslation

local macro "v0lhs1" : tactic => `(tactic| (first | exact v0mem_nil | refine v0mem_cons ?_ ?_))
local macro "v0lhs8" : tactic => `(tactic| (
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1))
local macro "v0step1" : tactic => `(tactic| (first | with_reducible_and_instances exact v0InHead | apply v0InTail))
local macro "v0step8" : tactic => `(tactic| (
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1
  all_goals try v0step1; all_goals try v0step1; all_goals try v0step1; all_goals try v0step1))
local macro "v0r" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm, mem2D, mem3D,
    rowBV_bitAt, zeroBV_bitAt, oneBV_bitAt, negBV_bitAt, binSumBV_bitAt]
  try v0lhs8
  try v0lhs8
  try v0lhs8
  try v0lhs8
  try v0step8
  try v0step8
  try v0step8
  try v0step8
  try v0step8
  try v0step8
  try v0step8
  try v0step8))

local macro "v0m" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-- Disjunction elimination on `.or a b ∈ Γ`. -/
def v0OrLMem {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form) (hmem : .or a b ∈ Γ)
    (h1 : V0ExtProof (a :: Γ) Δ) (h2 : V0ExtProof (b :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 (.or a b)
    (v0W (.ax (.or a b)) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hmem)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self))
    (.orL a b h1 h2)

/-! ### Section 1: Core Invariants, Membership Congruence & `ceGridAx` Extraction -/

/-- The six semantic invariants maintained across the `PKT` step-soundness proof. -/
def pktCoreInvs (d : Nat) : List SigmaB0Form :=
  [ pktValidCode d
  , pktSatCNF
  , numOnesForm sThK sCntThK pktCELen pktWTerm
  , numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm
  , ceGridAx (sVal d) (sCE d)
  , semAtLevel d d (sVal d) (sCE d) (sCnt d) ]

private theorem maxVar_iff (p q : SigmaB0Form) :
    (p.iff q).maxVar = max p.maxVar q.maxVar := by
  dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar]; omega

/-- Lower bound `43 ≤ (ceGridAx V CE).maxVar`, so fresh eigenvariables exceed `43`. -/
theorem ceGridAx_maxVar_ge_43 (V CE : Nat) : 43 ≤ (ceGridAx V CE).maxVar := by
  dsimp only [ceGridAx, SigmaB0Form.maxVar]
  rw [maxVar_iff]
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]
  omega

/-- Variable-absence lemma from `t.maxVar < x`. -/
theorem numTermHasVar_lt (x : Nat) (t : NumTerm) (ht : t.maxVar < x) :
    numTermHasVar x t = false := by
  induction t with
  | var y =>
      dsimp only [numTermHasVar, NumTerm.maxVar] at ht ⊢
      exact decide_eq_false (by omega)
  | zero | one | len _ => rfl
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [NumTerm.maxVar] at ht
      dsimp only [numTermHasVar]
      rw [iha (by omega), ihb (by omega)]; rfl

/-- Evaluation of the updated variable under `updateEnv` with length substitution. -/
theorem evalSub_upd_self_len (s : Nat → NumTerm) (x : Nat) (t : NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv s x t) ρ L (.var x) = NumTerm.evalLen ρ L t := by
  dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]

/-- Shape congruence for `mem3D` over a condition context `C`. -/
theorem mem3D_shape' {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (X : Nat)
    {m₁ m₂ p₁ p₂ i₁ i₂ j₁ j₂ k₁ k₂ : NumTerm}
    (hm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L m₁ = evalSub s₂ ρ L m₂)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hi : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂)
    (hj : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L j₁ = evalSub s₂ ρ L j₂)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂) :
    SameArithShapeEnv C s₁ s₂ (mem3D X m₁ p₁ i₁ j₁ k₁) (mem3D X m₂ p₂ i₂ j₂ k₂) :=
  ⟨rfl, fun ρ L hC => by
    have h1 := hm ρ L hC; have h2 := hp ρ L hC
    have h3 := hi ρ L hC; have h4 := hj ρ L hC; have h5 := hk ρ L hC
    dsimp only [mem3D, evalSub, NumTerm.evalLen] at h1 h2 h3 h4 h5 ⊢
    rw [h1, h2, h3, h4, h5]⟩

/-- Symmetry of term equality in `V⁰`. -/
def v0_eq_symm (u v : NumTerm) : V0ExtProof [.eq u v] [.eq v u] :=
  .basicArith
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hφ
      · rfl
      · rcases List.mem_singleton.mp hφ with rfl; rfl)
    (fun ρ L hh => by
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      have h := hh _ List.mem_cons_self
      dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
      exact decide_eq_true (of_decide_eq_true h).symm)

/-- Congruence on `NumTerm` equality for arithmetic equations `u₁ = u₂`. -/
def v0_arith_eq_congr (u₁ u₂ v₁ v₂ : NumTerm)
    (h : ∀ ρ L, NumTerm.evalLen ρ L u₁ = NumTerm.evalLen ρ L u₂ →
      NumTerm.evalLen ρ L v₁ = NumTerm.evalLen ρ L v₂) :
    V0ExtProof [.eq u₁ u₂] [.eq v₁ v₂] :=
  .basicArith
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | hφ
      · rfl
      · rcases List.mem_singleton.mp hφ with rfl; rfl)
    (fun ρ L hh => by
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      have h0 := hh _ List.mem_cons_self
      dsimp only [satArithAtom, NumTerm.evalLen] at h0 ⊢
      exact decide_eq_true (h ρ L (of_decide_eq_true h0)))

/-- Membership congruence in set variable `X` along `u = v`. -/
def v0_mem_eq_cong (X : Nat) (u v : NumTerm) :
    V0ExtProof [.eq u v, .mem u X] [.mem v X] :=
  V0ExtProof.basicMemCong u v X

/-- Membership congruence in the row coordinate of `mem2D R m a b`. -/
def v0_mem2D_eq_mid (R : Nat) (m a₁ a₂ b : NumTerm) :
    V0ExtProof [.eq a₁ a₂, mem2D R m a₁ b] [mem2D R m a₂ b] := by
  refine v0Cut1 (.eq ((a₁.mul m).add b) ((a₂.mul m).add b))
    (v0W (v0_arith_eq_congr a₁ a₂ ((a₁.mul m).add b) ((a₂.mul m).add b) fun ρ L h => by
      dsimp only [NumTerm.evalLen] at h ⊢; rw [h]) (by v0r) (by v0r)) ?_
  exact v0W (V0ExtProof.basicMemCong ((a₁.mul m).add b) ((a₂.mul m).add b) R) (by v0r) (by v0r)

/-- Derived iff-introduction for `V0ExtProof`. -/
def v0IffIntro {Γ : List SigmaB0Form} (a b : SigmaB0Form)
    (h1 : V0ExtProof (a :: Γ) [b]) (h2 : V0ExtProof (b :: Γ) [a]) :
    V0ExtProof Γ [.iff a b] :=
  .andR (a.imp b) (b.imp a) (v0ImpR a b h1) (v0ImpR b a h2)

/-- Modus ponens cut: from `a.imp b ∈ Γ` and `Γ ⊢ [a]`, introduces `b` into `Γ`. -/
def v0CutImp {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form) (himp : a.imp b ∈ Γ)
    (ha : V0ExtProof Γ [a]) (hk : V0ExtProof (b :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 b (v0ImpElim a b
    (v0W (.ax (a.imp b)) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact himp)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self))
    (v0W ha (fun _ h => h)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self))) hk

/-- Cut-eliminated implication elimination with explicit consequent `b`. -/
def v0_imp_elim_mem {Γ : List SigmaB0Form} (a b : SigmaB0Form) (himp : a.imp b ∈ Γ) (ha : a ∈ Γ) :
    V0ExtProof Γ [b] :=
  v0ImpElim a b
    (v0W (.ax (a.imp b)) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact himp)
      (fun _ h => h))
    (v0W (.ax a) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ha)
      (fun _ h => h))

/-- Universal instantiation for an arbitrary `.bAll x b φ ∈ Γ`. -/
def v0BAllUseMem {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ φs : SigmaB0Form)
    (hmem : .bAll x b φ ∈ Γ)
    (hsh : SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var φ φs)
    (hlt : V0ExtProof Γ (.lt s b :: Δ)) (hcont : V0ExtProof (φs :: Γ) Δ) :
    V0ExtProof Γ Δ :=
  v0Cut1 (.bAll x b φ)
    (v0W (.ax (.bAll x b φ)) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hmem) (by v0r))
    (v0BAllUse x b s φ φs hsh hlt hcont)

/-- Bit-vector equality congruence along term equality `r₁ = r₂` on `rowBV Cnt _ wTerm`. -/
def v0_rowBV_eq_congr (Cnt : Nat) (r₁ r₂ wTerm : NumTerm) :
    V0ExtProof [.eq r₁ r₂] [binEqForm (rowBV Cnt r₁ wTerm) (rowBV Cnt r₂ wTerm) wTerm] :=
  v0_binEq_intro (rowBV Cnt r₁ wTerm) (rowBV Cnt r₂ wTerm) wTerm [.eq r₁ r₂] [] fun z _ => by
    have h12 : V0ExtProof [.lt (.var z) wTerm, .eq r₁ r₂, .mem (.add (.mul r₁ wTerm) (.var z)) Cnt]
        [.mem (.add (.mul r₂ wTerm) (.var z)) Cnt] :=
      v0Cut1 (.eq (.add (.mul r₁ wTerm) (.var z)) (.add (.mul r₂ wTerm) (.var z)))
        (v0W (v0_arith_eq_congr r₁ r₂ (.add (.mul r₁ wTerm) (.var z))
          (.add (.mul r₂ wTerm) (.var z)) fun ρ L h => by
            dsimp only [NumTerm.evalLen] at h ⊢; rw [h]) (by v0r) (by v0r))
        (v0W (v0_mem_eq_cong Cnt _ _) (by v0r) (by v0r))
    have h21 : V0ExtProof [.lt (.var z) wTerm, .eq r₁ r₂, .mem (.add (.mul r₂ wTerm) (.var z)) Cnt]
        [.mem (.add (.mul r₁ wTerm) (.var z)) Cnt] :=
      v0Cut1 (.eq (.add (.mul r₂ wTerm) (.var z)) (.add (.mul r₁ wTerm) (.var z)))
        (v0W (v0_arith_eq_congr r₁ r₂ (.add (.mul r₂ wTerm) (.var z))
          (.add (.mul r₁ wTerm) (.var z)) fun ρ L h => by
            dsimp only [NumTerm.evalLen] at h ⊢; rw [h]) (by v0r) (by v0r))
        (v0W (v0_mem_eq_cong Cnt _ _) (by v0r) (by v0r))
    exact v0IffIntro _ _ (v0W h12 (by v0r) (by v0r)) (v0W h21 (by v0r) (by v0r))

/-- Congruence for `nodeVal V u` along `.eq u v` with automatic binder freshness. -/
def v0_nodeVal_cong (V : Nat) (u v : NumTerm) :
    V0ExtProof [.eq u v, nodeVal V v] [nodeVal V u] :=
  v0_nodeVal_eq_cong V u v
    (numTermHasVar_lt _ _ (by omega))
    (numTermHasVar_lt _ _ (by omega))

/-- Congruence for `.neg (nodeVal V u)` along `.eq u v`. -/
def v0_neg_nodeVal_cong (V : Nat) (u v : NumTerm) :
    V0ExtProof [.eq u v, .neg (nodeVal V v)] [.neg (nodeVal V u)] :=
  .negR (nodeVal V u)
    (v0Cut1 (nodeVal V v)
      (v0Cut1 (.eq v u) (v0W (v0_eq_symm u v) (by v0r) (by v0r))
        (v0W (v0_nodeVal_cong V v u) (by v0r) (by v0r)))
      (v0NegBot (nodeVal V v) (by v0r) (by v0r)))

/-- Extracts the `idx`-th branch of `semNodeBody (sVal d) (sCE d) (sCnt d) u` for non-negated `u < vF`. -/
def v0_pkt_nonNeg_semNode_at (d : Nat) (u : NumTerm) (idx : Nat) (hu : cleanTerm u)
    (hu15 : numTermHasVar 15 u = false)
    (hu24 : numTermHasVar 24 u = false) (hu25 : numTermHasVar 25 u = false) :
    V0ExtProof
      [ pktValidCode d, semAtLevel d d (sVal d) (sCE d) (sCnt d)
      , .lt u (.var vF), .neg (.mem u sKindNeg) ]
      [[semVarBody (sVal d) u, semC0Body (sVal d) u, semC1Body (sVal d) u,
        semAndBody (sVal d) (sCE d) u, semOrBody (sVal d) (sCE d) u,
        semThBody (sVal d) (sCnt d) u].getD idx (.const true)] :=
  v0Cut1 (semNodeBody (sVal d) (sCE d) (sCnt d) u)
    (v0W (v0_pkt_nonNeg_semNode d u hu hu15 hu24 hu25) (by v0r) (by v0r))
    (v0W (v0_semNodeBody_at (sVal d) (sCE d) (sCnt d) u idx) (by v0r) (by v0r))

/-- Equivalence `CE(u, k) ↔ nodeVal V c` from `ceGridAx V CE`, active slot `(u, k)`, and `chId(u, k, c)`. -/
def v0_pkt_ceGrid_iff_chId (d V CE : Nat) (u k c : NumTerm)
    (hu : cleanTerm u) (hk : cleanTerm k) (hc : cleanTerm c)
    (hu42 : numTermHasVar 42 u = false) (hu43 : numTermHasVar 43 u = false)
    (hk43 : numTermHasVar 43 k = false) :
    V0ExtProof
      [ pktValidCode d, ceGridAx V CE
      , .lt u (.var vF), .lt k pktStride, .lt c (.var vF)
      , mem2D sChAct pktStride u k, mem3D sChId pktStride (.var vF) u k c ]
      [ .iff (mem2D CE pktStride u k) (nodeVal V c) ] := by
  refine v0Cut1 (.iff (mem2D CE pktStride u k)
      (.and (mem2D sChAct pktStride u k)
        (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43))))))
    (v0W (v0_ceGridAx_inst V CE u k hu42 hu43 hk43) (by v0r) (by v0r)) ?_
  refine v0IffIntro (mem2D CE pktStride u k) (nodeVal V c) ?_ ?_
  · refine v0Cut1 (.bEx 43 (.var vF)
        (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43))))
      (v0W (buildV0ExtTT (v0EnvOf [
          mem2D CE pktStride u k, mem2D sChAct pktStride u k,
          .bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43)))]) 3
        [.atom 0, .iff (.atom 0) (.and (.atom 1) (.atom 2))] [.atom 2] rfl) (by v0r) (by v0r)) ?_
    refine v0BExElimMem 43 (.var vF)
      (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43)))
      (by v0step8; try v0step8) (fun z => .and (mem3D sChId pktStride (.var vF) u k (.var z)) (nodeVal V (.var z)))
      (fun z _ => by
        have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L pktStride =
              evalSub NumTerm.var ρ L pktStride :=
          fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L pktStride (by decide)
        have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L (.var vF) =
              evalSub NumTerm.var ρ L (.var vF) :=
          fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L (.var vF) (by decide)
        have hu' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L u = evalSub NumTerm.var ρ L u :=
          fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L u hu43
        have hk' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L k = evalSub NumTerm.var ρ L k :=
          fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L k hk43
        have h43' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L (.var 43) = evalSub NumTerm.var ρ L (.var z) :=
          fun ρ L _ => by rw [evalSub_upd_self_len _ 43 (.var z) ρ L, evalSub_id]
        exact ⟨mem3D_shape' sChId hp' hF' hu' hk' h43',
          sameArithShapeEnv_nodeVal V h43' hF'⟩)
      (fun z hz => by
        have hcz : cleanTerm (.var z) := by
          have h29 : 29 < z := by
            have hlt := (Nat.max_lt.mp (Nat.max_lt.mp (Nat.max_lt.mp hz).2).2).1
            exact Nat.lt_of_le_of_lt (pktValidCode_maxVar_ge_29 d)
              (Nat.lt_of_le_of_lt (listMaxVar_mem _ (pktValidCode d) (by simp)) hlt)
          exact cleanTerm_var (Or.inr (by omega))
        refine v0AndLMem (mem3D sChId pktStride (.var vF) u k (.var z)) (nodeVal V (.var z))
          (List.mem_cons_of_mem _ List.mem_cons_self) ?_
        refine v0Cut1 (.eq (.var z) c)
          (v0W (v0_pkt_chId_uniq d u k (.var z) c hu hk hcz hc) (by v0r) (by v0r)) ?_
        refine v0Cut1 (.eq c (.var z)) (v0W (v0_eq_symm (.var z) c) (by v0r) (by v0r)) ?_
        exact v0W (v0_nodeVal_cong V c (.var z)) (by v0r) (by v0r))
  · refine v0Cut1 (.bEx 43 (.var vF)
        (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43))))
      (v0BExWit 43 (.var vF) c
        (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43)))
        (.and (mem3D sChId pktStride (.var vF) u k c) (nodeVal V c))
        (by
          have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 43 c) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
            fun ρ L _ => evalSub_updateEnv_unused 43 c NumTerm.var ρ L pktStride (by decide)
          have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 43 c) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
            fun ρ L _ => evalSub_updateEnv_unused 43 c NumTerm.var ρ L (.var vF) (by decide)
          have hu' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 43 c) ρ L u = evalSub NumTerm.var ρ L u :=
            fun ρ L _ => evalSub_updateEnv_unused 43 c NumTerm.var ρ L u hu43
          have hk' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 43 c) ρ L k = evalSub NumTerm.var ρ L k :=
            fun ρ L _ => evalSub_updateEnv_unused 43 c NumTerm.var ρ L k hk43
          have h43' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 43 c) ρ L (.var 43) = evalSub NumTerm.var ρ L c :=
            fun ρ L _ => by rw [evalSub_upd_self_len _ 43 c ρ L, evalSub_id]
          exact ⟨mem3D_shape' sChId hp' hF' hu' hk' h43',
            sameArithShapeEnv_nodeVal V h43' hF'⟩)
        (v0W (.ax (.lt c (.var vF))) (by v0r) (by v0r))
        (.andR (mem3D sChId pktStride (.var vF) u k c) (nodeVal V c)
          (v0W (.ax (mem3D sChId pktStride (.var vF) u k c)) (by v0r) (by v0r))
          (v0W (.ax (nodeVal V c)) (by v0r) (by v0r)))) ?_
    exact v0W (buildV0ExtTT (v0EnvOf [
        mem2D CE pktStride u k, mem2D sChAct pktStride u k,
        .bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43)))]) 3
      [.iff (.atom 0) (.and (.atom 1) (.atom 2)), .atom 1, .atom 2] [.atom 0] rfl) (by v0r) (by v0r)

/-! ### Section 2: Threshold Counting Contradiction & `rPktStepThBody` Semantics -/

/-- Arithmetic split in `V⁰`: `b ≤ a + 1` implies `a + 1 = b ∨ b ≤ a`. -/
private def v0_split_le_succ (a b : NumTerm) :
    V0ExtProof [.le b (.add a .one)] [.or (.eq (.add a .one) b) (.le b a)] :=
  let φ1 : SigmaB0Form := .eq (.add a .one) b
  let φ2 : SigmaB0Form := .le b a
  have hAt : V0ExtProof [.le b (.add a .one)] [φ1, φ2] :=
    .basicArith
      (fun φ hφ => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
        rcases hφ with rfl | rfl | rfl <;> rfl)
      (fun ρ L hh => by
        have h := hh _ List.mem_cons_self
        dsimp only [satArithAtom, NumTerm.evalLen] at h
        have h' := of_decide_eq_true h
        by_cases h1 : NumTerm.evalLen ρ L a + 1 = NumTerm.evalLen ρ L b
        · exact ⟨φ1, List.mem_cons_self, by
            dsimp only [φ1, satArithAtom, NumTerm.evalLen]; exact decide_eq_true h1⟩
        · exact ⟨φ2, List.mem_cons_of_mem _ List.mem_cons_self, by
            dsimp only [φ2, satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)
  v0W (.orR₂ φ1 φ2
    (v0W (.orR₁ φ1 φ2 hAt) (fun _ h => h)
      (Δ' := [φ2, .or φ1 φ2]) (fun _ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)))
    (fun _ h => h) (by v0r)

/-- When `u < vF`, `r < pktStride`, and `¬ sChAct(u, r)`, every tail slot from `r` to `pktStride`
contributes `0` to `CE` count `Cnt`. -/
def v0_pkt_ce_tail_const (d CE Cnt : Nat) (u r : NumTerm) (hu : cleanTerm u) (hr : cleanTerm r)
    (hu42 : numTermHasVar 42 u = false) (hu43 : numTermHasVar 43 u = false) :
    V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) CE, numOnesForm CE Cnt pktCELen pktWTerm
      , .lt u (.var vF), .lt r pktStride, .neg (mem2D sChAct pktStride u r) ]
      [ binEqForm (rowBV Cnt (.add (.mul u pktStride) pktStride) pktWTerm)
          (rowBV Cnt (.add (.mul u pktStride) r) pktWTerm) pktWTerm ] := by
  let a := NumTerm.mul u pktStride
  let kv := max (max a.maxVar r.maxVar) (max pktStride.maxVar (max pktCELen.maxVar pktWTerm.maxVar)) + 1
  let mkPhi (k : NumTerm) : SigmaB0Form :=
    .imp (.le r k) (.imp (.le k pktStride)
      (binEqForm (rowBV Cnt (.add a k) pktWTerm) (rowBV Cnt (.add a r) pktWTerm) pktWTerm))
  have hsh : ∀ s : NumTerm,
      SameArithShapeEnv [] (updateEnv NumTerm.var kv s) NumTerm.var (mkPhi (.var kv)) (mkPhi s) := by
    intro s
    have hkv : ∀ t : NumTerm, t.maxVar < kv →
        ∀ ρ L, evalSub (updateEnv NumTerm.var kv s) ρ L t = evalSub NumTerm.var ρ L t := by
      intro t ht ρ L
      exact evalSub_updateEnv_unused kv s NumTerm.var ρ L t (numTermHasVar_lt _ _ ht)
    have hself : ∀ ρ L, evalSub (updateEnv NumTerm.var kv s) ρ L (.var kv) = evalSub NumTerm.var ρ L s :=
      fun ρ L => by rw [evalSub_upd_self_len _ kv s ρ L, evalSub_id]
    have hb1 : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV Cnt (.add a (.var kv)) pktWTerm) (rowBV Cnt (.add a s) pktWTerm) :=
      sameBVEnv_rowBV Cnt _ _ pktWTerm pktWTerm
        (fun ρ L _ => by
          dsimp only [evalSub, NumTerm.evalLen]
          have ha := hkv a (by dsimp only [kv]; omega) ρ L
          have hs := hself ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha hs
          rw [ha, hs])
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    have hb2 : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV Cnt (.add a r) pktWTerm) (rowBV Cnt (.add a r) pktWTerm) :=
      sameBVEnv_rowBV Cnt _ _ pktWTerm pktWTerm
        (fun ρ L _ => hkv (.add a r) (by dsimp only [kv, NumTerm.maxVar]; omega) ρ L)
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    refine ⟨fun ρ L _ => by
        have hr' := hkv r (by dsimp only [kv]; omega) ρ L
        have hs' := hself ρ L
        dsimp only [evalSub, NumTerm.evalLen] at hr' hs' ⊢
        rw [hr', hs'],
      ⟨fun ρ L _ => by
        have hs' := hself ρ L
        have hp' := hkv pktStride (by dsimp only [kv]; omega) ρ L
        dsimp only [evalSub, NumTerm.evalLen] at hs' hp' ⊢
        rw [hs', hp'],
       sameArithShapeEnv_binEq2 hb1 hb2 (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)⟩⟩
  have hind : V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) CE, numOnesForm CE Cnt pktCELen pktWTerm
      , .lt u (.var vF), .lt r pktStride, .neg (mem2D sChAct pktStride u r) ]
      [ mkPhi pktStride ] := by
    refine v0IndClean kv mkPhi pktStride hsh ?_ ?_
    · refine v0ImpR (.le r .zero) _ (v0ImpR (.le .zero pktStride) _ ?_)
      refine v0Cut1 (.eq (.add a .zero) (.add a r))
        (v0W (.basicArith (Γ := [.le r .zero]) (Δ := [.eq (.add a .zero) (.add a r)])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have h := hh _ List.mem_cons_self
              dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
              exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
      exact v0W (v0_rowBV_eq_congr Cnt (.add a .zero) (.add a r) pktWTerm) (by v0r) (by v0r)
    · intro z hz
      have h43 : 43 < z := by
        have hlt := (Nat.max_lt.mp hz).2
        exact Nat.lt_of_le_of_lt (ceGridAx_maxVar_ge_43 (sVal d) CE)
          (Nat.lt_of_le_of_lt (listMaxVar_mem _ _ (by simp)) hlt)
      refine v0ImpR (.le r (.add (.var z) .one)) _ (v0ImpR (.le (.add (.var z) .one) pktStride) _ ?_)
      refine v0Cut1 (.or (.eq (.add (.var z) .one) r) (.le r (.var z)))
        (v0W (v0_split_le_succ (.var z) r) (by v0r) (by v0r)) ?_
      refine .orL (.eq (.add (.var z) .one) r) (.le r (.var z)) ?_ ?_
      · refine v0Cut1 (.eq (.add a (.add (.var z) .one)) (.add a r))
          (v0W (v0_arith_eq_congr (.add (.var z) .one) r (.add a (.add (.var z) .one)) (.add a r) fun ρ L h => by
            dsimp only [NumTerm.evalLen] at h ⊢; omega) (by v0r) (by v0r)) ?_
        exact v0W (v0_rowBV_eq_congr Cnt (.add a (.add (.var z) .one)) (.add a r) pktWTerm) (by v0r) (by v0r)
      · refine v0Cut1 (.le (.var z) pktStride)
          (v0W (.basicArith (Γ := [.le (.add (.var z) .one) pktStride]) (Δ := [.le (.var z) pktStride])
              (fun φ hφ => by
                rcases List.mem_cons.mp hφ with rfl | hφ
                · rfl
                · rcases List.mem_singleton.mp hφ with rfl; rfl)
              (fun ρ L hh => by
                refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
                have h := hh _ List.mem_cons_self
                dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
                exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
        refine v0CutImp (.le r (.var z))
          (.imp (.le (.var z) pktStride)
            (binEqForm (rowBV Cnt (.add a (.var z)) pktWTerm) (rowBV Cnt (.add a r) pktWTerm) pktWTerm))
          (by v0step8) (v0W (.ax (.le r (.var z))) (by v0r) (by v0r)) ?_
        refine v0CutImp (.le (.var z) pktStride)
          (binEqForm (rowBV Cnt (.add a (.var z)) pktWTerm) (rowBV Cnt (.add a r) pktWTerm) pktWTerm)
          (by v0step8) (v0W (.ax (.le (.var z) pktStride)) (by v0r) (by v0r)) ?_
        refine v0Cut1 (.lt (.var z) pktStride)
          (v0W (.basicArith (Γ := [.le (.add (.var z) .one) pktStride]) (Δ := [.lt (.var z) pktStride])
              (fun φ hφ => by
                rcases List.mem_cons.mp hφ with rfl | hφ
                · rfl
                · rcases List.mem_singleton.mp hφ with rfl; rfl)
              (fun ρ L hh => by
                refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
                have h := hh _ List.mem_cons_self
                dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
                exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
        refine v0Cut1 (.neg (mem2D sChAct pktStride u (.var z)))
          (v0W (v0_pkt_chAct_le_false d u r (.var z) hu hr) (by v0r) (by v0r)) ?_
        refine v0Cut1 (.neg (mem2D CE pktStride u (.var z)))
          (.negR (mem2D CE pktStride u (.var z))
            (v0Cut1 (.iff (mem2D CE pktStride u (.var z))
                (.and (mem2D sChAct pktStride u (.var z))
                  (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u (.var z) (.var 43))
                    (nodeVal (sVal d) (.var 43))))))
              (v0W (v0_ceGridAx_inst (sVal d) CE u (.var z) hu42 hu43
                (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))) (by v0r) (by v0r))
              (v0W (buildV0ExtTT (v0EnvOf [
                  mem2D CE pktStride u (.var z), mem2D sChAct pktStride u (.var z),
                  .bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u (.var z) (.var 43))
                    (nodeVal (sVal d) (.var 43)))]) 3
                [.atom 0, .iff (.atom 0) (.and (.atom 1) (.atom 2)), .neg (.atom 1)] [] rfl) (by v0r) (by v0r)))) ?_
        refine v0Cut1 (.lt (.add a (.var z)) pktCELen)
          (v0W (.basicArith (Γ := [.lt u (.var vF), .lt (.var z) pktStride])
              (Δ := [.lt (.add a (.var z)) pktCELen])
              (fun φ hφ => by
                rcases List.mem_cons.mp hφ with rfl | hφ
                · rfl
                · rcases List.mem_cons.mp hφ with rfl | hφ
                  · rfl
                  · rcases List.mem_singleton.mp hφ with rfl; rfl)
              (fun ρ L hh => by
                refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
                have h1 := hh _ List.mem_cons_self
                have h2 := hh _ (List.mem_cons_of_mem _ List.mem_cons_self)
                dsimp only [satArithAtom, a, pktCELen, pktStride, NumTerm.evalLen] at h1 h2 ⊢
                have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2
                exact decide_eq_true (by nlinarith))) (by v0r) (by v0r)) ?_
        refine v0Cut1 (.and
            (.imp (.neg (.mem (.add a (.var z)) CE))
              (binEqForm (rowBV Cnt (.add (.add a (.var z)) .one) pktWTerm)
                (rowBV Cnt (.add a (.var z)) pktWTerm) pktWTerm))
            (.imp (.mem (.add a (.var z)) CE)
              (binEqForm (rowBV Cnt (.add (.add a (.var z)) .one) pktWTerm)
                (binSumBV (rowBV Cnt (.add a (.var z)) pktWTerm) oneBV) pktWTerm)))
          (v0W (v0_numOnes_step_cases CE Cnt pktCELen pktWTerm (.add a (.var z))) (by v0r) (by v0r)) ?_
        refine v0AndL
          (.imp (.neg (.mem (.add a (.var z)) CE))
            (binEqForm (rowBV Cnt (.add (.add a (.var z)) .one) pktWTerm)
              (rowBV Cnt (.add a (.var z)) pktWTerm) pktWTerm))
          (.imp (.mem (.add a (.var z)) CE)
            (binEqForm (rowBV Cnt (.add (.add a (.var z)) .one) pktWTerm)
              (binSumBV (rowBV Cnt (.add a (.var z)) pktWTerm) oneBV) pktWTerm)) ?_
        refine v0CutImp (.neg (.mem (.add a (.var z)) CE))
          (binEqForm (rowBV Cnt (.add (.add a (.var z)) .one) pktWTerm)
            (rowBV Cnt (.add a (.var z)) pktWTerm) pktWTerm)
          List.mem_cons_self
          (v0W (.ax (.neg (mem2D CE pktStride u (.var z)))) (by v0r) (by v0r)) ?_
        refine v0Cut1 (.eq (.add a (.add (.var z) .one)) (.add (.add a (.var z)) .one))
          (v0W (.basicArith (Γ := []) (Δ := [.eq (.add a (.add (.var z) .one)) (.add (.add a (.var z)) .one)])
              (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
              (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
                dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
            (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm (rowBV Cnt (.add a (.add (.var z) .one)) pktWTerm)
            (rowBV Cnt (.add (.add a (.var z)) .one) pktWTerm) pktWTerm)
          (v0W (v0_rowBV_eq_congr Cnt (.add a (.add (.var z) .one)) (.add (.add a (.var z)) .one) pktWTerm)
            (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm (rowBV Cnt (.add a (.add (.var z) .one)) pktWTerm)
            (rowBV Cnt (.add a (.var z)) pktWTerm) pktWTerm)
          (v0W (v0_binEq_trans (rowBV Cnt (.add a (.add (.var z) .one)) pktWTerm)
            (rowBV Cnt (.add (.add a (.var z)) .one) pktWTerm)
            (rowBV Cnt (.add a (.var z)) pktWTerm) pktWTerm) (by v0r) (by v0r)) ?_
        exact v0W (v0_binEq_trans (rowBV Cnt (.add a (.add (.var z) .one)) pktWTerm)
          (rowBV Cnt (.add a (.var z)) pktWTerm)
          (rowBV Cnt (.add a r) pktWTerm) pktWTerm) (by v0r) (by v0r)
  refine v0Cut1 (mkPhi pktStride) hind ?_
  refine v0CutImp (.le r pktStride)
    (.imp (.le pktStride pktStride)
      (binEqForm (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV Cnt (.add a r) pktWTerm) pktWTerm))
    List.mem_cons_self
    (v0W (.basicArith (Γ := [.lt r pktStride]) (Δ := [.le r pktStride])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le pktStride pktStride)
    (v0W (.basicArith (Γ := []) (Δ := [.le pktStride pktStride])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (le_refl _)⟩))
      (by v0r) (by v0r)) ?_
  exact v0_imp_elim_mem (.le pktStride pktStride)
    (binEqForm (rowBV Cnt (.add a pktStride) pktWTerm) (rowBV Cnt (.add a r) pktWTerm) pktWTerm)
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

/-- Derives `¬ carryForm A oneBV wTerm` from `zeroAbove A rTerm wTerm` and `rTerm + 1 < wTerm`. -/
private def v0_noCarry_bv_oneBV_of_zeroAbove (A : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [.lt (.add rTerm .one) wTerm, zeroAbove A rTerm wTerm]
      [.neg (carryForm A oneBV wTerm)] :=
  v0Cut1 (.neg (carryForm oneBV A wTerm))
    (v0W (v0_noCarry_oneBV_of_zeroAbove A rTerm wTerm) (by v0r) (by v0r))
    (v0Cut1 ((carryForm oneBV A wTerm).iff (carryForm A oneBV wTerm))
      (v0W (v0_carry_comm oneBV A wTerm) (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [carryForm oneBV A wTerm, carryForm A oneBV wTerm]) 2
        [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0r) (by v0r)))

/-- When `u < vF`, `r < pktStride`, and `sThK(u, r)` holds, the prefix count of `CE` over
`[0, r)` plus `K(0)` is bounded above by the prefix count of `sThK` over `[0, r)` plus `C(0)`. -/
def v0_pkt_thGe_le_prefix (d CE Cnt : Nat) (u r : NumTerm) (hu : cleanTerm u) (_hr : cleanTerm r) :
    V0ExtProof
      [ pktValidCode d, numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm, .lt u (.var vF), .lt r pktStride
      , mem2D sThK pktStride u r ]
      [ binLeForm
          (binSumBV (rowBV Cnt (.add (.mul u pktStride) r) pktWTerm)
            (rowBV sCntThK (.mul u pktStride) pktWTerm))
          (binSumBV (rowBV sCntThK (.add (.mul u pktStride) r) pktWTerm)
            (rowBV Cnt (.mul u pktStride) pktWTerm)) pktWTerm ] := by
  let a := NumTerm.mul u pktStride
  let kv := max (max a.maxVar r.maxVar) (max pktStride.maxVar (max pktCELen.maxVar pktWTerm.maxVar)) + 1
  let mkPhi (k : NumTerm) : SigmaB0Form :=
    .imp (.le k r)
      (binLeForm
        (binSumBV (rowBV Cnt (.add a k) pktWTerm) (rowBV sCntThK a pktWTerm))
        (binSumBV (rowBV sCntThK (.add a k) pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
  have hsh : ∀ s : NumTerm,
      SameArithShapeEnv [] (updateEnv NumTerm.var kv s) NumTerm.var (mkPhi (.var kv)) (mkPhi s) := by
    intro s
    have hkv : ∀ t : NumTerm, t.maxVar < kv →
        ∀ ρ L, evalSub (updateEnv NumTerm.var kv s) ρ L t = evalSub NumTerm.var ρ L t :=
      fun t ht ρ L => evalSub_updateEnv_unused kv s NumTerm.var ρ L t (numTermHasVar_lt _ _ ht)
    have hself : ∀ ρ L, evalSub (updateEnv NumTerm.var kv s) ρ L (.var kv) = evalSub NumTerm.var ρ L s :=
      fun ρ L => by rw [evalSub_upd_self_len _ kv s ρ L, evalSub_id]
    have hAk : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV Cnt (.add a (.var kv)) pktWTerm) (rowBV Cnt (.add a s) pktWTerm) :=
      sameBVEnv_rowBV Cnt _ _ pktWTerm pktWTerm
        (fun ρ L _ => by
          have ha := hkv a (by dsimp only [kv]; omega) ρ L
          have hs := hself ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha hs ⊢; rw [ha, hs])
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    have hKk : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV sCntThK (.add a (.var kv)) pktWTerm) (rowBV sCntThK (.add a s) pktWTerm) :=
      sameBVEnv_rowBV sCntThK _ _ pktWTerm pktWTerm
        (fun ρ L _ => by
          have ha := hkv a (by dsimp only [kv]; omega) ρ L
          have hs := hself ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha hs ⊢; rw [ha, hs])
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    have hC0 : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV Cnt a pktWTerm) (rowBV Cnt a pktWTerm) :=
      sameBVEnv_rowBV Cnt _ _ pktWTerm pktWTerm
        (fun ρ L _ => hkv a (by dsimp only [kv]; omega) ρ L)
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    have hK0 : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV sCntThK a pktWTerm) (rowBV sCntThK a pktWTerm) :=
      sameBVEnv_rowBV sCntThK _ _ pktWTerm pktWTerm
        (fun ρ L _ => hkv a (by dsimp only [kv]; omega) ρ L)
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    refine ⟨fun ρ L _ => by
        have hs' := hself ρ L
        have hr' := hkv r (by dsimp only [kv]; omega) ρ L
        dsimp only [evalSub, NumTerm.evalLen] at hs' hr' ⊢; rw [hs', hr'],
      sameArithShapeEnv_binLe2 (sameBVEnv_binSumBV hAk hK0) (sameBVEnv_binSumBV hKk hC0)
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)⟩
  have hind : V0ExtProof
      [ pktValidCode d, numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm, .lt u (.var vF), .lt r pktStride
      , mem2D sThK pktStride u r ]
      [ mkPhi r ] := by
    refine v0IndClean kv mkPhi r hsh ?_ ?_
    · refine v0ImpR (.le .zero r) _ ?_
      refine v0Cut1 (.eq (.add a .zero) a)
        (v0W (.basicArith (Γ := []) (Δ := [.eq (.add a .zero) a])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm (rowBV Cnt (.add a .zero) pktWTerm) (rowBV Cnt a pktWTerm) pktWTerm)
        (v0W (v0_rowBV_eq_congr Cnt (.add a .zero) a pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm (rowBV sCntThK (.add a .zero) pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm)
        (v0W (v0_rowBV_eq_congr sCntThK (.add a .zero) a pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm (binSumBV (rowBV Cnt (.add a .zero) pktWTerm) (rowBV sCntThK a pktWTerm))
          (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
        (v0Cut1 (binEqForm (rowBV sCntThK a pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm)
          (v0W (v0_binEq_refl _ pktWTerm) (by v0r) (by v0r))
          (v0W (v0_binEq_binSum_congr (rowBV Cnt (.add a .zero) pktWTerm) (rowBV Cnt a pktWTerm)
            (rowBV sCntThK a pktWTerm) (rowBV sCntThK a pktWTerm) pktWTerm) (by v0r) (by v0r))) ?_
      refine v0Cut1 (binEqForm (binSumBV (rowBV sCntThK (.add a .zero) pktWTerm) (rowBV Cnt a pktWTerm))
          (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
        (v0Cut1 (binEqForm (rowBV Cnt a pktWTerm) (rowBV Cnt a pktWTerm) pktWTerm)
          (v0W (v0_binEq_refl _ pktWTerm) (by v0r) (by v0r))
          (v0W (v0_binEq_binSum_congr (rowBV sCntThK (.add a .zero) pktWTerm) (rowBV sCntThK a pktWTerm)
            (rowBV Cnt a pktWTerm) (rowBV Cnt a pktWTerm) pktWTerm) (by v0r) (by v0r))) ?_
      refine v0Cut1 (binEqForm (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
          (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
        (v0W (v0_binSum_comm _ _ pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binLeForm (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
          (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
        (v0W (v0_binLe_refl (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (binLeForm (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
          (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
        (v0W (v0_binLe_congr_right
          (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
          (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
          (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binLeForm (binSumBV (rowBV Cnt (.add a .zero) pktWTerm) (rowBV sCntThK a pktWTerm))
          (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
        (v0Cut1 (binEqForm (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
            (binSumBV (rowBV Cnt (.add a .zero) pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm)
          (v0W (v0_binEq_symm
            (binSumBV (rowBV Cnt (.add a .zero) pktWTerm) (rowBV sCntThK a pktWTerm))
            (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm)) pktWTerm) (by v0r) (by v0r))
          (v0W (v0_binLe_congr_left
            (binSumBV (rowBV Cnt a pktWTerm) (rowBV sCntThK a pktWTerm))
            (binSumBV (rowBV Cnt (.add a .zero) pktWTerm) (rowBV sCntThK a pktWTerm))
            (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm) (by v0r) (by v0r))) ?_
      refine v0Cut1 (binEqForm (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm))
          (binSumBV (rowBV sCntThK (.add a .zero) pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
        (v0W (v0_binEq_symm
          (binSumBV (rowBV sCntThK (.add a .zero) pktWTerm) (rowBV Cnt a pktWTerm))
          (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm) (by v0r) (by v0r)) ?_
      exact v0W (v0_binLe_congr_right
        (binSumBV (rowBV Cnt (.add a .zero) pktWTerm) (rowBV sCntThK a pktWTerm))
        (binSumBV (rowBV sCntThK a pktWTerm) (rowBV Cnt a pktWTerm))
        (binSumBV (rowBV sCntThK (.add a .zero) pktWTerm) (rowBV Cnt a pktWTerm)) pktWTerm)
        (by v0r) (by v0r)
    · intro z hz
      let cZ1 := rowBV Cnt (.add a (.add (.var z) .one)) pktWTerm
      let cZ1' := rowBV Cnt (.add (.add a (.var z)) .one) pktWTerm
      let cZ := rowBV Cnt (.add a (.var z)) pktWTerm
      let c0 := rowBV Cnt a pktWTerm
      let kZ1 := rowBV sCntThK (.add a (.add (.var z) .one)) pktWTerm
      let kZ1' := rowBV sCntThK (.add (.add a (.var z)) .one) pktWTerm
      let kZ := rowBV sCntThK (.add a (.var z)) pktWTerm
      let k0 := rowBV sCntThK a pktWTerm
      refine v0ImpR (.le (.add (.var z) .one) r) _ ?_
      refine v0Cut1 (.le (.var z) r)
        (v0W (.basicArith (Γ := [.le (.add (.var z) .one) r]) (Δ := [.le (.var z) r])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have h := hh _ List.mem_cons_self
              dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
              exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
      refine v0CutImp (.le (.var z) r)
        (binLeForm (binSumBV cZ k0) (binSumBV kZ c0) pktWTerm)
        (by v0step8) (v0W (.ax (.le (.var z) r)) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.lt (.add a (.var z)) pktCELen)
        (v0W (.basicArith (Γ := [.le (.add (.var z) .one) r, .lt r pktStride, .lt u (.var vF)])
            (Δ := [.lt (.add a (.var z)) pktCELen])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_cons.mp hφ with rfl | hφ
                · rfl
                · rcases List.mem_cons.mp hφ with rfl | hφ
                  · rfl
                  · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have h1 := hh _ List.mem_cons_self
              have h2 := hh _ (List.mem_cons_of_mem _ List.mem_cons_self)
              have h3 := hh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              dsimp only [satArithAtom, a, pktCELen, pktStride, NumTerm.evalLen] at h1 h2 h3 ⊢
              have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2; have h3' := of_decide_eq_true h3
              exact decide_eq_true (by nlinarith))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.le a pktCELen)
        (v0W (.basicArith (Γ := [.lt u (.var vF)]) (Δ := [.le a pktCELen])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have h := hh _ List.mem_cons_self
              dsimp only [satArithAtom, a, pktCELen, NumTerm.evalLen] at h ⊢
              exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.le (.add a (.var z)) pktCELen)
        (v0W (.basicArith (Γ := [.lt (.add a (.var z)) pktCELen]) (Δ := [.le (.add a (.var z)) pktCELen])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have h := hh _ List.mem_cons_self
              dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
              exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.lt (.add pktCELen .one) pktWTerm)
        (v0W (.basicArith (Γ := []) (Δ := [.lt (.add pktCELen .one) pktWTerm])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.le (.add (.add pktCELen .one) .one) pktWTerm)
        (v0W (.basicArith (Γ := []) (Δ := [.le (.add (.add pktCELen .one) .one) pktWTerm])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (mem2D sThK pktStride u (.var z))
        (v0W (v0_pkt_thK_le_true d u (.var z) r hu) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.eq (.add a (.add (.var z) .one)) (.add (.add a (.var z)) .one))
        (v0W (.basicArith (Γ := []) (Δ := [.eq (.add a (.add (.var z) .one)) (.add (.add a (.var z)) .one)])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm kZ1 (binSumBV kZ oneBV) pktWTerm)
        (v0Cut1 (.and
            (.imp (.neg (.mem (.add a (.var z)) sThK)) (binEqForm kZ1' kZ pktWTerm))
            (.imp (.mem (.add a (.var z)) sThK) (binEqForm kZ1' (binSumBV kZ oneBV) pktWTerm)))
          (v0W (v0_numOnes_step_cases sThK sCntThK pktCELen pktWTerm (.add a (.var z))) (by v0r) (by v0r))
          (v0AndL (.imp (.neg (.mem (.add a (.var z)) sThK)) (binEqForm kZ1' kZ pktWTerm))
            (.imp (.mem (.add a (.var z)) sThK) (binEqForm kZ1' (binSumBV kZ oneBV) pktWTerm))
            (v0CutImp (.mem (.add a (.var z)) sThK) (binEqForm kZ1' (binSumBV kZ oneBV) pktWTerm)
              (List.mem_cons_of_mem _ List.mem_cons_self)
              (v0W (.ax (mem2D sThK pktStride u (.var z))) (by v0r) (by v0r))
              (v0Cut1 (binEqForm kZ1 kZ1' pktWTerm)
                (v0W (v0_rowBV_eq_congr sCntThK _ _ pktWTerm) (by v0r) (by v0r))
                (v0W (v0_binEq_trans kZ1 kZ1' (binSumBV kZ oneBV) pktWTerm) (by v0r) (by v0r)))))) ?_
      refine v0Cut1 (zeroAbove cZ (.add a (.var z)) pktWTerm)
        (v0W (v0_numOnes_zeroAbove CE Cnt pktCELen pktWTerm (.add a (.var z))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (zeroAbove cZ pktCELen pktWTerm)
        (v0W (v0_zeroAbove_mono cZ (.add a (.var z)) pktCELen pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (zeroAbove k0 a pktWTerm)
        (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm a) (by v0r) (by v0r)) ?_
      refine v0Cut1 (zeroAbove k0 pktCELen pktWTerm)
        (v0W (v0_zeroAbove_mono k0 a pktCELen pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (zeroAbove kZ (.add a (.var z)) pktWTerm)
        (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm (.add a (.var z))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (zeroAbove kZ pktCELen pktWTerm)
        (v0W (v0_zeroAbove_mono kZ (.add a (.var z)) pktCELen pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (zeroAbove c0 a pktWTerm)
        (v0W (v0_numOnes_zeroAbove CE Cnt pktCELen pktWTerm a) (by v0r) (by v0r)) ?_
      refine v0Cut1 (zeroAbove c0 pktCELen pktWTerm)
        (v0W (v0_zeroAbove_mono c0 a pktCELen pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binLeForm cZ1 (binSumBV cZ oneBV) pktWTerm)
        (v0Cut1 (.and
            (.imp (.neg (.mem (.add a (.var z)) CE)) (binEqForm cZ1' cZ pktWTerm))
            (.imp (.mem (.add a (.var z)) CE) (binEqForm cZ1' (binSumBV cZ oneBV) pktWTerm)))
          (v0W (v0_numOnes_step_cases CE Cnt pktCELen pktWTerm (.add a (.var z))) (by v0r) (by v0r))
          (v0AndL (.imp (.neg (.mem (.add a (.var z)) CE)) (binEqForm cZ1' cZ pktWTerm))
            (.imp (.mem (.add a (.var z)) CE) (binEqForm cZ1' (binSumBV cZ oneBV) pktWTerm))
            (v0Cut1 (.or (binEqForm cZ1' cZ pktWTerm) (binEqForm cZ1' (binSumBV cZ oneBV) pktWTerm))
              (v0W (buildV0ExtTT (v0EnvOf [
                  .mem (.add a (.var z)) CE,
                  binEqForm cZ1' cZ pktWTerm,
                  binEqForm cZ1' (binSumBV cZ oneBV) pktWTerm]) 3
                [.imp (.neg (.atom 0)) (.atom 1), .imp (.atom 0) (.atom 2)]
                [.or (.atom 1) (.atom 2)] rfl) (by v0r) (by v0r))
              (.orL (binEqForm cZ1' cZ pktWTerm) (binEqForm cZ1' (binSumBV cZ oneBV) pktWTerm)
                (v0Cut1 (.lt (.add (.add a (.var z)) .one) pktWTerm)
                  (v0W (.basicArith (Γ := [.lt (.add a (.var z)) pktCELen])
                      (Δ := [.lt (.add (.add a (.var z)) .one) pktWTerm])
                      (fun φ hφ => by
                        rcases List.mem_cons.mp hφ with rfl | hφ
                        · rfl
                        · rcases List.mem_singleton.mp hφ with rfl; rfl)
                      (fun ρ L hh => by
                        refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
                        have h := hh _ List.mem_cons_self
                        dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen] at h ⊢
                        exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r))
                  (v0Cut1 (.neg (carryForm oneBV cZ pktWTerm))
                    (v0W (v0_noCarry_oneBV_of_zeroAbove cZ (.add a (.var z)) pktWTerm) (by v0r) (by v0r))
                    (v0Cut1 (binLeForm cZ (binSumBV cZ oneBV) pktWTerm)
                      (v0W (v0_binLe_self_add_one cZ pktWTerm) (by v0r) (by v0r))
                      (v0Cut1 (binEqForm cZ1 cZ1' pktWTerm)
                        (v0W (v0_rowBV_eq_congr Cnt _ _ pktWTerm) (by v0r) (by v0r))
                        (v0Cut1 (binEqForm cZ cZ1 pktWTerm)
                          (v0Cut1 (binEqForm cZ1 cZ pktWTerm)
                            (v0W (v0_binEq_trans cZ1 cZ1' cZ pktWTerm) (by v0r) (by v0r))
                            (v0W (v0_binEq_symm cZ1 cZ pktWTerm) (by v0r) (by v0r)))
                          (v0W (v0_binLe_congr_left cZ cZ1 (binSumBV cZ oneBV) pktWTerm) (by v0r) (by v0r)))))))
                (v0Cut1 (binLeForm (binSumBV cZ oneBV) (binSumBV cZ oneBV) pktWTerm)
                  (v0W (v0_binLe_refl (binSumBV cZ oneBV) pktWTerm) (by v0r) (by v0r))
                  (v0Cut1 (binEqForm cZ1 cZ1' pktWTerm)
                    (v0W (v0_rowBV_eq_congr Cnt _ _ pktWTerm) (by v0r) (by v0r))
                    (v0Cut1 (binEqForm (binSumBV cZ oneBV) cZ1 pktWTerm)
                      (v0Cut1 (binEqForm cZ1 (binSumBV cZ oneBV) pktWTerm)
                        (v0W (v0_binEq_trans cZ1 cZ1' (binSumBV cZ oneBV) pktWTerm) (by v0r) (by v0r))
                        (v0W (v0_binEq_symm cZ1 (binSumBV cZ oneBV) pktWTerm) (by v0r) (by v0r)))
                      (v0W (v0_binLe_congr_left (binSumBV cZ oneBV) cZ1 (binSumBV cZ oneBV) pktWTerm)
                        (by v0r) (by v0r))))))))) ?_
      refine v0Cut1 (zeroAbove (binSumBV cZ oneBV) (.add pktCELen .one) pktWTerm)
        (v0W (v0_zeroAbove_add_one cZ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (zeroAbove k0 (.add pktCELen .one) pktWTerm)
        (v0Cut1 (.le pktCELen (.add pktCELen .one))
          (v0W (.basicArith (Γ := []) (Δ := [.le pktCELen (.add pktCELen .one)])
              (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
              (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
                dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
            (by v0r) (by v0r))
          (v0W (v0_zeroAbove_mono k0 pktCELen (.add pktCELen .one) pktWTerm) (by v0r) (by v0r))) ?_
      refine v0Cut1 (.le pktWTerm pktWTerm)
        (v0W (.basicArith (Γ := []) (Δ := [.le pktWTerm pktWTerm])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (le_refl _)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.neg (carryForm (binSumBV cZ oneBV) k0 pktWTerm))
        (v0W (v0_noCarry_of_zeroAbove (binSumBV cZ oneBV) k0 (.add pktCELen .one) pktWTerm pktWTerm)
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.and (.neg (carryForm cZ1 k0 pktWTerm))
          (binLeForm (binSumBV cZ1 k0) (binSumBV (binSumBV cZ oneBV) k0) pktWTerm))
        (v0W (v0_binLe_add_mono cZ1 (binSumBV cZ oneBV) k0 pktWTerm) (by v0r) (by v0r)) ?_
      refine v0AndL (.neg (carryForm cZ1 k0 pktWTerm))
        (binLeForm (binSumBV cZ1 k0) (binSumBV (binSumBV cZ oneBV) k0) pktWTerm) ?_
      refine v0Cut1 (zeroAbove (binSumBV kZ c0) (.add pktCELen .one) pktWTerm)
        (v0W (v0_zeroAbove_binSum kZ c0 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.lt (.add (.add pktCELen .one) .one) pktWTerm)
        (v0W (.basicArith (Γ := []) (Δ := [.lt (.add (.add pktCELen .one) .one) pktWTerm])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.neg (carryForm (binSumBV kZ c0) oneBV pktWTerm))
        (v0W (v0_noCarry_bv_oneBV_of_zeroAbove (binSumBV kZ c0) (.add pktCELen .one) pktWTerm)
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.and (.neg (carryForm (binSumBV cZ k0) oneBV pktWTerm))
          (binLeForm (binSumBV (binSumBV cZ k0) oneBV) (binSumBV (binSumBV kZ c0) oneBV) pktWTerm))
        (v0W (v0_binLe_add_mono (binSumBV cZ k0) (binSumBV kZ c0) oneBV pktWTerm) (by v0r) (by v0r)) ?_
      refine v0AndL (.neg (carryForm (binSumBV cZ k0) oneBV pktWTerm))
        (binLeForm (binSumBV (binSumBV cZ k0) oneBV) (binSumBV (binSumBV kZ c0) oneBV) pktWTerm) ?_
      refine v0Cut1 (binEqForm (binSumBV (binSumBV cZ oneBV) k0) (binSumBV (binSumBV cZ k0) oneBV) pktWTerm)
        (v0W (v0_binSum_swap23 cZ oneBV k0 pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binLeForm (binSumBV cZ1 k0) (binSumBV (binSumBV cZ k0) oneBV) pktWTerm)
        (v0W (v0_binLe_congr_right (binSumBV cZ1 k0) _ _ pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binLeForm (binSumBV cZ1 k0) (binSumBV (binSumBV kZ c0) oneBV) pktWTerm)
        (v0W (v0_binLe_trans (binSumBV cZ1 k0) (binSumBV (binSumBV cZ k0) oneBV)
          (binSumBV (binSumBV kZ c0) oneBV) pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm (binSumBV (binSumBV kZ c0) oneBV) (binSumBV (binSumBV kZ oneBV) c0) pktWTerm)
        (v0W (v0_binSum_swap23 kZ c0 oneBV pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm (binSumBV (binSumBV kZ oneBV) c0) (binSumBV kZ1 c0) pktWTerm)
        (v0Cut1 (binEqForm (binSumBV kZ oneBV) kZ1 pktWTerm)
          (v0W (v0_binEq_symm kZ1 (binSumBV kZ oneBV) pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm c0 c0 pktWTerm)
            (v0W (v0_binEq_refl c0 pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_binSum_congr (binSumBV kZ oneBV) kZ1 c0 c0 pktWTerm) (by v0r) (by v0r)))) ?_
      refine v0Cut1 (binEqForm (binSumBV (binSumBV kZ c0) oneBV) (binSumBV kZ1 c0) pktWTerm)
        (v0W (v0_binEq_trans (binSumBV (binSumBV kZ c0) oneBV)
          (binSumBV (binSumBV kZ oneBV) c0) (binSumBV kZ1 c0) pktWTerm) (by v0r) (by v0r)) ?_
      exact v0W (v0_binLe_congr_right (binSumBV cZ1 k0) _ _ pktWTerm) (by v0r) (by v0r)
  refine v0Cut1 (mkPhi r) hind ?_
  refine v0Cut1 (.le r r)
    (v0W (.basicArith (Γ := []) (Δ := [.le r r])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (le_refl _)⟩))
      (by v0r) (by v0r)) ?_
  exact v0_imp_elim_mem (.le r r) _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

/-- Core threshold counting contradiction: if `r < pktStride`, `¬ sChAct(u, r)`, `sThK(u, r)`,
and `thGe Cnt u` all hold, then `[]` is derivable in `VTC⁰`. -/
def v0_pkt_thGe_of_neg_chAct_thK (d CE Cnt : Nat) (u r : NumTerm) (hu : cleanTerm u)
    (hr : cleanTerm r) (hu42 : numTermHasVar 42 u = false) (hu43 : numTermHasVar 43 u = false) :
    V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) CE
      , numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm CE Cnt pktCELen pktWTerm
      , .lt u (.var vF), .lt r pktStride
      , .neg (mem2D sChAct pktStride u r), mem2D sThK pktStride u r, thGe Cnt u ]
      [] := by
  let a := NumTerm.mul u pktStride
  let cEnd := rowBV Cnt (.add a pktStride) pktWTerm
  let cR := rowBV Cnt (.add a r) pktWTerm
  let c0 := rowBV Cnt a pktWTerm
  let kEnd := rowBV sCntThK (.add a pktStride) pktWTerm
  let kR1 := rowBV sCntThK (.add (.add a r) .one) pktWTerm
  let kR := rowBV sCntThK (.add a r) pktWTerm
  let k0 := rowBV sCntThK a pktWTerm
  refine v0Cut1 (binEqForm cEnd cR pktWTerm)
    (v0W (v0_pkt_ce_tail_const d CE Cnt u r hu hr hu42 hu43) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV cR k0) (binSumBV kR c0) pktWTerm)
    (v0W (v0_pkt_thGe_le_prefix d CE Cnt u r hu hr) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.add a r) pktCELen)
    (v0W (.basicArith (Γ := [.lt u (.var vF), .lt r pktStride]) (Δ := [.lt (.add a r) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_cons.mp hφ with rfl | hφ
            · rfl
            · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h1 := hh _ List.mem_cons_self
          have h2 := hh _ (List.mem_cons_of_mem _ List.mem_cons_self)
          dsimp only [satArithAtom, a, pktCELen, pktStride, NumTerm.evalLen] at h1 h2 ⊢
          have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2
          exact decide_eq_true (by nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add (.add a r) .one) (.add a pktStride))
    (v0W (.basicArith (Γ := [.lt r pktStride]) (Δ := [.le (.add (.add a r) .one) (.add a pktStride)])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a pktStride) pktCELen)
    (v0W (.basicArith (Γ := [.lt u (.var vF)]) (Δ := [.le (.add a pktStride) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a, pktCELen, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.add pktCELen .one) pktWTerm)
    (v0W (.basicArith (Γ := []) (Δ := [.lt (.add pktCELen .one) pktWTerm])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm kR1 (binSumBV kR oneBV) pktWTerm)
    (v0Cut1 (.and
        (.imp (.neg (.mem (.add a r) sThK)) (binEqForm kR1 kR pktWTerm))
        (.imp (.mem (.add a r) sThK) (binEqForm kR1 (binSumBV kR oneBV) pktWTerm)))
      (v0W (v0_numOnes_step_cases sThK sCntThK pktCELen pktWTerm (.add a r)) (by v0r) (by v0r))
      (v0AndL (.imp (.neg (.mem (.add a r) sThK)) (binEqForm kR1 kR pktWTerm))
        (.imp (.mem (.add a r) sThK) (binEqForm kR1 (binSumBV kR oneBV) pktWTerm))
        (v0_imp_elim_mem (.mem (.add a r) sThK) (binEqForm kR1 (binSumBV kR oneBV) pktWTerm)
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (by dsimp only [a]; simp only [mem2D, List.mem_cons, true_or, or_true])))) ?_
  refine v0Cut1 (binLeForm kR1 kEnd pktWTerm)
    (v0W (v0_numOnes_mono sThK sCntThK pktCELen pktWTerm (.add (.add a r) .one) (.add a pktStride))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV kR oneBV) kEnd pktWTerm)
    (v0W (v0_binLe_congr_left kR1 (binSumBV kR oneBV) kEnd pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a r) pktCELen)
    (v0W (.basicArith (Γ := [.lt (.add a r) pktCELen]) (Δ := [.le (.add a r) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le a pktCELen)
    (v0W (.basicArith (Γ := [.lt u (.var vF)]) (Δ := [.le a pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a, pktCELen, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm kEnd c0 pktWTerm))
    (v0W (v0_noCarry_row2 sThK sCntThK CE Cnt (.add a pktStride) a) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.and (.neg (carryForm (binSumBV kR oneBV) c0 pktWTerm))
      (binLeForm (binSumBV (binSumBV kR oneBV) c0) (binSumBV kEnd c0) pktWTerm))
    (v0W (v0_binLe_add_mono (binSumBV kR oneBV) kEnd c0 pktWTerm) (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm (binSumBV kR oneBV) c0 pktWTerm))
    (binLeForm (binSumBV (binSumBV kR oneBV) c0) (binSumBV kEnd c0) pktWTerm) ?_
  refine v0Cut1 (binLeForm (binSumBV kEnd c0) (binSumBV cEnd k0) pktWTerm)
    (v0W (show V0ExtProof [thGe Cnt u] [binLeForm (binSumBV kEnd c0) (binSumBV cEnd k0) pktWTerm] from
      .ax (thGe Cnt u)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV cEnd k0) (binSumBV cR k0) pktWTerm)
    (v0Cut1 (binEqForm k0 k0 pktWTerm)
      (v0W (v0_binEq_refl k0 pktWTerm) (by v0r) (by v0r))
      (v0W (v0_binEq_binSum_congr cEnd cR k0 k0 pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binLeForm (binSumBV kEnd c0) (binSumBV cR k0) pktWTerm)
    (v0W (v0_binLe_congr_right (binSumBV kEnd c0) (binSumBV cEnd k0) (binSumBV cR k0) pktWTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove cR (.add a r) pktWTerm)
    (v0W (v0_numOnes_zeroAbove CE Cnt pktCELen pktWTerm (.add a r)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove cR pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono cR (.add a r) pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove k0 a pktWTerm)
    (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm a) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove k0 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono k0 a pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove kR (.add a r) pktWTerm)
    (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm (.add a r)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove kR pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono kR (.add a r) pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove c0 a pktWTerm)
    (v0W (v0_numOnes_zeroAbove CE Cnt pktCELen pktWTerm a) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove c0 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono c0 a pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (binSumBV kR c0) (.add pktCELen .one) pktWTerm)
    (v0W (v0_zeroAbove_binSum kR c0 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (.basicArith (Γ := []) (Δ := [.lt (.add (.add pktCELen .one) .one) pktWTerm])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV kR c0) oneBV pktWTerm))
    (v0W (v0_noCarry_bv_oneBV_of_zeroAbove (binSumBV kR c0) (.add pktCELen .one) pktWTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.and (.neg (carryForm (binSumBV cR k0) oneBV pktWTerm))
      (binLeForm (binSumBV (binSumBV cR k0) oneBV) (binSumBV (binSumBV kR c0) oneBV) pktWTerm))
    (v0W (v0_binLe_add_mono (binSumBV cR k0) (binSumBV kR c0) oneBV pktWTerm) (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm (binSumBV cR k0) oneBV pktWTerm))
    (binLeForm (binSumBV (binSumBV cR k0) oneBV) (binSumBV (binSumBV kR c0) oneBV) pktWTerm) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV kR c0) oneBV) (binSumBV (binSumBV kR oneBV) c0) pktWTerm)
    (v0W (v0_binSum_swap23 kR c0 oneBV pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV cR k0) oneBV) (binSumBV (binSumBV kR oneBV) c0) pktWTerm)
    (v0W (v0_binLe_congr_right (binSumBV (binSumBV cR k0) oneBV) _ _ pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV cR k0) oneBV) (binSumBV kEnd c0) pktWTerm)
    (v0W (v0_binLe_trans (binSumBV (binSumBV cR k0) oneBV) (binSumBV (binSumBV kR oneBV) c0)
      (binSumBV kEnd c0) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binLeForm (binSumBV (binSumBV cR k0) oneBV) (binSumBV cR k0) pktWTerm)
    (v0W (v0_binLe_trans (binSumBV (binSumBV cR k0) oneBV) (binSumBV kEnd c0)
      (binSumBV cR k0) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt .zero pktWTerm)
    (v0W (.basicArith (Γ := []) (Δ := [.lt .zero pktWTerm])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  exact v0W (v0_binLe_succ_self_contra (binSumBV cR k0) pktWTerm) (by v0r) (by v0r)

/-- Congruence along shifted slices: if `X(w1, j + 1) ↔ X(w2, j)` for all `j < vSm1` and
`¬ X(w2, vSm1)`, then `U(a1 + pktStride) + U(a2) = U(a2 + pktStride) + U(a1 + 1)`. -/
def v0_pkt_slice_shift_diff (X U vj : Nat) (w1 w2 : NumTerm) (_hw1 : cleanTerm w1) (_hw2 : cleanTerm w2)
    (hvj1 : numTermHasVar vj w1 = false) (hvj2 : numTermHasVar vj w2 = false) (hvjS : vj ≠ vSm1) :
    V0ExtProof
      [ numOnesForm X U pktCELen pktWTerm
      , .lt w1 (.var vF), .lt w2 (.var vF)
      , .bAll vj (.var vSm1)
          (.iff (mem2D X pktStride w1 (.add (.var vj) .one)) (mem2D X pktStride w2 (.var vj)))
      , .neg (mem2D X pktStride w2 (.var vSm1)) ]
      [ binEqForm
          (binSumBV (rowBV U (.add (.mul w1 pktStride) pktStride) pktWTerm)
            (rowBV U (.mul w2 pktStride) pktWTerm))
          (binSumBV (rowBV U (.add (.mul w2 pktStride) pktStride) pktWTerm)
            (rowBV U (.add (.mul w1 pktStride) .one) pktWTerm))
          pktWTerm ] := by
  let a1 := NumTerm.mul w1 pktStride
  let a2 := NumTerm.mul w2 pktStride
  let kv := max (max a1.maxVar a2.maxVar) (max vj (max pktStride.maxVar (max pktCELen.maxVar pktWTerm.maxVar))) + 1
  let mkPhi (k : NumTerm) : SigmaB0Form :=
    .imp (.le k (.var vSm1))
      (binEqForm
        (binSumBV (rowBV U (.add a1 (.add k .one)) pktWTerm) (rowBV U a2 pktWTerm))
        (binSumBV (rowBV U (.add a2 k) pktWTerm) (rowBV U (.add a1 .one) pktWTerm))
        pktWTerm)
  have hsh : ∀ s : NumTerm,
      SameArithShapeEnv [] (updateEnv NumTerm.var kv s) NumTerm.var (mkPhi (.var kv)) (mkPhi s) := by
    intro s
    have hkv : ∀ t : NumTerm, t.maxVar < kv →
        ∀ ρ L, evalSub (updateEnv NumTerm.var kv s) ρ L t = evalSub NumTerm.var ρ L t :=
      fun t ht ρ L => evalSub_updateEnv_unused kv s NumTerm.var ρ L t (numTermHasVar_lt _ _ ht)
    have hself : ∀ ρ L, evalSub (updateEnv NumTerm.var kv s) ρ L (.var kv) = evalSub NumTerm.var ρ L s :=
      fun ρ L => by rw [evalSub_upd_self_len _ kv s ρ L, evalSub_id]
    have hb1 : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV U (.add a1 (.add (.var kv) .one)) pktWTerm)
        (rowBV U (.add a1 (.add s .one)) pktWTerm) :=
      sameBVEnv_rowBV U _ _ pktWTerm pktWTerm
        (fun ρ L _ => by
          have ha := hkv a1 (by dsimp only [kv]; omega) ρ L
          have hs := hself ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha hs ⊢; rw [ha, hs])
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    have hb2 : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV U a2 pktWTerm) (rowBV U a2 pktWTerm) :=
      sameBVEnv_rowBV U _ _ pktWTerm pktWTerm
        (fun ρ L _ => hkv a2 (by dsimp only [kv]; omega) ρ L)
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    have hb3 : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV U (.add a2 (.var kv)) pktWTerm) (rowBV U (.add a2 s) pktWTerm) :=
      sameBVEnv_rowBV U _ _ pktWTerm pktWTerm
        (fun ρ L _ => by
          have ha := hkv a2 (by dsimp only [kv]; omega) ρ L
          have hs := hself ρ L
          dsimp only [evalSub, NumTerm.evalLen] at ha hs ⊢; rw [ha, hs])
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    have hb4 : SameBVEnv [] (updateEnv NumTerm.var kv s) NumTerm.var
        (rowBV U (.add a1 .one) pktWTerm) (rowBV U (.add a1 .one) pktWTerm) :=
      sameBVEnv_rowBV U _ _ pktWTerm pktWTerm
        (fun ρ L _ => hkv (.add a1 .one) (by dsimp only [kv, NumTerm.maxVar]; omega) ρ L)
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)
    refine ⟨fun ρ L _ => by
        have hs' := hself ρ L
        have hsm' := hkv (.var vSm1) (by dsimp only [kv, NumTerm.maxVar, vSm1]; omega) ρ L
        dsimp only [evalSub, NumTerm.evalLen] at hs' hsm' ⊢; rw [hs', hsm'],
      sameArithShapeEnv_binEq2 (sameBVEnv_binSumBV hb1 hb2) (sameBVEnv_binSumBV hb3 hb4)
        (fun ρ L _ => hkv pktWTerm (by dsimp only [kv]; omega) ρ L)⟩
  have hind : V0ExtProof
      [ numOnesForm X U pktCELen pktWTerm
      , .lt w1 (.var vF), .lt w2 (.var vF)
      , .bAll vj (.var vSm1)
          (.iff (mem2D X pktStride w1 (.add (.var vj) .one)) (mem2D X pktStride w2 (.var vj)))
      , .neg (mem2D X pktStride w2 (.var vSm1)) ]
      [ mkPhi (.var vSm1) ] := by
    refine v0IndClean kv mkPhi (.var vSm1) hsh ?_ ?_
    · refine v0ImpR (.le .zero (.var vSm1)) _ ?_
      refine v0Cut1 (.eq (.add a1 (.add .zero .one)) (.add a1 .one))
        (v0W (.basicArith (Γ := []) (Δ := [.eq (.add a1 (.add .zero .one)) (.add a1 .one)])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.eq (.add a2 .zero) a2)
        (v0W (.basicArith (Γ := []) (Δ := [.eq (.add a2 .zero) a2])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm (rowBV U (.add a1 (.add .zero .one)) pktWTerm)
          (rowBV U (.add a1 .one) pktWTerm) pktWTerm)
        (v0W (v0_rowBV_eq_congr U (.add a1 (.add .zero .one)) (.add a1 .one) pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm (rowBV U (.add a2 .zero) pktWTerm) (rowBV U a2 pktWTerm) pktWTerm)
        (v0W (v0_rowBV_eq_congr U (.add a2 .zero) a2 pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm
          (binSumBV (rowBV U (.add a1 (.add .zero .one)) pktWTerm) (rowBV U a2 pktWTerm))
          (binSumBV (rowBV U (.add a1 .one) pktWTerm) (rowBV U a2 pktWTerm)) pktWTerm)
        (v0Cut1 (binEqForm (rowBV U a2 pktWTerm) (rowBV U a2 pktWTerm) pktWTerm)
          (v0W (v0_binEq_refl _ pktWTerm) (by v0r) (by v0r))
          (v0W (v0_binEq_binSum_congr (rowBV U (.add a1 (.add .zero .one)) pktWTerm)
            (rowBV U (.add a1 .one) pktWTerm) (rowBV U a2 pktWTerm) (rowBV U a2 pktWTerm) pktWTerm)
            (by v0r) (by v0r))) ?_
      refine v0Cut1 (binEqForm
          (binSumBV (rowBV U (.add a1 .one) pktWTerm) (rowBV U a2 pktWTerm))
          (binSumBV (rowBV U a2 pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) pktWTerm)
        (v0W (v0_binSum_comm _ _ pktWTerm) (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm
          (binSumBV (rowBV U (.add a2 .zero) pktWTerm) (rowBV U (.add a1 .one) pktWTerm))
          (binSumBV (rowBV U a2 pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) pktWTerm)
        (v0Cut1 (binEqForm (rowBV U (.add a1 .one) pktWTerm) (rowBV U (.add a1 .one) pktWTerm) pktWTerm)
          (v0W (v0_binEq_refl _ pktWTerm) (by v0r) (by v0r))
          (v0W (v0_binEq_binSum_congr (rowBV U (.add a2 .zero) pktWTerm) (rowBV U a2 pktWTerm)
            (rowBV U (.add a1 .one) pktWTerm) (rowBV U (.add a1 .one) pktWTerm) pktWTerm)
            (by v0r) (by v0r))) ?_
      refine v0Cut1 (binEqForm
          (binSumBV (rowBV U (.add a1 (.add .zero .one)) pktWTerm) (rowBV U a2 pktWTerm))
          (binSumBV (rowBV U a2 pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) pktWTerm)
        (v0W (v0_binEq_trans _ (binSumBV (rowBV U (.add a1 .one) pktWTerm) (rowBV U a2 pktWTerm)) _ pktWTerm)
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm
          (binSumBV (rowBV U a2 pktWTerm) (rowBV U (.add a1 .one) pktWTerm))
          (binSumBV (rowBV U (.add a2 .zero) pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) pktWTerm)
        (v0W (v0_binEq_symm
          (binSumBV (rowBV U (.add a2 .zero) pktWTerm) (rowBV U (.add a1 .one) pktWTerm))
          (binSumBV (rowBV U a2 pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) pktWTerm)
          (by v0r) (by v0r)) ?_
      exact v0W (v0_binEq_trans _ (binSumBV (rowBV U a2 pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) _ pktWTerm)
        (by v0r) (by v0r)
    · intro z hz
      let t1 := NumTerm.add a1 (.add (.var z) .one)
      let t2 := NumTerm.add a2 (.var z)
      let u1n := rowBV U (.add a1 (.add (.add (.var z) .one) .one)) pktWTerm
      let u1s := rowBV U (.add t1 .one) pktWTerm
      let u1 := rowBV U t1 pktWTerm
      let u2n := rowBV U (.add a2 (.add (.var z) .one)) pktWTerm
      let u2s := rowBV U (.add t2 .one) pktWTerm
      let u2 := rowBV U t2 pktWTerm
      let r20 := rowBV U a2 pktWTerm
      let r11 := rowBV U (.add a1 .one) pktWTerm
      refine v0ImpR (.le (.add (.var z) .one) (.var vSm1)) _ ?_
      refine v0Cut1 (.le (.var z) (.var vSm1))
        (v0W (.basicArith (Γ := [.le (.add (.var z) .one) (.var vSm1)]) (Δ := [.le (.var z) (.var vSm1)])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have h := hh _ List.mem_cons_self
              dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
              exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.lt (.var z) (.var vSm1))
        (v0W (.basicArith (Γ := [.le (.add (.var z) .one) (.var vSm1)]) (Δ := [.lt (.var z) (.var vSm1)])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have h := hh _ List.mem_cons_self
              dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
              exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
      refine v0CutImp (.le (.var z) (.var vSm1))
        (binEqForm (binSumBV u1 r20) (binSumBV u2 r11) pktWTerm)
        (by v0step8) (v0W (.ax (.le (.var z) (.var vSm1))) (by v0r) (by v0r)) ?_
      have hiffSh : SameArithShapeEnv [] (updateEnv NumTerm.var vj (.var z)) NumTerm.var
          (.iff (mem2D X pktStride w1 (.add (.var vj) .one)) (mem2D X pktStride w2 (.var vj)))
          (.iff (mem2D X pktStride w1 (.add (.var z) .one)) (mem2D X pktStride w2 (.var z))) := by
        have hw1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var vj (.var z)) ρ L w1 = evalSub NumTerm.var ρ L w1 :=
          fun ρ L _ => evalSub_updateEnv_unused vj (.var z) NumTerm.var ρ L w1 hvj1
        have hw2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var vj (.var z)) ρ L w2 = evalSub NumTerm.var ρ L w2 :=
          fun ρ L _ => evalSub_updateEnv_unused vj (.var z) NumTerm.var ρ L w2 hvj2
        have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var vj (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
          fun ρ L _ => evalSub_updateEnv_unused vj (.var z) NumTerm.var ρ L pktStride (by
            dsimp only [pktStride, numTermHasVar]; simp [hvjS.symm])
        have hvj' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var vj (.var z)) ρ L (.var vj) = evalSub NumTerm.var ρ L (.var z) :=
          fun ρ L _ => by rw [evalSub_upd_self_len _ vj (.var z) ρ L, evalSub_id]
        have hinc : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var vj (.var z)) ρ L (.add (.var vj) .one) =
              evalSub NumTerm.var ρ L (.add (.var z) .one) := fun ρ L h => by
          have hv := hvj' ρ L h
          dsimp only [evalSub, NumTerm.evalLen] at hv ⊢; rw [hv]
        exact ⟨⟨mem2D_shape X hp' hw1' hinc, mem2D_shape X hp' hw2' hvj'⟩,
          ⟨mem2D_shape X hp' hw2' hvj', mem2D_shape X hp' hw1' hinc⟩⟩
      refine v0Cut1 (.iff (mem2D X pktStride w1 (.add (.var z) .one)) (mem2D X pktStride w2 (.var z)))
        (v0BAllUseMem vj (.var vSm1) (.var z)
          (.iff (mem2D X pktStride w1 (.add (.var vj) .one)) (mem2D X pktStride w2 (.var vj)))
          (.iff (mem2D X pktStride w1 (.add (.var z) .one)) (mem2D X pktStride w2 (.var z)))
          (by v0step8; try v0step8) hiffSh (v0W (.ax (.lt (.var z) (.var vSm1))) (by v0r) (by v0r))
          (v0W (.ax (.iff (mem2D X pktStride w1 (.add (.var z) .one)) (mem2D X pktStride w2 (.var z))))
            (by v0r) (by v0r))) ?_
      refine v0Cut1 (.lt t1 pktCELen)
        (v0W (.basicArith (Γ := [.lt w1 (.var vF), .lt (.var z) (.var vSm1)]) (Δ := [.lt t1 pktCELen])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_cons.mp hφ with rfl | hφ
                · rfl
                · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have h1 := hh _ List.mem_cons_self
              have h2 := hh _ (List.mem_cons_of_mem _ List.mem_cons_self)
              dsimp only [satArithAtom, t1, a1, pktCELen, pktStride, NumTerm.evalLen] at h1 h2 ⊢
              have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2
              exact decide_eq_true (by nlinarith))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.lt t2 pktCELen)
        (v0W (.basicArith (Γ := [.lt w2 (.var vF), .lt (.var z) (.var vSm1)]) (Δ := [.lt t2 pktCELen])
            (fun φ hφ => by
              rcases List.mem_cons.mp hφ with rfl | hφ
              · rfl
              · rcases List.mem_cons.mp hφ with rfl | hφ
                · rfl
                · rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L hh => by
              refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
              have h1 := hh _ List.mem_cons_self
              have h2 := hh _ (List.mem_cons_of_mem _ List.mem_cons_self)
              dsimp only [satArithAtom, t2, a2, pktCELen, pktStride, NumTerm.evalLen] at h1 h2 ⊢
              have h1' := of_decide_eq_true h1; have h2' := of_decide_eq_true h2
              exact decide_eq_true (by nlinarith))) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.and (.imp (.neg (.mem t1 X)) (binEqForm u1s u1 pktWTerm))
          (.imp (.mem t1 X) (binEqForm u1s (binSumBV u1 oneBV) pktWTerm)))
        (v0W (v0_numOnes_step_cases X U pktCELen pktWTerm t1) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.and (.imp (.neg (.mem t2 X)) (binEqForm u2s u2 pktWTerm))
          (.imp (.mem t2 X) (binEqForm u2s (binSumBV u2 oneBV) pktWTerm)))
        (v0W (v0_numOnes_step_cases X U pktCELen pktWTerm t2) (by v0r) (by v0r)) ?_
      refine v0AndLMem (.imp (.neg (.mem t1 X)) (binEqForm u1s u1 pktWTerm))
        (.imp (.mem t1 X) (binEqForm u1s (binSumBV u1 oneBV) pktWTerm))
        (by v0step8) ?_
      refine v0AndLMem (.imp (.neg (.mem t2 X)) (binEqForm u2s u2 pktWTerm))
        (.imp (.mem t2 X) (binEqForm u2s (binSumBV u2 oneBV) pktWTerm))
        (by v0step8) ?_
      refine v0Cut1 (.eq (.add a1 (.add (.add (.var z) .one) .one)) (.add t1 .one))
        (v0W (.basicArith (Γ := []) (Δ := [.eq (.add a1 (.add (.add (.var z) .one) .one)) (.add t1 .one)])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, t1, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.eq (.add a2 (.add (.var z) .one)) (.add t2 .one))
        (v0W (.basicArith (Γ := []) (Δ := [.eq (.add a2 (.add (.var z) .one)) (.add t2 .one)])
            (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
            (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
              dsimp only [satArithAtom, t2, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm u1n u1s pktWTerm)
        (v0W (v0_rowBV_eq_congr U (.add a1 (.add (.add (.var z) .one) .one)) (.add t1 .one) pktWTerm)
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (binEqForm u2n u2s pktWTerm)
        (v0W (v0_rowBV_eq_congr U (.add a2 (.add (.var z) .one)) (.add t2 .one) pktWTerm)
          (by v0r) (by v0r)) ?_
      refine v0Cut1 (.or
          (.and (binEqForm u1s u1 pktWTerm) (binEqForm u2s u2 pktWTerm))
          (.and (binEqForm u1s (binSumBV u1 oneBV) pktWTerm)
            (binEqForm u2s (binSumBV u2 oneBV) pktWTerm)))
        (v0W (buildV0ExtTT (v0EnvOf [
            .mem t1 X, .mem t2 X,
            binEqForm u1s u1 pktWTerm, binEqForm u1s (binSumBV u1 oneBV) pktWTerm,
            binEqForm u2s u2 pktWTerm, binEqForm u2s (binSumBV u2 oneBV) pktWTerm]) 6
          [.iff (.atom 0) (.atom 1),
           .imp (.neg (.atom 0)) (.atom 2), .imp (.atom 0) (.atom 3),
           .imp (.neg (.atom 1)) (.atom 4), .imp (.atom 1) (.atom 5)]
          [.or (.and (.atom 2) (.atom 4)) (.and (.atom 3) (.atom 5))] rfl) (by v0r) (by v0r)) ?_
      refine .orL (.and (binEqForm u1s u1 pktWTerm) (binEqForm u2s u2 pktWTerm))
          (.and (binEqForm u1s (binSumBV u1 oneBV) pktWTerm)
            (binEqForm u2s (binSumBV u2 oneBV) pktWTerm)) ?_ ?_
      · refine v0AndL (binEqForm u1s u1 pktWTerm) (binEqForm u2s u2 pktWTerm) ?_
        refine v0Cut1 (binEqForm u1n u1 pktWTerm)
          (v0W (v0_binEq_trans u1n u1s u1 pktWTerm) (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm u2n u2 pktWTerm)
          (v0W (v0_binEq_trans u2n u2s u2 pktWTerm) (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm (binSumBV u1n r20) (binSumBV u1 r20) pktWTerm)
          (v0Cut1 (binEqForm r20 r20 pktWTerm)
            (v0W (v0_binEq_refl r20 pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_binSum_congr u1n u1 r20 r20 pktWTerm) (by v0r) (by v0r))) ?_
        refine v0Cut1 (binEqForm (binSumBV u1n r20) (binSumBV u2 r11) pktWTerm)
          (v0W (v0_binEq_trans (binSumBV u1n r20) (binSumBV u1 r20) (binSumBV u2 r11) pktWTerm)
            (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm (binSumBV u2 r11) (binSumBV u2n r11) pktWTerm)
          (v0Cut1 (binEqForm u2 u2n pktWTerm)
            (v0W (v0_binEq_symm u2n u2 pktWTerm) (by v0r) (by v0r))
            (v0Cut1 (binEqForm r11 r11 pktWTerm)
              (v0W (v0_binEq_refl r11 pktWTerm) (by v0r) (by v0r))
              (v0W (v0_binEq_binSum_congr u2 u2n r11 r11 pktWTerm) (by v0r) (by v0r)))) ?_
        exact v0W (v0_binEq_trans (binSumBV u1n r20) (binSumBV u2 r11) (binSumBV u2n r11) pktWTerm)
          (by v0r) (by v0r)
      · refine v0AndL (binEqForm u1s (binSumBV u1 oneBV) pktWTerm)
          (binEqForm u2s (binSumBV u2 oneBV) pktWTerm) ?_
        refine v0Cut1 (binEqForm u1n (binSumBV u1 oneBV) pktWTerm)
          (v0W (v0_binEq_trans u1n u1s (binSumBV u1 oneBV) pktWTerm) (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm u2n (binSumBV u2 oneBV) pktWTerm)
          (v0W (v0_binEq_trans u2n u2s (binSumBV u2 oneBV) pktWTerm) (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm (binSumBV u1n r20) (binSumBV (binSumBV u1 oneBV) r20) pktWTerm)
          (v0Cut1 (binEqForm r20 r20 pktWTerm)
            (v0W (v0_binEq_refl r20 pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_binSum_congr u1n (binSumBV u1 oneBV) r20 r20 pktWTerm) (by v0r) (by v0r))) ?_
        refine v0Cut1 (binEqForm (binSumBV (binSumBV u1 oneBV) r20)
            (binSumBV (binSumBV u1 r20) oneBV) pktWTerm)
          (v0W (v0_binSum_swap23 u1 oneBV r20 pktWTerm) (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm (binSumBV u1n r20) (binSumBV (binSumBV u1 r20) oneBV) pktWTerm)
          (v0W (v0_binEq_trans _ (binSumBV (binSumBV u1 oneBV) r20) _ pktWTerm) (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm (binSumBV (binSumBV u1 r20) oneBV)
            (binSumBV (binSumBV u2 r11) oneBV) pktWTerm)
          (v0Cut1 (binEqForm oneBV oneBV pktWTerm)
            (v0W (v0_binEq_refl oneBV pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_binSum_congr (binSumBV u1 r20) (binSumBV u2 r11) oneBV oneBV pktWTerm)
              (by v0r) (by v0r))) ?_
        refine v0Cut1 (binEqForm (binSumBV u1n r20) (binSumBV (binSumBV u2 r11) oneBV) pktWTerm)
          (v0W (v0_binEq_trans _ (binSumBV (binSumBV u1 r20) oneBV) _ pktWTerm) (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm (binSumBV (binSumBV u2 r11) oneBV)
            (binSumBV (binSumBV u2 oneBV) r11) pktWTerm)
          (v0W (v0_binSum_swap23 u2 r11 oneBV pktWTerm) (by v0r) (by v0r)) ?_
        refine v0Cut1 (binEqForm (binSumBV (binSumBV u2 oneBV) r11) (binSumBV u2n r11) pktWTerm)
          (v0Cut1 (binEqForm (binSumBV u2 oneBV) u2n pktWTerm)
            (v0W (v0_binEq_symm u2n (binSumBV u2 oneBV) pktWTerm) (by v0r) (by v0r))
            (v0Cut1 (binEqForm r11 r11 pktWTerm)
              (v0W (v0_binEq_refl r11 pktWTerm) (by v0r) (by v0r))
              (v0W (v0_binEq_binSum_congr (binSumBV u2 oneBV) u2n r11 r11 pktWTerm) (by v0r) (by v0r)))) ?_
        refine v0Cut1 (binEqForm (binSumBV (binSumBV u2 r11) oneBV) (binSumBV u2n r11) pktWTerm)
          (v0W (v0_binEq_trans _ (binSumBV (binSumBV u2 oneBV) r11) _ pktWTerm) (by v0r) (by v0r)) ?_
        exact v0W (v0_binEq_trans _ (binSumBV (binSumBV u2 r11) oneBV) _ pktWTerm) (by v0r) (by v0r)
  refine v0Cut1 (mkPhi (.var vSm1)) hind ?_
  refine v0Cut1 (.le (.var vSm1) (.var vSm1))
    (v0W (.basicArith (Γ := []) (Δ := [.le (.var vSm1) (.var vSm1)])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (le_refl _)⟩))
      (by v0r) (by v0r)) ?_
  refine v0CutImp (.le (.var vSm1) (.var vSm1))
    (binEqForm
      (binSumBV (rowBV U (.add a1 (.add (.var vSm1) .one)) pktWTerm) (rowBV U a2 pktWTerm))
      (binSumBV (rowBV U (.add a2 (.var vSm1)) pktWTerm) (rowBV U (.add a1 .one) pktWTerm))
      pktWTerm) (by v0step8) (v0W (.ax (.le (.var vSm1) (.var vSm1))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.add a2 (.var vSm1)) pktCELen)
    (v0W (.basicArith (Γ := [.lt w2 (.var vF)]) (Δ := [.lt (.add a2 (.var vSm1)) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a2, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          have h' := of_decide_eq_true h; exact decide_eq_true (by nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.and
      (.imp (.neg (.mem (.add a2 (.var vSm1)) X))
        (binEqForm (rowBV U (.add (.add a2 (.var vSm1)) .one) pktWTerm)
          (rowBV U (.add a2 (.var vSm1)) pktWTerm) pktWTerm))
      (.imp (.mem (.add a2 (.var vSm1)) X)
        (binEqForm (rowBV U (.add (.add a2 (.var vSm1)) .one) pktWTerm)
          (binSumBV (rowBV U (.add a2 (.var vSm1)) pktWTerm) oneBV) pktWTerm)))
    (v0W (v0_numOnes_step_cases X U pktCELen pktWTerm (.add a2 (.var vSm1))) (by v0r) (by v0r)) ?_
  refine v0AndL
    (.imp (.neg (.mem (.add a2 (.var vSm1)) X))
      (binEqForm (rowBV U (.add (.add a2 (.var vSm1)) .one) pktWTerm)
        (rowBV U (.add a2 (.var vSm1)) pktWTerm) pktWTerm))
    (.imp (.mem (.add a2 (.var vSm1)) X)
      (binEqForm (rowBV U (.add (.add a2 (.var vSm1)) .one) pktWTerm)
        (binSumBV (rowBV U (.add a2 (.var vSm1)) pktWTerm) oneBV) pktWTerm)) ?_
  refine v0CutImp (.neg (.mem (.add a2 (.var vSm1)) X))
    (binEqForm (rowBV U (.add (.add a2 (.var vSm1)) .one) pktWTerm)
      (rowBV U (.add a2 (.var vSm1)) pktWTerm) pktWTerm)
    List.mem_cons_self
    (v0W (.ax (.neg (mem2D X pktStride w2 (.var vSm1)))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq (.add (.add a2 (.var vSm1)) .one) (.add a2 pktStride))
    (v0W (.basicArith (Γ := []) (Δ := [.eq (.add (.add a2 (.var vSm1)) .one) (.add a2 pktStride)])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, pktStride, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (rowBV U (.add a2 pktStride) pktWTerm)
      (rowBV U (.add a2 (.var vSm1)) pktWTerm) pktWTerm)
    (v0Cut1 (binEqForm (rowBV U (.add a2 pktStride) pktWTerm)
        (rowBV U (.add (.add a2 (.var vSm1)) .one) pktWTerm) pktWTerm)
      (v0Cut1 (binEqForm (rowBV U (.add (.add a2 (.var vSm1)) .one) pktWTerm)
          (rowBV U (.add a2 pktStride) pktWTerm) pktWTerm)
        (v0W (v0_rowBV_eq_congr U (.add (.add a2 (.var vSm1)) .one) (.add a2 pktStride) pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binEq_symm (rowBV U (.add (.add a2 (.var vSm1)) .one) pktWTerm)
          (rowBV U (.add a2 pktStride) pktWTerm) pktWTerm) (by v0r) (by v0r)))
      (v0W (v0_binEq_trans (rowBV U (.add a2 pktStride) pktWTerm)
        (rowBV U (.add (.add a2 (.var vSm1)) .one) pktWTerm)
        (rowBV U (.add a2 (.var vSm1)) pktWTerm) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (.eq (.add a1 (.add (.var vSm1) .one)) (.add a1 pktStride))
    (v0W (.basicArith (Γ := []) (Δ := [.eq (.add a1 (.add (.var vSm1) .one)) (.add a1 pktStride)])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, pktStride, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (rowBV U (.add a1 pktStride) pktWTerm)
      (rowBV U (.add a1 (.add (.var vSm1) .one)) pktWTerm) pktWTerm)
    (v0Cut1 (binEqForm (rowBV U (.add a1 (.add (.var vSm1) .one)) pktWTerm)
        (rowBV U (.add a1 pktStride) pktWTerm) pktWTerm)
      (v0W (v0_rowBV_eq_congr U (.add a1 (.add (.var vSm1) .one)) (.add a1 pktStride) pktWTerm) (by v0r) (by v0r))
      (v0W (v0_binEq_symm (rowBV U (.add a1 (.add (.var vSm1) .one)) pktWTerm)
        (rowBV U (.add a1 pktStride) pktWTerm) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (rowBV U (.add a1 pktStride) pktWTerm) (rowBV U a2 pktWTerm))
      (binSumBV (rowBV U (.add a1 (.add (.var vSm1) .one)) pktWTerm) (rowBV U a2 pktWTerm)) pktWTerm)
    (v0Cut1 (binEqForm (rowBV U a2 pktWTerm) (rowBV U a2 pktWTerm) pktWTerm)
      (v0W (v0_binEq_refl (rowBV U a2 pktWTerm) pktWTerm) (by v0r) (by v0r))
      (v0W (v0_binEq_binSum_congr (rowBV U (.add a1 pktStride) pktWTerm)
        (rowBV U (.add a1 (.add (.var vSm1) .one)) pktWTerm) (rowBV U a2 pktWTerm) (rowBV U a2 pktWTerm) pktWTerm)
        (by v0r) (by v0r))) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (rowBV U (.add a1 pktStride) pktWTerm) (rowBV U a2 pktWTerm))
      (binSumBV (rowBV U (.add a2 (.var vSm1)) pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) pktWTerm)
    (v0W (v0_binEq_trans
      (binSumBV (rowBV U (.add a1 pktStride) pktWTerm) (rowBV U a2 pktWTerm))
      (binSumBV (rowBV U (.add a1 (.add (.var vSm1) .one)) pktWTerm) (rowBV U a2 pktWTerm))
      (binSumBV (rowBV U (.add a2 (.var vSm1)) pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) pktWTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (rowBV U (.add a2 (.var vSm1)) pktWTerm) (rowBV U (.add a1 .one) pktWTerm))
      (binSumBV (rowBV U (.add a2 pktStride) pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) pktWTerm)
    (v0Cut1 (binEqForm (rowBV U (.add a2 (.var vSm1)) pktWTerm)
        (rowBV U (.add a2 pktStride) pktWTerm) pktWTerm)
      (v0W (v0_binEq_symm (rowBV U (.add a2 pktStride) pktWTerm)
        (rowBV U (.add a2 (.var vSm1)) pktWTerm) pktWTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm (rowBV U (.add a1 .one) pktWTerm) (rowBV U (.add a1 .one) pktWTerm) pktWTerm)
        (v0W (v0_binEq_refl (rowBV U (.add a1 .one) pktWTerm) pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binEq_binSum_congr (rowBV U (.add a2 (.var vSm1)) pktWTerm)
          (rowBV U (.add a2 pktStride) pktWTerm) (rowBV U (.add a1 .one) pktWTerm)
          (rowBV U (.add a1 .one) pktWTerm) pktWTerm) (by v0r) (by v0r)))) ?_
  exact v0W (v0_binEq_trans
    (binSumBV (rowBV U (.add a1 pktStride) pktWTerm) (rowBV U a2 pktWTerm))
    (binSumBV (rowBV U (.add a2 (.var vSm1)) pktWTerm) (rowBV U (.add a1 .one) pktWTerm))
    (binSumBV (rowBV U (.add a2 pktStride) pktWTerm) (rowBV U (.add a1 .one) pktWTerm)) pktWTerm)
    (by v0r) (by v0r)

/-- One-way transport of `CE(u1, k1)` to `CE(u2, k2)` across agreeing `sChAct` and `sChId`. -/
private def v0_pkt_ce_imp_of_agree_dir (d CE : Nat) (u1 u2 k1 k2 : NumTerm)
    (_hu1 : cleanTerm u1) (_hu2 : cleanTerm u2) (_hk1 : cleanTerm k1) (_hk2 : cleanTerm k2)
    (hu1_42 : numTermHasVar 42 u1 = false) (hu1_43 : numTermHasVar 43 u1 = false)
    (hu2_42 : numTermHasVar 42 u2 = false) (hu2_43 : numTermHasVar 43 u2 = false)
    (hk1_43 : numTermHasVar 43 k1 = false) (hk2_43 : numTermHasVar 43 k2 = false)
    (hu1_16 : numTermHasVar 16 u1 = false) (hu2_16 : numTermHasVar 16 u2 = false)
    (hk1_16 : numTermHasVar 16 k1 = false) (hk2_16 : numTermHasVar 16 k2 = false) :
    V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) CE
      , .lt u1 (.var vF), .lt u2 (.var vF), .lt k1 pktStride, .lt k2 pktStride
      , .imp (mem2D sChAct pktStride u1 k1) (mem2D sChAct pktStride u2 k2)
      , .bAll 16 (.var vF)
          (.imp (mem3D sChId pktStride (.var vF) u1 k1 (.var 16))
            (mem3D sChId pktStride (.var vF) u2 k2 (.var 16))) ]
      [ .imp (mem2D CE pktStride u1 k1) (mem2D CE pktStride u2 k2) ] := by
  refine v0ImpR (mem2D CE pktStride u1 k1) (mem2D CE pktStride u2 k2) ?_
  refine v0Cut1 (.iff (mem2D CE pktStride u1 k1)
      (.and (mem2D sChAct pktStride u1 k1)
        (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u1 k1 (.var 43)) (nodeVal (sVal d) (.var 43))))))
    (v0W (v0_ceGridAx_inst (sVal d) CE u1 k1 hu1_42 hu1_43 hk1_43) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.and (mem2D sChAct pktStride u1 k1)
      (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u1 k1 (.var 43)) (nodeVal (sVal d) (.var 43)))))
    (v0W (buildV0ExtTT (v0EnvOf [
        mem2D CE pktStride u1 k1,
        .and (mem2D sChAct pktStride u1 k1)
          (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u1 k1 (.var 43)) (nodeVal (sVal d) (.var 43))))])
      2 [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine v0AndL (mem2D sChAct pktStride u1 k1)
    (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u1 k1 (.var 43)) (nodeVal (sVal d) (.var 43)))) ?_
  refine v0Cut1 (mem2D sChAct pktStride u2 k2)
    (v0_imp_elim_mem (mem2D sChAct pktStride u1 k1) (mem2D sChAct pktStride u2 k2)
      (by v0m) List.mem_cons_self) ?_
  refine v0BExElimMem 43 (.var vF)
    (.and (mem3D sChId pktStride (.var vF) u1 k1 (.var 43)) (nodeVal (sVal d) (.var 43)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun z => .and (mem3D sChId pktStride (.var vF) u1 k1 (.var z)) (nodeVal (sVal d) (.var z)))
    (fun z _ => by
      have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
        fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L pktStride (by decide)
      have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
        fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L (.var vF) (by decide)
      have hu' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L u1 = evalSub NumTerm.var ρ L u1 :=
        fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L u1 hu1_43
      have hk' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L k1 = evalSub NumTerm.var ρ L k1 :=
        fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L k1 hk1_43
      have h43' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L (.var 43) = evalSub NumTerm.var ρ L (.var z) :=
        fun ρ L _ => by rw [evalSub_upd_self_len _ 43 (.var z) ρ L, evalSub_id]
      exact ⟨mem3D_shape' sChId hp' hF' hu' hk' h43', sameArithShapeEnv_nodeVal (sVal d) h43' hF'⟩) ?_
  intro z hz
  refine v0AndLMem (mem3D sChId pktStride (.var vF) u1 k1 (.var z)) (nodeVal (sVal d) (.var z))
    (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  refine v0BAllUseMem 16 (.var vF) (.var z)
    (.imp (mem3D sChId pktStride (.var vF) u1 k1 (.var 16)) (mem3D sChId pktStride (.var vF) u2 k2 (.var 16)))
    (.imp (mem3D sChId pktStride (.var vF) u1 k1 (.var z)) (mem3D sChId pktStride (.var vF) u2 k2 (.var z)))
    (by v0m) (by
      have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
        fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L pktStride (by decide)
      have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
        fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L (.var vF) (by decide)
      have hu1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u1 = evalSub NumTerm.var ρ L u1 :=
        fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u1 hu1_16
      have hk1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k1 = evalSub NumTerm.var ρ L k1 :=
        fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k1 hk1_16
      have hu2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u2 = evalSub NumTerm.var ρ L u2 :=
        fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u2 hu2_16
      have hk2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k2 = evalSub NumTerm.var ρ L k2 :=
        fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k2 hk2_16
      have h16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var 16) = evalSub NumTerm.var ρ L (.var z) :=
        fun ρ L _ => by rw [evalSub_upd_self_len _ 16 (.var z) ρ L, evalSub_id]
      exact ⟨mem3D_shape' sChId hp' hF' hu1' hk1' h16', mem3D_shape' sChId hp' hF' hu2' hk2' h16'⟩)
    (v0W (.ax (.lt (.var z) (.var vF))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (mem3D sChId pktStride (.var vF) u2 k2 (.var z))
    (v0_imp_elim_mem (mem3D sChId pktStride (.var vF) u1 k1 (.var z))
      (mem3D sChId pktStride (.var vF) u2 k2 (.var z))
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
  refine v0Cut1 (.iff (mem2D CE pktStride u2 k2)
      (.and (mem2D sChAct pktStride u2 k2)
        (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u2 k2 (.var 43)) (nodeVal (sVal d) (.var 43))))))
    (v0W (v0_ceGridAx_inst (sVal d) CE u2 k2 hu2_42 hu2_43 hk2_43) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.bEx 43 (.var vF)
      (.and (mem3D sChId pktStride (.var vF) u2 k2 (.var 43)) (nodeVal (sVal d) (.var 43))))
    (v0BExWit 43 (.var vF) (.var z)
      (.and (mem3D sChId pktStride (.var vF) u2 k2 (.var 43)) (nodeVal (sVal d) (.var 43)))
      (.and (mem3D sChId pktStride (.var vF) u2 k2 (.var z)) (nodeVal (sVal d) (.var z)))
      (by
        have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
          fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L pktStride (by decide)
        have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
          fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L (.var vF) (by decide)
        have hu' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L u2 = evalSub NumTerm.var ρ L u2 :=
          fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L u2 hu2_43
        have hk' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L k2 = evalSub NumTerm.var ρ L k2 :=
          fun ρ L _ => evalSub_updateEnv_unused 43 (.var z) NumTerm.var ρ L k2 hk2_43
        have h43' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 43 (.var z)) ρ L (.var 43) = evalSub NumTerm.var ρ L (.var z) :=
          fun ρ L _ => by rw [evalSub_upd_self_len _ 43 (.var z) ρ L, evalSub_id]
        exact ⟨mem3D_shape' sChId hp' hF' hu' hk' h43', sameArithShapeEnv_nodeVal (sVal d) h43' hF'⟩)
      (v0W (.ax (.lt (.var z) (.var vF))) (by v0r) (by v0r))
      (.andR (mem3D sChId pktStride (.var vF) u2 k2 (.var z)) (nodeVal (sVal d) (.var z))
        (v0W (.ax (mem3D sChId pktStride (.var vF) u2 k2 (.var z))) (by v0r) (by v0r))
        (v0W (.ax (nodeVal (sVal d) (.var z))) (by v0r) (by v0r)))) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [
      mem2D CE pktStride u2 k2, mem2D sChAct pktStride u2 k2,
      .bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u2 k2 (.var 43)) (nodeVal (sVal d) (.var 43)))])
    3 [.iff (.atom 0) (.and (.atom 1) (.atom 2)), .atom 1, .atom 2] [.atom 0] rfl) (by v0r) (by v0r)

/-- Equivalence `CE(u1, k1) ↔ CE(u2, k2)` from bidirectional agreement on `sChAct` and `sChId`. -/
def v0_pkt_ce_iff_of_agree (d CE : Nat) (u1 u2 k1 k2 : NumTerm)
    (hu1 : cleanTerm u1) (hu2 : cleanTerm u2) (hk1 : cleanTerm k1) (hk2 : cleanTerm k2)
    (hu1_42 : numTermHasVar 42 u1 = false) (hu1_43 : numTermHasVar 43 u1 = false)
    (hu2_42 : numTermHasVar 42 u2 = false) (hu2_43 : numTermHasVar 43 u2 = false)
    (hk1_43 : numTermHasVar 43 k1 = false) (hk2_43 : numTermHasVar 43 k2 = false)
    (hu1_16 : numTermHasVar 16 u1 = false) (hu2_16 : numTermHasVar 16 u2 = false)
    (hk1_16 : numTermHasVar 16 k1 = false) (hk2_16 : numTermHasVar 16 k2 = false) :
    V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) CE
      , .lt u1 (.var vF), .lt u2 (.var vF), .lt k1 pktStride, .lt k2 pktStride
      , .iff (mem2D sChAct pktStride u1 k1) (mem2D sChAct pktStride u2 k2)
      , .bAll 16 (.var vF)
          (.iff (mem3D sChId pktStride (.var vF) u1 k1 (.var 16))
            (mem3D sChId pktStride (.var vF) u2 k2 (.var 16))) ]
      [ .iff (mem2D CE pktStride u1 k1) (mem2D CE pktStride u2 k2) ] := by
  have h12 : V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) CE
      , .lt u1 (.var vF), .lt u2 (.var vF), .lt k1 pktStride, .lt k2 pktStride
      , .iff (mem2D sChAct pktStride u1 k1) (mem2D sChAct pktStride u2 k2)
      , .bAll 16 (.var vF)
          (.iff (mem3D sChId pktStride (.var vF) u1 k1 (.var 16))
            (mem3D sChId pktStride (.var vF) u2 k2 (.var 16))) ]
      [ .imp (mem2D CE pktStride u1 k1) (mem2D CE pktStride u2 k2) ] := by
    refine v0AndLMem (mem2D sChAct pktStride u1 k1 |>.imp (mem2D sChAct pktStride u2 k2))
      (mem2D sChAct pktStride u2 k2 |>.imp (mem2D sChAct pktStride u1 k1)) (by v0m) ?_
    refine v0Cut1 (.bAll 16 (.var vF)
        (.imp (mem3D sChId pktStride (.var vF) u1 k1 (.var 16))
          (mem3D sChId pktStride (.var vF) u2 k2 (.var 16)))) ?_ ?_
    · refine v0BAllIntro 16 (.var vF)
          (.imp (mem3D sChId pktStride (.var vF) u1 k1 (.var 16))
            (mem3D sChId pktStride (.var vF) u2 k2 (.var 16)))
          (fun z =>
            (.imp (mem3D sChId pktStride (.var vF) u1 k1 (.var z))
              (mem3D sChId pktStride (.var vF) u2 k2 (.var z))))
          (fun z _ => by
            have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L pktStride (by decide)
            have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L (.var vF) (by decide)
            have hu1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u1 = evalSub NumTerm.var ρ L u1 :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u1 hu1_16
            have hk1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k1 = evalSub NumTerm.var ρ L k1 :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k1 hk1_16
            have hu2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u2 = evalSub NumTerm.var ρ L u2 :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u2 hu2_16
            have hk2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k2 = evalSub NumTerm.var ρ L k2 :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k2 hk2_16
            have h16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var 16) = evalSub NumTerm.var ρ L (.var z) :=
              fun ρ L _ => by rw [evalSub_upd_self_len _ 16 (.var z) ρ L, evalSub_id]
            exact ⟨mem3D_shape' sChId hp' hF' hu1' hk1' h16', mem3D_shape' sChId hp' hF' hu2' hk2' h16'⟩) ?_
      intro z hzl
      refine v0BAllUseMem 16 (.var vF) (.var z)
        (.iff (mem3D sChId pktStride (.var vF) u1 k1 (.var 16))
          (mem3D sChId pktStride (.var vF) u2 k2 (.var 16)))
        (.iff (mem3D sChId pktStride (.var vF) u1 k1 (.var z))
          (mem3D sChId pktStride (.var vF) u2 k2 (.var z)))
        (by v0m) (by
          have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L pktStride (by decide)
          have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L (.var vF) (by decide)
          have hu1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u1 = evalSub NumTerm.var ρ L u1 :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u1 hu1_16
          have hk1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k1 = evalSub NumTerm.var ρ L k1 :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k1 hk1_16
          have hu2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u2 = evalSub NumTerm.var ρ L u2 :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u2 hu2_16
          have hk2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k2 = evalSub NumTerm.var ρ L k2 :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k2 hk2_16
          have h16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var 16) = evalSub NumTerm.var ρ L (.var z) :=
            fun ρ L _ => by rw [evalSub_upd_self_len _ 16 (.var z) ρ L, evalSub_id]
          exact ⟨⟨mem3D_shape' sChId hp' hF' hu1' hk1' h16', mem3D_shape' sChId hp' hF' hu2' hk2' h16'⟩,
            ⟨mem3D_shape' sChId hp' hF' hu2' hk2' h16', mem3D_shape' sChId hp' hF' hu1' hk1' h16'⟩⟩)
        (v0W (.ax (.lt (.var z) (.var vF))) (by v0r) (by v0r)) ?_
      refine v0AndLMem (mem3D sChId pktStride (.var vF) u1 k1 (.var z) |>.imp
          (mem3D sChId pktStride (.var vF) u2 k2 (.var z)))
        (mem3D sChId pktStride (.var vF) u2 k2 (.var z) |>.imp
          (mem3D sChId pktStride (.var vF) u1 k1 (.var z))) (by v0m)
        (v0W (.ax (mem3D sChId pktStride (.var vF) u1 k1 (.var z) |>.imp
          (mem3D sChId pktStride (.var vF) u2 k2 (.var z)))) (by v0r) (by v0r))
    · exact v0W (v0_pkt_ce_imp_of_agree_dir d CE u1 u2 k1 k2 hu1 hu2 hk1 hk2
        hu1_42 hu1_43 hu2_42 hu2_43 hk1_43 hk2_43 hu1_16 hu2_16 hk1_16 hk2_16) (by v0r) (by v0r)
  have h21 : V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) CE
      , .lt u1 (.var vF), .lt u2 (.var vF), .lt k1 pktStride, .lt k2 pktStride
      , .iff (mem2D sChAct pktStride u1 k1) (mem2D sChAct pktStride u2 k2)
      , .bAll 16 (.var vF)
          (.iff (mem3D sChId pktStride (.var vF) u1 k1 (.var 16))
            (mem3D sChId pktStride (.var vF) u2 k2 (.var 16))) ]
      [ .imp (mem2D CE pktStride u2 k2) (mem2D CE pktStride u1 k1) ] := by
    refine v0AndLMem (mem2D sChAct pktStride u1 k1 |>.imp (mem2D sChAct pktStride u2 k2))
      (mem2D sChAct pktStride u2 k2 |>.imp (mem2D sChAct pktStride u1 k1)) (by v0m) ?_
    refine v0Cut1 (.bAll 16 (.var vF)
        (.imp (mem3D sChId pktStride (.var vF) u2 k2 (.var 16))
          (mem3D sChId pktStride (.var vF) u1 k1 (.var 16)))) ?_ ?_
    · refine v0BAllIntro 16 (.var vF)
          (.imp (mem3D sChId pktStride (.var vF) u2 k2 (.var 16))
            (mem3D sChId pktStride (.var vF) u1 k1 (.var 16)))
          (fun z =>
            (.imp (mem3D sChId pktStride (.var vF) u2 k2 (.var z))
              (mem3D sChId pktStride (.var vF) u1 k1 (.var z))))
          (fun z _ => by
            have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L pktStride (by decide)
            have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L (.var vF) (by decide)
            have hu1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u1 = evalSub NumTerm.var ρ L u1 :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u1 hu1_16
            have hk1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k1 = evalSub NumTerm.var ρ L k1 :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k1 hk1_16
            have hu2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u2 = evalSub NumTerm.var ρ L u2 :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u2 hu2_16
            have hk2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k2 = evalSub NumTerm.var ρ L k2 :=
              fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k2 hk2_16
            have h16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var 16) = evalSub NumTerm.var ρ L (.var z) :=
              fun ρ L _ => by rw [evalSub_upd_self_len _ 16 (.var z) ρ L, evalSub_id]
            exact ⟨mem3D_shape' sChId hp' hF' hu2' hk2' h16', mem3D_shape' sChId hp' hF' hu1' hk1' h16'⟩) ?_
      intro z hzl
      refine v0BAllUseMem 16 (.var vF) (.var z)
        (.iff (mem3D sChId pktStride (.var vF) u1 k1 (.var 16))
          (mem3D sChId pktStride (.var vF) u2 k2 (.var 16)))
        (.iff (mem3D sChId pktStride (.var vF) u1 k1 (.var z))
          (mem3D sChId pktStride (.var vF) u2 k2 (.var z)))
        (by v0m) (by
          have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L pktStride (by decide)
          have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L (.var vF) (by decide)
          have hu1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u1 = evalSub NumTerm.var ρ L u1 :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u1 hu1_16
          have hk1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k1 = evalSub NumTerm.var ρ L k1 :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k1 hk1_16
          have hu2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L u2 = evalSub NumTerm.var ρ L u2 :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L u2 hu2_16
          have hk2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L k2 = evalSub NumTerm.var ρ L k2 :=
            fun ρ L _ => evalSub_updateEnv_unused 16 (.var z) NumTerm.var ρ L k2 hk2_16
          have h16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
              evalSub (updateEnv NumTerm.var 16 (.var z)) ρ L (.var 16) = evalSub NumTerm.var ρ L (.var z) :=
            fun ρ L _ => by rw [evalSub_upd_self_len _ 16 (.var z) ρ L, evalSub_id]
          exact ⟨⟨mem3D_shape' sChId hp' hF' hu1' hk1' h16', mem3D_shape' sChId hp' hF' hu2' hk2' h16'⟩,
            ⟨mem3D_shape' sChId hp' hF' hu2' hk2' h16', mem3D_shape' sChId hp' hF' hu1' hk1' h16'⟩⟩)
        (v0W (.ax (.lt (.var z) (.var vF))) (by v0r) (by v0r)) ?_
      refine v0AndLMem (mem3D sChId pktStride (.var vF) u1 k1 (.var z) |>.imp
          (mem3D sChId pktStride (.var vF) u2 k2 (.var z)))
        (mem3D sChId pktStride (.var vF) u2 k2 (.var z) |>.imp
          (mem3D sChId pktStride (.var vF) u1 k1 (.var z))) (by v0m)
        (v0W (.ax (mem3D sChId pktStride (.var vF) u2 k2 (.var z) |>.imp
          (mem3D sChId pktStride (.var vF) u1 k1 (.var z)))) (by v0r) (by v0r))
    · exact v0W (v0_pkt_ce_imp_of_agree_dir d CE u2 u1 k2 k1 hu2 hu1 hk2 hk1
        hu2_42 hu2_43 hu1_42 hu1_43 hk2_43 hk1_43 hu2_16 hu1_16 hk2_16 hk1_16) (by v0r) (by v0r)
  exact .andR _ _ h12 h21

/-- Shifted child-evaluation agreement between `w1` at `j + 1` and `w2` at `j` for all `j < vSm1`. -/
def v0_pkt_ce_shift_iff (d : Nat) (w1 w2 : NumTerm)
    (hw1 : cleanTerm w1) (hw2 : cleanTerm w2)
    (hw1_16 : numTermHasVar 16 w1 = false) (hw2_16 : numTermHasVar 16 w2 = false)
    (hw1_26 : numTermHasVar 26 w1 = false) (hw2_26 : numTermHasVar 26 w2 = false)
    (hw1_42 : numTermHasVar 42 w1 = false) (hw2_42 : numTermHasVar 42 w2 = false)
    (hw1_43 : numTermHasVar 43 w1 = false) (hw2_43 : numTermHasVar 43 w2 = false) :
    V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) (sCE d)
      , .lt w1 (.var vF), .lt w2 (.var vF)
      , .bAll 26 (.var vSm1)
          (.and (.iff (mem2D sChAct pktStride w1 (.add (.var 26) .one)) (mem2D sChAct pktStride w2 (.var 26)))
            (.bAll 16 (.var vF)
              (.iff (mem3D sChId pktStride (.var vF) w1 (.add (.var 26) .one) (.var 16))
                (mem3D sChId pktStride (.var vF) w2 (.var 26) (.var 16))))) ]
      [ .bAll 26 (.var vSm1)
          (.iff (mem2D (sCE d) pktStride w1 (.add (.var 26) .one)) (mem2D (sCE d) pktStride w2 (.var 26))) ] := by
  refine v0BAllIntro 26 (.var vSm1)
      (.iff (mem2D (sCE d) pktStride w1 (.add (.var 26) .one)) (mem2D (sCE d) pktStride w2 (.var 26)))
      (fun z =>
        .iff (mem2D (sCE d) pktStride w1 (.add (.var z) .one)) (mem2D (sCE d) pktStride w2 (.var z)))
      (fun z _ => by
        have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
          fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L pktStride (by decide)
        have hw1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w1 = evalSub NumTerm.var ρ L w1 :=
          fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w1 hw1_26
        have hw2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w2 = evalSub NumTerm.var ρ L w2 :=
          fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w2 hw2_26
        have hv26' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L (.var 26) = evalSub NumTerm.var ρ L (.var z) :=
          fun ρ L _ => by rw [evalSub_upd_self_len _ 26 (.var z) ρ L, evalSub_id]
        have hinc : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L (.add (.var 26) .one) =
              evalSub NumTerm.var ρ L (.add (.var z) .one) := fun ρ L h => by
          have hv := hv26' ρ L h; dsimp only [evalSub, NumTerm.evalLen] at hv ⊢; rw [hv]
        exact ⟨⟨mem2D_shape (sCE d) hp' hw1' hinc, mem2D_shape (sCE d) hp' hw2' hv26'⟩,
          ⟨mem2D_shape (sCE d) hp' hw2' hv26', mem2D_shape (sCE d) hp' hw1' hinc⟩⟩) ?_
  intro z hzl
  have hz43' : 43 < z := by
    dsimp only [listMaxVar] at hzl
    have hc43 := ceGridAx_maxVar_ge_43 (sVal d) (sCE d)
    omega
  have hz : cleanTerm (.var z) := cleanTerm_var (Or.inr (by omega))
  have hz16 : z ≠ 16 := by omega
  have hz42 : z ≠ 42 := by omega
  have hz43 : z ≠ 43 := by omega
  refine v0BAllUseMem 26 (.var vSm1) (.var z)
    (.and (.iff (mem2D sChAct pktStride w1 (.add (.var 26) .one)) (mem2D sChAct pktStride w2 (.var 26)))
      (.bAll 16 (.var vF)
        (.iff (mem3D sChId pktStride (.var vF) w1 (.add (.var 26) .one) (.var 16))
          (mem3D sChId pktStride (.var vF) w2 (.var 26) (.var 16)))))
    (.and (.iff (mem2D sChAct pktStride w1 (.add (.var z) .one)) (mem2D sChAct pktStride w2 (.var z)))
      (.bAll 16 (.var vF)
        (.iff (mem3D sChId pktStride (.var vF) w1 (.add (.var z) .one) (.var 16))
          (mem3D sChId pktStride (.var vF) w2 (.var z) (.var 16)))))
    (by v0m) (by
      have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L pktStride (by decide)
      have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L (.var vF) (by decide)
      have hw1' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w1 = evalSub NumTerm.var ρ L w1 :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w1 hw1_26
      have hw2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w2 = evalSub NumTerm.var ρ L w2 :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w2 hw2_26
      have hv26' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L (.var 26) = evalSub NumTerm.var ρ L (.var z) :=
        fun ρ L _ => by rw [evalSub_upd_self_len _ 26 (.var z) ρ L, evalSub_id]
      have hinc : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L (.add (.var 26) .one) =
            evalSub NumTerm.var ρ L (.add (.var z) .one) := fun ρ L h => by
        have hv := hv26' ρ L h; dsimp only [evalSub, NumTerm.evalLen] at hv ⊢; rw [hv]
      refine ⟨⟨⟨mem2D_shape sChAct hp' hw1' hinc, mem2D_shape sChAct hp' hw2' hv26'⟩,
          ⟨mem2D_shape sChAct hp' hw2' hv26', mem2D_shape sChAct hp' hw1' hinc⟩⟩,
        ⟨fun ρ L h => by
            have hF := hF' ρ L h; dsimp only [evalSub, NumTerm.evalLen] at hF ⊢; rw [hF],
          fun s => by
            have hu16 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L pktStride =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L pktStride := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 16 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 16 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 26 (.var z) _ ρ L _ (by decide)]
            have hF16 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L (.var vF) =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L (.var vF) := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 16 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 16 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 26 (.var z) _ ρ L _ (by decide)]
            have hw1_16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L w1 =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L w1 := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 16 s _ ρ L _ hw1_16,
                  evalSub_updateEnv_unused 16 s _ ρ L _ hw1_16,
                  evalSub_updateEnv_unused 26 (.var z) _ ρ L _ hw1_26]
            have hw2_16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L w2 =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L w2 := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 16 s _ ρ L _ hw2_16,
                  evalSub_updateEnv_unused 16 s _ ρ L _ hw2_16,
                  evalSub_updateEnv_unused 26 (.var z) _ ρ L _ hw2_26]
            have hz16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L (.var 26) =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L (.var z) := fun ρ L _ => by
              have hz16n : numTermHasVar 16 (.var z) = false := by
                dsimp only [numTermHasVar]; exact decide_eq_false (by omega)
              rw [evalSub_updateEnv_unused 16 s _ ρ L (.var 26) (by decide),
                  evalSub_updateEnv_unused 16 s _ ρ L (.var z) hz16n,
                  evalSub_upd_self_len _ 26 (.var z) ρ L, evalSub_id]
            have hinc16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L (.add (.var 26) .one) =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L (.add (.var z) .one) := fun ρ L h => by
              have hz' := hz16' ρ L h; dsimp only [evalSub, NumTerm.evalLen] at hz' ⊢; rw [hz']
            have h16self : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L (.var 16) =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L (.var 16) := fun ρ L _ => by
              rw [evalSub_upd_self_len _ 16 s ρ L, evalSub_upd_self_len _ 16 s ρ L]
            exact ⟨⟨mem3D_shape' sChId hu16 hF16 hw1_16' hinc16' h16self,
                mem3D_shape' sChId hu16 hF16 hw2_16' hz16' h16self⟩,
              ⟨mem3D_shape' sChId hu16 hF16 hw2_16' hz16' h16self,
                mem3D_shape' sChId hu16 hF16 hw1_16' hinc16' h16self⟩⟩⟩⟩)
    (v0W (.ax (.lt (.var z) (.var vSm1))) (by v0r) (by v0r)) ?_
  refine v0AndL (.iff (mem2D sChAct pktStride w1 (.add (.var z) .one)) (mem2D sChAct pktStride w2 (.var z)))
    (.bAll 16 (.var vF)
      (.iff (mem3D sChId pktStride (.var vF) w1 (.add (.var z) .one) (.var 16))
        (mem3D sChId pktStride (.var vF) w2 (.var z) (.var 16)))) ?_
  refine v0Cut1 (.lt (.add (.var z) .one) pktStride)
    (v0W (.basicArith (Γ := [.lt (.var z) (.var vSm1)]) (Δ := [.lt (.add (.var z) .one) pktStride])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var z) pktStride)
    (v0W (.basicArith (Γ := [.lt (.var z) (.var vSm1)]) (Δ := [.lt (.var z) pktStride])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
  have hcz1 : cleanTerm (.add (.var z) .one) := cleanTerm_add hz cleanTerm_one
  exact v0W (v0_pkt_ce_iff_of_agree d (sCE d) w1 w2 (.add (.var z) .one) (.var z) hw1 hw2 hcz1 hz
    hw1_42 hw1_43 hw2_42 hw2_43
    (by simp [numTermHasVar]; omega) (by simp [numTermHasVar]; omega)
    hw1_16 hw2_16
    (by simp [numTermHasVar]; omega) (by simp [numTermHasVar]; omega))
    (by v0r) (by v0r)

/-- Pointwise child-evaluation agreement between `w3` and `w2` across `[0, pktStride)`. -/
def v0_pkt_ce_congr_iff (d : Nat) (w3 w2 : NumTerm)
    (hw3 : cleanTerm w3) (hw2 : cleanTerm w2)
    (hw3_16 : numTermHasVar 16 w3 = false) (hw2_16 : numTermHasVar 16 w2 = false)
    (hw3_26 : numTermHasVar 26 w3 = false) (hw2_26 : numTermHasVar 26 w2 = false)
    (hw3_42 : numTermHasVar 42 w3 = false) (hw2_42 : numTermHasVar 42 w2 = false)
    (hw3_43 : numTermHasVar 43 w3 = false) (hw2_43 : numTermHasVar 43 w2 = false) :
    V0ExtProof
      [ pktValidCode d, ceGridAx (sVal d) (sCE d)
      , .lt w3 (.var vF), .lt w2 (.var vF)
      , .bAll 26 pktStride
          (.and (.iff (mem2D sChAct pktStride w3 (.var 26)) (mem2D sChAct pktStride w2 (.var 26)))
            (.bAll 16 (.var vF)
              (.iff (mem3D sChId pktStride (.var vF) w3 (.var 26) (.var 16))
                (mem3D sChId pktStride (.var vF) w2 (.var 26) (.var 16))))) ]
      [ .bAll 26 pktStride
          (.iff (mem2D (sCE d) pktStride w3 (.var 26)) (mem2D (sCE d) pktStride w2 (.var 26))) ] := by
  refine v0BAllIntro 26 pktStride
      (.iff (mem2D (sCE d) pktStride w3 (.var 26)) (mem2D (sCE d) pktStride w2 (.var 26)))
      (fun z =>
        .iff (mem2D (sCE d) pktStride w3 (.var z)) (mem2D (sCE d) pktStride w2 (.var z)))
      (fun z _ => by
        have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
          fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L pktStride (by decide)
        have hw3' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w3 = evalSub NumTerm.var ρ L w3 :=
          fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w3 hw3_26
        have hw2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w2 = evalSub NumTerm.var ρ L w2 :=
          fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w2 hw2_26
        have hv26' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
            evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L (.var 26) = evalSub NumTerm.var ρ L (.var z) :=
          fun ρ L _ => by rw [evalSub_upd_self_len _ 26 (.var z) ρ L, evalSub_id]
        exact ⟨⟨mem2D_shape (sCE d) hp' hw3' hv26', mem2D_shape (sCE d) hp' hw2' hv26'⟩,
          ⟨mem2D_shape (sCE d) hp' hw2' hv26', mem2D_shape (sCE d) hp' hw3' hv26'⟩⟩) ?_
  intro z hzl
  have hz43' : 43 < z := by
    dsimp only [listMaxVar] at hzl
    have hc43 := ceGridAx_maxVar_ge_43 (sVal d) (sCE d)
    omega
  have hz : cleanTerm (.var z) := cleanTerm_var (Or.inr (by omega))
  have hz16 : z ≠ 16 := by omega
  have hz42 : z ≠ 42 := by omega
  have hz43 : z ≠ 43 := by omega
  refine v0BAllUseMem 26 pktStride (.var z)
    (.and (.iff (mem2D sChAct pktStride w3 (.var 26)) (mem2D sChAct pktStride w2 (.var 26)))
      (.bAll 16 (.var vF)
        (.iff (mem3D sChId pktStride (.var vF) w3 (.var 26) (.var 16))
          (mem3D sChId pktStride (.var vF) w2 (.var 26) (.var 16)))))
    (.and (.iff (mem2D sChAct pktStride w3 (.var z)) (mem2D sChAct pktStride w2 (.var z)))
      (.bAll 16 (.var vF)
        (.iff (mem3D sChId pktStride (.var vF) w3 (.var z) (.var 16))
          (mem3D sChId pktStride (.var vF) w2 (.var z) (.var 16)))))
    (by v0m) (by
      have hp' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L pktStride = evalSub NumTerm.var ρ L pktStride :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L pktStride (by decide)
      have hF' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L (.var vF) (by decide)
      have hw3' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w3 = evalSub NumTerm.var ρ L w3 :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w3 hw3_26
      have hw2' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L w2 = evalSub NumTerm.var ρ L w2 :=
        fun ρ L _ => evalSub_updateEnv_unused 26 (.var z) NumTerm.var ρ L w2 hw2_26
      have hv26' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
          evalSub (updateEnv NumTerm.var 26 (.var z)) ρ L (.var 26) = evalSub NumTerm.var ρ L (.var z) :=
        fun ρ L _ => by rw [evalSub_upd_self_len _ 26 (.var z) ρ L, evalSub_id]
      refine ⟨⟨⟨mem2D_shape sChAct hp' hw3' hv26', mem2D_shape sChAct hp' hw2' hv26'⟩,
          ⟨mem2D_shape sChAct hp' hw2' hv26', mem2D_shape sChAct hp' hw3' hv26'⟩⟩,
        ⟨fun ρ L h => by
            have hF := hF' ρ L h; dsimp only [evalSub, NumTerm.evalLen] at hF ⊢; rw [hF],
          fun s => by
            have hu16 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L pktStride =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L pktStride := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 16 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 16 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 26 (.var z) _ ρ L _ (by decide)]
            have hF16 : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L (.var vF) =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L (.var vF) := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 16 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 16 s _ ρ L _ (by decide),
                  evalSub_updateEnv_unused 26 (.var z) _ ρ L _ (by decide)]
            have hw3_16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L w3 =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L w3 := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 16 s _ ρ L _ hw3_16,
                  evalSub_updateEnv_unused 16 s _ ρ L _ hw3_16,
                  evalSub_updateEnv_unused 26 (.var z) _ ρ L _ hw3_26]
            have hw2_16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L w2 =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L w2 := fun ρ L _ => by
              rw [evalSub_updateEnv_unused 16 s _ ρ L _ hw2_16,
                  evalSub_updateEnv_unused 16 s _ ρ L _ hw2_16,
                  evalSub_updateEnv_unused 26 (.var z) _ ρ L _ hw2_26]
            have hz16' : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L (.var 26) =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L (.var z) := fun ρ L _ => by
              have hz16n : numTermHasVar 16 (.var z) = false := by
                dsimp only [numTermHasVar]; exact decide_eq_false (by omega)
              rw [evalSub_updateEnv_unused 16 s _ ρ L (.var 26) (by decide),
                  evalSub_updateEnv_unused 16 s _ ρ L (.var z) hz16n,
                  evalSub_upd_self_len _ 26 (.var z) ρ L, evalSub_id]
            have h16self : ∀ ρ L, satArithList ([] : List SigmaB0Form) ρ L →
                evalSub (updateEnv (updateEnv NumTerm.var 26 (.var z)) 16 s) ρ L (.var 16) =
                  evalSub (updateEnv NumTerm.var 16 s) ρ L (.var 16) := fun ρ L _ => by
              rw [evalSub_upd_self_len _ 16 s ρ L, evalSub_upd_self_len _ 16 s ρ L]
            exact ⟨⟨mem3D_shape' sChId hu16 hF16 hw3_16' hz16' h16self,
                mem3D_shape' sChId hu16 hF16 hw2_16' hz16' h16self⟩,
              ⟨mem3D_shape' sChId hu16 hF16 hw2_16' hz16' h16self,
                mem3D_shape' sChId hu16 hF16 hw3_16' hz16' h16self⟩⟩⟩⟩)
    (v0W (.ax (.lt (.var z) pktStride)) (by v0r) (by v0r)) ?_
  refine v0AndL (.iff (mem2D sChAct pktStride w3 (.var z)) (mem2D sChAct pktStride w2 (.var z)))
    (.bAll 16 (.var vF)
      (.iff (mem3D sChId pktStride (.var vF) w3 (.var z) (.var 16))
        (mem3D sChId pktStride (.var vF) w2 (.var z) (.var 16)))) ?_
  exact v0W (v0_pkt_ce_iff_of_agree d (sCE d) w3 w2 (.var z) (.var z) hw3 hw2 hz hz
    hw3_42 hw3_43 hw2_42 hw2_43
    (by simp [numTermHasVar]; omega) (by simp [numTermHasVar]; omega)
    hw3_16 hw2_16
    (by simp [numTermHasVar]; omega) (by simp [numTermHasVar]; omega))
    (by v0r) (by v0r)

/-- Sentinel child-evaluation slot `CE(u, vSm1)` is always false. -/
def v0_pkt_ce_last_false (d : Nat) (u : NumTerm) (hu : cleanTerm u)
    (hu42 : numTermHasVar 42 u = false) (hu43 : numTermHasVar 43 u = false) :
    V0ExtProof [pktValidCode d, ceGridAx (sVal d) (sCE d), .lt u (.var vF)]
      [.neg (mem2D (sCE d) pktStride u (.var vSm1))] := by
  refine v0Cut1 (.neg (mem2D sChAct pktStride u (.var vSm1)))
    (v0W (v0_pkt_chAct_last_false d u hu) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.var vSm1) pktStride)
    (v0W (.basicArith (Γ := []) (Δ := [.lt (.var vSm1) pktStride])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, pktStride, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (mem2D (sCE d) pktStride u (.var vSm1))
      (.and (mem2D sChAct pktStride u (.var vSm1))
        (.bEx 43 (.var vF)
          (.and (mem3D sChId pktStride (.var vF) u (.var vSm1) (.var 43)) (nodeVal (sVal d) (.var 43))))))
    (v0W (v0_ceGridAx_inst (sVal d) (sCE d) u (.var vSm1) hu42 hu43 (by decide)) (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [
      mem2D (sCE d) pktStride u (.var vSm1),
      mem2D sChAct pktStride u (.var vSm1),
      .bEx 43 (.var vF)
        (.and (mem3D sChId pktStride (.var vF) u (.var vSm1) (.var 43)) (nodeVal (sVal d) (.var 43)))]) 3
    [.neg (.atom 1), .iff (.atom 0) (.and (.atom 1) (.atom 2))] [.neg (.atom 0)] rfl) (by v0r) (by v0r)

/-- Weakens `numOnesForm X U pktCELen pktWTerm` + `r ≤ pktCELen` to `zeroAbove (rowBV U r pktWTerm) (pktCELen + 2)`. -/
private def v0_pkt_row_zeroAbove_p2 (X U : Nat) (r : NumTerm) :
    V0ExtProof [numOnesForm X U pktCELen pktWTerm, .le r pktCELen]
      [zeroAbove (rowBV U r pktWTerm) (.add (.add pktCELen .one) .one) pktWTerm] := by
  refine v0Cut1 (zeroAbove (rowBV U r pktWTerm) r pktWTerm)
    (v0W (v0_numOnes_zeroAbove X U pktCELen pktWTerm r) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le r (.add (.add pktCELen .one) .one))
    (v0W (.basicArith (Γ := [.le r pktCELen]) (Δ := [.le r (.add (.add pktCELen .one) .one)])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
  exact v0W (v0_zeroAbove_mono (rowBV U r pktWTerm) r (.add (.add pktCELen .one) .one) pktWTerm)
    (by v0r) (by v0r)

/-- Carry-freedom for any pair of bit-vectors bounded by `pktCELen + 2`. -/
private def v0_pkt_noCarry_p2 (A B : BitVecForm) :
    V0ExtProof
      [ zeroAbove A (.add (.add pktCELen .one) .one) pktWTerm
      , zeroAbove B (.add (.add pktCELen .one) .one) pktWTerm ]
      [ .neg (carryForm A B pktWTerm) ] :=
  v0Cut1 (.le (.add (.add (.add pktCELen .one) .one) .one) pktWTerm)
    (v0W (.basicArith (Γ := []) (Δ := [.le (.add (.add (.add pktCELen .one) .one) .one) pktWTerm])
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
      (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
        dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r))
    (v0Cut1 (.le pktWTerm pktWTerm)
      (v0W (.basicArith (Γ := []) (Δ := [.le pktWTerm pktWTerm])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (le_refl _)⟩))
        (by v0r) (by v0r))
      (v0W (v0_noCarry_of_zeroAbove A B (.add (.add pktCELen .one) .one) pktWTerm pktWTerm)
        (by v0r) (by v0r)))

/-- Equivalence between row-0 `mem2D X pktStride w .zero` and flat membership `mem (w * pktStride) X`. -/
def v0_mem2D_zero_iff_mem (X : Nat) (w : NumTerm) :
    V0ExtProof [] [(mem2D X pktStride w .zero).iff (.mem (.mul w pktStride) X)] :=
  let h := v0ShapeEqCond [] (fun _ hm => nomatch hm) (mem2D X pktStride w .zero) (.mem (.mul w pktStride) X)
    ⟨rfl, fun ρ L _ => by dsimp only [mem2D, evalSub, NumTerm.evalLen]; omega⟩
  v0IffIntro _ _ (v0W h.1 (by v0r) (by v0r)) (v0W h.2 (by v0r) (by v0r))

/-- Bit-vector identity `(A + B) + (C + D) = (A + D) + (C + B)`. -/
private def v0_pkt_sum4_swap13 (A B C D : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof []
      [ binEqForm (binSumBV (binSumBV A B) (binSumBV C D))
          (binSumBV (binSumBV A D) (binSumBV C B)) wTerm ] := by
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A B) (binSumBV C D))
      (binSumBV (binSumBV A C) (binSumBV B D)) wTerm)
    (v0_binSum_rearrange4 A B C D wTerm) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A D) (binSumBV C B))
      (binSumBV (binSumBV A C) (binSumBV D B)) wTerm)
    (v0W (v0_binSum_rearrange4 A D C B wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV B D) (binSumBV D B) wTerm)
    (v0W (v0_binSum_comm B D wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV A C) (binSumBV A C) wTerm)
    (v0W (v0_binEq_refl (binSumBV A C) wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A C) (binSumBV B D))
      (binSumBV (binSumBV A C) (binSumBV D B)) wTerm)
    (v0W (v0_binEq_binSum_congr (binSumBV A C) (binSumBV A C) (binSumBV B D) (binSumBV D B) wTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A C) (binSumBV D B))
      (binSumBV (binSumBV A D) (binSumBV C B)) wTerm)
    (v0W (v0_binEq_symm (binSumBV (binSumBV A D) (binSumBV C B))
      (binSumBV (binSumBV A C) (binSumBV D B)) wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A B) (binSumBV C D))
      (binSumBV (binSumBV A C) (binSumBV D B)) wTerm)
    (v0W (v0_binEq_trans (binSumBV (binSumBV A B) (binSumBV C D))
      (binSumBV (binSumBV A C) (binSumBV B D))
      (binSumBV (binSumBV A C) (binSumBV D B)) wTerm) (by v0r) (by v0r)) ?_
  exact v0W (v0_binEq_trans (binSumBV (binSumBV A B) (binSumBV C D))
    (binSumBV (binSumBV A C) (binSumBV D B))
    (binSumBV (binSumBV A D) (binSumBV C B)) wTerm) (by v0r) (by v0r)

/-- Cross-sum congruence: from `A1 + B1 = C1 + D1` and `A2 + B2 = C2 + D2`, proves
`(A1 + A2) + (B1 + B2) = (C1 + C2) + (D1 + D2)`. -/
private def v0_pkt_sum4_cross (A1 A2 B1 B2 C1 C2 D1 D2 : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof
      [ binEqForm (binSumBV A1 B1) (binSumBV C1 D1) wTerm
      , binEqForm (binSumBV A2 B2) (binSumBV C2 D2) wTerm ]
      [ binEqForm (binSumBV (binSumBV A1 A2) (binSumBV B1 B2))
          (binSumBV (binSumBV C1 C2) (binSumBV D1 D2)) wTerm ] := by
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A1 A2) (binSumBV B1 B2))
      (binSumBV (binSumBV A1 B1) (binSumBV A2 B2)) wTerm)
    (v0W (v0_binSum_rearrange4 A1 A2 B1 B2 wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A1 B1) (binSumBV A2 B2))
      (binSumBV (binSumBV C1 D1) (binSumBV C2 D2)) wTerm)
    (v0W (v0_binEq_binSum_congr (binSumBV A1 B1) (binSumBV C1 D1)
      (binSumBV A2 B2) (binSumBV C2 D2) wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV C1 D1) (binSumBV C2 D2))
      (binSumBV (binSumBV C1 C2) (binSumBV D1 D2)) wTerm)
    (v0W (v0_binSum_rearrange4 C1 D1 C2 D2 wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A1 A2) (binSumBV B1 B2))
      (binSumBV (binSumBV C1 D1) (binSumBV C2 D2)) wTerm)
    (v0W (v0_binEq_trans (binSumBV (binSumBV A1 A2) (binSumBV B1 B2))
      (binSumBV (binSumBV A1 B1) (binSumBV A2 B2))
      (binSumBV (binSumBV C1 D1) (binSumBV C2 D2)) wTerm) (by v0r) (by v0r)) ?_
  exact v0W (v0_binEq_trans (binSumBV (binSumBV A1 A2) (binSumBV B1 B2))
    (binSumBV (binSumBV C1 D1) (binSumBV C2 D2))
    (binSumBV (binSumBV C1 C2) (binSumBV D1 D2)) wTerm) (by v0r) (by v0r)

/-- Bit-vector identity `(A + B) + C = C + (B + A)`. -/
private def v0_pkt_sum_comm_right (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof []
      [ binEqForm (binSumBV (binSumBV A B) C) (binSumBV C (binSumBV B A)) wTerm ] := by
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A B) C) (binSumBV C (binSumBV A B)) wTerm)
    (v0_binSum_comm (binSumBV A B) C wTerm) ?_
  refine v0Cut1 (binEqForm C C wTerm) (v0W (v0_binEq_refl C wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV A B) (binSumBV B A) wTerm)
    (v0W (v0_binSum_comm A B wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV C (binSumBV A B)) (binSumBV C (binSumBV B A)) wTerm)
    (v0W (v0_binEq_binSum_congr C C (binSumBV A B) (binSumBV B A) wTerm) (by v0r) (by v0r)) ?_
  exact v0W (v0_binEq_trans (binSumBV (binSumBV A B) C) (binSumBV C (binSumBV A B))
    (binSumBV C (binSumBV B A)) wTerm) (by v0r) (by v0r)

/-- Bit-vector identity `X + (Y + (Z + 1)) = (X + 1) + (Y + Z)`. -/
private def v0_pkt_sum_add1_assoc_swap (X Y Z : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof []
      [ binEqForm (binSumBV X (binSumBV Y (binSumBV Z oneBV)))
          (binSumBV (binSumBV X oneBV) (binSumBV Y Z)) wTerm ] := by
  refine v0Cut1 (binEqForm (binSumBV (binSumBV Y Z) oneBV) (binSumBV Y (binSumBV Z oneBV)) wTerm)
    (v0_binSum_assoc Y Z oneBV wTerm) ?_
  refine v0Cut1 (binEqForm (binSumBV Y (binSumBV Z oneBV)) (binSumBV (binSumBV Y Z) oneBV) wTerm)
    (v0W (v0_binEq_symm (binSumBV (binSumBV Y Z) oneBV) (binSumBV Y (binSumBV Z oneBV)) wTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm X X wTerm) (v0W (v0_binEq_refl X wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV X (binSumBV Y (binSumBV Z oneBV)))
      (binSumBV X (binSumBV (binSumBV Y Z) oneBV)) wTerm)
    (v0W (v0_binEq_binSum_congr X X (binSumBV Y (binSumBV Z oneBV))
      (binSumBV (binSumBV Y Z) oneBV) wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV X (binSumBV Y Z)) oneBV)
      (binSumBV X (binSumBV (binSumBV Y Z) oneBV)) wTerm)
    (v0W (v0_binSum_assoc X (binSumBV Y Z) oneBV wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV X (binSumBV (binSumBV Y Z) oneBV))
      (binSumBV (binSumBV X (binSumBV Y Z)) oneBV) wTerm)
    (v0W (v0_binEq_symm (binSumBV (binSumBV X (binSumBV Y Z)) oneBV)
      (binSumBV X (binSumBV (binSumBV Y Z) oneBV)) wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV X (binSumBV Y Z)) oneBV)
      (binSumBV (binSumBV X oneBV) (binSumBV Y Z)) wTerm)
    (v0W (v0_binSum_swap23 X (binSumBV Y Z) oneBV wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV X (binSumBV Y (binSumBV Z oneBV)))
      (binSumBV (binSumBV X (binSumBV Y Z)) oneBV) wTerm)
    (v0W (v0_binEq_trans (binSumBV X (binSumBV Y (binSumBV Z oneBV)))
      (binSumBV X (binSumBV (binSumBV Y Z) oneBV))
      (binSumBV (binSumBV X (binSumBV Y Z)) oneBV) wTerm) (by v0r) (by v0r)) ?_
  exact v0W (v0_binEq_trans (binSumBV X (binSumBV Y (binSumBV Z oneBV)))
    (binSumBV (binSumBV X (binSumBV Y Z)) oneBV)
    (binSumBV (binSumBV X oneBV) (binSumBV Y Z)) wTerm) (by v0r) (by v0r)

/-- Strengthened threshold satisfaction `kEnd + c0 + 1 ≤ cEnd + k0`. -/
def thGeSucc (Cnt : Nat) (u : NumTerm) : SigmaB0Form :=
  binLeForm
    (binSumBV (binSumBV (rowBV sCntThK (.add (.mul u pktStride) pktStride) pktWTerm)
      (rowBV Cnt (.mul u pktStride) pktWTerm)) oneBV)
    (binSumBV (rowBV Cnt (.add (.mul u pktStride) pktStride) pktWTerm)
      (rowBV sCntThK (.mul u pktStride) pktWTerm))
    pktWTerm

/-- Unshifted `1-1` threshold conservation: `thGe Cnt w1 ↔ thGe Cnt w2` when `sThK(w1, 0)`,
`sCE(w1, 0)`, and the shifted slice equations `(w1, j + 1) ↔ (w2, j)` hold. -/
def v0_pkt_thGe_shift11 (d : Nat) (w1 w2 : NumTerm) (hw1 : cleanTerm w1) (hw2 : cleanTerm w2)
    (hw1_26 : numTermHasVar 26 w1 = false) (hw2_26 : numTermHasVar 26 w2 = false) :
    V0ExtProof
      [ pktValidCode d
      , numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm
      , .lt w1 (.var vF), .lt w2 (.var vF)
      , mem2D sThK pktStride w1 .zero
      , mem2D (sCE d) pktStride w1 .zero
      , .bAll 26 (.var vSm1) (.iff (mem2D sThK pktStride w1 (.add (.var 26) .one)) (mem2D sThK pktStride w2 (.var 26)))
      , .bAll 26 (.var vSm1)
          (.iff (mem2D (sCE d) pktStride w1 (.add (.var 26) .one)) (mem2D (sCE d) pktStride w2 (.var 26)))
      , .neg (mem2D (sCE d) pktStride w2 (.var vSm1)) ]
      [ .iff (thGe (sCnt d) w1) (thGe (sCnt d) w2) ] := by
  let a1 := NumTerm.mul w1 pktStride
  let a2 := NumTerm.mul w2 pktStride
  let kEnd1 := rowBV sCntThK (.add a1 pktStride) pktWTerm
  let k01 := rowBV sCntThK a1 pktWTerm
  let k11 := rowBV sCntThK (.add a1 .one) pktWTerm
  let kEnd2 := rowBV sCntThK (.add a2 pktStride) pktWTerm
  let k02 := rowBV sCntThK a2 pktWTerm
  let cEnd1 := rowBV (sCnt d) (.add a1 pktStride) pktWTerm
  let c01 := rowBV (sCnt d) a1 pktWTerm
  let c11 := rowBV (sCnt d) (.add a1 .one) pktWTerm
  let cEnd2 := rowBV (sCnt d) (.add a2 pktStride) pktWTerm
  let c02 := rowBV (sCnt d) a2 pktWTerm
  refine v0Cut1 (.neg (mem2D sThK pktStride w2 (.var vSm1)))
    (v0W (v0_pkt_thK_last_false d w2 hw2) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV kEnd1 k02) (binSumBV kEnd2 k11) pktWTerm)
    (v0W (v0_pkt_slice_shift_diff sThK sCntThK 26 w1 w2 hw1 hw2 hw1_26 hw2_26 (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV cEnd1 c02) (binSumBV cEnd2 c11) pktWTerm)
    (v0W (v0_pkt_slice_shift_diff (sCE d) (sCnt d) 26 w1 w2 hw1 hw2 hw1_26 hw2_26 (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt a1 pktCELen)
    (v0W (.basicArith (Γ := [.lt w1 (.var vF)]) (Δ := [.lt a1 pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a1, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le a1 pktCELen)
    (v0W (.basicArith (Γ := [.lt a1 pktCELen]) (Δ := [.le a1 pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a1 .one) pktCELen)
    (v0W (.basicArith (Γ := [.lt a1 pktCELen]) (Δ := [.le (.add a1 .one) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; omega))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a1 pktStride) pktCELen)
    (v0W (.basicArith (Γ := [.lt w1 (.var vF)]) (Δ := [.le (.add a1 pktStride) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a1, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le a2 pktCELen)
    (v0W (.basicArith (Γ := [.lt w2 (.var vF)]) (Δ := [.le a2 pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a2, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a2 pktStride) pktCELen)
    (v0W (.basicArith (Γ := [.lt w2 (.var vF)]) (Δ := [.le (.add a2 pktStride) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a2, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.eq (.add a1 .zero) a1)
    (v0W (.basicArith (Γ := []) (Δ := [.eq (.add a1 .zero) a1])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.mem a1 sThK)
    (v0Cut1 (mem2D sThK pktStride w1 .zero |>.iff (.mem a1 sThK))
      (v0W (v0_mem2D_zero_iff_mem sThK w1) (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [mem2D sThK pktStride w1 .zero, .mem a1 sThK]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))) ?_
  refine v0Cut1 (.mem a1 (sCE d))
    (v0Cut1 (mem2D (sCE d) pktStride w1 .zero |>.iff (.mem a1 (sCE d)))
      (v0W (v0_mem2D_zero_iff_mem (sCE d) w1) (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride w1 .zero, .mem a1 (sCE d)]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binEqForm k11 (binSumBV k01 oneBV) pktWTerm)
    (v0Cut1 (.and (.imp (.neg (.mem a1 sThK)) (binEqForm k11 k01 pktWTerm))
        (.imp (.mem a1 sThK) (binEqForm k11 (binSumBV k01 oneBV) pktWTerm)))
      (v0W (v0_numOnes_step_cases sThK sCntThK pktCELen pktWTerm a1) (by v0r) (by v0r))
      (v0AndL (.imp (.neg (.mem a1 sThK)) (binEqForm k11 k01 pktWTerm))
        (.imp (.mem a1 sThK) (binEqForm k11 (binSumBV k01 oneBV) pktWTerm))
        (v0_imp_elim_mem (.mem a1 sThK) (binEqForm k11 (binSumBV k01 oneBV) pktWTerm)
          (List.mem_cons_of_mem _ List.mem_cons_self) (by v0m)))) ?_
  refine v0Cut1 (binEqForm c11 (binSumBV c01 oneBV) pktWTerm)
    (v0Cut1 (.and (.imp (.neg (.mem a1 (sCE d))) (binEqForm c11 c01 pktWTerm))
        (.imp (.mem a1 (sCE d)) (binEqForm c11 (binSumBV c01 oneBV) pktWTerm)))
      (v0W (v0_numOnes_step_cases (sCE d) (sCnt d) pktCELen pktWTerm a1) (by v0r) (by v0r))
      (v0AndL (.imp (.neg (.mem a1 (sCE d))) (binEqForm c11 c01 pktWTerm))
        (.imp (.mem a1 (sCE d)) (binEqForm c11 (binSumBV c01 oneBV) pktWTerm))
        (v0_imp_elim_mem (.mem a1 (sCE d)) (binEqForm c11 (binSumBV c01 oneBV) pktWTerm)
          (List.mem_cons_of_mem _ List.mem_cons_self) (by v0m)))) ?_
  refine v0Cut1 (zeroAbove k01 pktCELen pktWTerm)
    (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm a1) (by v0r) (by v0r) |> fun h =>
      v0Cut1 (zeroAbove k01 a1 pktWTerm) h
        (v0W (v0_zeroAbove_mono k01 a1 pktCELen pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (zeroAbove c01 pktCELen pktWTerm)
    (v0Cut1 (zeroAbove c01 a1 pktWTerm)
      (v0W (v0_numOnes_zeroAbove (sCE d) (sCnt d) pktCELen pktWTerm a1) (by v0r) (by v0r))
      (v0W (v0_zeroAbove_mono c01 a1 pktCELen pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (zeroAbove kEnd1 (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (v0_pkt_row_zeroAbove_p2 sThK sCntThK (.add a1 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove cEnd1 (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (v0_pkt_row_zeroAbove_p2 (sCE d) (sCnt d) (.add a1 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove k11 (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (v0_pkt_row_zeroAbove_p2 sThK sCntThK (.add a1 .one)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove c11 (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (v0_pkt_row_zeroAbove_p2 (sCE d) (sCnt d) (.add a1 .one)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove kEnd2 (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (v0_pkt_row_zeroAbove_p2 sThK sCntThK (.add a2 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove cEnd2 (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (v0_pkt_row_zeroAbove_p2 (sCE d) (sCnt d) (.add a2 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove k02 (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (v0_pkt_row_zeroAbove_p2 sThK sCntThK a2) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove c02 (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (v0_pkt_row_zeroAbove_p2 (sCE d) (sCnt d) a2) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt (.add pktCELen .one) pktWTerm)
    (v0W (.basicArith (Γ := []) (Δ := [.lt (.add pktCELen .one) pktWTerm])
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
      (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
        dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (binSumBV kEnd1 c01) (.add pktCELen .one) pktWTerm)
    (v0Cut1 (zeroAbove kEnd1 pktCELen pktWTerm)
      (v0Cut1 (zeroAbove kEnd1 (.add a1 pktStride) pktWTerm)
        (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm (.add a1 pktStride)) (by v0r) (by v0r))
        (v0W (v0_zeroAbove_mono kEnd1 (.add a1 pktStride) pktCELen pktWTerm) (by v0r) (by v0r)))
      (v0W (v0_zeroAbove_binSum kEnd1 c01 pktCELen pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (zeroAbove (binSumBV cEnd1 k01) (.add pktCELen .one) pktWTerm)
    (v0Cut1 (zeroAbove cEnd1 pktCELen pktWTerm)
      (v0Cut1 (zeroAbove cEnd1 (.add a1 pktStride) pktWTerm)
        (v0W (v0_numOnes_zeroAbove (sCE d) (sCnt d) pktCELen pktWTerm (.add a1 pktStride)) (by v0r) (by v0r))
        (v0W (v0_zeroAbove_mono cEnd1 (.add a1 pktStride) pktCELen pktWTerm) (by v0r) (by v0r)))
      (v0W (v0_zeroAbove_binSum cEnd1 k01 pktCELen pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (.lt (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (.basicArith (Γ := []) (Δ := [.lt (.add (.add pktCELen .one) .one) pktWTerm])
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
      (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
        dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV kEnd1 c01) oneBV pktWTerm))
    (v0W (v0_noCarry_bv_oneBV_of_zeroAbove (binSumBV kEnd1 c01) (.add pktCELen .one) pktWTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV cEnd1 k01) oneBV pktWTerm))
    (v0W (v0_noCarry_bv_oneBV_of_zeroAbove (binSumBV cEnd1 k01) (.add pktCELen .one) pktWTerm)
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV kEnd1 c01) oneBV) (binSumBV kEnd1 c11) pktWTerm)
    (v0Cut1 (binEqForm (binSumBV (binSumBV kEnd1 c01) oneBV) (binSumBV kEnd1 (binSumBV c01 oneBV)) pktWTerm)
      (v0W (v0_binSum_assoc kEnd1 c01 oneBV pktWTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm (binSumBV kEnd1 (binSumBV c01 oneBV)) (binSumBV kEnd1 c11) pktWTerm)
        (v0Cut1 (binEqForm kEnd1 kEnd1 pktWTerm) (v0W (v0_binEq_refl kEnd1 pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (binSumBV c01 oneBV) c11 pktWTerm)
            (v0W (v0_binEq_symm c11 (binSumBV c01 oneBV) pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_binSum_congr kEnd1 kEnd1 (binSumBV c01 oneBV) c11 pktWTerm) (by v0r) (by v0r))))
        (v0W (v0_binEq_trans (binSumBV (binSumBV kEnd1 c01) oneBV)
          (binSumBV kEnd1 (binSumBV c01 oneBV)) (binSumBV kEnd1 c11) pktWTerm) (by v0r) (by v0r)))) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV cEnd1 k01) oneBV) (binSumBV cEnd1 k11) pktWTerm)
    (v0Cut1 (binEqForm (binSumBV (binSumBV cEnd1 k01) oneBV) (binSumBV cEnd1 (binSumBV k01 oneBV)) pktWTerm)
      (v0W (v0_binSum_assoc cEnd1 k01 oneBV pktWTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm (binSumBV cEnd1 (binSumBV k01 oneBV)) (binSumBV cEnd1 k11) pktWTerm)
        (v0Cut1 (binEqForm cEnd1 cEnd1 pktWTerm) (v0W (v0_binEq_refl cEnd1 pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (binSumBV k01 oneBV) k11 pktWTerm)
            (v0W (v0_binEq_symm k11 (binSumBV k01 oneBV) pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_binSum_congr cEnd1 cEnd1 (binSumBV k01 oneBV) k11 pktWTerm) (by v0r) (by v0r))))
        (v0W (v0_binEq_trans (binSumBV (binSumBV cEnd1 k01) oneBV)
          (binSumBV cEnd1 (binSumBV k01 oneBV)) (binSumBV cEnd1 k11) pktWTerm) (by v0r) (by v0r)))) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
      (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11)) pktWTerm)
    (v0Cut1 (binEqForm (binSumBV c11 cEnd2) (binSumBV cEnd1 c02) pktWTerm)
      (v0Cut1 (binEqForm (binSumBV c11 cEnd2) (binSumBV cEnd2 c11) pktWTerm)
        (v0W (v0_binSum_comm c11 cEnd2 pktWTerm) (by v0r) (by v0r))
        (v0Cut1 (binEqForm (binSumBV cEnd2 c11) (binSumBV cEnd1 c02) pktWTerm)
          (v0W (v0_binEq_symm (binSumBV cEnd1 c02) (binSumBV cEnd2 c11) pktWTerm) (by v0r) (by v0r))
          (v0W (v0_binEq_trans (binSumBV c11 cEnd2) (binSumBV cEnd2 c11) (binSumBV cEnd1 c02) pktWTerm)
            (by v0r) (by v0r))))
      (v0Cut1 (binEqForm
          (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k11 c02)) pktWTerm)
        (v0W (v0_pkt_sum4_cross kEnd1 c11 k02 cEnd2 kEnd2 cEnd1 k11 c02 pktWTerm) (by v0r) (by v0r))
        (v0Cut1 (binEqForm
            (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k11 c02))
            (binSumBV (binSumBV kEnd2 c02) (binSumBV k11 cEnd1)) pktWTerm)
          (v0W (v0_pkt_sum4_swap13 kEnd2 cEnd1 k11 c02 pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm
              (binSumBV (binSumBV kEnd2 c02) (binSumBV k11 cEnd1))
              (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11)) pktWTerm)
            (v0Cut1 (binEqForm (binSumBV kEnd2 c02) (binSumBV kEnd2 c02) pktWTerm)
              (v0W (v0_binEq_refl (binSumBV kEnd2 c02) pktWTerm) (by v0r) (by v0r))
              (v0Cut1 (binEqForm (binSumBV k11 cEnd1) (binSumBV cEnd1 k11) pktWTerm)
                (v0W (v0_binSum_comm k11 cEnd1 pktWTerm) (by v0r) (by v0r))
                (v0W (v0_binEq_binSum_congr (binSumBV kEnd2 c02) (binSumBV kEnd2 c02)
                  (binSumBV k11 cEnd1) (binSumBV cEnd1 k11) pktWTerm) (by v0r) (by v0r))))
            (v0W (v0_binEq_trans
              (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
              (binSumBV (binSumBV kEnd2 c02) (binSumBV k11 cEnd1))
              (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11)) pktWTerm)
              (by v0r) (by v0r)) |> fun h =>
                v0Cut1 (binEqForm
                    (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
                    (binSumBV (binSumBV kEnd2 c02) (binSumBV k11 cEnd1)) pktWTerm)
                  (v0W (v0_binEq_trans
                    (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
                    (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k11 c02))
                    (binSumBV (binSumBV kEnd2 c02) (binSumBV k11 cEnd1)) pktWTerm) (by v0r) (by v0r))
                  h)))) ?_
  refine v0Cut1 (binEqForm
      (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11))
      (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2)) pktWTerm)
    (v0Cut1 (binEqForm
        (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11))
        (binSumBV (binSumBV cEnd1 k11) (binSumBV cEnd2 k02)) pktWTerm)
      (v0W (v0_binSum_comm (binSumBV cEnd2 k02) (binSumBV cEnd1 k11) pktWTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm (binSumBV cEnd1 k11) (binSumBV cEnd1 k11) pktWTerm)
        (v0W (v0_binEq_refl (binSumBV cEnd1 k11) pktWTerm) (by v0r) (by v0r))
        (v0Cut1 (binEqForm (binSumBV cEnd2 k02) (binSumBV k02 cEnd2) pktWTerm)
          (v0W (v0_binSum_comm cEnd2 k02 pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm
              (binSumBV (binSumBV cEnd1 k11) (binSumBV cEnd2 k02))
              (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2)) pktWTerm)
            (v0W (v0_binEq_binSum_congr (binSumBV cEnd1 k11) (binSumBV cEnd1 k11)
              (binSumBV cEnd2 k02) (binSumBV k02 cEnd2) pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_trans
              (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11))
              (binSumBV (binSumBV cEnd1 k11) (binSumBV cEnd2 k02))
              (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2)) pktWTerm) (by v0r) (by v0r)))))) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV kEnd1 c11) (binSumBV k02 cEnd2) pktWTerm))
    (v0W (v0_noCarry_sum2_sum2_row sThK sCntThK (sCE d) (sCnt d) sThK sCntThK (sCE d) (sCnt d)
      (.add a1 pktStride) (.add a1 .one) a2 (.add a2 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV cEnd1 k11) (binSumBV k02 cEnd2) pktWTerm))
    (v0W (v0_noCarry_sum2_sum2_row (sCE d) (sCnt d) sThK sCntThK sThK sCntThK (sCE d) (sCnt d)
      (.add a1 pktStride) (.add a1 .one) a2 (.add a2 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV kEnd2 c02) (binSumBV cEnd1 k11) pktWTerm))
    (v0W (v0_noCarry_sum2_sum2_row sThK sCntThK (sCE d) (sCnt d) (sCE d) (sCnt d) sThK sCntThK
      (.add a2 pktStride) a2 (.add a1 pktStride) (.add a1 .one)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV cEnd2 k02) (binSumBV cEnd1 k11) pktWTerm))
    (v0W (v0_noCarry_sum2_sum2_row (sCE d) (sCnt d) sThK sCntThK (sCE d) (sCnt d) sThK sCntThK
      (.add a2 pktStride) a2 (.add a1 pktStride) (.add a1 .one)) (by v0r) (by v0r)) ?_
  refine v0IffIntro (thGe (sCnt d) w1) (thGe (sCnt d) w2) ?_ ?_
  · dsimp only [thGe]
    refine v0Cut1 (.and (.neg (carryForm (binSumBV kEnd1 c01) oneBV pktWTerm))
        (binLeForm (binSumBV (binSumBV kEnd1 c01) oneBV) (binSumBV (binSumBV cEnd1 k01) oneBV) pktWTerm))
      (v0W (v0_binLe_add_mono (binSumBV kEnd1 c01) (binSumBV cEnd1 k01) oneBV pktWTerm) (by v0r) (by v0r)) ?_
    refine v0AndL (.neg (carryForm (binSumBV kEnd1 c01) oneBV pktWTerm)) _ ?_
    refine v0Cut1 (binLeForm (binSumBV kEnd1 c11) (binSumBV cEnd1 k11) pktWTerm)
      (v0Cut1 (binLeForm (binSumBV kEnd1 c11) (binSumBV (binSumBV cEnd1 k01) oneBV) pktWTerm)
        (v0W (v0_binLe_congr_left (binSumBV (binSumBV kEnd1 c01) oneBV)
          (binSumBV kEnd1 c11) (binSumBV (binSumBV cEnd1 k01) oneBV) pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binLe_congr_right (binSumBV kEnd1 c11) (binSumBV (binSumBV cEnd1 k01) oneBV)
          (binSumBV cEnd1 k11) pktWTerm) (by v0r) (by v0r))) ?_
    refine v0Cut1 (.and (.neg (carryForm (binSumBV kEnd1 c11) (binSumBV k02 cEnd2) pktWTerm))
        (binLeForm (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2)) pktWTerm))
      (v0W (v0_binLe_add_mono (binSumBV kEnd1 c11) (binSumBV cEnd1 k11) (binSumBV k02 cEnd2) pktWTerm)
        (by v0r) (by v0r)) ?_
    refine v0AndL (.neg (carryForm (binSumBV kEnd1 c11) (binSumBV k02 cEnd2) pktWTerm)) _ ?_
    refine v0Cut1 (binEqForm
        (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2))
        (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11)) pktWTerm)
      (v0W (v0_binEq_symm
        (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11))
        (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2)) pktWTerm) (by v0r) (by v0r)) ?_
    refine v0Cut1 (binLeForm (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11))
        (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11)) pktWTerm)
      (v0Cut1 (binLeForm (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11))
          (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2)) pktWTerm)
        (v0W (v0_binLe_congr_left
          (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11))
          (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2)) pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binLe_congr_right
          (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11))
          (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11)) pktWTerm) (by v0r) (by v0r))) ?_
    exact v0W (v0_binLe_add_cancel (binSumBV kEnd2 c02) (binSumBV cEnd2 k02) (binSumBV cEnd1 k11) pktWTerm)
      (by v0r) (by v0r)
  · dsimp only [thGe]
    refine v0Cut1 (.and (.neg (carryForm (binSumBV kEnd2 c02) (binSumBV cEnd1 k11) pktWTerm))
        (binLeForm (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11)) pktWTerm))
      (v0W (v0_binLe_add_mono (binSumBV kEnd2 c02) (binSumBV cEnd2 k02) (binSumBV cEnd1 k11) pktWTerm)
        (by v0r) (by v0r)) ?_
    refine v0AndL (.neg (carryForm (binSumBV kEnd2 c02) (binSumBV cEnd1 k11) pktWTerm)) _ ?_
    refine v0Cut1 (binEqForm
        (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11))
        (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2)) pktWTerm)
      (v0W (v0_binEq_symm
        (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
        (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11)) pktWTerm) (by v0r) (by v0r)) ?_
    refine v0Cut1 (binLeForm (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
        (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2)) pktWTerm)
      (v0Cut1 (binLeForm (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11)) pktWTerm)
        (v0W (v0_binLe_congr_left
          (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k11))
          (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11)) pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binLe_congr_right
          (binSumBV (binSumBV kEnd1 c11) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k11))
          (binSumBV (binSumBV cEnd1 k11) (binSumBV k02 cEnd2)) pktWTerm) (by v0r) (by v0r))) ?_
    refine v0Cut1 (binLeForm (binSumBV kEnd1 c11) (binSumBV cEnd1 k11) pktWTerm)
      (v0W (v0_binLe_add_cancel (binSumBV kEnd1 c11) (binSumBV cEnd1 k11) (binSumBV k02 cEnd2) pktWTerm)
        (by v0r) (by v0r)) ?_
    refine v0Cut1 (binLeForm (binSumBV (binSumBV kEnd1 c01) oneBV) (binSumBV (binSumBV cEnd1 k01) oneBV) pktWTerm)
      (v0Cut1 (binEqForm (binSumBV kEnd1 c11) (binSumBV (binSumBV kEnd1 c01) oneBV) pktWTerm)
        (v0W (v0_binEq_symm (binSumBV (binSumBV kEnd1 c01) oneBV) (binSumBV kEnd1 c11) pktWTerm) (by v0r) (by v0r))
        (v0Cut1 (binEqForm (binSumBV cEnd1 k11) (binSumBV (binSumBV cEnd1 k01) oneBV) pktWTerm)
          (v0W (v0_binEq_symm (binSumBV (binSumBV cEnd1 k01) oneBV) (binSumBV cEnd1 k11) pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (binLeForm (binSumBV (binSumBV kEnd1 c01) oneBV) (binSumBV cEnd1 k11) pktWTerm)
            (v0W (v0_binLe_congr_left (binSumBV kEnd1 c11) (binSumBV (binSumBV kEnd1 c01) oneBV)
              (binSumBV cEnd1 k11) pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binLe_congr_right (binSumBV (binSumBV kEnd1 c01) oneBV)
              (binSumBV cEnd1 k11) (binSumBV (binSumBV cEnd1 k01) oneBV) pktWTerm) (by v0r) (by v0r))))) ?_
    exact v0W (v0_binLe_add_cancel (binSumBV kEnd1 c01) (binSumBV cEnd1 k01) oneBV pktWTerm) (by v0r) (by v0r)

/-- Shared `1-0` threshold equivalence from abstract shift equations `(kEnd1 + k02 = kEnd2 + (k01 + 1))`
and `(cEnd1 + c02 = cEnd2 + c01)`. -/
def v0_pkt_thGe_shift10_aux (d : Nat) (u w2 : NumTerm) :
    let a1 := NumTerm.mul u pktStride
    let a2 := NumTerm.mul w2 pktStride
    V0ExtProof
      [ numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm
      , .lt u (.var vF), .lt w2 (.var vF)
      , binEqForm
          (binSumBV (rowBV sCntThK (.add a1 pktStride) pktWTerm) (rowBV sCntThK a2 pktWTerm))
          (binSumBV (rowBV sCntThK (.add a2 pktStride) pktWTerm)
            (binSumBV (rowBV sCntThK a1 pktWTerm) oneBV))
          pktWTerm
      , binEqForm
          (binSumBV (rowBV (sCnt d) (.add a1 pktStride) pktWTerm) (rowBV (sCnt d) a2 pktWTerm))
          (binSumBV (rowBV (sCnt d) (.add a2 pktStride) pktWTerm) (rowBV (sCnt d) a1 pktWTerm))
          pktWTerm ]
      [ .iff (thGe (sCnt d) u) (thGeSucc (sCnt d) w2) ] := by
  intro a1 a2
  let kEnd1 := rowBV sCntThK (.add a1 pktStride) pktWTerm
  let k01 := rowBV sCntThK a1 pktWTerm
  let kEnd2 := rowBV sCntThK (.add a2 pktStride) pktWTerm
  let k02 := rowBV sCntThK a2 pktWTerm
  let cEnd1 := rowBV (sCnt d) (.add a1 pktStride) pktWTerm
  let c01 := rowBV (sCnt d) a1 pktWTerm
  let cEnd2 := rowBV (sCnt d) (.add a2 pktStride) pktWTerm
  let c02 := rowBV (sCnt d) a2 pktWTerm
  let k01p := binSumBV k01 oneBV
  let lhs2p := binSumBV (binSumBV kEnd2 c02) oneBV
  refine v0Cut1 (.le a1 pktCELen)
    (v0W (.basicArith (Γ := [.lt u (.var vF)]) (Δ := [.le a1 pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a1, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a1 pktStride) pktCELen)
    (v0W (.basicArith (Γ := [.lt u (.var vF)]) (Δ := [.le (.add a1 pktStride) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a1, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le a2 pktCELen)
    (v0W (.basicArith (Γ := [.lt w2 (.var vF)]) (Δ := [.le a2 pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a2, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.le (.add a2 pktStride) pktCELen)
    (v0W (.basicArith (Γ := [.lt w2 (.var vF)]) (Δ := [.le (.add a2 pktStride) pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a2, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove kEnd1 (.add a1 pktStride) pktWTerm)
    (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm (.add a1 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove kEnd1 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono kEnd1 (.add a1 pktStride) pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove c01 a1 pktWTerm)
    (v0W (v0_numOnes_zeroAbove (sCE d) (sCnt d) pktCELen pktWTerm a1) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove c01 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono c01 a1 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove kEnd2 (.add a2 pktStride) pktWTerm)
    (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm (.add a2 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove kEnd2 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono kEnd2 (.add a2 pktStride) pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove c02 a2 pktWTerm)
    (v0W (v0_numOnes_zeroAbove (sCE d) (sCnt d) pktCELen pktWTerm a2) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove c02 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono c02 a2 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove cEnd1 (.add a1 pktStride) pktWTerm)
    (v0W (v0_numOnes_zeroAbove (sCE d) (sCnt d) pktCELen pktWTerm (.add a1 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove cEnd1 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono cEnd1 (.add a1 pktStride) pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove k01 a1 pktWTerm)
    (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm a1) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove k01 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono k01 a1 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove cEnd2 (.add a2 pktStride) pktWTerm)
    (v0W (v0_numOnes_zeroAbove (sCE d) (sCnt d) pktCELen pktWTerm (.add a2 pktStride)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove cEnd2 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono cEnd2 (.add a2 pktStride) pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove k02 a2 pktWTerm)
    (v0W (v0_numOnes_zeroAbove sThK sCntThK pktCELen pktWTerm a2) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove k02 pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono k02 a2 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (binSumBV kEnd1 c01) (.add pktCELen .one) pktWTerm)
    (v0W (v0_zeroAbove_binSum kEnd1 c01 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (binSumBV kEnd1 c01) (.add (.add pktCELen .one) .one) pktWTerm)
    (v0Cut1 (.le (.add pktCELen .one) (.add (.add pktCELen .one) .one))
      (v0W (.basicArith (Γ := []) (Δ := [.le (.add pktCELen .one) (.add (.add pktCELen .one) .one)])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
        (by v0r) (by v0r))
      (v0W (v0_zeroAbove_mono (binSumBV kEnd1 c01) (.add pktCELen .one)
        (.add (.add pktCELen .one) .one) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (zeroAbove (binSumBV cEnd1 k01) (.add pktCELen .one) pktWTerm)
    (v0W (v0_zeroAbove_binSum cEnd1 k01 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (binSumBV cEnd1 k01) (.add (.add pktCELen .one) .one) pktWTerm)
    (v0Cut1 (.le (.add pktCELen .one) (.add (.add pktCELen .one) .one))
      (v0W (.basicArith (Γ := []) (Δ := [.le (.add pktCELen .one) (.add (.add pktCELen .one) .one)])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
        (by v0r) (by v0r))
      (v0W (v0_zeroAbove_mono (binSumBV cEnd1 k01) (.add pktCELen .one)
        (.add (.add pktCELen .one) .one) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (zeroAbove (binSumBV k02 cEnd2) (.add pktCELen .one) pktWTerm)
    (v0W (v0_zeroAbove_binSum k02 cEnd2 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (binSumBV k02 cEnd2) (.add (.add pktCELen .one) .one) pktWTerm)
    (v0Cut1 (.le (.add pktCELen .one) (.add (.add pktCELen .one) .one))
      (v0W (.basicArith (Γ := []) (Δ := [.le (.add pktCELen .one) (.add (.add pktCELen .one) .one)])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
        (by v0r) (by v0r))
      (v0W (v0_zeroAbove_mono (binSumBV k02 cEnd2) (.add pktCELen .one)
        (.add (.add pktCELen .one) .one) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (zeroAbove (binSumBV kEnd2 c02) (.add pktCELen .one) pktWTerm)
    (v0W (v0_zeroAbove_binSum kEnd2 c02 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove lhs2p (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (v0_zeroAbove_add_one (binSumBV kEnd2 c02) (.add pktCELen .one) pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove k01p (.add pktCELen .one) pktWTerm)
    (v0W (v0_zeroAbove_add_one k01 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (binSumBV cEnd1 k01p) (.add (.add pktCELen .one) .one) pktWTerm)
    (v0Cut1 (zeroAbove cEnd1 (.add pktCELen .one) pktWTerm)
      (v0Cut1 (.le pktCELen (.add pktCELen .one))
        (v0W (.basicArith (Γ := []) (Δ := [.le pktCELen (.add pktCELen .one)])
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
          (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
            dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
          (by v0r) (by v0r))
        (v0W (v0_zeroAbove_mono cEnd1 pktCELen (.add pktCELen .one) pktWTerm) (by v0r) (by v0r)))
      (v0W (v0_zeroAbove_binSum cEnd1 k01p (.add pktCELen .one) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (zeroAbove (binSumBV cEnd2 k02) (.add pktCELen .one) pktWTerm)
    (v0W (v0_zeroAbove_binSum cEnd2 k02 pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (binSumBV cEnd2 k02) (.add (.add pktCELen .one) .one) pktWTerm)
    (v0Cut1 (.le (.add pktCELen .one) (.add (.add pktCELen .one) .one))
      (v0W (.basicArith (Γ := []) (Δ := [.le (.add pktCELen .one) (.add (.add pktCELen .one) .one)])
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
          dsimp only [satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
        (by v0r) (by v0r))
      (v0W (v0_zeroAbove_mono (binSumBV cEnd2 k02) (.add pktCELen .one)
        (.add (.add pktCELen .one) .one) pktWTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (.lt (.add (.add pktCELen .one) .one) pktWTerm)
    (v0W (.basicArith (Γ := []) (Δ := [.lt (.add (.add pktCELen .one) .one) pktWTerm])
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; rfl)
      (fun ρ L _ => ⟨_, List.mem_singleton.mpr rfl, by
        dsimp only [satArithAtom, pktWTerm, numConst, NumTerm.evalLen]; exact decide_eq_true (by omega)⟩))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV kEnd1 c01) (binSumBV k02 cEnd2) pktWTerm))
    (v0W (v0_pkt_noCarry_p2 (binSumBV kEnd1 c01) (binSumBV k02 cEnd2)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV cEnd1 k01) (binSumBV k02 cEnd2) pktWTerm))
    (v0W (v0_pkt_noCarry_p2 (binSumBV cEnd1 k01) (binSumBV k02 cEnd2)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm lhs2p (binSumBV cEnd1 k01) pktWTerm))
    (v0W (v0_pkt_noCarry_p2 lhs2p (binSumBV cEnd1 k01)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.neg (carryForm (binSumBV cEnd2 k02) (binSumBV cEnd1 k01) pktWTerm))
    (v0W (v0_pkt_noCarry_p2 (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k01p c02))
      (binSumBV lhs2p (binSumBV cEnd1 k01)) pktWTerm)
    (v0Cut1 (binEqForm (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k01p c02))
        (binSumBV (binSumBV kEnd2 c02) (binSumBV k01p cEnd1)) pktWTerm)
      (v0W (v0_pkt_sum4_swap13 kEnd2 cEnd1 k01p c02 pktWTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm (binSumBV (binSumBV kEnd2 c02) (binSumBV k01p cEnd1))
          (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k01p)) pktWTerm)
        (v0Cut1 (binEqForm (binSumBV kEnd2 c02) (binSumBV kEnd2 c02) pktWTerm)
          (v0W (v0_binEq_refl (binSumBV kEnd2 c02) pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (binSumBV k01p cEnd1) (binSumBV cEnd1 k01p) pktWTerm)
            (v0W (v0_binSum_comm k01p cEnd1 pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_binSum_congr (binSumBV kEnd2 c02) (binSumBV kEnd2 c02)
              (binSumBV k01p cEnd1) (binSumBV cEnd1 k01p) pktWTerm) (by v0r) (by v0r))))
        (v0Cut1 (binEqForm (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k01p))
            (binSumBV lhs2p (binSumBV cEnd1 k01)) pktWTerm)
          (v0W (v0_pkt_sum_add1_assoc_swap (binSumBV kEnd2 c02) cEnd1 k01 pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k01p c02))
              (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k01p)) pktWTerm)
            (v0W (v0_binEq_trans (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k01p c02))
              (binSumBV (binSumBV kEnd2 c02) (binSumBV k01p cEnd1))
              (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k01p)) pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_trans (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k01p c02))
              (binSumBV (binSumBV kEnd2 c02) (binSumBV cEnd1 k01p))
              (binSumBV lhs2p (binSumBV cEnd1 k01)) pktWTerm) (by v0r) (by v0r)))))) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
      (binSumBV lhs2p (binSumBV cEnd1 k01)) pktWTerm)
    (v0Cut1 (binEqForm (binSumBV c01 cEnd2) (binSumBV cEnd1 c02) pktWTerm)
      (v0Cut1 (binEqForm (binSumBV c01 cEnd2) (binSumBV cEnd2 c01) pktWTerm)
        (v0W (v0_binSum_comm c01 cEnd2 pktWTerm) (by v0r) (by v0r))
        (v0Cut1 (binEqForm (binSumBV cEnd2 c01) (binSumBV cEnd1 c02) pktWTerm)
          (v0W (v0_binEq_symm (binSumBV cEnd1 c02) (binSumBV cEnd2 c01) pktWTerm) (by v0r) (by v0r))
          (v0W (v0_binEq_trans (binSumBV c01 cEnd2) (binSumBV cEnd2 c01) (binSumBV cEnd1 c02) pktWTerm)
            (by v0r) (by v0r))))
      (v0Cut1 (binEqForm (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k01p c02)) pktWTerm)
        (v0W (v0_pkt_sum4_cross kEnd1 c01 k02 cEnd2 kEnd2 cEnd1 k01p c02 pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binEq_trans (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV kEnd2 cEnd1) (binSumBV k01p c02))
          (binSumBV lhs2p (binSumBV cEnd1 k01)) pktWTerm) (by v0r) (by v0r)))) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2))
      (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) pktWTerm)
    (v0Cut1 (binEqForm (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2))
        (binSumBV (binSumBV k02 cEnd2) (binSumBV cEnd1 k01)) pktWTerm)
      (v0W (v0_binSum_comm (binSumBV cEnd1 k01) (binSumBV k02 cEnd2) pktWTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm (binSumBV (binSumBV k02 cEnd2) (binSumBV cEnd1 k01))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) pktWTerm)
        (v0Cut1 (binEqForm (binSumBV k02 cEnd2) (binSumBV cEnd2 k02) pktWTerm)
          (v0W (v0_binSum_comm k02 cEnd2 pktWTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (binSumBV cEnd1 k01) (binSumBV cEnd1 k01) pktWTerm)
            (v0W (v0_binEq_refl (binSumBV cEnd1 k01) pktWTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_binSum_congr (binSumBV k02 cEnd2) (binSumBV cEnd2 k02)
              (binSumBV cEnd1 k01) (binSumBV cEnd1 k01) pktWTerm) (by v0r) (by v0r))))
        (v0W (v0_binEq_trans (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV k02 cEnd2) (binSumBV cEnd1 k01))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) pktWTerm) (by v0r) (by v0r)))) ?_
  refine v0IffIntro (thGe (sCnt d) u) (thGeSucc (sCnt d) w2) ?_ ?_
  · dsimp only [thGe, thGeSucc]
    refine v0Cut1 (.and (.neg (carryForm (binSumBV kEnd1 c01) (binSumBV k02 cEnd2) pktWTerm))
        (binLeForm (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2)) pktWTerm))
      (v0W (v0_binLe_add_mono (binSumBV kEnd1 c01) (binSumBV cEnd1 k01) (binSumBV k02 cEnd2) pktWTerm)
        (by v0r) (by v0r)) ?_
    refine v0AndL (.neg (carryForm (binSumBV kEnd1 c01) (binSumBV k02 cEnd2) pktWTerm)) _ ?_
    refine v0Cut1 (binLeForm (binSumBV lhs2p (binSumBV cEnd1 k01))
        (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) pktWTerm)
      (v0Cut1 (binLeForm (binSumBV lhs2p (binSumBV cEnd1 k01))
          (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2)) pktWTerm)
        (v0W (v0_binLe_congr_left (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
            (binSumBV lhs2p (binSumBV cEnd1 k01))
            (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2)) pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binLe_congr_right (binSumBV lhs2p (binSumBV cEnd1 k01))
            (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2))
            (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) pktWTerm) (by v0r) (by v0r))) ?_
    exact v0W (v0_binLe_add_cancel lhs2p (binSumBV cEnd2 k02) (binSumBV cEnd1 k01) pktWTerm) (by v0r) (by v0r)
  · dsimp only [thGe, thGeSucc]
    refine v0Cut1 (.and (.neg (carryForm lhs2p (binSumBV cEnd1 k01) pktWTerm))
        (binLeForm (binSumBV lhs2p (binSumBV cEnd1 k01))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) pktWTerm))
      (v0W (v0_binLe_add_mono lhs2p (binSumBV cEnd2 k02) (binSumBV cEnd1 k01) pktWTerm) (by v0r) (by v0r)) ?_
    refine v0AndL (.neg (carryForm lhs2p (binSumBV cEnd1 k01) pktWTerm)) _ ?_
    refine v0Cut1 (binEqForm (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01))
        (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2)) pktWTerm)
      (v0W (v0_binEq_symm (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2))
        (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) pktWTerm) (by v0r) (by v0r)) ?_
    refine v0Cut1 (binEqForm (binSumBV lhs2p (binSumBV cEnd1 k01))
        (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2)) pktWTerm)
      (v0W (v0_binEq_symm (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
        (binSumBV lhs2p (binSumBV cEnd1 k01)) pktWTerm) (by v0r) (by v0r)) ?_
    refine v0Cut1 (binLeForm (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
        (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2)) pktWTerm)
      (v0Cut1 (binLeForm (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) pktWTerm)
        (v0W (v0_binLe_congr_left (binSumBV lhs2p (binSumBV cEnd1 k01))
          (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01)) pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binLe_congr_right (binSumBV (binSumBV kEnd1 c01) (binSumBV k02 cEnd2))
          (binSumBV (binSumBV cEnd2 k02) (binSumBV cEnd1 k01))
          (binSumBV (binSumBV cEnd1 k01) (binSumBV k02 cEnd2)) pktWTerm) (by v0r) (by v0r))) ?_
    exact v0W (v0_binLe_add_cancel (binSumBV kEnd1 c01) (binSumBV cEnd1 k01) (binSumBV k02 cEnd2) pktWTerm)
      (by v0r) (by v0r)

/-- Derives `thGe Cnt u ↔ thGeSucc Cnt w2` when `sThK(u, 0)`, `sThK(u, j+1) ↔ sThK(w2, j)`,
and `sCE(u, j+1) ↔ sCE(w2, j)` with `¬ sCE(u, 0)` hold. -/
def v0_pkt_thGe_shift10_iff (d : Nat) (w1 w2 : NumTerm) (hw1 : cleanTerm w1) (hw2 : cleanTerm w2)
    (hw1_26 : numTermHasVar 26 w1 = false) (hw2_26 : numTermHasVar 26 w2 = false) :
    V0ExtProof
      [ pktValidCode d
      , numOnesForm sThK sCntThK pktCELen pktWTerm
      , numOnesForm (sCE d) (sCnt d) pktCELen pktWTerm
      , .lt w1 (.var vF), .lt w2 (.var vF)
      , mem2D sThK pktStride w1 .zero
      , .neg (mem2D (sCE d) pktStride w1 .zero)
      , .bAll 26 (.var vSm1) (.iff (mem2D sThK pktStride w1 (.add (.var 26) .one)) (mem2D sThK pktStride w2 (.var 26)))
      , .bAll 26 (.var vSm1)
          (.iff (mem2D (sCE d) pktStride w1 (.add (.var 26) .one)) (mem2D (sCE d) pktStride w2 (.var 26)))
      , .neg (mem2D (sCE d) pktStride w2 (.var vSm1)) ]
      [ .iff (thGe (sCnt d) w1) (thGeSucc (sCnt d) w2) ] := by
  let a1 := NumTerm.mul w1 pktStride
  let a2 := NumTerm.mul w2 pktStride
  let kEnd1 := rowBV sCntThK (.add a1 pktStride) pktWTerm
  let k01 := rowBV sCntThK a1 pktWTerm
  let k11 := rowBV sCntThK (.add a1 .one) pktWTerm
  let kEnd2 := rowBV sCntThK (.add a2 pktStride) pktWTerm
  let k02 := rowBV sCntThK a2 pktWTerm
  let cEnd1 := rowBV (sCnt d) (.add a1 pktStride) pktWTerm
  let c01 := rowBV (sCnt d) a1 pktWTerm
  let c11 := rowBV (sCnt d) (.add a1 .one) pktWTerm
  let cEnd2 := rowBV (sCnt d) (.add a2 pktStride) pktWTerm
  let c02 := rowBV (sCnt d) a2 pktWTerm
  refine v0Cut1 (.neg (mem2D sThK pktStride w2 (.var vSm1)))
    (v0W (v0_pkt_thK_last_false d w2 hw2) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV kEnd1 k02) (binSumBV kEnd2 k11) pktWTerm)
    (v0W (v0_pkt_slice_shift_diff sThK sCntThK 26 w1 w2 hw1 hw2 hw1_26 hw2_26 (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV cEnd1 c02) (binSumBV cEnd2 c11) pktWTerm)
    (v0W (v0_pkt_slice_shift_diff (sCE d) (sCnt d) 26 w1 w2 hw1 hw2 hw1_26 hw2_26 (by decide))
      (by v0r) (by v0r)) ?_
  refine v0Cut1 (.lt a1 pktCELen)
    (v0W (.basicArith (Γ := [.lt w1 (.var vF)]) (Δ := [.lt a1 pktCELen])
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | hφ
          · rfl
          · rcases List.mem_singleton.mp hφ with rfl; rfl)
        (fun ρ L hh => by
          refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
          have h := hh _ List.mem_cons_self
          dsimp only [satArithAtom, a1, pktCELen, pktStride, NumTerm.evalLen] at h ⊢
          exact decide_eq_true (by have h' := of_decide_eq_true h; nlinarith))) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.mem a1 sThK)
    (v0Cut1 (mem2D sThK pktStride w1 .zero |>.iff (.mem a1 sThK))
      (v0W (v0_mem2D_zero_iff_mem sThK w1) (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [mem2D sThK pktStride w1 .zero, .mem a1 sThK]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))) ?_
  refine v0Cut1 (.neg (.mem a1 (sCE d)))
    (v0Cut1 (mem2D (sCE d) pktStride w1 .zero |>.iff (.mem a1 (sCE d)))
      (v0W (v0_mem2D_zero_iff_mem (sCE d) w1) (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [mem2D (sCE d) pktStride w1 .zero, .mem a1 (sCE d)]) 2
        [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0r) (by v0r))) ?_
  refine v0Cut1 (binEqForm k11 (binSumBV k01 oneBV) pktWTerm)
    (v0Cut1 (.and (.imp (.neg (.mem a1 sThK)) (binEqForm k11 k01 pktWTerm))
        (.imp (.mem a1 sThK) (binEqForm k11 (binSumBV k01 oneBV) pktWTerm)))
      (v0W (v0_numOnes_step_cases sThK sCntThK pktCELen pktWTerm a1) (by v0r) (by v0r))
      (v0AndL (.imp (.neg (.mem a1 sThK)) (binEqForm k11 k01 pktWTerm))
        (.imp (.mem a1 sThK) (binEqForm k11 (binSumBV k01 oneBV) pktWTerm))
        (v0_imp_elim_mem (.mem a1 sThK) (binEqForm k11 (binSumBV k01 oneBV) pktWTerm)
          (List.mem_cons_of_mem _ List.mem_cons_self) (by v0m)))) ?_
  refine v0Cut1 (binEqForm c11 c01 pktWTerm)
    (v0Cut1 (.and (.imp (.neg (.mem a1 (sCE d))) (binEqForm c11 c01 pktWTerm))
        (.imp (.mem a1 (sCE d)) (binEqForm c11 (binSumBV c01 oneBV) pktWTerm)))
      (v0W (v0_numOnes_step_cases (sCE d) (sCnt d) pktCELen pktWTerm a1) (by v0r) (by v0r))
      (v0AndL (.imp (.neg (.mem a1 (sCE d))) (binEqForm c11 c01 pktWTerm))
        (.imp (.mem a1 (sCE d)) (binEqForm c11 (binSumBV c01 oneBV) pktWTerm))
        (v0_imp_elim_mem (.neg (.mem a1 (sCE d))) (binEqForm c11 c01 pktWTerm)
          List.mem_cons_self (by v0m)))) ?_
  refine v0Cut1 (binEqForm (binSumBV kEnd1 k02) (binSumBV kEnd2 (binSumBV k01 oneBV)) pktWTerm)
    (v0Cut1 (binEqForm kEnd2 kEnd2 pktWTerm) (v0W (v0_binEq_refl _ pktWTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm (binSumBV kEnd2 k11) (binSumBV kEnd2 (binSumBV k01 oneBV)) pktWTerm)
        (v0W (v0_binEq_binSum_congr kEnd2 kEnd2 k11 (binSumBV k01 oneBV) pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binEq_trans _ (binSumBV kEnd2 k11) _ pktWTerm) (by v0r) (by v0r)))) ?_
  refine v0Cut1 (binEqForm (binSumBV cEnd1 c02) (binSumBV cEnd2 c01) pktWTerm)
    (v0Cut1 (binEqForm cEnd2 cEnd2 pktWTerm) (v0W (v0_binEq_refl _ pktWTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm (binSumBV cEnd2 c11) (binSumBV cEnd2 c01) pktWTerm)
        (v0W (v0_binEq_binSum_congr cEnd2 cEnd2 c11 c01 pktWTerm) (by v0r) (by v0r))
        (v0W (v0_binEq_trans _ (binSumBV cEnd2 c11) _ pktWTerm) (by v0r) (by v0r)))) ?_
  exact v0W (v0_pkt_thGe_shift10_aux d w1 w2) (by v0r) (by v0r)

end PNP.VTC0PKTReflection
