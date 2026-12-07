/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0ToTC0FregeTranslation
import PNP.SecondOrderBoundedArithInclusions

/-!
# Cook–Nguyen Chapter X §2: `VTC⁰ ⊢ RFN_d(PKT)` & Reflection-to-Simulation Transfers

This module formalizes the converse reflection correspondence between Cook and Nguyen's counting
bounded-arithmetic theory `VTC⁰ = V⁰ + NUMONES` (`SecondOrderProof .vtc0`) and constant-depth
threshold-gate Frege (`PKT` / `TC⁰`-Frege) from *Logical Foundations of Proof Complexity*
(Cambridge University Press, 2010, Chapter X §§2–3):

1. **Bounded Binary No-Overflow & `NUMONES` Interval-Shift Invariance (`Section 1`):**
   - `zeroAbove`: `Σ^B_0` predicate asserting all bit positions `r ≤ q < w` vanish.
   - `v0_zeroAbove_numOnes` & `v0_zeroAbove_binSum`: proves in `V⁰` that `numOnesForm` prefixes
     and non-overflowing binary sums stay bounded (`¬ carryForm`), enabling safe addition inside
     `wTerm` bits without exponential blowup.
   - `v0_numOnes_slice_eq`: proves in `V⁰` that equal bit slices `[a, a+r)` and `[b, b+r)` satisfy
     `row(Y₁, a + r) + row(Y₂, b) = row(Y₂, b + r) + row(Y₁, a)` in `w`-bit modular arithmetic.
2. **Two-Sorted `Σ^B_0` Encoding of Depth-`≤ d` `PKT` Refutations (`Section 2`):**
   - Explicit two-sorted length context `pktLenCtx`, valid-proof predicate `pktValidCode d`, and
     CNF satisfaction formula `pktSatCNF` over input assignment `α` and proof/CNF incidence tables.
   - Constructive encoder `encodePKTRefutation` and adequacy theorem `pktCode_adequate` showing
     every concrete `PKTRefutation cnf d` together with any assignment `α` satisfying `cnf`
     realizes `pktValidCode d` and `pktSatCNF` within polynomial string length.
3. **Constructive Syntactic Proof of `RFN_d(PKT)` in `VTC⁰` (`Section 3`):**
   - **`vtc0_proves_pkt_reflection` (`VTC⁰ ⊢ RFN_d(PKT)`):** constructs a `VTC0Proof` refuting
     `[pktValidCode d, pktSatCNF]` by iteratively defining layer-`ℓ` formula evaluation tables
     `E_0, …, E_d` (`0 ≤ ℓ ≤ d`) via `.comp` and `.numOnesAx`, unifying all threshold counts
     via a final `.numOnesAx` pass `(C_all, Y_all)` and `v0_numOnes_slice_eq`, verifying every
     `PKTStep` by `v0IndClean` along step index `t < vM`, and contradicting the empty final sequent.
4. **Reflection-to-Simulation Transfers (`Section 4`):**
   - Proves `vtc0_rfn_implies_pkt_p_simulates`: any `CNFProofSystem` admitting a `VTC⁰`-provable
     `Σ^B_0` reflection principle is polynomially simulated by `tc0PKFregeSystem d`, and derives the
     self-reflection corollary `tc0PKFregeSystem` simulates itself and `ac0PKFregeSystem`.
-/

namespace PNP.VTC0PKTReflection

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.TC0Frege
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.VTC0ToTC0FregeTranslation

/-! ## Section 1: `V⁰` Helper Infrastructure, `zeroAbove`, & `NUMONES` Slice-Shift Invariance -/

/-- `mem2D X stride i j`: bit `(i * stride + j)` of string `X`. -/
def mem2D (X : Nat) (stride i j : NumTerm) : SigmaB0Form :=
  .mem (.add (.mul i stride) j) X

/-- Arithmetic shape congruence for `mem2D`. -/
theorem mem2D_shape {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (X : Nat)
    {st₁ st₂ i₁ i₂ j₁ j₂ : NumTerm}
    (hst : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L st₁ = evalSub s₂ ρ L st₂)
    (hi : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂)
    (hj : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L j₁ = evalSub s₂ ρ L j₂) :
    SameArithShapeEnv C s₁ s₂ (mem2D X st₁ i₁ j₁) (mem2D X st₂ i₂ j₂) := by
  refine ⟨rfl, fun ρ L hC => ?_⟩
  change (evalSub s₁ ρ L i₁ * evalSub s₁ ρ L st₁ + evalSub s₁ ρ L j₁) =
    (evalSub s₂ ρ L i₂ * evalSub s₂ ρ L st₂ + evalSub s₂ ρ L j₂)
  rw [hi ρ L hC, hst ρ L hC, hj ρ L hC]

/-- Empty list membership helper for `v0r`. -/
theorem v0mem_nil {l : List SigmaB0Form} : ∀ φ ∈ ([] : List SigmaB0Form), φ ∈ l :=
  fun _ h => nomatch h

/-- Cons list membership helper for `v0r`. -/
theorem v0mem_cons {a : SigmaB0Form} {l₁ l₂ : List SigmaB0Form} (ha : a ∈ l₂)
    (hl : ∀ x ∈ l₁, x ∈ l₂) : ∀ x ∈ (a :: l₁), x ∈ l₂ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'

/-- Head list membership helper for `v0r`. -/
theorem v0InHead {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
/-- Tail list membership helper for `v0r`. -/
theorem v0InTail {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l := .tail b h

/-- Simplification lemma for `(rowBV Y r w).bitAt t`. -/
theorem rowBV_bitAt (Y : Nat) (r w t : NumTerm) :
    (rowBV Y r w).bitAt t = .mem (.add (.mul r w) t) Y := rfl
/-- Simplification lemma for `zeroBV.bitAt t`. -/
theorem zeroBV_bitAt (t : NumTerm) : zeroBV.bitAt t = .const false := rfl
/-- Simplification lemma for `oneBV.bitAt t`. -/
theorem oneBV_bitAt (t : NumTerm) : oneBV.bitAt t = .eq t .zero := rfl
/-- Simplification lemma for `(negBV A).bitAt t`. -/
theorem negBV_bitAt (A : BitVecForm) (t : NumTerm) : (negBV A).bitAt t = .neg (A.bitAt t) := rfl
/-- Simplification lemma for `(binSumBV A B).bitAt t`. -/
theorem binSumBV_bitAt (A B : BitVecForm) (t : NumTerm) :
    (binSumBV A B).bitAt t = ((A.bitAt t).xorForm (B.bitAt t)).xorForm (carryForm A B t) := rfl

local macro "v0step" : tactic => `(tactic| (first
  | with_reducible rfl
  | with_reducible_and_instances exact v0InHead
  | assumption
  | refine v0InTail ?_))
local macro "v0lhs1" : tactic => `(tactic| first | exact v0mem_nil | refine v0mem_cons ?_ ?_)
local macro "v0lhs5" : tactic => `(tactic| (
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1))
local macro "v0step6" : tactic => `(tactic| (
  all_goals try v0step; all_goals try v0step; all_goals try v0step
  all_goals try v0step; all_goals try v0step; all_goals try v0step))

local macro "v0r" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm, mem2D,
    rowBV_bitAt, zeroBV_bitAt, oneBV_bitAt, negBV_bitAt, binSumBV_bitAt]
  v0lhs5; v0lhs5; v0lhs5; v0lhs5; v0lhs5; v0lhs5
  all_goals (try intro _ _)
  v0step6; v0step6; v0step6; v0step6; v0step6))

/-- Weakening/exchange wrapper for `V0ExtProof`. -/
def v0W {Γ Γ' Δ Δ' : List SigmaB0Form} (π : V0ExtProof Γ Δ)
    (hL : ∀ φ ∈ Γ, φ ∈ Γ') (hR : ∀ ψ ∈ Δ, ψ ∈ Δ') : V0ExtProof Γ' Δ' :=
  .struct hL hR π

/-- Single-antecedent cut wrapper for `V0ExtProof`. -/
def v0Cut1 {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (h1 : V0ExtProof Γ [φ]) (h2 : V0ExtProof (φ :: Γ) Δ) : V0ExtProof Γ Δ :=
  .cut φ (v0W h1 (by v0r) (by v0r)) h2

/-- Closed cut wrapper for `V0ExtProof`. -/
def v0Cut0 {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (h1 : V0ExtProof [] [φ]) (h2 : V0ExtProof (φ :: Γ) Δ) : V0ExtProof Γ Δ :=
  .cut φ (v0W h1 (by v0r) (by v0r)) h2

/-- Left conjunction elimination wrapper for `V0ExtProof`. -/
def v0AndL {Γ Δ : List SigmaB0Form} (a b : SigmaB0Form)
    (π : V0ExtProof (a :: b :: Γ) Δ) : V0ExtProof (.and a b :: Γ) Δ :=
  v0Cut1 a (v0W (.andL₁ a b (.ax a)) (by v0r) (by v0r))
    (v0Cut1 b (v0W (.andL₂ a b (.ax b)) (by v0r) (by v0r))
      (v0W π (by v0r) (by v0r)))

/-- Unary arithmetic atom rule wrapper for `V0ExtProof`. -/
def v0A1 (a b : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b)
    {Γ Δ : List SigmaB0Form} (hma : a ∈ Γ := by v0r) (hmb : b ∈ Δ := by v0r) : V0ExtProof Γ Δ :=
  v0Arith1 a b ha hb h hma hmb

/-- Binary arithmetic atom rule wrapper for `V0ExtProof`. -/
def v0A2 (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c)
    {Γ Δ : List SigmaB0Form} (hma : a ∈ Γ := by v0r) (hmb : b ∈ Γ := by v0r)
    (hmc : c ∈ Δ := by v0r) : V0ExtProof Γ Δ :=
  v0Arith2 a b c ha hb hc h hma hmb hmc

/-- Ternary arithmetic atom rule wrapper for `V0ExtProof`. -/
def v0A3 (a b c d : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hc : c.isArithAtom = true) (hd : d.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b →
      satArithAtomP ρ L c → satArithAtomP ρ L d)
    {Γ Δ : List SigmaB0Form} (hma : a ∈ Γ := by v0r) (hmb : b ∈ Γ := by v0r)
    (hmc : c ∈ Γ := by v0r) (hmd : d ∈ Δ := by v0r) : V0ExtProof Γ Δ :=
  v0Arith3 a b c d ha hb hc hd h hma hmb hmc hmd

/-- Binary arithmetic contradiction rule wrapper for `V0ExtProof`. -/
def v0ABot2 (a b : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → False)
    {Γ Δ : List SigmaB0Form} (hma : a ∈ Γ := by v0r) (hmb : b ∈ Γ := by v0r) : V0ExtProof Γ Δ :=
  v0ArithBot2 a b ha hb h hma hmb

/-- Ternary arithmetic contradiction rule wrapper for `V0ExtProof`. -/
def v0ABot3 (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c → False)
    {Γ Δ : List SigmaB0Form} (hma : a ∈ Γ := by v0r) (hmb : b ∈ Γ := by v0r)
    (hmc : c ∈ Γ := by v0r) : V0ExtProof Γ Δ :=
  v0ArithBot3 a b c ha hb hc h hma hmb hmc

/-- Right tautological arithmetic atom wrapper for `V0ExtProof`. -/
def v0ATrue {Γ Δ : List SigmaB0Form} (a : SigmaB0Form)
    (ha : a.isArithAtom = true) (h : ∀ ρ L, satArithAtom ρ L a = true) :
    V0ExtProof Γ (a :: Δ) :=
  v0W (v0ArithTrue a ha h) (by v0r) (by v0r)

/-- Left contradictory arithmetic atom wrapper for `V0ExtProof`. -/
def v0AFalse {Γ Δ : List SigmaB0Form} (a : SigmaB0Form)
    (ha : a.isArithAtom = true) (h : ∀ ρ L, satArithAtom ρ L a = false) :
    V0ExtProof (a :: Γ) Δ :=
  v0W (v0ArithFalse a ha h) (by v0r) (by v0r)

/-- `V⁰` bit-equality reflexivity across two equal `mem2D` expressions. -/
def v0_mem2D_congr (X : Nat) (st₁ st₂ i₁ i₂ j₁ j₂ : NumTerm) :
    V0ExtProof [.eq st₁ st₂, .eq i₁ i₂, .eq j₁ j₂]
      [(mem2D X st₁ i₁ j₁).iff (mem2D X st₂ i₂ j₂)] :=
  v0Cut1 (.eq (.add (.mul i₁ st₁) j₁) (.add (.mul i₂ st₂) j₂))
    (v0A3 (.eq st₁ st₂) (.eq i₁ i₂) (.eq j₁ j₂)
      (.eq (.add (.mul i₁ st₁) j₁) (.add (.mul i₂ st₂) j₂)) rfl rfl rfl rfl
      fun ρ L h1 h2 h3 => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 h3 ⊢; rw [h1, h2, h3])
    (v0W (v0_memCong_iff (.add (.mul i₁ st₁) j₁) (.add (.mul i₂ st₂) j₂) X) (by v0r) (by v0r))

/-- Evaluation of `evalSub` at a variable. -/
theorem evalSub_atVar (s : Nat → NumTerm) (ρ L : Nat → Nat) (x : Nat) :
    evalSub s ρ L (.var x) = (s x).evalLen ρ L := rfl

/-- Evaluation of `evalSub NumTerm.var`. -/
theorem evalSub_id (t : NumTerm) (ρ L : Nat → Nat) :
    evalSub NumTerm.var ρ L t = t.evalLen ρ L := by
  induction t with
  | zero | one | var _ | len _ => rfl
  | add _ _ iha ihb => exact congrArg₂ (· + ·) iha ihb
  | mul _ _ iha ihb => exact congrArg₂ (· * ·) iha ihb

/-- Congruence of `evalSub` up to `t.maxVar`. -/
theorem evalSub_congr (s₁ s₂ : Nat → NumTerm) (ρ L : Nat → Nat) :
    ∀ (t : NumTerm), (∀ y ≤ t.maxVar, (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) →
      evalSub s₁ ρ L t = evalSub s₂ ρ L t
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var x, h => h x (Nat.le_refl x)
  | .add a b, h => congrArg₂ (· + ·)
      (evalSub_congr s₁ s₂ ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_congr s₁ s₂ ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .mul a b, h => congrArg₂ (· * ·)
      (evalSub_congr s₁ s₂ ρ L a fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (evalSub_congr s₁ s₂ ρ L b fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))

/-- Bit-vector zero-above predicate: all bit positions `q` with `rTerm ≤ q < wTerm` are `false`. -/
def zeroAbove (A : BitVecForm) (rTerm wTerm : NumTerm) : SigmaB0Form :=
  let qv := max A.boundVar (max rTerm.maxVar wTerm.maxVar) + 1
  .bAll qv wTerm (.imp (.le rTerm (.var qv)) (.neg (A.bitAt (.var qv))))

/-- Arithmetic shape congruence for `zeroAbove`. -/
theorem sameArithShapeEnv_zeroAbove {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    {A₁ A₂ : BitVecForm} {r₁ r₂ w₁ w₂ : NumTerm}
    (hA : SameBVEnv C s₁ s₂ A₁ A₂)
    (hr : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L r₁ = evalSub s₂ ρ L r₂)
    (hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L w₁ = evalSub s₂ ρ L w₂) :
    SameArithShapeEnv C s₁ s₂ (zeroAbove A₁ r₁ w₁) (zeroAbove A₂ r₂ w₂) := by
  let q₁ := max A₁.boundVar (max r₁.maxVar w₁.maxVar) + 1
  let q₂ := max A₂.boundVar (max r₂.maxVar w₂.maxVar) + 1
  dsimp only [zeroAbove]
  refine ⟨hw, fun sq => ⟨?_, ?_⟩⟩
  · intro ρ L hC
    have hr1 := evalSub_congr (updateEnv s₁ q₁ sq) s₁ ρ L r₁
      (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [q₁]; omega)])
    have hr2 := evalSub_congr (updateEnv s₂ q₂ sq) s₂ ρ L r₂
      (fun y hy => by rw [updateEnv_ne _ _ (by dsimp only [q₂]; omega)])
    have hr' := hr ρ L hC
    dsimp only [q₁, q₂, evalSub, NumTerm.evalLen] at hr1 hr2 hr' ⊢
    rw [hr1, hr', ← hr2, updateEnv_same, updateEnv_same]
  · exact hA (updateEnv s₁ q₁ sq) (updateEnv s₂ q₂ sq) (.var q₁) (.var q₂)
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [q₁]; omega)])
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [q₂]; omega)])
      (fun _ _ _ => by dsimp only [q₁, q₂, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])

/-- Any bit position `qTerm` in `[rTerm, wTerm)` is `0` under `zeroAbove A rTerm wTerm`. -/
def v0_zeroAbove_at (A : BitVecForm) (rTerm wTerm qTerm : NumTerm) :
    V0ExtProof [zeroAbove A rTerm wTerm, .lt qTerm wTerm, .le rTerm qTerm] [.neg (A.bitAt qTerm)] := by
  let qv := max A.boundVar (max rTerm.maxVar wTerm.maxVar) + 1
  exact v0BAllUse qv wTerm qTerm
    (.imp (.le rTerm (.var qv)) (.neg (A.bitAt (.var qv))))
    (.imp (.le rTerm qTerm) (.neg (A.bitAt qTerm)))
    ⟨fun ρ L _ => by
      have hr := evalSub_upd1_fresh qv (t := rTerm) (by dsimp only [qv]; omega) qTerm ρ L
      dsimp only [qv, evalSub, NumTerm.evalLen] at hr ⊢
      rw [hr, updateEnv_same],
     A.bitAt_shape [] (updateEnv NumTerm.var qv qTerm) NumTerm.var (.var qv) qTerm
      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [qv]; omega)])
      (fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same])⟩
    (v0W (.ax (.lt qTerm wTerm)) (by v0r) (by v0r))
    (v0W (buildV0ExtTT (v0EnvOf [.le rTerm qTerm, A.bitAt qTerm]) 2
      [.atom 0, .imp (.atom 0) (.neg (.atom 1))] [.neg (.atom 1)] rfl) (by v0r) (by v0r))

/-- The all-zero bitvector `zeroBV` satisfies `zeroAbove zeroBV .zero wTerm`. -/
def v0_zeroAbove_zeroBV (wTerm : NumTerm) : V0ExtProof [] [zeroAbove zeroBV .zero wTerm] := by
  let qv := max zeroBV.boundVar (max NumTerm.zero.maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le .zero (.var qv)) (.neg (zeroBV.bitAt (.var qv))))
    (fun q => .imp (.le .zero (.var q)) (.neg (zeroBV.bitAt (.var q))))
    (fun q _ => ⟨fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl, rfl⟩)
    (fun _ _ => v0ImpR _ _ (.negR _ (v0W (.ofV0 .constFalseL) (by v0r) (by v0r))))

/-- The unit bitvector `oneBV` satisfies `zeroAbove oneBV .one wTerm`. -/
def v0_zeroAbove_oneBV (wTerm : NumTerm) : V0ExtProof [] [zeroAbove oneBV .one wTerm] := by
  let qv := max oneBV.boundVar (max NumTerm.one.maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le .one (.var qv)) (.neg (oneBV.bitAt (.var qv))))
    (fun q => .imp (.le .one (.var q)) (.neg (oneBV.bitAt (.var q))))
    (fun q _ => ⟨fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl,
      fun _ _ _ => by dsimp only [oneBV, qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩)
    (fun q _ => v0ImpR _ _ (.negR _
      (v0ABot2 (.le .one (.var q)) (.eq (.var q) .zero) rfl rfl
        fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)))

/-- Monotonicity of `zeroAbove` in its lower bound (`r₁ ≤ r₂`). -/
def v0_zeroAbove_mono (A : BitVecForm) (r₁ r₂ wTerm : NumTerm) :
    V0ExtProof [.le r₁ r₂, zeroAbove A r₁ wTerm] [zeroAbove A r₂ wTerm] := by
  let qv := max A.boundVar (max r₂.maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le r₂ (.var qv)) (.neg (A.bitAt (.var qv))))
    (fun q => .imp (.le r₂ (.var q)) (.neg (A.bitAt (.var q))))
    (fun q _ =>
      ⟨fun ρ L _ => by
        have hr := evalSub_upd1_fresh qv (t := r₂) (by dsimp only [qv]; omega) (.var q) ρ L
        dsimp only [qv, evalSub, NumTerm.evalLen] at hr ⊢; rw [hr, updateEnv_same]; rfl,
       A.bitAt_shape [] (updateEnv NumTerm.var qv (.var q)) NumTerm.var (.var qv) (.var q)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [qv]; omega)])
        (fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩)
    (fun q _ => v0ImpR _ _
      (v0Cut1 (.le r₁ (.var q))
        (v0A2 (.le r₁ r₂) (.le r₂ (.var q)) (.le r₁ (.var q)) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
        (v0W (v0_zeroAbove_at A r₁ wTerm (.var q)) (by v0r) (by v0r))))

/-- Bitwise equality `binEqForm A B wTerm` transfers `zeroAbove A rTerm wTerm` to `B`. -/
def v0_zeroAbove_congr (A B : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [binEqForm A B wTerm, zeroAbove A rTerm wTerm] [zeroAbove B rTerm wTerm] := by
  let qv := max B.boundVar (max rTerm.maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le rTerm (.var qv)) (.neg (B.bitAt (.var qv))))
    (fun q => .imp (.le rTerm (.var q)) (.neg (B.bitAt (.var q))))
    (fun q _ =>
      ⟨fun ρ L _ => by
        have hr := evalSub_upd1_fresh qv (t := rTerm) (by dsimp only [qv]; omega) (.var q) ρ L
        dsimp only [qv, evalSub, NumTerm.evalLen] at hr ⊢; rw [hr, updateEnv_same]; rfl,
       B.bitAt_shape [] (updateEnv NumTerm.var qv (.var q)) NumTerm.var (.var qv) (.var q)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [qv]; omega)])
        (fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩)
    (fun q _ => v0ImpR _ _
      (v0Cut1 _ (v0W (v0_zeroAbove_at A rTerm wTerm (.var q)) (by v0r) (by v0r))
        (v0Cut1 _ (v0W (v0_binEq_at A B wTerm (.var q)) (by v0r) (by v0r))
          (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var q), B.bitAt (.var q)]) 2
            [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0r) (by v0r)))))

/-- If `A` and `B` are zero at and above `rTerm`, addition produces no carry strictly above `rTerm`. -/
def v0_noCarry_of_zeroAbove (A B : BitVecForm) (rTerm qTerm wTerm : NumTerm) :
    V0ExtProof [.le (.add rTerm .one) qTerm, .le qTerm wTerm,
        zeroAbove A rTerm wTerm, zeroAbove B rTerm wTerm]
      [.neg (carryForm A B qTerm)] :=
  v0SubElim .one qTerm (max A.boundVar (max B.boundVar (max rTerm.maxVar wTerm.maxVar)))
    (v0A1 (.le (.add rTerm .one) qTerm) (.le .one qTerm) rfl rfl
      fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
    fun p _ => by
      have hp_eq : V0ExtProof [.eq qTerm (.add .one (.var p))] [.eq qTerm (.add (.var p) .one)] :=
        v0A1 (.eq qTerm (.add .one (.var p))) (.eq qTerm (.add (.var p) .one)) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have hp_lt : V0ExtProof [.eq qTerm (.add .one (.var p)), .le qTerm wTerm] [.lt (.var p) wTerm] :=
        v0A2 (.eq qTerm (.add .one (.var p))) (.le qTerm wTerm) (.lt (.var p) wTerm) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      have hp_ge : V0ExtProof [.eq qTerm (.add .one (.var p)), .le (.add rTerm .one) qTerm]
          [.le rTerm (.var p)] :=
        v0A2 (.eq qTerm (.add .one (.var p))) (.le (.add rTerm .one) qTerm) (.le rTerm (.var p))
          rfl rfl rfl fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      have hc_eq : V0ExtProof [.eq qTerm (.add (.var p) .one), carryForm A B qTerm]
          [carryForm A B (.add (.var p) .one)] :=
        (v0ShapeEqCond [.eq qTerm (.add (.var p) .one)]
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
          (carryForm A B qTerm) (carryForm A B (.add (.var p) .one))
          ((TermPredForm.ofCarry A B).pred_shape [.eq qTerm (.add (.var p) .one)]
            NumTerm.var NumTerm.var qTerm (.add (.var p) .one) (fun _ _ _ _ _ => rfl)
            fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self))).1
      exact v0Cut1 (.eq qTerm (.add (.var p) .one)) (v0W hp_eq (by v0r) (by v0r))
        (v0Cut1 (.lt (.var p) wTerm) (v0W hp_lt (by v0r) (by v0r))
          (v0Cut1 (.le rTerm (.var p)) (v0W hp_ge (by v0r) (by v0r))
            (v0Cut1 _ (v0W (v0_zeroAbove_at A rTerm wTerm (.var p)) (by v0r) (by v0r))
              (v0Cut1 _ (v0W (v0_zeroAbove_at B rTerm wTerm (.var p)) (by v0r) (by v0r))
                (v0Cut1 _ (v0W (v0_carry_succ A B (.var p)) (by v0r) (by v0r))
                  (.negR _ (v0Cut1 (carryForm A B (.add (.var p) .one))
                    (v0W hc_eq (by v0r) (by v0r))
                    (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var p), B.bitAt (.var p),
                        carryForm A B (.var p), carryForm A B (.add (.var p) .one)]) 4
                      [.neg (.atom 0), .neg (.atom 1), .atom 3,
                       .iff (.atom 3) (.majS (.atom 0) (.atom 1) (.atom 2))] [] rfl)
                      (by v0r) (by v0r)))))))))

/-- Summing two bitvectors bounded by `rTerm` yields a bitvector bounded by `rTerm + 1`. -/
def v0_zeroAbove_binSum (A B : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [zeroAbove A rTerm wTerm, zeroAbove B rTerm wTerm]
      [zeroAbove (binSumBV A B) (.add rTerm .one) wTerm] := by
  let qv := max (binSumBV A B).boundVar (max (NumTerm.add rTerm .one).maxVar wTerm.maxVar) + 1
  exact v0BAllIntro qv wTerm (.imp (.le (.add rTerm .one) (.var qv)) (.neg ((binSumBV A B).bitAt (.var qv))))
    (fun q => .imp (.le (.add rTerm .one) (.var q)) (.neg ((binSumBV A B).bitAt (.var q))))
    (fun q _ =>
      ⟨fun ρ L _ => by
        have hr := evalSub_upd1_fresh qv (t := rTerm) (by dsimp only [qv, NumTerm.maxVar]; omega) (.var q) ρ L
        dsimp only [qv, evalSub, NumTerm.evalLen] at hr ⊢; rw [hr, updateEnv_same]; rfl,
       (binSumBV A B).bitAt_shape [] (updateEnv NumTerm.var qv (.var q)) NumTerm.var (.var qv) (.var q)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [qv]; omega)])
        (fun _ _ _ => by dsimp only [qv, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)⟩)
    (fun q _ => v0ImpR _ _
      (v0Cut1 (.le (.var q) wTerm)
        (v0A1 (.lt (.var q) wTerm) (.le (.var q) wTerm) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
        (v0Cut1 (.le rTerm (.var q))
          (v0A1 (.le (.add rTerm .one) (.var q)) (.le rTerm (.var q)) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0Cut1 _ (v0W (v0_noCarry_of_zeroAbove A B rTerm (.var q) wTerm) (by v0r) (by v0r))
            (v0Cut1 _ (v0W (v0_zeroAbove_at A rTerm wTerm (.var q)) (by v0r) (by v0r))
              (v0Cut1 _ (v0W (v0_zeroAbove_at B rTerm wTerm (.var q)) (by v0r) (by v0r))
                (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var q), B.bitAt (.var q),
                    carryForm A B (.var q)]) 3
                  [.neg (.atom 0), .neg (.atom 1), .neg (.atom 2)]
                  [.neg (.xorS (.xorS (.atom 0) (.atom 1)) (.atom 2))] rfl)
                  (by v0r) (by v0r))))))))

/-- Adding `oneBV` to a bitvector bounded by `rTerm` stays bounded by `rTerm + 1`. -/
def v0_zeroAbove_add_one (A : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [zeroAbove A rTerm wTerm] [zeroAbove (binSumBV A oneBV) (.add rTerm .one) wTerm] :=
  v0ArithOr (.eq rTerm .zero) (.le .one rTerm) rfl rfl
    (fun ρ L => by
      dsimp only [satArithAtom, NumTerm.evalLen]
      by_cases h0 : rTerm.evalLen ρ L = 0
      · left; exact decide_eq_true h0
      · right; exact decide_eq_true (by omega))
    (by
      have hA0 : V0ExtProof [.eq rTerm .zero, zeroAbove A rTerm wTerm] [binEqForm A zeroBV wTerm] :=
        v0_binEq_intro A zeroBV wTerm [.eq rTerm .zero, zeroAbove A rTerm wTerm] [] fun k _ =>
          v0Cut1 (.le rTerm (.var k))
            (v0A1 (.eq rTerm .zero) (.le rTerm (.var k)) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (v0Cut1 _ (v0W (v0_zeroAbove_at A rTerm wTerm (.var k)) (by v0r) (by v0r))
              (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var k)]) 1
                [.neg (.atom 0)] [.iff (.atom 0) (.const false)] rfl) (by v0r) (by v0r)))
      have hSum1 : V0ExtProof [binEqForm A zeroBV wTerm] [binEqForm oneBV (binSumBV A oneBV) wTerm] :=
        v0Cut1 (binEqForm oneBV oneBV wTerm) (v0W (v0_binEq_refl oneBV wTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (binSumBV A oneBV) (binSumBV zeroBV oneBV) wTerm)
            (v0W (v0_binEq_binSum_congr A zeroBV oneBV oneBV wTerm) (by v0r) (by v0r))
            (v0Cut1 (binEqForm (binSumBV zeroBV oneBV) (binSumBV oneBV zeroBV) wTerm)
              (v0W (v0_binSum_comm zeroBV oneBV wTerm) (by v0r) (by v0r))
              (v0Cut1 (binEqForm (binSumBV oneBV zeroBV) oneBV wTerm)
                (v0W (v0_binSum_zero oneBV wTerm) (by v0r) (by v0r))
                (v0Cut1 (binEqForm (binSumBV zeroBV oneBV) oneBV wTerm)
                  (v0W (v0_binEq_trans (binSumBV zeroBV oneBV) (binSumBV oneBV zeroBV) oneBV wTerm)
                    (by v0r) (by v0r))
                  (v0Cut1 (binEqForm (binSumBV A oneBV) oneBV wTerm)
                    (v0W (v0_binEq_trans (binSumBV A oneBV) (binSumBV zeroBV oneBV) oneBV wTerm)
                      (by v0r) (by v0r))
                    (v0W (v0_binEq_symm (binSumBV A oneBV) oneBV wTerm) (by v0r) (by v0r)))))))
      exact v0Cut1 (binEqForm A zeroBV wTerm) (v0W hA0 (by v0r) (by v0r))
        (v0Cut1 (binEqForm oneBV (binSumBV A oneBV) wTerm) (v0W hSum1 (by v0r) (by v0r))
          (v0Cut1 (zeroAbove oneBV .one wTerm) (v0W (v0_zeroAbove_oneBV wTerm) (by v0r) (by v0r))
            (v0Cut1 (zeroAbove (binSumBV A oneBV) .one wTerm)
              (v0W (v0_zeroAbove_congr oneBV (binSumBV A oneBV) .one wTerm) (by v0r) (by v0r))
              (v0Cut1 (.le .one (.add rTerm .one))
                (v0A1 (.eq rTerm .zero) (.le .one (.add rTerm .one)) rfl rfl
                  fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                (v0W (v0_zeroAbove_mono (binSumBV A oneBV) .one (.add rTerm .one) wTerm)
                  (by v0r) (by v0r)))))))
    (v0Cut1 (zeroAbove oneBV .one wTerm) (v0W (v0_zeroAbove_oneBV wTerm) (by v0r) (by v0r))
      (v0Cut1 (zeroAbove oneBV rTerm wTerm)
        (v0W (v0_zeroAbove_mono oneBV .one rTerm wTerm) (by v0r) (by v0r))
        (v0W (v0_zeroAbove_binSum A oneBV rTerm wTerm) (by v0r) (by v0r))))

/-- Congruence of `binLeForm` with respect to bitwise equality `binEqForm`. -/
def v0_binEq_binLe_congr (A₁ A₂ B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm, binEqForm B₁ B₂ wTerm]
      [(binLeForm A₁ B₁ wTerm).iff (binLeForm A₂ B₂ wTerm)] :=
  v0Cut1 (binEqForm (negBV B₁) (negBV B₂) wTerm)
    (v0W (v0_binEq_intro (negBV B₁) (negBV B₂) wTerm [binEqForm B₁ B₂ wTerm] [] fun k _ =>
      v0Cut1 _ (v0W (v0_binEq_at B₁ B₂ wTerm (.var k)) (by v0r) (by v0r))
        (v0W (buildV0ExtTT (v0EnvOf [B₁.bitAt (.var k), B₂.bitAt (.var k)]) 2
          [.iff (.atom 0) (.atom 1)] [.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl) (by v0r) (by v0r)))
      (by v0r) (by v0r))
    (v0Cut1 (.le wTerm wTerm)
      (v0ATrue (.le wTerm wTerm) rfl fun _ _ => by simp [satArithAtom])
      (v0Cut1 _ (v0W (v0_binEq_carry_congr A₁ A₂ (negBV B₁) (negBV B₂) wTerm wTerm) (by v0r) (by v0r))
        (v0W (buildV0ExtTT (v0EnvOf [carryForm A₁ (negBV B₁) wTerm, carryForm A₂ (negBV B₂) wTerm]) 2
          [.iff (.atom 0) (.atom 1)] [.iff (.neg (.atom 0)) (.neg (.atom 1))] rfl)
          (by v0r) (by dsimp only [binLeForm]; v0r))))

/-- Left-hand substitution along `binEqForm` in `binLeForm`. -/
def v0_binLe_congr_left (A₁ A₂ B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm A₁ A₂ wTerm, binLeForm A₁ B wTerm] [binLeForm A₂ B wTerm] :=
  v0Cut1 (binEqForm B B wTerm) (v0W (v0_binEq_refl B wTerm) (by v0r) (by v0r))
    (v0Cut1 _ (v0W (v0_binEq_binLe_congr A₁ A₂ B B wTerm) (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [binLeForm A₁ B wTerm, binLeForm A₂ B wTerm]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)))

/-- Right-hand substitution along `binEqForm` in `binLeForm`. -/
def v0_binLe_congr_right (A B₁ B₂ : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [binEqForm B₁ B₂ wTerm, binLeForm A B₁ wTerm] [binLeForm A B₂ wTerm] :=
  v0Cut1 (binEqForm A A wTerm) (v0W (v0_binEq_refl A wTerm) (by v0r) (by v0r))
    (v0Cut1 _ (v0W (v0_binEq_binLe_congr A A B₁ B₂ wTerm) (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [binLeForm A B₁ wTerm, binLeForm A B₂ wTerm]) 2
        [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r)))

private def v0_numOnes_step_sum (X U : Nat) (nTerm wTerm t : NumTerm) :
    V0ExtProof [numOnesForm X U nTerm wTerm, .lt t nTerm]
      [.and
        (.imp (.neg (.mem t X)) (binEqForm (rowBV U (.add t .one) wTerm) (rowBV U t wTerm) wTerm))
        (.imp (.mem t X) (binEqForm (rowBV U (.add t .one) wTerm) (binSumBV (rowBV U t wTerm) oneBV) wTerm))] := by
  let iv := max nTerm.maxVar wTerm.maxVar + 1
  let body (s : NumTerm) :=
    SigmaB0Form.and
      (.imp (.neg (.mem s X)) (binEqForm (rowBV U (.add s .one) wTerm) (rowBV U s wTerm) wTerm))
      (.imp (.mem s X) (binSuccForm (rowBV U s wTerm) (rowBV U (.add s .one) wTerm) wTerm))
  have hsh : SameArithShapeEnv [] (updateEnv NumTerm.var iv t) NumTerm.var (body (.var iv)) (body t) := by
    let s1 := updateEnv NumTerm.var iv t
    have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L wTerm = wTerm.evalLen ρ L :=
      fun ρ L _ => evalSub_upd1_fresh iv (t := wTerm) (by dsimp only [iv]; omega) t ρ L
    have h0 := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U (.var iv) t wTerm wTerm
      (fun _ _ _ => by dsimp only [iv, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]) hw
    have h1 := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var)
      U (.add (.var iv) .one) (.add t .one) wTerm wTerm
      (fun _ _ _ => by dsimp only [iv, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]) hw
    let k1 := max (max (rowBV U (.var iv) wTerm).boundVar
      (rowBV U (.add (.var iv) .one) wTerm).boundVar) wTerm.maxVar + 1
    let k2 := max (max (rowBV U t wTerm).boundVar
      (rowBV U (.add t .one) wTerm).boundVar) wTerm.maxVar + 1
    have hsucc : SameArithShapeEnv [] s1 NumTerm.var
        (binSuccForm (rowBV U (.var iv) wTerm) (rowBV U (.add (.var iv) .one) wTerm) wTerm)
        (binSuccForm (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm) := by
      refine ⟨hw, fun sk => ?_⟩
      have hb1 := h1 (updateEnv s1 k1 sk) (updateEnv NumTerm.var k2 sk) (.var k1) (.var k2)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k1]; omega)])
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k2]; omega)])
        (fun _ _ _ => by dsimp only [k1, k2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
      have ha1 := h0 (updateEnv s1 k1 sk) (updateEnv NumTerm.var k2 sk) (.var k1) (.var k2)
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k1]; omega)])
        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [k2]; omega)])
        (fun _ _ _ => by dsimp only [k1, k2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
      have hall : SameArithShapeEnv [] (updateEnv s1 k1 sk) (updateEnv NumTerm.var k2 sk)
          (.bAll (k1 + 1) (.var k1) ((rowBV U (.var iv) wTerm).bitAt (.var (k1 + 1))))
          (.bAll (k2 + 1) (.var k2) ((rowBV U t wTerm).bitAt (.var (k2 + 1)))) :=
        ⟨fun _ _ _ => by dsimp only [k1, k2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same],
          fun sj => h0 _ _ (.var (k1 + 1)) (.var (k2 + 1))
            (fun y hy _ _ _ => by
              rw [updateEnv_ne _ _ (by dsimp only [k1]; omega), updateEnv_ne _ _ (by dsimp only [k1]; omega)])
            (fun y hy _ _ _ => by
              rw [updateEnv_ne _ _ (by dsimp only [k2]; omega), updateEnv_ne _ _ (by dsimp only [k2]; omega)])
            (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩
      exact ⟨⟨hb1, ⟨⟨ha1, hall⟩, ⟨ha1, hall⟩⟩⟩, ⟨⟨⟨ha1, hall⟩, ⟨ha1, hall⟩⟩, hb1⟩⟩
    exact ⟨⟨⟨rfl, fun _ _ _ => by dsimp only [iv, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩,
        sameArithShapeEnv_binEq2 h1 h0 hw⟩,
      ⟨⟨rfl, fun _ _ _ => by dsimp only [iv, s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩, hsucc⟩⟩
  have hat : V0ExtProof [numOnesForm X U nTerm wTerm, .lt t nTerm] [body t] :=
    v0AndL (binEqForm (rowBV U .zero wTerm) zeroBV wTerm) (.bAll iv nTerm (body (.var iv)))
      (v0W (v0BAllUse iv nTerm t
        (Γ := [binEqForm (rowBV U .zero wTerm) zeroBV wTerm, .lt t nTerm]) (Δ := [body t])
        (body (.var iv)) (body t) hsh
        (v0W (.ax (.lt t nTerm)) (by v0r) (by v0r)) (v0W (.ax (body t)) (by v0r) (by v0r)))
        (by v0r) (by v0r))
  exact v0Cut1 (body t) hat
    (v0Cut1 _ (v0W (v0_binSum_one_iff_succ (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm)
        (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf [.mem t X,
          binEqForm (rowBV U (.add t .one) wTerm) (rowBV U t wTerm) wTerm,
          binSuccForm (rowBV U t wTerm) (rowBV U (.add t .one) wTerm) wTerm,
          binEqForm (rowBV U (.add t .one) wTerm) (binSumBV (rowBV U t wTerm) oneBV) wTerm]) 4
        [.and (.imp (.neg (.atom 0)) (.atom 1)) (.imp (.atom 0) (.atom 2)), .iff (.atom 2) (.atom 3)]
        [.and (.imp (.neg (.atom 0)) (.atom 1)) (.imp (.atom 0) (.atom 3))] rfl) (by v0r) (by v0r)))

/-- `V⁰` proves every prefix row `rTerm ≤ nTerm` of `numOnesForm` has `zeroAbove ... rTerm wTerm`. -/
def v0_numOnes_zeroAbove (X U : Nat) (nTerm wTerm rTerm : NumTerm) :
    V0ExtProof [numOnesForm X U nTerm wTerm, .le rTerm nTerm]
      [zeroAbove (rowBV U rTerm wTerm) rTerm wTerm] := by
  let rv := max nTerm.maxVar wTerm.maxVar + 1
  have hind : V0ExtProof [numOnesForm X U nTerm wTerm]
      [.imp (.le rTerm nTerm) (zeroAbove (rowBV U rTerm wTerm) rTerm wTerm)] :=
    v0IndClean rv (fun t => .imp (.le t nTerm) (zeroAbove (rowBV U t wTerm) t wTerm)) rTerm
      (fun s => by
        let s1 := updateEnv NumTerm.var rv s
        have hn : ∀ ρ L, evalSub s1 ρ L nTerm = nTerm.evalLen ρ L :=
          fun ρ L => evalSub_upd1_fresh rv (t := nTerm) (by dsimp only [rv]; omega) s ρ L
        have hw : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L wTerm = wTerm.evalLen ρ L :=
          fun ρ L _ => evalSub_upd1_fresh rv (t := wTerm) (by dsimp only [rv]; omega) s ρ L
        have ht : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var rv) = evalSub NumTerm.var ρ L s :=
          fun _ _ _ => by dsimp only [s1]; rw [evalSub_atVar, updateEnv_same, evalSub_var]
        exact ⟨fun ρ L hC => by
            change (evalSub s1 ρ L (.var rv) ≤ evalSub s1 ρ L nTerm) ↔
              (evalSub NumTerm.var ρ L s ≤ evalSub NumTerm.var ρ L nTerm)
            rw [ht ρ L hC, hn ρ L, evalSub_id nTerm],
          sameArithShapeEnv_zeroAbove (sameBVEnv_rowBV U (.var rv) s wTerm wTerm ht hw) ht hw⟩)
      (v0ImpR _ _
        (v0Cut1 _ (v0W (v0AndL _ _ (v0W (.ax (binEqForm (rowBV U .zero wTerm) zeroBV wTerm))
            (by v0r) (by v0r))) (by v0r) (by v0r))
          (v0Cut1 _ (v0W (v0_binEq_symm (rowBV U .zero wTerm) zeroBV wTerm) (by v0r) (by v0r))
            (v0Cut1 _ (v0W (v0_zeroAbove_zeroBV wTerm) (by v0r) (by v0r))
              (v0W (v0_zeroAbove_congr zeroBV (rowBV U .zero wTerm) .zero wTerm) (by v0r) (by v0r))))))
      (fun z _ => v0ImpR _ _
        (v0Cut1 (.le (.var z) nTerm)
          (v0A1 (.le (.add (.var z) .one) nTerm) (.le (.var z) nTerm) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0Cut1 (.lt (.var z) nTerm)
            (v0A1 (.le (.add (.var z) .one) nTerm) (.lt (.var z) nTerm) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (v0Cut1 (zeroAbove (rowBV U (.var z) wTerm) (.var z) wTerm)
              (v0W (buildV0ExtTT (v0EnvOf [.le (.var z) nTerm,
                  zeroAbove (rowBV U (.var z) wTerm) (.var z) wTerm]) 2
                [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))
              (v0Cut1 _ (v0W (v0_numOnes_step_sum X U nTerm wTerm (.var z)) (by v0r) (by v0r))
                (v0AndL _ _
                  (v0CaseSplit (.mem (.var z) X)
                    (v0Cut1 (binEqForm (rowBV U (.add (.var z) .one) wTerm)
                        (binSumBV (rowBV U (.var z) wTerm) oneBV) wTerm)
                      (v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) X,
                          binEqForm (rowBV U (.add (.var z) .one) wTerm)
                            (binSumBV (rowBV U (.var z) wTerm) oneBV) wTerm]) 2
                        [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))
                      (v0Cut1 (binEqForm (binSumBV (rowBV U (.var z) wTerm) oneBV)
                          (rowBV U (.add (.var z) .one) wTerm) wTerm)
                        (v0W (v0_binEq_symm (rowBV U (.add (.var z) .one) wTerm)
                          (binSumBV (rowBV U (.var z) wTerm) oneBV) wTerm) (by v0r) (by v0r))
                        (v0Cut1 (zeroAbove (binSumBV (rowBV U (.var z) wTerm) oneBV)
                            (.add (.var z) .one) wTerm)
                          (v0W (v0_zeroAbove_add_one (rowBV U (.var z) wTerm) (.var z) wTerm)
                            (by v0r) (by v0r))
                          (v0W (v0_zeroAbove_congr (binSumBV (rowBV U (.var z) wTerm) oneBV)
                            (rowBV U (.add (.var z) .one) wTerm) (.add (.var z) .one) wTerm)
                            (by v0r) (by v0r)))))
                    (v0Cut1 (binEqForm (rowBV U (.add (.var z) .one) wTerm)
                        (rowBV U (.var z) wTerm) wTerm)
                      (v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) X,
                          binEqForm (rowBV U (.add (.var z) .one) wTerm)
                            (rowBV U (.var z) wTerm) wTerm]) 2
                        [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl)
                        (by v0r) (by v0r))
                      (v0Cut1 (binEqForm (rowBV U (.var z) wTerm)
                          (rowBV U (.add (.var z) .one) wTerm) wTerm)
                        (v0W (v0_binEq_symm (rowBV U (.add (.var z) .one) wTerm)
                          (rowBV U (.var z) wTerm) wTerm) (by v0r) (by v0r))
                        (v0Cut1 (.le (.var z) (.add (.var z) .one))
                          (v0ATrue (.le (.var z) (.add (.var z) .one)) rfl
                            fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
                          (v0Cut1 (zeroAbove (rowBV U (.var z) wTerm) (.add (.var z) .one) wTerm)
                            (v0W (v0_zeroAbove_mono (rowBV U (.var z) wTerm) (.var z)
                              (.add (.var z) .one) wTerm) (by v0r) (by v0r))
                            (v0W (v0_zeroAbove_congr (rowBV U (.var z) wTerm)
                              (rowBV U (.add (.var z) .one) wTerm) (.add (.var z) .one) wTerm)
                              (by v0r) (by v0r)))))))))))))
  exact v0Cut1 _ (v0W hind (by v0r) (by v0r))
    (v0W (buildV0ExtTT (v0EnvOf [.le rTerm nTerm, zeroAbove (rowBV U rTerm wTerm) rTerm wTerm]) 2
      [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))

/-- Helper: from `A₁ = A₂ + 1`, `C₁ = C₂ + 1`, and `A₂ + B = C₂ + D`, derive `A₁ + B = C₁ + D`. -/
private def v0_binEq_add_one_step (A₁ A₂ B C₁ C₂ D : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof
      [binEqForm A₁ (binSumBV A₂ oneBV) wTerm,
       binEqForm C₁ (binSumBV C₂ oneBV) wTerm,
       binEqForm (binSumBV A₂ B) (binSumBV C₂ D) wTerm]
      [binEqForm (binSumBV A₁ B) (binSumBV C₁ D) wTerm] := by
  let S₁ := binSumBV A₁ B; let S₂ := binSumBV (binSumBV A₂ oneBV) B
  let S₃ := binSumBV A₂ (binSumBV oneBV B); let S₄ := binSumBV A₂ (binSumBV B oneBV)
  let S₅ := binSumBV (binSumBV A₂ B) oneBV; let S₆ := binSumBV (binSumBV C₂ D) oneBV
  let S₇ := binSumBV C₂ (binSumBV D oneBV); let S₈ := binSumBV C₂ (binSumBV oneBV D)
  let S₉ := binSumBV (binSumBV C₂ oneBV) D; let S₁₀ := binSumBV C₁ D
  have hB := v0_binEq_refl B wTerm; have hD := v0_binEq_refl D wTerm
  have hA₂ := v0_binEq_refl A₂ wTerm; have hC₂ := v0_binEq_refl C₂ wTerm
  have h1 := v0_binEq_refl oneBV wTerm
  have e12 : V0ExtProof [binEqForm A₁ (binSumBV A₂ oneBV) wTerm] [binEqForm S₁ S₂ wTerm] :=
    v0Cut0 (binEqForm B B wTerm) hB
      (v0W (v0_binEq_binSum_congr A₁ (binSumBV A₂ oneBV) B B wTerm) (by v0r) (by v0r))
  have e23 := v0_binSum_assoc A₂ oneBV B wTerm
  have e34 : V0ExtProof [] [binEqForm S₃ S₄ wTerm] :=
    v0Cut0 (binEqForm A₂ A₂ wTerm) hA₂
      (v0Cut0 (binEqForm (binSumBV oneBV B) (binSumBV B oneBV) wTerm) (v0_binSum_comm oneBV B wTerm)
        (v0W (v0_binEq_binSum_congr A₂ A₂ (binSumBV oneBV B) (binSumBV B oneBV) wTerm) (by v0r) (by v0r)))
  have e45 : V0ExtProof [] [binEqForm S₄ S₅ wTerm] :=
    v0Cut0 (binEqForm S₅ S₄ wTerm) (v0_binSum_assoc A₂ B oneBV wTerm)
      (v0W (v0_binEq_symm S₅ S₄ wTerm) (by v0r) (by v0r))
  have e56 : V0ExtProof [binEqForm (binSumBV A₂ B) (binSumBV C₂ D) wTerm] [binEqForm S₅ S₆ wTerm] :=
    v0Cut0 (binEqForm oneBV oneBV wTerm) h1
      (v0W (v0_binEq_binSum_congr (binSumBV A₂ B) (binSumBV C₂ D) oneBV oneBV wTerm) (by v0r) (by v0r))
  have e67 := v0_binSum_assoc C₂ D oneBV wTerm
  have e78 : V0ExtProof [] [binEqForm S₇ S₈ wTerm] :=
    v0Cut0 (binEqForm C₂ C₂ wTerm) hC₂
      (v0Cut0 (binEqForm (binSumBV D oneBV) (binSumBV oneBV D) wTerm) (v0_binSum_comm D oneBV wTerm)
        (v0W (v0_binEq_binSum_congr C₂ C₂ (binSumBV D oneBV) (binSumBV oneBV D) wTerm) (by v0r) (by v0r)))
  have e89 : V0ExtProof [] [binEqForm S₈ S₉ wTerm] :=
    v0Cut0 (binEqForm S₉ S₈ wTerm) (v0_binSum_assoc C₂ oneBV D wTerm)
      (v0W (v0_binEq_symm S₉ S₈ wTerm) (by v0r) (by v0r))
  have e90 : V0ExtProof [binEqForm C₁ (binSumBV C₂ oneBV) wTerm] [binEqForm S₉ S₁₀ wTerm] :=
    v0Cut0 (binEqForm D D wTerm) hD (v0Cut1 (binEqForm (binSumBV C₂ oneBV) C₁ wTerm)
      (v0W (v0_binEq_symm C₁ (binSumBV C₂ oneBV) wTerm) (by v0r) (by v0r))
      (v0W (v0_binEq_binSum_congr (binSumBV C₂ oneBV) C₁ D D wTerm) (by v0r) (by v0r)))
  let G := [binEqForm A₁ (binSumBV A₂ oneBV) wTerm, binEqForm C₁ (binSumBV C₂ oneBV) wTerm,
    binEqForm (binSumBV A₂ B) (binSumBV C₂ D) wTerm]
  have t1 : V0ExtProof G [binEqForm S₁ S₃ wTerm] :=
    v0Cut1 (binEqForm S₁ S₂ wTerm) (v0W e12 (by v0r) (by v0r))
      (v0Cut0 (binEqForm S₂ S₃ wTerm) e23 (v0W (v0_binEq_trans S₁ S₂ S₃ wTerm) (by v0r) (by v0r)))
  have t2 : V0ExtProof G [binEqForm S₁ S₄ wTerm] :=
    v0Cut1 (binEqForm S₁ S₃ wTerm) (v0W t1 (by v0r) (by v0r))
      (v0Cut0 (binEqForm S₃ S₄ wTerm) e34 (v0W (v0_binEq_trans S₁ S₃ S₄ wTerm) (by v0r) (by v0r)))
  have t3 : V0ExtProof G [binEqForm S₁ S₅ wTerm] :=
    v0Cut1 (binEqForm S₁ S₄ wTerm) (v0W t2 (by v0r) (by v0r))
      (v0Cut0 (binEqForm S₄ S₅ wTerm) e45 (v0W (v0_binEq_trans S₁ S₄ S₅ wTerm) (by v0r) (by v0r)))
  have t4 : V0ExtProof G [binEqForm S₁ S₆ wTerm] :=
    v0Cut1 (binEqForm S₁ S₅ wTerm) (v0W t3 (by v0r) (by v0r))
      (v0Cut1 (binEqForm S₅ S₆ wTerm) (v0W e56 (by v0r) (by v0r))
        (v0W (v0_binEq_trans S₁ S₅ S₆ wTerm) (by v0r) (by v0r)))
  have t5 : V0ExtProof G [binEqForm S₁ S₇ wTerm] :=
    v0Cut1 (binEqForm S₁ S₆ wTerm) (v0W t4 (by v0r) (by v0r))
      (v0Cut0 (binEqForm S₆ S₇ wTerm) e67 (v0W (v0_binEq_trans S₁ S₆ S₇ wTerm) (by v0r) (by v0r)))
  have t6 : V0ExtProof G [binEqForm S₁ S₈ wTerm] :=
    v0Cut1 (binEqForm S₁ S₇ wTerm) (v0W t5 (by v0r) (by v0r))
      (v0Cut0 (binEqForm S₇ S₈ wTerm) e78 (v0W (v0_binEq_trans S₁ S₇ S₈ wTerm) (by v0r) (by v0r)))
  have t7 : V0ExtProof G [binEqForm S₁ S₉ wTerm] :=
    v0Cut1 (binEqForm S₁ S₈ wTerm) (v0W t6 (by v0r) (by v0r))
      (v0Cut0 (binEqForm S₈ S₉ wTerm) e89 (v0W (v0_binEq_trans S₁ S₈ S₉ wTerm) (by v0r) (by v0r)))
  exact v0Cut1 (binEqForm S₁ S₉ wTerm) (v0W t7 (by v0r) (by v0r))
    (v0Cut1 (binEqForm S₉ S₁₀ wTerm) (v0W e90 (by v0r) (by v0r))
      (v0W (v0_binEq_trans S₁ S₉ S₁₀ wTerm) (by v0r) (by v0r)))

/-- Helper: from `A₁ = A₂`, `C₁ = C₂`, and `A₂ + B = C₂ + D`, derive `A₁ + B = C₁ + D`. -/
private def v0_binEq_unchanged_step (A₁ A₂ B C₁ C₂ D : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof
      [binEqForm A₁ A₂ wTerm, binEqForm C₁ C₂ wTerm,
       binEqForm (binSumBV A₂ B) (binSumBV C₂ D) wTerm]
      [binEqForm (binSumBV A₁ B) (binSumBV C₁ D) wTerm] :=
  v0Cut1 (binEqForm B B wTerm) (v0W (v0_binEq_refl B wTerm) (by v0r) (by v0r))
    (v0Cut1 (binEqForm D D wTerm) (v0W (v0_binEq_refl D wTerm) (by v0r) (by v0r))
      (v0Cut1 (binEqForm (binSumBV A₁ B) (binSumBV A₂ B) wTerm)
        (v0W (v0_binEq_binSum_congr A₁ A₂ B B wTerm) (by v0r) (by v0r))
        (v0Cut1 (binEqForm (binSumBV C₂ D) (binSumBV C₁ D) wTerm)
          (v0Cut1 (binEqForm C₂ C₁ wTerm) (v0W (v0_binEq_symm C₁ C₂ wTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_binSum_congr C₂ C₁ D D wTerm) (by v0r) (by v0r)))
          (v0Cut1 (binEqForm (binSumBV A₁ B) (binSumBV C₂ D) wTerm)
            (v0W (v0_binEq_trans (binSumBV A₁ B) (binSumBV A₂ B) (binSumBV C₂ D) wTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_trans (binSumBV A₁ B) (binSumBV C₂ D) (binSumBV C₁ D) wTerm) (by v0r) (by v0r))))))

/-- `V⁰` proves two equal-length `NUMONES` slices have equal cumulative sums:
`row(U₁, a + L) + row(U₂, b) = row(U₂, b + L) + row(U₁, a)`. -/
def v0_numOnes_slice_sum_eq (X₁ U₁ : Nat) (n₁ : NumTerm) (X₂ U₂ : Nat)
    (n₂ a b lenTerm wTerm : NumTerm) :
    let jv := max (max a.maxVar b.maxVar) (max (max n₁.maxVar n₂.maxVar) (max lenTerm.maxVar wTerm.maxVar)) + 1
    V0ExtProof
      [numOnesForm X₁ U₁ n₁ wTerm, numOnesForm X₂ U₂ n₂ wTerm,
       .le (.add a lenTerm) n₁, .le (.add b lenTerm) n₂,
       .bAll jv lenTerm (.iff (.mem (.add a (.var jv)) X₁) (.mem (.add b (.var jv)) X₂))]
      [binEqForm
        (binSumBV (rowBV U₁ (.add a lenTerm) wTerm) (rowBV U₂ b wTerm))
        (binSumBV (rowBV U₂ (.add b lenTerm) wTerm) (rowBV U₁ a wTerm)) wTerm] := by
  let jv := max (max a.maxVar b.maxVar) (max (max n₁.maxVar n₂.maxVar) (max lenTerm.maxVar wTerm.maxVar)) + 1
  let eqAll := SigmaB0Form.bAll jv lenTerm (.iff (.mem (.add a (.var jv)) X₁) (.mem (.add b (.var jv)) X₂))
  let mkP (s : NumTerm) := SigmaB0Form.imp (.le s lenTerm)
    (binEqForm
      (binSumBV (rowBV U₁ (.add a s) wTerm) (rowBV U₂ b wTerm))
      (binSumBV (rowBV U₂ (.add b s) wTerm) (rowBV U₁ a wTerm)) wTerm)
  have hsh : ∀ s, SameArithShapeEnv [] (updateEnv NumTerm.var jv s) NumTerm.var (mkP (.var jv)) (mkP s) := by
    intro s; let s1 := updateEnv NumTerm.var jv s
    have hfr : ∀ (t : NumTerm), t.maxVar < jv → ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L t = t.evalLen ρ L :=
      fun t ht ρ L _ => evalSub_upd1_fresh jv (t := t) ht s ρ L
    have hsj : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var jv) = evalSub NumTerm.var ρ L s :=
      fun _ _ _ => by dsimp only [s1]; rw [evalSub_atVar, updateEnv_same, evalSub_var]
    have ha := hfr a (by dsimp only [jv]; omega); have hb := hfr b (by dsimp only [jv]; omega)
    have hl := hfr lenTerm (by dsimp only [jv]; omega); have hw := hfr wTerm (by dsimp only [jv]; omega)
    have hw' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L wTerm = evalSub NumTerm.var ρ L wTerm :=
      fun ρ L hC => by rw [hw ρ L hC, evalSub_id wTerm]
    have hA := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U₁ (.add a (.var jv)) (.add a s) wTerm wTerm
      (fun ρ L hC => by
        show evalSub s1 ρ L a + evalSub s1 ρ L (.var jv) = evalSub NumTerm.var ρ L a + evalSub NumTerm.var ρ L s
        exact congrArg₂ (· + ·) (by rw [ha ρ L hC, evalSub_id a]) (hsj ρ L hC)) hw'
    have hB := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U₂ b b wTerm wTerm
      (fun ρ L hC => by rw [hb ρ L hC, evalSub_id b]) hw'
    have hC := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U₂ (.add b (.var jv)) (.add b s) wTerm wTerm
      (fun ρ L hC => by
        show evalSub s1 ρ L b + evalSub s1 ρ L (.var jv) = evalSub NumTerm.var ρ L b + evalSub NumTerm.var ρ L s
        exact congrArg₂ (· + ·) (by rw [hb ρ L hC, evalSub_id b]) (hsj ρ L hC)) hw'
    have hD := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U₁ a a wTerm wTerm
      (fun ρ L hC => by rw [ha ρ L hC, evalSub_id a]) hw'
    exact ⟨fun ρ L hC => by
        change (evalSub s1 ρ L (.var jv) ≤ evalSub s1 ρ L lenTerm) ↔
          (evalSub NumTerm.var ρ L s ≤ evalSub NumTerm.var ρ L lenTerm)
        rw [hsj ρ L hC, hl ρ L hC, evalSub_id lenTerm],
      sameArithShapeEnv_binEq2 (sameBVEnv_binSumBV hA hB) (sameBVEnv_binSumBV hC hD) hw⟩
  have hind : V0ExtProof [numOnesForm X₁ U₁ n₁ wTerm, numOnesForm X₂ U₂ n₂ wTerm,
      .le (.add a lenTerm) n₁, .le (.add b lenTerm) n₂, eqAll] [mkP lenTerm] := by
    refine v0IndClean jv mkP lenTerm hsh ?_ ?_
    · refine v0ImpR _ _ ?_
      have h1 := v0_binEq_binSum_congr (rowBV U₁ (.add a .zero) wTerm) (rowBV U₁ a wTerm)
        (rowBV U₂ b wTerm) (rowBV U₂ b wTerm) wTerm
      have hr1 : V0ExtProof [] [binEqForm (rowBV U₁ (.add a .zero) wTerm) (rowBV U₁ a wTerm) wTerm] :=
        v0_binEq_intro (rowBV U₁ (.add a .zero) wTerm) (rowBV U₁ a wTerm) wTerm [] [] fun k _ =>
          v0Cut1 (.eq (.add (.mul (.add a .zero) wTerm) (.var k)) (.add (.mul a wTerm) (.var k)))
            (v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
            (v0W (v0_memCong_iff _ _ U₁) (by v0r) (by v0r))
      have hr2 : V0ExtProof [] [binEqForm (rowBV U₂ (.add b .zero) wTerm) (rowBV U₂ b wTerm) wTerm] :=
        v0_binEq_intro (rowBV U₂ (.add b .zero) wTerm) (rowBV U₂ b wTerm) wTerm [] [] fun k _ =>
          v0Cut1 (.eq (.add (.mul (.add b .zero) wTerm) (.var k)) (.add (.mul b wTerm) (.var k)))
            (v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
            (v0W (v0_memCong_iff _ _ U₂) (by v0r) (by v0r))
      have h2 := v0_binEq_binSum_congr (rowBV U₂ (.add b .zero) wTerm) (rowBV U₂ b wTerm)
        (rowBV U₁ a wTerm) (rowBV U₁ a wTerm) wTerm
      exact v0Cut0 _ hr1 (v0Cut0 _ hr2
        (v0Cut1 (binEqForm (rowBV U₂ b wTerm) (rowBV U₂ b wTerm) wTerm) (v0W (v0_binEq_refl _ wTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (rowBV U₁ a wTerm) (rowBV U₁ a wTerm) wTerm)
            (v0W (v0_binEq_refl _ wTerm) (by v0r) (by v0r))
            (v0Cut1 (binEqForm (binSumBV (rowBV U₁ (.add a .zero) wTerm) (rowBV U₂ b wTerm))
                (binSumBV (rowBV U₁ a wTerm) (rowBV U₂ b wTerm)) wTerm) (v0W h1 (by v0r) (by v0r))
              (v0Cut1 (binEqForm (binSumBV (rowBV U₁ a wTerm) (rowBV U₂ b wTerm))
                  (binSumBV (rowBV U₂ b wTerm) (rowBV U₁ a wTerm)) wTerm)
                (v0W (v0_binSum_comm (rowBV U₁ a wTerm) (rowBV U₂ b wTerm) wTerm) (by v0r) (by v0r))
                (v0Cut1 (binEqForm (binSumBV (rowBV U₂ (.add b .zero) wTerm) (rowBV U₁ a wTerm))
                    (binSumBV (rowBV U₂ b wTerm) (rowBV U₁ a wTerm)) wTerm) (v0W h2 (by v0r) (by v0r))
                  (v0Cut1 (binEqForm (binSumBV (rowBV U₂ b wTerm) (rowBV U₁ a wTerm))
                      (binSumBV (rowBV U₂ (.add b .zero) wTerm) (rowBV U₁ a wTerm)) wTerm)
                    (v0W (v0_binEq_symm _ _ wTerm) (by v0r) (by v0r))
                    (v0Cut1 (binEqForm (binSumBV (rowBV U₁ (.add a .zero) wTerm) (rowBV U₂ b wTerm))
                        (binSumBV (rowBV U₂ b wTerm) (rowBV U₁ a wTerm)) wTerm)
                      (v0W (v0_binEq_trans (binSumBV (rowBV U₁ (.add a .zero) wTerm) (rowBV U₂ b wTerm))
                        (binSumBV (rowBV U₁ a wTerm) (rowBV U₂ b wTerm))
                        (binSumBV (rowBV U₂ b wTerm) (rowBV U₁ a wTerm)) wTerm) (by v0r) (by v0r))
                      (v0W (v0_binEq_trans (binSumBV (rowBV U₁ (.add a .zero) wTerm) (rowBV U₂ b wTerm))
                        (binSumBV (rowBV U₂ b wTerm) (rowBV U₁ a wTerm))
                        (binSumBV (rowBV U₂ (.add b .zero) wTerm) (rowBV U₁ a wTerm)) wTerm) (by v0r) (by v0r))))))))))
    · intro z _; refine v0ImpR _ _ ?_
      have hz_le : V0ExtProof [.le (.add (.var z) .one) lenTerm] [.le (.var z) lenTerm] :=
        v0A1 (.le (.add (.var z) .one) lenTerm) (.le (.var z) lenTerm) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have hz_lt : V0ExtProof [.le (.add (.var z) .one) lenTerm] [.lt (.var z) lenTerm] :=
        v0A1 (.le (.add (.var z) .one) lenTerm) (.lt (.var z) lenTerm) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have ha_lt : V0ExtProof [.lt (.var z) lenTerm, .le (.add a lenTerm) n₁] [.lt (.add a (.var z)) n₁] :=
        v0A2 (.lt (.var z) lenTerm) (.le (.add a lenTerm) n₁) (.lt (.add a (.var z)) n₁) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      have hb_lt : V0ExtProof [.lt (.var z) lenTerm, .le (.add b lenTerm) n₂] [.lt (.add b (.var z)) n₂] :=
        v0A2 (.lt (.var z) lenTerm) (.le (.add b lenTerm) n₂) (.lt (.add b (.var z)) n₂) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      let az1 := NumTerm.add a (.add (.var z) .one)
      let bz1 := NumTerm.add b (.add (.var z) .one)
      let az_1 := NumTerm.add (.add a (.var z)) .one
      let bz_1 := NumTerm.add (.add b (.var z)) .one
      have h_az : V0ExtProof [] [binEqForm (rowBV U₁ az1 wTerm) (rowBV U₁ az_1 wTerm) wTerm] :=
        v0_binEq_intro _ _ wTerm [] [] fun k _ =>
          v0Cut1 (.eq (.add (.mul az1 wTerm) (.var k)) (.add (.mul az_1 wTerm) (.var k)))
            (v0ATrue _ rfl fun _ _ => by
              dsimp only [az1, az_1, satArithAtom, NumTerm.evalLen]
              exact decide_eq_true (by rw [Nat.add_assoc]))
            (v0W (v0_memCong_iff _ _ U₁) (by v0r) (by v0r))
      have h_bz : V0ExtProof [] [binEqForm (rowBV U₂ bz1 wTerm) (rowBV U₂ bz_1 wTerm) wTerm] :=
        v0_binEq_intro _ _ wTerm [] [] fun k _ =>
          v0Cut1 (.eq (.add (.mul bz1 wTerm) (.var k)) (.add (.mul bz_1 wTerm) (.var k)))
            (v0ATrue _ rfl fun _ _ => by
              dsimp only [bz1, bz_1, satArithAtom, NumTerm.evalLen]
              exact decide_eq_true (by rw [Nat.add_assoc]))
            (v0W (v0_memCong_iff _ _ U₂) (by v0r) (by v0r))
      have hiff_X : V0ExtProof [eqAll, .lt (.var z) lenTerm]
          [SigmaB0Form.iff (.mem (.add a (.var z)) X₁) (.mem (.add b (.var z)) X₂)] :=
        v0W (v0BAllUse jv lenTerm (.var z)
          (Γ := [.lt (.var z) lenTerm])
          (Δ := [SigmaB0Form.iff (.mem (.add a (.var z)) X₁) (.mem (.add b (.var z)) X₂)])
          (SigmaB0Form.iff (.mem (.add a (.var jv)) X₁) (.mem (.add b (.var jv)) X₂))
          (SigmaB0Form.iff (.mem (.add a (.var z)) X₁) (.mem (.add b (.var z)) X₂))
          (by
            let s1 := updateEnv NumTerm.var jv (.var z)
            have ha := fun ρ L (_ : satArithList [] ρ L) =>
              evalSub_upd1_fresh jv (t := a) (by dsimp only [jv]; omega) (.var z) ρ L
            have hb := fun ρ L (_ : satArithList [] ρ L) =>
              evalSub_upd1_fresh jv (t := b) (by dsimp only [jv]; omega) (.var z) ρ L
            have hsj : ∀ ρ L, evalSub s1 ρ L (.var jv) = evalSub NumTerm.var ρ L (.var z) := fun _ _ => by
              dsimp only [s1]; rw [evalSub_atVar, updateEnv_same]; rfl
            have shA : SameArithShapeEnv [] s1 NumTerm.var
                (.mem (.add a (.var jv)) X₁) (.mem (.add a (.var z)) X₁) :=
              ⟨rfl, fun ρ L hC => by
                show evalSub s1 ρ L a + evalSub s1 ρ L (.var jv) =
                  evalSub NumTerm.var ρ L a + evalSub NumTerm.var ρ L (.var z)
                exact congrArg₂ (· + ·) (by rw [ha ρ L hC, evalSub_id a]) (hsj ρ L)⟩
            have shB : SameArithShapeEnv [] s1 NumTerm.var
                (.mem (.add b (.var jv)) X₂) (.mem (.add b (.var z)) X₂) :=
              ⟨rfl, fun ρ L hC => by
                show evalSub s1 ρ L b + evalSub s1 ρ L (.var jv) =
                  evalSub NumTerm.var ρ L b + evalSub NumTerm.var ρ L (.var z)
                exact congrArg₂ (· + ·) (by rw [hb ρ L hC, evalSub_id b]) (hsj ρ L)⟩
            exact ⟨⟨shA, shB⟩, ⟨shB, shA⟩⟩)
          (v0W (.ax (.lt (.var z) lenTerm)) (by v0r) (by v0r))
          (v0W (.ax (SigmaB0Form.iff (.mem (.add a (.var z)) X₁) (.mem (.add b (.var z)) X₂)))
            (by v0r) (by v0r))) (by v0r) (by v0r)
      have hst1 := v0_numOnes_step_sum X₁ U₁ n₁ wTerm (.add a (.var z))
      have hst2 := v0_numOnes_step_sum X₂ U₂ n₂ wTerm (.add b (.var z))
      let ihEq := binEqForm (binSumBV (rowBV U₁ (.add a (.var z)) wTerm) (rowBV U₂ b wTerm))
        (binSumBV (rowBV U₂ (.add b (.var z)) wTerm) (rowBV U₁ a wTerm)) wTerm
      have hT_case : V0ExtProof
          [binEqForm (rowBV U₁ az_1 wTerm) (binSumBV (rowBV U₁ (.add a (.var z)) wTerm) oneBV) wTerm,
           binEqForm (rowBV U₂ bz_1 wTerm) (binSumBV (rowBV U₂ (.add b (.var z)) wTerm) oneBV) wTerm,
           binEqForm (rowBV U₁ az1 wTerm) (rowBV U₁ az_1 wTerm) wTerm,
           binEqForm (rowBV U₂ bz1 wTerm) (rowBV U₂ bz_1 wTerm) wTerm, ihEq]
          [binEqForm (binSumBV (rowBV U₁ az1 wTerm) (rowBV U₂ b wTerm))
            (binSumBV (rowBV U₂ bz1 wTerm) (rowBV U₁ a wTerm)) wTerm] :=
        v0Cut1 (binEqForm (rowBV U₁ az1 wTerm) (binSumBV (rowBV U₁ (.add a (.var z)) wTerm) oneBV) wTerm)
          (v0W (v0_binEq_trans (rowBV U₁ az1 wTerm) (rowBV U₁ az_1 wTerm)
            (binSumBV (rowBV U₁ (.add a (.var z)) wTerm) oneBV) wTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (rowBV U₂ bz1 wTerm) (binSumBV (rowBV U₂ (.add b (.var z)) wTerm) oneBV) wTerm)
            (v0W (v0_binEq_trans (rowBV U₂ bz1 wTerm) (rowBV U₂ bz_1 wTerm)
              (binSumBV (rowBV U₂ (.add b (.var z)) wTerm) oneBV) wTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_add_one_step (rowBV U₁ az1 wTerm) (rowBV U₁ (.add a (.var z)) wTerm) (rowBV U₂ b wTerm)
              (rowBV U₂ bz1 wTerm) (rowBV U₂ (.add b (.var z)) wTerm) (rowBV U₁ a wTerm) wTerm) (by v0r) (by v0r)))
      have hF_case : V0ExtProof
          [binEqForm (rowBV U₁ az_1 wTerm) (rowBV U₁ (.add a (.var z)) wTerm) wTerm,
           binEqForm (rowBV U₂ bz_1 wTerm) (rowBV U₂ (.add b (.var z)) wTerm) wTerm,
           binEqForm (rowBV U₁ az1 wTerm) (rowBV U₁ az_1 wTerm) wTerm,
           binEqForm (rowBV U₂ bz1 wTerm) (rowBV U₂ bz_1 wTerm) wTerm, ihEq]
          [binEqForm (binSumBV (rowBV U₁ az1 wTerm) (rowBV U₂ b wTerm))
            (binSumBV (rowBV U₂ bz1 wTerm) (rowBV U₁ a wTerm)) wTerm] :=
        v0Cut1 (binEqForm (rowBV U₁ az1 wTerm) (rowBV U₁ (.add a (.var z)) wTerm) wTerm)
          (v0W (v0_binEq_trans (rowBV U₁ az1 wTerm) (rowBV U₁ az_1 wTerm)
            (rowBV U₁ (.add a (.var z)) wTerm) wTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (rowBV U₂ bz1 wTerm) (rowBV U₂ (.add b (.var z)) wTerm) wTerm)
            (v0W (v0_binEq_trans (rowBV U₂ bz1 wTerm) (rowBV U₂ bz_1 wTerm)
              (rowBV U₂ (.add b (.var z)) wTerm) wTerm) (by v0r) (by v0r))
            (v0W (v0_binEq_unchanged_step (rowBV U₁ az1 wTerm) (rowBV U₁ (.add a (.var z)) wTerm) (rowBV U₂ b wTerm)
              (rowBV U₂ bz1 wTerm) (rowBV U₂ (.add b (.var z)) wTerm) (rowBV U₁ a wTerm) wTerm) (by v0r) (by v0r)))
      refine v0Cut1 (.le (.var z) lenTerm) (v0W hz_le (by v0r) (by v0r))
        (v0Cut1 (.lt (.var z) lenTerm) (v0W hz_lt (by v0r) (by v0r))
          (v0Cut1 (.lt (.add a (.var z)) n₁) (v0W ha_lt (by v0r) (by v0r))
            (v0Cut1 (.lt (.add b (.var z)) n₂) (v0W hb_lt (by v0r) (by v0r))
              (v0Cut1 _ (v0W hiff_X (by v0r) (by v0r))
                (v0Cut1 _ (v0W hst1 (by v0r) (by v0r)) (v0AndL _ _
                  (v0Cut1 _ (v0W hst2 (by v0r) (by v0r)) (v0AndL _ _
                    (v0Cut1 ihEq
                      (v0W (buildV0ExtTT (v0EnvOf [.le (.var z) lenTerm, ihEq]) 2
                        [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl)
                        (by dsimp only [mkP]; v0r) (by v0r))
                      (v0Cut0 _ h_az (v0Cut0 _ h_bz
                        (v0CaseSplit (.mem (.add a (.var z)) X₁)
                          (v0Cut1 (binEqForm (rowBV U₁ az_1 wTerm)
                              (binSumBV (rowBV U₁ (.add a (.var z)) wTerm) oneBV) wTerm)
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add a (.var z)) X₁,
                                binEqForm (rowBV U₁ az_1 wTerm)
                                  (binSumBV (rowBV U₁ (.add a (.var z)) wTerm) oneBV) wTerm]) 2
                              [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))
                            (v0Cut1 (binEqForm (rowBV U₂ bz_1 wTerm)
                                (binSumBV (rowBV U₂ (.add b (.var z)) wTerm) oneBV) wTerm)
                              (v0W (buildV0ExtTT (v0EnvOf [.mem (.add a (.var z)) X₁,
                                  .mem (.add b (.var z)) X₂,
                                  binEqForm (rowBV U₂ bz_1 wTerm)
                                    (binSumBV (rowBV U₂ (.add b (.var z)) wTerm) oneBV) wTerm]) 3
                                [.atom 0, .iff (.atom 0) (.atom 1), .imp (.atom 1) (.atom 2)] [.atom 2] rfl)
                                (by v0r) (by v0r))
                              (v0W hT_case (by v0r) (by v0r))))
                          (v0Cut1 (binEqForm (rowBV U₁ az_1 wTerm) (rowBV U₁ (.add a (.var z)) wTerm) wTerm)
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add a (.var z)) X₁,
                                binEqForm (rowBV U₁ az_1 wTerm) (rowBV U₁ (.add a (.var z)) wTerm) wTerm]) 2
                              [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))
                            (v0Cut1 (binEqForm (rowBV U₂ bz_1 wTerm) (rowBV U₂ (.add b (.var z)) wTerm) wTerm)
                              (v0W (buildV0ExtTT (v0EnvOf [.mem (.add a (.var z)) X₁,
                                  .mem (.add b (.var z)) X₂,
                                  binEqForm (rowBV U₂ bz_1 wTerm) (rowBV U₂ (.add b (.var z)) wTerm) wTerm]) 3
                                [.neg (.atom 0), .iff (.atom 0) (.atom 1), .imp (.neg (.atom 1)) (.atom 2)]
                                [.atom 2] rfl) (by v0r) (by v0r))
                              (v0W hF_case (by v0r) (by v0r))))))))))))))))
  exact v0Cut1 (mkP lenTerm) (v0W hind (by v0r) (by v0r))
    (v0Cut1 (.le lenTerm lenTerm) (v0ATrue _ rfl fun _ _ => by simp [satArithAtom])
      (v0W (buildV0ExtTT (v0EnvOf [.le lenTerm lenTerm,
          binEqForm (binSumBV (rowBV U₁ (.add a lenTerm) wTerm) (rowBV U₂ b wTerm))
            (binSumBV (rowBV U₂ (.add b lenTerm) wTerm) (rowBV U₁ a wTerm)) wTerm]) 2
        [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by dsimp only [mkP]; v0r) (by v0r)))

/-- Combined no-overflow `binSumBV` bound from `zeroAbove A r w` and `zeroAbove B r w`. -/
def v0_zeroAbove_binSum_noOverflow (A B : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [.lt (.add rTerm .one) wTerm, zeroAbove A rTerm wTerm, zeroAbove B rTerm wTerm]
      [.and (.neg (carryForm A B wTerm)) (zeroAbove (binSumBV A B) (.add rTerm .one) wTerm)] :=
  .andR (.neg (carryForm A B wTerm)) (zeroAbove (binSumBV A B) (.add rTerm .one) wTerm)
    (v0Cut1 (.le (.add rTerm .one) wTerm)
      (v0A1 (.lt (.add rTerm .one) wTerm) (.le (.add rTerm .one) wTerm) rfl rfl
        fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      (v0Cut1 (.le wTerm wTerm) (v0ATrue _ rfl fun _ _ => by simp [satArithAtom])
        (v0W (v0_noCarry_of_zeroAbove A B rTerm wTerm wTerm) (by v0r) (by v0r))))
    (v0W (v0_zeroAbove_binSum A B rTerm wTerm) (by v0r) (by v0r))

/-- Helper: `¬ carryForm oneBV A wTerm` whenever `zeroAbove A rTerm wTerm` and `rTerm + 1 < wTerm`. -/
def v0_noCarry_oneBV_of_zeroAbove (A : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [zeroAbove A rTerm wTerm, .lt (.add rTerm .one) wTerm] [.neg (carryForm oneBV A wTerm)] :=
  v0ArithOr (.eq rTerm .zero) (.le .one rTerm) rfl rfl
    (fun ρ L => by
      dsimp only [satArithAtom, NumTerm.evalLen]
      by_cases h0 : rTerm.evalLen ρ L = 0
      · left; exact decide_eq_true h0
      · right; exact decide_eq_true (by omega))
    (by
      have hAz : V0ExtProof [.eq rTerm .zero, zeroAbove A rTerm wTerm] [binEqForm A zeroBV wTerm] :=
        v0_binEq_intro A zeroBV wTerm [.eq rTerm .zero, zeroAbove A rTerm wTerm] [] fun k _ =>
          v0Cut1 (.le rTerm (.var k))
            (v0A1 (.eq rTerm .zero) (.le rTerm (.var k)) rfl rfl
              fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
            (v0Cut1 _ (v0W (v0_zeroAbove_at A rTerm wTerm (.var k)) (by v0r) (by v0r))
              (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var k)]) 1
                [.neg (.atom 0)] [.iff (.atom 0) (.const false)] rfl) (by v0r) (by v0r)))
      exact v0Cut1 (binEqForm A zeroBV wTerm) (v0W hAz (by v0r) (by v0r))
        (v0Cut1 (binEqForm oneBV oneBV wTerm) (v0W (v0_binEq_refl oneBV wTerm) (by v0r) (by v0r))
          (v0Cut1 (.le wTerm wTerm) (v0ATrue _ rfl fun _ _ => by simp [satArithAtom])
            (v0Cut1 _ (v0W (v0_binEq_carry_congr oneBV oneBV A zeroBV wTerm wTerm) (by v0r) (by v0r))
              (v0Cut1 (.neg (carryForm oneBV zeroBV wTerm))
                (v0W (.negR _ (v0_carry_zero_right oneBV wTerm)) (by v0r) (by v0r))
                (v0W (buildV0ExtTT (v0EnvOf [carryForm oneBV A wTerm, carryForm oneBV zeroBV wTerm]) 2
                  [.iff (.atom 0) (.atom 1), .neg (.atom 1)] [.neg (.atom 0)] rfl) (by v0r) (by v0r)))))))
    (v0Cut1 (zeroAbove oneBV .one wTerm) (v0W (v0_zeroAbove_oneBV wTerm) (by v0r) (by v0r))
      (v0Cut1 (zeroAbove oneBV rTerm wTerm)
        (v0W (v0_zeroAbove_mono oneBV .one rTerm wTerm) (by v0r) (by v0r))
        (v0Cut1 (.and (.neg (carryForm oneBV A wTerm)) (zeroAbove (binSumBV oneBV A) (.add rTerm .one) wTerm))
          (v0W (v0_zeroAbove_binSum_noOverflow oneBV A rTerm wTerm) (by v0r) (by v0r))
          (v0AndL _ _ (v0W (.ax (.neg (carryForm oneBV A wTerm))) (by v0r) (by v0r))))))

/-- Helper: `binLeForm zeroBV B wTerm` in `V⁰`. -/
def v0_zeroBV_binLe (B : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [binLeForm zeroBV B wTerm] :=
  v0IndPred (TermPredForm.ofCarry zeroBV (negBV B)).neg [] [] wTerm
    (.negR _ (v0_carry_zero zeroBV (negBV B)))
    fun z _ =>
      v0Cut1 _ (v0W (v0_carry_succ zeroBV (negBV B) (.var z)) (by v0r) (by v0r))
        (v0W (buildV0ExtTT (v0EnvOf [(negBV B).bitAt (.var z),
            carryForm zeroBV (negBV B) (.var z), carryForm zeroBV (negBV B) (.add (.var z) .one)]) 3
          [.neg (.atom 1), .iff (.atom 2) (.majS (.const false) (.atom 0) (.atom 1))]
          [.neg (.atom 2)] rfl)
          (by dsimp only [TermPredForm.neg, TermPredForm.pred, TermPredForm.ofCarry]; v0r)
          (by dsimp only [TermPredForm.neg, TermPredForm.pred, TermPredForm.ofCarry]; v0r))

/-- Helper: `A ≤ A + 1` whenever `¬ carryForm oneBV A wTerm`. -/
def v0_binLe_self_add_one (A : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [.neg (carryForm oneBV A wTerm)] [binLeForm A (binSumBV A oneBV) wTerm] :=
  v0Cut1 (binLeForm zeroBV oneBV wTerm) (v0W (v0_zeroBV_binLe oneBV wTerm) (by v0r) (by v0r))
    (v0Cut1 _ (v0W (v0_binLe_add_mono zeroBV oneBV A wTerm) (by v0r) (by v0r))
      (v0AndL _ _
        (v0Cut1 (binEqForm (binSumBV zeroBV A) (binSumBV A zeroBV) wTerm)
          (v0W (v0_binSum_comm zeroBV A wTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (binSumBV A zeroBV) A wTerm) (v0W (v0_binSum_zero A wTerm) (by v0r) (by v0r))
            (v0Cut1 (binEqForm (binSumBV zeroBV A) A wTerm)
              (v0W (v0_binEq_trans (binSumBV zeroBV A) (binSumBV A zeroBV) A wTerm) (by v0r) (by v0r))
              (v0Cut1 (binEqForm (binSumBV oneBV A) (binSumBV A oneBV) wTerm)
                (v0W (v0_binSum_comm oneBV A wTerm) (by v0r) (by v0r))
                (v0Cut1 (binLeForm A (binSumBV oneBV A) wTerm)
                  (v0W (v0_binLe_congr_left (binSumBV zeroBV A) A (binSumBV oneBV A) wTerm) (by v0r) (by v0r))
                  (v0W (v0_binLe_congr_right A (binSumBV oneBV A) (binSumBV A oneBV) wTerm)
                    (by v0r) (by v0r)))))))))

/-- `V⁰` proves `row(U, a) ≤ row(U, b)` whenever `a ≤ b ≤ nTerm` and `nTerm + 1 < wTerm`. -/
def v0_numOnes_mono (X U : Nat) (nTerm wTerm a b : NumTerm) :
    V0ExtProof [numOnesForm X U nTerm wTerm, .le a b, .le b nTerm, .lt (.add nTerm .one) wTerm]
      [binLeForm (rowBV U a wTerm) (rowBV U b wTerm) wTerm] := by
  let dv := max (max nTerm.maxVar wTerm.maxVar) (max a.maxVar b.maxVar) + 1
  let mkP (s : NumTerm) := SigmaB0Form.imp (.le (.add a s) nTerm)
    (binLeForm (rowBV U a wTerm) (rowBV U (.add a s) wTerm) wTerm)
  have hsh : ∀ s, SameArithShapeEnv [] (updateEnv NumTerm.var dv s) NumTerm.var (mkP (.var dv)) (mkP s) := by
    intro s; let s1 := updateEnv NumTerm.var dv s
    have hfr : ∀ (t : NumTerm), t.maxVar < dv → ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L t = t.evalLen ρ L :=
      fun t ht ρ L _ => evalSub_upd1_fresh dv (t := t) ht s ρ L
    have hsd : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var dv) = evalSub NumTerm.var ρ L s :=
      fun _ _ _ => by dsimp only [s1]; rw [evalSub_atVar, updateEnv_same, evalSub_var]
    have ha := hfr a (by dsimp only [dv]; omega); have hn := hfr nTerm (by dsimp only [dv]; omega)
    have hw := hfr wTerm (by dsimp only [dv]; omega)
    have hw' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L wTerm = evalSub NumTerm.var ρ L wTerm :=
      fun ρ L hC => by rw [hw ρ L hC, evalSub_id wTerm]
    have ha' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L a = evalSub NumTerm.var ρ L a :=
      fun ρ L hC => by rw [ha ρ L hC, evalSub_id a]
    have hn' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L nTerm = evalSub NumTerm.var ρ L nTerm :=
      fun ρ L hC => by rw [hn ρ L hC, evalSub_id nTerm]
    have hA := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U a a wTerm wTerm ha' hw'
    have hB := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U (.add a (.var dv)) (.add a s) wTerm wTerm
      (fun ρ L hC => by
        show evalSub s1 ρ L a + evalSub s1 ρ L (.var dv) = evalSub NumTerm.var ρ L a + evalSub NumTerm.var ρ L s
        exact congrArg₂ (· + ·) (ha' ρ L hC) (hsd ρ L hC)) hw'
    exact ⟨fun ρ L hC => by
        change (evalSub s1 ρ L a + evalSub s1 ρ L (.var dv) ≤ evalSub s1 ρ L nTerm) ↔
          (evalSub NumTerm.var ρ L a + evalSub NumTerm.var ρ L s ≤ evalSub NumTerm.var ρ L nTerm)
        rw [ha' ρ L hC, hsd ρ L hC, hn' ρ L hC],
      sameArithShapeEnv_binLe2 hA hB hw⟩
  refine v0SubElim a b (dv - 1) (v0W (.ax (.le a b)) (by v0r) (by v0r)) fun u hu => ?_
  have hind : V0ExtProof [numOnesForm X U nTerm wTerm, .lt (.add nTerm .one) wTerm] [mkP (.var u)] := by
    refine v0IndClean dv mkP (.var u) hsh ?_ ?_
    · refine v0ImpR _ _ ?_
      have h0 := v0_binEq_intro (rowBV U a wTerm) (rowBV U (.add a .zero) wTerm) wTerm [] [] fun k _ =>
        v0Cut1 (.eq (.add (.mul a wTerm) (.var k)) (.add (.mul (.add a .zero) wTerm) (.var k)))
          (v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
          (v0W (v0_memCong_iff _ _ U) (by v0r) (by v0r))
      exact v0Cut0 _ h0 (v0Cut1 (binLeForm (rowBV U a wTerm) (rowBV U a wTerm) wTerm)
        (v0W (v0_binLe_refl _ wTerm) (by v0r) (by v0r))
        (v0W (v0_binLe_congr_right (rowBV U a wTerm) (rowBV U a wTerm) (rowBV U (.add a .zero) wTerm) wTerm)
          (by v0r) (by v0r)))
    · intro z _; refine v0ImpR _ _ ?_
      have hle_z : V0ExtProof [.le (.add a (.add (.var z) .one)) nTerm] [.le (.add a (.var z)) nTerm] :=
        v0A1 (.le (.add a (.add (.var z) .one)) nTerm) (.le (.add a (.var z)) nTerm) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have hlt_z : V0ExtProof [.le (.add a (.add (.var z) .one)) nTerm] [.lt (.add a (.var z)) nTerm] :=
        v0A1 (.le (.add a (.add (.var z) .one)) nTerm) (.lt (.add a (.var z)) nTerm) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have hlt_azw : V0ExtProof [.le (.add a (.var z)) nTerm, .lt (.add nTerm .one) wTerm]
          [.lt (.add (.add a (.var z)) .one) wTerm] :=
        v0A2 (.le (.add a (.var z)) nTerm) (.lt (.add nTerm .one) wTerm)
          (.lt (.add (.add a (.var z)) .one) wTerm) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      let az1 := NumTerm.add a (.add (.var z) .one)
      let az_1 := NumTerm.add (.add a (.var z)) .one
      have h_az : V0ExtProof [] [binEqForm (rowBV U az_1 wTerm) (rowBV U az1 wTerm) wTerm] :=
        v0_binEq_intro _ _ wTerm [] [] fun k _ =>
          v0Cut1 (.eq (.add (.mul az_1 wTerm) (.var k)) (.add (.mul az1 wTerm) (.var k)))
            (v0ATrue _ rfl fun _ _ => by
              dsimp only [az_1, az1, satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by rw [Nat.add_assoc]))
            (v0W (v0_memCong_iff _ _ U) (by v0r) (by v0r))
      have hst := v0_numOnes_step_sum X U nTerm wTerm (.add a (.var z))
      have hza := v0_numOnes_zeroAbove X U nTerm wTerm (.add a (.var z))
      have hno := v0_noCarry_oneBV_of_zeroAbove (rowBV U (.add a (.var z)) wTerm) (.add a (.var z)) wTerm
      exact v0Cut1 (.le (.add a (.var z)) nTerm) (v0W hle_z (by v0r) (by v0r))
        (v0Cut1 (.lt (.add a (.var z)) nTerm) (v0W hlt_z (by v0r) (by v0r))
          (v0Cut1 (.lt (.add (.add a (.var z)) .one) wTerm) (v0W hlt_azw (by v0r) (by v0r))
            (v0Cut1 (binLeForm (rowBV U a wTerm) (rowBV U (.add a (.var z)) wTerm) wTerm)
              (v0W (buildV0ExtTT (v0EnvOf [.le (.add a (.var z)) nTerm,
                  binLeForm (rowBV U a wTerm) (rowBV U (.add a (.var z)) wTerm) wTerm]) 2
                [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by dsimp only [mkP]; v0r) (by v0r))
              (v0Cut1 _ (v0W hst (by v0r) (by v0r)) (v0AndL _ _ (v0Cut0 _ h_az
                (v0CaseSplit (.mem (.add a (.var z)) X)
                  (v0Cut1 (zeroAbove (rowBV U (.add a (.var z)) wTerm) (.add a (.var z)) wTerm)
                    (v0W hza (by v0r) (by v0r))
                    (v0Cut1 (.neg (carryForm oneBV (rowBV U (.add a (.var z)) wTerm) wTerm))
                      (v0W hno (by v0r) (by v0r))
                      (v0Cut1 (binLeForm (rowBV U (.add a (.var z)) wTerm)
                          (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) wTerm)
                        (v0W (v0_binLe_self_add_one (rowBV U (.add a (.var z)) wTerm) wTerm) (by v0r) (by v0r))
                        (v0Cut1 (binLeForm (rowBV U a wTerm)
                            (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) wTerm)
                          (v0W (v0_binLe_trans (rowBV U a wTerm) (rowBV U (.add a (.var z)) wTerm)
                            (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) wTerm) (by v0r) (by v0r))
                          (v0Cut1 (binEqForm (rowBV U az_1 wTerm)
                              (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) wTerm)
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.add a (.var z)) X,
                                binEqForm (rowBV U az_1 wTerm)
                                  (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) wTerm]) 2
                              [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))
                            (v0Cut1 (binEqForm (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV)
                                (rowBV U az_1 wTerm) wTerm)
                              (v0W (v0_binEq_symm (rowBV U az_1 wTerm)
                                (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) wTerm) (by v0r) (by v0r))
                              (v0Cut1 (binLeForm (rowBV U a wTerm) (rowBV U az_1 wTerm) wTerm)
                                (v0W (v0_binLe_congr_right (rowBV U a wTerm)
                                  (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV)
                                  (rowBV U az_1 wTerm) wTerm) (by v0r) (by v0r))
                                (v0W (v0_binLe_congr_right (rowBV U a wTerm)
                                  (rowBV U az_1 wTerm) (rowBV U az1 wTerm) wTerm) (by v0r) (by v0r)))))))))
                  (v0Cut1 (binEqForm (rowBV U az_1 wTerm) (rowBV U (.add a (.var z)) wTerm) wTerm)
                    (v0W (buildV0ExtTT (v0EnvOf [.mem (.add a (.var z)) X,
                        binEqForm (rowBV U az_1 wTerm) (rowBV U (.add a (.var z)) wTerm) wTerm]) 2
                      [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))
                    (v0Cut1 (binEqForm (rowBV U (.add a (.var z)) wTerm) (rowBV U az_1 wTerm) wTerm)
                      (v0W (v0_binEq_symm (rowBV U az_1 wTerm) (rowBV U (.add a (.var z)) wTerm) wTerm)
                        (by v0r) (by v0r))
                      (v0Cut1 (binLeForm (rowBV U a wTerm) (rowBV U az_1 wTerm) wTerm)
                        (v0W (v0_binLe_congr_right (rowBV U a wTerm)
                          (rowBV U (.add a (.var z)) wTerm) (rowBV U az_1 wTerm) wTerm) (by v0r) (by v0r))
                        (v0W (v0_binLe_congr_right (rowBV U a wTerm)
                          (rowBV U az_1 wTerm) (rowBV U az1 wTerm) wTerm) (by v0r) (by v0r))))))))))))
  have hb_eq := v0_binEq_intro (rowBV U (.add a (.var u)) wTerm) (rowBV U b wTerm) wTerm
    [.eq b (.add a (.var u))] [] fun k _ =>
    v0Cut1 (.eq (.add (.mul (.add a (.var u)) wTerm) (.var k)) (.add (.mul b wTerm) (.var k)))
      (v0A1 (.eq b (.add a (.var u)))
        (.eq (.add (.mul (.add a (.var u)) wTerm) (.var k)) (.add (.mul b wTerm) (.var k))) rfl rfl
        fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; rw [h1])
      (v0W (v0_memCong_iff _ _ U) (by v0r) (by v0r))
  have hle_au : V0ExtProof [.eq b (.add a (.var u)), .le b nTerm] [.le (.add a (.var u)) nTerm] :=
    v0A2 (.eq b (.add a (.var u))) (.le b nTerm) (.le (.add a (.var u)) nTerm) rfl rfl rfl
      fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
  exact v0Cut1 (.le (.add a (.var u)) nTerm) (v0W hle_au (by v0r) (by v0r))
    (v0Cut1 (mkP (.var u)) (v0W hind (by v0r) (by v0r))
      (v0Cut1 (binLeForm (rowBV U a wTerm) (rowBV U (.add a (.var u)) wTerm) wTerm)
        (v0W (buildV0ExtTT (v0EnvOf [.le (.add a (.var u)) nTerm,
            binLeForm (rowBV U a wTerm) (rowBV U (.add a (.var u)) wTerm) wTerm]) 2
          [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by dsimp only [mkP]; v0r) (by v0r))
        (v0Cut1 _ (v0W hb_eq (by v0r) (by v0r))
          (v0W (v0_binLe_congr_right (rowBV U a wTerm) (rowBV U (.add a (.var u)) wTerm)
            (rowBV U b wTerm) wTerm) (by v0r) (by v0r)))))

/-- `V⁰` proves `row(U, a + L) ≤ row(U, a) + row(KCnt, L)` using an all-ones counter `OCnt`. -/
def v0_numOnes_le_counter (X U : Nat) (nTerm : NumTerm) (OStr KCnt : Nat)
    (cTerm wTerm a lenTerm : NumTerm) :
    let qv := max nTerm.maxVar (max cTerm.maxVar (max wTerm.maxVar (max a.maxVar lenTerm.maxVar))) + 1
    V0ExtProof
      [numOnesForm X U nTerm wTerm,
       numOnesForm OStr KCnt cTerm wTerm,
       .bAll qv cTerm (.mem (.var qv) OStr),
       .le (.add a lenTerm) nTerm,
       .le lenTerm cTerm,
       .lt (.add nTerm .one) wTerm,
       .lt (.add cTerm .one) wTerm]
      [binLeForm (rowBV U (.add a lenTerm) wTerm)
        (binSumBV (rowBV U a wTerm) (rowBV KCnt lenTerm wTerm)) wTerm] := by
  let qv := max nTerm.maxVar (max cTerm.maxVar (max wTerm.maxVar (max a.maxVar lenTerm.maxVar))) + 1
  let allOne := SigmaB0Form.bAll qv cTerm (.mem (.var qv) OStr)
  let mkP (s : NumTerm) := SigmaB0Form.imp (.and (.le (.add a s) nTerm) (.le s cTerm))
    (binLeForm (rowBV U (.add a s) wTerm) (binSumBV (rowBV U a wTerm) (rowBV KCnt s wTerm)) wTerm)
  have hsh : ∀ s, SameArithShapeEnv [] (updateEnv NumTerm.var qv s) NumTerm.var (mkP (.var qv)) (mkP s) := by
    intro s; let s1 := updateEnv NumTerm.var qv s
    have hfr : ∀ (t : NumTerm), t.maxVar < qv → ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L t = t.evalLen ρ L :=
      fun t ht ρ L _ => evalSub_upd1_fresh qv (t := t) ht s ρ L
    have hsq : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var qv) = evalSub NumTerm.var ρ L s :=
      fun _ _ _ => by dsimp only [s1]; rw [evalSub_atVar, updateEnv_same, evalSub_var]
    have ha := hfr a (by dsimp only [qv]; omega); have hn := hfr nTerm (by dsimp only [qv]; omega)
    have hc := hfr cTerm (by dsimp only [qv]; omega); have hw := hfr wTerm (by dsimp only [qv]; omega)
    have hw' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L wTerm = evalSub NumTerm.var ρ L wTerm :=
      fun ρ L hC => by rw [hw ρ L hC, evalSub_id wTerm]
    have ha' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L a = evalSub NumTerm.var ρ L a :=
      fun ρ L hC => by rw [ha ρ L hC, evalSub_id a]
    have hn' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L nTerm = evalSub NumTerm.var ρ L nTerm :=
      fun ρ L hC => by rw [hn ρ L hC, evalSub_id nTerm]
    have hc' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L cTerm = evalSub NumTerm.var ρ L cTerm :=
      fun ρ L hC => by rw [hc ρ L hC, evalSub_id cTerm]
    have hA := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U (.add a (.var qv)) (.add a s) wTerm wTerm
      (fun ρ L hC => by
        show evalSub s1 ρ L a + evalSub s1 ρ L (.var qv) = evalSub NumTerm.var ρ L a + evalSub NumTerm.var ρ L s
        exact congrArg₂ (· + ·) (ha' ρ L hC) (hsq ρ L hC)) hw'
    have hB := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) U a a wTerm wTerm ha' hw'
    have hK := sameBVEnv_rowBV (C := []) (s₁ := s1) (s₂ := NumTerm.var) KCnt (.var qv) s wTerm wTerm hsq hw'
    exact ⟨⟨fun ρ L hC => by
        change (evalSub s1 ρ L a + evalSub s1 ρ L (.var qv) ≤ evalSub s1 ρ L nTerm) ↔
          (evalSub NumTerm.var ρ L a + evalSub NumTerm.var ρ L s ≤ evalSub NumTerm.var ρ L nTerm)
        rw [ha' ρ L hC, hsq ρ L hC, hn' ρ L hC],
      fun ρ L hC => by
        change (evalSub s1 ρ L (.var qv) ≤ evalSub s1 ρ L cTerm) ↔
          (evalSub NumTerm.var ρ L s ≤ evalSub NumTerm.var ρ L cTerm)
        rw [hsq ρ L hC, hc' ρ L hC]⟩,
      sameArithShapeEnv_binLe2 hA (sameBVEnv_binSumBV hB hK) hw⟩
  have hind : V0ExtProof
      [numOnesForm X U nTerm wTerm, numOnesForm OStr KCnt cTerm wTerm, allOne,
       .lt (.add nTerm .one) wTerm, .lt (.add cTerm .one) wTerm]
      [mkP lenTerm] := by
    refine v0IndClean qv mkP lenTerm hsh ?_ ?_
    · refine v0ImpR _ _ ?_
      have h0a := v0_binEq_intro (rowBV U a wTerm) (rowBV U (.add a .zero) wTerm) wTerm [] [] fun k _ =>
        v0Cut1 (.eq (.add (.mul a wTerm) (.var k)) (.add (.mul (.add a .zero) wTerm) (.var k)))
          (v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
          (v0W (v0_memCong_iff _ _ U) (by v0r) (by v0r))
      have hk0 : V0ExtProof [numOnesForm OStr KCnt cTerm wTerm] [binEqForm (rowBV KCnt .zero wTerm) zeroBV wTerm] :=
        v0AndL (binEqForm (rowBV KCnt .zero wTerm) zeroBV wTerm) _
          (v0W (.ax (binEqForm (rowBV KCnt .zero wTerm) zeroBV wTerm)) (by v0r) (by v0r))
      exact v0Cut0 _ h0a (v0Cut1 (binEqForm (rowBV KCnt .zero wTerm) zeroBV wTerm) (v0W hk0 (by v0r) (by v0r))
        (v0Cut1 (binEqForm (rowBV U a wTerm) (rowBV U a wTerm) wTerm) (v0W (v0_binEq_refl _ wTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (binSumBV (rowBV U a wTerm) (rowBV KCnt .zero wTerm))
              (binSumBV (rowBV U a wTerm) zeroBV) wTerm)
            (v0W (v0_binEq_binSum_congr (rowBV U a wTerm) (rowBV U a wTerm)
              (rowBV KCnt .zero wTerm) zeroBV wTerm) (by v0r) (by v0r))
            (v0Cut1 (binEqForm (binSumBV (rowBV U a wTerm) zeroBV) (rowBV U a wTerm) wTerm)
              (v0W (v0_binSum_zero (rowBV U a wTerm) wTerm) (by v0r) (by v0r))
              (v0Cut1 (binEqForm (binSumBV (rowBV U a wTerm) (rowBV KCnt .zero wTerm)) (rowBV U a wTerm) wTerm)
                (v0W (v0_binEq_trans (binSumBV (rowBV U a wTerm) (rowBV KCnt .zero wTerm))
                  (binSumBV (rowBV U a wTerm) zeroBV) (rowBV U a wTerm) wTerm) (by v0r) (by v0r))
                (v0Cut1 (binEqForm (rowBV U a wTerm) (binSumBV (rowBV U a wTerm) (rowBV KCnt .zero wTerm)) wTerm)
                  (v0W (v0_binEq_symm (binSumBV (rowBV U a wTerm) (rowBV KCnt .zero wTerm))
                    (rowBV U a wTerm) wTerm) (by v0r) (by v0r))
                  (v0Cut1 (binLeForm (rowBV U a wTerm) (rowBV U a wTerm) wTerm)
                    (v0W (v0_binLe_refl (rowBV U a wTerm) wTerm) (by v0r) (by v0r))
                    (v0Cut1 (binLeForm (rowBV U (.add a .zero) wTerm) (rowBV U a wTerm) wTerm)
                      (v0W (v0_binLe_congr_left (rowBV U a wTerm) (rowBV U (.add a .zero) wTerm)
                        (rowBV U a wTerm) wTerm) (by v0r) (by v0r))
                      (v0W (v0_binLe_congr_right (rowBV U (.add a .zero) wTerm) (rowBV U a wTerm)
                        (binSumBV (rowBV U a wTerm) (rowBV KCnt .zero wTerm)) wTerm)
                        (by v0r) (by v0r))))))))))
    · intro z _; refine v0ImpR _ _ ?_
      have hz_p : V0ExtProof [.and (.le (.add a (.add (.var z) .one)) nTerm) (.le (.add (.var z) .one) cTerm)]
          [.and (.le (.add a (.var z)) nTerm) (.le (.var z) cTerm)] :=
        v0AndL _ _ (.andR _ _
          (v0A1 (.le (.add a (.add (.var z) .one)) nTerm) (.le (.add a (.var z)) nTerm) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
          (v0A1 (.le (.add (.var z) .one) cTerm) (.le (.var z) cTerm) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega))
      have hz_ltN : V0ExtProof [.and (.le (.add a (.add (.var z) .one)) nTerm) (.le (.add (.var z) .one) cTerm)]
          [.lt (.add a (.var z)) nTerm] :=
        v0AndL (.le (.add a (.add (.var z) .one)) nTerm) (.le (.add (.var z) .one) cTerm)
          (v0A1 (.le (.add a (.add (.var z) .one)) nTerm) (.lt (.add a (.var z)) nTerm) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      have hz_ltC : V0ExtProof [.and (.le (.add a (.add (.var z) .one)) nTerm) (.le (.add (.var z) .one) cTerm)]
          [.lt (.var z) cTerm] :=
        v0AndL (.le (.add a (.add (.var z) .one)) nTerm) (.le (.add (.var z) .one) cTerm)
          (v0A1 (.le (.add (.var z) .one) cTerm) (.lt (.var z) cTerm) rfl rfl
            fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
      have h_az_leN : V0ExtProof [.lt (.add a (.var z)) nTerm] [.le (.add a (.var z)) nTerm] :=
        v0A1 (.lt (.add a (.var z)) nTerm) (.le (.add a (.var z)) nTerm) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have h_a_leN : V0ExtProof [.lt (.add a (.var z)) nTerm] [.le a nTerm] :=
        v0A1 (.lt (.add a (.var z)) nTerm) (.le a nTerm) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have h_z_leC : V0ExtProof [.lt (.var z) cTerm] [.le (.var z) cTerm] :=
        v0A1 (.lt (.var z) cTerm) (.le (.var z) cTerm) rfl rfl
          fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega
      have h_az_w : V0ExtProof [.lt (.add a (.var z)) nTerm, .lt (.add nTerm .one) wTerm]
          [.lt (.add (.add a (.var z)) .one) wTerm] :=
        v0A2 (.lt (.add a (.var z)) nTerm) (.lt (.add nTerm .one) wTerm)
          (.lt (.add (.add a (.var z)) .one) wTerm) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      have h_z_w : V0ExtProof [.lt (.var z) cTerm, .lt (.add cTerm .one) wTerm] [.lt (.add (.var z) .one) wTerm] :=
        v0A2 (.lt (.var z) cTerm) (.lt (.add cTerm .one) wTerm) (.lt (.add (.var z) .one) wTerm) rfl rfl rfl
          fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
      let az1 := NumTerm.add a (.add (.var z) .one)
      let az_1 := NumTerm.add (.add a (.var z)) .one
      have h_az : V0ExtProof [] [binEqForm (rowBV U az_1 wTerm) (rowBV U az1 wTerm) wTerm] :=
        v0_binEq_intro _ _ wTerm [] [] fun k _ =>
          v0Cut1 (.eq (.add (.mul az_1 wTerm) (.var k)) (.add (.mul az1 wTerm) (.var k)))
            (v0ATrue _ rfl fun _ _ => by
              dsimp only [az_1, az1, satArithAtom, NumTerm.evalLen]; exact decide_eq_true (by rw [Nat.add_assoc]))
            (v0W (v0_memCong_iff _ _ U) (by v0r) (by v0r))
      have hOz : V0ExtProof [allOne, .lt (.var z) cTerm] [.mem (.var z) OStr] :=
        v0W (v0BAllUse qv cTerm (.var z)
          (Γ := [.lt (.var z) cTerm]) (Δ := [.mem (.var z) OStr])
          (.mem (.var qv) OStr) (.mem (.var z) OStr)
          ⟨rfl, fun _ _ _ => by simp [evalSub, updateEnv_same]⟩
          (v0W (.ax (.lt (.var z) cTerm)) (by v0r) (by v0r))
          (v0W (.ax (.mem (.var z) OStr)) (by v0r) (by v0r))) (by v0r) (by v0r)
      have hstK := v0_numOnes_step_sum OStr KCnt cTerm wTerm (.var z)
      have hstU := v0_numOnes_step_sum X U nTerm wTerm (.add a (.var z))
      let sumAz := binSumBV (rowBV U a wTerm) (rowBV KCnt (.var z) wTerm)
      have hza_A : V0ExtProof [numOnesForm X U nTerm wTerm, .le a nTerm] [zeroAbove (rowBV U a wTerm) a wTerm] :=
        v0_numOnes_zeroAbove X U nTerm wTerm a
      have hza_K : V0ExtProof [numOnesForm OStr KCnt cTerm wTerm, .le (.var z) cTerm]
          [zeroAbove (rowBV KCnt (.var z) wTerm) (.var z) wTerm] :=
        v0_numOnes_zeroAbove OStr KCnt cTerm wTerm (.var z)
      have hza_AK : V0ExtProof [zeroAbove (rowBV U a wTerm) (.add a (.var z)) wTerm,
          zeroAbove (rowBV KCnt (.var z) wTerm) (.add a (.var z)) wTerm,
          .lt (.add (.add a (.var z)) .one) wTerm]
          [.and (.neg (carryForm (rowBV U a wTerm) (rowBV KCnt (.var z) wTerm) wTerm))
            (zeroAbove sumAz (.add (.add a (.var z)) .one) wTerm)] :=
        v0W (v0_zeroAbove_binSum_noOverflow (rowBV U a wTerm) (rowBV KCnt (.var z) wTerm) (.add a (.var z)) wTerm)
          (by v0r) (by v0r)
      -- Notice `sumAz + 1 = rowBV U a + (rowBV KCnt z + 1) = rowBV U a + rowBV KCnt (z + 1)` cleanly via `assoc`.
      have hNoCarry_sumOne : V0ExtProof [zeroAbove sumAz (.add (.add a (.var z)) .one) wTerm,
          .lt (.add nTerm .one) wTerm, .lt (.add a (.var z)) nTerm]
          [.neg (carryForm sumAz oneBV wTerm)] := by
        have hlt2 : V0ExtProof [.lt (.add a (.var z)) nTerm, .lt (.add nTerm .one) wTerm]
            [.lt (.add (.add (.add a (.var z)) .one) .one) wTerm] :=
          v0A2 (.lt (.add a (.var z)) nTerm) (.lt (.add nTerm .one) wTerm)
            (.lt (.add (.add (.add a (.var z)) .one) .one) wTerm) rfl rfl rfl
            fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega
        exact v0Cut1 (.lt (.add (.add (.add a (.var z)) .one) .one) wTerm) (v0W hlt2 (by v0r) (by v0r))
          (v0Cut1 (zeroAbove oneBV .one wTerm) (v0W (v0_zeroAbove_oneBV wTerm) (by v0r) (by v0r))
            (v0Cut1 (.le .one (.add (.add a (.var z)) .one))
              (v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
              (v0Cut1 (zeroAbove oneBV (.add (.add a (.var z)) .one) wTerm)
                (v0W (v0_zeroAbove_mono oneBV .one (.add (.add a (.var z)) .one) wTerm) (by v0r) (by v0r))
                (v0Cut1 (.and (.neg (carryForm sumAz oneBV wTerm))
                    (zeroAbove (binSumBV sumAz oneBV) (.add (.add (.add a (.var z)) .one) .one) wTerm))
                  (v0W (v0_zeroAbove_binSum_noOverflow sumAz oneBV (.add (.add a (.var z)) .one) wTerm)
                    (by v0r) (by v0r))
                  (v0AndL _ _ (v0W (.ax (.neg (carryForm sumAz oneBV wTerm))) (by v0r) (by v0r)))))))
      have hNoCarry_Az : V0ExtProof [zeroAbove (rowBV U (.add a (.var z)) wTerm) (.add a (.var z)) wTerm,
          .lt (.add (.add a (.var z)) .one) wTerm]
          [.neg (carryForm (rowBV U (.add a (.var z)) wTerm) oneBV wTerm)] :=
        v0Cut1 _ (v0W (v0_noCarry_oneBV_of_zeroAbove (rowBV U (.add a (.var z)) wTerm) (.add a (.var z)) wTerm)
            (by v0r) (by v0r))
          (v0Cut1 _ (v0W (v0_carry_comm oneBV (rowBV U (.add a (.var z)) wTerm) wTerm) (by v0r) (by v0r))
            (v0W (buildV0ExtTT (v0EnvOf [carryForm oneBV (rowBV U (.add a (.var z)) wTerm) wTerm,
                carryForm (rowBV U (.add a (.var z)) wTerm) oneBV wTerm]) 2
              [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0r) (by v0r)))
      have hmono_one : V0ExtProof [binLeForm (rowBV U (.add a (.var z)) wTerm) sumAz wTerm,
          .neg (carryForm sumAz oneBV wTerm)]
          [binLeForm (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) (binSumBV sumAz oneBV) wTerm] :=
        v0Cut1 _ (v0W (v0_binLe_add_mono (rowBV U (.add a (.var z)) wTerm) sumAz oneBV wTerm) (by v0r) (by v0r))
          (v0AndL _ _ (v0W (.ax (binLeForm (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV)
            (binSumBV sumAz oneBV) wTerm)) (by v0r) (by v0r)))
      have hmono_same : V0ExtProof [binLeForm (rowBV U (.add a (.var z)) wTerm) sumAz wTerm,
          .neg (carryForm sumAz oneBV wTerm)]
          [binLeForm (rowBV U (.add a (.var z)) wTerm) (binSumBV sumAz oneBV) wTerm] :=
        v0Cut1 _ (v0W (v0_carry_comm sumAz oneBV wTerm) (by v0r) (by v0r))
          (v0Cut1 (.neg (carryForm oneBV sumAz wTerm))
            (v0W (buildV0ExtTT (v0EnvOf [carryForm sumAz oneBV wTerm, carryForm oneBV sumAz wTerm]) 2
              [.neg (.atom 0), .iff (.atom 0) (.atom 1)] [.neg (.atom 1)] rfl) (by v0r) (by v0r))
            (v0Cut1 (binLeForm sumAz (binSumBV sumAz oneBV) wTerm)
              (v0W (v0_binLe_self_add_one sumAz wTerm) (by v0r) (by v0r))
              (v0W (v0_binLe_trans (rowBV U (.add a (.var z)) wTerm) sumAz (binSumBV sumAz oneBV) wTerm)
                (by v0r) (by v0r))))
      have hEqSum : V0ExtProof
          [binEqForm (rowBV KCnt (.add (.var z) .one) wTerm) (binSumBV (rowBV KCnt (.var z) wTerm) oneBV) wTerm]
          [binEqForm (binSumBV sumAz oneBV)
            (binSumBV (rowBV U a wTerm) (rowBV KCnt (.add (.var z) .one) wTerm)) wTerm] :=
        v0Cut1 (binEqForm (binSumBV (rowBV U a wTerm) (rowBV KCnt (.var z) wTerm) |> fun s => binSumBV s oneBV)
            (binSumBV (rowBV U a wTerm) (binSumBV (rowBV KCnt (.var z) wTerm) oneBV)) wTerm)
          (v0W (v0_binSum_assoc (rowBV U a wTerm) (rowBV KCnt (.var z) wTerm) oneBV wTerm) (by v0r) (by v0r))
          (v0Cut1 (binEqForm (rowBV U a wTerm) (rowBV U a wTerm) wTerm)
            (v0W (v0_binEq_refl (rowBV U a wTerm) wTerm) (by v0r) (by v0r))
            (v0Cut1 (binEqForm (binSumBV (rowBV KCnt (.var z) wTerm) oneBV)
                (rowBV KCnt (.add (.var z) .one) wTerm) wTerm)
              (v0W (v0_binEq_symm (rowBV KCnt (.add (.var z) .one) wTerm)
                (binSumBV (rowBV KCnt (.var z) wTerm) oneBV) wTerm) (by v0r) (by v0r))
              (v0Cut1 (binEqForm (binSumBV (rowBV U a wTerm) (binSumBV (rowBV KCnt (.var z) wTerm) oneBV))
                  (binSumBV (rowBV U a wTerm) (rowBV KCnt (.add (.var z) .one) wTerm)) wTerm)
                (v0W (v0_binEq_binSum_congr (rowBV U a wTerm) (rowBV U a wTerm)
                  (binSumBV (rowBV KCnt (.var z) wTerm) oneBV)
                  (rowBV KCnt (.add (.var z) .one) wTerm) wTerm) (by v0r) (by v0r))
                (v0W (v0_binEq_trans (binSumBV sumAz oneBV)
                  (binSumBV (rowBV U a wTerm) (binSumBV (rowBV KCnt (.var z) wTerm) oneBV))
                  (binSumBV (rowBV U a wTerm) (rowBV KCnt (.add (.var z) .one) wTerm)) wTerm)
                  (by v0r) (by v0r)))))
      exact v0Cut1 _ (v0W hz_p (by v0r) (by v0r))
        (v0Cut1 (.lt (.add a (.var z)) nTerm) (v0W hz_ltN (by v0r) (by v0r))
          (v0Cut1 (.lt (.var z) cTerm) (v0W hz_ltC (by v0r) (by v0r))
            (v0Cut1 (.le (.add a (.var z)) nTerm) (v0W h_az_leN (by v0r) (by v0r))
              (v0Cut1 (.le a nTerm) (v0W h_a_leN (by v0r) (by v0r))
                (v0Cut1 (.le (.var z) cTerm) (v0W h_z_leC (by v0r) (by v0r))
                  (v0Cut1 (.lt (.add (.add a (.var z)) .one) wTerm) (v0W h_az_w (by v0r) (by v0r))
                    (v0Cut1 (.lt (.add (.var z) .one) wTerm) (v0W h_z_w (by v0r) (by v0r))
                      (v0Cut1 (.mem (.var z) OStr) (v0W hOz (by v0r) (by v0r))
                        (v0Cut1 _ (v0W hstK (by v0r) (by v0r)) (v0AndL _ _
                          (v0Cut1 (binEqForm (rowBV KCnt (.add (.var z) .one) wTerm)
                              (binSumBV (rowBV KCnt (.var z) wTerm) oneBV) wTerm)
                            (v0W (buildV0ExtTT (v0EnvOf [.mem (.var z) OStr,
                                binEqForm (rowBV KCnt (.add (.var z) .one) wTerm)
                                  (binSumBV (rowBV KCnt (.var z) wTerm) oneBV) wTerm]) 2
                              [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl) (by v0r) (by v0r))
                            (v0Cut1 _ (v0W hstU (by v0r) (by v0r)) (v0AndL _ _
                              (v0Cut1 (binLeForm (rowBV U (.add a (.var z)) wTerm) sumAz wTerm)
                                (v0W (buildV0ExtTT (v0EnvOf [.and (.le (.add a (.var z)) nTerm) (.le (.var z) cTerm),
                                    binLeForm (rowBV U (.add a (.var z)) wTerm) sumAz wTerm]) 2
                                  [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl)
                                  (by dsimp only [mkP]; v0r) (by v0r))
                                (v0Cut1 (zeroAbove (rowBV U a wTerm) a wTerm) (v0W hza_A (by v0r) (by v0r))
                                  (v0Cut1 (zeroAbove (rowBV KCnt (.var z) wTerm) (.var z) wTerm)
                                    (v0W hza_K (by v0r) (by v0r))
                                    (v0Cut1 (.le a (.add a (.var z)))
                                      (v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
                                      (v0Cut1 (.le (.var z) (.add a (.var z)))
                                        (v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
                                        (v0Cut1 (zeroAbove (rowBV U a wTerm) (.add a (.var z)) wTerm)
                                          (v0W (v0_zeroAbove_mono (rowBV U a wTerm) a
                                            (.add a (.var z)) wTerm) (by v0r) (by v0r))
                                          (v0Cut1 (zeroAbove (rowBV KCnt (.var z) wTerm) (.add a (.var z)) wTerm)
                                            (v0W (v0_zeroAbove_mono (rowBV KCnt (.var z) wTerm) (.var z)
                                              (.add a (.var z)) wTerm) (by v0r) (by v0r))
                                            (v0Cut1 _ (v0W hza_AK (by v0r) (by v0r)) (v0AndL _ _
                                              (v0Cut1 (.neg (carryForm sumAz oneBV wTerm))
                                                (v0W hNoCarry_sumOne (by v0r) (by v0r))
                                                (v0Cut0 _ h_az (v0Cut1 _ (v0W hEqSum (by v0r) (by v0r))
                                                  (v0CaseSplit (.mem (.add a (.var z)) X)
                                                    (v0Cut1 (binLeForm
                                                        (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV)
                                                        (binSumBV sumAz oneBV) wTerm)
                                                      (v0W hmono_one (by v0r) (by v0r))
                                                      (v0Cut1 (binEqForm (rowBV U az_1 wTerm)
                                                          (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) wTerm)
                                                        (v0W (buildV0ExtTT (v0EnvOf [.mem (.add a (.var z)) X,
                                                            binEqForm (rowBV U az_1 wTerm)
                                                              (binSumBV (rowBV U (.add a (.var z)) wTerm)
                                                                oneBV) wTerm])
                                                          2 [.atom 0, .imp (.atom 0) (.atom 1)] [.atom 1] rfl)
                                                          (by v0r) (by v0r))
                                                        (v0Cut1 (binEqForm
                                                            (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV)
                                                            (rowBV U az_1 wTerm) wTerm)
                                                          (v0W (v0_binEq_symm (rowBV U az_1 wTerm)
                                                            (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV) wTerm)
                                                            (by v0r) (by v0r))
                                                          (v0Cut1 (binLeForm (rowBV U az_1 wTerm)
                                                              (binSumBV sumAz oneBV) wTerm)
                                                            (v0W (v0_binLe_congr_left
                                                              (binSumBV (rowBV U (.add a (.var z)) wTerm) oneBV)
                                                              (rowBV U az_1 wTerm) (binSumBV sumAz oneBV) wTerm)
                                                              (by v0r) (by v0r))
                                                            (v0Cut1 (binLeForm (rowBV U az1 wTerm)
                                                                (binSumBV sumAz oneBV) wTerm)
                                                              (v0W (v0_binLe_congr_left (rowBV U az_1 wTerm)
                                                                (rowBV U az1 wTerm) (binSumBV sumAz oneBV) wTerm)
                                                                (by v0r) (by v0r))
                                                              (v0W (v0_binLe_congr_right (rowBV U az1 wTerm)
                                                                (binSumBV sumAz oneBV)
                                                                (binSumBV (rowBV U a wTerm)
                                                                  (rowBV KCnt (.add (.var z) .one) wTerm)) wTerm)
                                                                (by v0r) (by v0r)))))))
                                                    (v0Cut1 (binLeForm (rowBV U (.add a (.var z)) wTerm)
                                                        (binSumBV sumAz oneBV) wTerm)
                                                      (v0W hmono_same (by v0r) (by v0r))
                                                      (v0Cut1 (binEqForm (rowBV U az_1 wTerm)
                                                          (rowBV U (.add a (.var z)) wTerm) wTerm)
                                                        (v0W (buildV0ExtTT (v0EnvOf [.mem (.add a (.var z)) X,
                                                            binEqForm (rowBV U az_1 wTerm)
                                                              (rowBV U (.add a (.var z)) wTerm) wTerm])
                                                          2 [.neg (.atom 0), .imp (.neg (.atom 0)) (.atom 1)]
                                                          [.atom 1] rfl) (by v0r) (by v0r))
                                                        (v0Cut1 (binEqForm (rowBV U (.add a (.var z)) wTerm)
                                                            (rowBV U az_1 wTerm) wTerm)
                                                          (v0W (v0_binEq_symm (rowBV U az_1 wTerm)
                                                            (rowBV U (.add a (.var z)) wTerm) wTerm)
                                                            (by v0r) (by v0r))
                                                          (v0Cut1 (binLeForm (rowBV U az_1 wTerm)
                                                              (binSumBV sumAz oneBV) wTerm)
                                                            (v0W (v0_binLe_congr_left (rowBV U (.add a (.var z)) wTerm)
                                                              (rowBV U az_1 wTerm) (binSumBV sumAz oneBV) wTerm)
                                                              (by v0r) (by v0r))
                                                              (v0Cut1 (binLeForm (rowBV U az1 wTerm)
                                                                  (binSumBV sumAz oneBV) wTerm)
                                                                (v0W (v0_binLe_congr_left (rowBV U az_1 wTerm)
                                                                  (rowBV U az1 wTerm) (binSumBV sumAz oneBV) wTerm)
                                                                  (by v0r) (by v0r))
                                                                (v0W (v0_binLe_congr_right (rowBV U az1 wTerm)
                                                                  (binSumBV sumAz oneBV)
                                                                  (binSumBV (rowBV U a wTerm)
                                                                    (rowBV KCnt (.add (.var z) .one) wTerm)) wTerm)
                                                                  (by v0r) (by v0r)))))))))))))))))))))))))))))))))
  exact v0Cut1 (mkP lenTerm) (v0W hind (by v0r) (by v0r))
    (v0W (buildV0ExtTT (v0EnvOf [.le (.add a lenTerm) nTerm, .le lenTerm cTerm,
        binLeForm (rowBV U (.add a lenTerm) wTerm)
          (binSumBV (rowBV U a wTerm) (rowBV KCnt lenTerm wTerm)) wTerm]) 3
      [.atom 0, .atom 1, .imp (.and (.atom 0) (.atom 1)) (.atom 2)] [.atom 2] rfl)
      (by dsimp only [mkP]; v0r) (by v0r))

/-- `V⁰` proves `1 ≤ A` whenever `¬ binEqForm A zeroBV wTerm` and `0 < wTerm`. -/
def v0_oneBV_binLe_of_ne_zero (A : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [.neg (binEqForm A zeroBV wTerm), .lt .zero wTerm] [binLeForm oneBV A wTerm] := by
  let kv := max A.boundVar wTerm.maxVar + 1
  -- Inductive invariant: `carry(oneBV, ~A, k) ↔ (0 < k ∧ ∀ j < k, ¬ A[j])`.
  let zAll (kTerm : NumTerm) := SigmaB0Form.bAll kv kTerm (.neg (A.bitAt (.var kv)))
  let P : TermPredForm := {
    boundVar := max (TermPredForm.ofCarry oneBV (negBV A)).boundVar (A.boundVar + 2 * kv + 4)
    pred := fun t => (carryForm oneBV (negBV A) t).iff (.and (.lt .zero t) (zAll t))
    pred_maxVar := fun t => by
      have hC := (TermPredForm.ofCarry oneBV (negBV A)).pred_maxVar t
      have hA := A.bitAt_maxVar (.var kv)
      dsimp only [TermPredForm.ofCarry, zAll, SigmaB0Form.iff, SigmaB0Form.imp,
        SigmaB0Form.maxVar, NumTerm.maxVar] at hC hA ⊢
      omega
    pred_shape := fun C s₁ s₂ t₁ t₂ hf ht => by
      have hC := (TermPredForm.ofCarry oneBV (negBV A)).pred_shape C s₁ s₂ t₁ t₂
        (fun y hy => hf y (le_trans hy (le_max_left _ _))) ht
      have hz : SameArithShapeEnv C s₁ s₂ (zAll t₁) (zAll t₂) := by
        refine ⟨ht, fun sj => ?_⟩
        exact A.bitAt_shape C (updateEnv s₁ kv sj) (updateEnv s₂ kv sj) (.var kv) (.var kv)
          (fun y hy ρ L hC => by
            rw [updateEnv_ne _ _ (by dsimp only [kv]; omega), updateEnv_ne _ _ (by dsimp only [kv]; omega)]
            exact hf y (by dsimp only [kv]; omega) ρ L hC)
          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
      have hlt : SameArithShapeEnv C s₁ s₂ (.lt .zero t₁) (.lt .zero t₂) :=
        TermPredForm.ltZero.pred_shape C s₁ s₂ t₁ t₂ (fun y hy => hf y (le_trans hy (Nat.zero_le _))) ht
      exact ⟨⟨hC, ⟨hlt, hz⟩⟩, ⟨⟨hlt, hz⟩, hC⟩⟩ }
  have hind : V0ExtProof [] [P.pred wTerm] := by
    refine v0IndPred P [] [] wTerm ?_ ?_
    · refine v0IffR _ _
        (.cut (carryForm oneBV (negBV A) .zero) (v0W (.ax (carryForm oneBV (negBV A) .zero)) (by v0r) (by v0r))
          (v0W (v0_carry_zero oneBV (negBV A)) (by v0r) (by v0r)))
        (v0AndL _ _ (v0W (v0AFalse (.lt .zero .zero) rfl fun _ _ => by simp [satArithAtom]) (by v0r) (by v0r)))
    · intro z hz
      have hsucc := v0_carry_succ oneBV (negBV A) (.var z)
      refine v0ArithOr (.eq (.var z) .zero) (.lt .zero (.var z)) rfl rfl
        (fun ρ L => by
          dsimp only [satArithAtom, NumTerm.evalLen]
          by_cases h0 : ρ z = 0
          · left; exact decide_eq_true h0
          · right; exact decide_eq_true (by omega))
        (by
          -- Base bit `z = 0`: `carry(oneBV, ~A, 1) ↔ maj(true, ¬A[0], carry(0)) ↔ ¬A[0] ↔ (0 < 1 ∧ ∀ j < 1, ¬A[j])`.
          have hc0 := v0_carry_zero oneBV (negBV A)
          have hcz : V0ExtProof [.eq (.var z) .zero] [.neg (carryForm oneBV (negBV A) (.var z))] :=
            .negR _ (v0Cut1 (carryForm oneBV (negBV A) .zero)
              (v0W (v0ShapeEqCond [.eq (.var z) .zero] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
                (carryForm oneBV (negBV A) (.var z)) (carryForm oneBV (negBV A) .zero)
                ((TermPredForm.ofCarry oneBV (negBV A)).pred_shape _ _ _ _ _ (fun _ _ _ _ _ => rfl)
                  fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self))).1 (by v0r) (by v0r))
              (v0W hc0 (by v0r) (by v0r)))
          have hone_z : V0ExtProof [.eq (.var z) .zero] [oneBV.bitAt (.var z)] :=
            v0A1 (.eq (.var z) .zero) (oneBV.bitAt (.var z)) rfl rfl
              fun ρ L h1 => by dsimp only [oneBV, satArithAtomP, NumTerm.evalLen] at h1 ⊢; exact h1
          have hA_z0 : V0ExtProof [.eq (.var z) .zero] [(A.bitAt (.var z)).iff (A.bitAt .zero)] :=
            v0ShapeEqCond [.eq (.var z) .zero] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
              (A.bitAt (.var z)) (A.bitAt .zero)
              (A.bitAt_shape _ _ _ _ _ (fun _ _ _ _ _ => rfl) fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self))
            |> fun p => v0IffR _ _ (v0W p.1 (by v0r) (by v0r)) (v0W p.2 (by v0r) (by v0r))
          have hzAll_eq : V0ExtProof [.eq (.var z) .zero] [(zAll (.add (.var z) .one)).iff (.neg (A.bitAt .zero))] :=
            v0IffR _ _
              (v0Cut1 (.lt .zero (.add (.var z) .one))
                (v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
                (v0W (v0BAllUse kv (.add (.var z) .one) .zero
                  (Γ := [.lt .zero (.add (.var z) .one)]) (Δ := [.neg (A.bitAt .zero)])
                  (.neg (A.bitAt (.var kv))) (.neg (A.bitAt .zero))
                  (A.bitAt_shape [] (updateEnv NumTerm.var kv .zero) NumTerm.var (.var kv) .zero
                    (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [kv]; omega)])
                    (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
                  (v0W (.ax (.lt .zero (.add (.var z) .one))) (by v0r) (by v0r))
                  (v0W (.ax (.neg (A.bitAt .zero))) (by v0r) (by v0r))) (by v0r) (by v0r)))
              (v0BAllIntro kv (.add (.var z) .one) (.neg (A.bitAt (.var kv))) (fun j => .neg (A.bitAt (.var j)))
                (fun j _ => A.bitAt_shape [] (updateEnv NumTerm.var kv (.var j)) NumTerm.var (.var kv) (.var j)
                  (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [kv]; omega)])
                  (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
                fun j hj => v0Cut1 (.eq (.var j) .zero)
                  (v0A2 (.eq (.var z) .zero) (.lt (.var j) (.add (.var z) .one)) (.eq (.var j) .zero) rfl rfl rfl
                    fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
                  (v0W (v0ShapeEqCond [.eq (.var j) .zero] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
                    (.neg (A.bitAt .zero)) (.neg (A.bitAt (.var j)))
                    (A.bitAt_shape _ _ _ _ _ (fun _ _ _ _ _ => rfl) fun ρ L hC =>
                      (of_decide_eq_true (hC _ List.mem_cons_self)).symm)).1 (by v0r) (by v0r)))
          have hlt1 : V0ExtProof [] [.lt .zero (.add (.var z) .one)] :=
            v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]
          exact v0Cut1 _ (v0W hsucc (by v0r) (by v0r))
            (v0Cut1 _ (v0W hcz (by v0r) (by v0r))
              (v0Cut1 _ (v0W hone_z (by v0r) (by v0r))
                (v0Cut1 _ (v0W hA_z0 (by v0r) (by v0r))
                  (v0Cut1 _ (v0W hzAll_eq (by v0r) (by v0r))
                    (v0Cut0 _ hlt1
                      (v0W (buildV0ExtTT (v0EnvOf [carryForm oneBV (negBV A) (.add (.var z) .one),
                          oneBV.bitAt (.var z), A.bitAt (.var z), carryForm oneBV (negBV A) (.var z),
                          A.bitAt .zero, .lt .zero (.add (.var z) .one), zAll (.add (.var z) .one)]) 7
                        [.iff (.atom 0) (.majS (.atom 1) (.neg (.atom 2)) (.atom 3)),
                         .neg (.atom 3), .atom 1, .iff (.atom 2) (.atom 4),
                         .atom 5, .iff (.atom 6) (.neg (.atom 4))]
                        [.iff (.atom 0) (.and (.atom 5) (.atom 6))] rfl) (by v0r) (by v0r))))))))
        (by
          -- Positive bit `0 < z`: `oneBV[z] = 0`, so `carry(z+1) ↔ ¬A[z] ∧ carry(z) ↔ (0 < z+1 ∧ ∀ j < z+1, ¬A[j])`.
          have hOne_f : V0ExtProof [oneBV.bitAt (.var z), .lt .zero (.var z)] [] :=
            v0ABot2 (oneBV.bitAt (.var z)) (.lt .zero (.var z)) rfl rfl
              fun ρ L h1 h2 => by dsimp only [oneBV, satArithAtomP, NumTerm.evalLen] at h1 h2; omega
          have hzAll_step : V0ExtProof [.lt .zero (.var z)]
              [(zAll (.add (.var z) .one)).iff (.and (zAll (.var z)) (.neg (A.bitAt (.var z))))] :=
            v0IffR _ _
              (.andR _ _
                (v0BAllIntro kv (.var z) (.neg (A.bitAt (.var kv))) (fun j => .neg (A.bitAt (.var j)))
                  (fun j _ => A.bitAt_shape [] (updateEnv NumTerm.var kv (.var j)) NumTerm.var (.var kv) (.var j)
                    (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [kv]; omega)])
                    (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
                  fun j hj => v0Cut1 (.lt (.var j) (.add (.var z) .one))
                    (v0A1 (.lt (.var j) (.var z)) (.lt (.var j) (.add (.var z) .one)) rfl rfl
                      fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega)
                    (v0W (v0BAllUse kv (.add (.var z) .one) (.var j)
                      (Γ := [.lt (.var j) (.add (.var z) .one)]) (Δ := [.neg (A.bitAt (.var j))])
                      (.neg (A.bitAt (.var kv))) (.neg (A.bitAt (.var j)))
                      (A.bitAt_shape [] (updateEnv NumTerm.var kv (.var j)) NumTerm.var (.var kv) (.var j)
                        (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [kv]; omega)])
                        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
                      (v0W (.ax (.lt (.var j) (.add (.var z) .one))) (by v0r) (by v0r))
                      (v0W (.ax (.neg (A.bitAt (.var j)))) (by v0r) (by v0r))) (by v0r) (by v0r)))
                (v0Cut1 (.lt (.var z) (.add (.var z) .one))
                  (v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen])
                  (v0W (v0BAllUse kv (.add (.var z) .one) (.var z)
                    (Γ := [.lt (.var z) (.add (.var z) .one)]) (Δ := [.neg (A.bitAt (.var z))])
                    (.neg (A.bitAt (.var kv))) (.neg (A.bitAt (.var z)))
                    (A.bitAt_shape [] (updateEnv NumTerm.var kv (.var z)) NumTerm.var (.var kv) (.var z)
                      (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [kv]; omega)])
                      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
                    (v0W (.ax (.lt (.var z) (.add (.var z) .one))) (by v0r) (by v0r))
                    (v0W (.ax (.neg (A.bitAt (.var z)))) (by v0r) (by v0r))) (by v0r) (by v0r))))
              (v0AndL _ _ (v0BAllIntro kv (.add (.var z) .one) (.neg (A.bitAt (.var kv)))
                (fun j => .neg (A.bitAt (.var j)))
                (fun j _ => A.bitAt_shape [] (updateEnv NumTerm.var kv (.var j)) NumTerm.var (.var kv) (.var j)
                  (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [kv]; omega)])
                  (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
                fun j _ => by
                  have hsplit : V0ExtProof [.lt (.var j) (.add (.var z) .one)]
                      [.or (.lt (.var j) (.var z)) (.eq (.var j) (.var z))] :=
                    v0W (.orR₁ _ _ (v0SwapR _ _ (.orR₂ _ _ (v0SwapR _ _
                      (.basicArith (Γ := [.lt (.var j) (.add (.var z) .one)])
                        (Δ := [.lt (.var j) (.var z), .eq (.var j) (.var z)])
                        (fun _ hφ => by
                          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hφ
                          rcases hφ with rfl | rfl | rfl <;> rfl)
                        fun ρ L ha => by
                        have hlt : ρ j < ρ z + 1 :=
                          of_decide_eq_true (ha (.lt (.var j) (.add (.var z) .one)) List.mem_cons_self)
                        dsimp only [satArithAtom, NumTerm.evalLen]
                        by_cases h1 : ρ j < ρ z
                        · exact ⟨_, List.mem_cons_self, decide_eq_true h1⟩
                        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
                            (by change decide (ρ j = ρ z) = true; exact decide_eq_true (by omega))⟩)))))
                      (by v0r) (by v0r)
                  exact v0Cut1 (.or (.lt (.var j) (.var z)) (.eq (.var j) (.var z)))
                    (v0W hsplit (by v0r) (by v0r))
                    (.orL _ _
                      (v0W (v0BAllUse kv (.var z) (.var j)
                        (Γ := [zAll (.var z), .lt (.var j) (.var z)]) (Δ := [.neg (A.bitAt (.var j))])
                        (.neg (A.bitAt (.var kv))) (.neg (A.bitAt (.var j)))
                        (A.bitAt_shape [] (updateEnv NumTerm.var kv (.var j)) NumTerm.var (.var kv) (.var j)
                          (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [kv]; omega)])
                          (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
                        (v0W (.ax (.lt (.var j) (.var z))) (by v0r) (by v0r))
                        (v0W (.ax (.neg (A.bitAt (.var j)))) (by v0r) (by v0r))) (by v0r) (by v0r))
                      (v0W (v0ShapeEqCond [.eq (.var j) (.var z)]
                        (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
                        (.neg (A.bitAt (.var z))) (.neg (A.bitAt (.var j)))
                        (A.bitAt_shape _ _ _ _ _ (fun _ _ _ _ _ => rfl) fun ρ L hC =>
                          (of_decide_eq_true (hC _ List.mem_cons_self)).symm)).1 (by v0r) (by v0r)))))
          have hlt1 : V0ExtProof [] [.lt .zero (.add (.var z) .one)] :=
            v0ATrue _ rfl fun _ _ => by simp [satArithAtom, NumTerm.evalLen]
          exact v0Cut1 _ (v0W hsucc (by v0r) (by v0r))
            (v0Cut1 _ (v0W (.negR _ hOne_f) (by v0r) (by v0r))
              (v0Cut1 _ (v0W hzAll_step (by v0r) (by v0r))
                (v0Cut0 _ hlt1
                  (v0W (buildV0ExtTT (v0EnvOf [carryForm oneBV (negBV A) (.add (.var z) .one),
                      oneBV.bitAt (.var z), A.bitAt (.var z), carryForm oneBV (negBV A) (.var z),
                      .lt .zero (.var z), zAll (.var z),
                      .lt .zero (.add (.var z) .one), zAll (.add (.var z) .one)]) 8
                    [.iff (.atom 0) (.majS (.atom 1) (.neg (.atom 2)) (.atom 3)),
                     .iff (.atom 3) (.and (.atom 4) (.atom 5)),
                     .neg (.atom 1), .atom 4, .atom 6,
                     .iff (.atom 7) (.and (.atom 5) (.neg (.atom 2)))]
                    [.iff (.atom 0) (.and (.atom 6) (.atom 7))] rfl) (by v0r) (by v0r))))))
  have hz_eq : V0ExtProof [zAll wTerm] [binEqForm A zeroBV wTerm] :=
    v0_binEq_intro A zeroBV wTerm [zAll wTerm] [] fun k _ =>
      v0Cut1 (.neg (A.bitAt (.var k)))
        (v0W (v0BAllUse kv wTerm (.var k)
          (Γ := [.lt (.var k) wTerm]) (Δ := [.neg (A.bitAt (.var k))])
          (.neg (A.bitAt (.var kv))) (.neg (A.bitAt (.var k)))
          (A.bitAt_shape [] (updateEnv NumTerm.var kv (.var k)) NumTerm.var (.var kv) (.var k)
            (fun y hy _ _ _ => by rw [updateEnv_ne _ _ (by dsimp only [kv]; omega)])
            (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
          (v0W (.ax (.lt (.var k) wTerm)) (by v0r) (by v0r))
          (v0W (.ax (.neg (A.bitAt (.var k)))) (by v0r) (by v0r))) (by v0r) (by v0r))
        (v0W (buildV0ExtTT (v0EnvOf [A.bitAt (.var k)]) 1 [.neg (.atom 0)] [.iff (.atom 0) (.const false)] rfl)
          (by v0r) (by v0r))
  exact .negR _ (v0Cut0 _ hind (v0Cut1 (zAll wTerm)
    (v0W (buildV0ExtTT (v0EnvOf [carryForm oneBV (negBV A) wTerm, .lt .zero wTerm, zAll wTerm]) 3
      [.iff (.atom 0) (.and (.atom 1) (.atom 2)), .atom 0] [.atom 2] rfl) (by v0r) (by v0r))
    (v0Cut1 (binEqForm A zeroBV wTerm) (v0W hz_eq (by v0r) (by v0r))
      (v0W (.negL _ (.ax (binEqForm A zeroBV wTerm))) (by v0r) (by v0r)))))

end PNP.VTC0PKTReflection
