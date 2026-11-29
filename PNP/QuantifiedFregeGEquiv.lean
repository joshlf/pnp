import PNP.QuantifiedFregeG0AndG1Star
import PNP.BussS12WitnessingCore
import PNP.BussS12Witnessing
import PNP.T12PLSCore
import PNP.KPTStudentTeacherAndT12PLS

/-!
# `G_1^* ≡_p Extended Frege` Witnessing Simulation and Bounded Arithmetic ↔ `G_i` Translations

This module completes the Krajíček–Pudlák (1990) formalization started in
`PNP.QuantifiedFregeGCore` and `PNP.QuantifiedFregeG0AndG1Star`:

1. **Reverse Simulation `G_1^* ≤_p EF` and Theorem 2 (`g1Star_p_equiv_ef`):**
   - Constructive Extended Frege witnessing extraction (`efOfG1Star`, `ef_p_simulates_g1Star`)
     from arbitrary tree-like `G_1^*` derivations of quantifier-free sequents, using fresh `EF`
     extension variables for `∃R`/`∀L` witnesses and constant-gate `ite` MUX extensions for
     branching rules and contraction, completing `G_1^* ≡_p Extended Frege`.
2. **Propositional Bit-Vector Arithmetic and Bounded Arithmetic ↔ `G_i` Translations:**
   - Bit-vector arithmetic in quantifier-free `QForm` with `G_0^*` proofs of core arithmetic laws.
   - `S¹₂` / `Σ^q_1-PIND` → `G_1^* ≡_p EF` (`g1Star_sigma1q_pind`, `ef_sigma1q_pind`,
     `s12_translates_to_g1Star_and_ef`) wired to `PNP.BussS12WitnessingCore.S12Proof`.
   - `T¹₂` / binary-doubling `IND` → `G_1 ≤_p G_2^*` (`g1_sigma0q_binary_ind`,
     `g2Star_sigma0q_binary_ind`, `g1_sigma1q_lind`, `t12_translates_to_g1_and_g2Star`) wired to
     `PNP.T12PLSCore.T12Proof` and `PNP.KPTStudentTeacherAndT12PLS`.
3. **Superpolynomial Lower-Bound Transfers & Grand Synthesis (`g_hierarchy_and_bounded_arith_synthesis`).**
-/

set_option autoImplicit false

namespace PNP.QuantifiedFregeG

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

private abbrev ev0 {k : Nat} (h : 0 < k := by decide) : FregeFormula k := .var ⟨0, h⟩
private abbrev ev1 {k : Nat} (h : 1 < k := by decide) : FregeFormula k := .var ⟨1, h⟩
private abbrev ev2 {k : Nat} (h : 2 < k := by decide) : FregeFormula k := .var ⟨2, h⟩
private abbrev ev3 {k : Nat} (h : 3 < k := by decide) : FregeFormula k := .var ⟨3, h⟩
private abbrev efNeg {k : Nat} (φ : FregeFormula k) : FregeFormula k := φ.neg

/-! ### Direction 2: Extended Frege Witnessing Simulation of Tree-Like `G_1^*` (`G_1^* ≤_p EF`) -/

private def csMuxAndR_T :=
  mkSch4 (.imp (.imp ev2 (fregeOr ev1 ev3)) (.imp ev0 (.imp ev2 (fregeOr (fregeAnd ev0 ev1) ev3))))
private def csMuxAndR_F :=
  mkSch4 (.imp (.imp ev2 (fregeOr ev0 ev3)) (.imp (efNeg ev0) (.imp ev2 (fregeOr (fregeAnd ev0 ev1) ev3))))
private def csMuxOrL_T :=
  mkSch4 (.imp (.imp (fregeAnd ev0 ev2) ev3) (.imp ev0 (.imp (fregeAnd (fregeOr ev0 ev1) ev2) ev3)))
private def csMuxOrL_F :=
  mkSch4 (.imp (.imp (fregeAnd ev1 ev2) ev3) (.imp (efNeg ev0) (.imp (fregeAnd (fregeOr ev0 ev1) ev2) ev3)))
private def csMuxImpL_T :=
  mkSch4 (.imp (.imp (fregeAnd ev1 ev2) ev3) (.imp ev0 (.imp (fregeAnd (.imp ev0 ev1) ev2) ev3)))
private def csMuxImpL_F :=
  mkSch4 (.imp (.imp ev2 (fregeOr ev0 ev3)) (.imp (efNeg ev0) (.imp (fregeAnd (.imp ev0 ev1) ev2) ev3)))
private def csMuxCut_T := mkSch3 (.imp (.imp (fregeAnd ev0 ev1) ev2) (.imp ev0 (.imp ev1 ev2)))
private def csMuxCut_F := mkSch3 (.imp (.imp ev1 (fregeOr ev0 ev2)) (.imp (efNeg ev0) (.imp ev1 ev2)))
private def csMuxConR_T := mkSch3 (.imp ev0 (.imp ev1 (fregeOr ev0 ev2)))
private def csMuxConR_F :=
  mkSch4 (.imp (.imp ev2 (fregeOr ev0 (fregeOr ev1 ev3))) (.imp (efNeg ev0) (.imp ev2 (fregeOr ev1 ev3))))
private def csMuxConL_T :=
  mkSch4 (.imp (.imp (fregeAnd ev0 (fregeAnd ev1 ev2)) ev3) (.imp ev0 (.imp (fregeAnd ev1 ev2) ev3)))
private def csMuxConL_F := mkSch3 (.imp (efNeg ev0) (.imp (fregeAnd ev0 ev1) ev2))
private def csExRStep :=
  mkSch4 (.imp (fregeIff ev0 ev1) (.imp (.imp ev2 (fregeOr ev0 ev3)) (.imp ev2 (fregeOr ev1 ev3))))
private def csAllLStep :=
  mkSch4 (.imp (fregeIff ev0 ev1) (.imp (.imp (fregeAnd ev0 ev2) ev3) (.imp (fregeAnd ev1 ev2) ev3)))

private theorem liftF_qToFregeEnv {N₁ N₂ : Nat} (h : N₁ ≤ N₂) {env : Nat → WitVal}
    (henv : ∀ v, witLt N₁ (env v)) {B : QForm} (hB : IsQFree B = true) :
    liftF h (qToFregeEnv N₁ env B) = qToFregeEnv N₂ env B := by
  have h1' := (Bool.and_eq_true _ _).mp hB
  have hq1 := instWitAux_of_noQuant_lc (N := N₁) (benv := []) (env := env) true B [] h1'.1 h1'.2
  have hq2 := instWitAux_of_noQuant_lc (N := N₂) (benv := []) (env := env) true B [] h1'.1 h1'.2
  have hl := (liftF_instWitAux h henv true B [] [] (fun _ hx => False.elim (List.not_mem_nil hx))
    (fun _ hx => False.elim (List.not_mem_nil hx))).1
  rw [hq1, hq2] at hl; exact hl.symm

private def inCountL (A : QForm) : Nat := if IsSigmaQ 1 A then witCount true A else 0
private def outCountL (A : QForm) : Nat := if IsSigmaQ 1 A then 0 else witCount false A
private def inCountR (A : QForm) : Nat := if IsSigmaQ 1 A then 0 else witCount false A
private def outCountR (A : QForm) : Nat := if IsSigmaQ 1 A then witCount true A else 0

private def instL (N : Nat) (env : Nat → WitVal) (A : QForm) (inW outW : List WitVal) : FregeFormula N :=
  if IsSigmaQ 1 A then instWit N env true A inW else instWit N env false A outW

private def instR (N : Nat) (env : Nat → WitVal) (A : QForm) (inW outW : List WitVal) : FregeFormula N :=
  if IsSigmaQ 1 A then instWit N env true A outW else instWit N env false A inW

private theorem witCount_of_noQuant (pos : Bool) : ∀ A : QForm, noQuant A = true → witCount pos A = 0
  | .bot, _ | .top, _ | .fvar _, _ | .bvar _, _ => rfl
  | .neg φ, h => witCount_of_noQuant (!pos) φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [noQuant, Bool.and_eq_true] at h
      simp only [witCount, witCount_of_noQuant pos φ h.1, witCount_of_noQuant pos ψ h.2]
  | .imp φ ψ, h => by
      simp only [noQuant, Bool.and_eq_true] at h
      simp only [witCount, witCount_of_noQuant (!pos) φ h.1, witCount_of_noQuant pos ψ h.2]
  | .ex _, h | .all _, h => Bool.noConfusion h

private theorem witCount_of_isQFree (pos : Bool) {A : QForm} (h : IsQFree A = true) :
    witCount pos A = 0 :=
  witCount_of_noQuant pos A ((Bool.and_eq_true _ _).mp h).1

private theorem instWit_of_isQFree (N : Nat) (env : Nat → WitVal) (pos : Bool) {A : QForm}
    (h : IsQFree A = true) (ws : List WitVal) :
    instWit N env pos A ws = qToFregeEnv N env A := by
  have h1 := (Bool.and_eq_true _ _).mp h
  exact congrArg Prod.fst (instWitAux_of_noQuant_lc (N := N) (benv := []) (env := env) pos A ws h1.1 h1.2)

private theorem inCountL_of_pi1 {A : QForm} (h : IsPiQ 1 A = true) : inCountL A = 0 := by
  unfold inCountL; split
  · rename_i hs; exact witCount_of_isQFree true (isQFree_of_sig1_pi1 hs h)
  · rfl

private theorem outCountL_of_pi1 {A : QForm} (h : IsPiQ 1 A = true) : outCountL A = witCount false A := by
  unfold outCountL; split
  · rename_i hs; exact (witCount_of_isQFree false (isQFree_of_sig1_pi1 hs h)).symm
  · rfl

private theorem inCountR_of_pi1 {A : QForm} (h : IsPiQ 1 A = true) : inCountR A = witCount false A := by
  unfold inCountR; split
  · rename_i hs; exact (witCount_of_isQFree false (isQFree_of_sig1_pi1 hs h)).symm
  · rfl

private theorem outCountR_of_pi1 {A : QForm} (h : IsPiQ 1 A = true) : outCountR A = 0 := by
  unfold outCountR; split
  · rename_i hs; exact witCount_of_isQFree true (isQFree_of_sig1_pi1 hs h)
  · rfl

private theorem instL_of_pi1 (N : Nat) (env : Nat → WitVal) {A : QForm} (h : IsPiQ 1 A = true)
    (inW outW : List WitVal) : instL N env A inW outW = instWit N env false A outW := by
  unfold instL; split
  · rename_i hs
    have hqf := isQFree_of_sig1_pi1 hs h
    rw [instWit_of_isQFree N env true hqf, instWit_of_isQFree N env false hqf]
  · rfl

private theorem instR_of_pi1 (N : Nat) (env : Nat → WitVal) {A : QForm} (h : IsPiQ 1 A = true)
    (inW outW : List WitVal) : instR N env A inW outW = instWit N env false A inW := by
  unfold instR; split
  · rename_i hs
    have hqf := isQFree_of_sig1_pi1 hs h
    rw [instWit_of_isQFree N env true hqf, instWit_of_isQFree N env false hqf]
  · rfl

private theorem liftF_instWit_eq {N₁ N₂ : Nat} (h : N₁ ≤ N₂) {env : Nat → WitVal}
    (henv : ∀ v, witLt N₁ (env v)) (pos : Bool) (A : QForm) (ws : List WitVal)
    (hws : ∀ x ∈ ws, witLt N₁ x) :
    liftF h (instWit N₁ env pos A ws) = instWit N₂ env pos A ws :=
  (liftF_instWitAux h henv pos A [] ws (fun _ hx => False.elim (List.not_mem_nil hx)) hws).1.symm

private def WitsOk (N : Nat) (cnt : QForm → Nat) : List QForm → List (List WitVal) → Prop
  | [], ws => ws = []
  | _ :: _, [] => False
  | A :: As, w :: ws => w.length = cnt A ∧ (∀ x ∈ w, witLt N x) ∧ WitsOk N cnt As ws

private theorem WitsOk.mono {N₁ N₂ : Nat} (h : N₁ ≤ N₂) {cnt : QForm → Nat} :
    ∀ {As : List QForm} {ws : List (List WitVal)}, WitsOk N₁ cnt As ws → WitsOk N₂ cnt As ws
  | [], _, hw => hw
  | _ :: _, [], hw => hw.elim
  | _ :: _, _ :: _, ⟨hl, hlt, hr⟩ => ⟨hl, fun x hx => witLt_mono h (hlt x hx), WitsOk.mono h hr⟩

private theorem WitsOk.length_eq {N : Nat} {cnt : QForm → Nat} :
    ∀ {As : List QForm} {ws : List (List WitVal)}, WitsOk N cnt As ws → ws.length = As.length
  | [], _, hw => by rw [hw] ; rfl
  | _ :: _, [], hw => hw.elim
  | _ :: _, _ :: _, ⟨_, _, hr⟩ => congrArg Nat.succ (WitsOk.length_eq hr)

private theorem witsOk_cons_nil {N : Nat} {cnt : QForm → Nat} {A : QForm} {As : List QForm}
    {ws : List (List WitVal)} (h0 : cnt A = 0) (hr : WitsOk N cnt As ws) :
    WitsOk N cnt (A :: As) ([] :: ws) :=
  ⟨h0.symm, fun _ hx => False.elim (List.not_mem_nil hx), hr⟩

private theorem witLt_append {N : Nat} {w₁ w₂ : List WitVal}
    (h₁ : ∀ x ∈ w₁, witLt N x) (h₂ : ∀ x ∈ w₂, witLt N x) : ∀ x ∈ w₁ ++ w₂, witLt N x :=
  fun x hx => (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

private def dummyWits (cnt : QForm → Nat) (As : List QForm) : List (List WitVal) :=
  As.map (fun A => List.replicate (cnt A) none)

private theorem witsOk_dummy (N : Nat) (cnt : QForm → Nat) :
    ∀ As : List QForm, WitsOk N cnt As (dummyWits cnt As)
  | [] => rfl
  | A :: As =>
      ⟨List.length_replicate,
       fun x hx => by have h := List.eq_of_mem_replicate hx; subst h; trivial,
       witsOk_dummy N cnt As⟩

private theorem witsOk_append {N : Nat} {cnt : QForm → Nat} :
    ∀ {A₁ A₂ : List QForm} {w₁ w₂ : List (List WitVal)},
      WitsOk N cnt A₁ w₁ → WitsOk N cnt A₂ w₂ → WitsOk N cnt (A₁ ++ A₂) (w₁ ++ w₂)
  | [], _, _, _, h1, h2 => by rw [h1]; exact h2
  | _ :: _, _, [], _, h1, _ => h1.elim
  | _ :: _, _, _ :: _, _, ⟨hl, hlt, hr⟩, h2 => ⟨hl, hlt, witsOk_append hr h2⟩

private theorem witsOk_split {N : Nat} {cnt : QForm → Nat} :
    ∀ (A₁ A₂ : List QForm) (ws : List (List WitVal)),
      WitsOk N cnt (A₁ ++ A₂) ws →
      WitsOk N cnt A₁ (ws.take A₁.length) ∧ WitsOk N cnt A₂ (ws.drop A₁.length)
  | [], _, _, hw => ⟨rfl, hw⟩
  | _ :: _, _, [], hw => hw.elim
  | _ :: A₁, A₂, _ :: ws, ⟨hl, hlt, hr⟩ =>
      let ⟨h1, h2⟩ := witsOk_split A₁ A₂ ws hr
      ⟨⟨hl, hlt, h1⟩, h2⟩

private def instListL (N : Nat) (env : Nat → WitVal) :
    List QForm → List (List WitVal) → List (List WitVal) → List (FregeFormula N)
  | [], _, _ => []
  | A :: Γ, inWs, outWs =>
      instL N env A (inWs.headD []) (outWs.headD []) :: instListL N env Γ inWs.tail outWs.tail

private def instListR (N : Nat) (env : Nat → WitVal) :
    List QForm → List (List WitVal) → List (List WitVal) → List (FregeFormula N)
  | [], _, _ => []
  | A :: Δ, inWs, outWs =>
      instR N env A (inWs.headD []) (outWs.headD []) :: instListR N env Δ inWs.tail outWs.tail

private abbrev seqL (N : Nat) (env : Nat → WitVal) (Γ : List QForm) (inL outL : List (List WitVal)) :
    FregeFormula N :=
  fregeConj (instListL N env Γ inL outL)

private abbrev seqR (N : Nat) (env : Nat → WitVal) (Δ : List QForm) (inR outR : List (List WitVal)) :
    FregeFormula N :=
  fregeDisj (instListR N env Δ inR outR)

private theorem instListL_cons {N : Nat} {env : Nat → WitVal} {A : QForm} {Γ : List QForm}
    {i o : List WitVal} {is os : List (List WitVal)} :
    instListL N env (A :: Γ) (i :: is) (o :: os) = instL N env A i o :: instListL N env Γ is os := rfl

private theorem instListR_cons {N : Nat} {env : Nat → WitVal} {A : QForm} {Δ : List QForm}
    {i o : List WitVal} {is os : List (List WitVal)} :
    instListR N env (A :: Δ) (i :: is) (o :: os) = instR N env A i o :: instListR N env Δ is os := rfl

private theorem instListL_append (N : Nat) (env : Nat → WitVal) :
    ∀ (A₁ A₂ : List QForm) (i₁ i₂ o₁ o₂ : List (List WitVal)),
      i₁.length = A₁.length → o₁.length = A₁.length →
      instListL N env (A₁ ++ A₂) (i₁ ++ i₂) (o₁ ++ o₂) =
        instListL N env A₁ i₁ o₁ ++ instListL N env A₂ i₂ o₂
  | [], _, [], _, [], _, _, _ => rfl
  | _ :: _, _, [], _, _, _, hi, _ | [], _, _ :: _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _, _, _, [], _, _, ho | [], _, _, _, _ :: _, _, _, ho => by simp at ho
  | A :: A₁, A₂, wi :: i₁, i₂, wo :: o₁, o₂, hi, ho => by
      simp only [List.cons_append, instListL_cons]
      exact congrArg _ (instListL_append N env A₁ A₂ i₁ i₂ o₁ o₂ (Nat.succ_inj.mp hi) (Nat.succ_inj.mp ho))

private theorem instListR_append (N : Nat) (env : Nat → WitVal) :
    ∀ (A₁ A₂ : List QForm) (i₁ i₂ o₁ o₂ : List (List WitVal)),
      i₁.length = A₁.length → o₁.length = A₁.length →
      instListR N env (A₁ ++ A₂) (i₁ ++ i₂) (o₁ ++ o₂) =
        instListR N env A₁ i₁ o₁ ++ instListR N env A₂ i₂ o₂
  | [], _, [], _, [], _, _, _ => rfl
  | _ :: _, _, [], _, _, _, hi, _ | [], _, _ :: _, _, _, _, hi, _ => by simp at hi
  | _ :: _, _, _, _, [], _, _, ho | [], _, _, _, _ :: _, _, _, ho => by simp at ho
  | A :: A₁, A₂, wi :: i₁, i₂, wo :: o₁, o₂, hi, ho => by
      simp only [List.cons_append, instListR_cons]
      exact congrArg _ (instListR_append N env A₁ A₂ i₁ i₂ o₁ o₂ (Nat.succ_inj.mp hi) (Nat.succ_inj.mp ho))

private theorem liftF_instListL {N₁ N₂ : Nat} (h : N₁ ≤ N₂) {env : Nat → WitVal}
    (henv : ∀ v, witLt N₁ (env v)) :
    ∀ (Γ : List QForm) (inWs outWs : List (List WitVal)),
      WitsOk N₁ inCountL Γ inWs → WitsOk N₁ outCountL Γ outWs →
      (instListL N₁ env Γ inWs outWs).map (liftF h) = instListL N₂ env Γ inWs outWs
  | [], _, _, _, _ => rfl
  | A :: Γ, [], _, hi, _ => hi.elim
  | A :: Γ, _, [], _, ho => ho.elim
  | A :: Γ, wi :: inWs, wo :: outWs, ⟨_, hiLt, hiR⟩, ⟨_, hoLt, hoR⟩ => by
      simp only [instListL, List.map_cons, List.headD_cons, List.tail_cons]
      refine congrArg₂ List.cons ?_ (liftF_instListL h henv Γ inWs outWs hiR hoR)
      unfold instL; split
      · exact liftF_instWit_eq h henv true A wi hiLt
      · exact liftF_instWit_eq h henv false A wo hoLt

private theorem liftF_instListR {N₁ N₂ : Nat} (h : N₁ ≤ N₂) {env : Nat → WitVal}
    (henv : ∀ v, witLt N₁ (env v)) :
    ∀ (Δ : List QForm) (inWs outWs : List (List WitVal)),
      WitsOk N₁ inCountR Δ inWs → WitsOk N₁ outCountR Δ outWs →
      (instListR N₁ env Δ inWs outWs).map (liftF h) = instListR N₂ env Δ inWs outWs
  | [], _, _, _, _ => rfl
  | A :: Δ, [], _, hi, _ => hi.elim
  | A :: Δ, _, [], _, ho => ho.elim
  | A :: Δ, wi :: inWs, wo :: outWs, ⟨_, hiLt, hiR⟩, ⟨_, hoLt, hoR⟩ => by
      simp only [instListR, List.map_cons, List.headD_cons, List.tail_cons]
      refine congrArg₂ List.cons ?_ (liftF_instListR h henv Δ inWs outWs hiR hoR)
      unfold instR; split
      · exact liftF_instWit_eq h henv true A wo hoLt
      · exact liftF_instWit_eq h henv false A wi hiLt

private theorem liftF_conj_L {N₁ N₂ : Nat} (h : N₁ ≤ N₂) {env : Nat → WitVal}
    (henv : ∀ v, witLt N₁ (env v)) (Γ : List QForm) (inL outL : List (List WitVal))
    (hiL : WitsOk N₁ inCountL Γ inL) (hoL : WitsOk N₁ outCountL Γ outL) :
    liftF h (fregeConj (instListL N₁ env Γ inL outL)) =
      fregeConj (instListL N₂ env Γ inL outL) := by
  rw [liftF_fregeConj, liftF_instListL h henv Γ inL outL hiL hoL]

private theorem liftF_disj_R {N₁ N₂ : Nat} (h : N₁ ≤ N₂) {env : Nat → WitVal}
    (henv : ∀ v, witLt N₁ (env v)) (Δ : List QForm) (inR outR : List (List WitVal))
    (hiR : WitsOk N₁ inCountR Δ inR) (hoR : WitsOk N₁ outCountR Δ outR) :
    liftF h (fregeDisj (instListR N₁ env Δ inR outR)) =
      fregeDisj (instListR N₂ env Δ inR outR) := by
  rw [liftF_fregeDisj, liftF_instListR h henv Δ inR outR hiR hoR]

private theorem instListL_env_congr (N : Nat) {env₁ env₂ : Nat → WitVal} :
    ∀ (Γ : List QForm) (inWs outWs : List (List WitVal)),
      (∀ A ∈ Γ, ∀ v, usesVarQ v A = true → env₁ v = env₂ v) →
      instListL N env₁ Γ inWs outWs = instListL N env₂ Γ inWs outWs
  | [], _, _, _ => rfl
  | A :: Γ, inWs, outWs, h => by
      simp only [instListL]
      refine congrArg₂ List.cons ?_
        (instListL_env_congr N Γ inWs.tail outWs.tail (fun B hB => h B (List.mem_cons_of_mem _ hB)))
      unfold instL; split
      · exact congrArg Prod.fst (instWitAux_env_congr N true A [] _ (h A List.mem_cons_self))
      · exact congrArg Prod.fst (instWitAux_env_congr N false A [] _ (h A List.mem_cons_self))

private theorem instListR_env_congr (N : Nat) {env₁ env₂ : Nat → WitVal} :
    ∀ (Δ : List QForm) (inWs outWs : List (List WitVal)),
      (∀ A ∈ Δ, ∀ v, usesVarQ v A = true → env₁ v = env₂ v) →
      instListR N env₁ Δ inWs outWs = instListR N env₂ Δ inWs outWs
  | [], _, _, _ => rfl
  | A :: Δ, inWs, outWs, h => by
      simp only [instListR]
      refine congrArg₂ List.cons ?_
        (instListR_env_congr N Δ inWs.tail outWs.tail (fun B hB => h B (List.mem_cons_of_mem _ hB)))
      unfold instR; split
      · exact congrArg Prod.fst (instWitAux_env_congr N true A [] _ (h A List.mem_cons_self))
      · exact congrArg Prod.fst (instWitAux_env_congr N false A [] _ (h A List.mem_cons_self))

private theorem instListL_of_allQFree (N : Nat) (env : Nat → WitVal) :
    ∀ (Γ : List QForm) (inWs outWs : List (List WitVal)),
      allSigOrPi 0 Γ = true →
      instListL N env Γ inWs outWs = Γ.map (qToFregeEnv N env)
  | [], _, _, _ => rfl
  | A :: Γ, inWs, outWs, h => by
      simp only [allSigOrPi_cons, isSigOrPi_zero, Bool.and_eq_true] at h
      simp only [instListL, List.map_cons]
      refine congrArg₂ List.cons ?_ (instListL_of_allQFree N env Γ inWs.tail outWs.tail h.2)
      unfold instL; split
      · exact instWit_of_isQFree N env true h.1 _
      · exact instWit_of_isQFree N env false h.1 _

private theorem instListR_of_allQFree (N : Nat) (env : Nat → WitVal) :
    ∀ (Δ : List QForm) (inWs outWs : List (List WitVal)),
      allSigOrPi 0 Δ = true →
      instListR N env Δ inWs outWs = Δ.map (qToFregeEnv N env)
  | [], _, _, _ => rfl
  | A :: Δ, inWs, outWs, h => by
      simp only [allSigOrPi_cons, isSigOrPi_zero, Bool.and_eq_true] at h
      simp only [instListR, List.map_cons]
      refine congrArg₂ List.cons ?_ (instListR_of_allQFree N env Δ inWs.tail outWs.tail h.2)
      unfold instR; split
      · exact instWit_of_isQFree N env true h.1 _
      · exact instWit_of_isQFree N env false h.1 _

private def findIdxMem {α : Type} [DecidableEq α] (a : α) :
    (l : List α) → a ∈ l → { k : Nat // k < l.length ∧ l.getD k a = a }
  | [], h => False.elim (List.not_mem_nil h)
  | x :: rest, h =>
      if hax : a = x then ⟨0, Nat.zero_lt_succ _, by subst hax; rfl⟩
      else
        let r := findIdxMem a rest ((List.mem_cons.mp h).resolve_left hax)
        ⟨r.1 + 1, Nat.succ_lt_succ r.2.1, r.2.2⟩

private theorem witsOk_set {N : Nat} {cnt : QForm → Nat} :
    ∀ {As : List QForm} {ws : List (List WitVal)} {k : Nat} {v : List WitVal},
      WitsOk N cnt As ws → k < As.length → v.length = cnt (As.getD k .bot) →
      (∀ x ∈ v, witLt N x) → WitsOk N cnt As (ws.set k v)
  | [], _, _, _, _, hk, _, _ => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, [], _, _, hw, _, _, _ => hw.elim
  | _ :: _, _ :: _, 0, _, ⟨_, _, hr⟩, _, hvLen, hvLt => ⟨hvLen, hvLt, hr⟩
  | _ :: _, _ :: _, _ + 1, _, ⟨hl, hlt, hr⟩, hk, hvLen, hvLt =>
      ⟨hl, hlt, witsOk_set hr (Nat.lt_of_succ_lt_succ hk) hvLen hvLt⟩

private theorem mem_instListL_of_idx {N : Nat} (env : Nat → WitVal) :
    ∀ {Γ : List QForm} {inWs outWs : List (List WitVal)} {k : Nat},
      k < Γ.length → inWs.length = Γ.length → outWs.length = Γ.length →
      instL N env (Γ.getD k .bot) (inWs.getD k []) (outWs.getD k []) ∈ instListL N env Γ inWs outWs
  | [], _, _, _, hk, _, _ => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, [], _, _, _, hi, _ => by simp at hi
  | _ :: _, _, [], _, _, _, ho => by simp at ho
  | _ :: _, _ :: _, _ :: _, 0, _, _, _ => List.mem_cons_self
  | _ :: _, _ :: _, _ :: _, _ + 1, hk, hi, ho =>
      List.mem_cons_of_mem _ (mem_instListL_of_idx env (Nat.lt_of_succ_lt_succ hk)
        (Nat.succ_inj.mp hi) (Nat.succ_inj.mp ho))

private theorem mem_instListR_of_idx {N : Nat} (env : Nat → WitVal) :
    ∀ {Δ : List QForm} {inWs outWs : List (List WitVal)} {k : Nat},
      k < Δ.length → inWs.length = Δ.length → outWs.length = Δ.length →
      instR N env (Δ.getD k .bot) (inWs.getD k []) (outWs.getD k []) ∈ instListR N env Δ inWs outWs
  | [], _, _, _, hk, _, _ => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, [], _, _, _, hi, _ => by simp at hi
  | _ :: _, _, [], _, _, _, ho => by simp at ho
  | _ :: _, _ :: _, _ :: _, 0, _, _, _ => List.mem_cons_self
  | _ :: _, _ :: _, _ :: _, _ + 1, hk, hi, ho =>
      List.mem_cons_of_mem _ (mem_instListR_of_idx env (Nat.lt_of_succ_lt_succ hk)
        (Nat.succ_inj.mp hi) (Nat.succ_inj.mp ho))

private theorem getD_set_eq {α : Type} :
    ∀ (l : List α) (k : Nat) (v d : α), k < l.length → (l.set k v).getD k d = v
  | [], _, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: rest, k + 1, v, d, hk => getD_set_eq rest k v d (Nat.lt_of_succ_lt_succ hk)

private structure MuxListRes {n : Nat} (st : EFState n) (P : FregeFormula (n + st.m))
    (env : Nat → WitVal) (isR : Bool) (As : List QForm)
    (inWs outT outF : List (List WitVal)) where
  st' : EFState n
  outM : List (List WitVal)
  idxT : Nat
  idxF : Nat
  hmLe : st.m ≤ st'.m
  hmBound : st'.m ≤ st.m + qListSize As
  hlen : st'.b.lines.length ≤ st.b.lines.length + (17 * qListSize As + 4) * g1SchemaMax
  hokM : WitsOk (n + st'.m) (if isR then outCountR else outCountL) As outM
  hT : st'.HasLine idxT (.imp (liftF (by omega : n + st.m ≤ n + st'.m) P)
    (fregeIff
      (if isR then fregeDisj (instListR (n + st'.m) env As inWs outT)
       else fregeConj (instListL (n + st'.m) env As inWs outT))
      (if isR then fregeDisj (instListR (n + st'.m) env As inWs outM)
       else fregeConj (instListL (n + st'.m) env As inWs outM))))
  hF : st'.HasLine idxF (.imp (liftF (by omega : n + st.m ≤ n + st'.m) P).neg
    (fregeIff
      (if isR then fregeDisj (instListR (n + st'.m) env As inWs outF)
       else fregeConj (instListL (n + st'.m) env As inWs outF))
      (if isR then fregeDisj (instListR (n + st'.m) env As inWs outM)
       else fregeConj (instListL (n + st'.m) env As inWs outM))))
  hold : ∀ j ψ, st.HasLine j ψ → st'.HasLine j (liftF (by omega : n + st.m ≤ n + st'.m) ψ)

private theorem substFormula_sub4_iff_bin_q {N : Nat} (A₁ A₂ B₁ B₂ : FregeFormula N)
    (C₁ C₂ : FregeFormula 4) :
    substFormula (sub4 A₁ A₂ B₁ B₂)
        (.imp (fregeIff ev0 ev1) (.imp (fregeIff ev2 ev3) (fregeIff C₁ C₂))) =
      .imp (fregeIff A₁ A₂) (.imp (fregeIff B₁ B₂)
        (fregeIff (substFormula (sub4 A₁ A₂ B₁ B₂) C₁)
          (substFormula (sub4 A₁ A₂ B₁ B₂) C₂))) := by
  simp only [fregeIff, fregeAnd, FregeFormula.neg, substFormula, ev0, ev1, ev2, ev3, sub4]

private def emitGuardReflPair {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs) (P X : FregeFormula (n + m)) :
    { r : EFBuilder ([] : List (FregeFormula n)) extDefs × Nat × Nat //
      r.1.lines.length ≤ b.lines.length + 4 * g1SchemaMax ∧
      r.1.HasLine r.2.1 (.imp P (fregeIff X X)) ∧
      r.1.HasLine r.2.2 (.imp P.neg (fregeIff X X)) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  rcases emitGuardRefl b P X with ⟨⟨b1, i1⟩, h1len, h1line, h1old⟩
  rcases emitGuardRefl b1 P.neg X with ⟨⟨b2, i2⟩, h2len, h2line, h2old⟩
  exact ⟨(b2, i1, i2), by dsimp only at h1len h2len ⊢; omega,
    h2old _ _ h1line, h2line, fun j ψ hj => h2old j ψ (h1old j ψ hj)⟩

private def emitGuardCongrPair {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (P : FregeFormula (n + m)) (env : Nat → WitVal)
    (b : EFBuilder ([] : List (FregeFormula n)) extDefs) (pos : Bool) (A : QForm)
    (wT wF wsM : List WitVal) (idxsT idxsF : List Nat)
    (hEq : wT.length = wF.length) (hMlen : wsM.length = wT.length)
    (hTlen : idxsT.length = wT.length) (hFlen : idxsF.length = wF.length)
    (hMT : ∀ k (_hk : k < wT.length), b.HasLine (idxsT.getD k 0)
      (.imp P (fregeIff (witToFrege (n + m) (wT.getD k none)) (witToFrege (n + m) (wsM.getD k none)))))
    (hMF : ∀ k (_hk : k < wT.length), b.HasLine (idxsF.getD k 0)
      (.imp P.neg (fregeIff (witToFrege (n + m) (wF.getD k none)) (witToFrege (n + m) (wsM.getD k none))))) :
    { r : EFBuilder ([] : List (FregeFormula n)) extDefs × Nat × Nat //
      r.1.lines.length ≤ b.lines.length + 10 * qSize A * g1SchemaMax ∧
      r.1.HasLine r.2.1 (.imp P (fregeIff (instWit (n + m) env pos A wT) (instWit (n + m) env pos A wsM))) ∧
      r.1.HasLine r.2.2 (.imp P.neg (fregeIff (instWit (n + m) env pos A wF) (instWit (n + m) env pos A wsM))) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  rcases emitGuardInstCongr P env b pos A [] [] wT wsM [] idxsT
    rfl rfl (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    hMlen.symm hTlen hMT with ⟨bT, iT, _, hTlen', hTline, _, _, _, _, hTold⟩
  rcases emitGuardInstCongr P.neg env bT pos A [] [] wF wsM [] idxsF
    rfl rfl (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    (by rw [hMlen, hEq]) hFlen
    (fun k hk => hTold _ _ (hMF k (by omega))) with
    ⟨bF, iF, _, hFlen', hFline, _, _, _, _, hFold⟩
  refine ⟨(bF, iT, iF), ?_, hFold _ _ hTline, hFline, fun j ψ hj => hFold j ψ (hTold j ψ hj)⟩
  have h10 : 5 * qSize A * g1SchemaMax + 5 * qSize A * g1SchemaMax =
      10 * qSize A * g1SchemaMax := by rw [← Nat.add_mul, ← Nat.add_mul]
  dsimp only at hTlen' hFlen' ⊢; omega

private def emitGuardBinPair {n m : Nat} {extDefs : List (FregeFormula (n + m))}
    (isOr : Bool) (b : EFBuilder ([] : List (FregeFormula n)) extDefs)
    {P A₁T A₂T B₁T B₂T A₁F A₂F B₁F B₂F : FregeFormula (n + m)}
    (iAT iBT iAF iBF : Nat)
    (hAT : b.HasLine iAT (.imp P (fregeIff A₁T A₂T)))
    (hBT : b.HasLine iBT (.imp P (fregeIff B₁T B₂T)))
    (hAF : b.HasLine iAF (.imp P.neg (fregeIff A₁F A₂F)))
    (hBF : b.HasLine iBF (.imp P.neg (fregeIff B₁F B₂F))) :
    { r : EFBuilder ([] : List (FregeFormula n)) extDefs × Nat × Nat //
      r.1.lines.length ≤ b.lines.length + 4 * g1SchemaMax ∧
      r.1.HasLine r.2.1 (.imp P (fregeIff
        (if isOr then fregeOr A₁T B₁T else fregeAnd A₁T B₁T)
        (if isOr then fregeOr A₂T B₂T else fregeAnd A₂T B₂T))) ∧
      r.1.HasLine r.2.2 (.imp P.neg (fregeIff
        (if isOr then fregeOr A₁F B₁F else fregeAnd A₁F B₁F)
        (if isOr then fregeOr A₂F B₂F else fregeAnd A₂F B₂F))) ∧
      ∀ j ψ, b.HasLine j ψ → r.1.HasLine j ψ } := by
  cases isOr with
  | true =>
      rcases emitGuardBin b csIffOr (substFormula_sub4_iff_bin_q _ _ _ _ _ _) iAT iBT hAT hBT with
        ⟨⟨bT, iT⟩, hTlen, hTline, hTold⟩
      rcases emitGuardBin bT csIffOr (substFormula_sub4_iff_bin_q _ _ _ _ _ _) iAF iBF
        (hTold _ _ hAF) (hTold _ _ hBF) with ⟨⟨bF, iF⟩, hFlen, hFline, hFold⟩
      exact ⟨(bF, iT, iF), by dsimp only at hTlen hFlen ⊢; omega,
        hFold _ _ hTline, hFline, fun j ψ hj => hFold j ψ (hTold j ψ hj)⟩
  | false =>
      rcases emitGuardBin b csIffAnd (substFormula_sub4_iff_bin_q _ _ _ _ _ _) iAT iBT hAT hBT with
        ⟨⟨bT, iT⟩, hTlen, hTline, hTold⟩
      rcases emitGuardBin bT csIffAnd (substFormula_sub4_iff_bin_q _ _ _ _ _ _) iAF iBF
        (hTold _ _ hAF) (hTold _ _ hBF) with ⟨⟨bF, iF⟩, hFlen, hFline, hFold⟩
      exact ⟨(bF, iT, iF), by dsimp only at hTlen hFlen ⊢; omega,
        hFold _ _ hTline, hFline, fun j ψ hj => hFold j ψ (hTold j ψ hj)⟩

private theorem emitMuxList_liftA {n : Nat} {stM stR : EFState n} (h2le : n + stM.m ≤ n + stR.m)
    (env : Nat → WitVal) (isR : Bool) (A : QForm) (wi w : List WitVal)
    (henv1 : ∀ v, witLt (n + stM.m) (env v)) (hwi1 : ∀ x ∈ wi, witLt (n + stM.m) x)
    (hw : ∀ x ∈ w, witLt (n + stM.m) x) :
    liftF h2le (if isR then instR (n + stM.m) env A wi w else instL (n + stM.m) env A wi w) =
      (if isR then instR (n + stR.m) env A wi w else instL (n + stR.m) env A wi w) := by
  cases isR
  · simp only [Bool.false_eq_true, ↓reduceIte]; unfold instL; split
    · exact liftF_instWit_eq h2le henv1 true A wi hwi1
    · exact liftF_instWit_eq h2le henv1 false A w hw
  · simp only [↓reduceIte]; unfold instR; split
    · exact liftF_instWit_eq h2le henv1 true A w hw
    · exact liftF_instWit_eq h2le henv1 false A wi hwi1

private theorem emitMuxList_h17 (A : QForm) {wT : List WitVal}
    (hWle : wT.length ≤ qSize A) :
    3 * wT.length * g1SchemaMax + 10 * qSize A * g1SchemaMax + 4 * g1SchemaMax ≤
      17 * qSize A * g1SchemaMax := by
  have hq := qSize_pos A
  have hm3 : 3 * wT.length * g1SchemaMax ≤ 3 * qSize A * g1SchemaMax :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hWle)
  have h4 : 4 * g1SchemaMax ≤ 4 * qSize A * g1SchemaMax := Nat.mul_le_mul_right _ (by omega)
  have hsum : 3 * qSize A * g1SchemaMax + 10 * qSize A * g1SchemaMax +
      4 * qSize A * g1SchemaMax = 17 * qSize A * g1SchemaMax := by simp only [← Nat.add_mul]
  omega

private def emitMuxList_stepA {n : Nat} (env : Nat → WitVal) (isR : Bool) (stM : EFState n)
    (P1 : FregeFormula (n + stM.m)) (A : QForm) (wi wT wF wsM : List WitVal)
    (idxsT idxsF : List Nat) (hCntEq : wT.length = wF.length) (hMmlen : wsM.length = wT.length)
    (hMtlen : idxsT.length = wT.length) (hMflen : idxsF.length = wT.length)
    (hMT : ∀ k (_hk : k < wT.length), stM.b.HasLine (idxsT.getD k 0)
      (.imp P1 (fregeIff (witToFrege (n + stM.m) (wT.getD k none))
        (witToFrege (n + stM.m) (wsM.getD k none)))))
    (hMF : ∀ k (_hk : k < wT.length), stM.b.HasLine (idxsF.getD k 0)
      (.imp P1.neg (fregeIff (witToFrege (n + stM.m) (wF.getD k none))
        (witToFrege (n + stM.m) (wsM.getD k none))))) :
    { r : EFBuilder ([] : List (FregeFormula n)) stM.extDefs × Nat × Nat //
      r.1.lines.length ≤ stM.b.lines.length + 10 * qSize A * g1SchemaMax ∧
      r.1.HasLine r.2.1 (.imp P1 (fregeIff
        (if isR then instR (n + stM.m) env A wi wT else instL (n + stM.m) env A wi wT)
        (if isR then instR (n + stM.m) env A wi wsM else instL (n + stM.m) env A wi wsM))) ∧
      r.1.HasLine r.2.2 (.imp P1.neg (fregeIff
        (if isR then instR (n + stM.m) env A wi wF else instL (n + stM.m) env A wi wF)
        (if isR then instR (n + stM.m) env A wi wsM else instL (n + stM.m) env A wi wsM))) ∧
      ∀ j ψ, stM.HasLine j ψ → r.1.HasLine j ψ } := by
  by_cases hEq : IsSigmaQ 1 A = isR
  · rcases emitGuardCongrPair P1 env stM.b isR A wT wF wsM idxsT idxsF
      hCntEq hMmlen hMtlen (by rw [hMflen, hCntEq]) hMT hMF with
      ⟨⟨bF, iT, iF⟩, hLen, hT, hF, hOld⟩
    refine ⟨(bF, iT, iF), hLen, ?_, ?_, hOld⟩
    · cases isR <;> (simp only [instR, instL, hEq, Bool.false_eq_true, ↓reduceIte]; exact hT)
    · cases isR <;> (simp only [instR, instL, hEq, Bool.false_eq_true, ↓reduceIte]; exact hF)
  · rcases emitGuardReflPair stM.b P1 (instWit (n + stM.m) env (!isR) A wi) with
      ⟨⟨b2, i1, i2⟩, h12len, h1line, h2line, h12old⟩
    refine ⟨(b2, i1, i2), ?_, ?_, ?_, h12old⟩
    · have hq := qSize_pos A
      have h410 : 4 * g1SchemaMax ≤ 10 * qSize A * g1SchemaMax := Nat.mul_le_mul_right _ (by omega)
      omega
    · cases isR <;> cases hSig : IsSigmaQ 1 A
      · exact absurd hSig hEq
      · simpa only [instL, hSig, Bool.false_eq_true, Bool.not_false, ↓reduceIte] using h1line
      · simpa only [instR, hSig, Bool.false_eq_true, Bool.not_true, ↓reduceIte] using h1line
      · exact absurd hSig hEq
    · cases isR <;> cases hSig : IsSigmaQ 1 A
      · exact absurd hSig hEq
      · simpa only [instL, hSig, Bool.false_eq_true, Bool.not_false, ↓reduceIte] using h2line
      · simpa only [instR, hSig, Bool.false_eq_true, Bool.not_true, ↓reduceIte] using h2line
      · exact absurd hSig hEq

private def emitMuxList {n : Nat} (env : Nat → WitVal) (isR : Bool) :
    (st : EFState n) → (P : FregeFormula (n + st.m)) → (As : List QForm) →
    (inWs outT outF : List (List WitVal)) →
    (∀ v, witLt (n + st.m) (env v)) →
    WitsOk (n + st.m) (if isR then inCountR else inCountL) As inWs →
    WitsOk (n + st.m) (if isR then outCountR else outCountL) As outT →
    WitsOk (n + st.m) (if isR then outCountR else outCountL) As outF →
    MuxListRes st P env isR As inWs outT outF
  | st, P, [], _, _, _, _, _, _, _ => by
      let baseF : FregeFormula (n + st.m) := if isR then .falsum else fregeTop
      rcases emitGuardReflPair st.b P baseF with ⟨⟨b2, i1, i2⟩, hlen, h1line, h2line, hold⟩
      refine ⟨st.withB b2, [], i1, i2, Nat.le_refl _, Nat.le_add_right _ _, ?_, rfl, ?_, ?_,
        fun j ψ hj => by
          dsimp only [EFState.HasLine, EFState.withB]; rw [liftF_refl]; exact hold j ψ hj⟩
      · dsimp only [EFState.withB, qListSize] at hlen ⊢; omega
      · dsimp only [EFState.HasLine, EFState.withB]; rw [liftF_refl]
        cases isR <;> simpa only [instListL, instListR, fregeConj, fregeDisj, baseF,
          Bool.false_eq_true, ↓reduceIte] using h1line
      · dsimp only [EFState.HasLine, EFState.withB]; rw [liftF_refl]
        cases isR <;> simpa only [instListL, instListR, fregeConj, fregeDisj, baseF,
          Bool.false_eq_true, ↓reduceIte] using h2line
  | _, _, _ :: _, [], _, _, _, hi, _, _ => hi.elim
  | _, _, _ :: _, _, [], _, _, _, ht, _ => ht.elim
  | _, _, _ :: _, _, _, [], _, _, _, hf => hf.elim
  | st, P, A :: As, wi :: inWs, wT :: outT, wF :: outF, henv,
      ⟨_, hiLt, hiR⟩, ⟨htLen, htLt, htR⟩, ⟨hfLen, hfLt, hfR⟩ => by
      have hCntEq : wT.length = wF.length := by rw [htLen, hfLen]
      rcases emitMuxVec st P wT wF hCntEq htLt hfLt with
        ⟨stM, wsM, idxsT, idxsF, hMm, hMlen, hMmlen, hMtlen, hMflen, hMmlt, hMT, hMF, hMold⟩
      have h1le : n + st.m ≤ n + stM.m := by rw [hMm]; omega
      let P1 := liftF h1le P
      rcases emitMuxList_stepA env isR stM P1 A wi wT wF wsM idxsT idxsF hCntEq hMmlen hMtlen hMflen
        hMT hMF with ⟨⟨bA, iAT, iAF⟩, hAlen, hAT0, hAF0, hAold⟩
      let st1 := stM.withB bA
      rcases emitMuxList env isR st1 P1 As inWs outT outF
        (fun v => witLt_mono h1le (henv v)) (WitsOk.mono h1le hiR)
        (WitsOk.mono h1le htR) (WitsOk.mono h1le hfR) with
        ⟨stR, outM, iRecT, iRecF, hRmLe, hRmBd, hRlen, hRokM, hRT0, hRF0, hRold⟩
      have h2le : n + stM.m ≤ n + stR.m := by dsimp only [st1, EFState.withB] at hRmLe; omega
      have h12 : n + st.m ≤ n + stR.m := Nat.le_trans h1le h2le
      have hwi1 : ∀ x ∈ wi, witLt (n + stM.m) x := fun x hx => witLt_mono h1le (hiLt x hx)
      have henv1 : ∀ v, witLt (n + stM.m) (env v) := fun v => witLt_mono h1le (henv v)
      have hLP : liftF h2le (liftF h1le P) = liftF h12 P := liftF_comp h1le h2le P
      have hL2 := emitMuxList_liftA h2le env isR A wi wsM henv1 hwi1 hMmlt
      have hAT : stR.HasLine iAT (liftF h2le _) := hRold _ _ hAT0
      have hL1T := emitMuxList_liftA h2le env isR A wi wT henv1 hwi1 (fun x hx => witLt_mono h1le (htLt x hx))
      dsimp only [P1] at hAT; simp only [liftF] at hAT; rw [liftF_fregeIff, hLP, hL1T, hL2] at hAT
      have hAF : stR.HasLine iAF (liftF h2le _) := hRold _ _ hAF0
      have hL1F := emitMuxList_liftA h2le env isR A wi wF henv1 hwi1 (fun x hx => witLt_mono h1le (hfLt x hx))
      dsimp only [P1] at hAF; simp only [liftF] at hAF; rw [liftF_neg, liftF_fregeIff, hLP, hL1F, hL2] at hAF
      have hRT : stR.HasLine iRecT (.imp (liftF h2le (liftF h1le P)) _) := hRT0
      have hRF : stR.HasLine iRecF (.imp (liftF h2le (liftF h1le P)).neg _) := hRF0
      rw [hLP] at hRT hRF
      have hWle : wT.length ≤ qSize A := by
        rw [htLen]; cases isR
        · simp only [Bool.false_eq_true, ↓reduceIte]; unfold outCountL
          split; exact Nat.zero_le _; exact witCount_le_qSize false A
        · simp only [↓reduceIte]; unfold outCountR
          split; exact witCount_le_qSize true A; exact Nat.zero_le _
      have h17 := emitMuxList_h17 A hWle
      rcases emitGuardBinPair isR stR.b iAT iRecT iAF iRecF hAT hRT hAF hRF with
        ⟨⟨bGF, iGT, iGF⟩, hGlen, hGTline, hGFline, hGold⟩
      refine ⟨stR.withB bGF, wsM :: outM, iGT, iGF,
        by dsimp only [st1, EFState.withB] at hRmLe ⊢; omega,
        by have := hWle; have := hMm; dsimp only [st1, EFState.withB, qListSize] at hRmBd ⊢; omega,
        ?_, ⟨by rw [hMmlen, htLen], fun x hx => witLt_mono h2le (hMmlt x hx), hRokM⟩, ?_, ?_, fun j ψ hj => ?_⟩
      · dsimp only [st1, EFState.withB, qListSize] at hAlen hRlen hGlen ⊢
        simp only [Nat.mul_add, Nat.add_mul] at hRlen ⊢; omega
      · cases isR <;> simpa only [EFState.HasLine, EFState.withB, instListR, instListL, fregeDisj,
          fregeConj, List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte] using hGTline
      · cases isR <;> simpa only [EFState.HasLine, EFState.withB, instListR, instListL, fregeDisj,
          fregeConj, List.headD_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte] using hGFline
      · have h0 := hRold j _ (hAold j _ (hMold j ψ hj))
        change stR.HasLine j (liftF h2le (liftF h1le ψ)) at h0
        rw [liftF_comp h1le h2le ψ] at h0; exact hGold j _ h0

private theorem allSigOrPi_mono {i j : Nat} (hij : i ≤ j) :
    ∀ {fs : List QForm}, allSigOrPi i fs = true → allSigOrPi j fs = true
  | [], _ => rfl
  | f :: rest, h => by
      simp only [allSigOrPi_cons, Bool.and_eq_true] at h ⊢
      exact ⟨isSigOrPi_mono hij h.1, allSigOrPi_mono hij h.2⟩

private theorem bool_and4_reassoc (a b c d : Bool) : ((a && b) && (c && d)) = ((a && c) && (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem isSigmaQ1_neg_iff (A : QForm) : IsSigmaQ 1 (.neg A) = IsPiQ 1 A := rfl
private theorem isPiQ1_neg_iff (A : QForm) : IsPiQ 1 (.neg A) = IsSigmaQ 1 A := rfl
private theorem isSigmaQ1_and_iff (A B : QForm) :
    IsSigmaQ 1 (.and A B) = (IsSigmaQ 1 A && IsSigmaQ 1 B) :=
  bool_and4_reassoc (hasSigmaRank 1 A) (hasSigmaRank 1 B) (lcQ 0 A) (lcQ 0 B)
private theorem isPiQ1_and_iff (A B : QForm) :
    IsPiQ 1 (.and A B) = (IsPiQ 1 A && IsPiQ 1 B) :=
  bool_and4_reassoc (hasPiRank 1 A) (hasPiRank 1 B) (lcQ 0 A) (lcQ 0 B)
private theorem isSigmaQ1_or_iff (A B : QForm) :
    IsSigmaQ 1 (.or A B) = (IsSigmaQ 1 A && IsSigmaQ 1 B) :=
  bool_and4_reassoc (hasSigmaRank 1 A) (hasSigmaRank 1 B) (lcQ 0 A) (lcQ 0 B)
private theorem isPiQ1_or_iff (A B : QForm) :
    IsPiQ 1 (.or A B) = (IsPiQ 1 A && IsPiQ 1 B) :=
  bool_and4_reassoc (hasPiRank 1 A) (hasPiRank 1 B) (lcQ 0 A) (lcQ 0 B)
private theorem isSigmaQ1_imp_iff (A B : QForm) :
    IsSigmaQ 1 (.imp A B) = (IsPiQ 1 A && IsSigmaQ 1 B) :=
  bool_and4_reassoc (hasPiRank 1 A) (hasSigmaRank 1 B) (lcQ 0 A) (lcQ 0 B)
private theorem isPiQ1_imp_iff (A B : QForm) :
    IsPiQ 1 (.imp A B) = (IsSigmaQ 1 A && IsPiQ 1 B) :=
  bool_and4_reassoc (hasSigmaRank 1 A) (hasPiRank 1 B) (lcQ 0 A) (lcQ 0 B)

private theorem instListL_length (N : Nat) (env : Nat → WitVal) :
    ∀ (Γ : List QForm) (inWs outWs : List (List WitVal)), (instListL N env Γ inWs outWs).length = Γ.length
  | [], _, _ => rfl
  | _ :: Γ, inWs, outWs => by simp only [instListL, List.length_cons, instListL_length N env Γ]

private theorem instListR_length (N : Nat) (env : Nat → WitVal) :
    ∀ (Δ : List QForm) (inWs outWs : List (List WitVal)), (instListR N env Δ inWs outWs).length = Δ.length
  | [], _, _ => rfl
  | _ :: Δ, inWs, outWs => by simp only [instListR, List.length_cons, instListR_length N env Δ]

private theorem isSigOrPi1_ex (A : QForm) (h : isSigOrPi 1 (.ex A) = true) :
    IsSigmaQ 1 (.ex A) = true := by
  unfold isSigOrPi at h
  have hpi : IsPiQ 1 (.ex A) = false := rfl
  rw [hpi, Bool.or_false] at h; exact h

private theorem isSigOrPi1_all (A : QForm) (h : isSigOrPi 1 (.all A) = true) :
    IsPiQ 1 (.all A) = true ∧ IsSigmaQ 1 (.all A) = false := by
  unfold isSigOrPi at h
  have hsig : IsSigmaQ 1 (.all A) = false := rfl
  rw [hsig, Bool.false_or] at h; exact ⟨h, hsig⟩

private theorem isSigmaQ1_of_or_not_sig {A : QForm} (h : isSigOrPi 1 A = true)
    (hns : IsSigmaQ 1 A ≠ true) : IsPiQ 1 A = true := by
  unfold isSigOrPi at h
  cases hs : IsSigmaQ 1 A
  · rw [hs, Bool.false_or] at h; exact h
  · exact False.elim (hns hs)

private theorem isSigOrPi_of_sig {φ : QForm} (h : IsSigmaQ 1 φ = true) : isSigOrPi 1 φ = true := by
  simp only [isSigOrPi, h, Bool.true_or]

private theorem isSigOrPi_of_pi {φ : QForm} (h : IsPiQ 1 φ = true) : isSigOrPi 1 φ = true := by
  simp only [isSigOrPi, h, Bool.or_true]

private theorem allSigOrPi_cons_sig {A : QForm} {As : List QForm}
    (hA : IsSigmaQ 1 A = true) (hAs : allSigOrPi 1 As = true) : allSigOrPi 1 (A :: As) = true := by
  simp only [allSigOrPi_cons, isSigOrPi_of_sig hA, hAs, Bool.and_self]

private theorem allSigOrPi_cons_pi {A : QForm} {As : List QForm}
    (hA : IsPiQ 1 A = true) (hAs : allSigOrPi 1 As = true) : allSigOrPi 1 (A :: As) = true := by
  simp only [allSigOrPi_cons, isSigOrPi_of_pi hA, hAs, Bool.and_self]

private abbrev WitsSplitOk (N k1 k2 : Nat) (w : List WitVal) : Prop :=
  (w.take k1).length = k1 ∧ (w.drop k1).length = k2 ∧
  (∀ x ∈ w.take k1, witLt N x) ∧ (∀ x ∈ w.drop k1, witLt N x) ∧ w.take k1 ++ w.drop k1 = w

private theorem witsOk_take_drop {N : Nat} {w : List WitVal} {k1 k2 : Nat}
    (hlen : w.length = k1 + k2) (hlt : ∀ x ∈ w, witLt N x) : WitsSplitOk N k1 k2 w :=
  ⟨by rw [List.length_take]; omega, by rw [List.length_drop]; omega,
   fun x hx => hlt x (List.mem_of_mem_take hx), fun x hx => hlt x (List.mem_of_mem_drop hx),
   List.take_append_drop k1 w⟩

private structure MuxBothRes {n : Nat} (st : EFState n) (P : FregeFormula (n + st.m))
    (env : Nat → WitVal) (Γ Δ : List QForm)
    (inL inR outLT outLF outRT outRF : List (List WitVal)) where
  stM : EFState n
  outLM : List (List WitVal)
  outRM : List (List WitVal)
  idxLT : Nat
  idxLF : Nat
  idxRT : Nat
  idxRF : Nat
  hmLe : st.m ≤ stM.m
  hmBound : stM.m ≤ st.m + qListSize Γ + qListSize Δ
  hlen : stM.b.lines.length ≤ st.b.lines.length + (17 * (qListSize Γ + qListSize Δ) + 8) * g1SchemaMax
  hokLM : WitsOk (n + stM.m) outCountL Γ outLM
  hokRM : WitsOk (n + stM.m) outCountR Δ outRM
  hLT : stM.HasLine idxLT (.imp (liftF (by omega : n + st.m ≤ n + stM.m) P)
    (fregeIff (fregeConj (instListL (n + stM.m) env Γ inL outLT))
      (fregeConj (instListL (n + stM.m) env Γ inL outLM))))
  hLF : stM.HasLine idxLF (.imp (liftF (by omega : n + st.m ≤ n + stM.m) P).neg
    (fregeIff (fregeConj (instListL (n + stM.m) env Γ inL outLF))
      (fregeConj (instListL (n + stM.m) env Γ inL outLM))))
  hRT : stM.HasLine idxRT (.imp (liftF (by omega : n + st.m ≤ n + stM.m) P)
    (fregeIff (fregeDisj (instListR (n + stM.m) env Δ inR outRT))
      (fregeDisj (instListR (n + stM.m) env Δ inR outRM))))
  hRF : stM.HasLine idxRF (.imp (liftF (by omega : n + st.m ≤ n + stM.m) P).neg
    (fregeIff (fregeDisj (instListR (n + stM.m) env Δ inR outRF))
      (fregeDisj (instListR (n + stM.m) env Δ inR outRM))))
  hold : ∀ j ψ, st.HasLine j ψ → stM.HasLine j (liftF (by omega : n + st.m ≤ n + stM.m) ψ)

private def g1MuxBoth {n : Nat} (env : Nat → WitVal) (st : EFState n)
    (P : FregeFormula (n + st.m)) (Γ Δ : List QForm)
    (inL inR outLT outLF outRT outRF : List (List WitVal))
    (henv : ∀ v, witLt (n + st.m) (env v))
    (hiL : WitsOk (n + st.m) inCountL Γ inL) (hiR : WitsOk (n + st.m) inCountR Δ inR)
    (hLT0 : WitsOk (n + st.m) outCountL Γ outLT) (hLF0 : WitsOk (n + st.m) outCountL Γ outLF)
    (hRT0 : WitsOk (n + st.m) outCountR Δ outRT) (hRF0 : WitsOk (n + st.m) outCountR Δ outRF) :
    MuxBothRes st P env Γ Δ inL inR outLT outLF outRT outRF := by
  let mL := emitMuxList env false st P Γ inL outLT outLF henv hiL hLT0 hLF0
  have h1 : n + st.m ≤ n + mL.st'.m := by have := mL.hmLe; omega
  let mR := emitMuxList env true mL.st' (liftF h1 P) Δ inR outRT outRF
    (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiR)
    (WitsOk.mono h1 hRT0) (WitsOk.mono h1 hRF0)
  have h2 : n + mL.st'.m ≤ n + mR.st'.m := by have := mR.hmLe; omega
  have h12 : n + st.m ≤ n + mR.st'.m := Nat.le_trans h1 h2
  have hLP : liftF h2 (liftF h1 P) = liftF h12 P := liftF_comp h1 h2 P
  have henv1 : ∀ v, witLt (n + mL.st'.m) (env v) := fun v => witLt_mono h1 (henv v)
  have hLC1 := liftF_conj_L h2 henv1 Γ inL outLT (WitsOk.mono h1 hiL) (WitsOk.mono h1 hLT0)
  have hLC2 := liftF_conj_L h2 henv1 Γ inL outLF (WitsOk.mono h1 hiL) (WitsOk.mono h1 hLF0)
  have hLCM := liftF_conj_L h2 henv1 Γ inL mL.outM (WitsOk.mono h1 hiL) mL.hokM
  refine ⟨mR.st', mL.outM, mR.outM, mL.idxT, mL.idxF, mR.idxT, mR.idxF,
    by have := mL.hmLe; have := mR.hmLe; omega,
    by have := mL.hmBound; have := mR.hmBound; omega,
    by have := mL.hlen; have := mR.hlen; simp only [Nat.mul_add, Nat.add_mul] at *; omega,
    WitsOk.mono h2 mL.hokM, mR.hokM, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : mR.st'.HasLine mL.idxT (liftF h2 _) := mR.hold _ _ mL.hT
    simp only [Bool.false_eq_true, ↓reduceIte, liftF] at h0
    rw [liftF_fregeIff, hLP, hLC1, hLCM] at h0; exact h0
  · have h0 : mR.st'.HasLine mL.idxF (liftF h2 _) := mR.hold _ _ mL.hF
    simp only [Bool.false_eq_true, ↓reduceIte, liftF] at h0
    rw [liftF_neg, liftF_fregeIff, hLP, hLC2, hLCM] at h0; exact h0
  · have h0 := mR.hT; simp only [↓reduceIte] at h0; rw [hLP] at h0; exact h0
  · have h0 := mR.hF; simp only [↓reduceIte] at h0; rw [hLP] at h0; exact h0
  · intro j ψ hj
    have h0 := mR.hold j _ (mL.hold j ψ hj)
    change mR.st'.HasLine j (liftF h2 (liftF h1 ψ)) at h0
    rw [liftF_comp h1 h2 ψ] at h0; exact h0

private structure G1WitRes {n : Nat} (st : EFState n) (env : Nat → WitVal)
    (Γ Δ : List QForm) (inL inR : List (List WitVal)) (d : GStarProof 1 Γ Δ) where
  st' : EFState n
  idx : Nat
  outL : List (List WitVal)
  outR : List (List WitVal)
  hmLe : st.m ≤ st'.m
  hmBound : st'.m ≤ st.m + gStarSize d
  hlen : st'.b.lines.length ≤ st.b.lines.length + 32 * gStarSize d * g1SchemaMax
  hokL : WitsOk (n + st'.m) outCountL Γ outL
  hokR : WitsOk (n + st'.m) outCountR Δ outR
  hline : st'.HasLine idx (.imp (fregeConj (instListL (n + st'.m) env Γ inL outL))
    (fregeDisj (instListR (n + st'.m) env Δ inR outR)))
  hold : ∀ j ψ, st.HasLine j ψ → st'.HasLine j (liftF (by omega : n + st.m ≤ n + st'.m) ψ)

private def g1StepUnary {n k : Nat} {st : EFState n} {env : Nat → WitVal}
    {Γ Δ Γ' Δ' : List QForm} {inL inR inL' inR' : List (List WitVal)}
    {d0 : GStarProof 1 Γ' Δ'} {d : GStarProof 1 Γ Δ}
    (res : G1WitRes st env Γ' Δ' inL' inR' d0)
    (hSz : gStarSize d = seqSize Γ Δ + gStarSize d0)
    (outL outR : List (List WitVal))
    (hokL : WitsOk (n + res.st'.m) outCountL Γ outL)
    (hokR : WitsOk (n + res.st'.m) outCountR Δ outR)
    {A B : FregeFormula k} (bs : BoundedSchema k (.imp A B))
    (σ : Fin k → FregeFormula (n + res.st'.m))
    (hPrem : substFormula σ A = .imp (fregeConj (instListL (n + res.st'.m) env Γ' inL' res.outL))
      (fregeDisj (instListR (n + res.st'.m) env Δ' inR' res.outR)))
    (hConcl : substFormula σ B = .imp (fregeConj (instListL (n + res.st'.m) env Γ inL outL))
      (fregeDisj (instListR (n + res.st'.m) env Δ inR outR))) :
    G1WitRes st env Γ Δ inL inR d := by
  have r := emitBSMP1 res.st'.b bs σ res.idx (hPrem.symm ▸ res.hline)
  have h01 := g0_le_g1SchemaMax
  have hSpos : 1 ≤ seqSize Γ Δ := by simp only [seqSize]; omega
  refine ⟨res.st'.withB r.1.1, r.1.2, outL, outR, res.hmLe,
    by have := res.hmBound; dsimp only [EFState.withB]; rw [hSz]; omega, ?_,
    hokL, hokR, hConcl ▸ r.2.2.1, fun j ψ hj => r.2.2.2.1 j _ (res.hold j ψ hj)⟩
  have hr1 := r.2.1; have hr0 := res.hlen
  have hmul : g1SchemaMax ≤ 32 * seqSize Γ Δ * g1SchemaMax := by
    have : 1 ≤ 32 * seqSize Γ Δ := by omega
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right g1SchemaMax this
  dsimp only [EFState.withB]; rw [hSz, Nat.mul_add, Nat.add_mul]; omega

/-- Shared branch-merging helper for left-principal binary rules (`∨L`, `→L`): given two
branch sequent lines guarded by `P` and `¬P` on the shared principal formula `H` and context
witness tuples `(oLT, oRT)` / `(oLF, oRF)`, muxes both sides of the context and merges the
guarded derivations into a single `G1WitRes`. -/
private theorem g1Bin_len_bound (s tot : Nat) (h : s + 3 ≤ tot) :
    (17 * s + 26) * g1SchemaMax ≤ 32 * tot * g1SchemaMax :=
  Nat.mul_le_mul_right _ (by omega)

private theorem usesVarQList_of_mem {v : Nat} {A : QForm} {fs : List QForm}
    (hMem : A ∈ fs) (hUse : usesVarQ v A = true) : fs.any (usesVarQ v) = true :=
  List.any_eq_true.mpr ⟨A, hMem, hUse⟩

private theorem witsOk_getD {N : Nat} {cnt : QForm → Nat} :
    ∀ (As : List QForm) {ws : List (List WitVal)} {k : Nat},
      WitsOk N cnt As ws → k < As.length →
      (ws.getD k []).length = cnt (As.getD k .bot) ∧ ∀ x ∈ ws.getD k [], witLt N x
  | [], _, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, [], _, hw, _ => hw.elim
  | _ :: _, _ :: _, 0, hw, _ => ⟨hw.1, hw.2.1⟩
  | _ :: As, _ :: _, _ + 1, hw, hk => witsOk_getD As hw.2.2 (Nat.lt_of_succ_lt_succ hk)

private theorem envFresh_list {q : Nat} {w0 : WitVal} {env : Nat → WitVal} {fs : List QForm}
    (hFr : fs.any (usesVarQ q) = false) :
    ∀ A ∈ fs, ∀ v, usesVarQ v A = true → (if v = q then w0 else env v) = env v :=
  fun _ hA v hv => by
    have hne : v ≠ q := fun heq => by
      subst heq; have h1 := usesVarQList_of_mem hA hv; rw [hFr] at h1; exact Bool.noConfusion h1
    simp only [hne, ↓reduceIte]

private theorem instWit_openQ_fresh {N q : Nat} {w0 : WitVal} {env : Nat → WitVal}
    {pos : Bool} {body : QForm} {wBody : List WitVal}
    (hFr : usesVarQ q body = false) (hlc : lcQ 1 body = true) :
    instWit N (fun v => if v = q then w0 else env v) pos (openQ 0 (.fvar q) body) wBody =
      (instWitAux N [w0] env pos body wBody).1 := by
  dsimp only [instWit]
  have hOp := instWitAux_openQ_fvar (N := N) (fun v => if v = q then w0 else env v) q pos body [] wBody hlc
  dsimp only [List.length_nil, List.nil_append] at hOp
  rw [hOp]; simp only [↓reduceIte]
  exact congrArg Prod.fst (instWitAux_env_congr N pos body [w0] wBody fun v hv => by
    have hne : v ≠ q := fun heq => by subst heq; rw [hFr] at hv; exact Bool.noConfusion hv
    simp only [hne, ↓reduceIte])

private def emitQuantOpenSymm {n : Nat} {st st' : EFState n} {env : Nat → WitVal}
    {B : QForm} (hB : IsQFree B = true) {pos : Bool} {body : QForm} {wBody : List WitVal}
    (hAl : AllocExtRes st (qToFregeEnv (n + st.m) env B))
    (h1 : n + st.m ≤ n + hAl.st'.m) (h2 : n + hAl.st'.m ≤ n + st'.m)
    (henv : ∀ v, witLt (n + st.m) (env v))
    (hold : ∀ j ψ, hAl.st'.HasLine j ψ → st'.HasLine j (liftF h2 ψ))
    (hlc : lcQ 1 body = true) :
    { p : EFBuilder ([] : List (FregeFormula n)) st'.extDefs × Nat //
      p.1.lines.length ≤ st'.b.lines.length + (4 * qSize body + 3) * g1SchemaMax ∧
      p.1.HasLine p.2 (fregeIff
        (instWit (n + st'.m) env pos (openQ 0 B body) wBody)
        (instWitAux (n + st'.m) [some (n + st.m)] env pos body wBody).1) ∧
      ∀ j ψ, st'.b.HasLine j ψ → p.1.HasLine j ψ } := by
  have hBLift : liftF h1 (qToFregeEnv (n + st.m) env B) = qToFregeEnv (n + hAl.st'.m) env B :=
    liftF_qToFregeEnv h1 henv hB
  have hIffE : st'.b.HasLine hAl.idx
      (fregeIff (witToFrege (n + st'.m) (some (n + st.m))) (qToFregeEnv (n + st'.m) env B)) := by
    have h0 := hold _ _ (hBLift ▸ hAl.hiff)
    have hltE : n + st.m < n + st'.m := by have := hAl.hm; omega
    have hEqW : witToFrege (n + st'.m) (some (n + st.m)) = .var ⟨n + st.m, hltE⟩ := by
      simp only [witToFrege, hltE, ↓reduceDIte]
    have hBL2 := liftF_qToFregeEnv h2 (fun v => witLt_mono h1 (henv v)) hB
    simpa only [EFState.HasLine, liftF, liftF_fregeIff, hEqW, hBL2] using h0
  rcases emitOpenBEquiv env (some (n + st.m)) B hB st'.b hAl.idx hIffE pos body [] wBody hlc with
    ⟨⟨bOp, iOp⟩, hOpLen, hOpLine, _, hOpOld⟩
  rcases emitBSMP1 bOp csIffSymm
    (sub2 (instWitAux (n + st'.m) [some (n + st.m)] env pos body wBody).1
      (instWitAux (n + st'.m) [] env pos (openQ 0 B body) wBody).1)
    iOp hOpLine with ⟨⟨bSym, iSym⟩, hSymLen, hSymLine, hSymOld, _, _⟩
  refine ⟨⟨bSym, iSym⟩, ?_, hSymLine, fun j ψ hj => hSymOld j ψ (hOpOld j ψ hj)⟩
  have h01 := g0_le_g1SchemaMax
  simp only [Nat.add_mul] at hOpLen hSymLen ⊢; omega

private theorem liftF_hasLine_comp {n : Nat} {st0 st1 st2 : EFState n}
    {h1 : n + st0.m ≤ n + st1.m} {h2 : n + st1.m ≤ n + st2.m}
    (f1 : ∀ j ψ, st0.HasLine j ψ → st1.HasLine j (liftF h1 ψ))
    (f2 : ∀ j ψ, st1.HasLine j ψ → st2.HasLine j (liftF h2 ψ))
    (h12 : n + st0.m ≤ n + st2.m) {j : Nat} {ψ : FregeFormula (n + st0.m)} (hj : st0.HasLine j ψ) :
    st2.HasLine j (liftF h12 ψ) := by
  have h0 := f2 j _ (f1 j ψ hj); rwa [liftF_comp h1 h2 ψ] at h0

private theorem liftF_builder_comp {n m2 : Nat} {ext2 : List (FregeFormula (n + m2))}
    {st0 st1 : EFState n} {b2 : EFBuilder ([] : List (FregeFormula n)) ext2}
    {h1 : n + st0.m ≤ n + st1.m} {h2 : n + st1.m ≤ n + m2}
    (f1 : ∀ j ψ, st0.HasLine j ψ → st1.HasLine j (liftF h1 ψ))
    (f2 : ∀ j ψ, st1.HasLine j ψ → b2.HasLine j (liftF h2 ψ))
    (h12 : n + st0.m ≤ n + m2) {j : Nat} {ψ : FregeFormula (n + st0.m)} (hj : st0.HasLine j ψ) :
    b2.HasLine j (liftF h12 ψ) := by
  have h0 := f2 j _ (f1 j ψ hj); rwa [liftF_comp h1 h2 ψ] at h0

private theorem g1Pair_hl1 {n : Nat} {st1 st2 : EFState n} {env : Nat → WitVal}
    {Γ Δ : List QForm} {A : QForm} (isR pol : Bool) {inL inR oL1 oR1 : List (List WitVal)}
    {wUse : List WitVal} {idx : Nat} (h2 : n + st1.m ≤ n + st2.m)
    (henv1 : ∀ v, witLt (n + st1.m) (env v))
    (hiL1 : WitsOk (n + st1.m) inCountL Γ inL) (hiR1 : WitsOk (n + st1.m) inCountR Δ inR)
    (hoL1 : WitsOk (n + st1.m) outCountL Γ oL1) (hoR1 : WitsOk (n + st1.m) outCountR Δ oR1)
    (hwLt : ∀ x ∈ wUse, witLt (n + st1.m) x)
    (hold : ∀ j ψ, st1.HasLine j ψ → st2.HasLine j (liftF h2 ψ))
    (hl0 : st1.HasLine idx (if isR then .imp (seqL (n + st1.m) env Γ inL oL1)
        (fregeOr (instWit (n + st1.m) env pol A wUse) (seqR (n + st1.m) env Δ inR oR1))
      else .imp (fregeAnd (instWit (n + st1.m) env pol A wUse) (seqL (n + st1.m) env Γ inL oL1))
        (seqR (n + st1.m) env Δ inR oR1))) :
    st2.HasLine idx (if isR then .imp (seqL (n + st2.m) env Γ inL oL1)
        (fregeOr (instWit (n + st2.m) env pol A wUse) (seqR (n + st2.m) env Δ inR oR1))
      else .imp (fregeAnd (instWit (n + st2.m) env pol A wUse) (seqL (n + st2.m) env Γ inL oL1))
        (seqR (n + st2.m) env Δ inR oR1)) := by
  have hl : st2.HasLine idx (liftF h2 _) := hold _ _ hl0
  have hL := liftF_instListL h2 henv1 Γ inL oL1 hiL1 hoL1
  have hR := liftF_instListR h2 henv1 Δ inR oR1 hiR1 hoR1
  have hA := liftF_instWit_eq h2 henv1 pol A wUse hwLt
  cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte, liftF, seqL, seqR] at hl ⊢
  · rwa [liftF_fregeAnd, liftF_fregeConj, liftF_fregeDisj, hL, hR, hA] at hl
  · rwa [liftF_fregeConj, liftF_fregeOr, liftF_fregeDisj, hL, hR, hA] at hl

private theorem g1Pair_hlen {b0 b1 b2 sz1 sz2 : Nat}
    (h1 : b1 ≤ b0 + 32 * sz1 * g1SchemaMax) (h2 : b2 ≤ b1 + 32 * sz2 * g1SchemaMax) :
    b2 ≤ b0 + 32 * (sz1 + sz2) * g1SchemaMax := by
  simp only [Nat.mul_add, Nat.add_mul] at *; omega

private def g1MergeBinCore {n : Nat} (isR : Bool) {st st1 st2 : EFState n} {env : Nat → WitVal}
    (head : QForm) {Γ Δ : List QForm} {inAB : List WitVal}
    {inLΓ inRΔ oLT oLF oRT oRF : List (List WitVal)} {oAB : List WitVal}
    (P Q H : FregeFormula (n + st2.m)) (iT iF : Nat)
    {sAT sBT sAF sBF : FregeFormula 4}
    (csT : BoundedSchema 4 (.imp sAT sBT)) (csF : BoundedSchema 4 (.imp sAF sBF))
    (hm1 : st.m ≤ st1.m) (hm2 : st1.m ≤ st2.m) {sz1 sz2 : Nat}
    (hm1Bd : st1.m ≤ st.m + sz1) (hm2Bd : st2.m ≤ st1.m + sz2)
    (hlen1 : st1.b.lines.length ≤ st.b.lines.length + 32 * sz1 * g1SchemaMax)
    (hlen2 : st2.b.lines.length ≤ st1.b.lines.length + 32 * sz2 * g1SchemaMax)
    (hHead : 3 ≤ qSize head)
    (henv2 : ∀ v, witLt (n + st.m) (env v)) (hiABLt : ∀ x ∈ inAB, witLt (n + st.m) x)
    (hiLΓ : WitsOk (n + st.m) inCountL Γ inLΓ) (hiRΔ : WitsOk (n + st.m) inCountR Δ inRΔ)
    (hoLT : WitsOk (n + st2.m) outCountL Γ oLT) (hoLF : WitsOk (n + st2.m) outCountL Γ oLF)
    (hoRT : WitsOk (n + st2.m) outCountR Δ oRT) (hoRF : WitsOk (n + st2.m) outCountR Δ oRF)
    (hoABLen : oAB.length = (if isR then outCountR head else outCountL head))
    (hoABLt : ∀ x ∈ oAB, witLt (n + st2.m) x)
    (hEqH : H = (if isR then instR (n + st2.m) env head inAB oAB else instL (n + st2.m) env head inAB oAB))
    (hT : st2.HasLine iT (substFormula (sub4 P Q (seqL (n + st2.m) env Γ inLΓ oLT)
      (seqR (n + st2.m) env Δ inRΔ oRT)) sAT))
    (hF : st2.HasLine iF (substFormula (sub4 P Q (seqL (n + st2.m) env Γ inLΓ oLF)
      (seqR (n + st2.m) env Δ inRΔ oRF)) sAF))
    (hBT : substFormula (sub4 P Q (seqL (n + st2.m) env Γ inLΓ oLT) (seqR (n + st2.m) env Δ inRΔ oRT)) sBT =
      (if isR then .imp P (.imp (seqL (n + st2.m) env Γ inLΓ oLT)
          (fregeOr H (seqR (n + st2.m) env Δ inRΔ oRT)))
        else .imp P (.imp (fregeAnd H (seqL (n + st2.m) env Γ inLΓ oLT)) (seqR (n + st2.m) env Δ inRΔ oRT))))
    (hBF : substFormula (sub4 P Q (seqL (n + st2.m) env Γ inLΓ oLF) (seqR (n + st2.m) env Δ inRΔ oRF)) sBF =
      (if isR then .imp P.neg (.imp (seqL (n + st2.m) env Γ inLΓ oLF)
          (fregeOr H (seqR (n + st2.m) env Δ inRΔ oRF)))
        else .imp P.neg (.imp (fregeAnd H (seqL (n + st2.m) env Γ inLΓ oLF)) (seqR (n + st2.m) env Δ inRΔ oRF))))
    (hold1 : ∀ j ψ, st.HasLine j ψ → st1.HasLine j (liftF (Nat.add_le_add_left hm1 n) ψ))
    (hold2 : ∀ j ψ, st1.HasLine j ψ → st2.HasLine j (liftF (Nat.add_le_add_left hm2 n) ψ))
    (szTot : Nat) (hSz : seqSize Γ Δ + qSize head + (sz1 + sz2) ≤ szTot) :
    { r : EFState n × Nat × List (List WitVal) × List (List WitVal) //
      st.m ≤ r.1.m ∧ r.1.m ≤ st.m + szTot ∧
      r.1.b.lines.length ≤ st.b.lines.length + 32 * szTot * g1SchemaMax ∧
      WitsOk (n + r.1.m) outCountL Γ r.2.2.1 ∧ WitsOk (n + r.1.m) outCountR Δ r.2.2.2 ∧
      oAB.length = (if isR then outCountR head else outCountL head) ∧
      (∀ x ∈ oAB, witLt (n + r.1.m) x) ∧
      r.1.HasLine r.2.1 (if isR then .imp (seqL (n + r.1.m) env Γ inLΓ r.2.2.1)
          (seqR (n + r.1.m) env (head :: Δ) (inAB :: inRΔ) (oAB :: r.2.2.2))
        else .imp (seqL (n + r.1.m) env (head :: Γ) (inAB :: inLΓ) (oAB :: r.2.2.1))
          (seqR (n + r.1.m) env Δ inRΔ r.2.2.2)) ∧
      ∀ h : n + st.m ≤ n + r.1.m, ∀ j ψ, st.HasLine j ψ → r.1.HasLine j (liftF h ψ) } := by
  rcases emitBSMP1 st2.b csT (sub4 P Q (seqL (n + st2.m) env Γ inLΓ oLT) (seqR (n + st2.m) env Δ inRΔ oRT))
    iT hT with ⟨⟨bT0, iT'⟩, hrTLen, hrTLine, hrTOld, _, _⟩
  rcases emitBSMP1 bT0 csF (sub4 P Q (seqL (n + st2.m) env Γ inLΓ oLF) (seqR (n + st2.m) env Δ inRΔ oRF))
    iF (hrTOld _ _ hF) with ⟨⟨bF0, iF'⟩, hrFLen, hrFLine, hrFOld, _, _⟩
  have hT' : bF0.HasLine iT' _ := hBT ▸ hrFOld _ _ hrTLine
  have hF' : bF0.HasLine iF' _ := hBF ▸ hrFLine
  let st3 := st2.withB bF0
  have hle3 : n + st.m ≤ n + st3.m := Nat.add_le_add_left (Nat.le_trans hm1 hm2) n
  have henv3 : ∀ v, witLt (n + st3.m) (env v) := fun v => witLt_mono hle3 (henv2 v)
  have hiABLt3 : ∀ x ∈ inAB, witLt (n + st3.m) x := fun x hx => witLt_mono hle3 (hiABLt x hx)
  have hiLΓ3 := WitsOk.mono hle3 hiLΓ; have hiR3 := WitsOk.mono hle3 hiRΔ
  have mb := g1MuxBoth env st3 P Γ Δ inLΓ inRΔ oLT oLF oRT oRF henv3 hiLΓ3 hiR3 hoLT hoLF hoRT hoRF
  have hM : n + st3.m ≤ n + mb.stM.m := Nat.add_le_add_left mb.hmLe n
  let P1 := liftF hM P; let H1 := liftF hM H
  rcases emitGuardReflPair mb.stM.b P1 H1 with ⟨⟨b2, iHT, iHF⟩, h12len, h1line, h2line, h12old⟩
  have hG1 := liftF_conj_L hM henv3 Γ inLΓ oLT hiLΓ3 hoLT
  have hG2 := liftF_conj_L hM henv3 Γ inLΓ oLF hiLΓ3 hoLF
  have hD1 := liftF_disj_R hM henv3 Δ inRΔ oRT hiR3 hoRT
  have hD2 := liftF_disj_R hM henv3 Δ inRΔ oRF hiR3 hoRF
  have hH1Eq : H1 = (if isR then instR (n + mb.stM.m) env head inAB oAB
      else instL (n + mb.stM.m) env head inAB oAB) := by
    dsimp only [H1]; rw [hEqH]
    cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · unfold instL; split
      · exact liftF_instWit_eq hM henv3 true head inAB hiABLt3
      · exact liftF_instWit_eq hM henv3 false head oAB hoABLt
    · unfold instR; split
      · exact liftF_instWit_eq hM henv3 true head oAB hoABLt
      · exact liftF_instWit_eq hM henv3 false head inAB hiABLt3
  have hM2 : n + st2.m ≤ n + mb.stM.m := hM
  dsimp only [st3, EFState.withB] at hG1 hG2 hD1 hD2
  have resMerge : { r : EFBuilder ([] : List (FregeFormula n)) mb.stM.extDefs × Nat //
      r.1.lines.length ≤ b2.lines.length + 12 * g1SchemaMax ∧
      r.1.HasLine r.2 (if isR then .imp (seqL (n + mb.stM.m) env Γ inLΓ mb.outLM)
          (fregeOr H1 (seqR (n + mb.stM.m) env Δ inRΔ mb.outRM))
        else .imp (fregeAnd H1 (seqL (n + mb.stM.m) env Γ inLΓ mb.outLM))
          (seqR (n + mb.stM.m) env Δ inRΔ mb.outRM)) ∧
      ∀ j ψ, b2.HasLine j ψ → r.1.HasLine j ψ } := by
    cases isR
    · rcases emitGuardBinPair false b2 iHT mb.idxLT iHF mb.idxLF
        h1line (h12old _ _ mb.hLT) h2line (h12old _ _ mb.hLF) with ⟨⟨b4, iLT, iLF⟩, h34len, h3line, h4line, h34old⟩
      have liftM := fun {idx : Nat} {φ : FregeFormula (n + st3.m)} (hl : st3.HasLine idx φ) =>
        h34old _ _ (h12old _ _ (mb.hold idx φ hl))
      have hTM : b4.HasLine iT' (liftF hM2 _) := liftM hT'
      simp only [Bool.false_eq_true, ↓reduceIte, liftF, seqL, seqR] at hTM; rw [liftF_fregeAnd, hG1, hD1] at hTM
      have hFM : b4.HasLine iF' (liftF hM2 _) := liftM hF'
      simp only [Bool.false_eq_true, ↓reduceIte, liftF, seqL, seqR] at hFM
      rw [liftF_neg, liftF_fregeAnd, hG2, hD2] at hFM
      rcases emitCaseMerge b4 iT' iF' iLT mb.idxRT iLF mb.idxRF hTM hFM h3line
        (h34old _ _ (h12old _ _ mb.hRT)) h4line (h34old _ _ (h12old _ _ mb.hRF)) with
        ⟨⟨bM, iM⟩, hmrgLen, hmrgLine, hmrgOld⟩
      exact ⟨(bM, iM), by dsimp only at h34len hmrgLen ⊢; omega, hmrgLine, fun j ψ hj => hmrgOld j _ (h34old j _ hj)⟩
    · rcases emitGuardBinPair true b2 iHT mb.idxRT iHF mb.idxRF
        h1line (h12old _ _ mb.hRT) h2line (h12old _ _ mb.hRF) with ⟨⟨b4, iRT, iRF⟩, h34len, h3line, h4line, h34old⟩
      have liftM := fun {idx : Nat} {φ : FregeFormula (n + st3.m)} (hl : st3.HasLine idx φ) =>
        h34old _ _ (h12old _ _ (mb.hold idx φ hl))
      have hTM : b4.HasLine iT' (liftF hM2 _) := liftM hT'
      simp only [↓reduceIte, liftF, seqL, seqR] at hTM; rw [liftF_fregeOr, hG1, hD1] at hTM
      have hFM : b4.HasLine iF' (liftF hM2 _) := liftM hF'
      simp only [↓reduceIte, liftF, seqL, seqR] at hFM; rw [liftF_neg, liftF_fregeOr, hG2, hD2] at hFM
      rcases emitCaseMerge b4 iT' iF' mb.idxLT iRT mb.idxLF iRF hTM hFM
        (h34old _ _ (h12old _ _ mb.hLT)) h3line (h34old _ _ (h12old _ _ mb.hLF)) h4line with
        ⟨⟨bM, iM⟩, hmrgLen, hmrgLine, hmrgOld⟩
      exact ⟨(bM, iM), by dsimp only at h34len hmrgLen ⊢; omega, hmrgLine, fun j ψ hj => hmrgOld j _ (h34old j _ hj)⟩
  rcases resMerge with ⟨⟨bM, iM⟩, hmrgLen, hL, hmrgOld⟩
  refine ⟨(mb.stM.withB bM, iM, mb.outLM, mb.outRM),
    Nat.le_trans (Nat.le_trans hm1 hm2) mb.hmLe,
    by have := mb.hmBound; dsimp only [st3, EFState.withB] at *; simp only [seqSize] at *; omega,
    ?_, mb.hokLM, mb.hokRM, hoABLen, fun x hx => witLt_mono hM (hoABLt x hx), ?_, fun h j ψ hj => ?_⟩
  · have h01 := g0_le_g1SchemaMax; have hmbLen := mb.hlen
    have hlen2' := g1Pair_hlen hlen1 hlen2
    have hC := g1Bin_len_bound (qListSize Γ + qListSize Δ) (seqSize Γ Δ + qSize head)
      (by simp only [seqSize]; omega)
    have hPre : bM.lines.length ≤ st.b.lines.length + 32 * (seqSize Γ Δ + qSize head + (sz1 + sz2)) * g1SchemaMax := by
      dsimp only [st3, EFState.withB] at h12len hmrgLen hmbLen hrTLen hrFLen hlen2' hC ⊢
      simp only [seqSize, Nat.mul_add, Nat.add_mul] at hmbLen hlen2' hC ⊢; omega
    have hTot : 32 * (seqSize Γ Δ + qSize head + (sz1 + sz2)) * g1SchemaMax ≤ 32 * szTot * g1SchemaMax :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hSz)
    dsimp only [EFState.withB]; omega
  · rw [hH1Eq] at hL; dsimp only [EFState.HasLine, EFState.withB]; cases isR
    · simpa only [Bool.false_eq_true, ↓reduceIte, seqL, instListL_cons, fregeConj] using hL
    · simpa only [↓reduceIte, seqR, instListR_cons, fregeDisj] using hL
  · have h0 := hmrgOld j _ (h12old j _ (mb.hold j _ (hrFOld j _ (hrTOld j _
      (liftF_hasLine_comp hold1 hold2 hle3 hj)))))
    dsimp only [EFState.withB, EFState.HasLine]
    change bM.HasLine j (liftF hM (liftF hle3 ψ)) at h0
    rwa [liftF_comp hle3 hM ψ] at h0

private theorem getD_findIdxMem {A : QForm} {xs : List QForm} (h : A ∈ xs) :
    xs.getD (findIdxMem A xs h).1 .bot = A := by
  let k := findIdxMem A xs h
  have hk := k.2.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2.1, Option.getD_some] at hk ⊢
  exact hk

private def g1Wit_ax {n : Nat} {Γ Δ : List QForm} (A : QForm) (hL : A ∈ Γ) (hR : A ∈ Δ)
    (st : EFState n) (env : Nat → WitVal) (inL inR : List (List WitVal))
    (hiL : WitsOk (n + st.m) inCountL Γ inL) (hiR : WitsOk (n + st.m) inCountR Δ inR) :
    G1WitRes st env Γ Δ inL inR (.ax A hL hR) := by
  let kL := findIdxMem A Γ hL
  let kR := findIdxMem A Δ hR
  have hΓEq : Γ.getD kL.1 .bot = A := getD_findIdxMem hL
  have hΔEq : Δ.getD kR.1 .bot = A := getD_findIdxMem hR
  have hPick : { p : List (List WitVal) × List (List WitVal) //
      WitsOk (n + st.m) outCountL Γ p.1 ∧ WitsOk (n + st.m) outCountR Δ p.2 ∧
      instL (n + st.m) env A (inL.getD kL.1 []) (p.1.getD kL.1 []) =
        instR (n + st.m) env A (inR.getD kR.1 []) (p.2.getD kR.1 []) } := by
    cases hSig : IsSigmaQ 1 A with
    | true =>
        let outL := dummyWits outCountL Γ; let wA := inL.getD kL.1 []
        let outR := (dummyWits outCountR Δ).set kR.1 wA
        have hwOk : wA.length = witCount true A ∧ ∀ x ∈ wA, witLt (n + st.m) x := by
          have h0 := witsOk_getD Γ hiL kL.2.1; rw [hΓEq] at h0
          simpa only [wA, inCountL, hSig, ↓reduceIte] using h0
        refine ⟨(outL, outR), witsOk_dummy _ _ _, ?_, ?_⟩
        · exact witsOk_set (witsOk_dummy _ _ _) kR.2.1
            (by rw [hΔEq]; simp only [outCountR, hSig, ↓reduceIte, hwOk.1]) hwOk.2
        · have hset : outR.getD kR.1 [] = wA := getD_set_eq _ kR.1 wA []
            (by rw [WitsOk.length_eq (witsOk_dummy (n + st.m) outCountR Δ)]; exact kR.2.1)
          simp only [instL, instR, hSig, ↓reduceIte, hset, wA]
    | false =>
        let outR := dummyWits outCountR Δ; let wA := inR.getD kR.1 []
        let outL := (dummyWits outCountL Γ).set kL.1 wA
        have hwOk : wA.length = witCount false A ∧ ∀ x ∈ wA, witLt (n + st.m) x := by
          have h0 := witsOk_getD Δ hiR kR.2.1; rw [hΔEq] at h0
          simpa only [wA, inCountR, hSig, Bool.false_eq_true, ↓reduceIte] using h0
        refine ⟨(outL, outR), ?_, witsOk_dummy _ _ _, ?_⟩
        · exact witsOk_set (witsOk_dummy _ _ _) kL.2.1
            (by rw [hΓEq]; simp only [outCountL, hSig, Bool.false_eq_true, ↓reduceIte, hwOk.1]) hwOk.2
        · have hset : outL.getD kL.1 [] = wA := getD_set_eq _ kL.1 wA []
            (by rw [WitsOk.length_eq (witsOk_dummy (n + st.m) outCountL Γ)]; exact kL.2.1)
          simp only [instL, instR, hSig, Bool.false_eq_true, ↓reduceIte, hset, wA]
  let fA := instL (n + st.m) env A (inL.getD kL.1 []) (hPick.1.1.getD kL.1 [])
  have hMemL : fA ∈ instListL (n + st.m) env Γ inL hPick.1.1 := by
    have h := mem_instListL_of_idx (N := n + st.m) env kL.2.1 (WitsOk.length_eq hiL) (WitsOk.length_eq hPick.2.1)
    rwa [hΓEq] at h
  have hMemR : fA ∈ instListR (n + st.m) env Δ inR hPick.1.2 := by
    have h := mem_instListR_of_idx (N := n + st.m) env kR.2.1 (WitsOk.length_eq hiR) (WitsOk.length_eq hPick.2.2.1)
    rwa [hΔEq, ← hPick.2.2.2] at h
  rcases emitConjMem st.b fA (instListL (n + st.m) env Γ inL hPick.1.1) hMemL with
    ⟨⟨b1, i1⟩, hb1, h1line, h1old⟩
  rcases emitDisjMem b1 fA (instListR (n + st.m) env Δ inR hPick.1.2) hMemR with
    ⟨⟨b2, i2⟩, hb2, h2line, h2old⟩
  let σ := sub3 (seqL (n + st.m) env Γ inL hPick.1.1) fA (seqR (n + st.m) env Δ inR hPick.1.2)
  rcases emitBSMP2 b2 csSyl σ i1 i2 (h2old _ _ h1line) h2line with ⟨⟨b3, i3⟩, hb3, h3line, h3old⟩
  have h01 := g0_le_g1SchemaMax
  refine ⟨st.withB b3, i3, hPick.1.1, hPick.1.2, Nat.le_refl _, Nat.le_add_right _ _, ?_,
    hPick.2.1, hPick.2.2.1, h3line, fun j ψ hj => by
      dsimp only [EFState.HasLine, EFState.withB]; rw [liftF_refl]
      exact h3old j _ (h2old j _ (h1old j _ hj))⟩
  dsimp only at hb1 hb2 hb3; rw [instListL_length] at hb1; rw [instListR_length] at hb2
  have hΓsz := list_length_le_qListSize Γ; have hΔsz := list_length_le_qListSize Δ
  have hmul1 := Nat.mul_le_mul (by simp only [gStarSize, seqSize]; omega :
      2 * (Γ.length + 1) + 2 * (Δ.length + 1) + 1 ≤ 32 * gStarSize (.ax A hL hR : GStarProof 1 Γ Δ))
    (by omega : g0SchemaMax ≤ g1SchemaMax)
  simp only [EFState.withB, Nat.add_mul, Nat.one_mul] at hb1 hb2 hb3 hmul1 ⊢; omega

private def g1Wit_botL {n : Nat} {Γ Δ : List QForm} (hBot : .bot ∈ Γ)
    (st : EFState n) (env : Nat → WitVal) (inL inR : List (List WitVal))
    (hiL : WitsOk (n + st.m) inCountL Γ inL) : G1WitRes st env Γ Δ inL inR (.botL hBot) := by
  let outL := dummyWits outCountL Γ; let outR := dummyWits outCountR Δ
  let kB := findIdxMem .bot Γ hBot
  have hMem : .falsum ∈ instListL (n + st.m) env Γ inL outL := by
    have h := mem_instListL_of_idx (N := n + st.m) env kB.2.1 (WitsOk.length_eq hiL)
      (WitsOk.length_eq (witsOk_dummy (n + st.m) outCountL Γ))
    rwa [getD_findIdxMem hBot] at h
  rcases emitConjMem st.b .falsum (instListL (n + st.m) env Γ inL outL) hMem with ⟨⟨b1, i1⟩, hb1, h1line, h1old⟩
  rcases emitBS b1 csExFalso (sub1 (seqR (n + st.m) env Δ inR outR)) with ⟨⟨b2, i2⟩, hb2, h2line, h2old⟩
  let σ := sub3 (seqL (n + st.m) env Γ inL outL) .falsum (seqR (n + st.m) env Δ inR outR)
  rcases emitBSMP2 b2 csSyl σ i1 i2 (h2old _ _ h1line) h2line with ⟨⟨b3, i3⟩, hb3, h3line, h3old⟩
  have h01 := g0_le_g1SchemaMax
  refine ⟨st.withB b3, i3, outL, outR, Nat.le_refl _, Nat.le_add_right _ _, ?_,
    witsOk_dummy _ _ _, witsOk_dummy _ _ _, h3line, fun j ψ hj => by
      dsimp only [EFState.HasLine, EFState.withB]; rw [liftF_refl]
      exact h3old j _ (h2old j _ (h1old j _ hj))⟩
  dsimp only at hb1 hb2 hb3; rw [instListL_length] at hb1
  have hΓsz := list_length_le_qListSize Γ
  have hmul := Nat.mul_le_mul (by simp only [gStarSize, seqSize]; omega :
      2 * (Γ.length + 1) + 2 ≤ 32 * gStarSize (.botL hBot : GStarProof 1 Γ Δ))
    (by omega : g0SchemaMax ≤ g1SchemaMax)
  simp only [EFState.withB, Nat.add_mul] at hb1 hb2 hb3 hmul ⊢; omega

private def g1Wit_topR {n : Nat} {Γ Δ : List QForm} (hTop : .top ∈ Δ)
    (st : EFState n) (env : Nat → WitVal) (inL inR : List (List WitVal))
    (hiR : WitsOk (n + st.m) inCountR Δ inR) : G1WitRes st env Γ Δ inL inR (.topR hTop) := by
  let outL := dummyWits outCountL Γ; let outR := dummyWits outCountR Δ
  let kT := findIdxMem .top Δ hTop
  have hMem : fregeTop ∈ instListR (n + st.m) env Δ inR outR := by
    have h := mem_instListR_of_idx (N := n + st.m) env kT.2.1 (WitsOk.length_eq hiR)
      (WitsOk.length_eq (witsOk_dummy (n + st.m) outCountR Δ))
    rwa [getD_findIdxMem hTop] at h
  rcases emitDisjMem st.b fregeTop (instListR (n + st.m) env Δ inR outR) hMem with ⟨⟨b1, i1⟩, hb1, h1line, h1old⟩
  rcases emitBS b1 csTop (fun i => Fin.elim0 i) with ⟨⟨b2, i2⟩, hb2, h2line, h2old⟩
  rcases emitMP b2 i2 i1 h2line (h2old _ _ h1line) with ⟨⟨b3, i3⟩, hb3, h3line, h3old⟩
  let σ := sub2 (seqR (n + st.m) env Δ inR outR) (seqL (n + st.m) env Γ inL outL)
  rcases emitBSMP1 b3 csAxK σ i3 h3line with ⟨⟨b4, i4⟩, hb4, h4line, h4old, _, _⟩
  have h01 := g0_le_g1SchemaMax
  refine ⟨st.withB b4, i4, outL, outR, Nat.le_refl _, Nat.le_add_right _ _, ?_,
    witsOk_dummy _ _ _, witsOk_dummy _ _ _, h4line, fun j ψ hj => by
      dsimp only [EFState.HasLine, EFState.withB]; rw [liftF_refl]
      exact h4old j _ (h3old j _ (h2old j _ (h1old j _ hj)))⟩
  dsimp only at hb1 hb2 hb3 hb4; rw [instListR_length] at hb1
  have hΔsz := list_length_le_qListSize Δ
  have hmul := Nat.mul_le_mul (by simp only [gStarSize, seqSize]; omega :
      2 * (Δ.length + 1) + 2 ≤ 32 * gStarSize (.topR hTop : GStarProof 1 Γ Δ))
    (by omega : g0SchemaMax ≤ g1SchemaMax)
  simp only [EFState.withB, Nat.add_mul] at hb1 hb2 hb3 hb4 hmul ⊢; omega

private def g1ContractMuxCore {n : Nat} (isR : Bool) (st0 : EFState n) (env : Nat → WitVal)
    {Γ Δ : List QForm} (A : QForm) {wT wF : List WitVal}
    {inL inR oL oR : List (List WitVal)}
    (bRT bRF : EFBuilder ([] : List (FregeFormula n)) st0.extDefs) (iRT iRF : Nat)
    (P : FregeFormula (n + st0.m))
    (hWle : wT.length ≤ qSize A) (hCnt : wT.length = wF.length)
    (hwT : ∀ x ∈ wT, witLt (n + st0.m) x) (hwF : ∀ x ∈ wF, witLt (n + st0.m) x)
    (henv : ∀ v, witLt (n + st0.m) (env v))
    (hiL : WitsOk (n + st0.m) inCountL Γ inL) (hiR : WitsOk (n + st0.m) inCountR Δ inR)
    (hoL : WitsOk (n + st0.m) outCountL Γ oL) (hoR : WitsOk (n + st0.m) outCountR Δ oR)
    (hRT0 : bRT.lines.length ≤ st0.b.lines.length + g0SchemaMax)
    (hRF0 : bRF.lines.length ≤ bRT.lines.length + g0SchemaMax)
    (hHold : ∀ j ψ, st0.HasLine j ψ → bRF.HasLine j ψ)
    (hTL0 : bRF.HasLine iRT (if isR then .imp P (.imp (seqL (n + st0.m) env Γ inL oL)
        (fregeOr (instWit (n + st0.m) env true A wT) (seqR (n + st0.m) env Δ inR oR)))
      else .imp P (.imp (fregeAnd (instWit (n + st0.m) env false A wT) (seqL (n + st0.m) env Γ inL oL))
        (seqR (n + st0.m) env Δ inR oR))))
    (hFL0 : bRF.HasLine iRF (if isR then .imp P.neg (.imp (seqL (n + st0.m) env Γ inL oL)
        (fregeOr (instWit (n + st0.m) env true A wF) (seqR (n + st0.m) env Δ inR oR)))
      else .imp P.neg (.imp (fregeAnd (instWit (n + st0.m) env false A wF) (seqL (n + st0.m) env Γ inL oL))
        (seqR (n + st0.m) env Δ inR oR)))) :
    { r : EFState n × Nat × List WitVal //
      st0.m ≤ r.1.m ∧ r.1.m ≤ st0.m + qSize A ∧
      r.1.b.lines.length ≤ st0.b.lines.length + 32 * (qSize A + seqSize Γ Δ) * g1SchemaMax ∧
      r.2.2.length = wT.length ∧ (∀ x ∈ r.2.2, witLt (n + r.1.m) x) ∧
      WitsOk (n + r.1.m) outCountL Γ oL ∧ WitsOk (n + r.1.m) outCountR Δ oR ∧
      r.1.HasLine r.2.1 (if isR then .imp (seqL (n + r.1.m) env Γ inL oL)
          (fregeOr (instWit (n + r.1.m) env true A r.2.2) (seqR (n + r.1.m) env Δ inR oR))
        else .imp (fregeAnd (instWit (n + r.1.m) env false A r.2.2) (seqL (n + r.1.m) env Γ inL oL))
          (seqR (n + r.1.m) env Δ inR oR)) ∧
      ∀ h : n + st0.m ≤ n + r.1.m, ∀ j ψ, st0.HasLine j ψ → r.1.HasLine j (liftF h ψ) } := by
  let st1 := st0.withB bRF
  rcases emitMuxVec st1 P wT wF hCnt hwT hwF with
    ⟨stM, wsM, idxsT, idxsF, hMm, hMlen, hMmlen, hMtlen, hMflen, hMmlt, hMT, hMF, hMold⟩
  have h1 : n + st0.m ≤ n + stM.m := by dsimp only [st1, EFState.withB] at hMm; omega
  let P1 := liftF h1 P
  let G2 := seqL (n + stM.m) env Γ inL oL
  let D2 := seqR (n + stM.m) env Δ inR oR
  rcases emitGuardCongrPair P1 env stM.b isR A wT wF wsM idxsT idxsF
    hCnt hMmlen hMtlen (by rw [hMflen, hCnt]) hMT hMF with
    ⟨⟨bCF, iCT, iCF⟩, hClen, hCTline, hCFline, hCold⟩
  rcases emitGuardReflPair bCF P1 G2 with ⟨⟨bGF, iGT, iGF⟩, hGlen, hGTline, hGFline, hGold⟩
  rcases emitGuardReflPair bGF P1 D2 with ⟨⟨bDF, iDT, iDF⟩, hDlen, hDTline, hDFline, hDold⟩
  have h01 := g0_le_g1SchemaMax
  have h13 : (3 * wT.length + 10 * qSize A) * g1SchemaMax ≤ 32 * qSize A * g1SchemaMax :=
    Nat.mul_le_mul_right g1SchemaMax (by omega)
  have h19 : 22 * g1SchemaMax ≤ 32 * seqSize Γ Δ * g1SchemaMax :=
    Nat.mul_le_mul_right g1SchemaMax (by simp only [seqSize]; omega)
  have hW_T := liftF_instWit_eq h1 henv isR A wT hwT
  have hW_F := liftF_instWit_eq h1 henv isR A wF hwF
  have hG2 := liftF_conj_L h1 henv Γ inL oL hiL hoL
  have hD2 := liftF_disj_R h1 henv Δ inR oR hiR hoR
  have liftDF := fun {idx : Nat} {φ : FregeFormula (n + st0.m)}
      (hl : bRF.HasLine idx φ) => hDold _ _ (hGold _ _ (hCold _ _ (hMold idx φ hl)))
  have resCase : { r : EFBuilder ([] : List (FregeFormula n)) stM.extDefs × Nat //
      r.1.lines.length ≤ bDF.lines.length + 12 * g1SchemaMax ∧
      r.1.HasLine r.2 (if isR then .imp G2 (fregeOr (instWit (n + stM.m) env true A wsM) D2)
        else .imp (fregeAnd (instWit (n + stM.m) env false A wsM) G2) D2) ∧
      ∀ j ψ, bDF.HasLine j ψ → r.1.HasLine j ψ } := by
    cases isR
    · have hTL : bDF.HasLine iRT (liftF h1 _) := liftDF hTL0
      simp only [Bool.false_eq_true, ↓reduceIte, liftF, seqL, seqR] at hTL; rw [liftF_fregeAnd, hW_T, hG2, hD2] at hTL
      have hFL : bDF.HasLine iRF (liftF h1 _) := liftDF hFL0
      simp only [Bool.false_eq_true, ↓reduceIte, liftF, seqL, seqR] at hFL
      rw [liftF_neg, liftF_fregeAnd, hW_F, hG2, hD2] at hFL
      rcases emitGuardBinPair false bDF iCT iGT iCF iGF (hDold _ _ (hGold _ _ hCTline))
        (hDold _ _ hGTline) (hDold _ _ (hGold _ _ hCFline)) (hDold _ _ hGFline) with
        ⟨⟨bLF, iLT, iLF⟩, hLlen, hLTline, hLFline, hLold⟩
      rcases emitCaseMerge bLF iRT iRF iLT iDT iLF iDF (hLold _ _ hTL) (hLold _ _ hFL)
        hLTline (hLold _ _ hDTline) hLFline (hLold _ _ hDFline) with ⟨⟨bMrg, iMrg⟩, hMrgLen, hMrgLine, hMrgOld⟩
      exact ⟨(bMrg, iMrg), by dsimp only at hLlen hMrgLen ⊢; omega, hMrgLine, fun j ψ hj => hMrgOld j _ (hLold j _ hj)⟩
    · have hTL : bDF.HasLine iRT (liftF h1 _) := liftDF hTL0
      simp only [↓reduceIte, liftF, seqL, seqR] at hTL; rw [liftF_fregeOr, hW_T, hG2, hD2] at hTL
      have hFL : bDF.HasLine iRF (liftF h1 _) := liftDF hFL0
      simp only [↓reduceIte, liftF, seqL, seqR] at hFL; rw [liftF_neg, liftF_fregeOr, hW_F, hG2, hD2] at hFL
      rcases emitGuardBinPair true bDF iCT iDT iCF iDF (hDold _ _ (hGold _ _ hCTline))
        hDTline (hDold _ _ (hGold _ _ hCFline)) hDFline with
        ⟨⟨bRF2, iRT2, iRF2⟩, hRlen, hRT2line, hRF2line, hRold⟩
      rcases emitCaseMerge bRF2 iRT iRF iGT iRT2 iGF iRF2 (hRold _ _ hTL) (hRold _ _ hFL)
        (hRold _ _ (hDold _ _ hGTline)) hRT2line (hRold _ _ (hDold _ _ hGFline)) hRF2line with
        ⟨⟨bMrg, iMrg⟩, hMrgLen, hMrgLine, hMrgOld⟩
      exact ⟨(bMrg, iMrg), by dsimp only at hRlen hMrgLen ⊢; omega, hMrgLine, fun j ψ hj => hMrgOld j _ (hRold j _ hj)⟩
  refine ⟨(stM.withB resCase.1.1, resCase.1.2, wsM), by dsimp only [st1, EFState.withB] at hMm ⊢; omega,
    by dsimp only [st1, EFState.withB] at hMm ⊢; omega, ?_, hMmlen, hMmlt,
    WitsOk.mono h1 hoL, WitsOk.mono h1 hoR,
    resCase.2.2.1, fun h j ψ hj => resCase.2.2.2 j _ (liftDF (hHold j ψ hj))⟩
  have hB := resCase.2.1
  dsimp only [st1, EFState.withB] at hMm hMlen hClen hGlen hDlen hB ⊢
  simp only [Nat.mul_add, Nat.add_mul] at h13 h19 hMlen hClen ⊢; omega

private theorem g1Exchange_swap_wits {N : Nat} {cnt : QForm → Nat} {L1 L2 : List QForm}
    {A B : QForm} {ws : List (List WitVal)} {wA wB : List WitVal} {rest : List (List WitVal)}
    (h1 : WitsOk N cnt L1 (ws.take L1.length))
    (h2 : WitsOk N cnt (A :: B :: L2) (wA :: wB :: rest)) :
    WitsOk N cnt (L1 ++ B :: A :: L2) (ws.take L1.length ++ wB :: wA :: rest) :=
  witsOk_append h1 ⟨h2.2.2.1, h2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2⟩

private theorem g1Exchange_len_bound {b0 bSw b2 sz Llen tot : Nat}
    (h0 : b0 ≤ sz) (hSw : bSw ≤ b0 + (Llen + 1) * g0SchemaMax)
    (h2 : b2 + 1 ≤ bSw + g0SchemaMax) (hLle : Llen ≤ tot) (h1tot : 1 ≤ tot) :
    b2 ≤ sz + 32 * tot * g1SchemaMax := by
  have h01 := g0_le_g1SchemaMax
  have hmul := Nat.mul_le_mul (by omega : Llen + 2 ≤ 32 * tot) (by omega : g0SchemaMax ≤ g1SchemaMax)
  simp only [Nat.add_mul, Nat.one_mul] at hSw hmul ⊢; omega

private theorem g1Exchange_list_eq {N : Nat}
    (f : List QForm → List (List WitVal) → List (List WitVal) → List (FregeFormula N))
    (hApp : ∀ A₁ A₂ i₁ i₂ o₁ o₂, i₁.length = A₁.length → o₁.length = A₁.length →
      f (A₁ ++ A₂) (i₁ ++ i₂) (o₁ ++ o₂) = f A₁ i₁ o₁ ++ f A₂ i₂ o₂)
    {L₁ L₂ : List QForm} {inWs outWs : List (List WitVal)} {iT oT : List (List WitVal)}
    (hi1 : (inWs.take L₁.length).length = L₁.length) (ho1 : (outWs.take L₁.length).length = L₁.length)
    (hi : inWs.drop L₁.length = iT) (ho : outWs.drop L₁.length = oT) :
    f (L₁ ++ L₂) inWs outWs = f L₁ (inWs.take L₁.length) (outWs.take L₁.length) ++ f L₂ iT oT := by
  conv_lhs => rw [← List.take_append_drop L₁.length inWs, ← List.take_append_drop L₁.length outWs, hi, ho]
  exact hApp L₁ L₂ _ _ _ _ hi1 ho1

private def g1ExchangeStep {n : Nat} {st : EFState n} {env : Nat → WitVal}
    {Γ Δ Γ₁ Δ₁ : List QForm} {inL inR outL outR outL' outR' : List (List WitVal)}
    {d0 : GStarProof 1 Γ Δ} {d : GStarProof 1 Γ₁ Δ₁}
    (isR : Bool) (res : G1WitRes st env Γ Δ inL inR d0)
    (hSz : gStarSize d = seqSize Γ₁ Δ₁ + gStarSize d0)
    (prefF sufF : List (FregeFormula (n + res.st'.m))) (fA fB : FregeFormula (n + res.st'.m))
    (hokL' : WitsOk (n + res.st'.m) outCountL Γ₁ outL')
    (hokR' : WitsOk (n + res.st'.m) outCountR Δ₁ outR')
    (hPrem : (if isR then res.st'.HasLine res.idx (.imp (seqL (n + res.st'.m) env Γ inL res.outL)
        (fregeDisj (prefF ++ fA :: fB :: sufF)))
      else res.st'.HasLine res.idx (.imp (fregeConj (prefF ++ fA :: fB :: sufF))
        (seqR (n + res.st'.m) env Δ inR res.outR))))
    (hConclL : isR = false → instListL (n + res.st'.m) env Γ₁ outL outL' = prefF ++ fB :: fA :: sufF)
    (hConclR : isR = true → instListR (n + res.st'.m) env Δ₁ outR outR' = prefF ++ fB :: fA :: sufF)
    (hR_eq : isR = false → fregeDisj (instListR (n + res.st'.m) env Δ₁ outR outR') =
      seqR (n + res.st'.m) env Δ inR res.outR)
    (hL_eq : isR = true → fregeConj (instListL (n + res.st'.m) env Γ₁ outL outL') =
      seqL (n + res.st'.m) env Γ inL res.outL)
    (hPrefLe : prefF.length ≤ seqSize Γ₁ Δ₁) :
    G1WitRes st env Γ₁ Δ₁ outL outR d := by
  have h1tot : 1 ≤ seqSize Γ₁ Δ₁ := by simp only [seqSize]; omega
  cases isR
  · rcases emitConjSwap res.st'.b fA fB sufF prefF with ⟨⟨bSw, iSw⟩, hSwLen, hSwLine, hSwOld⟩
    let σ := sub3 (fregeConj (prefF ++ fB :: fA :: sufF)) (fregeConj (prefF ++ fA :: fB :: sufF))
      (seqR (n + res.st'.m) env Δ inR res.outR)
    rcases emitBSMP2 bSw csSyl σ iSw res.idx hSwLine (hSwOld _ _ hPrem) with
      ⟨⟨b2, i2⟩, h2Len, h2Line, h2Old⟩
    have hB := g1Exchange_len_bound res.hlen hSwLen h2Len hPrefLe h1tot
    refine ⟨res.st'.withB b2, i2, outL', outR', res.hmLe,
      by have := res.hmBound; dsimp only [EFState.withB]; rw [hSz]; omega,
      by dsimp only [EFState.withB] at hB ⊢; rw [hSz]; simp only [Nat.mul_add, Nat.add_mul] at hB ⊢; omega,
      hokL', hokR', by
        dsimp only [EFState.HasLine, EFState.withB]; rw [hConclL rfl, hR_eq rfl]
        simpa only [σ, substFormula, sub3, ev0, ev2, Fin.val_zero, Fin.val_two, seqR] using h2Line,
      fun j ψ hj => h2Old j _ (hSwOld j _ (res.hold j ψ hj))⟩
  · rcases emitDisjSwap res.st'.b fA fB sufF prefF with ⟨⟨bSw, iSw⟩, hSwLen, hSwLine, hSwOld⟩
    let σ := sub3 (seqL (n + res.st'.m) env Γ inL res.outL) (fregeDisj (prefF ++ fA :: fB :: sufF))
      (fregeDisj (prefF ++ fB :: fA :: sufF))
    rcases emitBSMP2 bSw csSyl σ res.idx iSw (hSwOld _ _ hPrem) hSwLine with
      ⟨⟨b2, i2⟩, h2Len, h2Line, h2Old⟩
    have hB := g1Exchange_len_bound res.hlen hSwLen h2Len hPrefLe h1tot
    refine ⟨res.st'.withB b2, i2, outL', outR', res.hmLe,
      by have := res.hmBound; dsimp only [EFState.withB]; rw [hSz]; omega,
      by dsimp only [EFState.withB] at hB ⊢; rw [hSz]; simp only [Nat.mul_add, Nat.add_mul] at hB ⊢; omega,
      hokL', hokR', by
        dsimp only [EFState.HasLine, EFState.withB]; rw [hConclR rfl, hL_eq rfl]
        simpa only [σ, substFormula, sub3, ev0, ev2, Fin.val_zero, Fin.val_two, seqL] using h2Line,
      fun j ψ hj => h2Old j _ (hSwOld j _ (res.hold j ψ hj))⟩

private theorem g1Quant_len_bound (s q : Nat) {b0 bAl bRes bFin sz : Nat}
    (hq : 1 ≤ q) (hs : 1 ≤ s) (h0 : bAl ≤ b0 + g1SchemaMax)
    (h1 : bRes ≤ bAl + 32 * sz * g1SchemaMax)
    (h2 : bFin ≤ bRes + (4 * q + 4) * g1SchemaMax) :
    bFin ≤ b0 + 32 * (sz + (s + q)) * g1SchemaMax := by
  have hC : (4 * q + 5) * g1SchemaMax ≤ 32 * (s + q) * g1SchemaMax := Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.mul_add, Nat.add_mul] at hC h1 h2 ⊢; omega

private def g1QuantOpenCore {n sz : Nat} {st st' : EFState n} {env : Nat → WitVal}
    {B : QForm} (hB : IsQFree B = true) (pos : Bool) {body : QForm} (wBody : List WitVal)
    (hAl : AllocExtRes st (qToFregeEnv (n + st.m) env B))
    (hmLe : hAl.st'.m ≤ st'.m) (hmBound : st'.m ≤ hAl.st'.m + sz)
    (hlen : st'.b.lines.length ≤ hAl.st'.b.lines.length + 32 * sz * g1SchemaMax)
    (henv : ∀ v, witLt (n + st.m) (env v))
    (hold : ∀ j ψ, hAl.st'.HasLine j ψ → st'.HasLine j (liftF (by omega : n + hAl.st'.m ≤ n + st'.m) ψ))
    (hlc : lcQ 1 body = true) (s : Nat) (hs : 1 ≤ s) (G D : FregeFormula (n + st'.m))
    (idx : Nat) (hw0 : wBody.length = witCount pos body)
    (hwLt : ∀ x ∈ wBody, witLt (n + st'.m) x)
    (hLine1' : st'.b.HasLine idx (substFormula (sub4
      (instWit (n + st'.m) env pos (openQ 0 B body) wBody)
      (instWit (n + st'.m) env pos (if pos then .ex body else .all body) (some (n + st.m) :: wBody)) G D)
      (if pos then .imp ev2 (fregeOr ev0 ev3) else .imp (fregeAnd ev0 ev2) ev3))) :
    { r : EFBuilder ([] : List (FregeFormula n)) st'.extDefs × Nat × List WitVal //
      st.m ≤ st'.m ∧ st'.m ≤ st.m + (s + qSize body + sz) ∧
      r.1.lines.length ≤ st.b.lines.length + 32 * (s + qSize body + sz) * g1SchemaMax ∧
      r.2.2.length = witCount pos body + 1 ∧ (∀ x ∈ r.2.2, witLt (n + st'.m) x) ∧
      r.1.HasLine r.2.1 (if pos then .imp G (fregeOr (instWit (n + st'.m) env true (.ex body) r.2.2) D)
        else .imp (fregeAnd (instWit (n + st'.m) env false (.all body) r.2.2) G) D) ∧
      ∀ j ψ, st.HasLine j ψ → r.1.HasLine j (liftF (by have := hAl.hm; omega : n + st.m ≤ n + st'.m) ψ) } := by
  have h1 : n + st.m ≤ n + hAl.st'.m := by rw [hAl.hm]; omega
  have h2 : n + hAl.st'.m ≤ n + st'.m := by omega
  rcases emitQuantOpenSymm hB (pos := pos) (wBody := wBody) hAl h1 h2 henv hold hlc with
    ⟨⟨bSym, iSym⟩, hSymLen, hSymLine, hSymOld⟩
  have h01 := g0_le_g1SchemaMax
  let σ := sub4 (instWit (n + st'.m) env pos (openQ 0 B body) wBody)
    (instWit (n + st'.m) env pos (if pos then .ex body else .all body) (some (n + st.m) :: wBody)) G D
  have hSymLine' : bSym.HasLine iSym (substFormula σ (fregeIff ev0 ev1)) := by
    cases pos <;> simpa only [σ, Bool.false_eq_true, ↓reduceIte, substFormula, sub4, ev0, ev1, ev2, ev3,
      Fin.val_zero, Fin.val_one, Fin.val_two, fregeIff, fregeAnd, FregeFormula.neg, efNeg,
      instWit, instWitAux] using hSymLine
  have step : { r : EFBuilder ([] : List (FregeFormula n)) st'.extDefs × Nat //
      r.1.lines.length ≤ st'.b.lines.length + (4 * qSize body + 4) * g1SchemaMax ∧
      r.1.HasLine r.2 (if pos then
          .imp G (fregeOr (instWit (n + st'.m) env true (.ex body) (some (n + st.m) :: wBody)) D)
        else .imp (fregeAnd (instWit (n + st'.m) env false (.all body) (some (n + st.m) :: wBody)) G) D) ∧
      ∀ j ψ, st'.b.HasLine j ψ → r.1.HasLine j ψ } := by
    cases pos
    · rcases emitBSMP2 bSym csAllLStep σ iSym idx hSymLine' (hSymOld _ _ hLine1') with
        ⟨⟨bFin, iFin⟩, hFinLen, hFinLine, hFinOld⟩
      refine ⟨(bFin, iFin), by dsimp only at hSymLen hFinLen; simp only [Nat.add_mul] at hSymLen hFinLen ⊢; omega,
        ?_, fun j ψ hj => hFinOld j _ (hSymOld j _ hj)⟩
      simpa only [σ, Bool.false_eq_true, ↓reduceIte, substFormula, sub4, ev0, ev1, ev2, ev3,
        Fin.val_zero, Fin.val_one, Fin.val_two, fregeAnd, FregeFormula.neg, efNeg] using hFinLine
    · rcases emitBSMP2 bSym csExRStep σ iSym idx hSymLine' (hSymOld _ _ hLine1') with
        ⟨⟨bFin, iFin⟩, hFinLen, hFinLine, hFinOld⟩
      refine ⟨(bFin, iFin), by dsimp only at hSymLen hFinLen; simp only [Nat.add_mul] at hSymLen hFinLen ⊢; omega,
        ?_, fun j ψ hj => hFinOld j _ (hSymOld j _ hj)⟩
      simpa only [σ, ↓reduceIte, substFormula, sub4, ev0, ev1, ev2, ev3,
        Fin.val_zero, Fin.val_one, Fin.val_two, fregeOr, FregeFormula.neg, efNeg] using hFinLine
  have hBnd := g1Quant_len_bound s (qSize body) (qSize_pos body) hs hAl.hlen hlen step.2.1
  refine ⟨(step.1.1, step.1.2, some (n + st.m) :: wBody), by have := hAl.hm; omega, by have := hAl.hm; omega,
    by simp only [Nat.mul_add, Nat.add_mul] at hBnd ⊢; omega,
    by simp only [List.length_cons, hw0], fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · have := hAl.hm; simp only [witLt]; omega
      · exact hwLt x hx', step.2.2.1, fun j ψ hj => by
      have h0 := step.2.2.2 j _ (hold j _ (hAl.hold j ψ hj))
      change step.1.1.HasLine j (liftF h2 (liftF h1 ψ)) at h0
      rwa [liftF_comp h1 h2 ψ] at h0⟩

private theorem g1FreshEnvLine {N q : Nat} {w0 : WitVal} {env : Nat → WitVal}
    {Γ Δ : List QForm} {body : QForm} (hFresh : freshForSeq q Γ Δ body = true)
    (inLΓ outLΓ inR outR : List (List WitVal)) :
    (instListL N (fun v => if v = q then w0 else env v) Γ inLΓ outLΓ =
      instListL N env Γ inLΓ outLΓ) ∧
    (instListR N (fun v => if v = q then w0 else env v) Δ inR outR =
      instListR N env Δ inR outR) := by
  have hFr := hFresh; simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true'] at hFr
  exact ⟨instListL_env_congr _ Γ inLΓ outLΓ (envFresh_list hFr.1.1),
    instListR_env_congr _ Δ inR outR (envFresh_list hFr.1.2)⟩

private def g1Wit_cut {n : Nat} {Γ Δ : List QForm} {A : QForm} {hSig : IsSigmaQ 1 A = true}
    {d₁ : GStarProof 1 Γ (A :: Δ)} {d₂ : GStarProof 1 (A :: Γ) Δ}
    {st : EFState n} {env : Nat → WitVal} {inL inR : List (List WitVal)}
    {wA : List WitVal} {oR1 : List (List WitVal)}
    (henv : ∀ v, witLt (n + st.m) (env v))
    (hiL : WitsOk (n + st.m) inCountL Γ inL) (hiR : WitsOk (n + st.m) inCountR Δ inR)
    (r1 : G1WitRes st env Γ (A :: Δ) inL ([] :: inR) d₁)
    (hOR1 : r1.outR = wA :: oR1)
    (hok1_lt : ∀ x ∈ wA, witLt (n + r1.st'.m) x)
    (hok1_rest : WitsOk (n + r1.st'.m) outCountR Δ oR1)
    (r2 : G1WitRes r1.st' env (A :: Γ) Δ (wA :: inL) inR d₂) :
    G1WitRes st env Γ Δ inL inR (.cut A hSig d₁ d₂) := by
  have h1 : n + st.m ≤ n + r1.st'.m := by have := r1.hmLe; omega
  have h2 : n + r1.st'.m ≤ n + r2.st'.m := by have := r2.hmLe; omega
  cases hOL2 : r2.outL with
  | nil => exact (hOL2 ▸ r2.hokL).elim
  | cons _ oL2 =>
      have hok2 := r2.hokL; rw [hOL2] at hok2
      have henv1 : ∀ v, witLt (n + r1.st'.m) (env v) := fun v => witLt_mono h1 (henv v)
      let P := instWit (n + r2.st'.m) env true A wA
      let G1 := seqL (n + r2.st'.m) env Γ inL r1.outL; let G2 := seqL (n + r2.st'.m) env Γ inL oL2
      let D1 := seqR (n + r2.st'.m) env Δ inR oR1; let D2 := seqR (n + r2.st'.m) env Δ inR r2.outR
      have hl1 := by
        have hl0 := r1.hline; rw [hOR1] at hl0
        simp only [instListR_cons, fregeDisj, instR, hSig, ↓reduceIte] at hl0
        exact g1Pair_hl1 true true h2 henv1 (WitsOk.mono h1 hiL) (WitsOk.mono h1 hiR)
          r1.hokL hok1_rest hok1_lt r2.hold hl0
      have hl2 := r2.hline; rw [hOL2] at hl2
      simp only [EFState.HasLine, instListL_cons, fregeConj, instL, hSig, ↓reduceIte] at hl2
      rcases emitBSMP1 r2.st'.b csMuxCut_T (sub3 P G2 D2) r2.idx hl2 with
        ⟨⟨bT, iT⟩, hrTLen, hrTLine, hrTOld, _, _⟩
      rcases emitBSMP1 bT csMuxCut_F (sub3 P G1 D1) r1.idx (hrTOld _ _ hl1) with
        ⟨⟨bF, iF⟩, hrFLen, hrFLine, hrFOld, _, _⟩
      let st3 := r2.st'.withB bF
      have h12 : n + st.m ≤ n + st3.m := by dsimp only [st3, EFState.withB]; omega
      have henv2 : ∀ v, witLt (n + st3.m) (env v) := fun v => witLt_mono h12 (henv v)
      have mb := g1MuxBoth env st3 P Γ Δ inL inR oL2 r1.outL r2.outR oR1 henv2
        (WitsOk.mono h12 hiL) (WitsOk.mono h12 hiR) hok2.2.2 (WitsOk.mono h2 r1.hokL)
        r2.hokR (WitsOk.mono h2 hok1_rest)
      have hM : n + st3.m ≤ n + mb.stM.m := by have := mb.hmLe; omega
      have hM' : n + r2.st'.m ≤ n + mb.stM.m := hM
      have hG1 := liftF_conj_L hM' henv2 Γ inL r1.outL (WitsOk.mono h12 hiL) (WitsOk.mono h2 r1.hokL)
      have hG2 := liftF_conj_L hM' henv2 Γ inL oL2 (WitsOk.mono h12 hiL) hok2.2.2
      have hD1 := liftF_disj_R hM' henv2 Δ inR oR1 (WitsOk.mono h12 hiR) (WitsOk.mono h2 hok1_rest)
      have hD2 := liftF_disj_R hM' henv2 Δ inR r2.outR (WitsOk.mono h12 hiR) r2.hokR
      have hTM : mb.stM.b.HasLine iT (liftF hM' _) := mb.hold _ _ (hrFOld _ _ hrTLine)
      simp only [substFormula, sub3, liftF, G2, D2, seqL, seqR] at hTM; rw [hG2, hD2] at hTM
      have hFM : mb.stM.b.HasLine iF (liftF hM' _) := mb.hold _ _ hrFLine
      simp only [substFormula, sub3, liftF, G1, D1, seqL, seqR] at hFM; rw [hG1, hD1] at hFM
      rcases emitCaseMerge mb.stM.b iT iF mb.idxLT mb.idxRT mb.idxLF mb.idxRF
        hTM hFM mb.hLT mb.hRT mb.hLF mb.hRF with ⟨⟨bM, iM⟩, hmrgLen, hmrgLine, hmrgOld⟩
      refine ⟨mb.stM.withB bM, iM, mb.outLM, mb.outRM, by dsimp only [EFState.withB]; omega,
        by have := r1.hmBound; have := r2.hmBound; have := mb.hmBound
           dsimp only [st3, EFState.withB, gStarSize, seqSize] at *; omega,
        ?_, mb.hokLM, mb.hokRM, hmrgLine, fun j ψ hj => by
          dsimp only [EFState.withB, EFState.HasLine]
          exact liftF_builder_comp (fun j ψ hj => liftF_hasLine_comp r1.hold r2.hold h12 hj)
            (fun j ψ hj => hmrgOld j _ (mb.hold j _ (hrFOld j _ (hrTOld j _ hj)))) _ hj⟩
      have h01 := g0_le_g1SchemaMax; have hpair := g1Pair_hlen r1.hlen r2.hlen; have hmbLen := mb.hlen
      have hC : (17 * (qListSize Γ + qListSize Δ) + 15) * g1SchemaMax ≤ 32 * seqSize Γ Δ * g1SchemaMax :=
        Nat.mul_le_mul_right _ (by simp only [seqSize]; omega)
      dsimp only [st3, EFState.withB, gStarSize] at hrTLen hrFLen hmrgLen hpair hmbLen ⊢
      simp only [Nat.mul_add, Nat.add_mul] at hC hpair hmbLen ⊢; omega

/-- Core structural recursion extracting an `EF` witnessing derivation from any tree-like `G_1^*`
derivation `d : GStarProof 1 Γ Δ` whose formulas lie in `Σ^q_1 ∪ Π^q_1`. -/
private def g1StarWitnessRec {n : Nat} {Γ Δ : List QForm} (d : GStarProof 1 Γ Δ) :
    ∀ (st : EFState n) (env : Nat → WitVal) (inL inR : List (List WitVal)),
      allSigOrPi 1 Γ = true → allSigOrPi 1 Δ = true →
      (∀ v, witLt (n + st.m) (env v)) →
      WitsOk (n + st.m) inCountL Γ inL → WitsOk (n + st.m) inCountR Δ inR →
      G1WitRes st env Γ Δ inL inR d :=
  match d with
  | @GStarProof.ax _ Γ Δ A hL hR => fun st env inL inR _ _ _ hiL hiR =>
      g1Wit_ax A hL hR st env inL inR hiL hiR
  | @GStarProof.botL _ Γ Δ hBot => fun st env inL inR _ _ _ hiL _ =>
      g1Wit_botL hBot st env inL inR hiL
  | @GStarProof.topR _ Γ Δ hTop => fun st env inL inR _ _ _ _ hiR =>
      g1Wit_topR hTop st env inL inR hiR
  | @GStarProof.weakenL _ Γ Δ A d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inL with
      | nil => exact hiL.elim
      | cons inA inLΓ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΓ
          have res := g1StarWitnessRec d st env inLΓ inR hΓ.2 hΔ henv hiL.2.2 hiR
          let wOut : List WitVal := List.replicate (outCountL A) none
          have hwOk : WitsOk (n + res.st'.m) outCountL (A :: Γ) (wOut :: res.outL) :=
            ⟨List.length_replicate, fun x hx => by have := List.eq_of_mem_replicate hx; subst this; trivial, res.hokL⟩
          exact g1StepUnary res rfl (wOut :: res.outL) res.outR hwOk res.hokR csWeakenL
            (sub3 (instL (n + res.st'.m) env A inA wOut)
              (seqL (n + res.st'.m) env Γ inLΓ res.outL)
              (seqR (n + res.st'.m) env Δ inR res.outR)) rfl rfl
  | @GStarProof.weakenR _ Γ Δ A d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inR with
      | nil => exact hiR.elim
      | cons inA inRΔ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΔ
          have res := g1StarWitnessRec d st env inL inRΔ hΓ hΔ.2 henv hiL hiR.2.2
          let wOut : List WitVal := List.replicate (outCountR A) none
          have hwOk : WitsOk (n + res.st'.m) outCountR (A :: Δ) (wOut :: res.outR) :=
            ⟨List.length_replicate, fun x hx => by have := List.eq_of_mem_replicate hx; subst this; trivial, res.hokR⟩
          exact g1StepUnary res rfl res.outL (wOut :: res.outR) res.hokL hwOk csWeakenR
            (sub3 (instR (n + res.st'.m) env A inA wOut)
              (seqL (n + res.st'.m) env Γ inL res.outL)
              (seqR (n + res.st'.m) env Δ inRΔ res.outR)) rfl rfl
  | @GStarProof.contractL _ Γ Δ A d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inL with
      | nil => exact hiL.elim
      | cons inA inLΓ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΓ
          have res := g1StarWitnessRec d st env (inA :: inA :: inLΓ) inR
            (by simp only [allSigOrPi_cons, hΓ.1, hΓ.2, Bool.and_self]) hΔ henv ⟨hiL.1, hiL.2.1, hiL⟩ hiR
          cases hOL : res.outL with
          | nil => exact (hOL ▸ res.hokL).elim
          | cons w1 rest1 => cases rest1 with
            | nil => exact (hOL ▸ res.hokL).2.2.elim
            | cons w2 outLΓ =>
                have hokL := res.hokL; rw [hOL] at hokL
                cases hSig : IsSigmaQ 1 A with
                | true =>
                    exact g1StepUnary res rfl (w1 :: outLΓ) res.outR ⟨hokL.1, hokL.2.1, hokL.2.2.2.2⟩
                      res.hokR csContractL (sub3 (instWit (n + res.st'.m) env true A inA)
                        (seqL (n + res.st'.m) env Γ inLΓ outLΓ) (seqR (n + res.st'.m) env Δ inR res.outR))
                      (by simp only [substFormula, sub3, fregeAnd, FregeFormula.neg,
                            instListL_cons, fregeConj, instL, hSig, ↓reduceIte, hOL])
                      (by simp only [substFormula, sub3, fregeAnd, FregeFormula.neg,
                            instListL_cons, fregeConj, instL, hSig, ↓reduceIte])
                | false =>
                    let P := instWit (n + res.st'.m) env false A w1
                    let Q := instWit (n + res.st'.m) env false A w2
                    let G1 := seqL (n + res.st'.m) env Γ inLΓ outLΓ
                    let D1 := seqR (n + res.st'.m) env Δ inR res.outR
                    have hline1' := res.hline; rw [hOL] at hline1'
                    simp only [EFState.HasLine, instListL_cons, fregeConj, instL, hSig,
                      Bool.false_eq_true, ↓reduceIte] at hline1'
                    rcases emitBSMP1 res.st'.b csMuxConL_T (sub4 P Q G1 D1) res.idx hline1' with
                      ⟨⟨bRT, iRT⟩, hRTlen, hRTline, hRTold, _, _⟩
                    rcases emitBS bRT csMuxConL_F (sub3 P G1 D1) with ⟨⟨bRF, iRF⟩, hRFlen, hRFline, hRFold⟩
                    have h1s : n + st.m ≤ n + res.st'.m := by have := res.hmLe; omega
                    have hWle : w2.length ≤ qSize A := by
                      rw [hokL.2.2.1]; simp only [outCountL, hSig, Bool.false_eq_true, ↓reduceIte]
                      exact witCount_le_qSize false A
                    rcases g1ContractMuxCore false res.st' env A bRT bRF iRT iRF P hWle (by rw [hokL.1, hokL.2.2.1])
                      hokL.2.2.2.1 hokL.2.1 (fun v => witLt_mono h1s (henv v))
                      (WitsOk.mono h1s hiL.2.2) (WitsOk.mono h1s hiR) hokL.2.2.2.2 res.hokR
                      (by dsimp only at hRTlen; omega) (by dsimp only at hRFlen; omega)
                      (fun j ψ hj => hRFold j _ (hRTold j _ hj)) (hRFold _ _ hRTline) hRFline with
                      ⟨⟨stF, iMrg, wsM⟩, hFmLe, hFmBd, hFlen, hWlen, hWlt, hoL', hoR', hLine, hOld⟩
                    refine ⟨stF, iMrg, wsM :: outLΓ, res.outR, Nat.le_trans res.hmLe hFmLe,
                      by have := res.hmBound; simp only [gStarSize, seqSize, qListSize] at hFmBd this ⊢; omega,
                      by have := res.hlen; simp only [gStarSize, seqSize, qListSize, Nat.mul_add, Nat.add_mul]
                           at this hFlen ⊢; omega,
                      ⟨by rw [hWlen, hokL.2.2.1], hWlt, hoL'⟩, hoR',
                      by simpa only [EFState.HasLine, instListL_cons, fregeConj, instL, hSig,
                        Bool.false_eq_true, ↓reduceIte] using hLine,
                      fun j ψ hj => liftF_builder_comp res.hold (hOld (by omega)) _ hj⟩
  | @GStarProof.contractR _ Γ Δ A d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inR with
      | nil => exact hiR.elim
      | cons inA inRΔ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΔ
          have res := g1StarWitnessRec d st env inL (inA :: inA :: inRΔ) hΓ
            (by simp only [allSigOrPi_cons, hΔ.1, hΔ.2, Bool.and_self]) henv hiL ⟨hiR.1, hiR.2.1, hiR⟩
          cases hOR : res.outR with
          | nil => exact (hOR ▸ res.hokR).elim
          | cons w1 rest1 => cases rest1 with
            | nil => exact (hOR ▸ res.hokR).2.2.elim
            | cons w2 outRΔ =>
                have hokR := res.hokR; rw [hOR] at hokR
                cases hSig : IsSigmaQ 1 A with
                | true =>
                    let P := instWit (n + res.st'.m) env true A w1
                    let Q := instWit (n + res.st'.m) env true A w2
                    let G1 := seqL (n + res.st'.m) env Γ inL res.outL
                    let D1 := seqR (n + res.st'.m) env Δ inRΔ outRΔ
                    have hline1' := res.hline; rw [hOR] at hline1'
                    simp only [EFState.HasLine, instListR_cons, fregeDisj, instR, hSig, ↓reduceIte] at hline1'
                    rcases emitBS res.st'.b csMuxConR_T (sub3 P G1 D1) with ⟨⟨bRT, iRT⟩, hRTlen, hRTline, hRTold⟩
                    rcases emitBSMP1 bRT csMuxConR_F (sub4 P Q G1 D1) res.idx (hRTold _ _ hline1') with
                      ⟨⟨bRF, iRF⟩, hRFlen, hRFline, hRFold, _, _⟩
                    have h1s : n + st.m ≤ n + res.st'.m := by have := res.hmLe; omega
                    have hWle : w1.length ≤ qSize A := by
                      rw [hokR.1]; simp only [outCountR, hSig, ↓reduceIte]; exact witCount_le_qSize true A
                    rcases g1ContractMuxCore true res.st' env A bRT bRF iRT iRF P hWle (by rw [hokR.1, hokR.2.2.1])
                      hokR.2.1 hokR.2.2.2.1 (fun v => witLt_mono h1s (henv v))
                      (WitsOk.mono h1s hiL) (WitsOk.mono h1s hiR.2.2) res.hokL hokR.2.2.2.2
                      (by dsimp only at hRTlen; omega) (by dsimp only at hRFlen; omega)
                      (fun j ψ hj => hRFold j _ (hRTold j _ hj)) (hRFold _ _ hRTline) hRFline with
                      ⟨⟨stF, iMrg, wsM⟩, hFmLe, hFmBd, hFlen, hWlen, hWlt, hoL', hoR', hLine, hOld⟩
                    refine ⟨stF, iMrg, res.outL, wsM :: outRΔ, Nat.le_trans res.hmLe hFmLe,
                      by have := res.hmBound; simp only [gStarSize, seqSize, qListSize] at hFmBd this ⊢; omega,
                      by have := res.hlen; simp only [gStarSize, seqSize, qListSize, Nat.mul_add, Nat.add_mul]
                           at this hFlen ⊢; omega,
                      hoL', ⟨by rw [hWlen, hokR.1], hWlt, hoR'⟩,
                      by simpa only [EFState.HasLine, instListR_cons, fregeDisj, instR, hSig, ↓reduceIte] using hLine,
                      fun j ψ hj => liftF_builder_comp res.hold (hOld (by omega)) _ hj⟩
                | false =>
                    exact g1StepUnary res rfl res.outL (w1 :: outRΔ) res.hokL ⟨hokR.1, hokR.2.1, hokR.2.2.2.2⟩
                      csContractR (sub3 (instWit (n + res.st'.m) env false A inA)
                        (seqL (n + res.st'.m) env Γ inL res.outL) (seqR (n + res.st'.m) env Δ inRΔ outRΔ))
                      (by simp only [substFormula, sub3, fregeOr, FregeFormula.neg, instListR_cons,
                            fregeDisj, instR, hSig, Bool.false_eq_true, ↓reduceIte, hOR])
                      (by simp only [substFormula, sub3, fregeOr, FregeFormula.neg, instListR_cons,
                            fregeDisj, instR, hSig, Bool.false_eq_true, ↓reduceIte])
  | @GStarProof.exchangeL _ Γ₁ Γ₂ Δ A B d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      have hsp := witsOk_split Γ₁ (B :: A :: Γ₂) inL hiL
      have hIn1 := hsp.1; have hIn2 := hsp.2
      cases hD : inL.drop Γ₁.length with
      | nil => rw [hD] at hIn2; exact hIn2.elim
      | cons iB r1 =>
          cases r1 with
          | nil => rw [hD] at hIn2; exact hIn2.2.2.elim
          | cons iA iΓ₂ =>
              rw [hD] at hIn2
              have hΓ' : allSigOrPi 1 (Γ₁ ++ A :: B :: Γ₂) = true := by
                simp only [allSigOrPi_append, allSigOrPi_cons, Bool.and_eq_true] at hΓ ⊢
                exact ⟨hΓ.1, hΓ.2.2.1, hΓ.2.1, hΓ.2.2.2⟩
              have res := g1StarWitnessRec d st env (inL.take Γ₁.length ++ iA :: iB :: iΓ₂) inR hΓ' hΔ henv
                (g1Exchange_swap_wits hIn1 hIn2) hiR
              have ⟨hO1, hO2⟩ := witsOk_split Γ₁ (A :: B :: Γ₂) res.outL res.hokL
              cases hDO : res.outL.drop Γ₁.length with
              | nil => exact (hDO ▸ hO2).elim
              | cons oA ro1 => cases ro1 with
                | nil => exact (hDO ▸ hO2).2.2.elim
                | cons oB oΓ₂ =>
                    rw [hDO] at hO2
                    let prefF := instListL (n + res.st'.m) env Γ₁ (inL.take Γ₁.length) (res.outL.take Γ₁.length)
                    have hPrem := res.hline
                    rw [show instListL (n + res.st'.m) env (Γ₁ ++ A :: B :: Γ₂)
                        (inL.take Γ₁.length ++ iA :: iB :: iΓ₂) res.outL = prefF ++
                        instL (n + res.st'.m) env A iA oA :: instL (n + res.st'.m) env B iB oB ::
                        instListL (n + res.st'.m) env Γ₂ iΓ₂ oΓ₂ by
                      conv_lhs => rw [← List.take_append_drop Γ₁.length res.outL, hDO]
                      exact instListL_append _ _ Γ₁ (A :: B :: Γ₂) _ _ _ _
                        (WitsOk.length_eq hIn1) (WitsOk.length_eq hO1)] at hPrem
                    exact g1ExchangeStep false res
                      (by simp only [gStarSize, seqSize, qListSize_append, qListSize])
                      prefF _ _ _ (g1Exchange_swap_wits hO1 hO2) res.hokR hPrem
                      (fun _ => by
                        have hTk := List.take_left' (l₂ := oB :: oA :: oΓ₂) (WitsOk.length_eq hO1)
                        have hDr := List.drop_left' (l₂ := oB :: oA :: oΓ₂) (WitsOk.length_eq hO1)
                        have hEq := g1Exchange_list_eq (L₂ := B :: A :: Γ₂) (instListL (n + res.st'.m) env)
                          (instListL_append _ env) (WitsOk.length_eq hIn1)
                          (by rw [hTk]; exact WitsOk.length_eq hO1) hD hDr
                        rw [hTk] at hEq; exact hEq)
                      (fun h => False.elim (Bool.false_ne_true h))
                      (fun _ => rfl) (fun h => False.elim (Bool.false_ne_true h))
                      (by rw [instListL_length]; simp only [seqSize, qListSize_append]
                          have := list_length_le_qListSize Γ₁; omega)
  | @GStarProof.exchangeR _ Γ Δ₁ Δ₂ A B d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      have hsp := witsOk_split Δ₁ (B :: A :: Δ₂) inR hiR
      have hIn1 := hsp.1; have hIn2 := hsp.2
      cases hD : inR.drop Δ₁.length with
      | nil => rw [hD] at hIn2; exact hIn2.elim
      | cons iB r1 =>
          cases r1 with
          | nil => rw [hD] at hIn2; exact hIn2.2.2.elim
          | cons iA iΔ₂ =>
              rw [hD] at hIn2
              have hΔ' : allSigOrPi 1 (Δ₁ ++ A :: B :: Δ₂) = true := by
                simp only [allSigOrPi_append, allSigOrPi_cons, Bool.and_eq_true] at hΔ ⊢
                exact ⟨hΔ.1, hΔ.2.2.1, hΔ.2.1, hΔ.2.2.2⟩
              have res := g1StarWitnessRec d st env inL (inR.take Δ₁.length ++ iA :: iB :: iΔ₂) hΓ hΔ' henv hiL
                (g1Exchange_swap_wits hIn1 hIn2)
              have ⟨hO1, hO2⟩ := witsOk_split Δ₁ (A :: B :: Δ₂) res.outR res.hokR
              cases hDO : res.outR.drop Δ₁.length with
              | nil => exact (hDO ▸ hO2).elim
              | cons oA ro1 => cases ro1 with
                | nil => exact (hDO ▸ hO2).2.2.elim
                | cons oB oΔ₂ =>
                    rw [hDO] at hO2
                    let prefF := instListR (n + res.st'.m) env Δ₁ (inR.take Δ₁.length) (res.outR.take Δ₁.length)
                    have hPrem := res.hline
                    rw [show instListR (n + res.st'.m) env (Δ₁ ++ A :: B :: Δ₂)
                        (inR.take Δ₁.length ++ iA :: iB :: iΔ₂) res.outR = prefF ++
                        instR (n + res.st'.m) env A iA oA :: instR (n + res.st'.m) env B iB oB ::
                        instListR (n + res.st'.m) env Δ₂ iΔ₂ oΔ₂ by
                      conv_lhs => rw [← List.take_append_drop Δ₁.length res.outR, hDO]
                      exact instListR_append _ _ Δ₁ (A :: B :: Δ₂) _ _ _ _
                        (WitsOk.length_eq hIn1) (WitsOk.length_eq hO1)] at hPrem
                    exact g1ExchangeStep true res
                      (by simp only [gStarSize, seqSize, qListSize_append, qListSize])
                      prefF _ _ _ res.hokL (g1Exchange_swap_wits hO1 hO2) hPrem
                      (fun h => False.elim (Bool.noConfusion h))
                      (fun _ => by
                        have hTk := List.take_left' (l₂ := oB :: oA :: oΔ₂) (WitsOk.length_eq hO1)
                        have hDr := List.drop_left' (l₂ := oB :: oA :: oΔ₂) (WitsOk.length_eq hO1)
                        have hEq := g1Exchange_list_eq (L₂ := B :: A :: Δ₂) (instListR (n + res.st'.m) env)
                          (instListR_append _ env) (WitsOk.length_eq hIn1)
                          (by rw [hTk]; exact WitsOk.length_eq hO1) hD hDr
                        rw [hTk] at hEq; exact hEq)
                      (fun h => False.elim (Bool.noConfusion h)) (fun _ => rfl)
                      (by rw [instListR_length]; simp only [seqSize, qListSize_append]
                          have := list_length_le_qListSize Δ₁; omega)
  | @GStarProof.negL _ Γ Δ A d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inL with
      | nil => exact hiL.elim
      | cons inA inLΓ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΓ
          cases hSig : IsSigmaQ 1 (.neg A) with
          | true =>
              have hPiA : IsPiQ 1 A = true := by rwa [isSigmaQ1_neg_iff] at hSig
              have hiRA : inA.length = inCountR A := by
                rw [inCountR_of_pi1 hPiA]
                simpa only [inCountL, hSig, ↓reduceIte, witCount, Bool.not_true] using hiL.1
              have res := g1StarWitnessRec d st env inLΓ (inA :: inR) hΓ.2
                (allSigOrPi_cons_pi hPiA hΔ) henv hiL.2.2 ⟨hiRA, hiL.2.1, hiR⟩
              cases hOR : res.outR with
              | nil => exact (hOR ▸ res.hokR).elim
              | cons _ outRΔ =>
                  have hokR := res.hokR; rw [hOR] at hokR
                  exact g1StepUnary res rfl ([] :: res.outL) outRΔ
                      (witsOk_cons_nil (by simp only [outCountL, hSig, ↓reduceIte]) res.hokL) hokR.2.2 csNegL
                      (sub3 (instWit (n + res.st'.m) env false A inA)
                        (seqL (n + res.st'.m) env Γ inLΓ res.outL) (seqR (n + res.st'.m) env Δ inR outRΔ))
                      (by simp only [hOR, instListR_cons, fregeDisj,
                            instR_of_pi1 _ _ hPiA]; rfl)
                      (by simp only [instListL_cons, fregeConj,
                            instL, hSig, ↓reduceIte, instWit, instWitAux, Bool.not_true]; rfl)
          | false =>
              have hPiNeg : IsPiQ 1 (.neg A) = true := isSigmaQ1_of_or_not_sig hΓ.1 (hSig ▸ Bool.false_ne_true)
              have hSigA : IsSigmaQ 1 A = true := by rwa [isPiQ1_neg_iff] at hPiNeg
              have res := g1StarWitnessRec d st env inLΓ ([] :: inR) hΓ.2
                (allSigOrPi_cons_sig hSigA hΔ) henv hiL.2.2
                (witsOk_cons_nil (by simp only [inCountR, hSigA, ↓reduceIte]) hiR)
              cases hOR : res.outR with
              | nil => exact (hOR ▸ res.hokR).elim
              | cons oA outRΔ =>
                  have hokR := res.hokR; rw [hOR] at hokR
                  have hoALen : oA.length = outCountL (.neg A) := by
                    simp only [outCountL, hSig, Bool.false_eq_true, ↓reduceIte, witCount, Bool.not_false]
                    simpa only [outCountR, hSigA, ↓reduceIte] using hokR.1
                  exact g1StepUnary res rfl (oA :: res.outL) outRΔ ⟨hoALen, hokR.2.1, res.hokL⟩ hokR.2.2 csNegL
                    (sub3 (instWit (n + res.st'.m) env true A oA)
                      (seqL (n + res.st'.m) env Γ inLΓ res.outL) (seqR (n + res.st'.m) env Δ inR outRΔ))
                    (by simp only [hOR, instListR_cons, fregeDisj, instR, hSigA, ↓reduceIte]; rfl)
                    (by simp only [instListL_cons, fregeConj, instL, hSig,
                          Bool.false_eq_true, ↓reduceIte, instWit, instWitAux, Bool.not_false]; rfl)
  | @GStarProof.negR _ Γ Δ A d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inR with
      | nil => exact hiR.elim
      | cons inA inRΔ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΔ
          cases hSig : IsSigmaQ 1 (.neg A) with
          | true =>
              have hPiA : IsPiQ 1 A = true := by rwa [isSigmaQ1_neg_iff] at hSig
              have res := g1StarWitnessRec d st env ([] :: inL) inRΔ
                (allSigOrPi_cons_pi hPiA hΓ) hΔ.2 henv (witsOk_cons_nil (inCountL_of_pi1 hPiA) hiL) hiR.2.2
              cases hOL : res.outL with
              | nil => exact (hOL ▸ res.hokL).elim
              | cons oA outLΓ =>
                  have hokL := res.hokL; rw [hOL] at hokL
                  have hoALen : oA.length = outCountR (.neg A) := by
                    simp only [outCountR, hSig, ↓reduceIte, witCount, Bool.not_true]
                    simpa only [outCountL_of_pi1 hPiA] using hokL.1
                  exact g1StepUnary res rfl outLΓ (oA :: res.outR) hokL.2.2 ⟨hoALen, hokL.2.1, res.hokR⟩ csNegR
                    (sub3 (instWit (n + res.st'.m) env false A oA)
                      (seqL (n + res.st'.m) env Γ inL outLΓ) (seqR (n + res.st'.m) env Δ inRΔ res.outR))
                    (by simp only [hOL, instListL_cons, fregeConj, instL_of_pi1 _ _ hPiA]; rfl)
                    (by simp only [instListR_cons, fregeDisj,
                          instR, hSig, ↓reduceIte, instWit, instWitAux, Bool.not_true]; rfl)
          | false =>
              have hPiNeg : IsPiQ 1 (.neg A) = true := isSigmaQ1_of_or_not_sig hΔ.1 (hSig ▸ Bool.false_ne_true)
              have hSigA : IsSigmaQ 1 A = true := by rwa [isPiQ1_neg_iff] at hPiNeg
              have hiLA : inA.length = inCountL A := by
                simp only [inCountL, hSigA, ↓reduceIte]
                simpa only [inCountR, hSig, Bool.false_eq_true, ↓reduceIte, witCount, Bool.not_false] using hiR.1
              have res := g1StarWitnessRec d st env (inA :: inL) inRΔ
                (allSigOrPi_cons_sig hSigA hΓ) hΔ.2 henv ⟨hiLA, hiR.2.1, hiL⟩ hiR.2.2
              cases hOL : res.outL with
              | nil => exact (hOL ▸ res.hokL).elim
              | cons _ outLΓ =>
                  have hokL := res.hokL; rw [hOL] at hokL
                  exact g1StepUnary res rfl outLΓ ([] :: res.outR) hokL.2.2
                    (witsOk_cons_nil (by simp only [outCountR, hSig, Bool.false_eq_true, ↓reduceIte]) res.hokR) csNegR
                    (sub3 (instWit (n + res.st'.m) env true A inA)
                      (seqL (n + res.st'.m) env Γ inL outLΓ) (seqR (n + res.st'.m) env Δ inRΔ res.outR))
                    (by simp only [hOL, instListL_cons, fregeConj, instL, hSigA, ↓reduceIte]; rfl)
                    (by simp only [instListR_cons, fregeDisj, instR, hSig,
                          Bool.false_eq_true, ↓reduceIte, instWit, instWitAux, Bool.not_false]; rfl)
  | @GStarProof.andL _ Γ Δ A B d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inL with
      | nil => exact hiL.elim
      | cons inAB inLΓ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΓ
          cases hSig : IsSigmaQ 1 (.and A B) with
          | true =>
              have hAB := by simpa only [isSigmaQ1_and_iff, Bool.and_eq_true] using hSig
              have htd := witsOk_take_drop (k1 := witCount true A) (k2 := witCount true B)
                (by simpa only [inCountL, hSig, ↓reduceIte, witCount] using hiL.1) hiL.2.1
              have res := g1StarWitnessRec d st env
                (inAB.take (witCount true A) :: inAB.drop (witCount true A) :: inLΓ) inR
                (allSigOrPi_cons_sig hAB.1 (allSigOrPi_cons_sig hAB.2 hΓ.2)) hΔ henv
                ⟨by simp only [inCountL, hAB.1, ↓reduceIte, htd.1], htd.2.2.1,
                  by simp only [inCountL, hAB.2, ↓reduceIte, htd.2.1], htd.2.2.2.1, hiL.2.2⟩ hiR
              cases hOL : res.outL with
              | nil => exact (hOL ▸ res.hokL).elim
              | cons _ rest1 => cases rest1 with
                | nil => exact (hOL ▸ res.hokL).2.2.elim
                | cons _ outLΓ =>
                    have hokL := res.hokL; rw [hOL] at hokL
                    exact g1StepUnary res rfl ([] :: outLΓ) res.outR
                      (witsOk_cons_nil (by simp only [outCountL, hSig, ↓reduceIte]) hokL.2.2.2.2) res.hokR csAndL
                      (sub4 (instWit (n + res.st'.m) env true A (inAB.take (witCount true A)))
                        (instWit (n + res.st'.m) env true B (inAB.drop (witCount true A)))
                        (seqL (n + res.st'.m) env Γ inLΓ outLΓ) (seqR (n + res.st'.m) env Δ inR res.outR))
                      (by simp only [hOL, instListL_cons, fregeConj,
                            instL, hAB.1, hAB.2, ↓reduceIte]; rfl)
                      (by have hEq := instWit_and (N := n + res.st'.m) env true A B
                            (inAB.take (witCount true A)) (inAB.drop (witCount true A)) htd.1
                          rw [htd.2.2.2.2] at hEq
                          simp only [instListL_cons, fregeConj,
                            instL, hSig, ↓reduceIte, hEq]; rfl)
          | false =>
              have hPiAB : IsPiQ 1 (.and A B) = true := isSigmaQ1_of_or_not_sig hΓ.1 (hSig ▸ Bool.false_ne_true)
              have hAB := by simpa only [isPiQ1_and_iff, Bool.and_eq_true] using hPiAB
              have res := g1StarWitnessRec d st env ([] :: [] :: inLΓ) inR
                (allSigOrPi_cons_pi hAB.1 (allSigOrPi_cons_pi hAB.2 hΓ.2)) hΔ henv
                (witsOk_cons_nil (inCountL_of_pi1 hAB.1) (witsOk_cons_nil (inCountL_of_pi1 hAB.2) hiL.2.2)) hiR
              cases hOL : res.outL with
              | nil => exact (hOL ▸ res.hokL).elim
              | cons oA rest1 => cases rest1 with
                | nil => exact (hOL ▸ res.hokL).2.2.elim
                | cons oB outLΓ =>
                    have hokL := res.hokL; rw [hOL] at hokL
                    have hoA : oA.length = witCount false A := by have h := hokL.1; rwa [outCountL_of_pi1 hAB.1] at h
                    have hoB : oB.length = witCount false B := by
                      have h := hokL.2.2.1; rwa [outCountL_of_pi1 hAB.2] at h
                    exact g1StepUnary res rfl ((oA ++ oB) :: outLΓ) res.outR
                      ⟨by simp only [List.length_append, outCountL, hSig, Bool.false_eq_true, ↓reduceIte,
                            witCount, hoA, hoB], witLt_append hokL.2.1 hokL.2.2.2.1, hokL.2.2.2.2⟩ res.hokR csAndL
                      (sub4 (instWit (n + res.st'.m) env false A oA) (instWit (n + res.st'.m) env false B oB)
                        (seqL (n + res.st'.m) env Γ inLΓ outLΓ) (seqR (n + res.st'.m) env Δ inR res.outR))
                      (by simp only [hOL, instListL_cons, fregeConj,
                            instL_of_pi1 _ _ hAB.1, instL_of_pi1 _ _ hAB.2]; rfl)
                      (by simp only [instListL_cons, fregeConj, instL, hSig,
                            Bool.false_eq_true, ↓reduceIte, instWit_and _ false A B _ _ hoA]; rfl)
  | @GStarProof.orR _ Γ Δ A B d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inR with
      | nil => exact hiR.elim
      | cons inAB inRΔ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΔ
          cases hSig : IsSigmaQ 1 (.or A B) with
          | true =>
              have hAB := by simpa only [isSigmaQ1_or_iff, Bool.and_eq_true] using hSig
              have res := g1StarWitnessRec d st env inL ([] :: [] :: inRΔ) hΓ
                (allSigOrPi_cons_sig hAB.1 (allSigOrPi_cons_sig hAB.2 hΔ.2)) henv hiL
                (witsOk_cons_nil (by simp only [inCountR, hAB.1, ↓reduceIte])
                  (witsOk_cons_nil (by simp only [inCountR, hAB.2, ↓reduceIte]) hiR.2.2))
              cases hOR : res.outR with
              | nil => exact (hOR ▸ res.hokR).elim
              | cons oA rest1 => cases rest1 with
                | nil => exact (hOR ▸ res.hokR).2.2.elim
                | cons oB outRΔ =>
                    have hokR := res.hokR; rw [hOR] at hokR
                    have hoA : oA.length = witCount true A := by simpa only [outCountR, hAB.1, ↓reduceIte] using hokR.1
                    have hoB : oB.length = witCount true B := by
                      simpa only [outCountR, hAB.2, ↓reduceIte] using hokR.2.2.1
                    exact g1StepUnary res rfl res.outL ((oA ++ oB) :: outRΔ) res.hokL
                      ⟨by simp only [List.length_append, outCountR, hSig, ↓reduceIte, witCount, hoA, hoB],
                       witLt_append hokR.2.1 hokR.2.2.2.1, hokR.2.2.2.2⟩ csOrR
                      (sub4 (instWit (n + res.st'.m) env true A oA) (instWit (n + res.st'.m) env true B oB)
                        (seqL (n + res.st'.m) env Γ inL res.outL) (seqR (n + res.st'.m) env Δ inRΔ outRΔ))
                      (by simp only [hOR, instListR_cons, fregeDisj,
                            instR, hAB.1, hAB.2, ↓reduceIte]; rfl)
                      (by simp only [instListR_cons, fregeDisj,
                            instR, hSig, ↓reduceIte, instWit_or _ true A B _ _ hoA]; rfl)
          | false =>
              have hPiAB : IsPiQ 1 (.or A B) = true := isSigmaQ1_of_or_not_sig hΔ.1 (hSig ▸ Bool.false_ne_true)
              have hAB := by simpa only [isPiQ1_or_iff, Bool.and_eq_true] using hPiAB
              have htd := witsOk_take_drop (k1 := witCount false A) (k2 := witCount false B)
                (by simpa only [inCountR, hSig, Bool.false_eq_true, ↓reduceIte, witCount] using hiR.1) hiR.2.1
              have res := g1StarWitnessRec d st env inL
                (inAB.take (witCount false A) :: inAB.drop (witCount false A) :: inRΔ) hΓ
                (allSigOrPi_cons_pi hAB.1 (allSigOrPi_cons_pi hAB.2 hΔ.2)) henv hiL
                ⟨by rw [inCountR_of_pi1 hAB.1]; exact htd.1, htd.2.2.1,
                  by rw [inCountR_of_pi1 hAB.2]; exact htd.2.1, htd.2.2.2.1, hiR.2.2⟩
              cases hOR : res.outR with
              | nil => exact (hOR ▸ res.hokR).elim
              | cons _ rest1 => cases rest1 with
                | nil => exact (hOR ▸ res.hokR).2.2.elim
                | cons _ outRΔ =>
                    have hokR := res.hokR; rw [hOR] at hokR
                    exact g1StepUnary res rfl res.outL ([] :: outRΔ) res.hokL
                      (witsOk_cons_nil (by simp only [outCountR, hSig, Bool.false_eq_true, ↓reduceIte])
                        hokR.2.2.2.2) csOrR
                      (sub4 (instWit (n + res.st'.m) env false A (inAB.take (witCount false A)))
                        (instWit (n + res.st'.m) env false B (inAB.drop (witCount false A)))
                        (seqL (n + res.st'.m) env Γ inL res.outL) (seqR (n + res.st'.m) env Δ inRΔ outRΔ))
                      (by simp only [hOR, instListR_cons, fregeDisj,
                            instR_of_pi1 _ _ hAB.1, instR_of_pi1 _ _ hAB.2]; rfl)
                      (by have hEq := instWit_or (N := n + res.st'.m) env false A B
                            (inAB.take (witCount false A)) (inAB.drop (witCount false A)) htd.1
                          rw [htd.2.2.2.2] at hEq
                          simp only [instListR_cons, fregeDisj,
                            instR, hSig, Bool.false_eq_true, ↓reduceIte, hEq]; rfl)
  | @GStarProof.impR _ Γ Δ A B d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inR with
      | nil => exact hiR.elim
      | cons inAB inRΔ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΔ
          cases hSig : IsSigmaQ 1 (.imp A B) with
          | true =>
              have hAB := by simpa only [isSigmaQ1_imp_iff, Bool.and_eq_true] using hSig
              have res := g1StarWitnessRec d st env ([] :: inL) ([] :: inRΔ)
                (allSigOrPi_cons_pi hAB.1 hΓ) (allSigOrPi_cons_sig hAB.2 hΔ.2) henv
                (witsOk_cons_nil (inCountL_of_pi1 hAB.1) hiL)
                (witsOk_cons_nil (by simp only [inCountR, hAB.2, ↓reduceIte]) hiR.2.2)
              cases hOL : res.outL with
              | nil => exact (hOL ▸ res.hokL).elim
              | cons oA outLΓ => cases hOR : res.outR with
                | nil => exact (hOR ▸ res.hokR).elim
                | cons oB outRΔ =>
                    have hokL := res.hokL; rw [hOL] at hokL
                    have hokR := res.hokR; rw [hOR] at hokR
                    have hoA : oA.length = witCount false A := by have h := hokL.1; rwa [outCountL_of_pi1 hAB.1] at h
                    have hoB : oB.length = witCount true B := by simpa only [outCountR, hAB.2, ↓reduceIte] using hokR.1
                    exact g1StepUnary res rfl outLΓ ((oA ++ oB) :: outRΔ) hokL.2.2
                      ⟨by simp only [List.length_append, outCountR, hSig, ↓reduceIte,
                            witCount, Bool.not_true, hoA, hoB],
                       witLt_append hokL.2.1 hokR.2.1, hokR.2.2⟩ csImpR
                      (sub4 (instWit (n + res.st'.m) env false A oA) (instWit (n + res.st'.m) env true B oB)
                        (seqL (n + res.st'.m) env Γ inL outLΓ) (seqR (n + res.st'.m) env Δ inRΔ outRΔ))
                      (by simp only [hOL, hOR, instListL_cons, instListR_cons,
                            fregeConj, fregeDisj, instL_of_pi1 _ _ hAB.1, instR, hAB.2, ↓reduceIte]; rfl)
                      (by have hEq := instWit_imp (N := n + res.st'.m) env true A B oA oB
                            (by simp only [Bool.not_true]; exact hoA)
                          simp only [Bool.not_true] at hEq
                          simp only [instListR_cons, fregeDisj, instR, hSig, ↓reduceIte, hEq]; rfl)
          | false =>
              have hPiAB : IsPiQ 1 (.imp A B) = true := isSigmaQ1_of_or_not_sig hΔ.1 (hSig ▸ Bool.false_ne_true)
              have hAB := by simpa only [isPiQ1_imp_iff, Bool.and_eq_true] using hPiAB
              have htd := witsOk_take_drop (k1 := witCount true A) (k2 := witCount false B)
                (by simpa only [inCountR, hSig, Bool.false_eq_true, ↓reduceIte, witCount, Bool.not_false]
                  using hiR.1) hiR.2.1
              have res := g1StarWitnessRec d st env (inAB.take (witCount true A) :: inL)
                (inAB.drop (witCount true A) :: inRΔ)
                (allSigOrPi_cons_sig hAB.1 hΓ) (allSigOrPi_cons_pi hAB.2 hΔ.2) henv
                ⟨by simp only [inCountL, hAB.1, ↓reduceIte, htd.1], htd.2.2.1, hiL⟩
                ⟨by rw [inCountR_of_pi1 hAB.2]; exact htd.2.1, htd.2.2.2.1, hiR.2.2⟩
              cases hOL : res.outL with
              | nil => exact (hOL ▸ res.hokL).elim
              | cons _ outLΓ => cases hOR : res.outR with
                | nil => exact (hOR ▸ res.hokR).elim
                | cons _ outRΔ =>
                    have hokL := res.hokL; rw [hOL] at hokL
                    have hokR := res.hokR; rw [hOR] at hokR
                    exact g1StepUnary res rfl outLΓ ([] :: outRΔ) hokL.2.2
                      (witsOk_cons_nil (by simp only [outCountR, hSig, Bool.false_eq_true, ↓reduceIte]) hokR.2.2) csImpR
                      (sub4 (instWit (n + res.st'.m) env true A (inAB.take (witCount true A)))
                        (instWit (n + res.st'.m) env false B (inAB.drop (witCount true A)))
                        (seqL (n + res.st'.m) env Γ inL outLΓ) (seqR (n + res.st'.m) env Δ inRΔ outRΔ))
                      (by simp only [hOL, hOR, instListL_cons, instListR_cons,
                            fregeConj, fregeDisj, instL, hAB.1, ↓reduceIte, instR_of_pi1 _ _ hAB.2]; rfl)
                      (by have hEq := instWit_imp (N := n + res.st'.m) env false A B
                            (inAB.take (witCount true A)) (inAB.drop (witCount true A))
                            (by simp only [Bool.not_false]; exact htd.1)
                          rw [htd.2.2.2.2] at hEq; simp only [Bool.not_false] at hEq
                          simp only [instListR_cons, fregeDisj,
                            instR, hSig, Bool.false_eq_true, ↓reduceIte, hEq]; rfl)
  | @GStarProof.andR _ Γ Δ A B d₁ d₂ => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inR with
      | nil => exact hiR.elim
      | cons inAB inRΔ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΔ
          have hABsz : 3 ≤ qSize (.and A B) := by have := qSize_pos A; have := qSize_pos B; simp only [qSize]; omega
          cases hSig : IsSigmaQ 1 (.and A B) with
          | true =>
              have hAB := by simpa only [isSigmaQ1_and_iff, Bool.and_eq_true] using hSig
              have r1 := g1StarWitnessRec d₁ st env inL ([] :: inRΔ) hΓ (allSigOrPi_cons_sig hAB.1 hΔ.2)
                henv hiL (witsOk_cons_nil (by simp only [inCountR, hAB.1, ↓reduceIte]) hiR.2.2)
              have h1 := Nat.add_le_add_left r1.hmLe n
              have r2 := g1StarWitnessRec d₂ r1.st' env inL ([] :: inRΔ) hΓ (allSigOrPi_cons_sig hAB.2 hΔ.2)
                (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiL)
                (witsOk_cons_nil (by simp only [inCountR, hAB.2, ↓reduceIte]) (WitsOk.mono h1 hiR.2.2))
              have h2 := Nat.add_le_add_left r2.hmLe n
              cases hOR1 : r1.outR with
              | nil => exact (hOR1 ▸ r1.hokR).elim
              | cons oA oR1 => cases hOR2 : r2.outR with
                | nil => exact (hOR2 ▸ r2.hokR).elim
                | cons oB oR2 =>
                    have hok1 := r1.hokR; rw [hOR1] at hok1; have hok2 := r2.hokR; rw [hOR2] at hok2
                    have hoA : oA.length = witCount true A := by
                      simpa only [outCountR, hAB.1, ↓reduceIte] using hok1.1
                    have hoB : oB.length = witCount true B := by
                      simpa only [outCountR, hAB.2, ↓reduceIte] using hok2.1
                    let aF := instWit (n + r2.st'.m) env true A oA; let bF := instWit (n + r2.st'.m) env true B oB
                    have hl1 := by
                      have hl0 := r1.hline; rw [hOR1] at hl0
                      simp only [instListR_cons, fregeDisj, instR, hAB.1, ↓reduceIte] at hl0
                      exact g1Pair_hl1 true true h2 (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiL)
                        (WitsOk.mono h1 hiR.2.2) r1.hokL hok1.2.2 hok1.2.1 r2.hold hl0
                    have hl2 := r2.hline; rw [hOR2] at hl2
                    simp only [instListR_cons, fregeDisj, instR, hAB.2, ↓reduceIte] at hl2
                    rcases g1MergeBinCore true (.and A B) aF bF (fregeAnd aF bF) r2.idx r1.idx
                      csMuxAndR_T csMuxAndR_F r1.hmLe r2.hmLe r1.hmBound r2.hmBound r1.hlen r2.hlen hABsz
                      henv hiR.2.1 hiL hiR.2.2 r2.hokL (WitsOk.mono h2 r1.hokL) hok2.2.2 (WitsOk.mono h2 hok1.2.2)
                      (by simp only [List.length_append, outCountR, hSig, ↓reduceIte, witCount, hoA, hoB])
                      (witLt_append (fun x hx => witLt_mono h2 (hok1.2.1 x hx)) hok2.2.1)
                      (by simp only [↓reduceIte, instR, hSig, instWit_and _ true A B _ _ hoA, aF, bF])
                      hl2 hl1 rfl rfl r1.hold r2.hold
                      (gStarSize (.andR A B d₁ d₂)) (by simp only [gStarSize, seqSize, qListSize]; omega) with
                      ⟨⟨stF, iM, oLM, oRM⟩, hm1, hm2, hlen, hoLM, hoRM, hoLen, hoLt, hLine, hHold⟩
                    exact ⟨stF, iM, oLM, (oA ++ oB) :: oRM, hm1, hm2, hlen, hoLM, ⟨hoLen, hoLt, hoRM⟩,
                      hLine, hHold (Nat.add_le_add_left hm1 n)⟩
          | false =>
              have hPiAB : IsPiQ 1 (.and A B) = true := isSigmaQ1_of_or_not_sig hΔ.1 (hSig ▸ Bool.false_ne_true)
              have hAB := by simpa only [isPiQ1_and_iff, Bool.and_eq_true] using hPiAB
              have htd := witsOk_take_drop (k1 := witCount false A) (k2 := witCount false B)
                (by simpa only [inCountR, hSig, Bool.false_eq_true, ↓reduceIte, witCount] using hiR.1) hiR.2.1
              have r1 := g1StarWitnessRec d₁ st env inL (inAB.take (witCount false A) :: inRΔ) hΓ
                (allSigOrPi_cons_pi hAB.1 hΔ.2) henv hiL
                ⟨by rw [inCountR_of_pi1 hAB.1]; exact htd.1, htd.2.2.1, hiR.2.2⟩
              have h1 := Nat.add_le_add_left r1.hmLe n
              have r2 := g1StarWitnessRec d₂ r1.st' env inL (inAB.drop (witCount false A) :: inRΔ) hΓ
                (allSigOrPi_cons_pi hAB.2 hΔ.2) (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiL)
                ⟨by rw [inCountR_of_pi1 hAB.2]; exact htd.2.1,
                 fun x hx => witLt_mono h1 (htd.2.2.2.1 x hx), WitsOk.mono h1 hiR.2.2⟩
              have h2 := Nat.add_le_add_left r2.hmLe n
              cases hOR1 : r1.outR with
              | nil => exact (hOR1 ▸ r1.hokR).elim
              | cons _ oR1 => cases hOR2 : r2.outR with
                | nil => exact (hOR2 ▸ r2.hokR).elim
                | cons _ oR2 =>
                    have hok1 := r1.hokR; rw [hOR1] at hok1; have hok2 := r2.hokR; rw [hOR2] at hok2
                    let iA := inAB.take (witCount false A); let iB := inAB.drop (witCount false A)
                    let aF := instWit (n + r2.st'.m) env false A iA; let bF := instWit (n + r2.st'.m) env false B iB
                    have hl1 := by
                      have hl0 := r1.hline; rw [hOR1] at hl0
                      simp only [instListR_cons, fregeDisj] at hl0
                      rw [instR_of_pi1 _ _ hAB.1] at hl0
                      exact g1Pair_hl1 true false h2 (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiL)
                        (WitsOk.mono h1 hiR.2.2) r1.hokL hok1.2.2
                        (fun x hx => witLt_mono h1 (htd.2.2.1 x hx)) r2.hold hl0
                    have hl2 := r2.hline; rw [hOR2] at hl2
                    simp only [instListR_cons, fregeDisj, instR_of_pi1 _ _ hAB.2] at hl2
                    rcases g1MergeBinCore true (.and A B) aF bF (fregeAnd aF bF) r2.idx r1.idx
                      csMuxAndR_T csMuxAndR_F r1.hmLe r2.hmLe r1.hmBound r2.hmBound r1.hlen r2.hlen hABsz
                      henv hiR.2.1 hiL hiR.2.2 r2.hokL (WitsOk.mono h2 r1.hokL) hok2.2.2 (WitsOk.mono h2 hok1.2.2)
                      (by simp only [outCountR, hSig, Bool.false_eq_true, ↓reduceIte, List.length_nil])
                      (fun _ hx => False.elim (List.not_mem_nil hx))
                      (by have hEq := instWit_and (N := n + r2.st'.m) env false A B iA iB htd.1
                          rw [htd.2.2.2.2] at hEq
                          simp only [↓reduceIte, instR, hSig, Bool.false_eq_true, hEq, aF, bF, iA, iB])
                      hl2 hl1 rfl rfl r1.hold r2.hold
                      (gStarSize (.andR A B d₁ d₂)) (by simp only [gStarSize, seqSize, qListSize]; omega) with
                      ⟨⟨stF, iM, oLM, oRM⟩, hm1, hm2, hlen, hoLM, hoRM, hoLen, hoLt, hLine, hHold⟩
                    exact ⟨stF, iM, oLM, [] :: oRM, hm1, hm2, hlen, hoLM, ⟨hoLen, hoLt, hoRM⟩,
                      hLine, hHold (Nat.add_le_add_left hm1 n)⟩
  | @GStarProof.orL _ Γ Δ A B d₁ d₂ => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inL with
      | nil => exact hiL.elim
      | cons inAB inLΓ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΓ
          have hABsz : 3 ≤ qSize (.or A B) := by have := qSize_pos A; have := qSize_pos B; simp only [qSize]; omega
          cases hSig : IsSigmaQ 1 (.or A B) with
          | true =>
              have hAB := by simpa only [isSigmaQ1_or_iff, Bool.and_eq_true] using hSig
              have htd := witsOk_take_drop (k1 := witCount true A) (k2 := witCount true B)
                (by simpa only [inCountL, hSig, ↓reduceIte, witCount] using hiL.1) hiL.2.1
              have r1 := g1StarWitnessRec d₁ st env (inAB.take (witCount true A) :: inLΓ) inR
                (allSigOrPi_cons_sig hAB.1 hΓ.2) hΔ henv
                ⟨by simp only [inCountL, hAB.1, ↓reduceIte, htd.1], htd.2.2.1, hiL.2.2⟩ hiR
              have h1 := Nat.add_le_add_left r1.hmLe n
              have r2 := g1StarWitnessRec d₂ r1.st' env (inAB.drop (witCount true A) :: inLΓ) inR
                (allSigOrPi_cons_sig hAB.2 hΓ.2) hΔ (fun v => witLt_mono h1 (henv v))
                ⟨by simp only [inCountL, hAB.2, ↓reduceIte, htd.2.1],
                 fun x hx => witLt_mono h1 (htd.2.2.2.1 x hx), WitsOk.mono h1 hiL.2.2⟩ (WitsOk.mono h1 hiR)
              have h2 := Nat.add_le_add_left r2.hmLe n
              cases hOL1 : r1.outL with
              | nil => exact (hOL1 ▸ r1.hokL).elim
              | cons _ oL1 => cases hOL2 : r2.outL with
                | nil => exact (hOL2 ▸ r2.hokL).elim
                | cons _ oL2 =>
                    have hok1 := r1.hokL; rw [hOL1] at hok1; have hok2 := r2.hokL; rw [hOL2] at hok2
                    let iA := inAB.take (witCount true A); let iB := inAB.drop (witCount true A)
                    let aF := instWit (n + r2.st'.m) env true A iA; let bF := instWit (n + r2.st'.m) env true B iB
                    have hl1 := by
                      have hl0 := r1.hline; rw [hOL1] at hl0
                      simp only [instListL_cons, fregeConj, instL, hAB.1, ↓reduceIte] at hl0
                      exact g1Pair_hl1 false true h2 (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiL.2.2)
                        (WitsOk.mono h1 hiR) hok1.2.2 r1.hokR (fun x hx => witLt_mono h1 (htd.2.2.1 x hx)) r2.hold hl0
                    have hl2 := r2.hline; rw [hOL2] at hl2
                    simp only [instListL_cons, fregeConj, instL, hAB.2, ↓reduceIte] at hl2
                    rcases g1MergeBinCore false (.or A B) aF bF (fregeOr aF bF) r1.idx r2.idx
                      csMuxOrL_T csMuxOrL_F r1.hmLe r2.hmLe r1.hmBound r2.hmBound r1.hlen r2.hlen hABsz
                      henv hiL.2.1 hiL.2.2 hiR (WitsOk.mono h2 hok1.2.2) hok2.2.2 (WitsOk.mono h2 r1.hokR) r2.hokR
                      (by simp only [outCountL, hSig, Bool.false_eq_true, ↓reduceIte, List.length_nil])
                      (fun _ hx => False.elim (List.not_mem_nil hx))
                      (by have hEq := instWit_or (N := n + r2.st'.m) env true A B iA iB htd.1
                          rw [htd.2.2.2.2] at hEq
                          simp only [Bool.false_eq_true, ↓reduceIte, instL, hSig, hEq, aF, bF, iA, iB])
                      hl1 hl2 rfl rfl r1.hold r2.hold
                      (gStarSize (.orL A B d₁ d₂)) (by simp only [gStarSize, seqSize, qListSize]; omega) with
                      ⟨⟨stF, iM, oLM, oRM⟩, hm1, hm2, hlen, hoLM, hoRM, hoLen, hoLt, hLine, hHold⟩
                    exact ⟨stF, iM, [] :: oLM, oRM, hm1, hm2, hlen, ⟨hoLen, hoLt, hoLM⟩,
                      hoRM, hLine, hHold (Nat.add_le_add_left hm1 n)⟩
          | false =>
              have hPiAB : IsPiQ 1 (.or A B) = true := isSigmaQ1_of_or_not_sig hΓ.1 (hSig ▸ Bool.false_ne_true)
              have hAB := by simpa only [isPiQ1_or_iff, Bool.and_eq_true] using hPiAB
              have r1 := g1StarWitnessRec d₁ st env ([] :: inLΓ) inR
                (allSigOrPi_cons_pi hAB.1 hΓ.2) hΔ henv (witsOk_cons_nil (inCountL_of_pi1 hAB.1) hiL.2.2) hiR
              have h1 := Nat.add_le_add_left r1.hmLe n
              have r2 := g1StarWitnessRec d₂ r1.st' env ([] :: inLΓ) inR
                (allSigOrPi_cons_pi hAB.2 hΓ.2) hΔ (fun v => witLt_mono h1 (henv v))
                (witsOk_cons_nil (inCountL_of_pi1 hAB.2) (WitsOk.mono h1 hiL.2.2)) (WitsOk.mono h1 hiR)
              have h2 := Nat.add_le_add_left r2.hmLe n
              cases hOL1 : r1.outL with
              | nil => exact (hOL1 ▸ r1.hokL).elim
              | cons oA oL1 => cases hOL2 : r2.outL with
                | nil => exact (hOL2 ▸ r2.hokL).elim
                | cons oB oL2 =>
                    have hok1 := r1.hokL; rw [hOL1] at hok1; have hok2 := r2.hokL; rw [hOL2] at hok2
                    have hoA : oA.length = witCount false A := by
                      have h := hok1.1; rwa [outCountL_of_pi1 hAB.1] at h
                    have hoB : oB.length = witCount false B := by
                      have h := hok2.1; rwa [outCountL_of_pi1 hAB.2] at h
                    let aF := instWit (n + r2.st'.m) env false A oA; let bF := instWit (n + r2.st'.m) env false B oB
                    have hl1 := by
                      have hl0 := r1.hline; rw [hOL1] at hl0
                      simp only [instListL_cons, fregeConj] at hl0
                      rw [instL_of_pi1 _ _ hAB.1] at hl0
                      exact g1Pair_hl1 false false h2 (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiL.2.2)
                        (WitsOk.mono h1 hiR) hok1.2.2 r1.hokR hok1.2.1 r2.hold hl0
                    have hl2 := r2.hline; rw [hOL2] at hl2
                    simp only [instListL_cons, fregeConj, instL_of_pi1 _ _ hAB.2] at hl2
                    rcases g1MergeBinCore false (.or A B) aF bF (fregeOr aF bF) r1.idx r2.idx
                      csMuxOrL_T csMuxOrL_F r1.hmLe r2.hmLe r1.hmBound r2.hmBound r1.hlen r2.hlen hABsz
                      henv hiL.2.1 hiL.2.2 hiR (WitsOk.mono h2 hok1.2.2) hok2.2.2 (WitsOk.mono h2 r1.hokR) r2.hokR
                      (by simp only [List.length_append, outCountL, hSig, Bool.false_eq_true, ↓reduceIte,
                           witCount, hoA, hoB])
                      (witLt_append (fun x hx => witLt_mono h2 (hok1.2.1 x hx)) hok2.2.1)
                      (by simp only [Bool.false_eq_true, ↓reduceIte, instL, hSig,
                            instWit_or _ false A B _ _ hoA, aF, bF])
                      hl1 hl2 rfl rfl r1.hold r2.hold
                      (gStarSize (.orL A B d₁ d₂)) (by simp only [gStarSize, seqSize, qListSize]; omega) with
                      ⟨⟨stF, iM, oLM, oRM⟩, hm1, hm2, hlen, hoLM, hoRM, hoLen, hoLt, hLine, hHold⟩
                    exact ⟨stF, iM, (oA ++ oB) :: oLM, oRM, hm1, hm2, hlen, ⟨hoLen, hoLt, hoLM⟩,
                      hoRM, hLine, hHold (Nat.add_le_add_left hm1 n)⟩
  | @GStarProof.impL _ Γ Δ A B d₁ d₂ => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inL with
      | nil => exact hiL.elim
      | cons inAB inLΓ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΓ
          have hABsz : 3 ≤ qSize (.imp A B) := by have := qSize_pos A; have := qSize_pos B; simp only [qSize]; omega
          cases hSig : IsSigmaQ 1 (.imp A B) with
          | true =>
              have hAB := by simpa only [isSigmaQ1_imp_iff, Bool.and_eq_true] using hSig
              have htd := witsOk_take_drop (k1 := witCount false A) (k2 := witCount true B)
                (by simpa only [inCountL, hSig, ↓reduceIte, witCount, Bool.not_true] using hiL.1) hiL.2.1
              have r1 := g1StarWitnessRec d₁ st env inLΓ (inAB.take (witCount false A) :: inR) hΓ.2
                (allSigOrPi_cons_pi hAB.1 hΔ) henv hiL.2.2 ⟨by rw [inCountR_of_pi1 hAB.1]; exact htd.1, htd.2.2.1, hiR⟩
              have h1 := Nat.add_le_add_left r1.hmLe n
              have r2 := g1StarWitnessRec d₂ r1.st' env (inAB.drop (witCount false A) :: inLΓ) inR
                (allSigOrPi_cons_sig hAB.2 hΓ.2) hΔ (fun v => witLt_mono h1 (henv v))
                ⟨by simp only [inCountL, hAB.2, ↓reduceIte, htd.2.1],
                 fun x hx => witLt_mono h1 (htd.2.2.2.1 x hx), WitsOk.mono h1 hiL.2.2⟩ (WitsOk.mono h1 hiR)
              have h2 := Nat.add_le_add_left r2.hmLe n
              cases hOR1 : r1.outR with
              | nil => exact (hOR1 ▸ r1.hokR).elim
              | cons _ oR1 => cases hOL2 : r2.outL with
                | nil => exact (hOL2 ▸ r2.hokL).elim
                | cons _ oL2 =>
                    have hok1 := r1.hokR; rw [hOR1] at hok1; have hok2 := r2.hokL; rw [hOL2] at hok2
                    let iA := inAB.take (witCount false A); let iB := inAB.drop (witCount false A)
                    let aF := instWit (n + r2.st'.m) env false A iA; let bF := instWit (n + r2.st'.m) env true B iB
                    have hl1 := by
                      have hl0 := r1.hline; rw [hOR1] at hl0
                      simp only [instListR_cons, fregeDisj] at hl0
                      rw [instR_of_pi1 _ _ hAB.1] at hl0
                      exact g1Pair_hl1 true false h2 (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiL.2.2)
                        (WitsOk.mono h1 hiR) r1.hokL hok1.2.2
                        (fun x hx => witLt_mono h1 (htd.2.2.1 x hx)) r2.hold hl0
                    have hl2 := r2.hline; rw [hOL2] at hl2
                    simp only [instListL_cons, fregeConj, instL, hAB.2, ↓reduceIte] at hl2
                    rcases g1MergeBinCore false (.imp A B) aF bF (.imp aF bF) r2.idx r1.idx
                      csMuxImpL_T csMuxImpL_F r1.hmLe r2.hmLe r1.hmBound r2.hmBound r1.hlen r2.hlen hABsz
                      henv hiL.2.1 hiL.2.2 hiR hok2.2.2 (WitsOk.mono h2 r1.hokL) r2.hokR (WitsOk.mono h2 hok1.2.2)
                      (by simp only [outCountL, hSig, Bool.false_eq_true, ↓reduceIte, List.length_nil])
                      (fun _ hx => False.elim (List.not_mem_nil hx))
                      (by have hEq := instWit_imp (N := n + r2.st'.m) env true A B iA iB
                            (by simp only [Bool.not_true]; exact htd.1)
                          rw [htd.2.2.2.2] at hEq; simp only [Bool.not_true] at hEq
                          simp only [Bool.false_eq_true, ↓reduceIte, instL, hSig, hEq, aF, bF, iA, iB])
                      hl2 hl1 rfl rfl r1.hold r2.hold
                      (gStarSize (.impL A B d₁ d₂)) (by simp only [gStarSize, seqSize, qListSize]; omega) with
                      ⟨⟨stF, iM, oLM, oRM⟩, hm1, hm2, hlen, hoLM, hoRM, hoLen, hoLt, hLine, hHold⟩
                    exact ⟨stF, iM, [] :: oLM, oRM, hm1, hm2, hlen, ⟨hoLen, hoLt, hoLM⟩,
                      hoRM, hLine, hHold (Nat.add_le_add_left hm1 n)⟩
          | false =>
              have hPiAB : IsPiQ 1 (.imp A B) = true := isSigmaQ1_of_or_not_sig hΓ.1 (hSig ▸ Bool.false_ne_true)
              have hAB := by simpa only [isPiQ1_imp_iff, Bool.and_eq_true] using hPiAB
              have r1 := g1StarWitnessRec d₁ st env inLΓ ([] :: inR) hΓ.2 (allSigOrPi_cons_sig hAB.1 hΔ) henv
                hiL.2.2 (witsOk_cons_nil (by simp only [inCountR, hAB.1, ↓reduceIte]) hiR)
              have h1 := Nat.add_le_add_left r1.hmLe n
              have r2 := g1StarWitnessRec d₂ r1.st' env ([] :: inLΓ) inR
                (allSigOrPi_cons_pi hAB.2 hΓ.2) hΔ (fun v => witLt_mono h1 (henv v))
                (witsOk_cons_nil (inCountL_of_pi1 hAB.2) (WitsOk.mono h1 hiL.2.2)) (WitsOk.mono h1 hiR)
              have h2 := Nat.add_le_add_left r2.hmLe n
              cases hOR1 : r1.outR with
              | nil => exact (hOR1 ▸ r1.hokR).elim
              | cons oA oR1 => cases hOL2 : r2.outL with
                | nil => exact (hOL2 ▸ r2.hokL).elim
                | cons oB oL2 =>
                    have hok1 := r1.hokR; rw [hOR1] at hok1; have hok2 := r2.hokL; rw [hOL2] at hok2
                    have hoA : oA.length = witCount true A := by
                      simpa only [outCountR, hAB.1, ↓reduceIte] using hok1.1
                    have hoB : oB.length = witCount false B := by
                      have h := hok2.1; rwa [outCountL_of_pi1 hAB.2] at h
                    let aF := instWit (n + r2.st'.m) env true A oA; let bF := instWit (n + r2.st'.m) env false B oB
                    have hl1 := by
                      have hl0 := r1.hline; rw [hOR1] at hl0
                      simp only [instListR_cons, fregeDisj, instR, hAB.1, ↓reduceIte] at hl0
                      exact g1Pair_hl1 true true h2 (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiL.2.2)
                        (WitsOk.mono h1 hiR) r1.hokL hok1.2.2 hok1.2.1 r2.hold hl0
                    have hl2 := r2.hline; rw [hOL2] at hl2
                    simp only [instListL_cons, fregeConj, instL_of_pi1 _ _ hAB.2] at hl2
                    rcases g1MergeBinCore false (.imp A B) aF bF (.imp aF bF) r2.idx r1.idx
                      csMuxImpL_T csMuxImpL_F r1.hmLe r2.hmLe r1.hmBound r2.hmBound r1.hlen r2.hlen hABsz
                      henv hiL.2.1 hiL.2.2 hiR hok2.2.2 (WitsOk.mono h2 r1.hokL) r2.hokR (WitsOk.mono h2 hok1.2.2)
                      (by simp only [List.length_append, outCountL, hSig, Bool.false_eq_true, ↓reduceIte,
                           witCount, Bool.not_false, hoA, hoB])
                      (witLt_append (fun x hx => witLt_mono h2 (hok1.2.1 x hx)) hok2.2.1)
                      (by have hEq := instWit_imp (N := n + r2.st'.m) env false A B oA oB
                            (by simp only [Bool.not_false]; exact hoA)
                          simp only [Bool.not_false] at hEq
                          simp only [Bool.false_eq_true, ↓reduceIte, instL, hSig, hEq, aF, bF])
                      hl2 hl1 rfl rfl r1.hold r2.hold
                      (gStarSize (.impL A B d₁ d₂)) (by simp only [gStarSize, seqSize, qListSize]; omega) with
                      ⟨⟨stF, iM, oLM, oRM⟩, hm1, hm2, hlen, hoLM, hoRM, hoLen, hoLt, hLine, hHold⟩
                    exact ⟨stF, iM, (oA ++ oB) :: oLM, oRM, hm1, hm2, hlen, ⟨hoLen, hoLt, hoLM⟩,
                      hoRM, hLine, hHold (Nat.add_le_add_left hm1 n)⟩
  | @GStarProof.exR _ Γ Δ body B hB d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inR with
      | nil => exact hiR.elim
      | cons _ inRΔ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΔ
          have hSigEx : IsSigmaQ 1 (.ex body) = true := isSigOrPi1_ex body hΔ.1
          have hSigOp : IsSigmaQ 1 (openQ 0 B body) = true := isSigmaQ_openQ_ex hSigEx hB
          have hAl := st.allocExt (qToFregeEnv (n + st.m) env B)
          have h1 : n + st.m ≤ n + hAl.st'.m := by rw [hAl.hm]; omega
          have res := g1StarWitnessRec d hAl.st' env inL ([] :: inRΔ) hΓ
            (allSigOrPi_cons_sig hSigOp hΔ.2) (fun v => witLt_mono h1 (henv v)) (WitsOk.mono h1 hiL)
            (witsOk_cons_nil (by simp only [inCountR, hSigOp, ↓reduceIte]) (WitsOk.mono h1 hiR.2.2))
          cases hOR : res.outR with
          | nil => exact (hOR ▸ res.hokR).elim
          | cons wBody outRΔ =>
              have hokR := res.hokR; rw [hOR] at hokR
              have hw0 : wBody.length = witCount true body := by
                have h := hokR.1
                simpa only [outCountR, hSigOp, ↓reduceIte, witCount_openQ ((Bool.and_eq_true _ _).mp hB).1] using h
              have hLine1' : res.st'.b.HasLine res.idx (substFormula (sub4
                  (instWit (n + res.st'.m) env true (openQ 0 B body) wBody)
                  (instWit (n + res.st'.m) env true (.ex body) (some (n + st.m) :: wBody))
                  (seqL (n + res.st'.m) env Γ inL res.outL) (seqR (n + res.st'.m) env Δ inRΔ outRΔ))
                  (.imp ev2 (fregeOr ev0 ev3))) := by
                have hl0 := res.hline; rw [hOR] at hl0
                simpa only [EFState.HasLine, substFormula, sub4, ev0, ev1, ev2, ev3, Fin.val_zero,
                  Fin.val_one, Fin.val_two, fregeOr, FregeFormula.neg, efNeg, instListR, List.headD_cons,
                  List.tail_cons, fregeDisj, instR, hSigOp, ↓reduceIte] using hl0
              rcases g1QuantOpenCore hB true wBody hAl res.hmLe res.hmBound res.hlen henv res.hold
                ((Bool.and_eq_true _ _).mp hSigEx).2 (qListSize Γ + qListSize Δ + 1) (by omega) _ _
                res.idx hw0 hokR.2.1 hLine1' with ⟨⟨bFin, iFin, ws⟩, hm1, hm2, hlen, hwLen, hwLt, hLine, hHold⟩
              refine ⟨res.st'.withB bFin, iFin, res.outL, ws :: outRΔ, by dsimp only [EFState.withB]; exact hm1,
                by simp only [EFState.withB, gStarSize, seqSize, qListSize, qSize] at hm2 ⊢; omega,
                by simp only [EFState.withB, gStarSize, seqSize, qListSize, qSize, Nat.mul_add, Nat.add_mul]
                     at hlen ⊢; omega,
                res.hokL, ⟨by simpa only [outCountR, hSigEx, ↓reduceIte, witCount, Nat.add_comm] using hwLen,
                  hwLt, hokR.2.2⟩,
                by simpa only [EFState.HasLine, EFState.withB, instListR_cons, fregeDisj,
                  instR, hSigEx, ↓reduceIte] using hLine, hHold⟩
  | @GStarProof.allL _ Γ Δ body B hB d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inL with
      | nil => exact hiL.elim
      | cons _ inLΓ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΓ
          have ⟨hPiAll, hNSigAll⟩ := isSigOrPi1_all body hΓ.1
          have hPiOp : IsPiQ 1 (openQ 0 B body) = true := isPiQ_openQ_all hPiAll hB
          have hAl := st.allocExt (qToFregeEnv (n + st.m) env B)
          have h1 : n + st.m ≤ n + hAl.st'.m := by rw [hAl.hm]; omega
          have res := g1StarWitnessRec d hAl.st' env ([] :: inLΓ) inR
            (allSigOrPi_cons_pi hPiOp hΓ.2) hΔ (fun v => witLt_mono h1 (henv v))
            (witsOk_cons_nil (inCountL_of_pi1 hPiOp) (WitsOk.mono h1 hiL.2.2)) (WitsOk.mono h1 hiR)
          cases hOL : res.outL with
          | nil => exact (hOL ▸ res.hokL).elim
          | cons wBody outLΓ =>
              have hokL := res.hokL; rw [hOL] at hokL
              have hw0 : wBody.length = witCount false body := by
                have h := hokL.1; rwa [outCountL_of_pi1 hPiOp, witCount_openQ ((Bool.and_eq_true _ _).mp hB).1] at h
              have hLine1' : res.st'.b.HasLine res.idx (substFormula (sub4
                  (instWit (n + res.st'.m) env false (openQ 0 B body) wBody)
                  (instWit (n + res.st'.m) env false (.all body) (some (n + st.m) :: wBody))
                  (seqL (n + res.st'.m) env Γ inLΓ outLΓ) (seqR (n + res.st'.m) env Δ inR res.outR))
                  (.imp (fregeAnd ev0 ev2) ev3)) := by
                have hl0 := res.hline; rw [hOL] at hl0
                simpa only [EFState.HasLine, substFormula, sub4, ev0, ev1, ev2, ev3, Fin.val_zero,
                  Fin.val_one, Fin.val_two, fregeAnd, FregeFormula.neg, efNeg, instListL, List.headD_cons,
                  List.tail_cons, fregeConj, instL_of_pi1 _ _ hPiOp] using hl0
              rcases g1QuantOpenCore hB false wBody hAl res.hmLe res.hmBound res.hlen henv res.hold
                ((Bool.and_eq_true _ _).mp hPiAll).2 (qListSize Γ + qListSize Δ + 1) (by omega) _ _
                res.idx hw0 hokL.2.1 hLine1' with ⟨⟨bFin, iFin, ws⟩, hm1, hm2, hlen, hwLen, hwLt, hLine, hHold⟩
              refine ⟨res.st'.withB bFin, iFin, ws :: outLΓ, res.outR, by dsimp only [EFState.withB]; exact hm1,
                by simp only [EFState.withB, gStarSize, seqSize, qListSize, qSize] at hm2 ⊢; omega,
                by simp only [EFState.withB, gStarSize, seqSize, qListSize, qSize, Nat.mul_add, Nat.add_mul]
                     at hlen ⊢; omega,
                ⟨by simpa only [outCountL, hNSigAll, Bool.false_eq_true, ↓reduceIte, witCount,
                  Bool.not_false, Nat.add_comm] using hwLen, hwLt, hokL.2.2⟩, res.hokR,
                by simpa only [EFState.HasLine, EFState.withB, instListL_cons, fregeConj,
                  instL, hNSigAll, Bool.false_eq_true, ↓reduceIte] using hLine, hHold⟩
  | @GStarProof.exL _ Γ Δ body q hFresh d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inL with
      | nil => exact hiL.elim
      | cons inEx inLΓ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΓ
          have hSigEx : IsSigmaQ 1 (.ex body) = true := isSigOrPi1_ex body hΓ.1
          have hSigOp : IsSigmaQ 1 (openQ 0 (.fvar q) body) = true := isSigmaQ_openQ_ex hSigEx rfl
          cases inEx with
          | nil =>
              have h := hiL.1; simp only [inCountL, hSigEx, ↓reduceIte, witCount, List.length_nil] at h; omega
          | cons w0 wBody =>
              let env' : Nat → WitVal := fun v => if v = q then w0 else env v
              have henv' : ∀ v, witLt (n + st.m) (env' v) := fun v => by
                dsimp only [env']; split; exact hiL.2.1 w0 List.mem_cons_self; exact henv v
              have hwBodyLen : wBody.length = inCountL (openQ 0 (.fvar q) body) := by
                have h := hiL.1; simp only [inCountL, hSigEx, hSigOp, ↓reduceIte, witCount,
                  witCount_openQ (B := .fvar q) rfl, List.length_cons] at h ⊢; omega
              have res := g1StarWitnessRec d st env' (wBody :: inLΓ) inR
                (allSigOrPi_cons_sig hSigOp hΓ.2) hΔ henv'
                ⟨hwBodyLen, fun x hx => hiL.2.1 x (List.mem_cons_of_mem _ hx), hiL.2.2⟩ hiR
              cases hOL : res.outL with
              | nil => exact (hOL ▸ res.hokL).elim
              | cons _ outLΓ =>
                  have hokL := res.hokL; rw [hOL] at hokL
                  have hFr := hFresh; simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true'] at hFr
                  have hBodyEq := instWit_openQ_fresh (N := n + res.st'.m) (w0 := w0) (env := env)
                    (pos := true) (wBody := wBody) hFr.2 ((Bool.and_eq_true _ _).mp hSigEx).2
                  have hEqs := g1FreshEnvLine (N := n + res.st'.m) (w0 := w0) (env := env) hFresh
                    inLΓ outLΓ inR res.outR
                  have hLine : res.st'.HasLine res.idx (.imp (seqL (n + res.st'.m) env (.ex body :: Γ)
                      ((w0 :: wBody) :: inLΓ) ([] :: outLΓ)) (seqR (n + res.st'.m) env Δ inR res.outR)) := by
                    have h0 := res.hline; rw [hOL] at h0; dsimp only [seqL, seqR, env'] at h0 ⊢
                    simp only [instListL_cons, fregeConj, instL, hSigOp,
                      hSigEx, ↓reduceIte, hBodyEq, hEqs.1, hEqs.2] at h0 ⊢
                    exact h0
                  refine ⟨res.st', res.idx, [] :: outLΓ, res.outR, res.hmLe,
                    by have := res.hmBound; simp only [gStarSize]; omega,
                    by have := res.hlen; simp only [gStarSize, Nat.mul_add, Nat.add_mul]; omega,
                    witsOk_cons_nil (by simp only [outCountL, hSigEx, ↓reduceIte]) hokL.2.2,
                    res.hokR, hLine, res.hold⟩
  | @GStarProof.allR _ Γ Δ body q hFresh d => fun st env inL inR hΓ hΔ henv hiL hiR => by
      cases inR with
      | nil => exact hiR.elim
      | cons inAll inRΔ =>
          simp only [allSigOrPi_cons, Bool.and_eq_true] at hΔ
          have ⟨hPiAll, hNSigAll⟩ := isSigOrPi1_all body hΔ.1
          have hPiOp : IsPiQ 1 (openQ 0 (.fvar q) body) = true := isPiQ_openQ_all hPiAll rfl
          cases inAll with
          | nil =>
              have h := hiR.1; simp only [inCountR, hNSigAll, Bool.false_eq_true, ↓reduceIte,
                witCount, Bool.not_false, List.length_nil] at h; omega
          | cons w0 wBody =>
              let env' : Nat → WitVal := fun v => if v = q then w0 else env v
              have henv' : ∀ v, witLt (n + st.m) (env' v) := fun v => by
                dsimp only [env']; split; exact hiR.2.1 w0 List.mem_cons_self; exact henv v
              have hwBodyLen : wBody.length = inCountR (openQ 0 (.fvar q) body) := by
                have h := hiR.1; rw [inCountR_of_pi1 hPiOp, witCount_openQ (B := .fvar q) rfl]
                simp only [inCountR, hNSigAll, Bool.false_eq_true, ↓reduceIte, witCount,
                  Bool.not_false, List.length_cons] at h; omega
              have res := g1StarWitnessRec d st env' inL (wBody :: inRΔ) hΓ
                (allSigOrPi_cons_pi hPiOp hΔ.2) henv' hiL
                ⟨hwBodyLen, fun x hx => hiR.2.1 x (List.mem_cons_of_mem _ hx), hiR.2.2⟩
              cases hOR : res.outR with
              | nil => exact (hOR ▸ res.hokR).elim
              | cons _ outRΔ =>
                  have hokR := res.hokR; rw [hOR] at hokR
                  have hFr := hFresh; simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true'] at hFr
                  have hBodyEq := instWit_openQ_fresh (N := n + res.st'.m) (w0 := w0) (env := env)
                    (pos := false) (wBody := wBody) hFr.2 ((Bool.and_eq_true _ _).mp hPiAll).2
                  have hEqs := g1FreshEnvLine (N := n + res.st'.m) (w0 := w0) (env := env) hFresh
                    inL res.outL inRΔ outRΔ
                  have hLine : res.st'.HasLine res.idx (.imp (seqL (n + res.st'.m) env Γ inL res.outL)
                      (seqR (n + res.st'.m) env (.all body :: Δ) ((w0 :: wBody) :: inRΔ) ([] :: outRΔ))) := by
                    have h0 := res.hline; rw [hOR] at h0
                    dsimp only [seqL, seqR] at ⊢
                    simp only [instListR_cons, fregeDisj] at h0 ⊢
                    rw [instR_of_pi1 _ _ hPiOp, hBodyEq, hEqs.1, hEqs.2] at h0
                    simp only [instR, hNSigAll, Bool.false_eq_true, ↓reduceIte] at ⊢
                    exact h0
                  refine ⟨res.st', res.idx, res.outL, [] :: outRΔ, res.hmLe,
                    by have := res.hmBound; simp only [gStarSize]; omega,
                    by have := res.hlen; simp only [gStarSize, Nat.mul_add, Nat.add_mul]; omega,
                    res.hokL, witsOk_cons_nil (by simp only [outCountR, hNSigAll,
                      Bool.false_eq_true, ↓reduceIte]) hokR.2.2, hLine, res.hold⟩
  | @GStarProof.cut _ Γ Δ A hSig d₁ d₂ => fun st env inL inR hΓ hΔ henv hiL hiR => by
      have r1 := g1StarWitnessRec d₁ st env inL ([] :: inR) hΓ (allSigOrPi_cons_sig hSig hΔ)
        henv hiL (witsOk_cons_nil (by simp only [inCountR, hSig, ↓reduceIte]) hiR)
      have h1 : n + st.m ≤ n + r1.st'.m := by have := r1.hmLe; omega
      cases hOR1 : r1.outR with
      | nil => exact (hOR1 ▸ r1.hokR).elim
      | cons wA oR1 =>
          have hok1 := r1.hokR; rw [hOR1] at hok1
          have hwALen : wA.length = inCountL A := by
            simpa only [outCountR, inCountL, hSig, ↓reduceIte] using hok1.1
          have r2 := g1StarWitnessRec d₂ r1.st' env (wA :: inL) inR (allSigOrPi_cons_sig hSig hΓ) hΔ
            (fun v => witLt_mono h1 (henv v)) ⟨hwALen, hok1.2.1, WitsOk.mono h1 hiL⟩ (WitsOk.mono h1 hiR)
          exact g1Wit_cut henv hiL hiR r1 hOR1 hok1.2.1 hok1.2.2 r2
termination_by structural d

private def baseWitEnv (n : Nat) (v : Nat) : WitVal :=
  if v < n then some v else none

private theorem qToFregeEnv_baseWitEnv (n m : Nat) :
    ∀ φ : QForm, qToFregeEnv (n + m) (baseWitEnv n) φ = liftFormula m (qToFrege n φ)
  | .bot | .bvar _ | .ex _ | .all _ => rfl
  | .top => rfl
  | .fvar v => by
      dsimp only [qToFregeEnv, baseWitEnv, qToFrege]
      by_cases hv : v < n
      · have hv2 : v < n + m := by omega
        simp only [hv, hv2, ↓reduceIte, ↓reduceDIte, witToFrege, liftFormula]; rfl
      · simp only [hv, ↓reduceIte, ↓reduceDIte, witToFrege, liftFormula]
  | .neg φ => by
      simp only [qToFregeEnv, qToFrege, liftFormula, FregeFormula.neg, qToFregeEnv_baseWitEnv n m φ]
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      simp only [qToFregeEnv, qToFrege, fregeAnd, fregeOr, FregeFormula.neg, liftFormula,
        qToFregeEnv_baseWitEnv n m φ, qToFregeEnv_baseWitEnv n m ψ]

private theorem liftFormula_fregeConj {n m : Nat} :
    ∀ fs : List (FregeFormula n), liftFormula m (fregeConj fs) = fregeConj (fs.map (liftFormula m))
  | [] => rfl
  | f :: rest => by
      simp only [fregeConj, List.map_cons, fregeAnd, FregeFormula.neg, liftFormula,
        liftFormula_fregeConj rest]

private theorem liftFormula_fregeDisj {n m : Nat} :
    ∀ fs : List (FregeFormula n), liftFormula m (fregeDisj fs) = fregeDisj (fs.map (liftFormula m))
  | [] => rfl
  | f :: rest => by
      simp only [fregeDisj, List.map_cons, fregeOr, FregeFormula.neg, liftFormula,
        liftFormula_fregeDisj rest]

private theorem liftFormula_zero_self_q {n : Nat} : ∀ φ : FregeFormula n, liftFormula 0 φ = φ
  | .var _ => rfl
  | .falsum => rfl
  | .imp φ ψ => congrArg₂ FregeFormula.imp (liftFormula_zero_self_q φ) (liftFormula_zero_self_q ψ)

private theorem allSigOrPi_zero_map_frege_q {n : Nat} :
    ∀ fs : List (FregeFormula n), allSigOrPi 0 (fs.map fregeToQForm) = true
  | [] => rfl
  | f :: rest => by
      simp only [List.map_cons, allSigOrPi_cons, isSigOrPi_zero, isQFree_fregeToQForm,
        allSigOrPi_zero_map_frege_q rest, Bool.and_self]

private theorem gStarSize_pos_q {i : Nat} {Γ Δ : List QForm} (π : GStarProof i Γ Δ) :
    1 ≤ gStarSize π := by
  cases π <;> simp only [gStarSize, seqSize] <;> omega

private theorem baseWitEnv_ok (n : Nat) : ∀ v, witLt (n + (EFState.init n).m) (baseWitEnv n v) :=
  fun v => by
    dsimp only [EFState.init, baseWitEnv]; split
    · rename_i h; simp only [witLt]; omega
    · trivial

private theorem efOfG1Star_targetEq (n m : Nat) {Γ Δ : List QForm}
    (hΓ : allSigOrPi 0 Γ = true) (hΔ : allSigOrPi 0 Δ = true) (outL outR : List (List WitVal)) :
    FregeFormula.imp (fregeConj (instListL (n + m) (baseWitEnv n) Γ (dummyWits inCountL Γ) outL))
      (fregeDisj (instListR (n + m) (baseWitEnv n) Δ (dummyWits inCountR Δ) outR)) =
      liftFormula m (qToFrege n (seqToForm Γ Δ)) := by
  rw [instListL_of_allQFree _ _ _ _ _ hΓ, instListR_of_allQFree _ _ _ _ _ hΔ]
  dsimp only [seqToForm, qToFrege]
  rw [qToFrege_qConj, qToFrege_qDisj, liftFormula, liftFormula_fregeConj, liftFormula_fregeDisj,
    List.map_map, List.map_map]
  have hmap : ∀ fs : List QForm, fs.map (qToFregeEnv (n + m) (baseWitEnv n)) =
      fs.map (liftFormula m ∘ qToFrege n) := fun fs =>
    List.map_congr_left (fun A _ => qToFregeEnv_baseWitEnv n m A)
  rw [hmap Γ, hmap Δ]

/-- **Krajíček–Pudlák (1990) Reverse Simulation (`G_1^* ≤_p EF`, `[propext, Quot.sound]`):**
extracts a polynomial-size Extended Frege derivation `EFDeriv [] (qToFrege n (seqToForm Γ Δ))`
from any tree-like `G_1^*` proof `π : GStarProof 1 Γ Δ` of a quantifier-free sequent. -/
def efOfG1Star (n : Nat) {Γ Δ : List QForm} (hΓ : allSigOrPi 0 Γ = true)
    (hΔ : allSigOrPi 0 Δ = true) (π : GStarProof 1 Γ Δ) :
    EFDeriv ([] : List (FregeFormula n)) (qToFrege n (seqToForm Γ Δ)) :=
  let res := g1StarWitnessRec π (EFState.init n) (baseWitEnv n) (dummyWits inCountL Γ)
    (dummyWits inCountR Δ) (allSigOrPi_mono (Nat.zero_le 1) hΓ) (allSigOrPi_mono (Nat.zero_le 1) hΔ)
    (baseWitEnv_ok n) (witsOk_dummy _ _ _) (witsOk_dummy _ _ _)
  let target := liftFormula res.st'.m (qToFrege n (seqToForm Γ Δ))
  have hTargetEq : _ = target := efOfG1Star_targetEq n res.st'.m hΓ hΔ res.outL res.outR
  let rFin := emitBSMP1 res.st'.b csId (sub1 target) res.idx (hTargetEq ▸ res.hline)
  rFin.1.1.toDeriv res.st'.extLen res.st'.extValid (fun hnil => by
    have hl : rFin.1.1.lines.length = 0 := by rw [rFin.1.1.lines_length, hnil]; rfl
    have hgt := rFin.2.2.2.2.2; omega)
    (by rw [← rFin.2.2.2.2.1]; exact rFin.2.2.1)

/-- Linear `EF` size bound for `efOfG1Star`:
`(efOfG1Star n hΓ hΔ π).size ≤ (33 * g1SchemaMax + 1) * gStarSize π`. -/
theorem ef_p_simulates_g1Star (n : Nat) {Γ Δ : List QForm} (hΓ : allSigOrPi 0 Γ = true)
    (hΔ : allSigOrPi 0 Δ = true) (π : GStarProof 1 Γ Δ) :
    (efOfG1Star n hΓ hΔ π).size ≤ (33 * g1SchemaMax + 1) * gStarSize π := by
  set res := g1StarWitnessRec π (EFState.init n) (baseWitEnv n) (dummyWits inCountL Γ)
    (dummyWits inCountR Δ) (allSigOrPi_mono (Nat.zero_le 1) hΓ) (allSigOrPi_mono (Nat.zero_le 1) hΔ)
    (baseWitEnv_ok n) (witsOk_dummy _ _ _) (witsOk_dummy _ _ _)
  let target := liftFormula res.st'.m (qToFrege n (seqToForm Γ Δ))
  have hTargetEq : _ = target := efOfG1Star_targetEq n res.st'.m hΓ hΔ res.outL res.outR
  set rFin := emitBSMP1 res.st'.b csId (sub1 target) res.idx (hTargetEq ▸ res.hline)
  have h01 := g0_le_g1SchemaMax; have hr := rFin.2.1
  have hm := res.hmBound; have hl := res.hlen; have hpos : 1 ≤ gStarSize π := gStarSize_pos_q π
  dsimp only [EFState.init, EFBuilder.empty] at hm hl
  have hsz : (efOfG1Star n hΓ hΔ π).size = res.st'.m + rFin.1.1.lines.length := by
    dsimp only [efOfG1Star, EFDeriv.size, EFBuilder.toDeriv, res, rFin]
    rw [← rFin.1.1.lines_length]
  rw [hsz]
  have hmul : g1SchemaMax ≤ g1SchemaMax * gStarSize π := Nat.le_mul_of_pos_right _ hpos
  simp only [List.length_nil, Nat.zero_add, Nat.add_mul, Nat.one_mul] at hm hl ⊢
  have hcomm : 32 * gStarSize π * g1SchemaMax = 32 * g1SchemaMax * gStarSize π := Nat.mul_right_comm ..
  have h33 : 32 * g1SchemaMax * gStarSize π + g1SchemaMax * gStarSize π = 33 * g1SchemaMax * gStarSize π := by
    have h1 : 32 * g1SchemaMax + g1SchemaMax = 33 * g1SchemaMax := by omega
    rw [← Nat.add_mul, h1]
  omega

private def efProofOfG1Star_dConj {n : Nat} (cnf : CNF n) :=
  let hConj := emitClauseConj cnf cnf (fun _ h => h) (EFBuilder.empty (cnf.map clauseToFrege) [])
  (hConj, emitBSMP1 hConj.1.1 csId (sub1 (fregeConj (cnf.map clauseToFrege))) hConj.1.2 hConj.2.2)

/-- Compile any tree-like `G_1^*` refutation of a CNF into an Extended Frege refutation `EFProof cnf`. -/
def efProofOfG1StarRefutation {n : Nat} {cnf : CNF n}
    (π : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []) : EFProof cnf :=
  have hΓ : allSigOrPi 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) = true := by
    have h := allSigOrPi_zero_map_frege_q (cnf.map clauseToFrege); rwa [List.map_map] at h
  let d0w := efDeriv_weaken (hyps₁ := []) (hyps₂ := cnf.map clauseToFrege)
    (fun _ h => False.elim (List.not_mem_nil h)) (qToFrege_cnf_goal cnf ▸ efOfG1Star n hΓ rfl π)
  let rFin := (efProofOfG1Star_dConj cnf).2
  let dConj : EFDeriv (cnf.map clauseToFrege) (fregeConj (cnf.map clauseToFrege)) :=
    rFin.1.1.toDeriv rfl rfl (fun hnil => by
      have hl : rFin.1.1.lines.length = 0 := by rw [rFin.1.1.lines_length, hnil]; rfl
      have hgt := rFin.2.2.2.2.2; omega)
      (by rw [← rFin.2.2.2.2.1, liftFormula_zero_self_q]; exact rFin.2.2.1)
  efDeriv_mp dConj d0w

/-- Linear `EFProof` size bound for `efProofOfG1StarRefutation`. -/
theorem efProof_p_simulates_g1Star {n : Nat} {cnf : CNF n}
    (π : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []) :
    (efProofOfG1StarRefutation π).size ≤
      (33 * g1SchemaMax + 1) * gStarSize π + (cnf.length + 2) * g0SchemaMax + 1 := by
  dsimp only [efProofOfG1StarRefutation, EFProof.size]; rw [efDeriv_mp_size]
  have hΓ : allSigOrPi 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) = true := by
    have h := allSigOrPi_zero_map_frege_q (cnf.map clauseToFrege); rwa [List.map_map] at h
  have hcast : ∀ {A B : FregeFormula n} (h : A = B) (d : EFDeriv [] A), (h ▸ d).size = d.size := by
    intro _ _ h _; cases h; rfl
  have hdw : (efDeriv_weaken (hyps₁ := []) (hyps₂ := cnf.map clauseToFrege)
      (fun _ h => False.elim (List.not_mem_nil h)) (qToFrege_cnf_goal cnf ▸ efOfG1Star n hΓ rfl π)).size =
      (efOfG1Star n hΓ rfl π).size := by
    dsimp only [efDeriv_weaken, EFDeriv.size]; exact hcast (qToFrege_cnf_goal cnf) (efOfG1Star n hΓ rfl π)
  rw [hdw]
  have h1 := ef_p_simulates_g1Star n hΓ rfl π; dsimp only [EFDeriv.size] at h1
  let c := efProofOfG1Star_dConj cnf
  have hC : c.1.1.1.lines.length ≤ (cnf.length + 1) * g0SchemaMax := by
    simpa only [c, efProofOfG1Star_dConj, EFBuilder.empty, List.length_nil, Nat.zero_add] using c.1.2.1
  have hr := c.2.2.1; have hll := c.2.1.1.lines_length
  dsimp only [EFDeriv.size, EFBuilder.toDeriv, c, efProofOfG1Star_dConj] at hr hll hC ⊢
  rw [Nat.zero_add, ← hll]
  simp only [Nat.add_mul, Nat.one_mul] at hC h1 ⊢; omega

/-- **Theorem 2 (`g1Star_p_equiv_ef`, Krajíček–Pudlák 1990):**
Tree-like `G_1^*` (`GStarProof 1`) is constructively polynomially equivalent (`≡_p`) to Extended Frege
(both arbitrary `EFDeriv` derivations and CNF refutations `EFProof`). -/
theorem g1Star_p_equiv_ef :
    (∀ {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n} (d : EFDeriv hyps goal),
      ∃ p : GStarProof 1 (hyps.map fregeToQForm) [fregeToQForm goal],
        gStarStepCount p ≤ 14 * d.size + 1) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : EFProof cnf),
      ∃ p : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [],
        gStarStepCount p ≤ 14 * π.size + 3) ∧
    (∀ (n : Nat) {Γ Δ : List QForm}, allSigOrPi 0 Γ = true → allSigOrPi 0 Δ = true →
      ∀ (π : GStarProof 1 Γ Δ),
      ∃ d : EFDeriv ([] : List (FregeFormula n)) (qToFrege n (seqToForm Γ Δ)),
        d.size ≤ (33 * g1SchemaMax + 1) * gStarSize π) ∧
    (∀ {n : Nat} {cnf : CNF n}
      (π : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []),
      ∃ p : EFProof cnf,
        p.size ≤ (33 * g1SchemaMax + 1) * gStarSize π + (cnf.length + 2) * g0SchemaMax + 1) :=
  ⟨fun d => ⟨g1StarOfEF d, g1Star_p_simulates_ef d⟩,
   fun π => ⟨g1StarOfEFProof π, g1Star_p_simulates_efProof π⟩,
   fun n _ _ hΓ hΔ π => ⟨efOfG1Star n hΓ hΔ π, ef_p_simulates_g1Star n hΓ hΔ π⟩,
   fun π => ⟨efProofOfG1StarRefutation π, efProof_p_simulates_g1Star π⟩⟩

/-! ## Section 5: Propositional Bit-Vector Arithmetic and Bounded Arithmetic ↔ `G_i` Translations -/

/-! ### Section 5a: Propositional Bit-Vector Arithmetic (`BitVecQ`) & `Σ₁ᵇ → Σ^q_1` Translation -/

/-- An `n`-bit LSB-first propositional bit-vector encoded as `Fin n → QForm`. -/
abbrev BitVecQ (n : Nat) := Fin n → QForm

/-- Every coordinate of `v : BitVecQ n` is quantifier-free (`IsQFree`). -/
def BitVecQFree {n : Nat} (v : BitVecQ n) : Prop :=
  ∀ i : Fin n, IsQFree (v i) = true

/-- LSB-first numeric evaluation of `v : BitVecQ n` under Boolean assignment `ρ`. -/
def bvEval (ρ : Nat → Bool) : ∀ {n : Nat}, BitVecQ n → Nat
  | 0, _ => 0
  | _ + 1, v => (if qEval ρ (v 0) then 1 else 0) + 2 * bvEval ρ (fun i => v i.succ)

/-- Every `n`-bit vector evaluates strictly below `2 ^ n`. -/
theorem bvEval_lt_two_pow (ρ : Nat → Bool) :
    ∀ {n : Nat} (v : BitVecQ n), bvEval ρ v < 2 ^ n
  | 0, _ => by simp only [bvEval, Nat.pow_zero]; omega
  | k + 1, v => by
      have ih := bvEval_lt_two_pow ρ (fun i : Fin k => v i.succ)
      simp only [bvEval, Nat.pow_succ]
      cases qEval ρ (v 0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Constant zero `n`-bit vector (`0`). -/
def bvZero (n : Nat) : BitVecQ n := fun _ => .bot

/-- `bvZero n` is quantifier-free. -/
theorem bitVecQFree_bvZero (n : Nat) : BitVecQFree (bvZero n) := fun _ => rfl

/-- `bvZero n` evaluates to `0`. -/
theorem bvEval_bvZero (ρ : Nat → Bool) : ∀ n : Nat, bvEval ρ (bvZero n) = 0
  | 0 => rfl
  | k + 1 => by
      have ih := bvEval_bvZero ρ k
      change (if qEval ρ .bot then 1 else 0) + 2 * bvEval ρ (bvZero k) = 0
      simp only [qEval, evalQ, Bool.false_eq_true, ↓reduceIte, ih]

/-- Binary shift-right (`⌊v / 2⌋`) on an `n`-bit vector, padding the MSB with `⊥`. -/
def bvHalf {n : Nat} (v : BitVecQ n) : BitVecQ n :=
  fun i => if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else .bot

/-- `bvHalf` preserves quantifier-freeness. -/
theorem bitVecQFree_bvHalf {n : Nat} {v : BitVecQ n} (hv : BitVecQFree v) :
    BitVecQFree (bvHalf v) := fun i => by
  dsimp only [bvHalf]; split
  · exact hv _
  · rfl

private theorem bvEval_half_aux (ρ : Nat → Bool) :
    ∀ {n : Nat} (v : BitVecQ n),
      bvEval ρ (fun i : Fin (n + 1) => if h : i.val < n then v ⟨i.val, h⟩ else .bot) =
      bvEval ρ v
  | 0, _ => rfl
  | k + 1, v => by
      have ih := bvEval_half_aux ρ (fun j : Fin k => v j.succ)
      have hstep : (fun i : Fin (k + 1) =>
            if h : i.succ.val < k + 1 then v ⟨i.succ.val, h⟩ else QForm.bot) =
          (fun i : Fin (k + 1) =>
            if h : i.val < k then (fun j : Fin k => v j.succ) ⟨i.val, h⟩ else QForm.bot) := by
        funext i; by_cases hi : i.val < k <;> simp only [hi, Fin.val_succ, Nat.succ_lt_succ_iff, ↓reduceDIte]; rfl
      conv_lhs => rw [bvEval]
      conv_rhs => rw [bvEval]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte, hstep, ih]; rfl

/-- Semantic soundness of `bvHalf`: `bvEval ρ (bvHalf v) = bvEval ρ v / 2`. -/
theorem bvEval_bvHalf (ρ : Nat → Bool) :
    ∀ {n : Nat} (v : BitVecQ n), bvEval ρ (bvHalf v) = bvEval ρ v / 2
  | 0, _ => by simp only [bvEval]
  | k + 1, v => by
      have hEq : bvHalf v =
          (fun i : Fin (k + 1) =>
            if h : i.val < k then (fun j : Fin k => v j.succ) ⟨i.val, h⟩ else .bot) := by
        funext i; dsimp only [bvHalf]
        by_cases hi : i.val < k
        · have hi' : i.val + 1 < k + 1 := Nat.succ_lt_succ hi
          simp only [hi, hi', ↓reduceDIte]; rfl
        · have hi' : ¬(i.val + 1 < k + 1) := by omega
          simp only [hi, hi', ↓reduceDIte]
      rw [hEq, bvEval_half_aux ρ (fun j : Fin k => v j.succ)]
      simp only [bvEval]; cases qEval ρ (v 0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Propositional XOR `A ⊕ B` in `QForm`. -/
def qXor (A B : QForm) : QForm := .or (.and A (.neg B)) (.and (.neg A) B)

/-- Quantifier-free bit-vector equality `u = v` for `u v : BitVecQ n`. -/
def bvEq : ∀ {n : Nat}, BitVecQ n → BitVecQ n → QForm
  | 0, _, _ => .top
  | _ + 1, u, v => .and (qIff (u 0) (v 0)) (bvEq (fun i => u i.succ) (fun i => v i.succ))

/-- `bvEq u v` is quantifier-free whenever `u` and `v` are quantifier-free. -/
theorem isQFree_bvEq : ∀ {n : Nat} {u v : BitVecQ n},
    BitVecQFree u → BitVecQFree v → IsQFree (bvEq u v) = true
  | 0, _, _, _, _ => rfl
  | _ + 1, u, v, hu, hv => by
      have h0u := hu 0; have h0v := hv 0
      have ih := isQFree_bvEq (fun i => hu i.succ) (fun i => hv i.succ)
      simp only [IsQFree, Bool.and_eq_true] at h0u h0v ih
      simp only [IsQFree, bvEq, qIff, noQuant, lcQ,
        h0u.1, h0u.2, h0v.1, h0v.2, ih.1, ih.2, Bool.and_self]

private theorem bvEq_step_bool (b1 b2 : Bool) (x y : Nat) :
    ((!b1 || b2) && (!b2 || b1) && decide (x = y)) =
      decide ((if b1 = true then 1 else 0) + 2 * x = (if b2 = true then 1 else 0) + 2 * y) := by
  cases b1 <;> cases b2 <;> by_cases h : x = y <;>
    simp only [h, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_true, decide_false] <;>
    first | rfl | (symm; exact decide_eq_false (by omega))

/-- Semantic soundness of `bvEq`: `qEval ρ (bvEq u v) = decide (bvEval ρ u = bvEval ρ v)`. -/
theorem qEval_bvEq (ρ : Nat → Bool) :
    ∀ {n : Nat} (u v : BitVecQ n), qEval ρ (bvEq u v) = decide (bvEval ρ u = bvEval ρ v)
  | 0, _, _ => rfl
  | k + 1, u, v => by
      have ih := qEval_bvEq ρ (fun i : Fin k => u i.succ) (fun i : Fin k => v i.succ)
      simp only [bvEq, qIff, qEval, evalQ, bvEval] at ih ⊢
      rw [ih]; exact bvEq_step_bool (evalQ [] ρ (u 0)) (evalQ [] ρ (v 0)) _ _

/-- Ripple-carry `n`-bit adder returning `(sum, carryOut)`. -/
def bvAddCarry : ∀ {n : Nat}, QForm → BitVecQ n → BitVecQ n → BitVecQ n × QForm
  | 0, c, _, _ => (Fin.elim0, c)
  | _ + 1, c, u, v =>
      let s0 := qXor c (qXor (u 0) (v 0))
      let c1 := .or (.and (u 0) (v 0)) (.and c (.or (u 0) (v 0)))
      let rest := bvAddCarry c1 (fun i => u i.succ) (fun i => v i.succ)
      (Fin.cases s0 rest.1, rest.2)

/-- Modulo-`2^n` ripple-carry addition `u + v` on `BitVecQ n`. -/
def bvAdd {n : Nat} (u v : BitVecQ n) : BitVecQ n := (bvAddCarry .bot u v).1

/-- `bvAddCarry` preserves quantifier-freeness on both sum bits and carry-out. -/
theorem isQFree_bvAddCarry : ∀ {n : Nat} {c : QForm} {u v : BitVecQ n},
    IsQFree c = true → BitVecQFree u → BitVecQFree v →
    BitVecQFree (bvAddCarry c u v).1 ∧ IsQFree (bvAddCarry c u v).2 = true
  | 0, _, _, _, hc, _, _ => ⟨fun i => i.elim0, hc⟩
  | _ + 1, c, u, v, hc, hu, hv => by
      have h0u := hu 0; have h0v := hv 0
      simp only [IsQFree, Bool.and_eq_true] at hc h0u h0v
      have hc1 : IsQFree (.or (.and (u 0) (v 0)) (.and c (.or (u 0) (v 0)))) = true := by
        simp only [IsQFree, noQuant, lcQ, hc.1, hc.2, h0u.1, h0u.2, h0v.1, h0v.2, Bool.and_self]
      have hs0 : IsQFree (qXor c (qXor (u 0) (v 0))) = true := by
        simp only [IsQFree, qXor, noQuant, lcQ, hc.1, hc.2, h0u.1, h0u.2, h0v.1, h0v.2, Bool.and_self]
      have ih := isQFree_bvAddCarry hc1 (fun i => hu i.succ) (fun i => hv i.succ)
      refine ⟨fun i => ?_, ih.2⟩
      cases i using Fin.cases with
      | zero => exact hs0
      | succ j => exact ih.1 j

private theorem bvAdd_bit_bool (bc bu bv : Bool) :
    (if (bc && !((bu && !bv) || (!bu && bv))) || (!bc && ((bu && !bv) || (!bu && bv))) then 1 else 0) +
      2 * (if (bu && bv) || (bc && (bu || bv)) then 1 else 0) =
      (if bu then 1 else 0) + (if bv then 1 else 0) + (if bc then 1 else 0) := by
  cases bc <;> cases bu <;> cases bv <;> rfl

/-- Semantic soundness of ripple-carry addition (`sum + 2^n · carryOut = u + v + carryIn`). -/
theorem qEval_bvAddCarry (ρ : Nat → Bool) :
    ∀ {n : Nat} (c : QForm) (u v : BitVecQ n),
      bvEval ρ (bvAddCarry c u v).1 + 2 ^ n * (if qEval ρ (bvAddCarry c u v).2 then 1 else 0) =
      bvEval ρ u + bvEval ρ v + (if qEval ρ c then 1 else 0)
  | 0, c, _, _ => by simp only [bvAddCarry, bvEval, Nat.pow_zero, Nat.one_mul, Nat.zero_add]; rfl
  | k + 1, c, u, v => by
      let c1 := QForm.or (.and (u 0) (v 0)) (.and c (.or (u 0) (v 0)))
      have ih := qEval_bvAddCarry ρ c1 (fun i : Fin k => u i.succ) (fun i : Fin k => v i.succ)
      have hbit : (if qEval ρ (qXor c (qXor (u 0) (v 0))) = true then 1 else 0) +
          2 * (if qEval ρ c1 = true then 1 else 0) =
          (if qEval ρ (u 0) = true then 1 else 0) + (if qEval ρ (v 0) = true then 1 else 0) +
          (if qEval ρ c = true then 1 else 0) :=
        bvAdd_bit_bool (qEval ρ c) (qEval ρ (u 0)) (qEval ρ (v 0))
      have hEta : (fun i : Fin k => (bvAddCarry c1 (fun j => u j.succ) (fun j => v j.succ)).1 i) =
          (bvAddCarry c1 (fun j => u j.succ) (fun j => v j.succ)).1 := rfl
      simp only [bvAddCarry, bvEval, Fin.cases_zero, Fin.cases_succ, Nat.pow_succ]
      rw [hEta, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      change (if qEval ρ (qXor c (qXor (u 0) (v 0))) = true then 1 else 0) +
        2 * bvEval ρ (bvAddCarry c1 (fun j => u j.succ) (fun j => v j.succ)).1 +
        2 * (2 ^ k * if qEval ρ (bvAddCarry c1 (fun j => u j.succ) (fun j => v j.succ)).2 = true
          then 1 else 0) = _
      omega

/-- Modulo-`2^n` semantic soundness of `bvAdd`. -/
theorem qEval_bvAdd (ρ : Nat → Bool) {n : Nat} (u v : BitVecQ n) :
    bvEval ρ (bvAdd u v) = (bvEval ρ u + bvEval ρ v) % 2 ^ n := by
  have h := qEval_bvAddCarry ρ .bot u v
  have hbot : qEval ρ .bot = false := rfl
  rw [hbot] at h; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
  have hlt := bvEval_lt_two_pow ρ (bvAdd u v)
  dsimp only [bvAdd] at hlt ⊢
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Explicit tree-like `G_0^*` derivation of reflexivity `⊢ bvEq u u`. -/
def bvEq_refl_g0Star : ∀ {n : Nat} (u : BitVecQ n), GStarProof 0 [] [bvEq u u]
  | 0, _ => .topR List.mem_cons_self
  | _ + 1, u =>
      have hId : GStarProof 0 [] [.imp (u 0) (u 0)] :=
        .impR (u 0) (u 0) (.ax (u 0) List.mem_cons_self List.mem_cons_self)
      .andR (qIff (u 0) (u 0)) (bvEq (fun i => u i.succ) (fun i => u i.succ))
        (.andR (.imp (u 0) (u 0)) (.imp (u 0) (u 0)) hId hId)
        (bvEq_refl_g0Star (fun i => u i.succ))

/-- Wrap a quantifier-free predicate `R` with `m` existential bit quantifiers (`∃ y < 2^m, R`). -/
def translateSigma1bToQ : Nat → QForm → QForm
  | 0, R => R
  | m + 1, R => .ex (translateSigma1bToQ m R)

private theorem hasRank1_of_noQuant :
    ∀ (R : QForm), noQuant R = true → hasSigmaRank 1 R = true ∧ hasPiRank 1 R = true
  | .bot, _ | .top, _ | .fvar _, _ | .bvar _, _ => ⟨rfl, rfl⟩
  | .neg φ, h =>
      let ⟨hs, hp⟩ := hasRank1_of_noQuant φ h; ⟨hp, hs⟩
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [noQuant, Bool.and_eq_true] at h
      have ⟨hs1, hp1⟩ := hasRank1_of_noQuant φ h.1
      have ⟨hs2, hp2⟩ := hasRank1_of_noQuant ψ h.2
      exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨hs1, hs2⟩, Bool.and_eq_true _ _ |>.mpr ⟨hp1, hp2⟩⟩
  | .imp φ ψ, h => by
      simp only [noQuant, Bool.and_eq_true] at h
      have ⟨hs1, hp1⟩ := hasRank1_of_noQuant φ h.1
      have ⟨hs2, hp2⟩ := hasRank1_of_noQuant ψ h.2
      exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨hp1, hs2⟩, Bool.and_eq_true _ _ |>.mpr ⟨hs1, hp2⟩⟩
  | .ex _, h | .all _, h => Bool.noConfusion h

/-- `translateSigma1bToQ m R` lies in Krajíček–Pudlák `Σ^q_1` whenever `R` is quantifier-free
with at most `m` bound bit variables (`lcQ m R = true`). -/
theorem isSigmaQ1_translateSigma1bToQ :
    ∀ (m : Nat) (R : QForm), noQuant R = true → lcQ m R = true →
      IsSigmaQ 1 (translateSigma1bToQ m R) = true := by
  have hAux : ∀ (m k : Nat) (R : QForm), noQuant R = true → lcQ (m + k) R = true →
      hasSigmaRank 1 (translateSigma1bToQ m R) = true ∧ lcQ k (translateSigma1bToQ m R) = true := by
    intro m; induction m with
    | zero =>
        intro k R hnq hlc
        simp only [Nat.zero_add] at hlc
        exact ⟨(hasRank1_of_noQuant R hnq).1, hlc⟩
    | succ m ih =>
        intro k R hnq hlc
        have hlc' : lcQ (m + (k + 1)) R = true := by
          have heq : m + (k + 1) = m + 1 + k := by omega
          rwa [heq]
        exact ih (k + 1) R hnq hlc'
  intro m R hnq hlc
  have ⟨hs, hl⟩ := hAux m 0 R hnq (by simpa only [Nat.add_zero] using hlc)
  simp only [IsSigmaQ, hs, hl, Bool.and_self]

/-- Semantic equivalence of `translateSigma1bToQ m R` with bounded existential quantification
over `m`-bit witnesses (`∃ bs, bs.length = m ∧ evalQ (bs ++ β) ρ R = true`). -/
theorem evalQ_translateSigma1bToQ_iff (ρ : Nat → Bool) :
    ∀ (m : Nat) (R : QForm) (β : List Bool),
      evalQ β ρ (translateSigma1bToQ m R) = true ↔
      ∃ bs : List Bool, bs.length = m ∧ evalQ (bs ++ β) ρ R = true
  | 0, R, β => ⟨fun h => ⟨[], rfl, h⟩, fun ⟨bs, hlen, h⟩ => by
      cases bs with
      | nil => exact h
      | cons _ _ => simp only [List.length_cons] at hlen; omega⟩
  | k + 1, R, β => by
      simp only [translateSigma1bToQ, evalQ, Bool.or_eq_true, evalQ_translateSigma1bToQ_iff]
      refine ⟨fun | .inl ⟨bs, hl, h⟩ => ⟨bs ++ [false], by simp [hl], by simpa using h⟩
                  | .inr ⟨bs, hl, h⟩ => ⟨bs ++ [true], by simp [hl], by simpa using h⟩,
              fun ⟨bs, hl, h⟩ => by
        have hne : bs ≠ [] := by intro e; subst e; simp at hl
        have hdl : bs.dropLast.length = k := by have := List.length_dropLast (xs := bs); omega
        rw [← List.dropLast_append_getLast hne, List.append_assoc, List.singleton_append] at h
        cases hb : bs.getLast hne <;> rw [hb] at h
        · exact Or.inl ⟨bs.dropLast, hdl, h⟩
        · exact Or.inr ⟨bs.dropLast, hdl, h⟩⟩

/-! ### Section 5b: `S¹₂` / `Σ^q_1-PIND` → `G_1^* ≡_p EF` -/

/-- Chain `m` `Σ^q_i`-cuts along `Φ 0, Φ 1, ..., Φ m` in tree-like `G_i^*` with linear size. -/
def gStarCutChain {i : Nat} {Γ Δ : List QForm} (Φ : Nat → QForm) (m : Nat)
    (hSig : ∀ k ≤ m, IsSigmaQ i (Φ k) = true)
    (dBase : GStarProof i Γ (Φ 0 :: Δ))
    (dStep : ∀ k < m, GStarProof i (Φ k :: Γ) (Φ (k + 1) :: Δ)) :
    GStarProof i Γ (Φ m :: Δ) :=
  match m with
  | 0 => dBase
  | k + 1 =>
      let prev := gStarCutChain Φ k (fun j hj => hSig j (by omega)) dBase
        (fun j hj => dStep j (by omega))
      .cut (Φ k) (hSig k (by omega))
        (.exchangeR (Δ₁ := []) (Δ₂ := Δ) (Φ (k + 1)) (Φ k) (.weakenR (Φ (k + 1)) prev))
        (dStep k (Nat.lt_succ_self k))

/-- Linear `gStarSize` bound for `gStarCutChain` under uniform step size bound `B`. -/
theorem gStarCutChain_size {i : Nat} {Γ Δ : List QForm} (Φ : Nat → QForm) (m B M : Nat)
    (hSig : ∀ k ≤ m, IsSigmaQ i (Φ k) = true)
    (hSz : ∀ k ≤ m, qSize (Φ k) ≤ M)
    (dBase : GStarProof i Γ (Φ 0 :: Δ))
    (dStep : ∀ k < m, GStarProof i (Φ k :: Γ) (Φ (k + 1) :: Δ))
    (hStepB : ∀ k (hk : k < m), gStarSize (dStep k hk) ≤ B) :
    gStarSize (gStarCutChain Φ m hSig dBase dStep) ≤
      gStarSize dBase + m * (B + 3 * seqSize Γ Δ + 5 * M) := by
  induction m with
  | zero => simp only [gStarCutChain, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ k ih =>
      have hih := ih (fun j hj => hSig j (by omega)) (fun j hj => hSz j (by omega))
        (fun j hj => dStep j (by omega)) (fun j hj => hStepB j (by omega))
      have hsk := hStepB k (Nat.lt_succ_self k)
      have hMk := hSz k (by omega); have hMk1 := hSz (k + 1) (by omega)
      simp only [gStarCutChain, gStarSize, seqSize, qListSize, List.nil_append] at hih ⊢
      simp only [Nat.add_mul, Nat.one_mul] at hih ⊢; omega

/-- **Constructive `Σ^q_1-PIND` in Tree-Like `G_1^*` (`g1Star_sigma1q_pind`, `[propext, Quot.sound]`):**
From base `Γ ⊢ Φ(0), Δ` and halving step `Φ(⌊x/2⌋), Γ ⊢ Φ(x), Δ` (size `≤ B`), builds a
tree-like `G_1^*` proof of `Γ ⊢ Φ(u), Δ` for any `u < 2^n` with linear size `O(n · (B + |Γ,Δ| + M))`. -/
def g1Star_sigma1q_pind {Γ Δ : List QForm} (Φ : Nat → QForm) (n u : Nat)
    (hu : u < 2 ^ n) (hSig : ∀ x, IsSigmaQ 1 (Φ x) = true)
    (dBase : GStarProof 1 Γ (Φ 0 :: Δ))
    (dStep : ∀ x, GStarProof 1 (Φ (x / 2) :: Γ) (Φ x :: Δ)) :
    { p : GStarProof 1 Γ (Φ u :: Δ) //
      ∀ B M : Nat, (∀ x ≤ u, qSize (Φ x) ≤ M) → (∀ x ≤ u, gStarSize (dStep x) ≤ B) →
        gStarSize p ≤ gStarSize dBase + n * (B + 3 * seqSize Γ Δ + 5 * M) } := by
  let Ψ : Nat → QForm := fun k => Φ (u / 2 ^ (n - k))
  have hΨ0 : Ψ 0 = Φ 0 := by simp only [Ψ, Nat.sub_zero, Nat.div_eq_of_lt hu]
  have hΨn : Ψ n = Φ u := by simp only [Ψ, Nat.sub_self, Nat.pow_zero, Nat.div_one]
  let hStepΨ : ∀ k < n, GStarProof 1 (Ψ k :: Γ) (Ψ (k + 1) :: Δ) := fun k hk =>
    show GStarProof 1 (Φ (u / 2 ^ (n - k)) :: Γ) (Φ (u / 2 ^ (n - (k + 1))) :: Δ) from
      (congrArg Φ (by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega :
        u / 2 ^ (n - (k + 1)) / 2 = u / 2 ^ (n - k))) ▸ dStep (u / 2 ^ (n - (k + 1)))
  let raw := gStarCutChain Ψ n (fun k _ => hSig _) (hΨ0 ▸ dBase) hStepΨ
  refine ⟨hΨn ▸ raw, fun B M hM hB => ?_⟩
  have hcast : ∀ {A C : QForm} (heq : A = C) (d : GStarProof 1 Γ (A :: Δ)),
      gStarSize (heq ▸ d) = gStarSize d := fun heq _ => by cases heq; rfl
  have hcastL : ∀ {A C R : QForm} (heq : A = C) (d : GStarProof 1 (A :: Γ) (R :: Δ)),
      gStarSize (heq ▸ d) = gStarSize d := fun heq _ => by cases heq; rfl
  rw [hcast hΨn raw]
  have hSz := gStarCutChain_size Ψ n B M (fun k _ => hSig _)
    (fun k _ => hM _ (Nat.div_le_self u _)) (hΨ0 ▸ dBase) hStepΨ (fun k hk => by
      dsimp only [hStepΨ, Ψ]; rw [hcastL]; exact hB _ (Nat.div_le_self u _))
  rwa [hcast hΨ0.symm dBase] at hSz

/-- **Constructive `Σ^q_1-PIND` in Extended Frege (`ef_sigma1q_pind`):**
For quantifier-free end-sequent `Γ ⊢ Φ(u), Δ`, compiles the `G_1^*` `PIND` proof into an
explicit polynomial-size `EFDeriv` via `efOfG1Star` and `ef_p_simulates_g1Star`. -/
theorem ef_sigma1q_pind (m : Nat) {Γ Δ : List QForm} (Φ : Nat → QForm) (n u B M : Nat)
    (hu : u < 2 ^ n) (hSig : ∀ x, IsSigmaQ 1 (Φ x) = true)
    (hΓ : allSigOrPi 0 Γ = true) (hΔ : allSigOrPi 0 Δ = true) (hΦu : IsQFree (Φ u) = true)
    (dBase : GStarProof 1 Γ (Φ 0 :: Δ))
    (dStep : ∀ x, GStarProof 1 (Φ (x / 2) :: Γ) (Φ x :: Δ))
    (hM : ∀ x ≤ u, qSize (Φ x) ≤ M) (hB : ∀ x ≤ u, gStarSize (dStep x) ≤ B) :
    ∃ d : EFDeriv ([] : List (FregeFormula m)) (qToFrege m (seqToForm Γ (Φ u :: Δ))),
      d.size ≤ (33 * g1SchemaMax + 1) * (gStarSize dBase + n * (B + 3 * seqSize Γ Δ + 5 * M)) := by
  have p := g1Star_sigma1q_pind Φ n u hu hSig dBase dStep
  have hΔ' : allSigOrPi 0 (Φ u :: Δ) = true := by
    simp only [allSigOrPi_cons, isSigOrPi, isSigmaQ_zero, hΦu, Bool.true_or, hΔ, Bool.and_self]
  refine ⟨efOfG1Star m hΓ hΔ' p.1, ?_⟩
  exact Nat.le_trans (ef_p_simulates_g1Star m hΓ hΔ' p.1)
    (Nat.mul_le_mul_left _ (p.2 B M hM hB))

/-- **`S¹₂` → `G_1^* ≡_p EF` Unified Translation & Witnessing Theorem (`s12_translates_to_g1Star_and_ef`):**
Unites Buss `S¹₂` / `IS¹₂` `PV₁` term witnessing (`PNP.BussS12Witnessing`) with polynomial-size
tree-like `G_1^*` and Extended Frege compilation of `Σ^q_1-PIND` families. -/
theorem s12_translates_to_g1Star_and_ef :
    (∀ {ctx : Nat} {t : PNP.PV1BoundedArithmetic.PV1Term false ctx}
      {φ : PNP.BussS12Witnessing.BussForm (ctx + 1)},
      PNP.BussS12Witnessing.IsSigma1b φ = true →
      PNP.BussS12Witnessing.S12Proof [] [.exB t φ] →
      ∃ f : PNP.PV1BoundedArithmetic.PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
        PNP.BussS12Witnessing.evalTermPure ρ f ≤ PNP.BussS12Witnessing.evalTermPure ρ t ∧
        PNP.BussS12Witnessing.Sat (PNP.PV1BoundedArithmetic.consEnv
          (PNP.BussS12Witnessing.evalTermPure ρ f) ρ) φ) ∧
    (∀ (m : Nat) {Γ Δ : List QForm} (Φ : Nat → QForm) (n u B M : Nat),
      u < 2 ^ n → (∀ x, IsSigmaQ 1 (Φ x) = true) →
      allSigOrPi 0 Γ = true → allSigOrPi 0 Δ = true → IsQFree (Φ u) = true →
      ∀ (dBase : GStarProof 1 Γ (Φ 0 :: Δ))
        (dStep : ∀ x, GStarProof 1 (Φ (x / 2) :: Γ) (Φ x :: Δ)),
        (∀ x ≤ u, qSize (Φ x) ≤ M) → (∀ x ≤ u, gStarSize (dStep x) ≤ B) →
        ∃ (p : GStarProof 1 Γ (Φ u :: Δ))
          (d : EFDeriv ([] : List (FregeFormula m)) (qToFrege m (seqToForm Γ (Φ u :: Δ)))),
          gStarSize p ≤ gStarSize dBase + n * (B + 3 * seqSize Γ Δ + 5 * M) ∧
          d.size ≤ (33 * g1SchemaMax + 1) * gStarSize p) := by
  refine ⟨fun hφ π => PNP.BussS12Witnessing.s12_witnessing_extracts_pv1 hφ π, ?_⟩
  intro m Γ Δ Φ n u B M hu hSig hΓ hΔ hΦu dBase dStep hM hB
  have p := g1Star_sigma1q_pind Φ n u hu hSig dBase dStep
  have hΔ' : allSigOrPi 0 (Φ u :: Δ) = true := by
    simp only [allSigOrPi_cons, isSigOrPi, isSigmaQ_zero, hΦu, Bool.true_or, hΔ, Bool.and_self]
  exact ⟨p.1, efOfG1Star m hΓ hΔ' p.1, p.2 B M hM hB, ef_p_simulates_g1Star m hΓ hΔ' p.1⟩

/-! ### Section 5c: `T¹₂` / Binary-Doubling `IND` → `G_1 ≤_p G_2^*` -/

private theorem allSigOrPi_nil_q : allSigOrPi 1 [] = true := rfl

/-- Derived `Π^q_1`-cut in DAG `GDAGProof 1`: cuts a `Π^q_1` formula `D` in 4 DAG lines by
negating to `Σ^q_1` (`¬D`), preserving DAG sharing with zero subproof duplication. -/
def gDagPi1Cut {D E : QForm} (hD : IsPiQ 1 D = true) (hE : isSigOrPi 1 E = true)
    (p₁ : GDAGProof 1 [] [D]) (p₂ : GDAGProof 1 [D] [E]) :
    GDAGProof 1 [] [E] := by
  have hNegD : IsSigmaQ 1 (.neg D) = true := by
    simp only [IsSigmaQ, IsPiQ, lcQ, Bool.and_eq_true] at hD ⊢; exact hD
  have h1 : allSigOrPi 1 [.neg D] = true := by simp only [allSigOrPi_cons, isSigOrPi_of_sig hNegD]; rfl
  have h2 : allSigOrPi 1 [E] = true := by simp only [allSigOrPi_cons, hE]; rfl
  have h12 : allSigOrPi 1 [.neg D, E] = true := by
    simp only [allSigOrPi_cons, isSigOrPi_of_sig hNegD, hE]; rfl
  let p₁a : GDAGProof 1 [.neg D] [] :=
    gDagAppendUnary [.neg D] [] h1 allSigOrPi_nil_q p₁ (fun idx => .negL idx D) (fun idx hlt hs => by
      simp only [GDAGLine.isValid, lineFormulasAllowed, h1, allSigOrPi_nil_q, List.length_map, hlt, hs,
        decide_true, Bool.and_self])
  let p₁b : GDAGProof 1 [.neg D] [E] :=
    gDagAppendUnary [.neg D] [E] h1 h2 p₁a (fun idx => .weakenR idx E) (fun idx hlt hs => by
      simp only [GDAGLine.isValid, lineFormulasAllowed, h1, h2, List.length_map, hlt, hs,
        decide_true, Bool.and_self])
  let p₂a : GDAGProof 1 [] [.neg D, E] :=
    gDagAppendUnary [] [.neg D, E] allSigOrPi_nil_q h12 p₂ (fun idx => .negR idx D) (fun idx hlt hs => by
      simp only [GDAGLine.isValid, lineFormulasAllowed, allSigOrPi_nil_q, h12, List.length_map, hlt, hs,
        decide_true, Bool.and_self])
  exact gDagAppendBinary [] [E] allSigOrPi_nil_q h2 p₂a p₁b (fun i1 i2 => .cut i1 i2 (.neg D))
    (fun i1 i2 hlt1 hlt2 hs1 hs2 => by
      have hlen1 : i1 < (p₂a.lines.map (fun x => (x.lhs, x.rhs)) ++
          (p₁b.lines.map (shiftLineIndices p₂a.lines.length)).map (fun x => (x.lhs, x.rhs))).length := by
        simp only [List.length_append, List.length_map]; omega
      have hlen2 : p₂a.lines.length + i2 < (p₂a.lines.map (fun x => (x.lhs, x.rhs)) ++
          (p₁b.lines.map (shiftLineIndices p₂a.lines.length)).map (fun x => (x.lhs, x.rhs))).length := by
        simp only [List.length_append, List.length_map]; omega
      simp only [GDAGLine.isValid, lineFormulasAllowed, cutFormulaAllowed, allSigOrPi_nil_q, h2,
        hlen1, hlen2, hs1, hs2, hNegD, decide_true, Bool.and_self])

/-- Exact linear `gDagSize` bound for `gDagPi1Cut` (zero duplication of `p₁` or `p₂`). -/
theorem gDagPi1Cut_size {D E : QForm} (hD : IsPiQ 1 D = true) (hE : isSigOrPi 1 E = true)
    (p₁ : GDAGProof 1 [] [D]) (p₂ : GDAGProof 1 [D] [E]) :
    gDagSize (gDagPi1Cut hD hE p₁ p₂) =
      gDagSize p₁ + gDagSize p₂ + 3 * qSize D + 3 * qSize E + 7 := by
  dsimp only [gDagPi1Cut]
  rw [(gDagAppendBinary_size ..).1, (gDagAppendUnary_size ..).1,
    (gDagAppendUnary_size ..).1, (gDagAppendUnary_size ..).1]
  simp only [seqSize, qListSize, qSize]; omega

/-- **Krajíček–Pudlák (1990) Lemma 3.3 (`g1_sigma0q_binary_ind`, `[propext, Quot.sound]`):**
Binary-doubling induction up to `2^n` in DAG `G_1`: given a base derivation `⊢ D 0` and
doubling steps `D k ⊢ D (k + 1)` (`D k ∈ Π^q_1` representing `∀x, Φ(x) → Φ(x + 2^k)`),
constructs a DAG `G_1` proof of `⊢ D n` in linear size `O(n · (B + M))` (logarithmic in `2^n`). -/
def g1_sigma0q_binary_ind (D : Nat → QForm) (n : Nat)
    (hPi : ∀ k ≤ n, IsPiQ 1 (D k) = true)
    (dBase : GDAGProof 1 [] [D 0])
    (dDoub : ∀ k < n, GDAGProof 1 [D k] [D (k + 1)]) :
    GDAGProof 1 [] [D n] :=
  match n with
  | 0 => dBase
  | k + 1 =>
      let prev := g1_sigma0q_binary_ind D k (fun j hj => hPi j (by omega)) dBase
        (fun j hj => dDoub j (by omega))
      gDagPi1Cut (hPi k (by omega)) (isSigOrPi_of_pi (hPi (k + 1) (Nat.le_refl _)))
        prev (dDoub k (Nat.lt_succ_self k))

/-- Linear `gDagSize` bound for `g1_sigma0q_binary_ind`. -/
theorem g1_sigma0q_binary_ind_size (D : Nat → QForm) (n B M : Nat)
    (hPi : ∀ k ≤ n, IsPiQ 1 (D k) = true)
    (hM : ∀ k ≤ n, qSize (D k) ≤ M)
    (dBase : GDAGProof 1 [] [D 0])
    (dDoub : ∀ k < n, GDAGProof 1 [D k] [D (k + 1)])
    (hB : ∀ k (hk : k < n), gDagSize (dDoub k hk) ≤ B) :
    gDagSize (g1_sigma0q_binary_ind D n hPi dBase dDoub) ≤
      gDagSize dBase + n * (B + 6 * M + 7) := by
  induction n with
  | zero => simp only [g1_sigma0q_binary_ind, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ k ih =>
      have hih := ih (fun j hj => hPi j (by omega)) (fun j hj => hM j (by omega))
        (fun j hj => dDoub j (by omega)) (fun j hj => hB j (by omega))
      have hbk := hB k (Nat.lt_succ_self k)
      have hMk := hM k (by omega); have hMk1 := hM (k + 1) (Nat.le_refl _)
      simp only [g1_sigma0q_binary_ind, gDagPi1Cut_size]
      simp only [Nat.add_mul, Nat.one_mul]; omega

/-- **Binary-Doubling `IND` in Tree-Like `G_2^*` (`g2Star_sigma0q_binary_ind`, `[propext, Quot.sound]`):**
Lifts `g1_sigma0q_binary_ind` via `gDagToNextGStar` (`G_1 ≤_p G_2^*`) into a polynomial-size
tree-like `G_2^*` derivation of `⊢ D n` (`≤ 17300 * (|base| + n · (B + 6M + 7) + 1)^4`). -/
theorem g2Star_sigma0q_binary_ind (D : Nat → QForm) (n B M : Nat)
    (hPi : ∀ k ≤ n, IsPiQ 1 (D k) = true) (hM : ∀ k ≤ n, qSize (D k) ≤ M)
    (dBase : GDAGProof 1 [] [D 0]) (dDoub : ∀ k < n, GDAGProof 1 [D k] [D (k + 1)])
    (hB : ∀ k (hk : k < n), gDagSize (dDoub k hk) ≤ B) :
    ∃ p : GStarProof 2 [] [D n],
      gStarSize p ≤ 17300 * (gDagSize dBase + n * (B + 6 * M + 7) + 1) ^ 4 := by
  let g1 := g1_sigma0q_binary_ind D n hPi dBase dDoub
  have h1 : gDagSize g1 ≤ gDagSize dBase + n * (B + 6 * M + 7) :=
    g1_sigma0q_binary_ind_size D n B M hPi hM dBase dDoub hB
  refine ⟨gDagToNextGStar g1, Nat.le_trans (gDag_to_next_gStar_size g1) ?_⟩
  exact Nat.mul_le_mul_left 17300 (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) 4)

/-- **`Σ^q_1-LIND` up to `n` in DAG `G_1` (`g1_sigma1q_lind`, `[propext, Quot.sound]`):**
Compiles any `n`-step `Σ^q_1` linear induction into a DAG `G_1` proof of exact linear size. -/
theorem g1_sigma1q_lind {Γ Δ : List QForm} (Φ : Nat → QForm) (n B M : Nat)
    (hΓ : allSigOrPi 1 Γ = true) (hΔ : allSigOrPi 1 Δ = true)
    (hSig : ∀ k ≤ n, IsSigmaQ 1 (Φ k) = true) (hM : ∀ k ≤ n, qSize (Φ k) ≤ M)
    (dBase : GStarProof 1 Γ (Φ 0 :: Δ))
    (dStep : ∀ k < n, GStarProof 1 (Φ k :: Γ) (Φ (k + 1) :: Δ))
    (hB : ∀ k (hk : k < n), gStarSize (dStep k hk) ≤ B) :
    ∃ p : GDAGProof 1 Γ (Φ n :: Δ),
      gDagSize p ≤ gStarSize dBase + n * (B + 3 * seqSize Γ Δ + 5 * M) := by
  let t := gStarCutChain Φ n hSig dBase dStep
  have hΔ' : allSigOrPi 1 (Φ n :: Δ) = true := by
    simp only [allSigOrPi_cons, isSigOrPi_of_sig (hSig n (Nat.le_refl _)), hΔ, Bool.and_self]
  refine ⟨gStarToGDag t hΓ hΔ', ?_⟩
  rw [(gStar_to_gDag_size t hΓ hΔ').1]
  exact gStarCutChain_size Φ n B M hSig hM dBase dStep hB

/-- **`T¹₂` → `G_1 ≤_p G_2^*` Unified Translation & `PLS` Witnessing (`t12_translates_to_g1_and_g2Star`):**
Unites Buss–Krajíček `T¹₂ ↔ PLS` witnessing (`PNP.KPTStudentTeacherAndT12PLS`) with polynomial-size
DAG `G_1` and tree-like `G_2^*` binary-doubling `IND` compilation. -/
theorem t12_translates_to_g1_and_g2Star :
    (∀ {ctx : Nat} {b : PNP.PV1BoundedArithmetic.PV1Term false ctx}
      {φ : PNP.KPTStudentTeacherAndT12PLS.Sigma1bFormula (ctx + 1)},
      PNP.KPTStudentTeacherAndT12PLS.T12Proof [] [.bEx b φ] →
      ∃ P : PNP.KPTStudentTeacherAndT12PLS.PV1PLSInstance ctx,
        ∀ (ρ : Fin ctx → Nat) (s : Nat), P.IsLocalOpt ρ s →
          PNP.BussS12Witnessing.evalTermPure (PNP.PV1BoundedArithmetic.consEnv s ρ) P.proj ≤
            PNP.BussS12Witnessing.evalTermPure ρ b ∧
          PNP.KPTStudentTeacherAndT12PLS.evalSigma1b
            (PNP.PV1BoundedArithmetic.consEnv
              (PNP.BussS12Witnessing.evalTermPure (PNP.PV1BoundedArithmetic.consEnv s ρ) P.proj)
              ρ) φ) ∧
    (∀ (D : Nat → QForm) (n B M : Nat),
      (∀ k ≤ n, IsPiQ 1 (D k) = true) → (∀ k ≤ n, qSize (D k) ≤ M) →
      ∀ (dBase : GDAGProof 1 [] [D 0]) (dDoub : ∀ k < n, GDAGProof 1 [D k] [D (k + 1)]),
        (∀ k (hk : k < n), gDagSize (dDoub k hk) ≤ B) →
        ∃ (p1 : GDAGProof 1 [] [D n]) (p2 : GStarProof 2 [] [D n]),
          gDagSize p1 ≤ gDagSize dBase + n * (B + 6 * M + 7) ∧
          gStarSize p2 ≤ 17300 * (gDagSize p1 + 1) ^ 4) := by
  refine ⟨fun π => PNP.KPTStudentTeacherAndT12PLS.t12_sigma1b_witnessing_pls π, ?_⟩
  intro D n B M hPi hM dBase dDoub hB
  let p1 := g1_sigma0q_binary_ind D n hPi dBase dDoub
  exact ⟨p1, gDagToNextGStar p1, g1_sigma0q_binary_ind_size D n B M hPi hM dBase dDoub hB,
    gDag_to_next_gStar_size p1⟩

/-! ### Section 5d: Superpolynomial Lower-Bound Transfers & Grand Synthesis -/

/-- Superpolynomial lower-bound transfer `EF ⟹ G_1^*`: if no `EFProof` of `cnf` has size
`≤ (33 * g1SchemaMax + 1) * S + (cnf.length + 2) * g0SchemaMax + 1`, then no tree-like `G_1^*`
refutation of `cnf` has size `≤ S`. -/
theorem ef_superpoly_lb_implies_g1Star_superpoly_lb {n : Nat} {cnf : CNF n} {S : Nat}
    (hLB : ∀ p : EFProof cnf, (33 * g1SchemaMax + 1) * S + (cnf.length + 2) * g0SchemaMax + 1 < p.size)
    (π : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []) :
    S < gStarSize π := by
  have h1 := efProof_p_simulates_g1Star π
  have h2 := hLB (efProofOfG1StarRefutation π)
  by_contra hle
  have hmul : (33 * g1SchemaMax + 1) * gStarSize π ≤ (33 * g1SchemaMax + 1) * S :=
    Nat.mul_le_mul_left _ (Nat.le_of_not_lt hle)
  omega

/-- Superpolynomial lower-bound transfer `G_1^* ⟹ EF`: if every tree-like `G_1^*` refutation of
`cnf` has step count `> 14 * S + 3`, then every `EFProof cnf` has size `> S`. -/
theorem g1Star_superpoly_lb_implies_ef_superpoly_lb {n : Nat} {cnf : CNF n} {S : Nat}
    (hLB : ∀ π : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [],
      14 * S + 3 < gStarStepCount π)
    (p : EFProof cnf) : S < p.size := by
  have h1 := g1Star_p_simulates_efProof p
  have h2 := hLB (g1StarOfEFProof p)
  omega

/-- Superpolynomial lower-bound transfer `G_2^* ⟹ G_1` (`[propext, Quot.sound]`): if every
tree-like `G_2^*` derivation of `Γ ⊢ Δ` has size `> 17300 * (S + 1)^4`, then every DAG `G_1`
derivation of `Γ ⊢ Δ` has size `> S`. -/
theorem g2Star_superpoly_lb_implies_g1_superpoly_lb {Γ Δ : List QForm} {S : Nat}
    (hLB : ∀ p : GStarProof 2 Γ Δ, 17300 * (S + 1) ^ 4 < gStarSize p)
    (π : GDAGProof 1 Γ Δ) : S < gDagSize π := by
  have h1 := gDag_to_next_gStar_size π
  have h2 := hLB (gDagToNextGStar π)
  by_contra hle
  have hpow : (gDagSize π + 1) ^ 4 ≤ (S + 1) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  have hmul : 17300 * (gDagSize π + 1) ^ 4 ≤ 17300 * (S + 1) ^ 4 :=
    Nat.mul_le_mul_left 17300 hpow
  omega

/-- **Grand Synthesis (`g_hierarchy_and_bounded_arith_synthesis`):**
Unifies all six pillars of the Krajíček–Pudlák (1990) quantified propositional calculus and
bounded arithmetic mechanization:
1. **`G_0 ≡_p Frege`** (`g0_p_equiv_ef_frege`);
2. **`G_1^* ≡_p Extended Frege`** (`g1Star_p_equiv_ef`);
3. **Full `G` Hierarchy (`G_i^* ≤_p G_i ≤_p G_{i+1}^* ≤_p G_{i+1} ≤_p G`)** via `gStarToGDag`,
   `gDagToNextGStar`, `gDagMonoRank`, and `gDagToFullG`;
4. **`S¹₂ → G_1^* ≡_p EF`** (`s12_translates_to_g1Star_and_ef`, unifying Buss `S¹₂` witnessing
   and polynomial-size `Σ^q_1-PIND` compilation in `G_1^*` and `EF`);
5. **`T¹₂ → G_1 ≤_p G_2^*`** (`t12_translates_to_g1_and_g2Star`, unifying Buss–Krajíček `T¹₂ ↔ PLS`
   witnessing and logarithmic-in-`2^n` binary-doubling `IND` in `G_1` and `G_2^*`);
6. **Bidirectional Superpolynomial Lower-Bound Transfers** (`EF ↔ G_1^*` and `G_2^* ⟹ G_1`). -/
theorem g_hierarchy_and_bounded_arith_synthesis :
    -- 1. G_0 ≡_p Frege
    ((∀ {n : Nat} {cnf : CNF n} (π : FregeProof cnf),
        ∃ p : GDAGProof 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [],
          gDagStepCount p ≤ 13 * π.size + 2) ∧
     (∀ {n : Nat} {cnf : CNF n}
        (π : GDAGProof 0 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []),
        ∃ p : FregeProof cnf,
          p.size ≤ 5 * g0SchemaMax * (gDagSize π + cnf.length + 1) + g0SchemaMax + 1)) ∧
    -- 2. G_1^* ≡_p Extended Frege
    ((∀ {n : Nat} {cnf : CNF n} (π : EFProof cnf),
        ∃ p : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [],
          gStarStepCount p ≤ 14 * π.size + 3) ∧
     (∀ {n : Nat} {cnf : CNF n}
        (π : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []),
        ∃ p : EFProof cnf,
          p.size ≤ (33 * g1SchemaMax + 1) * gStarSize π + (cnf.length + 2) * g0SchemaMax + 1)) ∧
    -- 3. Full Krajíček–Pudlák hierarchy G_i^* ≤_p G_i ≤_p G_{i+1}^* ≤_p G_{i+1} ≤_p G
    ((∀ {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ),
        allSigOrPi i Γ = true → allSigOrPi i Δ = true →
        ∃ p : GDAGProof i Γ Δ, gDagSize p = gStarSize d) ∧
     (∀ {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ),
        ∃ p : GStarProof (i + 1) Γ Δ, gStarSize p ≤ 17300 * (gDagSize π + 1) ^ 4) ∧
     (∀ {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ),
        ∃ p : FullGProof Γ Δ, gDagSize p = gDagSize π)) ∧
    -- 4. S¹₂ → G_1^* ≡_p EF (Σ^q_1-PIND + Buss S¹₂ witnessing)
    (∀ (m : Nat) {Γ Δ : List QForm} (Φ : Nat → QForm) (n u B M : Nat),
      u < 2 ^ n → (∀ x, IsSigmaQ 1 (Φ x) = true) →
      allSigOrPi 0 Γ = true → allSigOrPi 0 Δ = true → IsQFree (Φ u) = true →
      ∀ (dBase : GStarProof 1 Γ (Φ 0 :: Δ))
        (dStep : ∀ x, GStarProof 1 (Φ (x / 2) :: Γ) (Φ x :: Δ)),
        (∀ x ≤ u, qSize (Φ x) ≤ M) → (∀ x ≤ u, gStarSize (dStep x) ≤ B) →
        ∃ (p : GStarProof 1 Γ (Φ u :: Δ))
          (d : EFDeriv ([] : List (FregeFormula m)) (qToFrege m (seqToForm Γ (Φ u :: Δ)))),
          gStarSize p ≤ gStarSize dBase + n * (B + 3 * seqSize Γ Δ + 5 * M) ∧
          d.size ≤ (33 * g1SchemaMax + 1) * gStarSize p) ∧
    -- 5. T¹₂ → G_1 ≤_p G_2^* (binary-doubling IND + Buss–Krajíček T¹₂ ↔ PLS witnessing)
    (∀ (D : Nat → QForm) (n B M : Nat),
      (∀ k ≤ n, IsPiQ 1 (D k) = true) → (∀ k ≤ n, qSize (D k) ≤ M) →
      ∀ (dBase : GDAGProof 1 [] [D 0]) (dDoub : ∀ k < n, GDAGProof 1 [D k] [D (k + 1)]),
        (∀ k (hk : k < n), gDagSize (dDoub k hk) ≤ B) →
        ∃ (p1 : GDAGProof 1 [] [D n]) (p2 : GStarProof 2 [] [D n]),
          gDagSize p1 ≤ gDagSize dBase + n * (B + 6 * M + 7) ∧
          gStarSize p2 ≤ 17300 * (gDagSize p1 + 1) ^ 4) ∧
    -- 6. Bidirectional lower-bound transfers (EF ↔ G_1^* and G_2^* ⟹ G_1)
    ((∀ {n : Nat} {cnf : CNF n} {S : Nat},
        (∀ p : EFProof cnf, (33 * g1SchemaMax + 1) * S + (cnf.length + 2) * g0SchemaMax + 1 < p.size) →
        ∀ π : GStarProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) [], S < gStarSize π) ∧
     (∀ {Γ Δ : List QForm} {S : Nat},
        (∀ p : GStarProof 2 Γ Δ, 17300 * (S + 1) ^ 4 < gStarSize p) →
        ∀ π : GDAGProof 1 Γ Δ, S < gDagSize π)) :=
  ⟨⟨g0_p_equiv_ef_frege.2.1, g0_p_equiv_ef_frege.2.2.2⟩,
   ⟨g1Star_p_equiv_ef.2.1, g1Star_p_equiv_ef.2.2.2⟩,
   ⟨fun d hΓ hΔ => ⟨gStarToGDag d hΓ hΔ, (gStar_to_gDag_size d hΓ hΔ).1⟩,
    fun π => ⟨gDagToNextGStar π, gDag_to_next_gStar_size π⟩,
    fun π => ⟨gDagToFullG π, gDag_to_fullG π⟩⟩,
   s12_translates_to_g1Star_and_ef.2,
   t12_translates_to_g1_and_g2Star.2,
   ⟨fun hLB π => ef_superpoly_lb_implies_g1Star_superpoly_lb hLB π,
    fun hLB π => g2Star_superpoly_lb_implies_g1_superpoly_lb hLB π⟩⟩

end PNP.QuantifiedFregeG
