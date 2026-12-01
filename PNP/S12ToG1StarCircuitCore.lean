import PNP.QuantifiedFregeGEquiv
import PNP.S12FreeCutElimination

/-!
# Quantified Propositional Circuit & Bit-Vector Core (`S12ToG1StarCircuitCore`)

This core module provides the foundational locally nameless `QForm` variable-closing algebra,
LSB-first bit-vector encodings, suffix-monotone acyclic Boolean circuits (`QCircuit`), dual
Tseitin `Σ^q_1` / `Π^q_1` encodings, and primitive bit-vector arithmetic/comparison circuits used
by the bounded-arithmetic to quantified propositional formula translation
(`PNP.S12ToG1StarFormulaTrans`) and the structural `S¹₂ → G_1^*` / `T¹₂ → G_1` proof compilers:

1. **Section 1 — `QForm` Closing, Alpha-Invariance, and Bit-Vector Foundations:**
   - Existential and universal multi-variable closing (`closeExVars`, `closeVars`), exact
     opening/substitution identities (`openQ_closeOne_eq_substOne`), semantic evaluation lemmas
     (`qEval_closeExVars_iff`, `qEval_closeVars_iff`), freshness bounds (`maxFVarQ`), and exact
     syntactic alpha-invariance under fresh variable blocks (`closeExVars_shiftBlock_eq`,
     `closeVars_shiftBlock_eq`).
   - LSB-first bit-vector encodings (`bvConst`, `bvFVars`, `bvPad`, `bvShiftRight`, `stdVarEnv`,
     `encodeEnvBits`, `maxBitBound`) with exact bit extraction (`testBit_bvEval`).
2. **Section 2 — Suffix-Monotone Boolean Circuits (`QCircuit`) & Tseitin `QForm` Encoding:**
   - Acyclic Boolean circuits `QCircuit` over `{constFalse, constTrue, input, copy, neg, and, or}`
     stored in snoc order (`gatesRev`) so every extension preserves wire IDs, evaluations, and
     gate equations.
   - Dual Tseitin encodings `circuitSigma` (`∃ w⃗, Def ∧ out ∈ Σ^q_1`) and `circuitPi`
     (`∀ w⃗, Def → out ∈ Π^q_1`) with linear `qSize`, exact Boolean semantics, and alpha-invariance.
3. **Section 3 — Primitive Pure-Logic Bit-Vector Circuit Library:**
   - Pure-logic extensions (`LogicExtends`) preserving `inputsQFree`, `maxFVar`, and `maxLeafSize`.
   - Verified polynomial-size circuit builders `addIff`, `addIte`, `addIsZero`, `addBvEqFlex`,
     `addBvLeFlex`, `addBvIte`, `addBvMin`, `shiftRightWires`, `addSuffixOr`, `addIsBitLenVec`,
     and Cobham `smash` (`addSmash`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.QuantifiedFregeG
open PNP.S12FreeCutElimination

/-! ## Section 1: `QForm` Closing, Alpha-Invariance, and Bit-Vector Foundations -/

/-- Existentially close a list of free variables `vs` around `φ`. -/
def closeExVars : List Nat → QForm → QForm
  | [], φ => φ
  | v :: vs, φ => .ex (closeOne 0 v (closeExVars vs φ))

/-- `closeOne` preserves `hasSigmaRank (i + 1)` and `hasPiRank (i + 1)`. -/
theorem hasRank_closeOne_both (v : Nat) :
    ∀ (i k : Nat) (φ : QForm),
      (hasSigmaRank (i + 1) φ = true → hasSigmaRank (i + 1) (closeOne k v φ) = true) ∧
      (hasPiRank (i + 1) φ = true → hasPiRank (i + 1) (closeOne k v φ) = true) := by
  have step : ∀ (i : Nat),
      (∀ k b, hasSigmaRank i (.ex b) = true →
        hasSigmaRank i (.ex (closeOne (k + 1) v b)) = true) →
      (∀ k b, hasPiRank i (.all b) = true →
        hasPiRank i (.all (closeOne (k + 1) v b)) = true) →
      ∀ k φ,
        (hasSigmaRank (i + 1) φ = true → hasSigmaRank (i + 1) (closeOne k v φ) = true) ∧
        (hasPiRank (i + 1) φ = true → hasPiRank (i + 1) (closeOne k v φ) = true) := by
    intro i hEx hAll k φ
    induction φ generalizing k with
    | bot | top | bvar _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | fvar _ =>
        dsimp only [closeOne]
        split <;> exact ⟨fun _ => rfl, fun _ => rfl⟩
    | neg _ h => exact ⟨fun h1 => (h k).2 h1, fun h1 => (h k).1 h1⟩
    | and _ _ h1 h2 =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · simp only [closeOne]
          change (hasSigmaRank (i + 1) _ && hasSigmaRank (i + 1) _) = true at h ⊢
          rw [Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).1 h.1, (h2 k).1 h.2⟩
        · simp only [closeOne]
          change (hasPiRank (i + 1) _ && hasPiRank (i + 1) _) = true at h ⊢
          rw [Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).2 h.1, (h2 k).2 h.2⟩
    | or _ _ h1 h2 =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · simp only [closeOne]
          change (hasSigmaRank (i + 1) _ && hasSigmaRank (i + 1) _) = true at h ⊢
          rw [Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).1 h.1, (h2 k).1 h.2⟩
        · simp only [closeOne]
          change (hasPiRank (i + 1) _ && hasPiRank (i + 1) _) = true at h ⊢
          rw [Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).2 h.1, (h2 k).2 h.2⟩
    | imp _ _ h1 h2 =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · simp only [closeOne]
          change (hasPiRank (i + 1) _ && hasSigmaRank (i + 1) _) = true at h ⊢
          rw [Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).2 h.1, (h2 k).1 h.2⟩
        · simp only [closeOne]
          change (hasSigmaRank (i + 1) _ && hasPiRank (i + 1) _) = true at h ⊢
          rw [Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).1 h.1, (h2 k).2 h.2⟩
    | ex b h => exact ⟨fun h1 => (h (k + 1)).1 h1, fun h1 => hEx k b h1⟩
    | all b h => exact ⟨fun h1 => hAll k b h1, fun h1 => (h (k + 1)).2 h1⟩
  intro i
  induction i with
  | zero => exact step 0 (fun _ _ h => Bool.noConfusion h) (fun _ _ h => Bool.noConfusion h)
  | succ i ih => exact step (i + 1) (fun k b => (ih (k + 1) b).1) (fun k b => (ih (k + 1) b).2)

/-- `closeExVars vs φ` preserves local closure `lcQ 0`. -/
theorem lcQ_closeExVars {φ : QForm} (h : lcQ 0 φ = true) :
    ∀ vs : List Nat, lcQ 0 (closeExVars vs φ) = true
  | [] => h
  | v :: vs => lcQ_closeOne v 0 (closeExVars vs φ) (lcQ_closeExVars h vs)

/-- `closeVars vs φ` preserves local closure `lcQ 0`. -/
theorem lcQ_closeVars {φ : QForm} (h : lcQ 0 φ = true) :
    ∀ vs : List Nat, lcQ 0 (closeVars vs φ) = true
  | [] => h
  | v :: vs => lcQ_closeOne v 0 (closeVars vs φ) (lcQ_closeVars h vs)

/-- `closeExVars vs φ` preserves `IsSigmaQ (i + 1)`. -/
theorem isSigmaQ_closeExVars {i : Nat} {φ : QForm} (h : IsSigmaQ (i + 1) φ = true) :
    ∀ vs : List Nat, IsSigmaQ (i + 1) (closeExVars vs φ) = true
  | [] => h
  | v :: vs => by
      have ih := isSigmaQ_closeExVars h vs
      simp only [IsSigmaQ, Bool.and_eq_true] at ih ⊢
      exact ⟨(hasRank_closeOne_both v i 0 _).1 ih.1, lcQ_closeOne v 0 _ ih.2⟩

/-- `qSize` is invariant under `closeOne`. -/
theorem qSize_closeOne (v : Nat) : ∀ (k : Nat) (φ : QForm), qSize (closeOne k v φ) = qSize φ
  | _, .bot | _, .top | _, .bvar _ => rfl
  | _, .fvar _ => by dsimp only [closeOne]; split <;> rfl
  | k, .neg φ => congrArg (· + 1) (qSize_closeOne v k φ)
  | k, .and φ ψ => congrArg₂ (fun a b => a + b + 1) (qSize_closeOne v k φ) (qSize_closeOne v k ψ)
  | k, .or φ ψ => congrArg₂ (fun a b => a + b + 1) (qSize_closeOne v k φ) (qSize_closeOne v k ψ)
  | k, .imp φ ψ => congrArg₂ (fun a b => a + b + 1) (qSize_closeOne v k φ) (qSize_closeOne v k ψ)
  | k, .ex body => congrArg (· + 1) (qSize_closeOne v (k + 1) body)
  | k, .all body => congrArg (· + 1) (qSize_closeOne v (k + 1) body)

/-- Exact size formula for `closeExVars`. -/
theorem qSize_closeExVars (vs : List Nat) (φ : QForm) :
    qSize (closeExVars vs φ) = qSize φ + vs.length := by
  induction vs with
  | nil => simp [closeExVars]
  | cons v vs ih =>
      simp only [closeExVars, qSize, qSize_closeOne, ih, List.length_cons]
      omega

/-- Any variable `q ∈ vs` does not appear free in `closeExVars vs φ`. -/
theorem usesVarQ_closeExVars_of_mem {q : Nat} {φ : QForm} :
    ∀ {vs : List Nat}, q ∈ vs → usesVarQ q (closeExVars vs φ) = false
  | v :: vs, hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp [closeExVars, usesVarQ, usesVarQ_closeOne]
      · simp only [closeExVars, usesVarQ, usesVarQ_closeOne]
        split
        · rfl
        · exact usesVarQ_closeExVars_of_mem hm'

/-- Free variable `q ∉ vs` retains its `usesVarQ` status through `closeExVars`. -/
theorem usesVarQ_closeExVars_of_not_mem {q : Nat} {φ : QForm} :
    ∀ {vs : List Nat}, q ∉ vs → usesVarQ q (closeExVars vs φ) = usesVarQ q φ
  | [], _ => rfl
  | v :: vs, hnm => by
      have hne : q ≠ v := fun h => hnm (h ▸ List.mem_cons_self)
      have hnm' : q ∉ vs := fun h => hnm (List.mem_cons_of_mem v h)
      simp only [closeExVars, usesVarQ, usesVarQ_closeOne, hne, ↓reduceIte]
      exact usesVarQ_closeExVars_of_not_mem hnm'

/-- Free variable `q ∉ vs` retains its `usesVarQ` status through `closeVars`. -/
theorem usesVarQ_closeVars_of_not_mem {q : Nat} {φ : QForm} :
    ∀ {vs : List Nat}, q ∉ vs → usesVarQ q (closeVars vs φ) = usesVarQ q φ
  | [], _ => rfl
  | v :: vs, hnm => by
      have hne : q ≠ v := fun h => hnm (h ▸ List.mem_cons_self)
      have hnm' : q ∉ vs := fun h => hnm (List.mem_cons_of_mem v h)
      simp only [closeVars, usesVarQ, usesVarQ_closeOne, hne, ↓reduceIte]
      exact usesVarQ_closeVars_of_not_mem hnm'

/-- Opening a closed variable `closeOne k v φ` with `B` equals `substOneFVar v B φ` when `lcQ k φ`. -/
theorem openQ_closeOne_eq_substOne (v : Nat) (B : QForm) :
    ∀ (k : Nat) (φ : QForm), lcQ k φ = true → openQ k B (closeOne k v φ) = substOneFVar v B φ
  | _, .bot, _ | _, .top, _ => rfl
  | k, .fvar u, _ => by
      dsimp only [closeOne, substOneFVar, substFVar]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, openQ]
      · simp only [huv, ↓reduceIte, openQ]
  | k, .bvar m, h => by
      have hm : m < k := of_decide_eq_true h
      have hne : m ≠ k := by omega
      simp [closeOne, openQ, substOneFVar, substFVar, hne]
  | k, .neg φ, h => congrArg QForm.neg (openQ_closeOne_eq_substOne v B k φ h)
  | k, .and φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.and
        (openQ_closeOne_eq_substOne v B k φ h.1) (openQ_closeOne_eq_substOne v B k ψ h.2)
  | k, .or φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.or
        (openQ_closeOne_eq_substOne v B k φ h.1) (openQ_closeOne_eq_substOne v B k ψ h.2)
  | k, .imp φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.imp
        (openQ_closeOne_eq_substOne v B k φ h.1) (openQ_closeOne_eq_substOne v B k ψ h.2)
  | k, .ex body, h => congrArg QForm.ex (openQ_closeOne_eq_substOne v B (k + 1) body h)
  | k, .all body, h => congrArg QForm.all (openQ_closeOne_eq_substOne v B (k + 1) body h)

/-- Evaluating `openQ 0 (.top/.bot)` against `updateEnv` on `closeOne 0 v φ`. -/
theorem evalQ_closeOne_bool (ρ : Nat → Bool) (v : Nat) (b : Bool) {φ : QForm}
    (hlc : lcQ 0 φ = true) :
    evalQ [b] ρ (closeOne 0 v φ) = qEval (updateEnv ρ v b) φ := by
  let B : QForm := if b then .top else .bot
  have hBlc : lcQ 0 B = true := by cases b <;> rfl
  have hBeval : qEval ρ B = b := by cases b <;> rfl
  have h1 := qEval_openQ hBlc (lcQ_closeOne v 0 φ hlc) ρ
  rw [hBeval, openQ_closeOne_eq_substOne v B 0 φ hlc] at h1
  rw [← h1]
  have hσ : ∀ u, lcQ 0 (if u = v then B else .fvar u) = true := fun u => by
    split
    · exact hBlc
    · rfl
  rw [substOneFVar, qEval_subst _ hσ φ ρ]
  have henv : (fun u => qEval ρ (if u = v then B else .fvar u)) = updateEnv ρ v b := by
    funext u
    dsimp only [updateEnv]
    split
    · exact hBeval
    · rfl
  rw [henv]

/-- Semantic evaluation of a single closed existential `.ex (closeOne 0 v φ)`. -/
theorem qEval_ex_closeOne (ρ : Nat → Bool) (v : Nat) {φ : QForm} (hlc : lcQ 0 φ = true) :
    qEval ρ (.ex (closeOne 0 v φ)) = true ↔
      ∃ b : Bool, qEval (updateEnv ρ v b) φ = true := by
  change (evalQ [false] ρ (closeOne 0 v φ) || evalQ [true] ρ (closeOne 0 v φ)) = true ↔ _
  rw [evalQ_closeOne_bool ρ v false hlc, evalQ_closeOne_bool ρ v true hlc, Bool.or_eq_true]
  constructor
  · rintro (hf | ht)
    · exact ⟨false, hf⟩
    · exact ⟨true, ht⟩
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

/-- Semantic evaluation of a single closed universal `.all (closeOne 0 v φ)`. -/
theorem qEval_all_closeOne (ρ : Nat → Bool) (v : Nat) {φ : QForm} (hlc : lcQ 0 φ = true) :
    qEval ρ (.all (closeOne 0 v φ)) = true ↔
      ∀ b : Bool, qEval (updateEnv ρ v b) φ = true := by
  change (evalQ [false] ρ (closeOne 0 v φ) && evalQ [true] ρ (closeOne 0 v φ)) = true ↔ _
  rw [evalQ_closeOne_bool ρ v false hlc, evalQ_closeOne_bool ρ v true hlc, Bool.and_eq_true]
  constructor
  · rintro ⟨hf, ht⟩ b
    cases b
    · exact hf
    · exact ht
  · intro h
    exact ⟨h false, h true⟩

/-- Simultaneous assignment update over a list of variables and matching Boolean values,
applied left-to-right to match `closeExVars` / `closeVars`. -/
def updateEnvList (ρ : Nat → Bool) : List Nat → List Bool → (Nat → Bool)
  | [], _ => ρ
  | _, [] => ρ
  | v :: vs, b :: bs => updateEnvList (updateEnv ρ v b) vs bs

/-- Semantic evaluation of `closeExVars vs φ`: true iff some Boolean vector `bs` satisfies `φ`. -/
theorem qEval_closeExVars_iff (ρ : Nat → Bool) {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ vs : List Nat,
      qEval ρ (closeExVars vs φ) = true ↔
        ∃ bs : List Bool, bs.length = vs.length ∧
          qEval (updateEnvList ρ vs bs) φ = true
  | [] => by
      constructor
      · intro h; exact ⟨[], rfl, h⟩
      · rintro ⟨bs, hlen, h⟩
        cases bs with
        | nil => exact h
        | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
  | v :: vs => by
      simp only [closeExVars]
      rw [qEval_ex_closeOne ρ v (lcQ_closeExVars hlc vs)]
      constructor
      · rintro ⟨b, hb⟩
        rw [qEval_closeExVars_iff (updateEnv ρ v b) hlc vs] at hb
        rcases hb with ⟨bs, hlen, hsat⟩
        exact ⟨b :: bs, by simp [hlen], hsat⟩
      · rintro ⟨bs, hlen, hsat⟩
        cases bs with
        | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
        | cons b bs' =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact ⟨b, (qEval_closeExVars_iff (updateEnv ρ v b) hlc vs).mpr ⟨bs', hlen, hsat⟩⟩

/-- Semantic evaluation of `closeVars vs φ`: true iff every Boolean vector `bs` satisfies `φ`. -/
theorem qEval_closeVars_iff (ρ : Nat → Bool) {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ vs : List Nat,
      qEval ρ (closeVars vs φ) = true ↔
        ∀ bs : List Bool, bs.length = vs.length →
          qEval (updateEnvList ρ vs bs) φ = true
  | [] => by
      constructor
      · intro h bs hlen
        cases bs with
        | nil => exact h
        | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
      · intro h; exact h [] rfl
  | v :: vs => by
      simp only [closeVars]
      rw [qEval_all_closeOne ρ v (lcQ_closeVars hlc vs)]
      constructor
      · intro h bs hlen
        cases bs with
        | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
        | cons b bs' =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            exact (qEval_closeVars_iff (updateEnv ρ v b) hlc vs).mp (h b) bs' hlen
      · intro h b
        exact (qEval_closeVars_iff (updateEnv ρ v b) hlc vs).mpr fun bs hlen =>
          h (b :: bs) (by simp [hlen])

/-- Upper bound strictly exceeding every free variable `fvar v` occurring in `φ`. -/
def maxFVarQ : QForm → Nat
  | .bot | .top | .bvar _ => 0
  | .fvar v => v + 1
  | .neg φ => maxFVarQ φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => Nat.max (maxFVarQ φ) (maxFVarQ ψ)
  | .ex body | .all body => maxFVarQ body

/-- Every free variable used by `φ` is strictly below `maxFVarQ φ`. -/
theorem lt_maxFVarQ_of_usesVarQ {q : Nat} :
    ∀ φ : QForm, usesVarQ q φ = true → q < maxFVarQ φ
  | .bot, h | .top, h | .bvar _, h => Bool.noConfusion h
  | .fvar v, h => by
      have heq : v = q := of_decide_eq_true h
      subst heq
      exact Nat.lt_succ_self v
  | .neg φ, h => lt_maxFVarQ_of_usesVarQ φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [usesVarQ, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ φ h1) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ ψ h2) (Nat.le_max_right _ _)
  | .ex body, h | .all body, h => lt_maxFVarQ_of_usesVarQ body h

/-- Any variable `q ≥ maxFVarQ φ` does not occur free in `φ`. -/
theorem usesVarQ_false_of_ge_maxFVarQ {q : Nat} {φ : QForm} (hq : maxFVarQ φ ≤ q) :
    usesVarQ q φ = false := by
  cases h : usesVarQ q φ with
  | false => rfl
  | true =>
      have hlt := lt_maxFVarQ_of_usesVarQ φ h
      omega

/-- Exact alpha-invariance for one `closeOne` step under a free-variable renaming `r`. -/
theorem closeOne_renameFVar_eq (v v' : Nat) (r : Nat → Nat) :
    ∀ (k : Nat) (φ : QForm),
      (∀ u, usesVarQ u φ = true → (u = v → r u = v') ∧ (u ≠ v → r u = u ∧ r u ≠ v')) →
      closeOne k v' (renameFVar r φ) = closeOne k v φ
  | _, .bot, _ | _, .top, _ | _, .bvar _, _ => rfl
  | k, .fvar u, hr => by
      have hu := hr u (by simp [usesVarQ])
      dsimp only [renameFVar, substFVar, closeOne]
      by_cases huv : u = v
      · subst huv
        simp only [hu.1 rfl, ↓reduceIte]
      · have hne := hu.2 huv
        have hne' : u ≠ v' := hne.1 ▸ hne.2
        simp only [huv, hne.1, hne', ↓reduceIte]
  | k, .neg φ, hr => congrArg QForm.neg (closeOne_renameFVar_eq v v' r k φ hr)
  | k, .and φ ψ, hr => by
      have h1 := closeOne_renameFVar_eq v v' r k φ (fun u hu =>
        hr u (by simp [usesVarQ, hu]))
      have h2 := closeOne_renameFVar_eq v v' r k ψ (fun u hu =>
        hr u (by simp [usesVarQ, hu]))
      exact congrArg₂ QForm.and h1 h2
  | k, .or φ ψ, hr => by
      have h1 := closeOne_renameFVar_eq v v' r k φ (fun u hu =>
        hr u (by simp [usesVarQ, hu]))
      have h2 := closeOne_renameFVar_eq v v' r k ψ (fun u hu =>
        hr u (by simp [usesVarQ, hu]))
      exact congrArg₂ QForm.or h1 h2
  | k, .imp φ ψ, hr => by
      have h1 := closeOne_renameFVar_eq v v' r k φ (fun u hu =>
        hr u (by simp [usesVarQ, hu]))
      have h2 := closeOne_renameFVar_eq v v' r k ψ (fun u hu =>
        hr u (by simp [usesVarQ, hu]))
      exact congrArg₂ QForm.imp h1 h2
  | k, .ex body, hr => congrArg QForm.ex (closeOne_renameFVar_eq v v' r (k + 1) body hr)
  | k, .all body, hr => congrArg QForm.all (closeOne_renameFVar_eq v v' r (k + 1) body hr)

/-- Pointwise evaluation agreement of `qEval` when assignments agree on all free variables of `φ`. -/
theorem evalQ_congr_env {ρ₁ ρ₂ : Nat → Bool} :
    ∀ (φ : QForm) (β : List Bool),
      (∀ u, usesVarQ u φ = true → ρ₁ u = ρ₂ u) →
      evalQ β ρ₁ φ = evalQ β ρ₂ φ
  | .bot, _, _ | .top, _, _ | .bvar _, _, _ => rfl
  | .fvar u, _, h => h u (by simp [usesVarQ])
  | .neg φ, β, h => congrArg Bool.not (evalQ_congr_env φ β h)
  | .and φ ψ, β, h =>
      congrArg₂ Bool.and
        (evalQ_congr_env φ β (fun u hu => h u (by simp [usesVarQ, hu])))
        (evalQ_congr_env ψ β (fun u hu => h u (by simp [usesVarQ, hu])))
  | .or φ ψ, β, h =>
      congrArg₂ Bool.or
        (evalQ_congr_env φ β (fun u hu => h u (by simp [usesVarQ, hu])))
        (evalQ_congr_env ψ β (fun u hu => h u (by simp [usesVarQ, hu])))
  | .imp φ ψ, β, h =>
      congrArg₂ (fun a b => !a || b)
        (evalQ_congr_env φ β (fun u hu => h u (by simp [usesVarQ, hu])))
        (evalQ_congr_env ψ β (fun u hu => h u (by simp [usesVarQ, hu])))
  | .ex body, β, h =>
      congrArg₂ Bool.or (evalQ_congr_env body (false :: β) h) (evalQ_congr_env body (true :: β) h)
  | .all body, β, h =>
      congrArg₂ Bool.and (evalQ_congr_env body (false :: β) h) (evalQ_congr_env body (true :: β) h)

/-- Top-level `qEval` congruence when two assignments agree on all free variables of `φ`. -/
theorem qEval_congr_env {ρ₁ ρ₂ : Nat → Bool} {φ : QForm}
    (h : ∀ u, usesVarQ u φ = true → ρ₁ u = ρ₂ u) :
    qEval ρ₁ φ = qEval ρ₂ φ :=
  evalQ_congr_env φ [] h

/-- `renameFVar` agrees when two renamings match on all free variables of `φ`. -/
theorem renameFVar_congr {r₁ r₂ : Nat → Nat} :
    ∀ φ : QForm, (∀ u, usesVarQ u φ = true → r₁ u = r₂ u) → renameFVar r₁ φ = renameFVar r₂ φ
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar u, h => congrArg QForm.fvar (h u (by simp [usesVarQ]))
  | .neg φ, h => congrArg QForm.neg (renameFVar_congr φ h)
  | .and φ ψ, h =>
      congrArg₂ QForm.and
        (renameFVar_congr φ (fun u hu => h u (by simp [usesVarQ, hu])))
        (renameFVar_congr ψ (fun u hu => h u (by simp [usesVarQ, hu])))
  | .or φ ψ, h =>
      congrArg₂ QForm.or
        (renameFVar_congr φ (fun u hu => h u (by simp [usesVarQ, hu])))
        (renameFVar_congr ψ (fun u hu => h u (by simp [usesVarQ, hu])))
  | .imp φ ψ, h =>
      congrArg₂ QForm.imp
        (renameFVar_congr φ (fun u hu => h u (by simp [usesVarQ, hu])))
        (renameFVar_congr ψ (fun u hu => h u (by simp [usesVarQ, hu])))
  | .ex body, h => congrArg QForm.ex (renameFVar_congr body h)
  | .all body, h => congrArg QForm.all (renameFVar_congr body h)

/-- `renameFVar` distributes over `closeOne` when `r` maps `v` to `v'` and maps other free vars
away from `v'`. -/
theorem renameFVar_closeOne (r : Nat → Nat) (v v' : Nat) :
    ∀ (k : Nat) (φ : QForm),
      (∀ u, usesVarQ u φ = true → (u = v → r u = v') ∧ (u ≠ v → r u ≠ v')) →
      renameFVar r (closeOne k v φ) = closeOne k v' (renameFVar r φ)
  | _, .bot, _ | _, .top, _ | _, .bvar _, _ => rfl
  | k, .fvar u, hr => by
      have hu := hr u (by simp [usesVarQ])
      dsimp only [closeOne, renameFVar, substFVar]
      by_cases huv : u = v
      · subst huv
        simp only [hu.1 rfl, ↓reduceIte, renameFVar, substFVar, closeOne]
      · have hne := hu.2 huv
        simp only [huv, hne, ↓reduceIte, renameFVar, substFVar, closeOne]
  | k, .neg φ, hr => congrArg QForm.neg (renameFVar_closeOne r v v' k φ hr)
  | k, .and φ ψ, hr =>
      congrArg₂ QForm.and
        (renameFVar_closeOne r v v' k φ (fun u hu => hr u (by simp [usesVarQ, hu])))
        (renameFVar_closeOne r v v' k ψ (fun u hu => hr u (by simp [usesVarQ, hu])))
  | k, .or φ ψ, hr =>
      congrArg₂ QForm.or
        (renameFVar_closeOne r v v' k φ (fun u hu => hr u (by simp [usesVarQ, hu])))
        (renameFVar_closeOne r v v' k ψ (fun u hu => hr u (by simp [usesVarQ, hu])))
  | k, .imp φ ψ, hr =>
      congrArg₂ QForm.imp
        (renameFVar_closeOne r v v' k φ (fun u hu => hr u (by simp [usesVarQ, hu])))
        (renameFVar_closeOne r v v' k ψ (fun u hu => hr u (by simp [usesVarQ, hu])))
  | k, .ex body, hr => congrArg QForm.ex (renameFVar_closeOne r v v' (k + 1) body hr)
  | k, .all body, hr => congrArg QForm.all (renameFVar_closeOne r v v' (k + 1) body hr)

/-- List of consecutive variable IDs `[base, base + 1, ..., base + n - 1]`. -/
def varRange (base n : Nat) : List Nat :=
  (List.range n).map (fun j => base + j)

/-- Length of `varRange base n` is `n`. -/
@[simp] theorem varRange_length (base n : Nat) : (varRange base n).length = n := by
  simp [varRange]

/-- Membership characterization for `varRange base n`. -/
theorem mem_varRange_iff {q base n : Nat} :
    q ∈ varRange base n ↔ base ≤ q ∧ q < base + n := by
  simp only [varRange, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨q - base, by omega, by omega⟩

/-- Head-cons unfolding of `varRange base (n + 1) = base :: varRange (base + 1) n`. -/
theorem varRange_succ (base n : Nat) : varRange base (n + 1) = base :: varRange (base + 1) n := by
  simp only [varRange, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  dsimp only [Function.comp]
  omega

/-- Shift-block renaming mapping `[b₁, b₁ + n)` to `[b₂, b₂ + n)` and fixing all other variables. -/
def shiftBlock (b₁ b₂ n : Nat) (u : Nat) : Nat :=
  if b₁ ≤ u ∧ u < b₁ + n then b₂ + (u - b₁) else u

/-- Identity renaming leaves any `QForm` unchanged. -/
theorem renameFVar_id : ∀ φ : QForm, renameFVar id φ = φ
  | .bot | .top | .fvar _ | .bvar _ => rfl
  | .neg φ => congrArg QForm.neg (renameFVar_id φ)
  | .and φ ψ => congrArg₂ QForm.and (renameFVar_id φ) (renameFVar_id ψ)
  | .or φ ψ => congrArg₂ QForm.or (renameFVar_id φ) (renameFVar_id ψ)
  | .imp φ ψ => congrArg₂ QForm.imp (renameFVar_id φ) (renameFVar_id ψ)
  | .ex body => congrArg QForm.ex (renameFVar_id body)
  | .all body => congrArg QForm.all (renameFVar_id body)

/-- Composition of two `renameFVar` renamings. -/
theorem renameFVar_comp (r₁ r₂ : Nat → Nat) :
    ∀ φ : QForm, renameFVar r₂ (renameFVar r₁ φ) = renameFVar (fun u => r₂ (r₁ u)) φ
  | .bot | .top | .fvar _ | .bvar _ => rfl
  | .neg φ => congrArg QForm.neg (renameFVar_comp r₁ r₂ φ)
  | .and φ ψ => congrArg₂ QForm.and (renameFVar_comp r₁ r₂ φ) (renameFVar_comp r₁ r₂ ψ)
  | .or φ ψ => congrArg₂ QForm.or (renameFVar_comp r₁ r₂ φ) (renameFVar_comp r₁ r₂ ψ)
  | .imp φ ψ => congrArg₂ QForm.imp (renameFVar_comp r₁ r₂ φ) (renameFVar_comp r₁ r₂ ψ)
  | .ex body => congrArg QForm.ex (renameFVar_comp r₁ r₂ body)
  | .all body => congrArg QForm.all (renameFVar_comp r₁ r₂ body)

/-- `usesVarQ` under `renameFVar`. -/
theorem usesVarQ_renameFVar_imp (r : Nat → Nat) {q : Nat} :
    ∀ φ : QForm, usesVarQ q (renameFVar r φ) = true → ∃ u, usesVarQ u φ = true ∧ r u = q
  | .bot, h | .top, h | .bvar _, h => Bool.noConfusion h
  | .fvar u, h => ⟨u, by simp [usesVarQ], of_decide_eq_true h⟩
  | .neg φ, h => usesVarQ_renameFVar_imp r φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [renameFVar, substFVar, usesVarQ, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · rcases usesVarQ_renameFVar_imp r φ h1 with ⟨u, hu, hr⟩
        exact ⟨u, by simp [usesVarQ, hu], hr⟩
      · rcases usesVarQ_renameFVar_imp r ψ h2 with ⟨u, hu, hr⟩
        exact ⟨u, by simp [usesVarQ, hu], hr⟩
  | .ex body, h | .all body, h => usesVarQ_renameFVar_imp r body h

/-- Polarity-indexed multi-variable closing (`true ↦ closeExVars`, `false ↦ closeVars`). -/
private def closePolVars (isEx : Bool) : List Nat → QForm → QForm
  | [], φ => φ
  | v :: vs, φ =>
      if isEx then .ex (closeOne 0 v (closePolVars isEx vs φ))
      else .all (closeOne 0 v (closePolVars isEx vs φ))

private theorem closePolVars_true (vs : List Nat) (φ : QForm) :
    closePolVars true vs φ = closeExVars vs φ := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [closePolVars, closeExVars, ↓reduceIte, ih]

private theorem closePolVars_false (vs : List Nat) (φ : QForm) :
    closePolVars false vs φ = closeVars vs φ := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [closePolVars, closeVars, Bool.false_eq_true, ↓reduceIte, ih]

private theorem usesVarQ_closePolVars_of_mem (isEx : Bool) {q : Nat} {φ : QForm}
    {vs : List Nat} (hm : q ∈ vs) : usesVarQ q (closePolVars isEx vs φ) = false := by
  cases isEx
  · rw [closePolVars_false]; exact usesVarQ_closeVars_of_mem hm
  · rw [closePolVars_true]; exact usesVarQ_closeExVars_of_mem hm

private theorem usesVarQ_closePolVars_of_not_mem (isEx : Bool) {q : Nat} {φ : QForm}
    {vs : List Nat} (hnm : q ∉ vs) : usesVarQ q (closePolVars isEx vs φ) = usesVarQ q φ := by
  cases isEx
  · rw [closePolVars_false]; exact usesVarQ_closeVars_of_not_mem hnm
  · rw [closePolVars_true]; exact usesVarQ_closeExVars_of_not_mem hnm

/-- Helper: alpha-invariance of `closePolVars` when `vs₁` and `vs₂` are disjoint. -/
private theorem closePolVars_rename_disjoint_eq (isEx : Bool) :
    ∀ (vs₁ vs₂ : List Nat) (r : Nat → Nat) (φ : QForm) (hlen : vs₁.length = vs₂.length),
      vs₁.Nodup →
      vs₂.Nodup →
      (∀ x ∈ vs₁, x ∉ vs₂) →
      (∀ i (hi : i < vs₁.length), r (vs₁[i]'hi) = vs₂[i]'(hlen ▸ hi)) →
      (∀ u, usesVarQ u φ = true → u ∉ vs₁ → r u = u ∧ u ∉ vs₂) →
      closePolVars isEx vs₂ (renameFVar r φ) = closePolVars isEx vs₁ φ
  | [], [], r, φ, _, _, _, _, _, hfix => by
      simp only [closePolVars]
      have h1 : renameFVar r φ = renameFVar id φ :=
        renameFVar_congr φ (fun u hu => (hfix u hu (List.not_mem_nil)).1)
      rw [h1, renameFVar_id]
  | [], _ :: _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _, _ => by simp at hlen
  | v₁ :: rest₁, v₂ :: rest₂, r, φ, hlen, hnd₁, hnd₂, hdisj, hmap, hfix => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnd₁ hnd₂
      have hv : r v₁ = v₂ := hmap 0 (Nat.zero_lt_succ _)
      have hv1_not_rest2 : v₁ ∉ rest₂ := fun hm =>
        hdisj v₁ List.mem_cons_self (List.mem_cons_of_mem v₂ hm)
      let rRest : Nat → Nat := fun u => if u = v₁ then v₁ else r u
      let rHead : Nat → Nat := fun u => if u = v₁ then v₂ else u
      have hcomp : renameFVar r φ = renameFVar rHead (renameFVar rRest φ) := by
        rw [renameFVar_comp]
        apply renameFVar_congr
        intro u hu
        dsimp only [rHead, rRest]
        by_cases huv : u = v₁
        · subst huv; simp [hv]
        · simp only [huv, ↓reduceIte]
          have hne : r u ≠ v₁ := by
            by_cases hmem : u ∈ rest₁
            · rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
              have heq := hmap (i + 1) (Nat.succ_lt_succ hi)
              simp only [List.getElem_cons_succ] at heq
              rw [heq]
              exact fun hc => hv1_not_rest2 (hc ▸ List.getElem_mem (by omega))
            · have hf := hfix u hu (by simp [huv, hmem])
              rw [hf.1]; exact huv
          simp [hne]
      have hih : closePolVars isEx rest₂ (renameFVar rRest φ) = closePolVars isEx rest₁ φ := by
        apply closePolVars_rename_disjoint_eq isEx rest₁ rest₂ rRest φ hlen hnd₁.2 hnd₂.2
        · intro x hx hm
          exact hdisj x (List.mem_cons_of_mem v₁ hx) (List.mem_cons_of_mem v₂ hm)
        · intro i hi
          have hne : rest₁[i] ≠ v₁ := fun hc => hnd₁.1 (hc ▸ List.getElem_mem hi)
          dsimp only [rRest]
          simp only [hne, ↓reduceIte]
          have heq := hmap (i + 1) (Nat.succ_lt_succ hi)
          simpa only [List.getElem_cons_succ] using heq
        · intro u hu hnm
          dsimp only [rRest]
          by_cases huv : u = v₁
          · subst huv; simp [hv1_not_rest2]
          · simp only [huv, ↓reduceIte]
            have hf := hfix u hu (by simp [huv, hnm])
            exact ⟨hf.1, fun hm => hf.2 (List.mem_cons_of_mem v₂ hm)⟩
      have hcomm : closePolVars isEx rest₂ (renameFVar rHead (renameFVar rRest φ)) =
          renameFVar rHead (closePolVars isEx rest₂ (renameFVar rRest φ)) := by
        have hstep : ∀ (ws : List Nat) (ψ : QForm),
            v₁ ∉ ws → v₂ ∉ ws →
            closePolVars isEx ws (renameFVar rHead ψ) = renameFVar rHead (closePolVars isEx ws ψ) := by
          intro ws
          induction ws with
          | nil => intro _ _ _; rfl
          | cons w ws ih =>
              intro ψ h1 h2
              have hw1 : w ≠ v₁ := fun hc => h1 (hc ▸ List.mem_cons_self)
              have hw2 : w ≠ v₂ := fun hc => h2 (hc ▸ List.mem_cons_self)
              have hcl : renameFVar rHead (closeOne 0 w (closePolVars isEx ws ψ)) =
                  closeOne 0 w (renameFVar rHead (closePolVars isEx ws ψ)) := by
                apply renameFVar_closeOne rHead w w 0 (closePolVars isEx ws ψ)
                intro u _
                dsimp only [rHead]
                constructor
                · intro huw; subst huw; simp [hw1]
                · intro huw; split
                  · exact hw2.symm
                  · exact huw
              have hih' := ih ψ (fun hm => h1 (List.mem_cons_of_mem w hm))
                (fun hm => h2 (List.mem_cons_of_mem w hm))
              cases isEx
              · simp only [closePolVars, Bool.false_eq_true, ↓reduceIte]
                rw [hih', ← hcl]; rfl
              · simp only [closePolVars, ↓reduceIte]
                rw [hih', ← hcl]; rfl
        exact hstep rest₂ (renameFVar rRest φ) hv1_not_rest2 hnd₂.1
      have hlast : closeOne 0 v₂ (renameFVar rHead (closePolVars isEx rest₁ φ)) =
          closeOne 0 v₁ (closePolVars isEx rest₁ φ) := by
        apply closeOne_renameFVar_eq v₁ v₂ rHead 0 (closePolVars isEx rest₁ φ)
        intro u hu
        dsimp only [rHead]
        constructor
        · intro huv; simp [huv]
        · intro huv
          simp only [huv, ↓reduceIte, true_and]
          have hnm : u ∉ rest₁ := fun hm => by
            rw [usesVarQ_closePolVars_of_mem isEx hm] at hu; exact Bool.noConfusion hu
          rw [usesVarQ_closePolVars_of_not_mem isEx hnm] at hu
          have hf := hfix u hu (by simp [huv, hnm])
          exact fun hc => hf.2 (hc ▸ List.mem_cons_self)
      cases isEx <;> simp only [closePolVars, Bool.false_eq_true, ↓reduceIte] <;>
        rw [hcomp, hcomm, hih, hlast]

/-- `varRange base n` has no duplicate elements. -/
theorem nodup_varRange (base n : Nat) : (varRange base n).Nodup := by
  induction n generalizing base with
  | zero => simp [varRange]
  | succ k ih =>
      rw [varRange_succ, List.nodup_cons]
      refine ⟨fun hm => ?_, ih (base + 1)⟩
      have := mem_varRange_iff.mp hm
      omega

/-- Indexing into `varRange base n`. -/
theorem getElem_varRange (base n i : Nat) (hi : i < (varRange base n).length) :
    getElem (varRange base n) i hi = base + i := by
  simp only [varRange, List.getElem_map, List.getElem_range]

private theorem closePolVars_shiftBlock_eq (isEx : Bool) (b₁ b₂ n : Nat) (φ : QForm)
    (h1 : ∀ u, usesVarQ u φ = true → u < b₁ ∨ (b₁ ≤ u ∧ u < b₁ + n))
    (h2 : ∀ u, usesVarQ u φ = true → u < b₁ → u < b₂) :
    closePolVars isEx (varRange b₂ n) (renameFVar (shiftBlock b₁ b₂ n) φ) =
      closePolVars isEx (varRange b₁ n) φ := by
  let b₃ := maxFVarQ φ + (b₁ + n) + (b₂ + n) + 1
  have h13 : closePolVars isEx (varRange b₃ n) (renameFVar (shiftBlock b₁ b₃ n) φ) =
      closePolVars isEx (varRange b₁ n) φ := by
    apply closePolVars_rename_disjoint_eq isEx (varRange b₁ n) (varRange b₃ n)
      (shiftBlock b₁ b₃ n) φ (by simp) (nodup_varRange b₁ n) (nodup_varRange b₃ n)
    · intro x hx hm
      have h1x := mem_varRange_iff.mp hx
      have h3x := mem_varRange_iff.mp hm
      omega
    · intro i hi
      rw [getElem_varRange, getElem_varRange]
      have hilt : i < n := by simp at hi; exact hi
      dsimp only [shiftBlock]
      have hc : b₁ ≤ b₁ + i ∧ b₁ + i < b₁ + n := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    · intro u hu hnm
      have hlt : u < b₁ := by
        rcases h1 u hu with hl | hr
        · exact hl
        · exact absurd (mem_varRange_iff.mpr hr) hnm
      dsimp only [shiftBlock]
      have hnc : ¬(b₁ ≤ u ∧ u < b₁ + n) := by omega
      simp only [hnc, ↓reduceIte, true_and]
      intro hm
      have h3u := mem_varRange_iff.mp hm
      omega
  have h23 : closePolVars isEx (varRange b₃ n) (renameFVar (shiftBlock b₂ b₃ n)
      (renameFVar (shiftBlock b₁ b₂ n) φ)) =
      closePolVars isEx (varRange b₂ n) (renameFVar (shiftBlock b₁ b₂ n) φ) := by
    apply closePolVars_rename_disjoint_eq isEx (varRange b₂ n) (varRange b₃ n)
      (shiftBlock b₂ b₃ n) (renameFVar (shiftBlock b₁ b₂ n) φ) (by simp)
      (nodup_varRange b₂ n) (nodup_varRange b₃ n)
    · intro x hx hm
      have h2x := mem_varRange_iff.mp hx
      have h3x := mem_varRange_iff.mp hm
      omega
    · intro i hi
      rw [getElem_varRange, getElem_varRange]
      have hilt : i < n := by simp at hi; exact hi
      dsimp only [shiftBlock]
      have hc : b₂ ≤ b₂ + i ∧ b₂ + i < b₂ + n := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    · intro u hu hnm
      rcases usesVarQ_renameFVar_imp (shiftBlock b₁ b₂ n) φ hu with ⟨w, hw, rfl⟩
      have hwlt : w < b₁ := by
        rcases h1 w hw with hl | hr
        · exact hl
        · exfalso; apply hnm
          dsimp only [shiftBlock]
          simp only [hr, and_self, ↓reduceIte]
          exact mem_varRange_iff.mpr ⟨Nat.le_add_right _ _, by omega⟩
      have hwb2 : w < b₂ := h2 w hw hwlt
      have heq : shiftBlock b₁ b₂ n w = w := by
        dsimp only [shiftBlock]; have : ¬(b₁ ≤ w ∧ w < b₁ + n) := by omega
        simp [this]
      rw [heq]
      dsimp only [shiftBlock]
      have hnc : ¬(b₂ ≤ w ∧ w < b₂ + n) := by omega
      simp only [hnc, ↓reduceIte, true_and]
      intro hm
      have h3w := mem_varRange_iff.mp hm
      have hwf := lt_maxFVarQ_of_usesVarQ φ hw
      omega
  have hcomp : renameFVar (shiftBlock b₂ b₃ n) (renameFVar (shiftBlock b₁ b₂ n) φ) =
      renameFVar (shiftBlock b₁ b₃ n) φ := by
    rw [renameFVar_comp]
    apply renameFVar_congr
    intro u hu
    rcases h1 u hu with hl | hr
    · have hu2 : u < b₂ := h2 u hu hl
      dsimp only [shiftBlock]
      have hc1 : ¬(b₁ ≤ u ∧ u < b₁ + n) := by omega
      have hc2 : ¬(b₂ ≤ u ∧ u < b₂ + n) := by omega
      simp [hc1, hc2]
    · dsimp only [shiftBlock]
      have hc2 : b₂ ≤ b₂ + (u - b₁) ∧ b₂ + (u - b₁) < b₂ + n := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hr, hc2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [← h23, hcomp, h13]

/-- Alpha-invariance of `closeExVars (varRange b n)` under shifting any fresh block `b₁ → b₂`. -/
theorem closeExVars_shiftBlock_eq (b₁ b₂ n : Nat) (φ : QForm)
    (h1 : ∀ u, usesVarQ u φ = true → u < b₁ ∨ (b₁ ≤ u ∧ u < b₁ + n))
    (h2 : ∀ u, usesVarQ u φ = true → u < b₁ → u < b₂) :
    closeExVars (varRange b₂ n) (renameFVar (shiftBlock b₁ b₂ n) φ) =
      closeExVars (varRange b₁ n) φ := by
  simpa only [closePolVars_true] using closePolVars_shiftBlock_eq true b₁ b₂ n φ h1 h2

/-- Alpha-invariance of `closeVars (varRange b n)` under shifting any fresh block `b₁ → b₂`. -/
theorem closeVars_shiftBlock_eq (b₁ b₂ n : Nat) (φ : QForm)
    (h1 : ∀ u, usesVarQ u φ = true → u < b₁ ∨ (b₁ ≤ u ∧ u < b₁ + n))
    (h2 : ∀ u, usesVarQ u φ = true → u < b₁ → u < b₂) :
    closeVars (varRange b₂ n) (renameFVar (shiftBlock b₁ b₂ n) φ) =
      closeVars (varRange b₁ n) φ := by
  simpa only [closePolVars_false] using closePolVars_shiftBlock_eq false b₁ b₂ n φ h1 h2

/-! ### Bit-Vector Encodings & First-Order Environment Mapping -/

/-- Constant `w`-bit vector encoding natural number `x` in LSB-first binary. -/
def bvConst (w x : Nat) : BitVecQ w :=
  fun j => if x.testBit j.val then .top else .bot

/-- `bvConst w x` is quantifier-free. -/
theorem bitVecQFree_bvConst (w x : Nat) : BitVecQFree (bvConst w x) := fun j => by
  dsimp only [bvConst]
  split <;> rfl

/-- Every coordinate of `bvConst w x` has `qSize = 1`. -/
theorem qSize_bvConst (w x : Nat) (j : Fin w) : qSize (bvConst w x j) = 1 := by
  dsimp only [bvConst]
  split <;> rfl

/-- `bvConst w x` uses no free variables. -/
theorem usesVarQ_bvConst (q w x : Nat) (j : Fin w) : usesVarQ q (bvConst w x j) = false := by
  dsimp only [bvConst]
  split <;> rfl

/-- `w`-bit vector of consecutive free variables `[base, ..., base + w - 1]`. -/
def bvFVars (base w : Nat) : BitVecQ w :=
  fun j => .fvar (base + j.val)

/-- `bvFVars base w` is quantifier-free. -/
theorem bitVecQFree_bvFVars (base w : Nat) : BitVecQFree (bvFVars base w) := fun _ => rfl

/-- Every coordinate of `bvFVars base w` has `qSize = 1`. -/
theorem qSize_bvFVars (base w : Nat) (j : Fin w) : qSize (bvFVars base w j) = 1 := rfl

/-- Zero-pad (or truncate) a bit-vector `v : BitVecQ n` to width `w`. -/
def bvPad (w : Nat) {n : Nat} (v : BitVecQ n) : BitVecQ w :=
  fun j => if h : j.val < n then v ⟨j.val, h⟩ else .bot

/-- `bvPad` preserves quantifier-freeness. -/
theorem bitVecQFree_bvPad (w : Nat) {n : Nat} {v : BitVecQ n} (hv : BitVecQFree v) :
    BitVecQFree (bvPad w v) := fun j => by
  dsimp only [bvPad]
  split
  · exact hv _
  · rfl

/-- Bitwise right-shift by `k` positions (`⌊v / 2^k⌋`), padding high bits with `⊥`. -/
def bvShiftRight (k : Nat) {n : Nat} (v : BitVecQ n) : BitVecQ n :=
  fun j => if h : j.val + k < n then v ⟨j.val + k, h⟩ else .bot

/-- Exact bit extraction of `bvEval`: bit `j` of `bvEval ρ v` is `qEval ρ (v j)` for `j < n`. -/
theorem testBit_bvEval (ρ : Nat → Bool) :
    ∀ {n : Nat} (v : BitVecQ n) (j : Nat),
      (bvEval ρ v).testBit j = if h : j < n then qEval ρ (v ⟨j, h⟩) else false
  | 0, _, j => by
      simp only [bvEval, Nat.zero_testBit, Nat.not_lt_zero, ↓reduceDIte]
  | k + 1, v, j => by
      have ih := testBit_bvEval ρ (fun i : Fin k => v i.succ)
      cases j with
      | zero =>
          simp only [bvEval, Nat.zero_lt_succ, ↓reduceDIte, Nat.testBit_zero]
          cases h0 : qEval ρ (v 0) <;> simp [h0, Nat.add_mul_mod_self_left]
      | succ j' =>
          simp only [bvEval, Nat.testBit_succ]
          have hdiv : ((if qEval ρ (v 0) = true then 1 else 0) +
              2 * bvEval ρ (fun i : Fin k => v i.succ)) / 2 =
              bvEval ρ (fun i : Fin k => v i.succ) := by
            cases qEval ρ (v 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]; omega
          rw [hdiv, ih j']
          by_cases hj : j' < k
          · have hj' : j' + 1 < k + 1 := Nat.succ_lt_succ hj
            simp only [hj, hj', ↓reduceDIte]
            rfl
          · have hj' : ¬(j' + 1 < k + 1) := by omega
            simp only [hj, hj', ↓reduceDIte]

/-- Bitwise extensionality for `bvEval`: two vectors with identical bit evaluations evaluate to
the same natural number (even across different widths, if extra high bits are `false`). -/
theorem bvEval_eq_of_testBit {ρ₁ ρ₂ : Nat → Bool} {n₁ n₂ : Nat}
    {u : BitVecQ n₁} {v : BitVecQ n₂}
    (h : ∀ j : Nat,
      (if h₁ : j < n₁ then qEval ρ₁ (u ⟨j, h₁⟩) else false) =
      (if h₂ : j < n₂ then qEval ρ₂ (v ⟨j, h₂⟩) else false)) :
    bvEval ρ₁ u = bvEval ρ₂ v := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bvEval, testBit_bvEval]
  exact h j

/-- Semantic evaluation of `bvConst w x` equals `x` whenever `bitLen x ≤ w`. -/
theorem bvEval_bvConst (ρ : Nat → Bool) {w x : Nat} (hx : bitLen x ≤ w) :
    bvEval ρ (bvConst w x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bvEval]
  by_cases hj : j < w
  · simp only [hj, ↓reduceDIte, bvConst]
    cases x.testBit j <;> rfl
  · simp only [hj, ↓reduceDIte]
    symm
    apply Nat.testBit_eq_false_of_lt
    have hlt : x < 2 ^ w := bitLen_le_iff_lt_two_pow.mp hx
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))

/-- Zero-padding to `w ≥ n` preserves `bvEval`. -/
theorem bvEval_bvPad (ρ : Nat → Bool) {n w : Nat} (hnw : n ≤ w) (v : BitVecQ n) :
    bvEval ρ (bvPad w v) = bvEval ρ v := by
  apply bvEval_eq_of_testBit
  intro j
  by_cases hj : j < n
  · have hjw : j < w := Nat.lt_of_lt_of_le hj hnw
    simp only [hj, hjw, ↓reduceDIte, bvPad]
  · by_cases hjw : j < w
    · simp only [hj, hjw, ↓reduceDIte, bvPad]; rfl
    · simp only [hj, hjw, ↓reduceDIte]

/-- Right-shifting by `k` computes integer division by `2 ^ k`. -/
theorem bvEval_bvShiftRight (ρ : Nat → Bool) (k : Nat) {n : Nat} (v : BitVecQ n) :
    bvEval ρ (bvShiftRight k v) = bvEval ρ v / 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bvEval, Nat.testBit_div_two_pow, testBit_bvEval]
  by_cases hjk : j + k < n
  · have hj : j < n := by omega
    simp only [hj, hjk, ↓reduceDIte, bvShiftRight]
  · by_cases hj : j < n
    · simp only [hj, hjk, ↓reduceDIte, bvShiftRight]; rfl
    · simp only [hj, hjk, ↓reduceDIte]

/-- Pointwise evaluation of `updateEnvList` on `varRange base n`. -/
theorem updateEnvList_varRange (ρ : Nat → Bool) (base : Nat) :
    ∀ (n : Nat) (bs : List Bool) (hlen : bs.length = n) (u : Nat),
      updateEnvList ρ (varRange base n) bs u =
        if h : base ≤ u ∧ u < base + n then bs[u - base]'(by omega) else ρ u
  | 0, [], _, u => by
      simp only [varRange, List.range_zero, List.map_nil, updateEnvList]
      have hc : ¬(base ≤ u ∧ u < base + 0) := by omega
      simp [hc]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | _ + 1, [], hlen, _ => by simp at hlen
  | k + 1, b :: bs, hlen, u => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [varRange_succ, updateEnvList,
        updateEnvList_varRange (updateEnv ρ base b) (base + 1) k bs hlen u]
      by_cases hhi : base + 1 ≤ u ∧ u < base + 1 + k
      · have hall : base ≤ u ∧ u < base + (k + 1) := ⟨by omega, by omega⟩
        simp only [hhi, hall, and_self, ↓reduceDIte]
        have hsub : u - base = (u - (base + 1)) + 1 := by omega
        simp only [hsub, List.getElem_cons_succ]
      · by_cases heq : u = base
        · subst heq
          have hall : u ≤ u ∧ u < u + (k + 1) := ⟨Nat.le_refl _, by omega⟩
          simp only [hhi, hall, and_self, ↓reduceDIte, updateEnv_self, Nat.sub_self,
            List.getElem_cons_zero]
        · have hall : ¬(base ≤ u ∧ u < base + (k + 1)) := by omega
          simp only [hhi, hall, ↓reduceDIte, updateEnv_ne ρ heq]

/-- Extract the `w`-bit LSB-first Boolean list of natural number `y`. -/
def natToBitList (w y : Nat) : List Bool :=
  (List.range w).map (fun j => y.testBit j)

/-- Length of `natToBitList w y` is `w`. -/
@[simp] theorem natToBitList_length (w y : Nat) : (natToBitList w y).length = w := by
  simp [natToBitList]

/-- Indexing into `natToBitList w y`. -/
theorem getElem_natToBitList (w y i : Nat) (hi : i < (natToBitList w y).length) :
    getElem (natToBitList w y) i hi = y.testBit i := by
  simp only [natToBitList, List.getElem_map, List.getElem_range]

/-- Evaluating `bvFVars base w` under `updateEnvList ρ (varRange base w) (natToBitList w y)` yields
`y` whenever `bitLen y ≤ w`. -/
theorem bvEval_bvFVars_update_nat (ρ : Nat → Bool) (base w y : Nat) (hy : bitLen y ≤ w) :
    bvEval (updateEnvList ρ (varRange base w) (natToBitList w y)) (bvFVars base w) = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bvEval]
  by_cases hj : j < w
  · simp only [hj, ↓reduceDIte, bvFVars, qEval, evalQ]
    rw [updateEnvList_varRange ρ base w (natToBitList w y) (natToBitList_length w y)]
    have hc : base ≤ base + j ∧ base + j < base + w := ⟨Nat.le_add_right _ _, by omega⟩
    simp only [hc, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact getElem_natToBitList w y j (by simp [hj])
  · simp only [hj, ↓reduceDIte]
    symm
    apply Nat.testBit_eq_false_of_lt
    have hlt : y < 2 ^ w := bitLen_le_iff_lt_two_pow.mp hy
    exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))

/-- Maximum bit-bound across a context `m : Fin ctx → Nat`. -/
def maxBitBound : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat
  | 0, _ => 0
  | _ + 1, m => Nat.max (m 0) (maxBitBound (fun i => m i.succ))

/-- Every variable's bound `m i` is at most `maxBitBound m`. -/
theorem le_maxBitBound : ∀ {ctx : Nat} (m : Fin ctx → Nat) (i : Fin ctx),
    m i ≤ maxBitBound m
  | 0, _, i => Fin.elim0 i
  | _ + 1, m, i => by
      cases i using Fin.cases with
      | zero => exact Nat.le_max_left _ _
      | succ j => exact Nat.le_trans (le_maxBitBound (fun k => m k.succ) j) (Nat.le_max_right _ _)

/-- `maxBitBound m ≤ B` iff every `m i ≤ B`. -/
theorem maxBitBound_le : ∀ {ctx : Nat} {m : Fin ctx → Nat} {B : Nat},
    (∀ i : Fin ctx, m i ≤ B) → maxBitBound m ≤ B
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, _, _, h => Nat.max_le.mpr ⟨h 0, maxBitBound_le (fun j => h j.succ)⟩

/-- Monotonicity of `maxBitBound`. -/
theorem maxBitBound_mono {ctx : Nat} {m₁ m₂ : Fin ctx → Nat} (h : ∀ i, m₁ i ≤ m₂ i) :
    maxBitBound m₁ ≤ maxBitBound m₂ :=
  maxBitBound_le (fun i => Nat.le_trans (h i) (le_maxBitBound m₂ i))

/-- Prepend a new variable bit-bound `w` at index `0`. -/
def consBounds {ctx : Nat} (w : Nat) (m : Fin ctx → Nat) : Fin (ctx + 1) → Nat :=
  Fin.cases w m

/-- `maxBitBound (consBounds w m) = Nat.max w (maxBitBound m)`. -/
@[simp] theorem maxBitBound_consBounds {ctx : Nat} (w : Nat) (m : Fin ctx → Nat) :
    maxBitBound (consBounds w m) = Nat.max w (maxBitBound m) := rfl

/-- Prepend a new bit-vector `v : BitVecQ w` at index `0` of a dependent variable environment. -/
def consBitVec {ctx w : Nat} {m : Fin ctx → Nat}
    (v : BitVecQ w) (env : ∀ i : Fin ctx, BitVecQ (m i)) :
    ∀ i : Fin (ctx + 1), BitVecQ (consBounds w m i) :=
  fun i => Fin.cases (motive := fun j => BitVecQ (consBounds w m j)) v env i

/-- Total number of bit variables allocated for `m : Fin ctx → Nat`. -/
def totalBits : ∀ {ctx : Nat}, (Fin ctx → Nat) → Nat
  | 0, _ => 0
  | _ + 1, m => m 0 + totalBits (fun i => m i.succ)

/-- Starting free-variable index of variable `i` in the canonical flat bit-vector layout. -/
def varOffset : ∀ {ctx : Nat}, (Fin ctx → Nat) → Fin ctx → Nat
  | 0, _, i => Fin.elim0 i
  | _ + 1, m, i => Fin.cases 0 (fun j => m 0 + varOffset (fun k => m k.succ) j) i

/-- Every bit slot `[varOffset m i, varOffset m i + m i)` stays strictly below `totalBits m`. -/
theorem varOffset_add_le_totalBits :
    ∀ {ctx : Nat} (m : Fin ctx → Nat) (i : Fin ctx),
      varOffset m i + m i ≤ totalBits m
  | 0, _, i => Fin.elim0 i
  | _ + 1, m, i => by
      cases i using Fin.cases with
      | zero =>
          simp only [varOffset, Fin.cases_zero, Nat.zero_add, totalBits]
          exact Nat.le_add_right _ _
      | succ j =>
          simp only [varOffset, Fin.cases_succ, totalBits]
          have ih := varOffset_add_le_totalBits (fun k => m k.succ) j
          omega

/-- Canonical standard free-variable bit-vector environment for context `ctx` and bounds `m`. -/
def stdVarEnv {ctx : Nat} (m : Fin ctx → Nat) : ∀ i : Fin ctx, BitVecQ (m i) :=
  fun i => bvFVars (varOffset m i) (m i)

/-- Every vector in `stdVarEnv m` is quantifier-free. -/
theorem bitVecQFree_stdVarEnv {ctx : Nat} (m : Fin ctx → Nat) (i : Fin ctx) :
    BitVecQFree (stdVarEnv m i) :=
  bitVecQFree_bvFVars (varOffset m i) (m i)

/-- Encode a standard-model environment `ρ : Fin ctx → Nat` into a Boolean assignment matching
`stdVarEnv m`. -/
def encodeEnvBits : ∀ {ctx : Nat}, (Fin ctx → Nat) → (Fin ctx → Nat) → (Nat → Bool)
  | 0, _, _ => fun _ => false
  | _ + 1, m, ρ => fun u =>
      if u < m 0 then (ρ 0).testBit u
      else encodeEnvBits (fun i => m i.succ) (fun i => ρ i.succ) (u - m 0)

/-- Evaluating `stdVarEnv m i` under `encodeEnvBits m ρ` recovers `ρ i` exactly whenever
`bitLen (ρ i) ≤ m i`. -/
theorem bvEval_stdVarEnv_encodeEnvBits :
    ∀ {ctx : Nat} (m : Fin ctx → Nat) (ρ : Fin ctx → Nat),
      (∀ i : Fin ctx, bitLen (ρ i) ≤ m i) →
      ∀ i : Fin ctx, bvEval (encodeEnvBits m ρ) (stdVarEnv m i) = ρ i
  | 0, _, _, _, i => Fin.elim0 i
  | _ + 1, m, ρ, hρ, i => by
      cases i using Fin.cases with
      | zero =>
          apply Nat.eq_of_testBit_eq
          intro j
          rw [testBit_bvEval]
          by_cases hj : j < m 0
          · simp only [hj, ↓reduceDIte, ↓reduceIte, stdVarEnv, bvFVars, varOffset, Fin.cases_zero,
              Nat.zero_add, qEval, evalQ, encodeEnvBits]
          · simp only [hj, ↓reduceDIte]
            symm
            apply Nat.testBit_eq_false_of_lt
            have hlt : ρ 0 < 2 ^ m 0 := bitLen_le_iff_lt_two_pow.mp (hρ 0)
            exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))
      | succ k =>
          have ih := bvEval_stdVarEnv_encodeEnvBits (fun r => m r.succ) (fun r => ρ r.succ)
            (fun r => hρ r.succ) k
          rw [← ih]
          apply bvEval_eq_of_testBit
          intro j
          by_cases hj : j < m k.succ
          · simp only [hj, ↓reduceDIte, stdVarEnv, bvFVars, varOffset, Fin.cases_succ,
              qEval, evalQ, encodeEnvBits]
            have hge : ¬(m 0 + varOffset (fun r => m r.succ) k + j < m 0) := by omega
            have hsub : m 0 + varOffset (fun r => m r.succ) k + j - m 0 =
                varOffset (fun r => m r.succ) k + j := by omega
            simp only [hge, ↓reduceIte, hsub]
          · simp only [hj, ↓reduceDIte]

/-- Strict upper bound on all free variable indices appearing in a bit-vector `v : BitVecQ w`. -/
def maxFVarBitVec : ∀ {w : Nat}, BitVecQ w → Nat
  | 0, _ => 0
  | _ + 1, v => Nat.max (maxFVarQ (v 0)) (maxFVarBitVec (fun j => v j.succ))

/-- Every free variable used in `v j` is strictly below `maxFVarBitVec v`. -/
theorem lt_maxFVarBitVec {w : Nat} (v : BitVecQ w) (j : Fin w) {q : Nat}
    (hq : usesVarQ q (v j) = true) : q < maxFVarBitVec v := by
  induction w with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      cases j using Fin.cases with
      | zero =>
          exact Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ (v 0) hq) (Nat.le_max_left _ _)
      | succ j' =>
          exact Nat.lt_of_lt_of_le (ih (fun r => v r.succ) j' hq) (Nat.le_max_right _ _)

/-- Strict upper bound on all free variable indices appearing in a context environment `env`. -/
def envMaxFVar : ∀ {ctx : Nat} (m : Fin ctx → Nat), (∀ i : Fin ctx, BitVecQ (m i)) → Nat
  | 0, _, _ => 0
  | _ + 1, m, env => Nat.max (maxFVarBitVec (env 0)) (envMaxFVar (fun i => m i.succ) (fun i => env i.succ))

/-- Every free variable used in `env i j` is strictly below `envMaxFVar m env`. -/
theorem lt_envMaxFVar :
    ∀ {ctx : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
      (i : Fin ctx) (j : Fin (m i)) {q : Nat},
      usesVarQ q (env i j) = true → q < envMaxFVar m env
  | 0, _, _, i, _, _, _ => Fin.elim0 i
  | _ + 1, m, env, i, j, _, hq => by
      cases i using Fin.cases with
      | zero =>
          exact Nat.lt_of_lt_of_le (lt_maxFVarBitVec (env 0) j hq) (Nat.le_max_left _ _)
      | succ i' =>
          exact Nat.lt_of_lt_of_le
            (lt_envMaxFVar (fun r => m r.succ) (fun r => env r.succ) i' j hq)
            (Nat.le_max_right _ _)

/-- Maximum `qSize` of any bit formula in `v : BitVecQ w` (at least `1`). -/
def maxQSizeBitVec : ∀ {w : Nat}, BitVecQ w → Nat
  | 0, _ => 1
  | _ + 1, v => Nat.max (qSize (v 0)) (maxQSizeBitVec (fun j => v j.succ))

/-- Every coordinate `v j` has `qSize (v j) ≤ maxQSizeBitVec v`. -/
theorem qSize_le_maxQSizeBitVec :
    ∀ {w : Nat} (v : BitVecQ w) (j : Fin w), qSize (v j) ≤ maxQSizeBitVec v
  | 0, _, j => Fin.elim0 j
  | _ + 1, v, j => by
      cases j using Fin.cases with
      | zero => exact Nat.le_max_left _ _
      | succ j' => exact Nat.le_trans (qSize_le_maxQSizeBitVec (fun r => v r.succ) j') (Nat.le_max_right _ _)

/-- Every `maxQSizeBitVec v` is at least `1`. -/
theorem one_le_maxQSizeBitVec : ∀ {w : Nat} (v : BitVecQ w), 1 ≤ maxQSizeBitVec v
  | 0, _ => Nat.le_refl 1
  | _ + 1, v => Nat.le_trans (qSize_pos (v 0)) (Nat.le_max_left _ _)

/-- `maxQSizeBitVec` of a size-1 vector (`bvConst` or `bvFVars`) is `1`. -/
theorem maxQSizeBitVec_le_of_all {w B : Nat} (hB : 1 ≤ B) (v : BitVecQ w)
    (h : ∀ j : Fin w, qSize (v j) ≤ B) : maxQSizeBitVec v ≤ B := by
  induction w with
  | zero => exact hB
  | succ k ih => exact Nat.max_le.mpr ⟨h 0, ih (fun r => v r.succ) (fun r => h r.succ)⟩

/-- Maximum `qSize` of any bit formula in `env` (at least `1`). -/
def envMaxQSize : ∀ {ctx : Nat} (m : Fin ctx → Nat), (∀ i : Fin ctx, BitVecQ (m i)) → Nat
  | 0, _, _ => 1
  | _ + 1, m, env =>
      Nat.max (maxQSizeBitVec (env 0)) (envMaxQSize (fun i => m i.succ) (fun i => env i.succ))

/-- Every bit formula `env i j` has `qSize (env i j) ≤ envMaxQSize m env`. -/
theorem qSize_le_envMaxQSize :
    ∀ {ctx : Nat} (m : Fin ctx → Nat) (env : ∀ i : Fin ctx, BitVecQ (m i))
      (i : Fin ctx) (j : Fin (m i)), qSize (env i j) ≤ envMaxQSize m env
  | 0, _, _, i, _ => Fin.elim0 i
  | _ + 1, m, env, i, j => by
      cases i using Fin.cases with
      | zero => exact Nat.le_trans (qSize_le_maxQSizeBitVec (env 0) j) (Nat.le_max_left _ _)
      | succ i' =>
          exact Nat.le_trans
            (qSize_le_envMaxQSize (fun r => m r.succ) (fun r => env r.succ) i' j)
            (Nat.le_max_right _ _)

/-- `envMaxQSize` of `stdVarEnv m` is `1`. -/
theorem envMaxQSize_stdVarEnv : ∀ {ctx : Nat} (m : Fin ctx → Nat),
    envMaxQSize m (stdVarEnv m) = 1
  | 0, _ => rfl
  | _ + 1, m => by
      simp only [envMaxQSize]
      have h0 : maxQSizeBitVec (stdVarEnv m 0) ≤ 1 :=
        maxQSizeBitVec_le_of_all (Nat.le_refl 1) (stdVarEnv m 0) (fun _ => Nat.le_refl 1)
      have h1 : 1 ≤ maxQSizeBitVec (stdVarEnv m 0) := one_le_maxQSizeBitVec _
      have h0eq : maxQSizeBitVec (stdVarEnv m 0) = 1 := Nat.le_antisymm h0 h1
      have htail : envMaxQSize (fun i => m i.succ) (fun i => stdVarEnv m i.succ) ≤ 1 := by
        have hall : ∀ (k : Nat) (m' : Fin k → Nat) (e : ∀ i : Fin k, BitVecQ (m' i)),
            (∀ i j, qSize (e i j) = 1) → envMaxQSize m' e ≤ 1 := by
          intro k
          induction k with
          | zero => intro _ _ _; exact Nat.le_refl 1
          | succ k ih =>
              intro m' e he
              simp only [envMaxQSize]
              exact Nat.max_le.mpr
                ⟨maxQSizeBitVec_le_of_all (Nat.le_refl 1) (e 0) (fun j => Nat.le_of_eq (he 0 j)),
                 ih (fun i => m' i.succ) (fun i => e i.succ) (fun i j => he i.succ j)⟩
        exact hall _ (fun i => m i.succ) (fun i => stdVarEnv m i.succ) (fun _ _ => rfl)
      rw [h0eq]
      exact Nat.max_eq_left htail

/-! ## Section 2: Suffix-Monotone Boolean Circuits (`QCircuit`) & Tseitin `QForm` Encoding -/

/-- Primitive gate operations for acyclic Boolean circuits (`QCircuit`). -/
inductive GateOp : Type
  | constFalse : GateOp
  | constTrue : GateOp
  | input (q : QForm) : GateOp
  | copy (a : Nat) : GateOp
  | neg (a : Nat) : GateOp
  | and (a b : Nat) : GateOp
  | or (a b : Nat) : GateOp
  deriving DecidableEq, Repr

/-- Well-formedness of a gate at wire index `limit`: all referenced wires are `< limit`. -/
def GateOp.wf (limit : Nat) : GateOp → Bool
  | .constFalse | .constTrue | .input _ => true
  | .copy a | .neg a => decide (a < limit)
  | .and a b | .or a b => decide (a < limit) && decide (b < limit)

/-- Check that a gate's leaf `.input q` (if any) is quantifier-free (`IsQFree q = true`). -/
def GateOp.inputQFree : GateOp → Bool
  | .input q => IsQFree q
  | _ => true

/-- Boolean evaluation of a `GateOp` given free-variable assignment `ρ` and earlier wire values. -/
def GateOp.eval (ρ : Nat → Bool) (wVal : Nat → Bool) : GateOp → Bool
  | .constFalse => false
  | .constTrue => true
  | .input q => qEval ρ q
  | .copy a => wVal a
  | .neg a => !(wVal a)
  | .and a b => wVal a && wVal b
  | .or a b => wVal a || wVal b

/-- Propositional RHS formula of a `GateOp` over wire free variables `base + w`. -/
def GateOp.toQForm (base : Nat) : GateOp → QForm
  | .constFalse => .bot
  | .constTrue => .top
  | .input q => q
  | .copy a => .fvar (base + a)
  | .neg a => .neg (.fvar (base + a))
  | .and a b => .and (.fvar (base + a)) (.fvar (base + b))
  | .or a b => .or (.fvar (base + a)) (.fvar (base + b))

/-- Strict upper bound on free variables occurring in any leaf `.input q` of a `GateOp`. -/
def GateOp.maxFVar : GateOp → Nat
  | .input q => maxFVarQ q
  | _ => 0

/-- Size bound on leaf `.input q` formula inside a `GateOp` (at least `1`). -/
def GateOp.leafSize : GateOp → Nat
  | .input q => qSize q
  | _ => 1

/-- Map a formula transformation over `.input q` leaves of a `GateOp`. -/
def GateOp.mapQForm (f : QForm → QForm) : GateOp → GateOp
  | .input q => .input (f q)
  | op => op

/-- Well-formedness of a snoc-ordered gate list `gatesRev` (head is newest gate). -/
def gatesWf : List GateOp → Bool
  | [] => true
  | op :: prev => op.wf prev.length && gatesWf prev

/-- Acyclic Boolean circuit stored in snoc order (`gatesRev` head = highest wire index). -/
structure QCircuit : Type where
  gatesRev : List GateOp
  wf : gatesWf gatesRev = true

/-- Empty circuit with `0` gates. -/
def QCircuit.empty : QCircuit :=
  ⟨[], rfl⟩

/-- Number of gates (and next fresh wire index) in `c`. -/
def QCircuit.size (c : QCircuit) : Nat :=
  c.gatesRev.length

/-- Append one well-formed gate `op` to `c`, returning `(c', newWireId)`. -/
def QCircuit.addGate (c : QCircuit) (op : GateOp) (hwf : op.wf c.size = true) :
    QCircuit × Nat :=
  (⟨op :: c.gatesRev, by simp only [gatesWf, Bool.and_eq_true]; exact ⟨hwf, c.wf⟩⟩, c.size)

/-- Monotone circuit extension: `c₂` extends `c₁` iff `c₁.gatesRev` is a suffix of `c₂.gatesRev`. -/
def QCircuit.Extends (c₁ c₂ : QCircuit) : Prop :=
  ∃ extra : List GateOp, c₂.gatesRev = extra ++ c₁.gatesRev

/-- Reflexivity of `QCircuit.Extends`. -/
theorem QCircuit.extends_refl (c : QCircuit) : c.Extends c :=
  ⟨[], rfl⟩

/-- Transitivity of `QCircuit.Extends`. -/
theorem QCircuit.extends_trans {c₁ c₂ c₃ : QCircuit}
    (h₁₂ : c₁.Extends c₂) (h₂₃ : c₂.Extends c₃) : c₁.Extends c₃ := by
  rcases h₁₂ with ⟨e₁, he₁⟩
  rcases h₂₃ with ⟨e₂, he₂⟩
  exact ⟨e₂ ++ e₁, by rw [he₂, he₁, List.append_assoc]⟩

/-- `addGate` monotonically extends `c`. -/
theorem QCircuit.extends_addGate (c : QCircuit) (op : GateOp) (hwf : op.wf c.size = true) :
    c.Extends (c.addGate op hwf).1 :=
  ⟨[op], rfl⟩

/-- Monotonicity of `QCircuit.size` under `Extends`. -/
theorem QCircuit.size_le_of_extends {c₁ c₂ : QCircuit} (h : c₁.Extends c₂) :
    c₁.size ≤ c₂.size := by
  rcases h with ⟨e, he⟩
  simp only [QCircuit.size, he, List.length_append]
  omega

/-- Evaluates all wires of a snoc-ordered gate list under assignment `ρ`. -/
def evalWiresAux (ρ : Nat → Bool) : List GateOp → (Nat → Bool)
  | [] => fun _ => false
  | op :: prev =>
      let env := evalWiresAux ρ prev
      fun w => if w = prev.length then op.eval ρ env else env w

/-- Wire value of wire `w` in circuit `c` under assignment `ρ`. -/
def QCircuit.evalWire (c : QCircuit) (ρ : Nat → Bool) (w : Nat) : Bool :=
  evalWiresAux ρ c.gatesRev w

/-- Evaluating a wire `< prev.length` ignores newly prepended gates. -/
theorem evalWiresAux_append_lt (ρ : Nat → Bool) (extra prev : List GateOp) {w : Nat}
    (hw : w < prev.length) :
    evalWiresAux ρ (extra ++ prev) w = evalWiresAux ρ prev w := by
  induction extra with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, evalWiresAux]
      have hne : w ≠ (rest ++ prev).length := by simp only [List.length_append]; omega
      simp only [hne, ↓reduceIte]
      exact ih

/-- Circuit extension preserves the value of every existing wire `w < c₁.size`. -/
theorem QCircuit.evalWire_of_extends {c₁ c₂ : QCircuit} (h : c₁.Extends c₂)
    (ρ : Nat → Bool) {w : Nat} (hw : w < c₁.size) :
    c₂.evalWire ρ w = c₁.evalWire ρ w := by
  rcases h with ⟨extra, he⟩
  simp only [QCircuit.evalWire, he]
  exact evalWiresAux_append_lt ρ extra c₁.gatesRev hw

/-- Evaluating the newly added wire of `addGate` equals `op.eval ρ (c.evalWire ρ)`. -/
theorem QCircuit.evalWire_addGate_new (c : QCircuit) (op : GateOp) (hwf : op.wf c.size = true)
    (ρ : Nat → Bool) :
    (c.addGate op hwf).1.evalWire ρ c.size = op.eval ρ (c.evalWire ρ) := by
  simp only [QCircuit.addGate, QCircuit.evalWire, QCircuit.size, evalWiresAux, ↓reduceIte]
  rfl

/-- Strict upper bound on all leaf free variables in `gatesRev`. -/
def gatesMaxFVar : List GateOp → Nat
  | [] => 0
  | op :: prev => Nat.max op.maxFVar (gatesMaxFVar prev)

/-- Strict upper bound on all leaf free variables in `c`. -/
def QCircuit.maxFVar (c : QCircuit) : Nat :=
  gatesMaxFVar c.gatesRev

/-- Maximum leaf `.input q` formula size in `gatesRev` (at least `1`). -/
def gatesMaxLeafSize : List GateOp → Nat
  | [] => 1
  | op :: prev => Nat.max op.leafSize (gatesMaxLeafSize prev)

/-- Maximum leaf formula size in `c` (at least `1`). -/
def QCircuit.maxLeafSize (c : QCircuit) : Nat :=
  gatesMaxLeafSize c.gatesRev

/-- `gatesMaxLeafSize` is always at least `1`. -/
theorem one_le_gatesMaxLeafSize : ∀ gs : List GateOp, 1 ≤ gatesMaxLeafSize gs
  | [] => Nat.le_refl 1
  | _ :: prev => Nat.le_trans (one_le_gatesMaxLeafSize prev) (Nat.le_max_right _ _)

/-- List of Tseitin gate-defining biconditionals `w_g ↔ op_g(w_{<g})` for `gatesRev`. -/
def circuitDefListAux (base : Nat) : List GateOp → List QForm
  | [] => []
  | op :: prev => qIff (.fvar (base + prev.length)) (op.toQForm base) :: circuitDefListAux base prev

/-- List of Tseitin gate equations for `c` over wire variables `base + w`. -/
def circuitDefList (c : QCircuit) (base : Nat) : List QForm :=
  circuitDefListAux base c.gatesRev

/-- Conjunctive Tseitin circuit definition formula `⋀_g (w_g ↔ op_g(w_{<g}))`. -/
def circuitDef (c : QCircuit) (base : Nat) : QForm :=
  qConj (circuitDefList c base)

/-- Positive (`Σ^q_1`) Tseitin circuit formula `∃ w⃗, circuitDef c base ∧ w_out`. -/
def circuitSigmaAt (c : QCircuit) (outWire base : Nat) : QForm :=
  closeExVars (varRange base c.size) (.and (circuitDef c base) (.fvar (base + outWire)))

/-- Negative (`Π^q_1`) Tseitin circuit formula `∀ w⃗, circuitDef c base → w_out`. -/
def circuitPiAt (c : QCircuit) (outWire base : Nat) : QForm :=
  closeVars (varRange base c.size) (.imp (circuitDef c base) (.fvar (base + outWire)))

/-- Canonical positive (`Σ^q_1`) Tseitin circuit formula using `base = c.maxFVar`. -/
def circuitSigma (c : QCircuit) (outWire : Nat) : QForm :=
  circuitSigmaAt c outWire c.maxFVar

/-- Canonical negative (`Π^q_1`) Tseitin circuit formula using `base = c.maxFVar`. -/
def circuitPi (c : QCircuit) (outWire : Nat) : QForm :=
  circuitPiAt c outWire c.maxFVar

/-- Check that every `.input q` leaf in `gs` is quantifier-free. -/
def gatesInputsQFree : List GateOp → Bool
  | [] => true
  | op :: prev => op.inputQFree && gatesInputsQFree prev

/-- Check that every `.input q` leaf in `c` is quantifier-free. -/
def QCircuit.inputsQFree (c : QCircuit) : Bool :=
  gatesInputsQFree c.gatesRev

/-- Every quantifier-free `GateOp.toQForm` is quantifier-free (`IsQFree = true`). -/
theorem isQFree_gateOp_toQForm (base : Nat) {op : GateOp}
    (hqf : op.inputQFree = true) : IsQFree (op.toQForm base) = true := by
  cases op with
  | constFalse | constTrue | copy _ | neg _ | and _ _ | or _ _ => rfl
  | input q => exact hqf

/-- Every formula in `circuitDefListAux base gs` is quantifier-free when `gatesInputsQFree gs`. -/
theorem isQFree_mem_circuitDefListAux (base : Nat) :
    ∀ {gs : List GateOp}, gatesInputsQFree gs = true →
      ∀ φ ∈ circuitDefListAux base gs, IsQFree φ = true
  | [], _, _, h => nomatch h
  | op :: prev, hqf, φ, hm => by
      simp only [gatesInputsQFree, Bool.and_eq_true] at hqf
      simp only [circuitDefListAux, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact isQFree_qIff rfl (isQFree_gateOp_toQForm base hqf.1)
      · exact isQFree_mem_circuitDefListAux base hqf.2 φ hm'

/-- `circuitDef c base` is quantifier-free (`IsQFree = true`) when `c.inputsQFree = true`. -/
theorem isQFree_circuitDef (c : QCircuit) (base : Nat) (hqf : c.inputsQFree = true) :
    IsQFree (circuitDef c base) = true :=
  isQFree_qConj (isQFree_mem_circuitDefListAux base hqf)

/-- `circuitSigmaAt c outWire base` lies in `IsSigmaQ 1` when `c.inputsQFree = true`. -/
theorem isSigmaQ1_circuitSigmaAt (c : QCircuit) (outWire base : Nat)
    (hqf : c.inputsQFree = true) :
    IsSigmaQ 1 (circuitSigmaAt c outWire base) = true := by
  apply isSigmaQ_closeExVars
  apply isSigmaQ_of_isQFree 1
  have hdef := isQFree_circuitDef c base hqf
  simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hdef ⊢
  exact ⟨⟨hdef.1, trivial⟩, ⟨hdef.2, trivial⟩⟩

/-- `circuitPiAt c outWire base` lies in `IsPiQ 1` when `c.inputsQFree = true`. -/
theorem isPiQ1_circuitPiAt (c : QCircuit) (outWire base : Nat)
    (hqf : c.inputsQFree = true) :
    IsPiQ 1 (circuitPiAt c outWire base) = true := by
  apply isPiQ_closeVars
  apply isPiQ_of_isQFree 1
  have hdef := isQFree_circuitDef c base hqf
  simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hdef ⊢
  exact ⟨⟨hdef.1, trivial⟩, ⟨hdef.2, trivial⟩⟩

/-- Size bound for `GateOp.toQForm`. -/
theorem qSize_gateOp_toQForm_le (base : Nat) (op : GateOp) :
    qSize (op.toQForm base) ≤ op.leafSize + 2 := by
  cases op with
  | constFalse | constTrue | copy _ | neg _ | and _ _ | or _ _ =>
      simp only [GateOp.toQForm, GateOp.leafSize, qSize]; omega
  | input q => simp only [GateOp.toQForm, GateOp.leafSize]; omega

/-- Length of `circuitDefListAux base gs` equals `gs.length`. -/
@[simp] theorem circuitDefListAux_length (base : Nat) :
    ∀ gs : List GateOp, (circuitDefListAux base gs).length = gs.length
  | [] => rfl
  | _ :: prev => congrArg Nat.succ (circuitDefListAux_length base prev)

/-- Total `qListSize` of `circuitDefListAux base gs` is linear in `gs.length * gatesMaxLeafSize gs`. -/
theorem qListSize_circuitDefListAux_le (base : Nat) :
    ∀ gs : List GateOp,
      qListSize (circuitDefListAux base gs) ≤ gs.length * (2 * gatesMaxLeafSize gs + 9)
  | [] => Nat.le_refl 0
  | op :: prev => by
      have ih := qListSize_circuitDefListAux_le base prev
      have hop := qSize_gateOp_toQForm_le base op
      have h1 : op.leafSize ≤ gatesMaxLeafSize (op :: prev) := Nat.le_max_left _ _
      have h2 : gatesMaxLeafSize prev ≤ gatesMaxLeafSize (op :: prev) := Nat.le_max_right _ _
      have ih' : qListSize (circuitDefListAux base prev) ≤
          prev.length * (2 * gatesMaxLeafSize (op :: prev) + 9) :=
        Nat.le_trans ih (Nat.mul_le_mul_left _ (by omega))
      simp only [circuitDefListAux, qListSize, qSize_qIff, qSize, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      omega

/-- Linear `qSize` upper bound for `circuitDef c base`. -/
theorem qSize_circuitDef_le (c : QCircuit) (base : Nat) :
    qSize (circuitDef c base) ≤ c.size * (2 * c.maxLeafSize + 10) + 1 := by
  have h1 := qListSize_circuitDefListAux_le base c.gatesRev
  simp only [circuitDef, circuitDefList, qSize_qConj, circuitDefListAux_length,
    QCircuit.size, QCircuit.maxLeafSize, Nat.mul_add] at h1 ⊢
  omega

/-- Linear `qSize` upper bound for `circuitSigmaAt c outWire base`. -/
theorem qSize_circuitSigmaAt_le (c : QCircuit) (outWire base : Nat) :
    qSize (circuitSigmaAt c outWire base) ≤ c.size * (2 * c.maxLeafSize + 11) + 3 := by
  have h1 := qSize_circuitDef_le c base
  simp only [circuitSigmaAt, qSize_closeExVars, qSize, varRange_length, Nat.mul_add] at h1 ⊢
  omega

/-- Linear `qSize` upper bound for `circuitPiAt c outWire base`. -/
theorem qSize_circuitPiAt_le (c : QCircuit) (outWire base : Nat) :
    qSize (circuitPiAt c outWire base) ≤ c.size * (2 * c.maxLeafSize + 11) + 3 := by
  have h1 := qSize_circuitDef_le c base
  simp only [circuitPiAt, qSize_closeVars, qSize, varRange_length, Nat.mul_add] at h1 ⊢
  omega

/-- Free variables of `op.toQForm base` are either `< op.maxFVar` or in `[base, base + limit)`. -/
theorem usesVarQ_gateOp_toQForm (base limit : Nat) {op : GateOp} (hwf : op.wf limit = true)
    {u : Nat} (hu : usesVarQ u (op.toQForm base) = true) :
    u < op.maxFVar ∨ (base ≤ u ∧ u < base + limit) := by
  cases op with
  | constFalse | constTrue => exact Bool.noConfusion hu
  | input q => exact Or.inl (lt_maxFVarQ_of_usesVarQ q hu)
  | copy a | neg a =>
      have ha : a < limit := of_decide_eq_true hwf
      have heq : base + a = u := of_decide_eq_true hu
      exact Or.inr ⟨by omega, by omega⟩
  | and a b | or a b =>
      simp only [GateOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [GateOp.toQForm, usesVarQ, Bool.or_eq_true, decide_eq_true_eq] at hu
      rcases hu with rfl | rfl
      · exact Or.inr ⟨Nat.le_add_right _ _, by omega⟩
      · exact Or.inr ⟨Nat.le_add_right _ _, by omega⟩

/-- Every free variable of `circuitDefListAux base gs` is either `< gatesMaxFVar gs` or in
`[base, base + gs.length)`. -/
theorem usesVarQ_circuitDef_aux (base : Nat) :
    ∀ {gs : List GateOp}, gatesWf gs = true →
      ∀ {u : Nat}, usesVarQ u (qConj (circuitDefListAux base gs)) = true →
        u < gatesMaxFVar gs ∨ (base ≤ u ∧ u < base + gs.length)
  | [], _, _, hu => Bool.noConfusion hu
  | op :: prev, hwf, u, hu => by
      simp only [gatesWf, Bool.and_eq_true] at hwf
      simp only [circuitDefListAux, qConj, usesVarQ, qIff, Bool.or_eq_true] at hu
      rcases hu with (((h1 | h2) | (h3 | h4)) | hrest)
      · have heq : base + prev.length = u := of_decide_eq_true h1
        exact Or.inr ⟨by omega, by simp; omega⟩
      · rcases usesVarQ_gateOp_toQForm base prev.length hwf.1 h2 with hl | hr
        · exact Or.inl (Nat.lt_of_lt_of_le hl (Nat.le_max_left _ _))
        · exact Or.inr ⟨hr.1, by simp; omega⟩
      · rcases usesVarQ_gateOp_toQForm base prev.length hwf.1 h3 with hl | hr
        · exact Or.inl (Nat.lt_of_lt_of_le hl (Nat.le_max_left _ _))
        · exact Or.inr ⟨hr.1, by simp; omega⟩
      · have heq : base + prev.length = u := of_decide_eq_true h4
        exact Or.inr ⟨by omega, by simp; omega⟩
      · rcases usesVarQ_circuitDef_aux base hwf.2 hrest with hl | hr
        · exact Or.inl (Nat.lt_of_lt_of_le hl (Nat.le_max_right _ _))
        · exact Or.inr ⟨hr.1, by simp; omega⟩

/-- Renaming `shiftBlock b₁ b₂ n` maps `op.toQForm b₁` to `op.toQForm b₂` when `op.maxFVar ≤ b₁`. -/
theorem renameFVar_shiftBlock_gateOp (b₁ b₂ n limit : Nat) {op : GateOp}
    (hwf : op.wf limit = true) (hlim : limit ≤ n) (hmax : op.maxFVar ≤ b₁) :
    renameFVar (shiftBlock b₁ b₂ n) (op.toQForm b₁) = op.toQForm b₂ := by
  cases op with
  | constFalse | constTrue => rfl
  | input q =>
      have hid : renameFVar (shiftBlock b₁ b₂ n) q = renameFVar id q := by
        apply renameFVar_congr
        intro u hu
        have hlt : u < b₁ := Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ q hu) hmax
        dsimp only [shiftBlock, id]
        have hnc : ¬(b₁ ≤ u ∧ u < b₁ + n) := by omega
        simp [hnc]
      simp only [GateOp.toQForm, hid, renameFVar_id]
  | copy a | neg a =>
      have ha : a < limit := of_decide_eq_true hwf
      simp only [GateOp.toQForm, renameFVar, substFVar, shiftBlock]
      have hc : b₁ ≤ b₁ + a ∧ b₁ + a < b₁ + n := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  | and a b | or a b =>
      simp only [GateOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [GateOp.toQForm, renameFVar, substFVar, shiftBlock]
      have hca : b₁ ≤ b₁ + a ∧ b₁ + a < b₁ + n := ⟨Nat.le_add_right _ _, by omega⟩
      have hcb : b₁ ≤ b₁ + b ∧ b₁ + b < b₁ + n := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hca, hcb, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Renaming `shiftBlock b₁ b₂ n` shifts `circuitDef c b₁` identically to `circuitDef c b₂`. -/
theorem renameFVar_shiftBlock_circuitDef (b₁ b₂ n : Nat) (c : QCircuit)
    (hsize : c.size ≤ n) (hmax : c.maxFVar ≤ b₁) :
    renameFVar (shiftBlock b₁ b₂ n) (circuitDef c b₁) = circuitDef c b₂ := by
  have hgen : ∀ gs : List GateOp, gatesWf gs = true → gs.length ≤ n → gatesMaxFVar gs ≤ b₁ →
      renameFVar (shiftBlock b₁ b₂ n) (qConj (circuitDefListAux b₁ gs)) =
        qConj (circuitDefListAux b₂ gs) := by
    intro gs
    induction gs with
    | nil => intro _ _ _; rfl
    | cons op prev ih =>
        intro hwf hlen hgm
        simp only [gatesWf, Bool.and_eq_true] at hwf
        simp only [gatesMaxFVar] at hgm
        have hmaxOp : op.maxFVar ≤ b₁ := Nat.le_trans (Nat.le_max_left _ _) hgm
        have hmaxPrev : gatesMaxFVar prev ≤ b₁ := Nat.le_trans (Nat.le_max_right _ _) hgm
        have hplen : prev.length < n := by simp at hlen; omega
        have hc : b₁ ≤ b₁ + prev.length ∧ b₁ + prev.length < b₁ + n :=
          ⟨Nat.le_add_right _ _, by omega⟩
        have hop := renameFVar_shiftBlock_gateOp b₁ b₂ n prev.length hwf.1 (by omega) hmaxOp
        have hih := ih hwf.2 (by omega) hmaxPrev
        change renameFVar (shiftBlock b₁ b₂ n)
          (.and (.and (.imp (.fvar (b₁ + prev.length)) (op.toQForm b₁))
            (.imp (op.toQForm b₁) (.fvar (b₁ + prev.length))))
            (qConj (circuitDefListAux b₁ prev))) = _
        simp only [renameFVar, substFVar]
        change QForm.and (.and (.imp (.fvar (shiftBlock b₁ b₂ n (b₁ + prev.length)))
            (renameFVar (shiftBlock b₁ b₂ n) (op.toQForm b₁)))
          (.imp (renameFVar (shiftBlock b₁ b₂ n) (op.toQForm b₁))
            (.fvar (shiftBlock b₁ b₂ n (b₁ + prev.length)))))
          (renameFVar (shiftBlock b₁ b₂ n) (qConj (circuitDefListAux b₁ prev))) = _
        rw [hop, hih]
        have hsb : shiftBlock b₁ b₂ n (b₁ + prev.length) = b₂ + prev.length := by
          dsimp only [shiftBlock]
          simp only [hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [hsb]
        rfl
  exact hgen c.gatesRev c.wf hsize hmax

/-- Alpha-invariance of `circuitSigmaAt`: any base `b ≥ c.maxFVar` yields the exact same formula
as `circuitSigma c outWire` whenever `outWire < c.size`. -/
theorem circuitSigmaAt_eq_circuitSigma (c : QCircuit) {outWire b : Nat}
    (hout : outWire < c.size) (hb : c.maxFVar ≤ b) :
    circuitSigmaAt c outWire b = circuitSigma c outWire := by
  have hr : renameFVar (shiftBlock c.maxFVar b c.size)
      (.and (circuitDef c c.maxFVar) (.fvar (c.maxFVar + outWire))) =
      .and (circuitDef c b) (.fvar (b + outWire)) := by
    have hdef := renameFVar_shiftBlock_circuitDef c.maxFVar b c.size c (Nat.le_refl _) (Nat.le_refl _)
    have hc : c.maxFVar ≤ c.maxFVar + outWire ∧ c.maxFVar + outWire < c.maxFVar + c.size :=
      ⟨Nat.le_add_right _ _, by omega⟩
    simp only [renameFVar, substFVar] at hdef ⊢
    rw [hdef]
    simp only [shiftBlock, hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  dsimp only [circuitSigmaAt, circuitSigma]
  rw [← hr]
  apply closeExVars_shiftBlock_eq c.maxFVar b c.size
  · intro u hu
    simp only [usesVarQ, Bool.or_eq_true] at hu
    rcases hu with hdef | houtU
    · exact usesVarQ_circuitDef_aux c.maxFVar c.wf hdef
    · have heq : c.maxFVar + outWire = u := of_decide_eq_true houtU
      exact Or.inr ⟨by omega, by omega⟩
  · intro u _ hlt; omega

/-- Alpha-invariance of `circuitPiAt`: any base `b ≥ c.maxFVar` yields the exact same formula
as `circuitPi c outWire` whenever `outWire < c.size`. -/
theorem circuitPiAt_eq_circuitPi (c : QCircuit) {outWire b : Nat}
    (hout : outWire < c.size) (hb : c.maxFVar ≤ b) :
    circuitPiAt c outWire b = circuitPi c outWire := by
  have hr : renameFVar (shiftBlock c.maxFVar b c.size)
      (.imp (circuitDef c c.maxFVar) (.fvar (c.maxFVar + outWire))) =
      .imp (circuitDef c b) (.fvar (b + outWire)) := by
    have hdef := renameFVar_shiftBlock_circuitDef c.maxFVar b c.size c (Nat.le_refl _) (Nat.le_refl _)
    have hc : c.maxFVar ≤ c.maxFVar + outWire ∧ c.maxFVar + outWire < c.maxFVar + c.size :=
      ⟨Nat.le_add_right _ _, by omega⟩
    simp only [renameFVar, substFVar] at hdef ⊢
    rw [hdef]
    simp only [shiftBlock, hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  dsimp only [circuitPiAt, circuitPi]
  rw [← hr]
  apply closeVars_shiftBlock_eq c.maxFVar b c.size
  · intro u hu
    simp only [usesVarQ, Bool.or_eq_true] at hu
    rcases hu with hdef | houtU
    · exact usesVarQ_circuitDef_aux c.maxFVar c.wf hdef
    · have heq : c.maxFVar + outWire = u := of_decide_eq_true houtU
      exact Or.inr ⟨by omega, by omega⟩
  · intro u _ hlt; omega

/-- Every free variable of `circuitSigmaAt c outWire base` is strictly below `c.maxFVar`. -/
theorem usesVarQ_circuitSigmaAt_lt (c : QCircuit) {outWire base u : Nat}
    (hout : outWire < c.size) (hu : usesVarQ u (circuitSigmaAt c outWire base) = true) :
    u < c.maxFVar := by
  dsimp only [circuitSigmaAt] at hu
  by_cases hm : u ∈ varRange base c.size
  · rw [usesVarQ_closeExVars_of_mem hm] at hu; exact Bool.noConfusion hu
  · rw [usesVarQ_closeExVars_of_not_mem hm] at hu
    simp only [usesVarQ, Bool.or_eq_true] at hu
    rcases hu with hdef | houtU
    · rcases usesVarQ_circuitDef_aux base c.wf hdef with hl | hr
      · exact hl
      · exact absurd (mem_varRange_iff.mpr hr) hm
    · have heq : base + outWire = u := of_decide_eq_true houtU
      exact absurd (mem_varRange_iff.mpr ⟨by omega, by omega⟩) hm

/-- Every free variable of `circuitPiAt c outWire base` is strictly below `c.maxFVar`. -/
theorem usesVarQ_circuitPiAt_lt (c : QCircuit) {outWire base u : Nat}
    (hout : outWire < c.size) (hu : usesVarQ u (circuitPiAt c outWire base) = true) :
    u < c.maxFVar := by
  dsimp only [circuitPiAt] at hu
  by_cases hm : u ∈ varRange base c.size
  · rw [usesVarQ_closeVars_of_mem hm] at hu; exact Bool.noConfusion hu
  · rw [usesVarQ_closeVars_of_not_mem hm] at hu
    simp only [usesVarQ, Bool.or_eq_true] at hu
    rcases hu with hdef | houtU
    · rcases usesVarQ_circuitDef_aux base c.wf hdef with hl | hr
      · exact hl
      · exact absurd (mem_varRange_iff.mpr hr) hm
    · have heq : base + outWire = u := of_decide_eq_true houtU
      exact absurd (mem_varRange_iff.mpr ⟨by omega, by omega⟩) hm

/-- Semantic evaluation of `GateOp.toQForm` under an assignment matching `ρ` on `< base` and
wire values `wVal` on `[base, base + limit)`. -/
theorem qEval_gateOp_toQForm (ρ ρ' : Nat → Bool) (wVal : Nat → Bool) (base limit : Nat)
    {op : GateOp} (hwf : op.wf limit = true) (hmax : op.maxFVar ≤ base)
    (hLow : ∀ u < base, ρ' u = ρ u)
    (hW : ∀ w < limit, ρ' (base + w) = wVal w) :
    qEval ρ' (op.toQForm base) = op.eval ρ wVal := by
  cases op with
  | constFalse | constTrue => rfl
  | input q =>
      apply qEval_congr_env
      intro u hu
      exact hLow u (Nat.lt_of_lt_of_le (lt_maxFVarQ_of_usesVarQ q hu) hmax)
  | copy a =>
      have ha : a < limit := of_decide_eq_true hwf
      exact hW a ha
  | neg a =>
      have ha : a < limit := of_decide_eq_true hwf
      simp only [GateOp.toQForm, GateOp.eval, qEval, evalQ]
      exact congrArg Bool.not (hW a ha)
  | and a b =>
      simp only [GateOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [GateOp.toQForm, GateOp.eval, qEval, evalQ]
      exact congrArg₂ Bool.and (hW a hwf.1) (hW b hwf.2)
  | or a b =>
      simp only [GateOp.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp only [GateOp.toQForm, GateOp.eval, qEval, evalQ]
      exact congrArg₂ Bool.or (hW a hwf.1) (hW b hwf.2)

/-- Functional characterization of `circuitDef`: an assignment `ρ'` agreeing with `ρ` below `base`
satisfies `circuitDef c base` iff `ρ' (base + w) = c.evalWire ρ w` for all `w < c.size`. -/
theorem qEval_circuitDef_iff (ρ ρ' : Nat → Bool) (base : Nat) :
    ∀ (gs : List GateOp), gatesWf gs = true → gatesMaxFVar gs ≤ base →
      (∀ u < base, ρ' u = ρ u) →
      (qEval ρ' (qConj (circuitDefListAux base gs)) = true ↔
        ∀ w < gs.length, ρ' (base + w) = evalWiresAux ρ gs w)
  | [], _, _, _ => ⟨fun _ _ hw => absurd hw (Nat.not_lt_zero _), fun _ => rfl⟩
  | op :: prev, hwf, hmax, hLow => by
      simp only [gatesWf, Bool.and_eq_true] at hwf
      simp only [gatesMaxFVar] at hmax
      have hmaxOp : op.maxFVar ≤ base := Nat.le_trans (Nat.le_max_left _ _) hmax
      have hmaxPrev : gatesMaxFVar prev ≤ base := Nat.le_trans (Nat.le_max_right _ _) hmax
      have ih := qEval_circuitDef_iff ρ ρ' base prev hwf.2 hmaxPrev hLow
      simp only [circuitDefListAux, qConj, qEval, evalQ, evalQ_qIff, Bool.and_eq_true] at ih ⊢
      constructor
      · rintro ⟨hhead, hrest⟩ w hw
        have hprev := ih.mp hrest
        simp only [List.length_cons] at hw
        by_cases hlt : w < prev.length
        · have hne : w ≠ prev.length := by omega
          simp only [evalWiresAux, hne, ↓reduceIte]
          exact hprev w hlt
        · have heq : w = prev.length := by omega
          subst heq
          simp only [evalWiresAux, ↓reduceIte]
          have hbe := beq_iff_eq.mp hhead
          rw [hbe]
          exact qEval_gateOp_toQForm ρ ρ' (evalWiresAux ρ prev) base prev.length
            hwf.1 hmaxOp hLow hprev
      · intro hall
        have hprev : ∀ w < prev.length, ρ' (base + w) = evalWiresAux ρ prev w := by
          intro w hw
          have h1 := hall w (Nat.lt_succ_of_lt hw)
          have hne : w ≠ prev.length := by omega
          simpa only [evalWiresAux, hne, ↓reduceIte] using h1
        refine ⟨?_, ih.mpr hprev⟩
        have hlast := hall prev.length (Nat.lt_succ_self _)
        simp only [evalWiresAux, ↓reduceIte] at hlast
        have hrhs := qEval_gateOp_toQForm ρ ρ' (evalWiresAux ρ prev) base prev.length
          hwf.1 hmaxOp hLow hprev
        change (ρ' (base + prev.length) == qEval ρ' (op.toQForm base)) = true
        rw [hlast, hrhs, beq_self_eq_true]

/-- Exact Boolean semantics of `circuitSigmaAt`: true iff wire `outWire` evaluates to `true`. -/
theorem qEval_circuitSigmaAt_iff (c : QCircuit) (ρ : Nat → Bool) {outWire base : Nat}
    (hqf : c.inputsQFree = true) (hout : outWire < c.size) (hb : c.maxFVar ≤ base) :
    qEval ρ (circuitSigmaAt c outWire base) = true ↔ c.evalWire ρ outWire = true := by
  have hlc : lcQ 0 (.and (circuitDef c base) (.fvar (base + outWire))) = true := by
    have hdef := isQFree_circuitDef c base hqf
    simp only [IsQFree, Bool.and_eq_true] at hdef
    simp only [lcQ, hdef.2, Bool.and_self]
  dsimp only [circuitSigmaAt]
  rw [qEval_closeExVars_iff ρ hlc (varRange base c.size)]
  constructor
  · rintro ⟨bs, hlen, hsat⟩
    rw [varRange_length] at hlen
    simp only [qEval, evalQ, Bool.and_eq_true] at hsat
    have hLow : ∀ u < base, updateEnvList ρ (varRange base c.size) bs u = ρ u := by
      intro u hu
      rw [updateEnvList_varRange ρ base c.size bs hlen u]
      have hnc : ¬(base ≤ u ∧ u < base + c.size) := by omega
      simp [hnc]
    have hW := (qEval_circuitDef_iff ρ (updateEnvList ρ (varRange base c.size) bs) base
      c.gatesRev c.wf hb hLow).mp hsat.1
    change evalWiresAux ρ c.gatesRev outWire = true
    rw [← hW outWire hout]
    exact hsat.2
  · intro heval
    let bs : List Bool := (List.range c.size).map (fun w => c.evalWire ρ w)
    have hlen : bs.length = c.size := by simp [bs]
    refine ⟨bs, by rw [varRange_length, hlen], ?_⟩
    have hLow : ∀ u < base, updateEnvList ρ (varRange base c.size) bs u = ρ u := by
      intro u hu
      rw [updateEnvList_varRange ρ base c.size bs hlen u]
      have hnc : ¬(base ≤ u ∧ u < base + c.size) := by omega
      simp [hnc]
    have hW : ∀ w < c.size, updateEnvList ρ (varRange base c.size) bs (base + w) = c.evalWire ρ w := by
      intro w hw
      rw [updateEnvList_varRange ρ base c.size bs hlen (base + w)]
      have hc : base ≤ base + w ∧ base + w < base + c.size := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hc, and_self, ↓reduceDIte, Nat.add_sub_cancel_left, bs, List.getElem_map,
        List.getElem_range]
    simp only [qEval, evalQ, Bool.and_eq_true]
    refine ⟨(qEval_circuitDef_iff ρ (updateEnvList ρ (varRange base c.size) bs) base
      c.gatesRev c.wf hb hLow).mpr hW, ?_⟩
    rw [hW outWire hout]
    exact heval

/-- Exact Boolean semantics of `circuitPiAt`: true iff wire `outWire` evaluates to `true`. -/
theorem qEval_circuitPiAt_iff (c : QCircuit) (ρ : Nat → Bool) {outWire base : Nat}
    (hqf : c.inputsQFree = true) (hout : outWire < c.size) (hb : c.maxFVar ≤ base) :
    qEval ρ (circuitPiAt c outWire base) = true ↔ c.evalWire ρ outWire = true := by
  have hlc : lcQ 0 (.imp (circuitDef c base) (.fvar (base + outWire))) = true := by
    have hdef := isQFree_circuitDef c base hqf
    simp only [IsQFree, Bool.and_eq_true] at hdef
    simp only [lcQ, hdef.2, Bool.and_self]
  dsimp only [circuitPiAt]
  rw [qEval_closeVars_iff ρ hlc (varRange base c.size)]
  constructor
  · intro hall
    let bs : List Bool := (List.range c.size).map (fun w => c.evalWire ρ w)
    have hlen : bs.length = c.size := by simp [bs]
    have hsat := hall bs (by rw [varRange_length, hlen])
    have hLow : ∀ u < base, updateEnvList ρ (varRange base c.size) bs u = ρ u := by
      intro u hu
      rw [updateEnvList_varRange ρ base c.size bs hlen u]
      have hnc : ¬(base ≤ u ∧ u < base + c.size) := by omega
      simp [hnc]
    have hW : ∀ w < c.size, updateEnvList ρ (varRange base c.size) bs (base + w) = c.evalWire ρ w := by
      intro w hw
      rw [updateEnvList_varRange ρ base c.size bs hlen (base + w)]
      have hc : base ≤ base + w ∧ base + w < base + c.size := ⟨Nat.le_add_right _ _, by omega⟩
      simp only [hc, and_self, ↓reduceDIte, Nat.add_sub_cancel_left, bs, List.getElem_map,
        List.getElem_range]
    have hdef := (qEval_circuitDef_iff ρ (updateEnvList ρ (varRange base c.size) bs) base
      c.gatesRev c.wf hb hLow).mpr hW
    change qEval (updateEnvList ρ (varRange base c.size) bs) (circuitDef c base) = true at hdef
    change (!qEval (updateEnvList ρ (varRange base c.size) bs) (circuitDef c base) ||
      updateEnvList ρ (varRange base c.size) bs (base + outWire)) = true at hsat
    rw [hdef, Bool.not_true, Bool.false_or, hW outWire hout] at hsat
    exact hsat
  · intro heval bs hlen
    rw [varRange_length] at hlen
    simp only [qEval, evalQ, Bool.or_eq_true, Bool.not_eq_true']
    cases hdef : qEval (updateEnvList ρ (varRange base c.size) bs) (circuitDef c base) with
    | false => exact Or.inl hdef
    | true =>
        have hLow : ∀ u < base, updateEnvList ρ (varRange base c.size) bs u = ρ u := by
          intro u hu
          rw [updateEnvList_varRange ρ base c.size bs hlen u]
          have hnc : ¬(base ≤ u ∧ u < base + c.size) := by omega
          simp [hnc]
        have hW := (qEval_circuitDef_iff ρ (updateEnvList ρ (varRange base c.size) bs) base
          c.gatesRev c.wf hb hLow).mp hdef
        right
        rw [hW outWire hout]
        exact heval

/-- Exact Boolean semantics of canonical `circuitSigma`. -/
theorem qEval_circuitSigma_iff (c : QCircuit) (ρ : Nat → Bool) {outWire : Nat}
    (hqf : c.inputsQFree = true) (hout : outWire < c.size) :
    qEval ρ (circuitSigma c outWire) = true ↔ c.evalWire ρ outWire = true :=
  qEval_circuitSigmaAt_iff c ρ hqf hout (Nat.le_refl _)

/-- Exact Boolean semantics of canonical `circuitPi`. -/
theorem qEval_circuitPi_iff (c : QCircuit) (ρ : Nat → Bool) {outWire : Nat}
    (hqf : c.inputsQFree = true) (hout : outWire < c.size) :
    qEval ρ (circuitPi c outWire) = true ↔ c.evalWire ρ outWire = true :=
  qEval_circuitPiAt_iff c ρ hqf hout (Nat.le_refl _)

/-! ## Section 3: Polynomial-Size Circuit Compiler for All Cobham `PV₁` Functions & Terms -/

/-- Check that a gate list contains strictly pure logic gates (no `.input q` leaves). -/
def onlyLogicGates : List GateOp → Bool
  | [] => true
  | .input _ :: _ => false
  | _ :: prev => onlyLogicGates prev

/-- Pure-logic circuit extension: `c₂` extends `c₁` by prepending only pure logic gates. -/
def QCircuit.LogicExtends (c₁ c₂ : QCircuit) : Prop :=
  ∃ extra : List GateOp, onlyLogicGates extra = true ∧ c₂.gatesRev = extra ++ c₁.gatesRev

/-- Every `LogicExtends` is an `Extends`. -/
theorem QCircuit.extends_of_logicExtends {c₁ c₂ : QCircuit} (h : c₁.LogicExtends c₂) :
    c₁.Extends c₂ := by
  rcases h with ⟨e, _, he⟩
  exact ⟨e, he⟩

/-- Reflexivity of `LogicExtends`. -/
theorem QCircuit.logicExtends_refl (c : QCircuit) : c.LogicExtends c :=
  ⟨[], rfl, rfl⟩

/-- Transitivity of `LogicExtends`. -/
theorem QCircuit.logicExtends_trans {c₁ c₂ c₃ : QCircuit}
    (h₁₂ : c₁.LogicExtends c₂) (h₂₃ : c₂.LogicExtends c₃) : c₁.LogicExtends c₃ := by
  rcases h₁₂ with ⟨e₁, ho₁, he₁⟩
  rcases h₂₃ with ⟨e₂, ho₂, he₂⟩
  have happ : ∀ l₁ l₂ : List GateOp, onlyLogicGates l₁ = true → onlyLogicGates l₂ = true →
      onlyLogicGates (l₁ ++ l₂) = true := by
    intro l₁ l₂ h1 h2
    induction l₁ with
    | nil => exact h2
    | cons op rest ih =>
        cases op with
        | input _ => exact Bool.noConfusion h1
        | constFalse | constTrue | copy _ | neg _ | and _ _ | or _ _ => exact ih h1
  exact ⟨e₂ ++ e₁, happ e₂ e₁ ho₂ ho₁, by rw [he₂, he₁, List.append_assoc]⟩

/-- Pure-logic extensions preserve `inputsQFree`, `maxFVar`, and `maxLeafSize`. -/
theorem QCircuit.logicExtends_preserves {c₁ c₂ : QCircuit} (h : c₁.LogicExtends c₂) :
    c₂.inputsQFree = c₁.inputsQFree ∧ c₂.maxFVar = c₁.maxFVar ∧ c₂.maxLeafSize = c₁.maxLeafSize := by
  rcases h with ⟨extra, ho, he⟩
  have hgen : ∀ l : List GateOp, onlyLogicGates l = true →
      gatesInputsQFree (l ++ c₁.gatesRev) = gatesInputsQFree c₁.gatesRev ∧
      gatesMaxFVar (l ++ c₁.gatesRev) = gatesMaxFVar c₁.gatesRev ∧
      gatesMaxLeafSize (l ++ c₁.gatesRev) = gatesMaxLeafSize c₁.gatesRev := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, rfl, rfl⟩
    | cons op rest ih =>
        intro hol
        cases op with
        | input _ => exact Bool.noConfusion hol
        | constFalse | constTrue | copy _ | neg _ | and _ _ | or _ _ =>
            have hih := ih hol
            refine ⟨hih.1, ?_, ?_⟩
            · simp only [List.cons_append, gatesMaxFVar, GateOp.maxFVar, Nat.zero_max, hih.2.1]
            · simp only [List.cons_append, gatesMaxLeafSize, GateOp.leafSize, hih.2.2]
              exact Nat.max_eq_right (one_le_gatesMaxLeafSize c₁.gatesRev)
  have hres := hgen extra ho
  simp only [QCircuit.inputsQFree, QCircuit.maxFVar, QCircuit.maxLeafSize, he]
  exact hres

/-- LSB-first natural number evaluation of `W` circuit wires `ws : Fin W → Nat`. -/
def bvEvalWires (c : QCircuit) (ρ : Nat → Bool) : ∀ {W : Nat}, (Fin W → Nat) → Nat
  | 0, _ => 0
  | _ + 1, ws =>
      (if c.evalWire ρ (ws 0) then 1 else 0) + 2 * bvEvalWires c ρ (fun j => ws j.succ)

/-- Exact bit extraction for `bvEvalWires`. -/
theorem testBit_bvEvalWires (c : QCircuit) (ρ : Nat → Bool) :
    ∀ {W : Nat} (ws : Fin W → Nat) (j : Nat),
      (bvEvalWires c ρ ws).testBit j =
        if h : j < W then c.evalWire ρ (ws ⟨j, h⟩) else false
  | 0, _, j => by simp only [bvEvalWires, Nat.zero_testBit, Nat.not_lt_zero, ↓reduceDIte]
  | k + 1, ws, j => by
      have ih := testBit_bvEvalWires c ρ (fun i : Fin k => ws i.succ)
      cases j with
      | zero =>
          simp only [bvEvalWires, Nat.zero_lt_succ, ↓reduceDIte, Nat.testBit_zero]
          cases h0 : c.evalWire ρ (ws 0) <;> simp [h0, Nat.add_mul_mod_self_left]
      | succ j' =>
          simp only [bvEvalWires, Nat.testBit_succ]
          have hdiv : ((if c.evalWire ρ (ws 0) = true then 1 else 0) +
              2 * bvEvalWires c ρ (fun i : Fin k => ws i.succ)) / 2 =
              bvEvalWires c ρ (fun i : Fin k => ws i.succ) := by
            cases c.evalWire ρ (ws 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · simp only [↓reduceIte]; omega
          rw [hdiv, ih j']
          by_cases hj : j' < k
          · have hj' : j' + 1 < k + 1 := Nat.succ_lt_succ hj
            simp only [hj, hj', ↓reduceDIte]; rfl
          · have hj' : ¬(j' + 1 < k + 1) := by omega
            simp only [hj, hj', ↓reduceDIte]

/-- Every `W`-wire vector evaluates strictly below `2 ^ W`. -/
theorem bvEvalWires_lt_two_pow (c : QCircuit) (ρ : Nat → Bool) :
    ∀ {W : Nat} (ws : Fin W → Nat), bvEvalWires c ρ ws < 2 ^ W
  | 0, _ => by simp only [bvEvalWires, Nat.pow_zero]; omega
  | k + 1, ws => by
      have ih := bvEvalWires_lt_two_pow c ρ (fun i : Fin k => ws i.succ)
      simp only [bvEvalWires, Nat.pow_succ]
      cases c.evalWire ρ (ws 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega

/-- `bitLen (bvEvalWires c ρ ws) ≤ W`. -/
theorem bitLen_bvEvalWires_le (c : QCircuit) (ρ : Nat → Bool) {W : Nat} (ws : Fin W → Nat) :
    bitLen (bvEvalWires c ρ ws) ≤ W :=
  bitLen_le_iff_lt_two_pow.mpr (bvEvalWires_lt_two_pow c ρ ws)

/-- Circuit extension preserves `bvEvalWires` on all existing wire vectors. -/
theorem bvEvalWires_of_extends {c₁ c₂ : QCircuit} (h : c₁.Extends c₂) (ρ : Nat → Bool) :
    ∀ {W : Nat} (ws : Fin W → Nat), (∀ j, ws j < c₁.size) →
      bvEvalWires c₂ ρ ws = bvEvalWires c₁ ρ ws
  | 0, _, _ => rfl
  | _ + 1, ws, hlt => by
      simp only [bvEvalWires]
      rw [c₁.evalWire_of_extends h ρ (hlt 0),
        bvEvalWires_of_extends h ρ (fun j => ws j.succ) (fun j => hlt j.succ)]

/-- Bitwise extensionality for `bvEvalWires`. -/
theorem bvEvalWires_eq_of_testBit {c₁ c₂ : QCircuit} {ρ₁ ρ₂ : Nat → Bool} {W₁ W₂ : Nat}
    {u : Fin W₁ → Nat} {v : Fin W₂ → Nat}
    (h : ∀ j : Nat,
      (if h₁ : j < W₁ then c₁.evalWire ρ₁ (u ⟨j, h₁⟩) else false) =
      (if h₂ : j < W₂ then c₂.evalWire ρ₂ (v ⟨j, h₂⟩) else false)) :
    bvEvalWires c₁ ρ₁ u = bvEvalWires c₂ ρ₂ v := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bvEvalWires, testBit_bvEvalWires]
  exact h j

/-- Bundled single-wire pure-logic extension of circuit `c0`. -/
structure CWire (c0 : QCircuit) : Type where
  circuit : QCircuit
  wire : Nat
  ext : c0.LogicExtends circuit
  lt : wire < circuit.size

/-- Bundled `W`-wire bit-vector pure-logic extension of circuit `c0`. -/
structure CWireVec (c0 : QCircuit) (W : Nat) : Type where
  circuit : QCircuit
  wires : Fin W → Nat
  ext : c0.LogicExtends circuit
  lt : ∀ j : Fin W, wires j < circuit.size

/-- Append a single pure-logic gate to `c` and package as a `CWire c`. -/
def addLogicGate (c : QCircuit) (op : GateOp) (hwf : op.wf c.size = true)
    (hlog : onlyLogicGates [op] = true) : CWire c :=
  let res := c.addGate op hwf
  ⟨res.1, res.2, ⟨[op], hlog, rfl⟩,
    by simp only [res, QCircuit.addGate, QCircuit.size, List.length_cons]; omega⟩

/-- Constant `false` wire (1 gate). -/
def addConstFalse (c : QCircuit) : CWire c :=
  addLogicGate c .constFalse rfl rfl

/-- Constant `true` wire (1 gate). -/
def addConstTrue (c : QCircuit) : CWire c :=
  addLogicGate c .constTrue rfl rfl

/-- Copy wire `a` (1 gate). -/
def addCopy (c : QCircuit) (a : Nat) (ha : a < c.size) : CWire c :=
  addLogicGate c (.copy a) (decide_eq_true ha) rfl

/-- Negation wire `¬a` (1 gate). -/
def addNeg (c : QCircuit) (a : Nat) (ha : a < c.size) : CWire c :=
  addLogicGate c (.neg a) (decide_eq_true ha) rfl

/-- Conjunction wire `a ∧ b` (1 gate). -/
def addAnd (c : QCircuit) (a b : Nat) (ha : a < c.size) (hb : b < c.size) : CWire c :=
  addLogicGate c (.and a b) (by simp [GateOp.wf, ha, hb]) rfl

/-- Disjunction wire `a ∨ b` (1 gate). -/
def addOr (c : QCircuit) (a b : Nat) (ha : a < c.size) (hb : b < c.size) : CWire c :=
  addLogicGate c (.or a b) (by simp [GateOp.wf, ha, hb]) rfl

/-- Size and evaluation of `addLogicGate`. -/
theorem addLogicGate_spec (c : QCircuit) (op : GateOp) (hwf : op.wf c.size = true)
    (hlog : onlyLogicGates [op] = true) (ρ : Nat → Bool) :
    (addLogicGate c op hwf hlog).circuit.size = c.size + 1 ∧
    (addLogicGate c op hwf hlog).circuit.evalWire ρ (addLogicGate c op hwf hlog).wire =
      op.eval ρ (c.evalWire ρ) :=
  ⟨rfl, c.evalWire_addGate_new op hwf ρ⟩

/-- Size and evaluation of `addConstFalse`. -/
theorem addConstFalse_spec (c : QCircuit) (ρ : Nat → Bool) :
    (addConstFalse c).circuit.size = c.size + 1 ∧
    (addConstFalse c).circuit.evalWire ρ (addConstFalse c).wire = false :=
  addLogicGate_spec c .constFalse rfl rfl ρ

/-- Size and evaluation of `addConstTrue`. -/
theorem addConstTrue_spec (c : QCircuit) (ρ : Nat → Bool) :
    (addConstTrue c).circuit.size = c.size + 1 ∧
    (addConstTrue c).circuit.evalWire ρ (addConstTrue c).wire = true :=
  addLogicGate_spec c .constTrue rfl rfl ρ

/-- Size and evaluation of `addCopy`. -/
theorem addCopy_spec (c : QCircuit) (a : Nat) (ha : a < c.size) (ρ : Nat → Bool) :
    (addCopy c a ha).circuit.size = c.size + 1 ∧
    (addCopy c a ha).circuit.evalWire ρ (addCopy c a ha).wire = c.evalWire ρ a :=
  addLogicGate_spec c (.copy a) (decide_eq_true ha) rfl ρ

/-- Size and evaluation of `addNeg`. -/
theorem addNeg_spec (c : QCircuit) (a : Nat) (ha : a < c.size) (ρ : Nat → Bool) :
    (addNeg c a ha).circuit.size = c.size + 1 ∧
    (addNeg c a ha).circuit.evalWire ρ (addNeg c a ha).wire = !(c.evalWire ρ a) :=
  addLogicGate_spec c (.neg a) (decide_eq_true ha) rfl ρ

/-- Size and evaluation of `addAnd`. -/
theorem addAnd_spec (c : QCircuit) (a b : Nat) (ha : a < c.size) (hb : b < c.size)
    (ρ : Nat → Bool) :
    (addAnd c a b ha hb).circuit.size = c.size + 1 ∧
    (addAnd c a b ha hb).circuit.evalWire ρ (addAnd c a b ha hb).wire =
      (c.evalWire ρ a && c.evalWire ρ b) :=
  addLogicGate_spec c (.and a b) (by simp [GateOp.wf, ha, hb]) rfl ρ

/-- Size and evaluation of `addOr`. -/
theorem addOr_spec (c : QCircuit) (a b : Nat) (ha : a < c.size) (hb : b < c.size)
    (ρ : Nat → Bool) :
    (addOr c a b ha hb).circuit.size = c.size + 1 ∧
    (addOr c a b ha hb).circuit.evalWire ρ (addOr c a b ha hb).wire =
      (c.evalWire ρ a || c.evalWire ρ b) :=
  addLogicGate_spec c (.or a b) (by simp [GateOp.wf, ha, hb]) rfl ρ

/-- Biconditional wire `a ↔ b` implemented as `(a ∧ b) ∨ (¬a ∧ ¬b)` (5 gates). -/
def addIff (c : QCircuit) (a b : Nat) (ha : a < c.size) (hb : b < c.size) : CWire c :=
  let r1 := addNeg c a ha
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends r1.ext)
  let r2 := addNeg r1.circuit b (Nat.lt_of_lt_of_le hb h1)
  let h2 := r1.circuit.size_le_of_extends (r1.circuit.extends_of_logicExtends r2.ext)
  let r3 := addAnd r2.circuit a b (Nat.lt_of_lt_of_le ha (Nat.le_trans h1 h2))
    (Nat.lt_of_lt_of_le hb (Nat.le_trans h1 h2))
  let h3 := r2.circuit.size_le_of_extends (r2.circuit.extends_of_logicExtends r3.ext)
  let r4 := addAnd r3.circuit r1.wire r2.wire
    (Nat.lt_of_lt_of_le r1.lt (Nat.le_trans h2 h3))
    (Nat.lt_of_lt_of_le r2.lt h3)
  let h4 := r3.circuit.size_le_of_extends (r3.circuit.extends_of_logicExtends r4.ext)
  let r5 := addOr r4.circuit r3.wire r4.wire (Nat.lt_of_lt_of_le r3.lt h4) r4.lt
  ⟨r5.circuit, r5.wire,
    c.logicExtends_trans r1.ext (r1.circuit.logicExtends_trans r2.ext
      (r2.circuit.logicExtends_trans r3.ext (r3.circuit.logicExtends_trans r4.ext r5.ext))),
    r5.lt⟩

/-- Size and exact evaluation of `addIff`. -/
theorem addIff_spec (c : QCircuit) (a b : Nat) (ha : a < c.size) (hb : b < c.size)
    (ρ : Nat → Bool) :
    (addIff c a b ha hb).circuit.size = c.size + 5 ∧
    (addIff c a b ha hb).circuit.evalWire ρ (addIff c a b ha hb).wire =
      (c.evalWire ρ a == c.evalWire ρ b) := by
  dsimp only [addIff]
  let r1 := addNeg c a ha
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends r1.ext)
  let r2 := addNeg r1.circuit b (Nat.lt_of_lt_of_le hb h1)
  let h2 := r1.circuit.size_le_of_extends (r1.circuit.extends_of_logicExtends r2.ext)
  let r3 := addAnd r2.circuit a b (Nat.lt_of_lt_of_le ha (Nat.le_trans h1 h2))
    (Nat.lt_of_lt_of_le hb (Nat.le_trans h1 h2))
  let h3 := r2.circuit.size_le_of_extends (r2.circuit.extends_of_logicExtends r3.ext)
  let r4 := addAnd r3.circuit r1.wire r2.wire
    (Nat.lt_of_lt_of_le r1.lt (Nat.le_trans h2 h3)) (Nat.lt_of_lt_of_le r2.lt h3)
  let h4 := r3.circuit.size_le_of_extends (r3.circuit.extends_of_logicExtends r4.ext)
  let r5 := addOr r4.circuit r3.wire r4.wire (Nat.lt_of_lt_of_le r3.lt h4) r4.lt
  have e1 : r1.circuit.size = c.size + 1 ∧ r1.circuit.evalWire ρ r1.wire = !(c.evalWire ρ a) :=
    addNeg_spec c a ha ρ
  have e2 : r2.circuit.size = r1.circuit.size + 1 ∧
      r2.circuit.evalWire ρ r2.wire = !(r1.circuit.evalWire ρ b) :=
    addNeg_spec r1.circuit b (Nat.lt_of_lt_of_le hb h1) ρ
  have e3 : r3.circuit.size = r2.circuit.size + 1 ∧
      r3.circuit.evalWire ρ r3.wire = (r2.circuit.evalWire ρ a && r2.circuit.evalWire ρ b) :=
    addAnd_spec r2.circuit a b _ _ ρ
  have e4 : r4.circuit.size = r3.circuit.size + 1 ∧
      r4.circuit.evalWire ρ r4.wire = (r3.circuit.evalWire ρ r1.wire && r3.circuit.evalWire ρ r2.wire) :=
    addAnd_spec r3.circuit r1.wire r2.wire _ _ ρ
  have e5 : r5.circuit.size = r4.circuit.size + 1 ∧
      r5.circuit.evalWire ρ r5.wire = (r4.circuit.evalWire ρ r3.wire || r4.circuit.evalWire ρ r4.wire) :=
    addOr_spec r4.circuit r3.wire r4.wire _ _ ρ
  change r5.circuit.size = c.size + 5 ∧ r5.circuit.evalWire ρ r5.wire = _
  refine ⟨by omega, ?_⟩
  rw [e5.2, r3.circuit.evalWire_of_extends (r3.circuit.extends_of_logicExtends r4.ext) ρ r3.lt,
    e4.2, e3.2]
  have e12 := c.extends_of_logicExtends (c.logicExtends_trans r1.ext r2.ext)
  have e13 := r1.circuit.extends_of_logicExtends (r1.circuit.logicExtends_trans r2.ext r3.ext)
  rw [c.evalWire_of_extends e12 ρ ha, c.evalWire_of_extends e12 ρ hb,
    r1.circuit.evalWire_of_extends e13 ρ r1.lt,
    r2.circuit.evalWire_of_extends (r2.circuit.extends_of_logicExtends r3.ext) ρ r2.lt,
    e1.2, e2.2, c.evalWire_of_extends (c.extends_of_logicExtends r1.ext) ρ hb]
  cases c.evalWire ρ a <;> cases c.evalWire ρ b <;> rfl

/-- Multiplexer wire `ite cond t e` implemented as `(cond ∧ t) ∨ (¬cond ∧ e)` (4 gates). -/
def addIte (c : QCircuit) (cond t e : Nat)
    (hc : cond < c.size) (ht : t < c.size) (he : e < c.size) : CWire c :=
  let r1 := addNeg c cond hc
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends r1.ext)
  let r2 := addAnd r1.circuit cond t (Nat.lt_of_lt_of_le hc h1) (Nat.lt_of_lt_of_le ht h1)
  let h2 := r1.circuit.size_le_of_extends (r1.circuit.extends_of_logicExtends r2.ext)
  let r3 := addAnd r2.circuit r1.wire e (Nat.lt_of_lt_of_le r1.lt h2)
    (Nat.lt_of_lt_of_le he (Nat.le_trans h1 h2))
  let h3 := r2.circuit.size_le_of_extends (r2.circuit.extends_of_logicExtends r3.ext)
  let r4 := addOr r3.circuit r2.wire r3.wire (Nat.lt_of_lt_of_le r2.lt h3) r3.lt
  ⟨r4.circuit, r4.wire,
    c.logicExtends_trans r1.ext (r1.circuit.logicExtends_trans r2.ext
      (r2.circuit.logicExtends_trans r3.ext r4.ext)),
    r4.lt⟩

/-- Size and exact evaluation of `addIte`. -/
theorem addIte_spec (c : QCircuit) (cond t e : Nat)
    (hc : cond < c.size) (ht : t < c.size) (he : e < c.size) (ρ : Nat → Bool) :
    (addIte c cond t e hc ht he).circuit.size = c.size + 4 ∧
    (addIte c cond t e hc ht he).circuit.evalWire ρ (addIte c cond t e hc ht he).wire =
      (if c.evalWire ρ cond then c.evalWire ρ t else c.evalWire ρ e) := by
  dsimp only [addIte]
  let r1 := addNeg c cond hc
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends r1.ext)
  let r2 := addAnd r1.circuit cond t (Nat.lt_of_lt_of_le hc h1) (Nat.lt_of_lt_of_le ht h1)
  let h2 := r1.circuit.size_le_of_extends (r1.circuit.extends_of_logicExtends r2.ext)
  let r3 := addAnd r2.circuit r1.wire e (Nat.lt_of_lt_of_le r1.lt h2)
    (Nat.lt_of_lt_of_le he (Nat.le_trans h1 h2))
  let h3 := r2.circuit.size_le_of_extends (r2.circuit.extends_of_logicExtends r3.ext)
  let r4 := addOr r3.circuit r2.wire r3.wire (Nat.lt_of_lt_of_le r2.lt h3) r3.lt
  have e1 : r1.circuit.size = c.size + 1 ∧ r1.circuit.evalWire ρ r1.wire = !(c.evalWire ρ cond) :=
    addNeg_spec c cond hc ρ
  have e2 : r2.circuit.size = r1.circuit.size + 1 ∧
      r2.circuit.evalWire ρ r2.wire = (r1.circuit.evalWire ρ cond && r1.circuit.evalWire ρ t) :=
    addAnd_spec r1.circuit cond t _ _ ρ
  have e3 : r3.circuit.size = r2.circuit.size + 1 ∧
      r3.circuit.evalWire ρ r3.wire = (r2.circuit.evalWire ρ r1.wire && r2.circuit.evalWire ρ e) :=
    addAnd_spec r2.circuit r1.wire e _ _ ρ
  have e4 : r4.circuit.size = r3.circuit.size + 1 ∧
      r4.circuit.evalWire ρ r4.wire = (r3.circuit.evalWire ρ r2.wire || r3.circuit.evalWire ρ r3.wire) :=
    addOr_spec r3.circuit r2.wire r3.wire _ _ ρ
  change r4.circuit.size = c.size + 4 ∧ r4.circuit.evalWire ρ r4.wire = _
  refine ⟨by omega, ?_⟩
  rw [e4.2, r2.circuit.evalWire_of_extends (r2.circuit.extends_of_logicExtends r3.ext) ρ r2.lt,
    e3.2, e2.2]
  have e12 := c.extends_of_logicExtends (c.logicExtends_trans r1.ext r2.ext)
  rw [c.evalWire_of_extends (c.extends_of_logicExtends r1.ext) ρ hc,
    c.evalWire_of_extends (c.extends_of_logicExtends r1.ext) ρ ht,
    r1.circuit.evalWire_of_extends (r1.circuit.extends_of_logicExtends r2.ext) ρ r1.lt,
    c.evalWire_of_extends e12 ρ he, e1.2]
  cases c.evalWire ρ cond <;> cases c.evalWire ρ t <;> cases c.evalWire ρ e <;> rfl

/-- Zero-test wire for a `W`-wire vector (`true ↔ bvEvalWires = 0`, `2 * W + 1` gates). -/
def addIsZero (c : QCircuit) : ∀ {W : Nat} (ws : Fin W → Nat), (∀ j, ws j < c.size) → CWire c
  | 0, _, _ => addConstTrue c
  | _ + 1, ws, hlt =>
      let rRest := addIsZero c (fun j => ws j.succ) (fun j => hlt j.succ)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rRest.ext)
      let rNeg := addNeg rRest.circuit (ws 0) (Nat.lt_of_lt_of_le (hlt 0) h1)
      let h2 := rRest.circuit.size_le_of_extends (rRest.circuit.extends_of_logicExtends rNeg.ext)
      let rAnd := addAnd rNeg.circuit rNeg.wire rRest.wire rNeg.lt (Nat.lt_of_lt_of_le rRest.lt h2)
      ⟨rAnd.circuit, rAnd.wire,
        c.logicExtends_trans rRest.ext (rRest.circuit.logicExtends_trans rNeg.ext rAnd.ext),
        rAnd.lt⟩

/-- Size and exact evaluation of `addIsZero`. -/
theorem addIsZero_spec (c : QCircuit) (ρ : Nat → Bool) :
    ∀ {W : Nat} (ws : Fin W → Nat) (hlt : ∀ j, ws j < c.size),
      (addIsZero c ws hlt).circuit.size = c.size + 2 * W + 1 ∧
      (addIsZero c ws hlt).circuit.evalWire ρ (addIsZero c ws hlt).wire =
        decide (bvEvalWires c ρ ws = 0)
  | 0, _, _ => ⟨rfl, (addLogicGate_spec c .constTrue rfl rfl ρ).2⟩
  | k + 1, ws, hlt => by
      dsimp only [addIsZero]
      let rRest := addIsZero c (fun j : Fin k => ws j.succ) (fun j => hlt j.succ)
      have ih : rRest.circuit.size = c.size + 2 * k + 1 ∧
          rRest.circuit.evalWire ρ rRest.wire =
            decide (bvEvalWires c ρ (fun j : Fin k => ws j.succ) = 0) :=
        addIsZero_spec c ρ (fun j : Fin k => ws j.succ) (fun j => hlt j.succ)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rRest.ext)
      let rNeg := addNeg rRest.circuit (ws 0) (Nat.lt_of_lt_of_le (hlt 0) h1)
      let h2 := rRest.circuit.size_le_of_extends (rRest.circuit.extends_of_logicExtends rNeg.ext)
      let rAnd := addAnd rNeg.circuit rNeg.wire rRest.wire rNeg.lt (Nat.lt_of_lt_of_le rRest.lt h2)
      have eNeg : rNeg.circuit.size = rRest.circuit.size + 1 ∧
          rNeg.circuit.evalWire ρ rNeg.wire = !(rRest.circuit.evalWire ρ (ws 0)) :=
        addNeg_spec rRest.circuit (ws 0) _ ρ
      have eAnd : rAnd.circuit.size = rNeg.circuit.size + 1 ∧
          rAnd.circuit.evalWire ρ rAnd.wire =
            (rNeg.circuit.evalWire ρ rNeg.wire && rNeg.circuit.evalWire ρ rRest.wire) :=
        addAnd_spec rNeg.circuit rNeg.wire rRest.wire _ _ ρ
      change rAnd.circuit.size = c.size + 2 * (k + 1) + 1 ∧ rAnd.circuit.evalWire ρ rAnd.wire = _
      refine ⟨by omega, ?_⟩
      rw [eAnd.2, eNeg.2,
        rRest.circuit.evalWire_of_extends (rRest.circuit.extends_of_logicExtends rNeg.ext) ρ rRest.lt,
        c.evalWire_of_extends (c.extends_of_logicExtends rRest.ext) ρ (hlt 0), ih.2]
      simp only [bvEvalWires]
      by_cases h0 : c.evalWire ρ (ws 0) = true
      · simp only [h0, Bool.not_true, Bool.false_and, ↓reduceIte]
        symm; exact decide_eq_false (by omega)
      · have h0f : c.evalWire ρ (ws 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases hz : bvEvalWires c ρ (fun j : Fin k => ws j.succ) = 0
        · simp [hz]
        · have hz2 : 2 * bvEvalWires c ρ (fun j : Fin k => ws j.succ) ≠ 0 := by omega
          simp [hz, hz2]

/-- Padded bit-vector lookup helper returning a wire `< c.size` (with `zWire` as zero pad). -/
private def padWire {W : Nat} (ws : Fin W → Nat) (zWire j : Nat) : Nat :=
  if h : j < W then ws ⟨j, h⟩ else zWire

private theorem padWire_lt {c : QCircuit} {W : Nat} {ws : Fin W → Nat} {zWire : Nat}
    (hws : ∀ i, ws i < c.size) (hz : zWire < c.size) (j : Nat) :
    padWire ws zWire j < c.size := by
  dsimp only [padWire]; split
  · exact hws _
  · exact hz

/-- Recursive bit-equality circuit over the low `n` padded bits of `u` and `v`. -/
def addBvEqAux (c : QCircuit) {W₁ W₂ : Nat} (u : Fin W₁ → Nat) (v : Fin W₂ → Nat) (zWire : Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) (hz : zWire < c.size) : Nat → CWire c
  | 0 => addConstTrue c
  | k + 1 =>
      let rPrev := addBvEqAux c u v zWire hu hv hz k
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let uk := padWire u zWire k
      let vk := padWire v zWire k
      let rEq := addIff rPrev.circuit uk vk
        (Nat.lt_of_lt_of_le (padWire_lt hu hz k) h1)
        (Nat.lt_of_lt_of_le (padWire_lt hv hz k) h1)
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rEq.ext)
      let rAnd := addAnd rEq.circuit rEq.wire rPrev.wire rEq.lt (Nat.lt_of_lt_of_le rPrev.lt h2)
      ⟨rAnd.circuit, rAnd.wire,
        c.logicExtends_trans rPrev.ext (rPrev.circuit.logicExtends_trans rEq.ext rAnd.ext),
        rAnd.lt⟩

/-- Flexible-width bit-vector equality wire (`true ↔ bvEvalWires u = bvEvalWires v`). -/
def addBvEqFlex (c : QCircuit) {W₁ W₂ : Nat} (u : Fin W₁ → Nat) (v : Fin W₂ → Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) : CWire c :=
  let rz := addConstFalse c
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let rEq := addBvEqAux rz.circuit u v rz.wire
    (fun j => Nat.lt_of_lt_of_le (hu j) hz)
    (fun j => Nat.lt_of_lt_of_le (hv j) hz) rz.lt (Nat.max W₁ W₂)
  ⟨rEq.circuit, rEq.wire, c.logicExtends_trans rz.ext rEq.ext, rEq.lt⟩

private theorem addBvEqAux_spec (c : QCircuit) (ρ : Nat → Bool) {W₁ W₂ : Nat}
    (u : Fin W₁ → Nat) (v : Fin W₂ → Nat) (zWire : Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) (hz : zWire < c.size)
    (hzF : c.evalWire ρ zWire = false) :
    ∀ n : Nat,
      (addBvEqAux c u v zWire hu hv hz n).circuit.size = c.size + 6 * n + 1 ∧
      ((addBvEqAux c u v zWire hu hv hz n).circuit.evalWire ρ
        (addBvEqAux c u v zWire hu hv hz n).wire = true ↔
        ∀ j < n, (bvEvalWires c ρ u).testBit j = (bvEvalWires c ρ v).testBit j)
  | 0 => by
      dsimp only [addBvEqAux]
      have hT := addConstTrue_spec c ρ
      refine ⟨by omega, ?_⟩
      rw [hT.2]
      exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1 => by
      dsimp only [addBvEqAux]
      let rPrev := addBvEqAux c u v zWire hu hv hz k
      have ih : rPrev.circuit.size = c.size + 6 * k + 1 ∧
          (rPrev.circuit.evalWire ρ rPrev.wire = true ↔
            ∀ j < k, (bvEvalWires c ρ u).testBit j = (bvEvalWires c ρ v).testBit j) :=
        addBvEqAux_spec c ρ u v zWire hu hv hz hzF k
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let rEq := addIff rPrev.circuit (padWire u zWire k) (padWire v zWire k)
        (Nat.lt_of_lt_of_le (padWire_lt hu hz k) h1)
        (Nat.lt_of_lt_of_le (padWire_lt hv hz k) h1)
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rEq.ext)
      let rAnd := addAnd rEq.circuit rEq.wire rPrev.wire rEq.lt (Nat.lt_of_lt_of_le rPrev.lt h2)
      have eEq : rEq.circuit.size = rPrev.circuit.size + 5 ∧
          rEq.circuit.evalWire ρ rEq.wire =
            (rPrev.circuit.evalWire ρ (padWire u zWire k) ==
              rPrev.circuit.evalWire ρ (padWire v zWire k)) :=
        addIff_spec rPrev.circuit (padWire u zWire k) (padWire v zWire k) _ _ ρ
      have eAnd : rAnd.circuit.size = rEq.circuit.size + 1 ∧
          rAnd.circuit.evalWire ρ rAnd.wire =
            (rEq.circuit.evalWire ρ rEq.wire && rEq.circuit.evalWire ρ rPrev.wire) :=
        addAnd_spec rEq.circuit rEq.wire rPrev.wire _ _ ρ
      change rAnd.circuit.size = c.size + 6 * (k + 1) + 1 ∧ (rAnd.circuit.evalWire ρ rAnd.wire = true ↔ _)
      refine ⟨by omega, ?_⟩
      rw [eAnd.2, Bool.and_eq_true, eEq.2,
        rPrev.circuit.evalWire_of_extends (rPrev.circuit.extends_of_logicExtends rEq.ext) ρ rPrev.lt,
        c.evalWire_of_extends (c.extends_of_logicExtends rPrev.ext) ρ (padWire_lt hu hz k),
        c.evalWire_of_extends (c.extends_of_logicExtends rPrev.ext) ρ (padWire_lt hv hz k),
        beq_iff_eq, ih.2]
      have hpadU : c.evalWire ρ (padWire u zWire k) = (bvEvalWires c ρ u).testBit k := by
        rw [testBit_bvEvalWires]; dsimp only [padWire]; split
        · rfl
        · exact hzF
      have hpadV : c.evalWire ρ (padWire v zWire k) = (bvEvalWires c ρ v).testBit k := by
        rw [testBit_bvEvalWires]; dsimp only [padWire]; split
        · rfl
        · exact hzF
      rw [hpadU, hpadV]
      constructor
      · rintro ⟨hk, hlt⟩ j hj
        by_cases hjk : j < k
        · exact hlt j hjk
        · have heq : j = k := by omega
          subst heq; exact hk
      · intro hall
        exact ⟨hall k (Nat.lt_succ_self k), fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩

/-- Size and exact semantic specification of `addBvEqFlex`. -/
theorem addBvEqFlex_spec (c : QCircuit) (ρ : Nat → Bool) {W₁ W₂ : Nat}
    (u : Fin W₁ → Nat) (v : Fin W₂ → Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) :
    (addBvEqFlex c u v hu hv).circuit.size = c.size + 6 * Nat.max W₁ W₂ + 2 ∧
    (addBvEqFlex c u v hu hv).circuit.evalWire ρ (addBvEqFlex c u v hu hv).wire =
      decide (bvEvalWires c ρ u = bvEvalWires c ρ v) := by
  dsimp only [addBvEqFlex]
  let rz := addConstFalse c
  have ez : rz.circuit.size = c.size + 1 ∧ rz.circuit.evalWire ρ rz.wire = false :=
    addConstFalse_spec c ρ
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let hu' : ∀ j, u j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hu j) hz
  let hv' : ∀ j, v j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hv j) hz
  let rEq := addBvEqAux rz.circuit u v rz.wire hu' hv' rz.lt (Nat.max W₁ W₂)
  have haux : rEq.circuit.size = rz.circuit.size + 6 * Nat.max W₁ W₂ + 1 ∧
      (rEq.circuit.evalWire ρ rEq.wire = true ↔
        ∀ j < Nat.max W₁ W₂, (bvEvalWires rz.circuit ρ u).testBit j =
          (bvEvalWires rz.circuit ρ v).testBit j) :=
    addBvEqAux_spec rz.circuit ρ u v rz.wire hu' hv' rz.lt ez.2 (Nat.max W₁ W₂)
  change rEq.circuit.size = c.size + 6 * Nat.max W₁ W₂ + 2 ∧ rEq.circuit.evalWire ρ rEq.wire = _
  refine ⟨by omega, ?_⟩
  have hvu : bvEvalWires rz.circuit ρ u = bvEvalWires c ρ u :=
    bvEvalWires_of_extends (c.extends_of_logicExtends rz.ext) ρ u hu
  have hvv : bvEvalWires rz.circuit ρ v = bvEvalWires c ρ v :=
    bvEvalWires_of_extends (c.extends_of_logicExtends rz.ext) ρ v hv
  apply Bool.eq_iff_iff.mpr
  rw [haux.2, hvu, hvv, decide_eq_true_iff]
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < Nat.max W₁ W₂
    · exact hall j hj
    · rw [testBit_bvEvalWires, testBit_bvEvalWires]
      have h1 : ¬(j < W₁) := fun h => hj (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))
      have h2 : ¬(j < W₂) := fun h => hj (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _))
      simp [h1, h2]
  · intro heq j _; rw [heq]

/-- Recursive LSB-to-MSB unsigned comparison circuit `u % 2^n ≤ v % 2^n` (5 gates per bit). -/
def addBvLeAux (c : QCircuit) {W₁ W₂ : Nat} (u : Fin W₁ → Nat) (v : Fin W₂ → Nat) (zWire : Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) (hz : zWire < c.size) : Nat → CWire c
  | 0 => addConstTrue c
  | k + 1 =>
      let rPrev := addBvLeAux c u v zWire hu hv hz k
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let uk := padWire u zWire k
      let vk := padWire v zWire k
      let rNu := addNeg rPrev.circuit uk (Nat.lt_of_lt_of_le (padWire_lt hu hz k) h1)
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rNu.ext)
      let rLt := addAnd rNu.circuit rNu.wire vk rNu.lt
        (Nat.lt_of_lt_of_le (padWire_lt hv hz k) (Nat.le_trans h1 h2))
      let h3 := rNu.circuit.size_le_of_extends (rNu.circuit.extends_of_logicExtends rLt.ext)
      let rImp := addOr rLt.circuit rNu.wire vk
        (Nat.lt_of_lt_of_le rNu.lt h3)
        (Nat.lt_of_lt_of_le (padWire_lt hv hz k) (Nat.le_trans h1 (Nat.le_trans h2 h3)))
      let h4 := rLt.circuit.size_le_of_extends (rLt.circuit.extends_of_logicExtends rImp.ext)
      let rEqLe := addAnd rImp.circuit rImp.wire rPrev.wire rImp.lt
        (Nat.lt_of_lt_of_le rPrev.lt (Nat.le_trans h2 (Nat.le_trans h3 h4)))
      let h5 := rImp.circuit.size_le_of_extends (rImp.circuit.extends_of_logicExtends rEqLe.ext)
      let rRes := addOr rEqLe.circuit rLt.wire rEqLe.wire
        (Nat.lt_of_lt_of_le rLt.lt (Nat.le_trans h4 h5)) rEqLe.lt
      ⟨rRes.circuit, rRes.wire,
        c.logicExtends_trans rPrev.ext (rPrev.circuit.logicExtends_trans rNu.ext
          (rNu.circuit.logicExtends_trans rLt.ext (rLt.circuit.logicExtends_trans rImp.ext
            (rImp.circuit.logicExtends_trans rEqLe.ext rRes.ext)))),
        rRes.lt⟩

/-- Flexible-width bit-vector comparison wire (`true ↔ bvEvalWires u ≤ bvEvalWires v`). -/
def addBvLeFlex (c : QCircuit) {W₁ W₂ : Nat} (u : Fin W₁ → Nat) (v : Fin W₂ → Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) : CWire c :=
  let rz := addConstFalse c
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let rLe := addBvLeAux rz.circuit u v rz.wire
    (fun j => Nat.lt_of_lt_of_le (hu j) hz)
    (fun j => Nat.lt_of_lt_of_le (hv j) hz) rz.lt (Nat.max W₁ W₂)
  ⟨rLe.circuit, rLe.wire, c.logicExtends_trans rz.ext rLe.ext, rLe.lt⟩

private theorem mod_two_pow_succ_eq (x k : Nat) :
    x % 2 ^ (k + 1) = x % 2 ^ k + (if x.testBit k then 1 else 0) * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hlt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
  rw [Nat.testBit_mod_two_pow]
  by_cases hjk : j < k
  · have hjk1 : j < k + 1 := Nat.lt_succ_of_lt hjk
    simp only [hjk1, decide_true, Bool.true_and]
    cases x.testBit k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero,
        Nat.testBit_mod_two_pow, hjk, decide_true, Bool.true_and]
    · simp only [↓reduceIte, Nat.one_mul]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hkpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
        have heq : k = j + (1 + (k - j - 1)) := by omega
        conv_lhs => rw [heq, Nat.pow_add, Nat.pow_add, Nat.pow_one]
      have hdiv : (x % 2 ^ k + 2 ^ k) / 2 ^ j = (x % 2 ^ k) / 2 ^ j + 2 * 2 ^ (k - j - 1) := by
        rw [hkpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      rw [hdiv, Nat.add_mul_mod_self_left,
        ← Nat.testBit_eq_decide_div_mod_eq, ← Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_mod_two_pow, decide_eq_true hjk, Bool.true_and]
  · by_cases heq : j = k
    · subst heq
      simp only [Nat.lt_succ_self, decide_true, Bool.true_and]
      cases hx : x.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero,
          Nat.testBit_mod_two_pow, Nat.lt_irrefl, decide_false, Bool.false_and]
      · simp only [↓reduceIte, Nat.one_mul]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (x % 2 ^ j + 2 ^ j) / 2 ^ j = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
        rw [hdiv]
        rfl
    · have hge : ¬(j < k + 1) := by omega
      simp only [hge, decide_false, Bool.false_and]
      symm
      apply Nat.testBit_eq_false_of_lt
      have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (Nat.le_succ 1) (by omega)
      have hstep : x % 2 ^ k + (if x.testBit k = true then 1 else 0) * 2 ^ k < 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        cases x.testBit k <;> simp <;> omega
      exact Nat.lt_of_lt_of_le hstep hpow

private theorem le_mod_two_pow_succ_step (a b k : Nat) :
    decide (a % 2 ^ (k + 1) ≤ b % 2 ^ (k + 1)) =
      ((!(a.testBit k) && b.testBit k) ||
        ((!(a.testBit k) || b.testBit k) && decide (a % 2 ^ k ≤ b % 2 ^ k))) := by
  have ha := mod_two_pow_succ_eq a k
  have hb := mod_two_pow_succ_eq b k
  have hal : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (Nat.two_pow_pos k)
  have hbl : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
  rw [ha, hb]
  cases a.testBit k <;> cases b.testBit k <;>
    simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.true_or,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.one_mul, Nat.add_zero]
  · exact decide_eq_true (by omega)
  · exact decide_eq_false (by omega)
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    omega

private theorem addBvLeAux_spec (c : QCircuit) (ρ : Nat → Bool) {W₁ W₂ : Nat}
    (u : Fin W₁ → Nat) (v : Fin W₂ → Nat) (zWire : Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) (hz : zWire < c.size)
    (hzF : c.evalWire ρ zWire = false) :
    ∀ n : Nat,
      (addBvLeAux c u v zWire hu hv hz n).circuit.size = c.size + 5 * n + 1 ∧
      (addBvLeAux c u v zWire hu hv hz n).circuit.evalWire ρ
        (addBvLeAux c u v zWire hu hv hz n).wire =
        decide (bvEvalWires c ρ u % 2 ^ n ≤ bvEvalWires c ρ v % 2 ^ n)
  | 0 => by
      dsimp only [addBvLeAux]
      have hT := addConstTrue_spec c ρ
      refine ⟨by omega, ?_⟩
      rw [hT.2]; simp only [Nat.pow_zero, Nat.mod_one, Nat.le_refl, decide_true]
  | k + 1 => by
      dsimp only [addBvLeAux]
      let rPrev := addBvLeAux c u v zWire hu hv hz k
      have ih : rPrev.circuit.size = c.size + 5 * k + 1 ∧
          rPrev.circuit.evalWire ρ rPrev.wire =
            decide (bvEvalWires c ρ u % 2 ^ k ≤ bvEvalWires c ρ v % 2 ^ k) :=
        addBvLeAux_spec c ρ u v zWire hu hv hz hzF k
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let uk := padWire u zWire k
      let vk := padWire v zWire k
      let rNu := addNeg rPrev.circuit uk (Nat.lt_of_lt_of_le (padWire_lt hu hz k) h1)
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rNu.ext)
      let rLt := addAnd rNu.circuit rNu.wire vk rNu.lt
        (Nat.lt_of_lt_of_le (padWire_lt hv hz k) (Nat.le_trans h1 h2))
      let h3 := rNu.circuit.size_le_of_extends (rNu.circuit.extends_of_logicExtends rLt.ext)
      let rImp := addOr rLt.circuit rNu.wire vk (Nat.lt_of_lt_of_le rNu.lt h3)
        (Nat.lt_of_lt_of_le (padWire_lt hv hz k) (Nat.le_trans h1 (Nat.le_trans h2 h3)))
      let h4 := rLt.circuit.size_le_of_extends (rLt.circuit.extends_of_logicExtends rImp.ext)
      let rEqLe := addAnd rImp.circuit rImp.wire rPrev.wire rImp.lt
        (Nat.lt_of_lt_of_le rPrev.lt (Nat.le_trans h2 (Nat.le_trans h3 h4)))
      let h5 := rImp.circuit.size_le_of_extends (rImp.circuit.extends_of_logicExtends rEqLe.ext)
      let rRes := addOr rEqLe.circuit rLt.wire rEqLe.wire
        (Nat.lt_of_lt_of_le rLt.lt (Nat.le_trans h4 h5)) rEqLe.lt
      have eNu : rNu.circuit.size = rPrev.circuit.size + 1 ∧
          rNu.circuit.evalWire ρ rNu.wire = !(rPrev.circuit.evalWire ρ uk) :=
        addNeg_spec rPrev.circuit uk _ ρ
      have eLt : rLt.circuit.size = rNu.circuit.size + 1 ∧
          rLt.circuit.evalWire ρ rLt.wire =
            (rNu.circuit.evalWire ρ rNu.wire && rNu.circuit.evalWire ρ vk) :=
        addAnd_spec rNu.circuit rNu.wire vk _ _ ρ
      have eImp : rImp.circuit.size = rLt.circuit.size + 1 ∧
          rImp.circuit.evalWire ρ rImp.wire =
            (rLt.circuit.evalWire ρ rNu.wire || rLt.circuit.evalWire ρ vk) :=
        addOr_spec rLt.circuit rNu.wire vk _ _ ρ
      have eEqLe : rEqLe.circuit.size = rImp.circuit.size + 1 ∧
          rEqLe.circuit.evalWire ρ rEqLe.wire =
            (rImp.circuit.evalWire ρ rImp.wire && rImp.circuit.evalWire ρ rPrev.wire) :=
        addAnd_spec rImp.circuit rImp.wire rPrev.wire _ _ ρ
      have eRes : rRes.circuit.size = rEqLe.circuit.size + 1 ∧
          rRes.circuit.evalWire ρ rRes.wire =
            (rEqLe.circuit.evalWire ρ rLt.wire || rEqLe.circuit.evalWire ρ rEqLe.wire) :=
        addOr_spec rEqLe.circuit rLt.wire rEqLe.wire _ _ ρ
      change rRes.circuit.size = c.size + 5 * (k + 1) + 1 ∧ rRes.circuit.evalWire ρ rRes.wire = _
      refine ⟨by omega, ?_⟩
      rw [eRes.2]
      have eLt_to_EqLe := rLt.circuit.extends_of_logicExtends
        (rLt.circuit.logicExtends_trans rImp.ext rEqLe.ext)
      have ePrev_to_Imp := rPrev.circuit.extends_of_logicExtends
        (rPrev.circuit.logicExtends_trans rNu.ext (rNu.circuit.logicExtends_trans rLt.ext rImp.ext))
      have eC_to_Nu := c.extends_of_logicExtends (c.logicExtends_trans rPrev.ext rNu.ext)
      have eC_to_Lt := c.extends_of_logicExtends
        (c.logicExtends_trans rPrev.ext (rPrev.circuit.logicExtends_trans rNu.ext rLt.ext))
      rw [rLt.circuit.evalWire_of_extends eLt_to_EqLe ρ rLt.lt, eEqLe.2,
        eLt.2, eImp.2, rPrev.circuit.evalWire_of_extends ePrev_to_Imp ρ rPrev.lt,
        rNu.circuit.evalWire_of_extends (rNu.circuit.extends_of_logicExtends rLt.ext) ρ rNu.lt,
        eNu.2,
        c.evalWire_of_extends (c.extends_of_logicExtends rPrev.ext) ρ (padWire_lt hu hz k),
        c.evalWire_of_extends eC_to_Nu ρ (padWire_lt hv hz k),
        c.evalWire_of_extends eC_to_Lt ρ (padWire_lt hv hz k), ih.2]
      have hpadU : c.evalWire ρ uk = (bvEvalWires c ρ u).testBit k := by
        rw [testBit_bvEvalWires]; dsimp only [uk, padWire]; split
        · rfl
        · exact hzF
      have hpadV : c.evalWire ρ vk = (bvEvalWires c ρ v).testBit k := by
        rw [testBit_bvEvalWires]; dsimp only [vk, padWire]; split
        · rfl
        · exact hzF
      rw [hpadU, hpadV, le_mod_two_pow_succ_step]

/-- Size and exact semantic specification of `addBvLeFlex`. -/
theorem addBvLeFlex_spec (c : QCircuit) (ρ : Nat → Bool) {W₁ W₂ : Nat}
    (u : Fin W₁ → Nat) (v : Fin W₂ → Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) :
    (addBvLeFlex c u v hu hv).circuit.size = c.size + 5 * Nat.max W₁ W₂ + 2 ∧
    (addBvLeFlex c u v hu hv).circuit.evalWire ρ (addBvLeFlex c u v hu hv).wire =
      decide (bvEvalWires c ρ u ≤ bvEvalWires c ρ v) := by
  dsimp only [addBvLeFlex]
  let rz := addConstFalse c
  have ez : rz.circuit.size = c.size + 1 ∧ rz.circuit.evalWire ρ rz.wire = false :=
    addConstFalse_spec c ρ
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let hu' : ∀ j, u j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hu j) hz
  let hv' : ∀ j, v j < rz.circuit.size := fun j => Nat.lt_of_lt_of_le (hv j) hz
  let rLe := addBvLeAux rz.circuit u v rz.wire hu' hv' rz.lt (Nat.max W₁ W₂)
  have haux : rLe.circuit.size = rz.circuit.size + 5 * Nat.max W₁ W₂ + 1 ∧
      rLe.circuit.evalWire ρ rLe.wire =
        decide (bvEvalWires rz.circuit ρ u % 2 ^ Nat.max W₁ W₂ ≤
          bvEvalWires rz.circuit ρ v % 2 ^ Nat.max W₁ W₂) :=
    addBvLeAux_spec rz.circuit ρ u v rz.wire hu' hv' rz.lt ez.2 (Nat.max W₁ W₂)
  change rLe.circuit.size = c.size + 5 * Nat.max W₁ W₂ + 2 ∧ rLe.circuit.evalWire ρ rLe.wire = _
  refine ⟨by omega, ?_⟩
  rw [haux.2,
    bvEvalWires_of_extends (c.extends_of_logicExtends rz.ext) ρ u hu,
    bvEvalWires_of_extends (c.extends_of_logicExtends rz.ext) ρ v hv]
  have hlt1 : bvEvalWires c ρ u < 2 ^ Nat.max W₁ W₂ :=
    Nat.lt_of_lt_of_le (bvEvalWires_lt_two_pow c ρ u)
      (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_max_left _ _))
  have hlt2 : bvEvalWires c ρ v < 2 ^ Nat.max W₁ W₂ :=
    Nat.lt_of_lt_of_le (bvEvalWires_lt_two_pow c ρ v)
      (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_max_right _ _))
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]

/-- Bitwise multiplexer on two wire vectors of possibly different widths, producing width `W`
(zero-padding shorter inputs). -/
def addBvIteAux (c : QCircuit) (cond : Nat) {W₁ W₂ : Nat}
    (t : Fin W₁ → Nat) (e : Fin W₂ → Nat) (zWire : Nat)
    (hc : cond < c.size) (ht : ∀ j, t j < c.size) (he : ∀ j, e j < c.size) (hz : zWire < c.size) :
    (W : Nat) → CWireVec c W
  | 0 => ⟨c, Fin.elim0, c.logicExtends_refl, fun j => Fin.elim0 j⟩
  | k + 1 =>
      let rPrev := addBvIteAux c cond t e zWire hc ht he hz k
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let rBit := addIte rPrev.circuit cond (padWire t zWire k) (padWire e zWire k)
        (Nat.lt_of_lt_of_le hc h1)
        (Nat.lt_of_lt_of_le (padWire_lt ht hz k) h1)
        (Nat.lt_of_lt_of_le (padWire_lt he hz k) h1)
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rBit.ext)
      ⟨rBit.circuit,
        fun j : Fin (k + 1) => if h : j.val < k then rPrev.wires ⟨j.val, h⟩ else rBit.wire,
        c.logicExtends_trans rPrev.ext rBit.ext,
        fun j => by
          split
          · exact Nat.lt_of_lt_of_le (rPrev.lt _) h2
          · exact rBit.lt⟩

/-- Bitwise vector multiplexer `ite cond t e` at output width `W` (`4 * W + 1` gates). -/
def addBvIte (c : QCircuit) (W : Nat) (cond : Nat) {W₁ W₂ : Nat}
    (t : Fin W₁ → Nat) (e : Fin W₂ → Nat)
    (hc : cond < c.size) (ht : ∀ j, t j < c.size) (he : ∀ j, e j < c.size) : CWireVec c W :=
  let rz := addConstFalse c
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let rVec := addBvIteAux rz.circuit cond t e rz.wire
    (Nat.lt_of_lt_of_le hc hz)
    (fun j => Nat.lt_of_lt_of_le (ht j) hz)
    (fun j => Nat.lt_of_lt_of_le (he j) hz) rz.lt W
  ⟨rVec.circuit, rVec.wires, c.logicExtends_trans rz.ext rVec.ext, rVec.lt⟩

private theorem addBvIteAux_spec (c : QCircuit) (ρ : Nat → Bool) (cond : Nat) {W₁ W₂ : Nat}
    (t : Fin W₁ → Nat) (e : Fin W₂ → Nat) (zWire : Nat)
    (hc : cond < c.size) (ht : ∀ j, t j < c.size) (he : ∀ j, e j < c.size)
    (hz : zWire < c.size) (hzF : c.evalWire ρ zWire = false) :
    ∀ W : Nat,
      (addBvIteAux c cond t e zWire hc ht he hz W).circuit.size = c.size + 4 * W ∧
      ∀ j : Fin W,
        (addBvIteAux c cond t e zWire hc ht he hz W).circuit.evalWire ρ
          ((addBvIteAux c cond t e zWire hc ht he hz W).wires j) =
          if c.evalWire ρ cond then (bvEvalWires c ρ t).testBit j.val
          else (bvEvalWires c ρ e).testBit j.val
  | 0 => ⟨rfl, fun j => Fin.elim0 j⟩
  | k + 1 => by
      dsimp only [addBvIteAux]
      let rPrev := addBvIteAux c cond t e zWire hc ht he hz k
      have ih : rPrev.circuit.size = c.size + 4 * k ∧
          ∀ j : Fin k, rPrev.circuit.evalWire ρ (rPrev.wires j) =
            if c.evalWire ρ cond then (bvEvalWires c ρ t).testBit j.val
            else (bvEvalWires c ρ e).testBit j.val :=
        addBvIteAux_spec c ρ cond t e zWire hc ht he hz hzF k
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let rBit := addIte rPrev.circuit cond (padWire t zWire k) (padWire e zWire k)
        (Nat.lt_of_lt_of_le hc h1)
        (Nat.lt_of_lt_of_le (padWire_lt ht hz k) h1)
        (Nat.lt_of_lt_of_le (padWire_lt he hz k) h1)
      have eBit : rBit.circuit.size = rPrev.circuit.size + 4 ∧
          rBit.circuit.evalWire ρ rBit.wire =
            if rPrev.circuit.evalWire ρ cond then rPrev.circuit.evalWire ρ (padWire t zWire k)
            else rPrev.circuit.evalWire ρ (padWire e zWire k) :=
        addIte_spec rPrev.circuit cond (padWire t zWire k) (padWire e zWire k) _ _ _ ρ
      change rBit.circuit.size = c.size + 4 * (k + 1) ∧
        ∀ j : Fin (k + 1), rBit.circuit.evalWire ρ
          (if h : j.val < k then rPrev.wires ⟨j.val, h⟩ else rBit.wire) = _
      refine ⟨by omega, fun j => ?_⟩
      by_cases hjk : j.val < k
      · simp only [hjk, ↓reduceDIte]
        rw [rPrev.circuit.evalWire_of_extends (rPrev.circuit.extends_of_logicExtends rBit.ext) ρ
          (rPrev.lt ⟨j.val, hjk⟩)]
        exact ih.2 ⟨j.val, hjk⟩
      · have hjeq : j.val = k := by omega
        simp only [hjk, ↓reduceDIte]
        rw [hjeq, eBit.2,
          c.evalWire_of_extends (c.extends_of_logicExtends rPrev.ext) ρ hc,
          c.evalWire_of_extends (c.extends_of_logicExtends rPrev.ext) ρ (padWire_lt ht hz k),
          c.evalWire_of_extends (c.extends_of_logicExtends rPrev.ext) ρ (padWire_lt he hz k)]
        have hpt : c.evalWire ρ (padWire t zWire k) = (bvEvalWires c ρ t).testBit k := by
          rw [testBit_bvEvalWires]; dsimp only [padWire]; split
          · rfl
          · exact hzF
        have hpe : c.evalWire ρ (padWire e zWire k) = (bvEvalWires c ρ e).testBit k := by
          rw [testBit_bvEvalWires]; dsimp only [padWire]; split
          · rfl
          · exact hzF
        rw [hpt, hpe]

/-- Size and exact value of `addBvIte` whenever the selected branch fits in `W` bits. -/
theorem addBvIte_spec (c : QCircuit) (ρ : Nat → Bool) (W : Nat) (cond : Nat) {W₁ W₂ : Nat}
    (t : Fin W₁ → Nat) (e : Fin W₂ → Nat)
    (hc : cond < c.size) (ht : ∀ j, t j < c.size) (he : ∀ j, e j < c.size)
    (hFit : (if c.evalWire ρ cond then bvEvalWires c ρ t else bvEvalWires c ρ e) < 2 ^ W) :
    (addBvIte c W cond t e hc ht he).circuit.size = c.size + 4 * W + 1 ∧
    bvEvalWires (addBvIte c W cond t e hc ht he).circuit ρ
      (addBvIte c W cond t e hc ht he).wires =
      if c.evalWire ρ cond then bvEvalWires c ρ t else bvEvalWires c ρ e := by
  dsimp only [addBvIte]
  let rz := addConstFalse c
  have ez : rz.circuit.size = c.size + 1 ∧ rz.circuit.evalWire ρ rz.wire = false :=
    addConstFalse_spec c ρ
  let hz := c.size_le_of_extends (c.extends_of_logicExtends rz.ext)
  let rVec := addBvIteAux rz.circuit cond t e rz.wire
    (Nat.lt_of_lt_of_le hc hz)
    (fun j => Nat.lt_of_lt_of_le (ht j) hz)
    (fun j => Nat.lt_of_lt_of_le (he j) hz) rz.lt W
  have haux : rVec.circuit.size = rz.circuit.size + 4 * W ∧
      ∀ j : Fin W, rVec.circuit.evalWire ρ (rVec.wires j) =
        if rz.circuit.evalWire ρ cond then (bvEvalWires rz.circuit ρ t).testBit j.val
        else (bvEvalWires rz.circuit ρ e).testBit j.val :=
    addBvIteAux_spec rz.circuit ρ cond t e rz.wire
      (Nat.lt_of_lt_of_le hc hz)
      (fun j => Nat.lt_of_lt_of_le (ht j) hz)
      (fun j => Nat.lt_of_lt_of_le (he j) hz) rz.lt ez.2 W
  change rVec.circuit.size = c.size + 4 * W + 1 ∧ bvEvalWires rVec.circuit ρ rVec.wires = _
  refine ⟨by omega, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bvEvalWires]
  by_cases hj : j < W
  · simp only [hj, ↓reduceDIte]
    rw [haux.2 ⟨j, hj⟩,
      c.evalWire_of_extends (c.extends_of_logicExtends rz.ext) ρ hc,
      bvEvalWires_of_extends (c.extends_of_logicExtends rz.ext) ρ t ht,
      bvEvalWires_of_extends (c.extends_of_logicExtends rz.ext) ρ e he]
    cases c.evalWire ρ cond <;> rfl
  · simp only [hj, ↓reduceDIte]
    symm
    apply Nat.testBit_eq_false_of_lt
    exact Nat.lt_of_lt_of_le hFit (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))

/-- Suffix-OR bit-vector: wire `j` is `true ↔ ∃ k ≥ j, ws k = true` (`↔ j < bitLen (val ws)`). -/
def addSuffixOr (c : QCircuit) : ∀ {W : Nat} (ws : Fin W → Nat), (∀ j, ws j < c.size) → CWireVec c W
  | 0, _, _ => ⟨c, Fin.elim0, c.logicExtends_refl, fun j => Fin.elim0 j⟩
  | 1, ws, hlt => ⟨c, ws, c.logicExtends_refl, hlt⟩
  | k + 2, ws, hlt =>
      let rHi := addSuffixOr c (fun j : Fin (k + 1) => ws j.succ) (fun j => hlt j.succ)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rHi.ext)
      let r0 := addOr rHi.circuit (ws 0) (rHi.wires 0) (Nat.lt_of_lt_of_le (hlt 0) h1) (rHi.lt 0)
      let h2 := rHi.circuit.size_le_of_extends (rHi.circuit.extends_of_logicExtends r0.ext)
      ⟨r0.circuit,
        Fin.cases r0.wire rHi.wires,
        c.logicExtends_trans rHi.ext r0.ext,
        fun j => by
          cases j using Fin.cases with
          | zero => exact r0.lt
          | succ i => exact Nat.lt_of_lt_of_le (rHi.lt i) h2⟩

private theorem testBit_ge_iff_lt_bitLen (x j : Nat) :
    (∃ k, j ≤ k ∧ x.testBit k = true) ↔ j < bitLen x := by
  constructor
  · rintro ⟨k, hjk, hk⟩
    by_contra hge
    have hlt : x < 2 ^ k := Nat.lt_of_lt_of_le (lt_two_pow_bitLen x)
      (Nat.pow_le_pow_right (Nat.le_succ 1) (by omega))
    rw [Nat.testBit_eq_false_of_lt hlt] at hk
    exact Bool.noConfusion hk
  · intro hj
    have hne : x ≠ 0 := by intro h0; subst h0; simp only [bitLen_zero] at hj; omega
    refine ⟨bitLen x - 1, by omega, ?_⟩
    have hlo : 2 ^ (bitLen x - 1) ≤ x := two_pow_bitLen_pred_le hne
    have hhi : x < 2 ^ bitLen x := lt_two_pow_bitLen x
    have hdiv : x / 2 ^ (bitLen x - 1) = 1 := by
      have h2 : 2 ^ bitLen x = 2 * 2 ^ (bitLen x - 1) := by
        have hpos : 1 ≤ bitLen x := by omega
        have heq : bitLen x = (bitLen x - 1) + 1 := by omega
        conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
      have hge1 : 1 ≤ x / 2 ^ (bitLen x - 1) :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
      have hlt2 : x / 2 ^ (bitLen x - 1) < 2 :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← h2]; exact hhi)
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    rfl

/-- Size and exact specification of `addSuffixOr`: bit `j` is `decide (j < bitLen (val ws))`. -/
theorem addSuffixOr_spec (c : QCircuit) (ρ : Nat → Bool) :
    ∀ {W : Nat} (ws : Fin W → Nat) (hlt : ∀ j, ws j < c.size),
      (addSuffixOr c ws hlt).circuit.size ≤ c.size + W ∧
      ∀ j : Fin W,
        (addSuffixOr c ws hlt).circuit.evalWire ρ ((addSuffixOr c ws hlt).wires j) =
          decide (j.val < bitLen (bvEvalWires c ρ ws))
  | 0, _, _ => ⟨Nat.le_refl _, fun j => Fin.elim0 j⟩
  | 1, ws, hlt => ⟨Nat.le_succ _, fun j => by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp only [addSuffixOr, Fin.val_zero, bvEvalWires, Nat.mul_zero, Nat.add_zero]
      by_cases h0 : c.evalWire ρ (ws 0) = true
      · simp only [h0, ↓reduceIte]; symm; exact decide_eq_true (by rw [bitLen_pos (by omega)]; omega)
      · have h0f : c.evalWire ρ (ws 0) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, bitLen_zero]; rfl⟩
  | k + 2, ws, hlt => by
      dsimp only [addSuffixOr]
      let rHi := addSuffixOr c (fun j : Fin (k + 1) => ws j.succ) (fun j => hlt j.succ)
      have ih : rHi.circuit.size ≤ c.size + (k + 1) ∧
          ∀ j : Fin (k + 1), rHi.circuit.evalWire ρ (rHi.wires j) =
            decide (j.val < bitLen (bvEvalWires c ρ (fun r : Fin (k + 1) => ws r.succ))) :=
        addSuffixOr_spec c ρ (fun j : Fin (k + 1) => ws j.succ) (fun j => hlt j.succ)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rHi.ext)
      let r0 := addOr rHi.circuit (ws 0) (rHi.wires 0) (Nat.lt_of_lt_of_le (hlt 0) h1) (rHi.lt 0)
      have e0 : r0.circuit.size = rHi.circuit.size + 1 ∧
          r0.circuit.evalWire ρ r0.wire =
            (rHi.circuit.evalWire ρ (ws 0) || rHi.circuit.evalWire ρ (rHi.wires 0)) :=
        addOr_spec rHi.circuit (ws 0) (rHi.wires 0) _ _ ρ
      change r0.circuit.size ≤ c.size + (k + 2) ∧
        ∀ j : Fin (k + 2), r0.circuit.evalWire ρ (Fin.cases r0.wire rHi.wires j) = _
      refine ⟨by omega, fun j => ?_⟩
      cases j using Fin.cases with
      | zero =>
          simp only [Fin.cases_zero, Fin.val_zero]
          rw [e0.2, c.evalWire_of_extends (c.extends_of_logicExtends rHi.ext) ρ (hlt 0), ih.2 0]
          simp only [Fin.val_zero]
          change (c.evalWire ρ (ws 0) || decide (0 < bitLen (bvEvalWires c ρ (fun i : Fin (k + 1) => ws i.succ)))) =
            decide (0 < bitLen ((if c.evalWire ρ (ws 0) = true then 1 else 0) +
              2 * bvEvalWires c ρ (fun i : Fin (k + 1) => ws i.succ)))
          by_cases h0 : c.evalWire ρ (ws 0) = true
          · simp only [h0, Bool.true_or, ↓reduceIte]
            symm; apply decide_eq_true
            rw [bitLen_pos (by omega)]
            omega
          · have h0f : c.evalWire ρ (ws 0) = false := Bool.eq_false_iff.mpr h0
            simp only [h0f, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_iff]
            set v := bvEvalWires c ρ (fun i : Fin (k + 1) => ws i.succ)
            cases v with
            | zero => simp [bitLen_zero]
            | succ m =>
                rw [bitLen_pos (by omega : 2 * (m + 1) ≠ 0), bitLen_pos (by omega : m + 1 ≠ 0)]
                omega
      | succ i =>
          simp only [Fin.cases_succ, Fin.val_succ]
          rw [rHi.circuit.evalWire_of_extends (rHi.circuit.extends_of_logicExtends r0.ext) ρ
            (rHi.lt i), ih.2 i]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_iff]
          set v := bvEvalWires c ρ (fun r : Fin (k + 1) => ws r.succ)
          have hdiv : bvEvalWires c ρ ws / 2 = v := by
            change ((if c.evalWire ρ (ws 0) = true then 1 else 0) + 2 * v) / 2 = v
            by_cases h0 : c.evalWire ρ (ws 0) = true
            · simp only [h0, ↓reduceIte]; omega
            · have h0f : c.evalWire ρ (ws 0) = false := Bool.eq_false_iff.mpr h0
              simp only [h0f, Bool.false_eq_true, ↓reduceIte]; omega
          have hbl := bitLen_div_two (bvEvalWires c ρ ws)
          rw [hdiv] at hbl
          omega

/-- One-hot bit-length indicator vector of width `W + 1`: wire `a` is `true ↔ bitLen (val ws) = a`. -/
def addIsBitLenAux (c : QCircuit) {W : Nat} (suf : Fin W → Nat) (hsuf : ∀ j, suf j < c.size) :
    (m : Nat) → m ≤ W + 1 → CWireVec c m
  | 0, _ => ⟨c, Fin.elim0, c.logicExtends_refl, fun j => Fin.elim0 j⟩
  | k + 1, hk =>
      let rPrev := addIsBitLenAux c suf hsuf k (by omega)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let rBit : CWire rPrev.circuit :=
        if h0 : k = 0 then
          if hW : 0 < W then
            addNeg rPrev.circuit (suf ⟨0, hW⟩) (Nat.lt_of_lt_of_le (hsuf ⟨0, hW⟩) h1)
          else addConstTrue rPrev.circuit
        else if hltW : k < W then
          let rN := addNeg rPrev.circuit (suf ⟨k, hltW⟩) (Nat.lt_of_lt_of_le (hsuf ⟨k, hltW⟩) h1)
          let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rN.ext)
          let rA := addAnd rN.circuit (suf ⟨k - 1, by omega⟩) rN.wire
            (Nat.lt_of_lt_of_le (hsuf ⟨k - 1, by omega⟩) (Nat.le_trans h1 h2)) rN.lt
          ⟨rA.circuit, rA.wire, rPrev.circuit.logicExtends_trans rN.ext rA.ext, rA.lt⟩
        else
          addCopy rPrev.circuit (suf ⟨k - 1, by omega⟩) (Nat.lt_of_lt_of_le (hsuf ⟨k - 1, by omega⟩) h1)
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rBit.ext)
      ⟨rBit.circuit,
        fun j : Fin (k + 1) => if h : j.val < k then rPrev.wires ⟨j.val, h⟩ else rBit.wire,
        c.logicExtends_trans rPrev.ext rBit.ext,
        fun j => by
          split
          · exact Nat.lt_of_lt_of_le (rPrev.lt _) h2
          · exact rBit.lt⟩

/-- One-hot bit-length indicator vector `isBitLen ws` of width `W + 1` (`≤ 3 * W + 3` gates). -/
def addIsBitLenVec (c : QCircuit) {W : Nat} (ws : Fin W → Nat) (hlt : ∀ j, ws j < c.size) :
    CWireVec c (W + 1) :=
  let rSuf := addSuffixOr c ws hlt
  let rInd := addIsBitLenAux rSuf.circuit rSuf.wires rSuf.lt (W + 1) (Nat.le_refl _)
  ⟨rInd.circuit, rInd.wires, c.logicExtends_trans rSuf.ext rInd.ext, rInd.lt⟩

private theorem addIsBitLenAux_spec (c : QCircuit) (ρ : Nat → Bool) {W : Nat}
    (suf : Fin W → Nat) (hsuf : ∀ j, suf j < c.size) (L : Nat) (hLW : L ≤ W)
    (hSufVal : ∀ j : Fin W, c.evalWire ρ (suf j) = decide (j.val < L)) :
    ∀ (m : Nat) (hm : m ≤ W + 1),
      (addIsBitLenAux c suf hsuf m hm).circuit.size ≤ c.size + 2 * m ∧
      ∀ a : Fin m,
        (addIsBitLenAux c suf hsuf m hm).circuit.evalWire ρ
          ((addIsBitLenAux c suf hsuf m hm).wires a) = decide (L = a.val)
  | 0, _ => ⟨Nat.le_refl _, fun a => Fin.elim0 a⟩
  | k + 1, hk => by
      dsimp only [addIsBitLenAux]
      let rPrev := addIsBitLenAux c suf hsuf k (by omega)
      have ih : rPrev.circuit.size ≤ c.size + 2 * k ∧
          ∀ a : Fin k, rPrev.circuit.evalWire ρ (rPrev.wires a) = decide (L = a.val) :=
        addIsBitLenAux_spec c ρ suf hsuf L hLW hSufVal k (by omega)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      have hExtC := c.extends_of_logicExtends rPrev.ext
      by_cases h0 : k = 0
      · subst h0
        simp only [↓reduceDIte]
        by_cases hW : 0 < W
        · simp only [hW, ↓reduceDIte]
          let rBit := addNeg rPrev.circuit (suf ⟨0, hW⟩) (Nat.lt_of_lt_of_le (hsuf ⟨0, hW⟩) h1)
          have eBit : rBit.circuit.size = rPrev.circuit.size + 1 ∧
              rBit.circuit.evalWire ρ rBit.wire = !(rPrev.circuit.evalWire ρ (suf ⟨0, hW⟩)) :=
            addNeg_spec rPrev.circuit (suf ⟨0, hW⟩) _ ρ
          change rBit.circuit.size ≤ c.size + 2 * 1 ∧
            ∀ a : Fin 1, rBit.circuit.evalWire ρ
              (if h : a.val < 0 then rPrev.wires ⟨a.val, h⟩ else rBit.wire) = _
          refine ⟨by omega, fun a => ?_⟩
          have ha : a = 0 := Subsingleton.elim a 0
          subst ha
          simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte]
          rw [eBit.2, c.evalWire_of_extends hExtC ρ (hsuf ⟨0, hW⟩), hSufVal ⟨0, hW⟩]
          apply Bool.eq_iff_iff.mpr; simp only [Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_iff]; omega
        · simp only [hW, ↓reduceDIte]
          let rBit := addConstTrue rPrev.circuit
          have eBit : rBit.circuit.size = rPrev.circuit.size + 1 ∧
              rBit.circuit.evalWire ρ rBit.wire = true :=
            addConstTrue_spec rPrev.circuit ρ
          change rBit.circuit.size ≤ c.size + 2 * 1 ∧
            ∀ a : Fin 1, rBit.circuit.evalWire ρ
              (if h : a.val < 0 then rPrev.wires ⟨a.val, h⟩ else rBit.wire) = _
          refine ⟨by omega, fun a => ?_⟩
          have ha : a = 0 := Subsingleton.elim a 0
          subst ha
          simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte]
          rw [eBit.2]
          symm; exact decide_eq_true (by omega)
      · simp only [h0, ↓reduceDIte]
        by_cases hltW : k < W
        · simp only [hltW, ↓reduceDIte]
          let rN := addNeg rPrev.circuit (suf ⟨k, hltW⟩) (Nat.lt_of_lt_of_le (hsuf ⟨k, hltW⟩) h1)
          let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rN.ext)
          let rA := addAnd rN.circuit (suf ⟨k - 1, by omega⟩) rN.wire
            (Nat.lt_of_lt_of_le (hsuf ⟨k - 1, by omega⟩) (Nat.le_trans h1 h2)) rN.lt
          have eN : rN.circuit.size = rPrev.circuit.size + 1 ∧
              rN.circuit.evalWire ρ rN.wire = !(rPrev.circuit.evalWire ρ (suf ⟨k, hltW⟩)) :=
            addNeg_spec rPrev.circuit (suf ⟨k, hltW⟩) _ ρ
          have eA : rA.circuit.size = rN.circuit.size + 1 ∧
              rA.circuit.evalWire ρ rA.wire =
                (rN.circuit.evalWire ρ (suf ⟨k - 1, by omega⟩) && rN.circuit.evalWire ρ rN.wire) :=
            addAnd_spec rN.circuit (suf ⟨k - 1, by omega⟩) rN.wire _ _ ρ
          change rA.circuit.size ≤ c.size + 2 * (k + 1) ∧
            ∀ a : Fin (k + 1), rA.circuit.evalWire ρ
              (if h : a.val < k then rPrev.wires ⟨a.val, h⟩ else rA.wire) = _
          refine ⟨by omega, fun a => ?_⟩
          by_cases hak : a.val < k
          · simp only [hak, ↓reduceDIte]
            have eRA := rPrev.circuit.extends_of_logicExtends
              (rPrev.circuit.logicExtends_trans rN.ext rA.ext)
            rw [rPrev.circuit.evalWire_of_extends eRA ρ (rPrev.lt ⟨a.val, hak⟩)]
            exact ih.2 ⟨a.val, hak⟩
          · have haeq : a.val = k := by omega
            simp only [hak, ↓reduceDIte]
            rw [haeq, eA.2, eN.2]
            have eCN := c.extends_of_logicExtends (c.logicExtends_trans rPrev.ext rN.ext)
            rw [c.evalWire_of_extends eCN ρ (hsuf ⟨k - 1, by omega⟩),
              c.evalWire_of_extends hExtC ρ (hsuf ⟨k, hltW⟩),
              hSufVal ⟨k - 1, by omega⟩, hSufVal ⟨k, hltW⟩]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff,
              decide_eq_false_iff_not]
            omega
        · simp only [hltW, ↓reduceDIte]
          let rBit := addCopy rPrev.circuit (suf ⟨k - 1, by omega⟩)
            (Nat.lt_of_lt_of_le (hsuf ⟨k - 1, by omega⟩) h1)
          have eBit : rBit.circuit.size = rPrev.circuit.size + 1 ∧
              rBit.circuit.evalWire ρ rBit.wire = rPrev.circuit.evalWire ρ (suf ⟨k - 1, by omega⟩) :=
            addCopy_spec rPrev.circuit (suf ⟨k - 1, by omega⟩) _ ρ
          change rBit.circuit.size ≤ c.size + 2 * (k + 1) ∧
            ∀ a : Fin (k + 1), rBit.circuit.evalWire ρ
              (if h : a.val < k then rPrev.wires ⟨a.val, h⟩ else rBit.wire) = _
          refine ⟨by omega, fun a => ?_⟩
          by_cases hak : a.val < k
          · simp only [hak, ↓reduceDIte]
            rw [rPrev.circuit.evalWire_of_extends (rPrev.circuit.extends_of_logicExtends rBit.ext) ρ
              (rPrev.lt ⟨a.val, hak⟩)]
            exact ih.2 ⟨a.val, hak⟩
          · have haeq : a.val = k := by omega
            simp only [hak, ↓reduceDIte]
            rw [haeq, eBit.2, c.evalWire_of_extends hExtC ρ (hsuf ⟨k - 1, by omega⟩),
              hSufVal ⟨k - 1, by omega⟩]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_iff]
            omega

/-- Size and exact specification of `addIsBitLenVec`. -/
theorem addIsBitLenVec_spec (c : QCircuit) (ρ : Nat → Bool) {W : Nat}
    (ws : Fin W → Nat) (hlt : ∀ j, ws j < c.size) :
    (addIsBitLenVec c ws hlt).circuit.size ≤ c.size + 3 * W + 2 ∧
    ∀ a : Fin (W + 1),
      (addIsBitLenVec c ws hlt).circuit.evalWire ρ ((addIsBitLenVec c ws hlt).wires a) =
        decide (bitLen (bvEvalWires c ρ ws) = a.val) := by
  dsimp only [addIsBitLenVec]
  let rSuf := addSuffixOr c ws hlt
  have hSuf : rSuf.circuit.size ≤ c.size + W ∧
      ∀ j : Fin W, rSuf.circuit.evalWire ρ (rSuf.wires j) =
        decide (j.val < bitLen (bvEvalWires c ρ ws)) :=
    addSuffixOr_spec c ρ ws hlt
  let rInd := addIsBitLenAux rSuf.circuit rSuf.wires rSuf.lt (W + 1) (Nat.le_refl _)
  have hInd : rInd.circuit.size ≤ rSuf.circuit.size + 2 * (W + 1) ∧
      ∀ a : Fin (W + 1), rInd.circuit.evalWire ρ (rInd.wires a) =
        decide (bitLen (bvEvalWires c ρ ws) = a.val) :=
    addIsBitLenAux_spec rSuf.circuit ρ rSuf.wires rSuf.lt
      (bitLen (bvEvalWires c ρ ws)) (bitLen_bvEvalWires_le c ρ ws) hSuf.2 (W + 1) (Nat.le_refl _)
  change rInd.circuit.size ≤ c.size + 3 * W + 2 ∧ _
  exact ⟨by omega, hInd.2⟩

/-- Compute one output bit `r` of `smash u v = 2^(|u| * |v|)` by OR-ing `lenU[a] ∧ lenV[b]` over
all `(a, b)` with `a * b = r` (2 gates per matching pair). -/
def addSmashBitInner (c : QCircuit) {W₁ W₂ : Nat}
    (lenU : Fin (W₁ + 1) → Nat) (lenV : Fin (W₂ + 1) → Nat)
    (hU : ∀ a, lenU a < c.size) (hV : ∀ b, lenV b < c.size)
    (r a : Nat) (ha : a ≤ W₁) : (m : Nat) → m ≤ W₂ + 1 → CWire c
  | 0, _ => addConstFalse c
  | b + 1, hb =>
      let rPrev := addSmashBitInner c lenU lenV hU hV r a ha b (by omega)
      if hmul : a * b = r then
        let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
        let rA := addAnd rPrev.circuit (lenU ⟨a, Nat.lt_succ_of_le ha⟩)
          (lenV ⟨b, by omega⟩)
          (Nat.lt_of_lt_of_le (hU _) h1) (Nat.lt_of_lt_of_le (hV _) h1)
        let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rA.ext)
        let rO := addOr rA.circuit rPrev.wire rA.wire (Nat.lt_of_lt_of_le rPrev.lt h2) rA.lt
        ⟨rO.circuit, rO.wire,
          c.logicExtends_trans rPrev.ext (rPrev.circuit.logicExtends_trans rA.ext rO.ext), rO.lt⟩
      else rPrev

/-- Outer loop over `a ∈ 0..W₁` for bit `r` of `smash u v`. -/
def addSmashBitOuter (c : QCircuit) {W₁ W₂ : Nat}
    (lenU : Fin (W₁ + 1) → Nat) (lenV : Fin (W₂ + 1) → Nat)
    (hU : ∀ a, lenU a < c.size) (hV : ∀ b, lenV b < c.size) (r : Nat) :
    (m : Nat) → m ≤ W₁ + 1 → CWire c
  | 0, _ => addConstFalse c
  | a + 1, ha =>
      let rPrev := addSmashBitOuter c lenU lenV hU hV r a (by omega)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let rIn := addSmashBitInner rPrev.circuit lenU lenV
        (fun i => Nat.lt_of_lt_of_le (hU i) h1) (fun j => Nat.lt_of_lt_of_le (hV j) h1)
        r a (by omega) (W₂ + 1) (Nat.le_refl _)
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rIn.ext)
      let rO := addOr rIn.circuit rPrev.wire rIn.wire (Nat.lt_of_lt_of_le rPrev.lt h2) rIn.lt
      ⟨rO.circuit, rO.wire,
        c.logicExtends_trans rPrev.ext (rPrev.circuit.logicExtends_trans rIn.ext rO.ext), rO.lt⟩

/-- Build the low `n` bits of `smash u v` (`n ≤ W₁ * W₂ + 1`). -/
def addSmashVecAux (c : QCircuit) {W₁ W₂ : Nat}
    (lenU : Fin (W₁ + 1) → Nat) (lenV : Fin (W₂ + 1) → Nat)
    (hU : ∀ a, lenU a < c.size) (hV : ∀ b, lenV b < c.size) : (n : Nat) → CWireVec c n
  | 0 => ⟨c, Fin.elim0, c.logicExtends_refl, fun j => Fin.elim0 j⟩
  | r + 1 =>
      let rPrev := addSmashVecAux c lenU lenV hU hV r
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let rBit := addSmashBitOuter rPrev.circuit lenU lenV
        (fun i => Nat.lt_of_lt_of_le (hU i) h1) (fun j => Nat.lt_of_lt_of_le (hV j) h1)
        r (W₁ + 1) (Nat.le_refl _)
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rBit.ext)
      ⟨rBit.circuit,
        fun j : Fin (r + 1) => if h : j.val < r then rPrev.wires ⟨j.val, h⟩ else rBit.wire,
        c.logicExtends_trans rPrev.ext rBit.ext,
        fun j => by
          split
          · exact Nat.lt_of_lt_of_le (rPrev.lt _) h2
          · exact rBit.lt⟩

/-- Polynomial-size Cobham `smash` circuit `u # v = 2^(|u| * |v|)` of width `W₁ * W₂ + 1`. -/
def addSmash (c : QCircuit) {W₁ W₂ : Nat} (u : Fin W₁ → Nat) (v : Fin W₂ → Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) : CWireVec c (W₁ * W₂ + 1) :=
  let rLenU := addIsBitLenVec c u hu
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rLenU.ext)
  let rLenV := addIsBitLenVec rLenU.circuit v (fun j => Nat.lt_of_lt_of_le (hv j) h1)
  let h2 := rLenU.circuit.size_le_of_extends (rLenU.circuit.extends_of_logicExtends rLenV.ext)
  let rVec := addSmashVecAux rLenV.circuit rLenU.wires rLenV.wires
    (fun a => Nat.lt_of_lt_of_le (rLenU.lt a) h2) rLenV.lt (W₁ * W₂ + 1)
  ⟨rVec.circuit, rVec.wires,
    c.logicExtends_trans rLenU.ext (rLenU.circuit.logicExtends_trans rLenV.ext rVec.ext),
    rVec.lt⟩

private theorem addSmashBitInner_spec (c : QCircuit) (ρ : Nat → Bool) {W₁ W₂ : Nat}
    (lenU : Fin (W₁ + 1) → Nat) (lenV : Fin (W₂ + 1) → Nat)
    (hU : ∀ a, lenU a < c.size) (hV : ∀ b, lenV b < c.size)
    (LU LV r a : Nat) (ha : a ≤ W₁)
    (hUV : ∀ i : Fin (W₁ + 1), c.evalWire ρ (lenU i) = decide (LU = i.val))
    (hVV : ∀ j : Fin (W₂ + 1), c.evalWire ρ (lenV j) = decide (LV = j.val)) :
    ∀ (m : Nat) (hm : m ≤ W₂ + 1),
      (addSmashBitInner c lenU lenV hU hV r a ha m hm).circuit.size ≤ c.size + 2 * m + 1 ∧
      ((addSmashBitInner c lenU lenV hU hV r a ha m hm).circuit.evalWire ρ
        (addSmashBitInner c lenU lenV hU hV r a ha m hm).wire = true ↔
        ∃ b < m, a * b = r ∧ LU = a ∧ LV = b)
  | 0, _ => by
      dsimp only [addSmashBitInner]
      have hF := addConstFalse_spec c ρ
      refine ⟨by omega, ?_⟩
      rw [hF.2]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, hb, _⟩ => absurd hb (Nat.not_lt_zero _)⟩
  | b + 1, hb => by
      dsimp only [addSmashBitInner]
      let rPrev := addSmashBitInner c lenU lenV hU hV r a ha b (by omega)
      have ih : rPrev.circuit.size ≤ c.size + 2 * b + 1 ∧
          (rPrev.circuit.evalWire ρ rPrev.wire = true ↔
            ∃ b' < b, a * b' = r ∧ LU = a ∧ LV = b') :=
        addSmashBitInner_spec c ρ lenU lenV hU hV LU LV r a ha hUV hVV b (by omega)
      by_cases hmul : a * b = r
      · simp only [hmul, ↓reduceDIte]
        let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
        let rA := addAnd rPrev.circuit (lenU ⟨a, Nat.lt_succ_of_le ha⟩) (lenV ⟨b, by omega⟩)
          (Nat.lt_of_lt_of_le (hU _) h1) (Nat.lt_of_lt_of_le (hV _) h1)
        let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rA.ext)
        let rO := addOr rA.circuit rPrev.wire rA.wire (Nat.lt_of_lt_of_le rPrev.lt h2) rA.lt
        have eA : rA.circuit.size = rPrev.circuit.size + 1 ∧
            rA.circuit.evalWire ρ rA.wire =
              (rPrev.circuit.evalWire ρ (lenU ⟨a, Nat.lt_succ_of_le ha⟩) &&
                rPrev.circuit.evalWire ρ (lenV ⟨b, by omega⟩)) :=
          addAnd_spec rPrev.circuit (lenU ⟨a, Nat.lt_succ_of_le ha⟩) (lenV ⟨b, by omega⟩) _ _ ρ
        have eO : rO.circuit.size = rA.circuit.size + 1 ∧
            rO.circuit.evalWire ρ rO.wire =
              (rA.circuit.evalWire ρ rPrev.wire || rA.circuit.evalWire ρ rA.wire) :=
          addOr_spec rA.circuit rPrev.wire rA.wire _ _ ρ
        change rO.circuit.size ≤ c.size + 2 * (b + 1) + 1 ∧ (rO.circuit.evalWire ρ rO.wire = true ↔ _)
        refine ⟨by omega, ?_⟩
        rw [eO.2, Bool.or_eq_true,
          rPrev.circuit.evalWire_of_extends (rPrev.circuit.extends_of_logicExtends rA.ext) ρ rPrev.lt,
          eA.2, Bool.and_eq_true,
          c.evalWire_of_extends (c.extends_of_logicExtends rPrev.ext) ρ (hU _),
          c.evalWire_of_extends (c.extends_of_logicExtends rPrev.ext) ρ (hV _),
          hUV _, hVV _, decide_eq_true_iff, decide_eq_true_iff, ih.2]
        constructor
        · rintro (⟨b', hb', h⟩ | ⟨hlu, hlv⟩)
          · exact ⟨b', Nat.lt_succ_of_lt hb', h⟩
          · exact ⟨b, Nat.lt_succ_self b, hmul, hlu, hlv⟩
        · rintro ⟨b', hb', hmb, hlu, hlv⟩
          by_cases hlt : b' < b
          · exact Or.inl ⟨b', hlt, hmb, hlu, hlv⟩
          · have heq : b' = b := by omega
            subst heq; exact Or.inr ⟨hlu, hlv⟩
      · simp only [hmul, ↓reduceDIte]
        change rPrev.circuit.size ≤ c.size + 2 * (b + 1) + 1 ∧
          (rPrev.circuit.evalWire ρ rPrev.wire = true ↔ _)
        refine ⟨by omega, ?_⟩
        rw [ih.2]
        constructor
        · rintro ⟨b', hb', h⟩; exact ⟨b', Nat.lt_succ_of_lt hb', h⟩
        · rintro ⟨b', hb', hmb, hlu, hlv⟩
          have hne : b' ≠ b := fun hc => hmul (hc ▸ hmb)
          exact ⟨b', by omega, hmb, hlu, hlv⟩

private theorem addSmashBitOuter_spec (c : QCircuit) (ρ : Nat → Bool) {W₁ W₂ : Nat}
    (lenU : Fin (W₁ + 1) → Nat) (lenV : Fin (W₂ + 1) → Nat)
    (hU : ∀ a, lenU a < c.size) (hV : ∀ b, lenV b < c.size)
    (LU LV r : Nat)
    (hUV : ∀ i : Fin (W₁ + 1), c.evalWire ρ (lenU i) = decide (LU = i.val))
    (hVV : ∀ j : Fin (W₂ + 1), c.evalWire ρ (lenV j) = decide (LV = j.val)) :
    ∀ (m : Nat) (hm : m ≤ W₁ + 1),
      (addSmashBitOuter c lenU lenV hU hV r m hm).circuit.size ≤
        c.size + m * (2 * W₂ + 4) + 1 ∧
      ((addSmashBitOuter c lenU lenV hU hV r m hm).circuit.evalWire ρ
        (addSmashBitOuter c lenU lenV hU hV r m hm).wire = true ↔
        ∃ a < m, ∃ b < W₂ + 1, a * b = r ∧ LU = a ∧ LV = b)
  | 0, _ => by
      dsimp only [addSmashBitOuter]
      have hF := addConstFalse_spec c ρ
      refine ⟨by omega, ?_⟩
      rw [hF.2]
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, ha, _⟩ => absurd ha (Nat.not_lt_zero _)⟩
  | a + 1, ha => by
      dsimp only [addSmashBitOuter]
      let rPrev := addSmashBitOuter c lenU lenV hU hV r a (by omega)
      have ih : rPrev.circuit.size ≤ c.size + a * (2 * W₂ + 4) + 1 ∧
          (rPrev.circuit.evalWire ρ rPrev.wire = true ↔
            ∃ a' < a, ∃ b < W₂ + 1, a' * b = r ∧ LU = a' ∧ LV = b) :=
        addSmashBitOuter_spec c ρ lenU lenV hU hV LU LV r hUV hVV a (by omega)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      have hExt := c.extends_of_logicExtends rPrev.ext
      let rIn := addSmashBitInner rPrev.circuit lenU lenV
        (fun i => Nat.lt_of_lt_of_le (hU i) h1) (fun j => Nat.lt_of_lt_of_le (hV j) h1)
        r a (by omega) (W₂ + 1) (Nat.le_refl _)
      have eIn : rIn.circuit.size ≤ rPrev.circuit.size + 2 * (W₂ + 1) + 1 ∧
          (rIn.circuit.evalWire ρ rIn.wire = true ↔
            ∃ b < W₂ + 1, a * b = r ∧ LU = a ∧ LV = b) :=
        addSmashBitInner_spec rPrev.circuit ρ lenU lenV
          (fun i => Nat.lt_of_lt_of_le (hU i) h1) (fun j => Nat.lt_of_lt_of_le (hV j) h1)
          LU LV r a (by omega)
          (fun i => by rw [c.evalWire_of_extends hExt ρ (hU i)]; exact hUV i)
          (fun j => by rw [c.evalWire_of_extends hExt ρ (hV j)]; exact hVV j)
          (W₂ + 1) (Nat.le_refl _)
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rIn.ext)
      let rO := addOr rIn.circuit rPrev.wire rIn.wire (Nat.lt_of_lt_of_le rPrev.lt h2) rIn.lt
      have eO : rO.circuit.size = rIn.circuit.size + 1 ∧
          rO.circuit.evalWire ρ rO.wire =
            (rIn.circuit.evalWire ρ rPrev.wire || rIn.circuit.evalWire ρ rIn.wire) :=
        addOr_spec rIn.circuit rPrev.wire rIn.wire _ _ ρ
      change rO.circuit.size ≤ c.size + (a + 1) * (2 * W₂ + 4) + 1 ∧
        (rO.circuit.evalWire ρ rO.wire = true ↔ _)
      refine ⟨?_, ?_⟩
      · have : (a + 1) * (2 * W₂ + 4) = a * (2 * W₂ + 4) + (2 * W₂ + 4) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [eO.2, Bool.or_eq_true,
          rPrev.circuit.evalWire_of_extends (rPrev.circuit.extends_of_logicExtends rIn.ext) ρ rPrev.lt,
          ih.2, eIn.2]
        constructor
        · rintro (⟨a', ha', b, hb, h⟩ | ⟨b, hb, h⟩)
          · exact ⟨a', Nat.lt_succ_of_lt ha', b, hb, h⟩
          · exact ⟨a, Nat.lt_succ_self a, b, hb, h⟩
        · rintro ⟨a', ha', b, hb, h⟩
          by_cases hlt : a' < a
          · exact Or.inl ⟨a', hlt, b, hb, h⟩
          · have heq : a' = a := by omega
            subst heq; exact Or.inr ⟨b, hb, h⟩

private theorem addSmashVecAux_spec (c : QCircuit) (ρ : Nat → Bool) {W₁ W₂ : Nat}
    (lenU : Fin (W₁ + 1) → Nat) (lenV : Fin (W₂ + 1) → Nat)
    (hU : ∀ a, lenU a < c.size) (hV : ∀ b, lenV b < c.size)
    (LU LV : Nat) (hLU : LU ≤ W₁) (hLV : LV ≤ W₂)
    (hUV : ∀ i : Fin (W₁ + 1), c.evalWire ρ (lenU i) = decide (LU = i.val))
    (hVV : ∀ j : Fin (W₂ + 1), c.evalWire ρ (lenV j) = decide (LV = j.val)) :
    ∀ n : Nat,
      (addSmashVecAux c lenU lenV hU hV n).circuit.size ≤
        c.size + n * ((W₁ + 1) * (2 * W₂ + 4) + 1) ∧
      ∀ j : Fin n,
        (addSmashVecAux c lenU lenV hU hV n).circuit.evalWire ρ
          ((addSmashVecAux c lenU lenV hU hV n).wires j) = decide (LU * LV = j.val)
  | 0 => ⟨by dsimp only [addSmashVecAux]; omega, fun j => Fin.elim0 j⟩
  | r + 1 => by
      dsimp only [addSmashVecAux]
      let rPrev := addSmashVecAux c lenU lenV hU hV r
      have ih : rPrev.circuit.size ≤ c.size + r * ((W₁ + 1) * (2 * W₂ + 4) + 1) ∧
          ∀ j : Fin r, rPrev.circuit.evalWire ρ (rPrev.wires j) = decide (LU * LV = j.val) :=
        addSmashVecAux_spec c ρ lenU lenV hU hV LU LV hLU hLV hUV hVV r
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      have hExt := c.extends_of_logicExtends rPrev.ext
      let rBit := addSmashBitOuter rPrev.circuit lenU lenV
        (fun i => Nat.lt_of_lt_of_le (hU i) h1) (fun j => Nat.lt_of_lt_of_le (hV j) h1)
        r (W₁ + 1) (Nat.le_refl _)
      have eBit : rBit.circuit.size ≤ rPrev.circuit.size + (W₁ + 1) * (2 * W₂ + 4) + 1 ∧
          (rBit.circuit.evalWire ρ rBit.wire = true ↔
            ∃ a < W₁ + 1, ∃ b < W₂ + 1, a * b = r ∧ LU = a ∧ LV = b) :=
        addSmashBitOuter_spec rPrev.circuit ρ lenU lenV
          (fun i => Nat.lt_of_lt_of_le (hU i) h1) (fun j => Nat.lt_of_lt_of_le (hV j) h1)
          LU LV r
          (fun i => by rw [c.evalWire_of_extends hExt ρ (hU i)]; exact hUV i)
          (fun j => by rw [c.evalWire_of_extends hExt ρ (hV j)]; exact hVV j)
          (W₁ + 1) (Nat.le_refl _)
      change rBit.circuit.size ≤ c.size + (r + 1) * ((W₁ + 1) * (2 * W₂ + 4) + 1) ∧
        ∀ j : Fin (r + 1), rBit.circuit.evalWire ρ
          (if h : j.val < r then rPrev.wires ⟨j.val, h⟩ else rBit.wire) = _
      refine ⟨?_, fun j => ?_⟩
      · have : (r + 1) * ((W₁ + 1) * (2 * W₂ + 4) + 1) =
            r * ((W₁ + 1) * (2 * W₂ + 4) + 1) + ((W₁ + 1) * (2 * W₂ + 4) + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · by_cases hjr : j.val < r
        · simp only [hjr, ↓reduceDIte]
          rw [rPrev.circuit.evalWire_of_extends (rPrev.circuit.extends_of_logicExtends rBit.ext) ρ
            (rPrev.lt ⟨j.val, hjr⟩)]
          exact ih.2 ⟨j.val, hjr⟩
        · have hjeq : j.val = r := by omega
          simp only [hjr, ↓reduceDIte]
          rw [hjeq]
          apply Bool.eq_iff_iff.mpr
          rw [eBit.2, decide_eq_true_iff]
          constructor
          · rintro ⟨a, _, b, _, hmul, rfl, rfl⟩; exact hmul
          · intro hmul; exact ⟨LU, Nat.lt_succ_of_le hLU, LV, Nat.lt_succ_of_le hLV, hmul, rfl, rfl⟩

/-- Size and exact value of `addSmash` (`bvEvalWires = smash (val u) (val v)`). -/
theorem addSmash_spec (c : QCircuit) (ρ : Nat → Bool) {W₁ W₂ : Nat}
    (u : Fin W₁ → Nat) (v : Fin W₂ → Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) :
    (addSmash c u v hu hv).circuit.size ≤
      c.size + 3 * W₁ + 3 * W₂ + 4 + (W₁ * W₂ + 1) * ((W₁ + 1) * (2 * W₂ + 4) + 1) ∧
    bvEvalWires (addSmash c u v hu hv).circuit ρ (addSmash c u v hu hv).wires =
      smash (bvEvalWires c ρ u) (bvEvalWires c ρ v) := by
  dsimp only [addSmash]
  let rLenU := addIsBitLenVec c u hu
  have hLenU : rLenU.circuit.size ≤ c.size + 3 * W₁ + 2 ∧
      ∀ a : Fin (W₁ + 1), rLenU.circuit.evalWire ρ (rLenU.wires a) =
        decide (bitLen (bvEvalWires c ρ u) = a.val) :=
    addIsBitLenVec_spec c ρ u hu
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rLenU.ext)
  let rLenV := addIsBitLenVec rLenU.circuit v (fun j => Nat.lt_of_lt_of_le (hv j) h1)
  have hLenV : rLenV.circuit.size ≤ rLenU.circuit.size + 3 * W₂ + 2 ∧
      ∀ b : Fin (W₂ + 1), rLenV.circuit.evalWire ρ (rLenV.wires b) =
        decide (bitLen (bvEvalWires rLenU.circuit ρ v) = b.val) :=
    addIsBitLenVec_spec rLenU.circuit ρ v (fun j => Nat.lt_of_lt_of_le (hv j) h1)
  let h2 := rLenU.circuit.size_le_of_extends (rLenU.circuit.extends_of_logicExtends rLenV.ext)
  have hvv : bvEvalWires rLenU.circuit ρ v = bvEvalWires c ρ v :=
    bvEvalWires_of_extends (c.extends_of_logicExtends rLenU.ext) ρ v hv
  let rVec := addSmashVecAux rLenV.circuit rLenU.wires rLenV.wires
    (fun a => Nat.lt_of_lt_of_le (rLenU.lt a) h2) rLenV.lt (W₁ * W₂ + 1)
  have hVec : rVec.circuit.size ≤ rLenV.circuit.size +
        (W₁ * W₂ + 1) * ((W₁ + 1) * (2 * W₂ + 4) + 1) ∧
      ∀ j : Fin (W₁ * W₂ + 1), rVec.circuit.evalWire ρ (rVec.wires j) =
        decide (bitLen (bvEvalWires c ρ u) * bitLen (bvEvalWires c ρ v) = j.val) :=
    addSmashVecAux_spec rLenV.circuit ρ rLenU.wires rLenV.wires
      (fun a => Nat.lt_of_lt_of_le (rLenU.lt a) h2) rLenV.lt
      (bitLen (bvEvalWires c ρ u)) (bitLen (bvEvalWires c ρ v))
      (bitLen_bvEvalWires_le c ρ u) (bitLen_bvEvalWires_le c ρ v)
      (fun a => by
        rw [rLenU.circuit.evalWire_of_extends (rLenU.circuit.extends_of_logicExtends rLenV.ext) ρ
          (rLenU.lt a)]
        exact hLenU.2 a)
      (fun b => by rw [← hvv]; exact hLenV.2 b)
      (W₁ * W₂ + 1)
  change rVec.circuit.size ≤ _ ∧ bvEvalWires rVec.circuit ρ rVec.wires = _
  refine ⟨by omega, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bvEvalWires, smash, Nat.testBit_two_pow]
  by_cases hj : j < W₁ * W₂ + 1
  · simp only [hj, ↓reduceDIte]
    rw [hVec.2 ⟨j, hj⟩]
  · simp only [hj, ↓reduceDIte]
    have hmul : bitLen (bvEvalWires c ρ u) * bitLen (bvEvalWires c ρ v) ≤ W₁ * W₂ :=
      Nat.mul_le_mul (bitLen_bvEvalWires_le c ρ u) (bitLen_bvEvalWires_le c ρ v)
    symm; exact decide_eq_false (by omega)

/-! ### Shift-Right and Minimum Bit-Vector Circuit Helpers -/

/-- Shift a wire vector `v : Fin W → Nat` right by `k` positions, filling high bits with `zWire`. -/
def shiftRightWires {W : Nat} (k : Nat) (v : Fin W → Nat) (zWire : Nat) : Fin W → Nat :=
  fun j => if h : j.val + k < W then v ⟨j.val + k, h⟩ else zWire

/-- `shiftRightWires` preserves wire bounds `< c.size`. -/
theorem shiftRightWires_lt {c : QCircuit} {W : Nat} (k : Nat) {v : Fin W → Nat} {zWire : Nat}
    (hv : ∀ j, v j < c.size) (hz : zWire < c.size) (j : Fin W) :
    shiftRightWires k v zWire j < c.size := by
  dsimp only [shiftRightWires]; split
  · exact hv _
  · exact hz

/-- Semantic evaluation of `shiftRightWires` equals integer division by `2 ^ k`. -/
theorem bvEvalWires_shiftRightWires (c : QCircuit) (ρ : Nat → Bool) {W : Nat} (k : Nat)
    (v : Fin W → Nat) (zWire : Nat) (hzF : c.evalWire ρ zWire = false) :
    bvEvalWires c ρ (shiftRightWires k v zWire) = bvEvalWires c ρ v / 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bvEvalWires, Nat.testBit_div_two_pow, testBit_bvEvalWires]
  by_cases hjk : j + k < W
  · have hj : j < W := by omega
    simp only [hj, hjk, ↓reduceDIte, shiftRightWires]
  · by_cases hj : j < W
    · simp only [hj, hjk, ↓reduceDIte, shiftRightWires]; exact hzF
    · simp only [hj, hjk, ↓reduceDIte]

/-- Minimum circuit `min(u, v)` truncated/padded to width `W` (`bvLeFlex` + `bvIte`). -/
def addBvMin (c : QCircuit) (W : Nat) {W₁ W₂ : Nat} (u : Fin W₁ → Nat) (v : Fin W₂ → Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) : CWireVec c W :=
  let rLe := addBvLeFlex c u v hu hv
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rLe.ext)
  let rIte := addBvIte rLe.circuit W rLe.wire u v rLe.lt
    (fun j => Nat.lt_of_lt_of_le (hu j) h1) (fun j => Nat.lt_of_lt_of_le (hv j) h1)
  ⟨rIte.circuit, rIte.wires, c.logicExtends_trans rLe.ext rIte.ext, rIte.lt⟩

/-- Size and exact semantic value of `addBvMin` whenever `W₂ ≤ W`. -/
theorem addBvMin_spec (c : QCircuit) (ρ : Nat → Bool) (W : Nat) {W₁ W₂ : Nat} (hW : W₂ ≤ W)
    (u : Fin W₁ → Nat) (v : Fin W₂ → Nat)
    (hu : ∀ j, u j < c.size) (hv : ∀ j, v j < c.size) :
    (addBvMin c W u v hu hv).circuit.size = c.size + 5 * Nat.max W₁ W₂ + 4 * W + 3 ∧
    bvEvalWires (addBvMin c W u v hu hv).circuit ρ (addBvMin c W u v hu hv).wires =
      Nat.min (bvEvalWires c ρ u) (bvEvalWires c ρ v) := by
  dsimp only [addBvMin]
  let rLe := addBvLeFlex c u v hu hv
  have eLe : rLe.circuit.size = c.size + 5 * Nat.max W₁ W₂ + 2 ∧
      rLe.circuit.evalWire ρ rLe.wire = decide (bvEvalWires c ρ u ≤ bvEvalWires c ρ v) :=
    addBvLeFlex_spec c ρ u v hu hv
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rLe.ext)
  have hExt := c.extends_of_logicExtends rLe.ext
  have hu' : bvEvalWires rLe.circuit ρ u = bvEvalWires c ρ u := bvEvalWires_of_extends hExt ρ u hu
  have hv' : bvEvalWires rLe.circuit ρ v = bvEvalWires c ρ v := bvEvalWires_of_extends hExt ρ v hv
  have hFit : (if rLe.circuit.evalWire ρ rLe.wire then bvEvalWires rLe.circuit ρ u
      else bvEvalWires rLe.circuit ρ v) < 2 ^ W := by
    rw [eLe.2, hu', hv']
    have hvlt : bvEvalWires c ρ v < 2 ^ W :=
      Nat.lt_of_lt_of_le (bvEvalWires_lt_two_pow c ρ v)
        (Nat.pow_le_pow_right (Nat.le_succ 1) hW)
    by_cases hle : bvEvalWires c ρ u ≤ bvEvalWires c ρ v
    · simp only [hle, decide_true, ↓reduceIte]; omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hvlt
  let rIte := addBvIte rLe.circuit W rLe.wire u v rLe.lt
    (fun j => Nat.lt_of_lt_of_le (hu j) h1) (fun j => Nat.lt_of_lt_of_le (hv j) h1)
  have eIte : rIte.circuit.size = rLe.circuit.size + 4 * W + 1 ∧
      bvEvalWires rIte.circuit ρ rIte.wires =
        if rLe.circuit.evalWire ρ rLe.wire then bvEvalWires rLe.circuit ρ u
        else bvEvalWires rLe.circuit ρ v :=
    addBvIte_spec rLe.circuit ρ W rLe.wire u v rLe.lt
      (fun j => Nat.lt_of_lt_of_le (hu j) h1) (fun j => Nat.lt_of_lt_of_le (hv j) h1) hFit
  change rIte.circuit.size = c.size + 5 * Nat.max W₁ W₂ + 4 * W + 3 ∧
    bvEvalWires rIte.circuit ρ rIte.wires = _
  refine ⟨by omega, ?_⟩
  rw [eIte.2, eLe.2, hu', hv']
  by_cases hle : bvEvalWires c ρ u ≤ bvEvalWires c ρ v
  · simp only [hle, decide_true, ↓reduceIte]; exact (Nat.min_eq_left hle).symm
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (Nat.min_eq_right (Nat.le_of_not_ge hle)).symm

end PNP.S12ToG1Star
