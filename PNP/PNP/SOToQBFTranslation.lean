/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE / LICENSE-MIT.
-/
import PNP.SecondOrderPHHierarchyCore
import PNP.QuantifiedFregeGEquiv

/-!
# Locally Nameless Second-Order Arithmetic to Quantified Propositional Translation (`SOFormula → QForm`)

This module provides the propositional translation layer connecting the arbitrary-level
second-order bounded arithmetic hierarchy `V^i` (`PNP.SecondOrderPHHierarchyCore`) to the
quantified propositional sequent calculi `G_i^*`, `G_i`, and `G` (`PNP.QuantifiedFregeGCore`):

1. **Locally Nameless Block Quantifiers & Translation (`exBlockQ`, `allBlockQ`, `translateSOForm`):**
   Translates every `Σ^B_0` formula into a quantifier-free `QForm` (`isQFree_translateS0`), and
   every `Σ^B_j` (resp. `Π^B_j`) `SOFormula` into a locally closed `IsSigmaQ j` (resp. `IsPiQ j`)
   `QForm` (`isSigmaQ_translateSOForm`, `isPiQ_translateSOForm`), preserving exact truth
   (`eval_translateSOForm_iff`), polynomial formula and sequent size (`qSize_translateSOForm_le`,
   `seqSize_translateSOForm_poly`), unused-variable invariants (`usesVarQ_translateSOForm_false`,
   `usesVarQ_translateSOForm_ge_len`), and exact `S0Lift` equality (`translateSOForm_s0Lift`).
2. **Exact Syntactic Substitution & Renaming Theorems:**
   Proves surjectivity of the Cantor pairing `strBitVar` (`strBitVar_surj`, `strBitVar_unpair`),
   general block-renaming commutation (`renameFVar_exBlockQ_eq`, `renameFVar_allBlockQ_eq`), and
   exact syntactic translation equalities for capture-free freshening (`translateSOForm_freshen`),
   first-order term substitution (`translateSOForm_substNum`), and second-order string-variable
   renaming (`translateSOForm_renameStr`).

Constructive `G_i^*` / `G_i` proof compilation (`V^i → G_i`) and lower-bound transfer are built
directly on top of this translation in `PNP.ViToQuantifiedFregeGi`.
-/

set_option autoImplicit false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPSpaceExpArith
open PNP.QuantifiedFregeG hiding updateEnv

/-! ## Section 1: Locally Nameless Block Quantifiers & `SOFormula → QForm` Translation -/

/-- Translate a Boolean constant into `QForm.top` or `QForm.bot`. -/
def qBool (b : Bool) : QForm := if b then .top else .bot

/-- `qBool b` is quantifier-free. -/
@[simp] theorem isQFree_qBool (b : Bool) : IsQFree (qBool b) = true := by
  cases b <;> rfl

/-- `qBool b` has `qSize = 1`. -/
@[simp] theorem qSize_qBool (b : Bool) : qSize (qBool b) = 1 := by
  cases b <;> rfl

/-- `qBool b` evaluates to `b`. -/
@[simp] theorem evalQ_qBool (β : List Bool) (a : Nat → Bool) (b : Bool) :
    evalQ β a (qBool b) = b := by
  cases b <;> rfl

/-- `qBool b` uses no free propositional variables. -/
@[simp] theorem usesVarQ_qBool (q : Nat) (b : Bool) : usesVarQ q (qBool b) = false := by
  cases b <;> rfl

/-- Locally nameless existential quantifier block binding `strBitVar X 0, …, strBitVar X (m - 1)`. -/
def exBlockQ (X : Nat) : Nat → QForm → QForm
  | 0, φ => φ
  | k + 1, φ => .ex (closeOne 0 (strBitVar X k) (exBlockQ X k φ))

/-- Locally nameless universal quantifier block binding `strBitVar X 0, …, strBitVar X (m - 1)`. -/
def allBlockQ (X : Nat) : Nat → QForm → QForm
  | 0, φ => φ
  | k + 1, φ => .all (closeOne 0 (strBitVar X k) (allBlockQ X k φ))

/-- `closeOne` preserves `qSize` identically. -/
@[simp] theorem qSize_closeOne (v : Nat) :
    ∀ (k : Nat) (φ : QForm), qSize (closeOne k v φ) = qSize φ
  | _, .bot | _, .top | _, .bvar _ => rfl
  | _, .fvar u => by dsimp only [closeOne]; split <;> rfl
  | k, .neg φ => congrArg (· + 1) (qSize_closeOne v k φ)
  | k, .and φ ψ | k, .or φ ψ | k, .imp φ ψ => by
      dsimp only [closeOne, qSize]
      rw [qSize_closeOne v k φ, qSize_closeOne v k ψ]
  | k, .ex φ | k, .all φ => congrArg (· + 1) (qSize_closeOne v (k + 1) φ)

/-- Exact size of `exBlockQ X m φ`: `qSize φ + m`. -/
@[simp] theorem qSize_exBlockQ (X : Nat) :
    ∀ (m : Nat) (φ : QForm), qSize (exBlockQ X m φ) = qSize φ + m
  | 0, _ => rfl
  | k + 1, φ => by
      dsimp only [exBlockQ, qSize]
      rw [qSize_closeOne, qSize_exBlockQ X k φ]
      omega

/-- Exact size of `allBlockQ X m φ`: `qSize φ + m`. -/
@[simp] theorem qSize_allBlockQ (X : Nat) :
    ∀ (m : Nat) (φ : QForm), qSize (allBlockQ X m φ) = qSize φ + m
  | 0, _ => rfl
  | k + 1, φ => by
      dsimp only [allBlockQ, qSize]
      rw [qSize_closeOne, qSize_allBlockQ X k φ]
      omega

/-- `exBlockQ` preserves local closedness `lcQ 0`. -/
theorem lcQ_exBlockQ (X : Nat) :
    ∀ (m : Nat) (φ : QForm), lcQ 0 φ = true → lcQ 0 (exBlockQ X m φ) = true
  | 0, _, h => h
  | k + 1, φ, h => lcQ_closeOne (strBitVar X k) 0 _ (lcQ_exBlockQ X k φ h)

/-- `allBlockQ` preserves local closedness `lcQ 0`. -/
theorem lcQ_allBlockQ (X : Nat) :
    ∀ (m : Nat) (φ : QForm), lcQ 0 φ = true → lcQ 0 (allBlockQ X m φ) = true
  | 0, _, h => h
  | k + 1, φ, h => lcQ_closeOne (strBitVar X k) 0 _ (lcQ_allBlockQ X k φ h)

private theorem bandMp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  (Bool.and_eq_true a b).mp h

private theorem bandMpr {a b : Bool} (h : a = true ∧ b = true) : (a && b) = true :=
  (Bool.and_eq_true a b).mpr h

private theorem hasRank_closeOne_succ (v : Nat) :
    ∀ (i k : Nat) (φ : QForm),
      (hasSigmaRank (i + 1) φ = true → hasSigmaRank (i + 1) (closeOne k v φ) = true) ∧
      (hasPiRank (i + 1) φ = true → hasPiRank (i + 1) (closeOne k v φ) = true) := by
  have step : ∀ (i : Nat),
      (∀ k b, hasSigmaRank i (.ex b) = true → hasSigmaRank i (.ex (closeOne (k + 1) v b)) = true) →
      (∀ k b, hasPiRank i (.all b) = true → hasPiRank i (.all (closeOne (k + 1) v b)) = true) →
      ∀ k φ, (hasSigmaRank (i + 1) φ = true → hasSigmaRank (i + 1) (closeOne k v φ) = true) ∧
             (hasPiRank (i + 1) φ = true → hasPiRank (i + 1) (closeOne k v φ) = true) := by
    intro i hEx hAll k φ
    induction φ generalizing k with
    | bot | top | bvar _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | fvar _ => dsimp only [closeOne]; split <;> exact ⟨fun _ => rfl, fun _ => rfl⟩
    | neg _ ih => exact ⟨(ih k).2, (ih k).1⟩
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
        exact ⟨fun h => bandMpr ⟨(ih1 k).1 (bandMp h).1, (ih2 k).1 (bandMp h).2⟩,
          fun h => bandMpr ⟨(ih1 k).2 (bandMp h).1, (ih2 k).2 (bandMp h).2⟩⟩
    | imp _ _ ih1 ih2 =>
        exact ⟨fun h => bandMpr ⟨(ih1 k).2 (bandMp h).1, (ih2 k).1 (bandMp h).2⟩,
          fun h => bandMpr ⟨(ih1 k).1 (bandMp h).1, (ih2 k).2 (bandMp h).2⟩⟩
    | ex b ih => exact ⟨(ih (k + 1)).1, hEx k b⟩
    | all b ih => exact ⟨hAll k b, (ih (k + 1)).2⟩
  intro i
  induction i with
  | zero => exact step 0 (fun _ _ h => Bool.noConfusion h) (fun _ _ h => Bool.noConfusion h)
  | succ i ih => exact step (i + 1) (fun k b => (ih (k + 1) b).1) (fun k b => (ih (k + 1) b).2)

/-- `exBlockQ` preserves `IsSigmaQ (i + 1)`. -/
theorem isSigmaQ_exBlockQ (i X : Nat) :
    ∀ (m : Nat) (φ : QForm), IsSigmaQ (i + 1) φ = true → IsSigmaQ (i + 1) (exBlockQ X m φ) = true
  | 0, _, h => h
  | k + 1, φ, h => by
      have ih := isSigmaQ_exBlockQ i X k φ h
      simp only [IsSigmaQ, Bool.and_eq_true] at ih ⊢
      exact ⟨(hasRank_closeOne_succ (strBitVar X k) i 0 _).1 ih.1,
        lcQ_closeOne (strBitVar X k) 0 _ ih.2⟩

/-- `allBlockQ` preserves `IsPiQ (i + 1)`. -/
theorem isPiQ_allBlockQ (i X : Nat) :
    ∀ (m : Nat) (φ : QForm), IsPiQ (i + 1) φ = true → IsPiQ (i + 1) (allBlockQ X m φ) = true
  | 0, _, h => h
  | k + 1, φ, h => by
      have ih := isPiQ_allBlockQ i X k φ h
      simp only [IsPiQ, Bool.and_eq_true] at ih ⊢
      exact ⟨(hasRank_closeOne_succ (strBitVar X k) i 0 _).2 ih.1,
        lcQ_closeOne (strBitVar X k) 0 _ ih.2⟩

/-- `usesVarQ` behavior of `exBlockQ`: binds `strBitVar X k` for `k < m` and preserves all others. -/
theorem usesVarQ_exBlockQ (q X : Nat) :
    ∀ (m : Nat) (φ : QForm),
      usesVarQ q (exBlockQ X m φ) =
        if (∃ k, k < m ∧ q = strBitVar X k) then false else usesVarQ q φ := by
  intro m
  induction m with
  | zero =>
      intro φ
      have h : ¬ ∃ k, k < 0 ∧ q = strBitVar X k := fun ⟨_, hk, _⟩ => Nat.not_lt_zero _ hk
      simp only [exBlockQ, h, ↓reduceIte]
  | succ m ih =>
      intro φ
      dsimp only [exBlockQ, usesVarQ]
      rw [usesVarQ_closeOne]
      by_cases hqm : q = strBitVar X m
      · subst hqm
        have hex : ∃ k, k < m + 1 ∧ strBitVar X m = strBitVar X k := ⟨m, Nat.lt_succ_self m, rfl⟩
        simp only [↓reduceIte, hex]
      · simp only [hqm, ↓reduceIte]
        rw [ih φ]
        by_cases hlt : ∃ k, k < m ∧ q = strBitVar X k
        · rcases hlt with ⟨k, hk, hqk⟩
          have hex : ∃ k, k < m + 1 ∧ q = strBitVar X k := ⟨k, Nat.lt_succ_of_lt hk, hqk⟩
          have hlt' : ∃ k, k < m ∧ q = strBitVar X k := ⟨k, hk, hqk⟩
          simp only [hlt', hex, ↓reduceIte]
        · have hnot : ¬ ∃ k, k < m + 1 ∧ q = strBitVar X k := by
            rintro ⟨k, hk, hqk⟩
            by_cases hkm : k = m
            · subst hkm; exact hqm hqk
            · exact hlt ⟨k, by omega, hqk⟩
          simp only [hlt, hnot, ↓reduceIte]

/-- `usesVarQ` behavior of `allBlockQ`: binds `strBitVar X k` for `k < m` and preserves all others. -/
theorem usesVarQ_allBlockQ (q X : Nat) :
    ∀ (m : Nat) (φ : QForm),
      usesVarQ q (allBlockQ X m φ) =
        if (∃ k, k < m ∧ q = strBitVar X k) then false else usesVarQ q φ := by
  intro m
  induction m with
  | zero =>
      intro φ
      have h : ¬ ∃ k, k < 0 ∧ q = strBitVar X k := fun ⟨_, hk, _⟩ => Nat.not_lt_zero _ hk
      simp only [allBlockQ, h, ↓reduceIte]
  | succ m ih =>
      intro φ
      dsimp only [allBlockQ, usesVarQ]
      rw [usesVarQ_closeOne]
      by_cases hqm : q = strBitVar X m
      · subst hqm
        have hex : ∃ k, k < m + 1 ∧ strBitVar X m = strBitVar X k := ⟨m, Nat.lt_succ_self m, rfl⟩
        simp only [↓reduceIte, hex]
      · simp only [hqm, ↓reduceIte]
        rw [ih φ]
        by_cases hlt : ∃ k, k < m ∧ q = strBitVar X k
        · rcases hlt with ⟨k, hk, hqk⟩
          have hex : ∃ k, k < m + 1 ∧ q = strBitVar X k := ⟨k, Nat.lt_succ_of_lt hk, hqk⟩
          have hlt' : ∃ k, k < m ∧ q = strBitVar X k := ⟨k, hk, hqk⟩
          simp only [hlt', hex, ↓reduceIte]
        · have hnot : ¬ ∃ k, k < m + 1 ∧ q = strBitVar X k := by
            rintro ⟨k, hk, hqk⟩
            by_cases hkm : k = m
            · subst hkm; exact hqm hqk
            · exact hlt ⟨k, by omega, hqk⟩
          simp only [hlt, hnot, ↓reduceIte]

/-- Key locally nameless commutation: opening `substFVar σ (closeOne k v ψ)` with `C` yields
`substFVar (fun u => if u = v then C else σ u) ψ` with zero freshness side conditions. -/
theorem openQ_substFVar_closeOne (v : Nat) (C : QForm) (σ : Nat → QForm)
    (hC : lcQ 0 C = true) (hσ : ∀ u, lcQ 0 (σ u) = true) :
    ∀ (k : Nat) (ψ : QForm), lcQ k ψ = true →
      openQ k C (substFVar σ (closeOne k v ψ)) =
        substFVar (fun u => if u = v then C else σ u) ψ
  | _, .bot, _ | _, .top, _ => rfl
  | k, .fvar u, _ => by
      dsimp only [closeOne]
      by_cases huv : u = v
      · subst huv; simp [substFVar, openQ]
      · simp only [huv, ↓reduceIte, substFVar]
        exact openQ_id_of_lcQ (Nat.zero_le k) C (σ u) (hσ u)
  | k, .bvar j, h => by
      have hj : j < k := of_decide_eq_true h
      have hne : j ≠ k := by omega
      simp [closeOne, substFVar, openQ, hne]
  | k, .neg ψ, h => congrArg QForm.neg (openQ_substFVar_closeOne v C σ hC hσ k ψ h)
  | k, .and ψ₁ ψ₂, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.and
        (openQ_substFVar_closeOne v C σ hC hσ k ψ₁ h.1)
        (openQ_substFVar_closeOne v C σ hC hσ k ψ₂ h.2)
  | k, .or ψ₁ ψ₂, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.or
        (openQ_substFVar_closeOne v C σ hC hσ k ψ₁ h.1)
        (openQ_substFVar_closeOne v C σ hC hσ k ψ₂ h.2)
  | k, .imp ψ₁ ψ₂, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.imp
        (openQ_substFVar_closeOne v C σ hC hσ k ψ₁ h.1)
        (openQ_substFVar_closeOne v C σ hC hσ k ψ₂ h.2)
  | k, .ex body, h =>
      congrArg QForm.ex (openQ_substFVar_closeOne v C σ hC hσ (k + 1) body h)
  | k, .all body, h =>
      congrArg QForm.all (openQ_substFVar_closeOne v C σ hC hσ (k + 1) body h)

/-- Recursive update of bit assignment `a` writing the first `m` bits of word `w` into
`strBitVar X 0, …, strBitVar X (m - 1)`. -/
def writeStrBits (X : Nat) : Nat → Word → (Nat → Bool) → (Nat → Bool)
  | 0, _, a => a
  | k + 1, w, a =>
      QuantifiedFregeG.updateEnv (writeStrBits X k w a)
        (strBitVar X k) (OracleCircuit.lookup w k)

/-- Reading back bit `j < m` of string variable `X` after `writeStrBits X m w a`. -/
theorem writeStrBits_lookup_same (X : Nat) :
    ∀ (m : Nat) (w : Word) (a : Nat → Bool) (j : Nat),
      j < m → writeStrBits X m w a (strBitVar X j) = OracleCircuit.lookup w j
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, a, j, hj => by
      dsimp only [writeStrBits, QuantifiedFregeG.updateEnv]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : strBitVar X j ≠ strBitVar X k := fun heq => hjk (strBitVar_inj heq).2
        simp only [hne, ↓reduceIte]
        exact writeStrBits_lookup_same X k w a j (by omega)

/-- Reading any variable `q` not in `{strBitVar X j | j < m}` is unchanged by `writeStrBits`. -/
theorem writeStrBits_lookup_other (X : Nat) :
    ∀ (m : Nat) (w : Word) (a : Nat → Bool) (q : Nat),
      (∀ j < m, q ≠ strBitVar X j) → writeStrBits X m w a q = a q
  | 0, _, _, _, _ => rfl
  | k + 1, w, a, q, hq => by
      dsimp only [writeStrBits, QuantifiedFregeG.updateEnv]
      have hne : q ≠ strBitVar X k := hq k (Nat.lt_succ_self k)
      simp only [hne, ↓reduceIte]
      exact writeStrBits_lookup_other X k w a q (fun j hj => hq j (Nat.lt_succ_of_lt hj))

private theorem qEval_exBlockQ_iff (X : Nat) :
    ∀ (m : Nat) (φ : QForm), lcQ 0 φ = true →
      ∀ (a : Nat → Bool),
        qEval a (exBlockQ X m φ) = true ↔
          ∃ w : Word, w.length = m ∧ qEval (writeStrBits X m w a) φ = true
  | 0, φ, _, a => by
      constructor
      · intro h; exact ⟨[], rfl, h⟩
      · rintro ⟨w, hw, h⟩; exact h
  | k + 1, φ, hlc, a => by
      dsimp only [exBlockQ, qEval, evalQ]
      have hlc_k : lcQ 0 (exBlockQ X k φ) = true := lcQ_exBlockQ X k φ hlc
      have hev : ∀ b : Bool,
          evalQ [b] a (closeOne 0 (strBitVar X k) (exBlockQ X k φ)) =
            qEval (QuantifiedFregeG.updateEnv a (strBitVar X k) b) (exBlockQ X k φ) := by
        intro b
        have hopen := evalQ_openQ (B := qBool b) (by cases b <;> rfl)
          (closeOne 0 (strBitVar X k) (exBlockQ X k φ)) [] a
          (lcQ_closeOne (strBitVar X k) 0 _ hlc_k)
        simp only [List.nil_append, List.length_nil, qEval, evalQ_qBool] at hopen
        rw [← hopen]
        have hsub := openQ_substFVar_closeOne (strBitVar X k) (qBool b) QForm.fvar
          (by cases b <;> rfl) (fun _ => rfl) 0 (exBlockQ X k φ) hlc_k
        have hid : substFVar QForm.fvar (closeOne 0 (strBitVar X k) (exBlockQ X k φ)) =
            closeOne 0 (strBitVar X k) (exBlockQ X k φ) := by
          clear hopen hsub
          generalize closeOne 0 (strBitVar X k) (exBlockQ X k φ) = ψ
          induction ψ with
          | bot | top | fvar _ | bvar _ => rfl
          | neg _ ih => exact congrArg QForm.neg ih
          | and _ _ ih1 ih2 => exact congrArg₂ QForm.and ih1 ih2
          | or _ _ ih1 ih2 => exact congrArg₂ QForm.or ih1 ih2
          | imp _ _ ih1 ih2 => exact congrArg₂ QForm.imp ih1 ih2
          | ex _ ih => exact congrArg QForm.ex ih
          | all _ ih => exact congrArg QForm.all ih
        rw [hid] at hsub
        rw [hsub]
        have hevsub := evalQ_substFVar (fun u => if u = strBitVar X k then qBool b else .fvar u)
          (fun u => by split <;> [cases b <;> rfl; rfl]) (exBlockQ X k φ) [] a
        rw [hevsub]
        dsimp only [qEval]
        congr 1; funext u
        dsimp only [QuantifiedFregeG.updateEnv]
        by_cases hu : u = strBitVar X k <;> simp [hu, evalQ]
      rw [Bool.or_eq_true, hev false, hev true,
        qEval_exBlockQ_iff X k φ hlc, qEval_exBlockQ_iff X k φ hlc]
      have hcomm : ∀ (w : Word) (b : Bool), w.length = k →
          writeStrBits X (k + 1) (w ++ [b]) a =
            writeStrBits X k w (QuantifiedFregeG.updateEnv a (strBitVar X k) b) := by
        intro w b hw
        funext q
        by_cases hqk : q = strBitVar X k
        · subst hqk
          rw [writeStrBits_lookup_same X (k + 1) (w ++ [b]) a k (Nat.lt_succ_self k),
            writeStrBits_lookup_other X k w _ (strBitVar X k)
              (fun j hj heq => Nat.ne_of_lt hj (strBitVar_inj heq).2.symm)]
          dsimp only [QuantifiedFregeG.updateEnv, OracleCircuit.lookup]
          simp only [↓reduceIte]
          rw [List.getElem?_append_right (Nat.le_of_eq hw), hw, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        · by_cases hex : ∃ j, j < k ∧ q = strBitVar X j
          · rcases hex with ⟨j, hj, rfl⟩
            rw [writeStrBits_lookup_same X (k + 1) (w ++ [b]) a j (Nat.lt_succ_of_lt hj),
              writeStrBits_lookup_same X k w _ j hj]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_append_left (by omega)]
          · rw [writeStrBits_lookup_other X (k + 1) (w ++ [b]) a q (fun j hj hqj => by
                  by_cases hjk : j = k
                  · subst hjk; exact hqk hqj
                  · exact hex ⟨j, by omega, hqj⟩),
              writeStrBits_lookup_other X k w _ q (fun j hj hqj => hex ⟨j, hj, hqj⟩)]
            dsimp only [QuantifiedFregeG.updateEnv]
            simp only [hqk, ↓reduceIte]
      constructor
      · rintro (⟨w, hw, hs⟩ | ⟨w, hw, hs⟩)
        · exact ⟨w ++ [false], by simp [hw], by rwa [hcomm w false hw]⟩
        · exact ⟨w ++ [true], by simp [hw], by rwa [hcomm w true hw]⟩
      · rintro ⟨w, hw, hs⟩
        let pref := w.take k
        let b := OracleCircuit.lookup w k
        have hpref_len : pref.length = k := by simp [pref, hw]
        have hw_eq : w = pref ++ [b] := by
          apply List.ext_getElem (by simp [pref, hw])
          intro j hj1 hj2
          by_cases hjk : j < k
          · rw [List.getElem_append_left (by rw [hpref_len]; exact hjk)]
            simp only [pref, List.getElem_take]
          · have hjeq : j = k := by omega
            subst hjeq
            rw [List.getElem_append_right (Nat.le_of_eq hpref_len)]
            simp only [hpref_len, Nat.sub_self, List.getElem_cons_zero, b, OracleCircuit.lookup,
              List.getElem?_eq_getElem hj1, Option.getD_some]
        rw [hw_eq, hcomm pref b hpref_len] at hs
        cases hb : b with
        | false => rw [hb] at hs; exact Or.inl ⟨pref, hpref_len, hs⟩
        | true => rw [hb] at hs; exact Or.inr ⟨pref, hpref_len, hs⟩

private theorem qEval_allBlockQ_iff (X : Nat) :
    ∀ (m : Nat) (φ : QForm), lcQ 0 φ = true →
      ∀ (a : Nat → Bool),
        qEval a (allBlockQ X m φ) = true ↔
          ∀ w : Word, w.length = m → qEval (writeStrBits X m w a) φ = true
  | 0, φ, _, a => by
      constructor
      · intro h _ _; exact h
      · intro h; exact h [] rfl
  | k + 1, φ, hlc, a => by
      dsimp only [allBlockQ, qEval, evalQ]
      have hlc_k : lcQ 0 (allBlockQ X k φ) = true := lcQ_allBlockQ X k φ hlc
      have hev : ∀ b : Bool,
          evalQ [b] a (closeOne 0 (strBitVar X k) (allBlockQ X k φ)) =
            qEval (QuantifiedFregeG.updateEnv a (strBitVar X k) b) (allBlockQ X k φ) := by
        intro b
        have hopen := evalQ_openQ (B := qBool b) (by cases b <;> rfl)
          (closeOne 0 (strBitVar X k) (allBlockQ X k φ)) [] a
          (lcQ_closeOne (strBitVar X k) 0 _ hlc_k)
        simp only [List.nil_append, List.length_nil, qEval, evalQ_qBool] at hopen
        rw [← hopen]
        have hsub := openQ_substFVar_closeOne (strBitVar X k) (qBool b) QForm.fvar
          (by cases b <;> rfl) (fun _ => rfl) 0 (allBlockQ X k φ) hlc_k
        have hid : substFVar QForm.fvar (closeOne 0 (strBitVar X k) (allBlockQ X k φ)) =
            closeOne 0 (strBitVar X k) (allBlockQ X k φ) := by
          clear hopen hsub
          generalize closeOne 0 (strBitVar X k) (allBlockQ X k φ) = ψ
          induction ψ with
          | bot | top | fvar _ | bvar _ => rfl
          | neg _ ih => exact congrArg QForm.neg ih
          | and _ _ ih1 ih2 => exact congrArg₂ QForm.and ih1 ih2
          | or _ _ ih1 ih2 => exact congrArg₂ QForm.or ih1 ih2
          | imp _ _ ih1 ih2 => exact congrArg₂ QForm.imp ih1 ih2
          | ex _ ih => exact congrArg QForm.ex ih
          | all _ ih => exact congrArg QForm.all ih
        rw [hid] at hsub
        rw [hsub]
        have hevsub := evalQ_substFVar (fun u => if u = strBitVar X k then qBool b else .fvar u)
          (fun u => by split <;> [cases b <;> rfl; rfl]) (allBlockQ X k φ) [] a
        rw [hevsub]
        dsimp only [qEval]
        congr 1; funext u
        dsimp only [QuantifiedFregeG.updateEnv]
        by_cases hu : u = strBitVar X k <;> simp [hu, evalQ]
      rw [Bool.and_eq_true, hev false, hev true,
        qEval_allBlockQ_iff X k φ hlc, qEval_allBlockQ_iff X k φ hlc]
      have hcomm : ∀ (w : Word) (b : Bool), w.length = k →
          writeStrBits X (k + 1) (w ++ [b]) a =
            writeStrBits X k w (QuantifiedFregeG.updateEnv a (strBitVar X k) b) := by
        intro w b hw
        funext q
        by_cases hqk : q = strBitVar X k
        · subst hqk
          rw [writeStrBits_lookup_same X (k + 1) (w ++ [b]) a k (Nat.lt_succ_self k),
            writeStrBits_lookup_other X k w _ (strBitVar X k)
              (fun j hj heq => Nat.ne_of_lt hj (strBitVar_inj heq).2.symm)]
          dsimp only [QuantifiedFregeG.updateEnv, OracleCircuit.lookup]
          simp only [↓reduceIte]
          rw [List.getElem?_append_right (Nat.le_of_eq hw), hw, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        · by_cases hex : ∃ j, j < k ∧ q = strBitVar X j
          · rcases hex with ⟨j, hj, rfl⟩
            rw [writeStrBits_lookup_same X (k + 1) (w ++ [b]) a j (Nat.lt_succ_of_lt hj),
              writeStrBits_lookup_same X k w _ j hj]
            dsimp only [OracleCircuit.lookup]
            rw [List.getElem?_append_left (by omega)]
          · rw [writeStrBits_lookup_other X (k + 1) (w ++ [b]) a q (fun j hj hqj => by
                  by_cases hjk : j = k
                  · subst hjk; exact hqk hqj
                  · exact hex ⟨j, by omega, hqj⟩),
              writeStrBits_lookup_other X k w _ q (fun j hj hqj => hex ⟨j, hj, hqj⟩)]
            dsimp only [QuantifiedFregeG.updateEnv]
            simp only [hqk, ↓reduceIte]
      constructor
      · rintro ⟨hf, ht⟩ w hw
        let pref := w.take k
        let b := OracleCircuit.lookup w k
        have hpref_len : pref.length = k := by simp [pref, hw]
        have hw_eq : w = pref ++ [b] := by
          apply List.ext_getElem (by simp [pref, hw])
          intro j hj1 hj2
          by_cases hjk : j < k
          · rw [List.getElem_append_left (by rw [hpref_len]; exact hjk)]
            simp only [pref, List.getElem_take]
          · have hjeq : j = k := by omega
            subst hjeq
            rw [List.getElem_append_right (Nat.le_of_eq hpref_len)]
            simp only [hpref_len, Nat.sub_self, List.getElem_cons_zero, b, OracleCircuit.lookup,
              List.getElem?_eq_getElem hj1, Option.getD_some]
        rw [hw_eq, hcomm pref b hpref_len]
        cases hb : b with
        | false => exact hf pref hpref_len
        | true => exact ht pref hpref_len
      · intro hall
        exact ⟨fun w hw => by rw [← hcomm w false hw]; exact hall (w ++ [false]) (by simp [hw]),
          fun w hw => by rw [← hcomm w true hw]; exact hall (w ++ [true]) (by simp [hw])⟩

/-- Propositional translation `translateS0 ρ L φ : QForm` of a `Σ^B_0` formula at fixed number
environment `ρ` and string-length profile `L`. -/
def translateS0 (ρ L : Nat → Nat) : SigmaB0Form → QForm
  | .eq t₁ t₂ => qBool (decide (t₁.evalLen ρ L = t₂.evalLen ρ L))
  | .le t₁ t₂ => qBool (decide (t₁.evalLen ρ L ≤ t₂.evalLen ρ L))
  | .lt t₁ t₂ => qBool (decide (t₁.evalLen ρ L < t₂.evalLen ρ L))
  | .mem t X =>
      let k := t.evalLen ρ L
      if k < L X then .fvar (strBitVar X k) else .bot
  | .const b => qBool b
  | .neg φ => .neg (translateS0 ρ L φ)
  | .and φ ψ => .and (translateS0 ρ L φ) (translateS0 ρ L ψ)
  | .or φ ψ => .or (translateS0 ρ L φ) (translateS0 ρ L ψ)
  | .bAll x b φ =>
      qConj ((List.range (b.evalLen ρ L)).map fun k => translateS0 (updateEnv ρ x k) L φ)
  | .bEx x b φ =>
      qDisj ((List.range (b.evalLen ρ L)).map fun k => translateS0 (updateEnv ρ x k) L φ)

/-- Recursive propositional translation `translateSOForm ρ L φ : QForm` mapping arbitrary
second-order bounded formulas `SOFormula` into quantified propositional formulas `QForm`. -/
def translateSOForm (ρ L : Nat → Nat) : SOFormula → QForm
  | .s0 φ => translateS0 ρ L φ
  | .neg φ => .neg (translateSOForm ρ L φ)
  | .and φ ψ => .and (translateSOForm ρ L φ) (translateSOForm ρ L ψ)
  | .or φ ψ => .or (translateSOForm ρ L φ) (translateSOForm ρ L ψ)
  | .imp φ ψ => .imp (translateSOForm ρ L φ) (translateSOForm ρ L ψ)
  | .bAll x b φ =>
      qConj ((List.range (b.evalLen ρ L)).map fun k => translateSOForm (updateEnv ρ x k) L φ)
  | .bEx x b φ =>
      qDisj ((List.range (b.evalLen ρ L)).map fun k => translateSOForm (updateEnv ρ x k) L φ)
  | .exStr X t φ =>
      let m := t.evalLen ρ L
      exBlockQ X m (translateSOForm ρ (updateEnv L X m) φ)
  | .allStr X t φ =>
      let m := t.evalLen ρ L
      allBlockQ X m (translateSOForm ρ (updateEnv L X m) φ)

/-- Every `S0Lift` step translates to literally identical `QForm`s (zero translation overhead). -/
theorem translateSOForm_s0Lift {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ)
    (ρ L : Nat → Nat) :
    translateSOForm ρ L (.s0 φ) = translateSOForm ρ L ψ := by
  cases hl <;> rfl

/-- Every `translateS0` output is quantifier-free (`IsQFree = true`). -/
theorem isQFree_translateS0 (ρ L : Nat → Nat) :
    ∀ φ : SigmaB0Form, IsQFree (translateS0 ρ L φ) = true
  | .eq _ _ | .le _ _ | .lt _ _ | .const _ => by dsimp only [translateS0]; exact isQFree_qBool _
  | .mem t X => by
      dsimp only [translateS0]; split <;> rfl
  | .neg φ => isQFree_translateS0 ρ L φ
  | .and φ ψ | .or φ ψ => by
      simp only [translateS0, IsQFree, noQuant, lcQ, Bool.and_eq_true]
      have h1 := isQFree_translateS0 ρ L φ
      have h2 := isQFree_translateS0 ρ L ψ
      simp only [IsQFree, Bool.and_eq_true] at h1 h2
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  | .bAll x b φ =>
      isQFree_qConj fun f hf => by
        rcases List.mem_map.mp hf with ⟨k, _, rfl⟩
        exact isQFree_translateS0 (updateEnv ρ x k) L φ
  | .bEx x b φ =>
      isQFree_qDisj fun f hf => by
        rcases List.mem_map.mp hf with ⟨k, _, rfl⟩
        exact isQFree_translateS0 (updateEnv ρ x k) L φ

/-- Every `translateSOForm` output is locally closed (`lcQ 0 = true`). -/
theorem lcQ_translateSOForm :
    ∀ (φ : SOFormula) (ρ L : Nat → Nat), lcQ 0 (translateSOForm ρ L φ) = true
  | .s0 φ, ρ, L => (Bool.and_eq_true _ _ |>.mp (isQFree_translateS0 ρ L φ)).2
  | .neg φ, ρ, L => lcQ_translateSOForm φ ρ L
  | .and φ ψ, ρ, L | .or φ ψ, ρ, L | .imp φ ψ, ρ, L => by
      simp only [translateSOForm, lcQ, Bool.and_eq_true]
      exact ⟨lcQ_translateSOForm φ ρ L, lcQ_translateSOForm ψ ρ L⟩
  | .bAll x b φ, ρ, L => by
      dsimp only [translateSOForm]
      generalize List.range (b.evalLen ρ L) = ks
      induction ks with
      | nil => rfl
      | cons k rest ih =>
          simp only [List.map_cons, qConj, lcQ, Bool.and_eq_true]
          exact ⟨lcQ_translateSOForm φ (updateEnv ρ x k) L, ih⟩
  | .bEx x b φ, ρ, L => by
      dsimp only [translateSOForm]
      generalize List.range (b.evalLen ρ L) = ks
      induction ks with
      | nil => rfl
      | cons k rest ih =>
          simp only [List.map_cons, qDisj, lcQ, Bool.and_eq_true]
          exact ⟨lcQ_translateSOForm φ (updateEnv ρ x k) L, ih⟩
  | .exStr X t φ, ρ, L => lcQ_exBlockQ X _ _ (lcQ_translateSOForm φ ρ _)
  | .allStr X t φ, ρ, L => lcQ_allBlockQ X _ _ (lcQ_translateSOForm φ ρ _)

private theorem isSigmaQ_qConj {i : Nat} :
    ∀ (fs : List QForm), (∀ f ∈ fs, IsSigmaQ i f = true) → IsSigmaQ i (qConj fs) = true
  | [], _ => by cases i <;> rfl
  | f :: fs, h => by
      have hf := h f List.mem_cons_self
      have hrest := isSigmaQ_qConj fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
      cases i with
      | zero =>
          simp only [isSigmaQ_zero, IsQFree, noQuant, lcQ, qConj, Bool.and_eq_true] at hf hrest ⊢
          exact ⟨⟨hf.1, hrest.1⟩, ⟨hf.2, hrest.2⟩⟩
      | succ k => exact isSigmaQ_and_succ hf hrest

private theorem isPiQ_qConj {i : Nat} :
    ∀ (fs : List QForm), (∀ f ∈ fs, IsPiQ i f = true) → IsPiQ i (qConj fs) = true
  | [], _ => by cases i <;> rfl
  | f :: fs, h => by
      have hf := h f List.mem_cons_self
      have hrest := isPiQ_qConj fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
      cases i with
      | zero =>
          simp only [isPiQ_zero, IsQFree, noQuant, lcQ, qConj, Bool.and_eq_true] at hf hrest ⊢
          exact ⟨⟨hf.1, hrest.1⟩, ⟨hf.2, hrest.2⟩⟩
      | succ k =>
          simp only [IsPiQ, lcQ, qConj, Bool.and_eq_true] at hf hrest ⊢
          exact ⟨bandMpr ⟨hf.1, hrest.1⟩, ⟨hf.2, hrest.2⟩⟩

private theorem isSigmaQ_qDisj {i : Nat} :
    ∀ (fs : List QForm), (∀ f ∈ fs, IsSigmaQ i f = true) → IsSigmaQ i (qDisj fs) = true
  | [], _ => by cases i <;> rfl
  | f :: fs, h => by
      have hf := h f List.mem_cons_self
      have hrest := isSigmaQ_qDisj fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
      cases i with
      | zero =>
          simp only [isSigmaQ_zero, IsQFree, noQuant, lcQ, qDisj, Bool.and_eq_true] at hf hrest ⊢
          exact ⟨⟨hf.1, hrest.1⟩, ⟨hf.2, hrest.2⟩⟩
      | succ k => exact isSigmaQ_or_succ hf hrest

private theorem isPiQ_qDisj {i : Nat} :
    ∀ (fs : List QForm), (∀ f ∈ fs, IsPiQ i f = true) → IsPiQ i (qDisj fs) = true
  | [], _ => by cases i <;> rfl
  | f :: fs, h => by
      have hf := h f List.mem_cons_self
      have hrest := isPiQ_qDisj fs (fun g hg => h g (List.mem_cons_of_mem _ hg))
      cases i with
      | zero =>
          simp only [isPiQ_zero, IsQFree, noQuant, lcQ, qDisj, Bool.and_eq_true] at hf hrest ⊢
          exact ⟨⟨hf.1, hrest.1⟩, ⟨hf.2, hrest.2⟩⟩
      | succ k =>
          simp only [IsPiQ, lcQ, qDisj, Bool.and_eq_true] at hf hrest ⊢
          exact ⟨bandMpr ⟨hf.1, hrest.1⟩, ⟨hf.2, hrest.2⟩⟩

/-- Quantifier-rank preservation of `translateSOForm`: `IsSigmaB i φ → IsSigmaQ i ⟦φ⟧` and
`IsPiB i φ → IsPiQ i ⟦φ⟧` for every `i : Nat`. -/
theorem isRankQ_translateSOForm :
    ∀ (i : Nat) (φ : SOFormula) (ρ L : Nat → Nat),
      (IsSigmaB i φ = true → IsSigmaQ i (translateSOForm ρ L φ) = true) ∧
      (IsPiB i φ = true → IsPiQ i (translateSOForm ρ L φ) = true) := by
  intro i
  induction i with
  | zero =>
      intro φ
      induction φ with
      | s0 φ₀ =>
          intro ρ L
          have hqf := isQFree_translateS0 ρ L φ₀
          exact ⟨fun _ => isSigmaQ_of_isQFree 0 hqf, fun _ => isPiQ_of_isQFree 0 hqf⟩
      | neg ψ ih =>
          intro ρ L
          have h := ih ρ L
          exact ⟨fun hs => h.1 hs, fun hp => h.2 hp⟩
      | and ψ₁ ψ₂ ih1 ih2 =>
          intro ρ L
          have h1 := ih1 ρ L; have h2 := ih2 ρ L
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isSigmaB_zero, hasNoStrQuant, Bool.and_eq_true] at h
            have s1 := h1.1 h.1; have s2 := h2.1 h.2
            simp only [isSigmaQ_zero, IsQFree, translateSOForm, noQuant, lcQ, Bool.and_eq_true] at s1 s2 ⊢
            exact ⟨⟨s1.1, s2.1⟩, ⟨s1.2, s2.2⟩⟩
          · simp only [isPiB_zero, hasNoStrQuant, Bool.and_eq_true] at h
            have p1 := h1.2 h.1; have p2 := h2.2 h.2
            simp only [isPiQ_zero, IsQFree, translateSOForm, noQuant, lcQ, Bool.and_eq_true] at p1 p2 ⊢
            exact ⟨⟨p1.1, p2.1⟩, ⟨p1.2, p2.2⟩⟩
      | or ψ₁ ψ₂ ih1 ih2 =>
          intro ρ L
          have h1 := ih1 ρ L; have h2 := ih2 ρ L
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isSigmaB_zero, hasNoStrQuant, Bool.and_eq_true] at h
            have s1 := h1.1 h.1; have s2 := h2.1 h.2
            simp only [isSigmaQ_zero, IsQFree, translateSOForm, noQuant, lcQ, Bool.and_eq_true] at s1 s2 ⊢
            exact ⟨⟨s1.1, s2.1⟩, ⟨s1.2, s2.2⟩⟩
          · simp only [isPiB_zero, hasNoStrQuant, Bool.and_eq_true] at h
            have p1 := h1.2 h.1; have p2 := h2.2 h.2
            simp only [isPiQ_zero, IsQFree, translateSOForm, noQuant, lcQ, Bool.and_eq_true] at p1 p2 ⊢
            exact ⟨⟨p1.1, p2.1⟩, ⟨p1.2, p2.2⟩⟩
      | imp ψ₁ ψ₂ ih1 ih2 =>
          intro ρ L
          have h1 := ih1 ρ L; have h2 := ih2 ρ L
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isSigmaB_zero, hasNoStrQuant, Bool.and_eq_true] at h
            have s1 := h1.1 h.1; have s2 := h2.1 h.2
            simp only [isSigmaQ_zero, IsQFree, translateSOForm, noQuant, lcQ, Bool.and_eq_true] at s1 s2 ⊢
            exact ⟨⟨s1.1, s2.1⟩, ⟨s1.2, s2.2⟩⟩
          · simp only [isPiB_zero, hasNoStrQuant, Bool.and_eq_true] at h
            have p1 := h1.2 h.1; have p2 := h2.2 h.2
            simp only [isPiQ_zero, IsQFree, translateSOForm, noQuant, lcQ, Bool.and_eq_true] at p1 p2 ⊢
            exact ⟨⟨p1.1, p2.1⟩, ⟨p1.2, p2.2⟩⟩
      | bAll x b ψ ih =>
          intro ρ L
          exact ⟨fun h => isSigmaQ_qConj _ (fun f hf => by
              rcases List.mem_map.mp hf with ⟨k, _, rfl⟩; exact (ih (updateEnv ρ x k) L).1 h),
            fun h => isPiQ_qConj _ (fun f hf => by
              rcases List.mem_map.mp hf with ⟨k, _, rfl⟩; exact (ih (updateEnv ρ x k) L).2 h)⟩
      | bEx x b ψ ih =>
          intro ρ L
          exact ⟨fun h => isSigmaQ_qDisj _ (fun f hf => by
              rcases List.mem_map.mp hf with ⟨k, _, rfl⟩; exact (ih (updateEnv ρ x k) L).1 h),
            fun h => isPiQ_qDisj _ (fun f hf => by
              rcases List.mem_map.mp hf with ⟨k, _, rfl⟩; exact (ih (updateEnv ρ x k) L).2 h)⟩
      | exStr _ _ _ _ | allStr _ _ _ _ =>
          intro _ _; exact ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | succ i ih_i =>
      intro φ
      induction φ with
      | s0 φ₀ =>
          intro ρ L
          have hqf := isQFree_translateS0 ρ L φ₀
          exact ⟨fun _ => isSigmaQ_of_isQFree (i + 1) hqf, fun _ => isPiQ_of_isQFree (i + 1) hqf⟩
      | neg ψ ih =>
          intro ρ L
          have h := ih ρ L
          exact ⟨fun hs => h.2 hs, fun hp => h.1 hp⟩
      | and ψ₁ ψ₂ ih1 ih2 =>
          intro ρ L
          have h1 := ih1 ρ L; have h2 := ih2 ρ L
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isSigmaB_succ_and, Bool.and_eq_true] at h
            exact isSigmaQ_and_succ (h1.1 h.1) (h2.1 h.2)
          · simp only [isPiB_succ_and, Bool.and_eq_true] at h
            have p1 := h1.2 h.1; have p2 := h2.2 h.2
            simp only [IsPiQ, translateSOForm, lcQ, Bool.and_eq_true] at p1 p2 ⊢
            exact ⟨bandMpr ⟨p1.1, p2.1⟩, ⟨p1.2, p2.2⟩⟩
      | or ψ₁ ψ₂ ih1 ih2 =>
          intro ρ L
          have h1 := ih1 ρ L; have h2 := ih2 ρ L
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isSigmaB_succ_or, Bool.and_eq_true] at h
            exact isSigmaQ_or_succ (h1.1 h.1) (h2.1 h.2)
          · simp only [isPiB_succ_or, Bool.and_eq_true] at h
            have p1 := h1.2 h.1; have p2 := h2.2 h.2
            simp only [IsPiQ, translateSOForm, lcQ, Bool.and_eq_true] at p1 p2 ⊢
            exact ⟨bandMpr ⟨p1.1, p2.1⟩, ⟨p1.2, p2.2⟩⟩
      | imp ψ₁ ψ₂ ih1 ih2 =>
          intro ρ L
          have h1 := ih1 ρ L; have h2 := ih2 ρ L
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [isSigmaB_succ_imp, Bool.and_eq_true] at h
            exact isSigmaQ_imp_succ (h1.2 h.1) (h2.1 h.2)
          · simp only [isPiB_succ_imp, Bool.and_eq_true] at h
            exact isPiQ_imp_succ (h1.1 h.1) (h2.2 h.2)
      | bAll x b ψ ih =>
          intro ρ L
          exact ⟨fun h => isSigmaQ_qConj _ (fun f hf => by
              rcases List.mem_map.mp hf with ⟨k, _, rfl⟩; exact (ih (updateEnv ρ x k) L).1 h),
            fun h => isPiQ_qConj _ (fun f hf => by
              rcases List.mem_map.mp hf with ⟨k, _, rfl⟩; exact (ih (updateEnv ρ x k) L).2 h)⟩
      | bEx x b ψ ih =>
          intro ρ L
          exact ⟨fun h => isSigmaQ_qDisj _ (fun f hf => by
              rcases List.mem_map.mp hf with ⟨k, _, rfl⟩; exact (ih (updateEnv ρ x k) L).1 h),
            fun h => isPiQ_qDisj _ (fun f hf => by
              rcases List.mem_map.mp hf with ⟨k, _, rfl⟩; exact (ih (updateEnv ρ x k) L).2 h)⟩
      | exStr X t ψ ih =>
          intro ρ L
          refine ⟨fun h => isSigmaQ_exBlockQ i X _ _ ((ih ρ _).1 h), fun h => ?_⟩
          rw [isPiB_succ_exStr] at h
          exact isSigmaQ_to_isPiQ_succ _ ((ih_i (.exStr X t ψ) ρ L).1 h)
      | allStr X t ψ ih =>
          intro ρ L
          refine ⟨fun h => ?_, fun h => isPiQ_allBlockQ i X _ _ ((ih ρ _).2 h)⟩
          rw [isSigmaB_succ_allStr] at h
          exact isPiQ_to_isSigmaQ_succ _ ((ih_i (.allStr X t ψ) ρ L).2 h)

/-- `translateSOForm` maps `IsSigmaB i` formulas to `IsSigmaQ i` formulas. -/
theorem isSigmaQ_translateSOForm {i : Nat} {φ : SOFormula} (h : IsSigmaB i φ = true)
    (ρ L : Nat → Nat) : IsSigmaQ i (translateSOForm ρ L φ) = true :=
  (isRankQ_translateSOForm i φ ρ L).1 h

/-- `translateSOForm` maps `IsPiB i` formulas to `IsPiQ i` formulas. -/
theorem isPiQ_translateSOForm {i : Nat} {φ : SOFormula} (h : IsPiB i φ = true)
    (ρ L : Nat → Nat) : IsPiQ i (translateSOForm ρ L φ) = true :=
  (isRankQ_translateSOForm i φ ρ L).2 h

/-- `translateSOForm` maps `IsSigmaOrPiB i` formulas to `isSigOrPi i` formulas. -/
theorem isSigOrPi_translateSOForm {i : Nat} {φ : SOFormula} (h : IsSigmaOrPiB i φ = true)
    (ρ L : Nat → Nat) : isSigOrPi i (translateSOForm ρ L φ) = true := by
  simp only [IsSigmaOrPiB, Bool.or_eq_true] at h
  simp only [isSigOrPi, Bool.or_eq_true]
  exact h.imp (fun hs => isSigmaQ_translateSOForm hs ρ L) (fun hp => isPiQ_translateSOForm hp ρ L)

/-- `translateSOForm` maps `AllSigmaOrPiB i` formula lists to `allSigOrPi i` lists. -/
theorem allSigOrPi_map_translateSOForm {i : Nat} {Γ : List SOFormula} (h : AllSigmaOrPiB i Γ = true)
    (ρ L : Nat → Nat) : allSigOrPi i (Γ.map (translateSOForm ρ L)) = true := by
  simp only [AllSigmaOrPiB, List.all_eq_true] at h
  simp only [allSigOrPi, List.all_eq_true, List.mem_map]
  rintro f ⟨φ, hφ, rfl⟩
  exact isSigOrPi_translateSOForm (h φ hφ) ρ L

/-- Agreement between a propositional truth assignment `a : Nat → Bool` and a two-sorted string
assignment `σ : Nat → Word` on all bit variables `strBitVar X k` (`k < L X`). -/
def BitAssignAgrees (L : Nat → Nat) (σ : Nat → Word) (a : Nat → Bool) : Prop :=
  (∀ X, (σ X).length = L X) ∧
  ∀ X k, k < L X → a (strBitVar X k) = OracleCircuit.lookup (σ X) k

/-- Exact truth preservation for `translateS0`. -/
theorem eval_translateS0_eq (ρ L : Nat → Nat) (σ : Nat → Word) (a : Nat → Bool)
    (hA : BitAssignAgrees L σ a) :
    ∀ φ : SigmaB0Form, qEval a (translateS0 ρ L φ) = satSigmaB0 ρ σ φ
  | .eq t₁ t₂ => by
      have h1 := evalLen_eq_eval (ρ := ρ) hA.1 t₁
      have h2 := evalLen_eq_eval (ρ := ρ) hA.1 t₂
      dsimp only [translateS0, qEval, satSigmaB0]
      rw [evalQ_qBool, h1, h2]
  | .le t₁ t₂ => by
      have h1 := evalLen_eq_eval (ρ := ρ) hA.1 t₁
      have h2 := evalLen_eq_eval (ρ := ρ) hA.1 t₂
      dsimp only [translateS0, qEval, satSigmaB0]
      rw [evalQ_qBool, h1, h2]
  | .lt t₁ t₂ => by
      have h1 := evalLen_eq_eval (ρ := ρ) hA.1 t₁
      have h2 := evalLen_eq_eval (ρ := ρ) hA.1 t₂
      dsimp only [translateS0, qEval, satSigmaB0]
      rw [evalQ_qBool, h1, h2]
  | .mem t X => by
      have ht := evalLen_eq_eval (ρ := ρ) hA.1 t
      dsimp only [translateS0, satSigmaB0]
      rw [← ht]
      by_cases hlt : t.evalLen ρ L < L X
      · simp only [hlt, ↓reduceIte, qEval, evalQ]
        exact hA.2 X (t.evalLen ρ L) hlt
      · simp only [hlt, ↓reduceIte, qEval, evalQ]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_eq_none (by rw [hA.1 X]; omega)]; rfl
  | .const b => by simp [translateS0, qEval, satSigmaB0]
  | .neg φ => congrArg (!·) (eval_translateS0_eq ρ L σ a hA φ)
  | .and φ ψ => by
      dsimp only [translateS0, satSigmaB0]
      change (qEval a (translateS0 ρ L φ) && qEval a (translateS0 ρ L ψ)) = _
      rw [eval_translateS0_eq ρ L σ a hA φ, eval_translateS0_eq ρ L σ a hA ψ]
  | .or φ ψ => by
      dsimp only [translateS0, satSigmaB0]
      change (qEval a (translateS0 ρ L φ) || qEval a (translateS0 ρ L ψ)) = _
      rw [eval_translateS0_eq ρ L σ a hA φ, eval_translateS0_eq ρ L σ a hA ψ]
  | .bAll x b φ => by
      dsimp only [translateS0, qEval, satSigmaB0]
      rw [evalQ_qConj, List.all_map, evalLen_eq_eval (ρ := ρ) hA.1 b]
      congr 1; funext k
      exact eval_translateS0_eq (updateEnv ρ x k) L σ a hA φ
  | .bEx x b φ => by
      dsimp only [translateS0, qEval, satSigmaB0]
      rw [evalQ_qDisj, List.any_map, evalLen_eq_eval (ρ := ρ) hA.1 b]
      congr 1; funext k
      exact eval_translateS0_eq (updateEnv ρ x k) L σ a hA φ

/-- Exact computable truth preservation of `translateSOForm`: `qEval a ⟦φ⟧_{ρ,L} = evalSOBool ρ σ φ`. -/
theorem eval_translateSOForm_eq :
    ∀ (φ : SOFormula) (ρ L : Nat → Nat) (σ : Nat → Word) (a : Nat → Bool),
      BitAssignAgrees L σ a →
      qEval a (translateSOForm ρ L φ) = evalSOBool ρ σ φ
  | .s0 φ, ρ, L, σ, a, hA => eval_translateS0_eq ρ L σ a hA φ
  | .neg φ, ρ, L, σ, a, hA => congrArg (!·) (eval_translateSOForm_eq φ ρ L σ a hA)
  | .and φ ψ, ρ, L, σ, a, hA => by
      dsimp only [translateSOForm, evalSOBool]
      change (qEval a (translateSOForm ρ L φ) && qEval a (translateSOForm ρ L ψ)) = _
      rw [eval_translateSOForm_eq φ ρ L σ a hA, eval_translateSOForm_eq ψ ρ L σ a hA]
  | .or φ ψ, ρ, L, σ, a, hA => by
      dsimp only [translateSOForm, evalSOBool]
      change (qEval a (translateSOForm ρ L φ) || qEval a (translateSOForm ρ L ψ)) = _
      rw [eval_translateSOForm_eq φ ρ L σ a hA, eval_translateSOForm_eq ψ ρ L σ a hA]
  | .imp φ ψ, ρ, L, σ, a, hA => by
      dsimp only [translateSOForm, evalSOBool]
      change ((!qEval a (translateSOForm ρ L φ)) || qEval a (translateSOForm ρ L ψ)) = _
      rw [eval_translateSOForm_eq φ ρ L σ a hA, eval_translateSOForm_eq ψ ρ L σ a hA]
  | .bAll x b φ, ρ, L, σ, a, hA => by
      dsimp only [translateSOForm, qEval, evalSOBool]
      rw [evalQ_qConj, List.all_map, evalLen_eq_eval (ρ := ρ) hA.1 b]
      congr 1; funext k
      exact eval_translateSOForm_eq φ (updateEnv ρ x k) L σ a hA
  | .bEx x b φ, ρ, L, σ, a, hA => by
      dsimp only [translateSOForm, qEval, evalSOBool]
      rw [evalQ_qDisj, List.any_map, evalLen_eq_eval (ρ := ρ) hA.1 b]
      congr 1; funext k
      exact eval_translateSOForm_eq φ (updateEnv ρ x k) L σ a hA
  | .exStr X t φ, ρ, L, σ, a, hA => by
      apply Bool.eq_iff_iff.mpr
      dsimp only [translateSOForm]
      rw [qEval_exBlockQ_iff X _ _ (lcQ_translateSOForm φ ρ _), evalSOBool_iff_satSO]
      dsimp only [satSO]
      rw [evalLen_eq_eval (ρ := ρ) hA.1 t]
      refine exists_congr fun w => and_congr_right fun hw => ?_
      have hA' : BitAssignAgrees (updateEnv L X (t.eval ρ σ)) (updateEnv σ X w)
          (writeStrBits X (t.eval ρ σ) w a) := by
        refine ⟨fun Y => ?_, fun Y k hk => ?_⟩
        · by_cases hYX : Y = X
          · subst hYX; simp [updateEnv, hw]
          · simp [updateEnv, hYX, hA.1 Y]
        · by_cases hYX : Y = X
          · subst hYX
            simp only [updateEnv_same] at hk ⊢
            exact writeStrBits_lookup_same Y _ w a k hk
          · simp only [updateEnv_ne _ _ hYX] at hk ⊢
            rw [writeStrBits_lookup_other X _ w a (strBitVar Y k)
              (fun _ _ heq => hYX (strBitVar_inj heq).1)]
            exact hA.2 Y k hk
      rw [eval_translateSOForm_eq φ ρ (updateEnv L X (t.eval ρ σ)) (updateEnv σ X w) _ hA',
        evalSOBool_iff_satSO]
  | .allStr X t φ, ρ, L, σ, a, hA => by
      apply Bool.eq_iff_iff.mpr
      dsimp only [translateSOForm]
      rw [qEval_allBlockQ_iff X _ _ (lcQ_translateSOForm φ ρ _), evalSOBool_iff_satSO]
      dsimp only [satSO]
      rw [evalLen_eq_eval (ρ := ρ) hA.1 t]
      refine forall_congr' fun w => imp_congr_right fun hw => ?_
      have hA' : BitAssignAgrees (updateEnv L X (t.eval ρ σ)) (updateEnv σ X w)
          (writeStrBits X (t.eval ρ σ) w a) := by
        refine ⟨fun Y => ?_, fun Y k hk => ?_⟩
        · by_cases hYX : Y = X
          · subst hYX; simp [updateEnv, hw]
          · simp [updateEnv, hYX, hA.1 Y]
        · by_cases hYX : Y = X
          · subst hYX
            simp only [updateEnv_same] at hk ⊢
            exact writeStrBits_lookup_same Y _ w a k hk
          · simp only [updateEnv_ne _ _ hYX] at hk ⊢
            rw [writeStrBits_lookup_other X _ w a (strBitVar Y k)
              (fun _ _ heq => hYX (strBitVar_inj heq).1)]
            exact hA.2 Y k hk
      rw [eval_translateSOForm_eq φ ρ (updateEnv L X (t.eval ρ σ)) (updateEnv σ X w) _ hA',
        evalSOBool_iff_satSO]

/-- Exact semantic truth preservation of `translateSOForm`:
`qEval a (translateSOForm ρ L φ) = true ↔ satSO ρ σ φ`. -/
theorem eval_translateSOForm_iff (φ : SOFormula) (ρ L : Nat → Nat) (σ : Nat → Word)
    (a : Nat → Bool) (hA : BitAssignAgrees L σ a) :
    qEval a (translateSOForm ρ L φ) = true ↔ satSO ρ σ φ := by
  rw [eval_translateSOForm_eq φ ρ L σ a hA, evalSOBool_iff_satSO]

/-- Polynomial degree bound for `NumTerm.evalLen` when all variables and string lengths are `≤ B`. -/
theorem numTerm_evalLen_poly_bound :
    ∀ (t : NumTerm) (ρ L : Nat → Nat) (B : Nat),
      2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, L X ≤ B) →
      t.evalLen ρ L ≤ B ^ t.polyExp
  | .var y, ρ, _, B, _, hρ, _ => by simpa [NumTerm.evalLen, NumTerm.polyExp] using hρ y
  | .zero, _, _, B, _, _, _ => by simp [NumTerm.evalLen, NumTerm.polyExp]
  | .one, _, _, B, hB, _, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]; exact Nat.one_le_pow _ _ (by omega)
  | .len X, _, L, B, _, _, hL => by simpa [NumTerm.evalLen, NumTerm.polyExp] using hL X
  | .add t₁ t₂, ρ, L, B, hB, hρ, hL => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      have h1 := numTerm_evalLen_poly_bound t₁ ρ L B hB hρ hL
      have h2 := numTerm_evalLen_poly_bound t₂ ρ L B hB hρ hL
      have hB1 : 1 ≤ B := by omega
      have hm1 := Nat.le_trans h1 (Nat.pow_le_pow_right hB1 (Nat.le_max_left t₁.polyExp t₂.polyExp))
      have hm2 := Nat.le_trans h2 (Nat.pow_le_pow_right hB1 (Nat.le_max_right t₁.polyExp t₂.polyExp))
      rw [Nat.pow_succ]
      nlinarith
  | .mul t₁ t₂, ρ, L, B, hB, hρ, hL => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      rw [Nat.pow_add]
      exact Nat.mul_le_mul (numTerm_evalLen_poly_bound t₁ ρ L B hB hρ hL)
        (numTerm_evalLen_poly_bound t₂ ρ L B hB hρ hL)

/-- Polynomial size bound for `translateS0`. -/
theorem qSize_translateS0_poly (φ : SigmaB0Form) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ L : Nat → Nat) (B : Nat),
      2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, L X ≤ B) →
      qSize (translateS0 ρ L φ) ≤ C * B ^ E := by
  induction φ with
  | eq _ _ | le _ _ | lt _ _ | const _ =>
      refine ⟨1, 0, Nat.le_refl 1, fun _ _ _ _ _ _ => ?_⟩
      simp [translateS0]
  | mem t X =>
      refine ⟨1, 0, Nat.le_refl 1, fun ρ L _ _ _ _ => ?_⟩
      dsimp only [translateS0]; split <;> simp [qSize]
  | neg ψ ih =>
      rcases ih with ⟨C, E, hC, hbound⟩
      refine ⟨C + 1, E, by omega, fun ρ L B hB hρ hL => ?_⟩
      have hb := hbound ρ L B hB hρ hL
      have hp : 1 ≤ B ^ E := Nat.pow_pos (by omega)
      dsimp only [translateS0, qSize]; rw [Nat.add_mul, Nat.one_mul]; omega
  | and ψ₁ ψ₂ ih1 ih2 | or ψ₁ ψ₂ ih1 ih2 =>
      rcases ih1 with ⟨C₁, E₁, _, hb1⟩
      rcases ih2 with ⟨C₂, E₂, _, hb2⟩
      refine ⟨C₁ + C₂ + 1, max E₁ E₂, by omega, fun ρ L B hB hρ hL => ?_⟩
      have h1 := Nat.le_trans (hb1 ρ L B hB hρ hL)
        (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left E₁ E₂)))
      have h2 := Nat.le_trans (hb2 ρ L B hB hρ hL)
        (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right E₁ E₂)))
      have hp : 1 ≤ B ^ max E₁ E₂ := Nat.pow_pos (by omega)
      dsimp only [translateS0, qSize]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | bAll x b ψ ih =>
      rcases ih with ⟨C, E, hC, hbound⟩
      let eb := max 1 b.polyExp
      refine ⟨C + 2, eb * E + eb, by omega, fun ρ L B hB hρ hL => ?_⟩
      have hb_le : b.evalLen ρ L ≤ B ^ eb :=
        Nat.le_trans (numTerm_evalLen_poly_bound b ρ L B hB hρ hL)
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hB' : 2 ≤ B ^ eb :=
        Nat.le_trans hB (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hρ' : ∀ k < b.evalLen ρ L, ∀ y, updateEnv ρ x k y ≤ B ^ eb := fun k hk y => by
        by_cases hyx : y = x
        · subst hyx; simp only [updateEnv_same]; omega
        · simp only [updateEnv_ne _ _ hyx]
          exact Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hL' : ∀ X, L X ≤ B ^ eb := fun X =>
        Nat.le_trans (hL X) (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hsum : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
          translateS0 (updateEnv ρ x k) L ψ) ≤ b.evalLen ρ L * (C * (B ^ eb) ^ E) := by
        have hgen : ∀ (ks : List Nat), (∀ k ∈ ks, k < b.evalLen ρ L) →
            qListSize (ks.map fun k => translateS0 (updateEnv ρ x k) L ψ) ≤
              ks.length * (C * (B ^ eb) ^ E) := by
          intro ks; induction ks with
          | nil => intro _; simp [qListSize]
          | cons k rest ihr =>
              intro hmem
              simp only [List.map_cons, qListSize, List.length_cons]
              have hk := hbound (updateEnv ρ x k) L (B ^ eb) hB'
                (hρ' k (hmem k List.mem_cons_self)) hL'
              have hr := ihr (fun j hj => hmem j (List.mem_cons_of_mem _ hj))
              rw [Nat.add_mul, Nat.one_mul]; omega
        simpa [List.length_range] using hgen (List.range (b.evalLen ρ L))
          (fun k hk => List.mem_range.mp hk)
      dsimp only [translateS0]
      rw [qSize_qConj, List.length_map, List.length_range]
      have hpow : (B ^ eb) ^ E = B ^ (eb * E) := (Nat.pow_mul B eb E).symm
      rw [hpow] at hsum
      have hm1 : b.evalLen ρ L * (C * B ^ (eb * E)) ≤ B ^ eb * (C * B ^ (eb * E)) :=
        Nat.mul_le_mul_right _ hb_le
      have hp : 1 ≤ B ^ (eb * E + eb) := Nat.pow_pos (by omega)
      have hb_le' : b.evalLen ρ L ≤ B ^ (eb * E + eb) :=
        Nat.le_trans hb_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
      have hprod : B ^ eb * (C * B ^ (eb * E)) = C * B ^ (eb * E + eb) := by
        rw [Nat.pow_add]; ac_rfl
      rw [hprod] at hm1
      rw [Nat.add_mul]; omega
  | bEx x b ψ ih =>
      rcases ih with ⟨C, E, hC, hbound⟩
      let eb := max 1 b.polyExp
      refine ⟨C + 2, eb * E + eb, by omega, fun ρ L B hB hρ hL => ?_⟩
      have hb_le : b.evalLen ρ L ≤ B ^ eb :=
        Nat.le_trans (numTerm_evalLen_poly_bound b ρ L B hB hρ hL)
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hB' : 2 ≤ B ^ eb :=
        Nat.le_trans hB (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hρ' : ∀ k < b.evalLen ρ L, ∀ y, updateEnv ρ x k y ≤ B ^ eb := fun k hk y => by
        by_cases hyx : y = x
        · subst hyx; simp only [updateEnv_same]; omega
        · simp only [updateEnv_ne _ _ hyx]
          exact Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hL' : ∀ X, L X ≤ B ^ eb := fun X =>
        Nat.le_trans (hL X) (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hsum : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
          translateS0 (updateEnv ρ x k) L ψ) ≤ b.evalLen ρ L * (C * (B ^ eb) ^ E) := by
        have hgen : ∀ (ks : List Nat), (∀ k ∈ ks, k < b.evalLen ρ L) →
            qListSize (ks.map fun k => translateS0 (updateEnv ρ x k) L ψ) ≤
              ks.length * (C * (B ^ eb) ^ E) := by
          intro ks; induction ks with
          | nil => intro _; simp [qListSize]
          | cons k rest ihr =>
              intro hmem
              simp only [List.map_cons, qListSize, List.length_cons]
              have hk := hbound (updateEnv ρ x k) L (B ^ eb) hB'
                (hρ' k (hmem k List.mem_cons_self)) hL'
              have hr := ihr (fun j hj => hmem j (List.mem_cons_of_mem _ hj))
              rw [Nat.add_mul, Nat.one_mul]; omega
        simpa [List.length_range] using hgen (List.range (b.evalLen ρ L))
          (fun k hk => List.mem_range.mp hk)
      dsimp only [translateS0]
      rw [qSize_qDisj, List.length_map, List.length_range]
      have hpow : (B ^ eb) ^ E = B ^ (eb * E) := (Nat.pow_mul B eb E).symm
      rw [hpow] at hsum
      have hm1 : b.evalLen ρ L * (C * B ^ (eb * E)) ≤ B ^ eb * (C * B ^ (eb * E)) :=
        Nat.mul_le_mul_right _ hb_le
      have hp : 1 ≤ B ^ (eb * E + eb) := Nat.pow_pos (by omega)
      have hb_le' : b.evalLen ρ L ≤ B ^ (eb * E + eb) :=
        Nat.le_trans hb_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
      have hprod : B ^ eb * (C * B ^ (eb * E)) = C * B ^ (eb * E + eb) := by
        rw [Nat.pow_add]; ac_rfl
      rw [hprod] at hm1
      rw [Nat.add_mul]; omega

/-- Polynomial size bound for `translateSOForm` (`qSize_translateSOForm_le`). -/
theorem qSize_translateSOForm_le (φ : SOFormula) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ L : Nat → Nat) (B : Nat),
      2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, L X ≤ B) →
      qSize (translateSOForm ρ L φ) ≤ C * B ^ E := by
  induction φ with
  | s0 φ₀ => exact qSize_translateS0_poly φ₀
  | neg ψ ih =>
      rcases ih with ⟨C, E, hC, hbound⟩
      refine ⟨C + 1, E, by omega, fun ρ L B hB hρ hL => ?_⟩
      have hb := hbound ρ L B hB hρ hL
      have hp : 1 ≤ B ^ E := Nat.pow_pos (by omega)
      dsimp only [translateSOForm, qSize]; rw [Nat.add_mul, Nat.one_mul]; omega
  | and ψ₁ ψ₂ ih1 ih2 | or ψ₁ ψ₂ ih1 ih2 | imp ψ₁ ψ₂ ih1 ih2 =>
      rcases ih1 with ⟨C₁, E₁, _, hb1⟩
      rcases ih2 with ⟨C₂, E₂, _, hb2⟩
      refine ⟨C₁ + C₂ + 1, max E₁ E₂, by omega, fun ρ L B hB hρ hL => ?_⟩
      have h1 := Nat.le_trans (hb1 ρ L B hB hρ hL)
        (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left E₁ E₂)))
      have h2 := Nat.le_trans (hb2 ρ L B hB hρ hL)
        (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right E₁ E₂)))
      have hp : 1 ≤ B ^ max E₁ E₂ := Nat.pow_pos (by omega)
      dsimp only [translateSOForm, qSize]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | bAll x b ψ ih =>
      rcases ih with ⟨C, E, hC, hbound⟩
      let eb := max 1 b.polyExp
      refine ⟨C + 2, eb * E + eb, by omega, fun ρ L B hB hρ hL => ?_⟩
      have hb_le : b.evalLen ρ L ≤ B ^ eb :=
        Nat.le_trans (numTerm_evalLen_poly_bound b ρ L B hB hρ hL)
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hB' : 2 ≤ B ^ eb := Nat.le_trans hB (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hρ' : ∀ k < b.evalLen ρ L, ∀ y, updateEnv ρ x k y ≤ B ^ eb := fun k hk y => by
        by_cases hyx : y = x
        · subst hyx; simp only [updateEnv_same]; omega
        · simp only [updateEnv_ne _ _ hyx]
          exact Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hL' : ∀ X, L X ≤ B ^ eb := fun X =>
        Nat.le_trans (hL X) (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hsum : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
          translateSOForm (updateEnv ρ x k) L ψ) ≤ b.evalLen ρ L * (C * (B ^ eb) ^ E) := by
        have hgen : ∀ (ks : List Nat), (∀ k ∈ ks, k < b.evalLen ρ L) →
            qListSize (ks.map fun k => translateSOForm (updateEnv ρ x k) L ψ) ≤
              ks.length * (C * (B ^ eb) ^ E) := by
          intro ks; induction ks with
          | nil => intro _; simp [qListSize]
          | cons k rest ihr =>
              intro hmem
              simp only [List.map_cons, qListSize, List.length_cons]
              have hk := hbound (updateEnv ρ x k) L (B ^ eb) hB'
                (hρ' k (hmem k List.mem_cons_self)) hL'
              have hr := ihr (fun j hj => hmem j (List.mem_cons_of_mem _ hj))
              rw [Nat.add_mul, Nat.one_mul]; omega
        simpa [List.length_range] using hgen (List.range (b.evalLen ρ L))
          (fun k hk => List.mem_range.mp hk)
      dsimp only [translateSOForm]
      rw [qSize_qConj, List.length_map, List.length_range]
      have hpow : (B ^ eb) ^ E = B ^ (eb * E) := (Nat.pow_mul B eb E).symm
      rw [hpow] at hsum
      have hm1 : b.evalLen ρ L * (C * B ^ (eb * E)) ≤ B ^ eb * (C * B ^ (eb * E)) :=
        Nat.mul_le_mul_right _ hb_le
      have hp : 1 ≤ B ^ (eb * E + eb) := Nat.pow_pos (by omega)
      have hb_le' : b.evalLen ρ L ≤ B ^ (eb * E + eb) :=
        Nat.le_trans hb_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
      have hprod : B ^ eb * (C * B ^ (eb * E)) = C * B ^ (eb * E + eb) := by
        rw [Nat.pow_add]; ac_rfl
      rw [hprod] at hm1
      rw [Nat.add_mul]; omega
  | bEx x b ψ ih =>
      rcases ih with ⟨C, E, hC, hbound⟩
      let eb := max 1 b.polyExp
      refine ⟨C + 2, eb * E + eb, by omega, fun ρ L B hB hρ hL => ?_⟩
      have hb_le : b.evalLen ρ L ≤ B ^ eb :=
        Nat.le_trans (numTerm_evalLen_poly_bound b ρ L B hB hρ hL)
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hB' : 2 ≤ B ^ eb := Nat.le_trans hB (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hρ' : ∀ k < b.evalLen ρ L, ∀ y, updateEnv ρ x k y ≤ B ^ eb := fun k hk y => by
        by_cases hyx : y = x
        · subst hyx; simp only [updateEnv_same]; omega
        · simp only [updateEnv_ne _ _ hyx]
          exact Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hL' : ∀ X, L X ≤ B ^ eb := fun X =>
        Nat.le_trans (hL X) (Nat.le_self_pow (by omega : eb ≠ 0) B)
      have hsum : qListSize ((List.range (b.evalLen ρ L)).map fun k =>
          translateSOForm (updateEnv ρ x k) L ψ) ≤ b.evalLen ρ L * (C * (B ^ eb) ^ E) := by
        have hgen : ∀ (ks : List Nat), (∀ k ∈ ks, k < b.evalLen ρ L) →
            qListSize (ks.map fun k => translateSOForm (updateEnv ρ x k) L ψ) ≤
              ks.length * (C * (B ^ eb) ^ E) := by
          intro ks; induction ks with
          | nil => intro _; simp [qListSize]
          | cons k rest ihr =>
              intro hmem
              simp only [List.map_cons, qListSize, List.length_cons]
              have hk := hbound (updateEnv ρ x k) L (B ^ eb) hB'
                (hρ' k (hmem k List.mem_cons_self)) hL'
              have hr := ihr (fun j hj => hmem j (List.mem_cons_of_mem _ hj))
              rw [Nat.add_mul, Nat.one_mul]; omega
        simpa [List.length_range] using hgen (List.range (b.evalLen ρ L))
          (fun k hk => List.mem_range.mp hk)
      dsimp only [translateSOForm]
      rw [qSize_qDisj, List.length_map, List.length_range]
      have hpow : (B ^ eb) ^ E = B ^ (eb * E) := (Nat.pow_mul B eb E).symm
      rw [hpow] at hsum
      have hm1 : b.evalLen ρ L * (C * B ^ (eb * E)) ≤ B ^ eb * (C * B ^ (eb * E)) :=
        Nat.mul_le_mul_right _ hb_le
      have hp : 1 ≤ B ^ (eb * E + eb) := Nat.pow_pos (by omega)
      have hb_le' : b.evalLen ρ L ≤ B ^ (eb * E + eb) :=
        Nat.le_trans hb_le (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
      have hprod : B ^ eb * (C * B ^ (eb * E)) = C * B ^ (eb * E + eb) := by
        rw [Nat.pow_add]; ac_rfl
      rw [hprod] at hm1
      rw [Nat.add_mul]; omega
  | exStr X t ψ ih =>
      rcases ih with ⟨C, E, hC, hbound⟩
      let et := max 1 t.polyExp
      refine ⟨C + 1, max (et * E) et, by omega, fun ρ L B hB hρ hL => ?_⟩
      have ht_le : t.evalLen ρ L ≤ B ^ et :=
        Nat.le_trans (numTerm_evalLen_poly_bound t ρ L B hB hρ hL)
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hB' : 2 ≤ B ^ et := Nat.le_trans hB (Nat.le_self_pow (by omega : et ≠ 0) B)
      have hρ' : ∀ y, ρ y ≤ B ^ et := fun y =>
        Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : et ≠ 0) B)
      have hL' : ∀ U, updateEnv L X (t.evalLen ρ L) U ≤ B ^ et := fun U => by
        by_cases hUX : U = X
        · subst hUX; simp only [updateEnv_same]; exact ht_le
        · simp only [updateEnv_ne _ _ hUX]
          exact Nat.le_trans (hL U) (Nat.le_self_pow (by omega : et ≠ 0) B)
      have hbody := hbound ρ (updateEnv L X (t.evalLen ρ L)) (B ^ et) hB' hρ' hL'
      rw [← Nat.pow_mul] at hbody
      dsimp only [translateSOForm]
      rw [qSize_exBlockQ]
      have h1 := Nat.le_trans hbody
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_max_left (et * E) et)))
      have h2 := Nat.le_trans ht_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_right (et * E) et))
      rw [Nat.add_mul, Nat.one_mul]; omega
  | allStr X t ψ ih =>
      rcases ih with ⟨C, E, hC, hbound⟩
      let et := max 1 t.polyExp
      refine ⟨C + 1, max (et * E) et, by omega, fun ρ L B hB hρ hL => ?_⟩
      have ht_le : t.evalLen ρ L ≤ B ^ et :=
        Nat.le_trans (numTerm_evalLen_poly_bound t ρ L B hB hρ hL)
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
      have hB' : 2 ≤ B ^ et := Nat.le_trans hB (Nat.le_self_pow (by omega : et ≠ 0) B)
      have hρ' : ∀ y, ρ y ≤ B ^ et := fun y =>
        Nat.le_trans (hρ y) (Nat.le_self_pow (by omega : et ≠ 0) B)
      have hL' : ∀ U, updateEnv L X (t.evalLen ρ L) U ≤ B ^ et := fun U => by
        by_cases hUX : U = X
        · subst hUX; simp only [updateEnv_same]; exact ht_le
        · simp only [updateEnv_ne _ _ hUX]
          exact Nat.le_trans (hL U) (Nat.le_self_pow (by omega : et ≠ 0) B)
      have hbody := hbound ρ (updateEnv L X (t.evalLen ρ L)) (B ^ et) hB' hρ' hL'
      rw [← Nat.pow_mul] at hbody
      dsimp only [translateSOForm]
      rw [qSize_allBlockQ]
      have h1 := Nat.le_trans hbody
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (Nat.le_max_left (et * E) et)))
      have h2 := Nat.le_trans ht_le (Nat.pow_le_pow_right (by omega) (Nat.le_max_right (et * E) et))
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Polynomial size bound for a translated sequent `seqSize (Γ.map _) (Δ.map _)`. -/
theorem seqSize_translateSOForm_poly (Γ Δ : List SOFormula) :
    ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ L : Nat → Nat) (B : Nat),
      2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, L X ≤ B) →
      seqSize (Γ.map (translateSOForm ρ L)) (Δ.map (translateSOForm ρ L)) ≤ C * B ^ E := by
  have hlist : ∀ fs : List SOFormula, ∃ C E : Nat, 1 ≤ C ∧ ∀ (ρ L : Nat → Nat) (B : Nat),
      2 ≤ B → (∀ y, ρ y ≤ B) → (∀ X, L X ≤ B) →
      qListSize (fs.map (translateSOForm ρ L)) ≤ C * B ^ E := by
    intro fs
    induction fs with
    | nil => exact ⟨1, 0, Nat.le_refl 1, fun _ _ _ _ _ _ => by simp [qListSize]⟩
    | cons φ rest ih =>
        obtain ⟨C₁, E₁, _, h1⟩ := qSize_translateSOForm_le φ
        obtain ⟨C₂, E₂, _, h2⟩ := ih
        refine ⟨C₁ + C₂, max E₁ E₂, by omega, fun ρ L B hB hρ hL => ?_⟩
        simp only [List.map_cons, qListSize]
        have a1 := Nat.le_trans (h1 ρ L B hB hρ hL)
          (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left E₁ E₂)))
        have a2 := Nat.le_trans (h2 ρ L B hB hρ hL)
          (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right E₁ E₂)))
        rw [Nat.add_mul]; omega
  obtain ⟨C₁, E₁, _, h1⟩ := hlist Γ
  obtain ⟨C₂, E₂, _, h2⟩ := hlist Δ
  refine ⟨C₁ + C₂ + 1, max E₁ E₂, by omega, fun ρ L B hB hρ hL => ?_⟩
  dsimp only [seqSize]
  have a1 := Nat.le_trans (h1 ρ L B hB hρ hL)
    (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_right (by omega) (Nat.le_max_left E₁ E₂)))
  have a2 := Nat.le_trans (h2 ρ L B hB hρ hL)
    (Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_right (by omega) (Nat.le_max_right E₁ E₂)))
  have hp : 1 ≤ B ^ max E₁ E₂ := Nat.pow_pos (by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

/-- If string variable `Z` does not occur free in `φ`, then no bit variable `strBitVar Z k`
occurs free in `translateSOForm ρ L φ`. -/
theorem usesVarQ_translateS0_false (Z k : Nat) :
    ∀ (φ : SigmaB0Form) (ρ L : Nat → Nat),
      φ.hasStrVar Z = false → usesVarQ (strBitVar Z k) (translateS0 ρ L φ) = false
  | .eq _ _, _, _, _ | .le _ _, _, _, _ | .lt _ _, _, _, _ | .const _, _, _, _ => by
      dsimp only [translateS0]; exact usesVarQ_qBool _ _
  | .mem t X, ρ, L, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [translateS0]
      split
      · simp only [usesVarQ, decide_eq_false_iff_not]
        intro heq; exact h.2 (strBitVar_inj heq).1
      · rfl
  | .neg φ, ρ, L, h => usesVarQ_translateS0_false Z k φ ρ L h
  | .and φ ψ, ρ, L, h | .or φ ψ, ρ, L, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [translateS0, usesVarQ, usesVarQ_translateS0_false Z k φ ρ L h.1,
        usesVarQ_translateS0_false Z k ψ ρ L h.2, Bool.or_self]
  | .bAll x b φ, ρ, L, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateS0]
      generalize List.range (b.evalLen ρ L) = ks
      induction ks with
      | nil => rfl
      | cons j rest ih =>
          simp only [List.map_cons, qConj, usesVarQ,
            usesVarQ_translateS0_false Z k φ (updateEnv ρ x j) L h.2, ih, Bool.or_self]
  | .bEx x b φ, ρ, L, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateS0]
      generalize List.range (b.evalLen ρ L) = ks
      induction ks with
      | nil => rfl
      | cons j rest ih =>
          simp only [List.map_cons, qDisj, usesVarQ,
            usesVarQ_translateS0_false Z k φ (updateEnv ρ x j) L h.2, ih, Bool.or_self]

/-- If `φ.hasFreeStrVar Z = false`, then `strBitVar Z k` is unused in `translateSOForm ρ L φ`. -/
theorem usesVarQ_translateSOForm_false (Z k : Nat) :
    ∀ (φ : SOFormula) (ρ L : Nat → Nat),
      φ.hasFreeStrVar Z = false → usesVarQ (strBitVar Z k) (translateSOForm ρ L φ) = false
  | .s0 φ, ρ, L, h => usesVarQ_translateS0_false Z k φ ρ L h
  | .neg φ, ρ, L, h => usesVarQ_translateSOForm_false Z k φ ρ L h
  | .and φ ψ, ρ, L, h | .or φ ψ, ρ, L, h | .imp φ ψ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      simp only [translateSOForm, usesVarQ, usesVarQ_translateSOForm_false Z k φ ρ L h.1,
        usesVarQ_translateSOForm_false Z k ψ ρ L h.2, Bool.or_self]
  | .bAll x b φ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      generalize List.range (b.evalLen ρ L) = ks
      induction ks with
      | nil => rfl
      | cons j rest ih =>
          simp only [List.map_cons, qConj, usesVarQ,
            usesVarQ_translateSOForm_false Z k φ (updateEnv ρ x j) L h.2, ih, Bool.or_self]
  | .bEx x b φ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      generalize List.range (b.evalLen ρ L) = ks
      induction ks with
      | nil => rfl
      | cons j rest ih =>
          simp only [List.map_cons, qDisj, usesVarQ,
            usesVarQ_translateSOForm_false Z k φ (updateEnv ρ x j) L h.2, ih, Bool.or_self]
  | .exStr X t φ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [usesVarQ_exBlockQ]
      by_cases hXZ : X = Z
      · subst hXZ
        by_cases hlt : k < t.evalLen ρ L
        · have hex : ∃ j, j < t.evalLen ρ L ∧ strBitVar X k = strBitVar X j := ⟨k, hlt, rfl⟩
          simp [hex]
        · split
          · rfl
          · exact usesVarQ_translateSOForm_false_ge X k (t.evalLen ρ L) φ ρ _
              (by simp [updateEnv, hlt])
      · simp only [hXZ, ↓reduceIte] at h
        split
        · rfl
        · exact usesVarQ_translateSOForm_false Z k φ ρ _ h.2
  | .allStr X t φ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [usesVarQ_allBlockQ]
      by_cases hXZ : X = Z
      · subst hXZ
        by_cases hlt : k < t.evalLen ρ L
        · have hex : ∃ j, j < t.evalLen ρ L ∧ strBitVar X k = strBitVar X j := ⟨k, hlt, rfl⟩
          simp [hex]
        · split
          · rfl
          · exact usesVarQ_translateSOForm_false_ge X k (t.evalLen ρ L) φ ρ _
              (by simp [updateEnv, hlt])
      · simp only [hXZ, ↓reduceIte] at h
        split
        · rfl
        · exact usesVarQ_translateSOForm_false Z k φ ρ _ h.2
where
  usesVarQ_translateSOForm_false_ge (X k m : Nat) :
      ∀ (φ : SOFormula) (ρ L : Nat → Nat),
        ¬ k < L X → usesVarQ (strBitVar X k) (translateSOForm ρ L φ) = false
    | .s0 φ, ρ, L, hge => by
        change usesVarQ (strBitVar X k) (translateS0 ρ L φ) = false
        induction φ generalizing ρ with
        | eq _ _ | le _ _ | lt _ _ | const _ => exact usesVarQ_qBool _ _
        | mem t U =>
            dsimp only [translateS0]
            split
            · next hlt =>
                simp only [usesVarQ, decide_eq_false_iff_not]
                intro heq
                have ⟨hXU, hkt⟩ := strBitVar_inj heq
                subst hXU; rw [hkt] at hlt; exact hge hlt
            · rfl
        | neg _ ih => exact ih ρ
        | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
            simp only [translateS0, usesVarQ, ih1 ρ, ih2 ρ, Bool.or_self]
        | bAll x b ψ ih =>
            dsimp only [translateS0]
            generalize List.range (b.evalLen ρ L) = ks
            induction ks with
            | nil => rfl
            | cons j rest ihr => simp only [List.map_cons, qConj, usesVarQ, ih _, ihr, Bool.or_self]
        | bEx x b ψ ih =>
            dsimp only [translateS0]
            generalize List.range (b.evalLen ρ L) = ks
            induction ks with
            | nil => rfl
            | cons j rest ihr => simp only [List.map_cons, qDisj, usesVarQ, ih _, ihr, Bool.or_self]
    | .neg φ, ρ, L, hge => usesVarQ_translateSOForm_false_ge X k m φ ρ L hge
    | .and φ ψ, ρ, L, hge | .or φ ψ, ρ, L, hge | .imp φ ψ, ρ, L, hge => by
        simp only [translateSOForm, usesVarQ, usesVarQ_translateSOForm_false_ge X k m φ ρ L hge,
          usesVarQ_translateSOForm_false_ge X k m ψ ρ L hge, Bool.or_self]
    | .bAll x b φ, ρ, L, hge => by
        dsimp only [translateSOForm]
        generalize List.range (b.evalLen ρ L) = ks
        induction ks with
        | nil => rfl
        | cons j rest ih =>
            simp only [List.map_cons, qConj, usesVarQ,
              usesVarQ_translateSOForm_false_ge X k m φ (updateEnv ρ x j) L hge, ih, Bool.or_self]
    | .bEx x b φ, ρ, L, hge => by
        dsimp only [translateSOForm]
        generalize List.range (b.evalLen ρ L) = ks
        induction ks with
        | nil => rfl
        | cons j rest ih =>
            simp only [List.map_cons, qDisj, usesVarQ,
              usesVarQ_translateSOForm_false_ge X k m φ (updateEnv ρ x j) L hge, ih, Bool.or_self]
    | .exStr U t φ, ρ, L, hge => by
        dsimp only [translateSOForm]
        rw [usesVarQ_exBlockQ]
        by_cases hUX : U = X
        · subst hUX
          by_cases hlt : k < t.evalLen ρ L
          · have hex : ∃ j, j < t.evalLen ρ L ∧ strBitVar U k = strBitVar U j := ⟨k, hlt, rfl⟩
            simp [hex]
          · split
            · rfl
            · exact usesVarQ_translateSOForm_false_ge U k m φ ρ _ (by simp [updateEnv, hlt])
        · split
          · rfl
          · exact usesVarQ_translateSOForm_false_ge X k m φ ρ _ (by simp [updateEnv, Ne.symm hUX, hge])
    | .allStr U t φ, ρ, L, hge => by
        dsimp only [translateSOForm]
        rw [usesVarQ_allBlockQ]
        by_cases hUX : U = X
        · subst hUX
          by_cases hlt : k < t.evalLen ρ L
          · have hex : ∃ j, j < t.evalLen ρ L ∧ strBitVar U k = strBitVar U j := ⟨k, hlt, rfl⟩
            simp [hex]
          · split
            · rfl
            · exact usesVarQ_translateSOForm_false_ge U k m φ ρ _ (by simp [updateEnv, hlt])
        · split
          · rfl
          · exact usesVarQ_translateSOForm_false_ge X k m φ ρ _ (by simp [updateEnv, Ne.symm hUX, hge])

/-- Also expose the length-overflow unusedness lemma: `k ≥ L X` implies `strBitVar X k` is never
used in `translateSOForm ρ L φ`. -/
theorem usesVarQ_translateSOForm_ge_len (X k : Nat) (φ : SOFormula) (ρ L : Nat → Nat)
    (hge : ¬ k < L X) :
    usesVarQ (strBitVar X k) (translateSOForm ρ L φ) = false :=
  usesVarQ_translateSOForm_false.usesVarQ_translateSOForm_false_ge X k 0 φ ρ L hge

/-- Simultaneous substitution map replacing `strBitVar X j` by `B j` for `0 ≤ j < m`. -/
def substBlockMap (X : Nat) : Nat → (Nat → QForm) → Nat → QForm
  | 0, _, q => .fvar q
  | m + 1, B, q => if q = strBitVar X m then B m else substBlockMap X m B q

/-- `substBlockMap` is locally closed whenever all `B j` (`j < m`) are locally closed. -/
theorem lcQ_substBlockMap (X : Nat) :
    ∀ (m : Nat) (B : Nat → QForm), (∀ j < m, lcQ 0 (B j) = true) →
      ∀ q, lcQ 0 (substBlockMap X m B q) = true
  | 0, _, _, _ => rfl
  | m + 1, B, hB, q => by
      dsimp only [substBlockMap]
      split
      · exact hB m (Nat.lt_succ_self m)
      · exact lcQ_substBlockMap X m B (fun j hj => hB j (Nat.lt_succ_of_lt hj)) q

/-- Value of `substBlockMap X m B` at `strBitVar X j` (`j < m`). -/
theorem substBlockMap_same (X : Nat) :
    ∀ (m : Nat) (B : Nat → QForm) (j : Nat), j < m →
      substBlockMap X m B (strBitVar X j) = B j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, B, j, hj => by
      dsimp only [substBlockMap]
      by_cases hjm : j = m
      · subst hjm; simp
      · have hne : strBitVar X j ≠ strBitVar X m := fun heq => hjm (strBitVar_inj heq).2
        simp only [hne, ↓reduceIte]
        exact substBlockMap_same X m B j (by omega)

/-- Value of `substBlockMap X m B` outside `{strBitVar X j | j < m}`. -/
theorem substBlockMap_other (X : Nat) :
    ∀ (m : Nat) (B : Nat → QForm) (q : Nat),
      (∀ j < m, q ≠ strBitVar X j) → substBlockMap X m B q = .fvar q
  | 0, _, _, _ => rfl
  | m + 1, B, q, hq => by
      dsimp only [substBlockMap]
      have hm := hq m (Nat.lt_succ_self m)
      simp only [hm, ↓reduceIte]
      exact substBlockMap_other X m B q (fun j hj => hq j (Nat.lt_succ_of_lt hj))

/-- `substFVar` agrees on any `φ` whenever two substitutions agree on every variable used by `φ`. -/
theorem substFVar_congr {σ₁ σ₂ : Nat → QForm} :
    ∀ (φ : QForm), (∀ q, usesVarQ q φ = true → σ₁ q = σ₂ q) →
      substFVar σ₁ φ = substFVar σ₂ φ
  | .bot, _ | .top, _ | .bvar _, _ => rfl
  | .fvar q, h => h q (by simp [usesVarQ])
  | .neg φ, h => congrArg QForm.neg (substFVar_congr φ h)
  | .and φ ψ, h => congrArg₂ QForm.and
      (substFVar_congr φ fun q hq => h q (by simp [usesVarQ, hq]))
      (substFVar_congr ψ fun q hq => h q (by simp [usesVarQ, hq]))
  | .or φ ψ, h => congrArg₂ QForm.or
      (substFVar_congr φ fun q hq => h q (by simp [usesVarQ, hq]))
      (substFVar_congr ψ fun q hq => h q (by simp [usesVarQ, hq]))
  | .imp φ ψ, h => congrArg₂ QForm.imp
      (substFVar_congr φ fun q hq => h q (by simp [usesVarQ, hq]))
      (substFVar_congr ψ fun q hq => h q (by simp [usesVarQ, hq]))
  | .ex φ, h => congrArg QForm.ex (substFVar_congr φ h)
  | .all φ, h => congrArg QForm.all (substFVar_congr φ h)

/-- Identity substitution `substFVar QForm.fvar φ = φ`. -/
@[simp] theorem substFVar_id : ∀ φ : QForm, substFVar QForm.fvar φ = φ
  | .bot | .top | .fvar _ | .bvar _ => rfl
  | .neg φ => congrArg QForm.neg (substFVar_id φ)
  | .and φ ψ => congrArg₂ QForm.and (substFVar_id φ) (substFVar_id ψ)
  | .or φ ψ => congrArg₂ QForm.or (substFVar_id φ) (substFVar_id ψ)
  | .imp φ ψ => congrArg₂ QForm.imp (substFVar_id φ) (substFVar_id ψ)
  | .ex φ => congrArg QForm.ex (substFVar_id φ)
  | .all φ => congrArg QForm.all (substFVar_id φ)

/-- `substFVar` distributes over `qConj`. -/
theorem substFVar_qConj (σ : Nat → QForm) :
    ∀ fs : List QForm, substFVar σ (qConj fs) = qConj (fs.map (substFVar σ))
  | [] => rfl
  | f :: fs => by simp only [qConj, substFVar, List.map_cons, substFVar_qConj σ fs]

/-- `substFVar` distributes over `qDisj`. -/
theorem substFVar_qDisj (σ : Nat → QForm) :
    ∀ fs : List QForm, substFVar σ (qDisj fs) = qDisj (fs.map (substFVar σ))
  | [] => rfl
  | f :: fs => by simp only [qDisj, substFVar, List.map_cons, substFVar_qDisj σ fs]

/-- `substFVar` commutes with `closeOne k v` when `σ v = .fvar v` and no other `σ u` uses `v`. -/
theorem substFVar_closeOne (σ : Nat → QForm) (v : Nat) :
    ∀ (k : Nat) (φ : QForm),
      (∀ u, u ≠ v → usesVarQ u φ = true → usesVarQ v (σ u) = false) →
      substFVar σ (closeOne k v φ) =
        closeOne k v (substFVar (fun u => if u = v then .fvar v else σ u) φ)
  | _, .bot, _ | _, .top, _ | _, .bvar _, _ => rfl
  | k, .fvar u, h => by
      dsimp only [closeOne]
      by_cases huv : u = v
      · subst huv; simp [substFVar, closeOne]
      · simp only [huv, ↓reduceIte, substFVar]
        have hnv : usesVarQ v (σ u) = false := h u huv (by simp [usesVarQ])
        clear h huv
        generalize σ u = C at hnv ⊢
        induction C generalizing k with
        | bot | top | bvar _ => rfl
        | fvar w =>
            simp only [usesVarQ, decide_eq_false_iff_not] at hnv
            simp [closeOne, hnv]
        | neg _ ih => exact congrArg QForm.neg (ih k hnv)
        | and _ _ ih1 ih2 =>
            simp only [usesVarQ, Bool.or_eq_false_iff] at hnv
            exact congrArg₂ QForm.and (ih1 k hnv.1) (ih2 k hnv.2)
        | or _ _ ih1 ih2 =>
            simp only [usesVarQ, Bool.or_eq_false_iff] at hnv
            exact congrArg₂ QForm.or (ih1 k hnv.1) (ih2 k hnv.2)
        | imp _ _ ih1 ih2 =>
            simp only [usesVarQ, Bool.or_eq_false_iff] at hnv
            exact congrArg₂ QForm.imp (ih1 k hnv.1) (ih2 k hnv.2)
        | ex _ ih => exact congrArg QForm.ex (ih (k + 1) hnv)
        | all _ ih => exact congrArg QForm.all (ih (k + 1) hnv)
  | k, .neg φ, h => congrArg QForm.neg (substFVar_closeOne σ v k φ h)
  | k, .and φ ψ, h => congrArg₂ QForm.and
      (substFVar_closeOne σ v k φ fun u huv hu => h u huv (by simp [usesVarQ, hu]))
      (substFVar_closeOne σ v k ψ fun u huv hu => h u huv (by simp [usesVarQ, hu]))
  | k, .or φ ψ, h => congrArg₂ QForm.or
      (substFVar_closeOne σ v k φ fun u huv hu => h u huv (by simp [usesVarQ, hu]))
      (substFVar_closeOne σ v k ψ fun u huv hu => h u huv (by simp [usesVarQ, hu]))
  | k, .imp φ ψ, h => congrArg₂ QForm.imp
      (substFVar_closeOne σ v k φ fun u huv hu => h u huv (by simp [usesVarQ, hu]))
      (substFVar_closeOne σ v k ψ fun u huv hu => h u huv (by simp [usesVarQ, hu]))
  | k, .ex φ, h => congrArg QForm.ex (substFVar_closeOne σ v (k + 1) φ h)
  | k, .all φ, h => congrArg QForm.all (substFVar_closeOne σ v (k + 1) φ h)

/-- `substFVar` commutes with `exBlockQ X m` when `σ` avoids all `strBitVar X j` (`j < m`). -/
theorem substFVar_exBlockQ (X : Nat) :
    ∀ (m : Nat) (σ : Nat → QForm) (φ : QForm),
      (∀ u, (∀ j < m, u ≠ strBitVar X j) → usesVarQ u φ = true →
        ∀ j < m, usesVarQ (strBitVar X j) (σ u) = false) →
      substFVar σ (exBlockQ X m φ) =
        exBlockQ X m (substFVar (fun u => if ∃ j, j < m ∧ u = strBitVar X j then .fvar u else σ u) φ)
  | 0, σ, φ, _ => by
      dsimp only [exBlockQ]
      apply substFVar_congr; intro q _
      have h : ¬ ∃ j, j < 0 ∧ q = strBitVar X j := fun ⟨_, hj, _⟩ => Nat.not_lt_zero _ hj
      simp only [h, ↓reduceIte]
  | m + 1, σ, φ, h => by
      dsimp only [exBlockQ, substFVar]
      congr 1
      rw [substFVar_closeOne σ (strBitVar X m) 0 (exBlockQ X m φ) (fun u hum hu => by
        rw [usesVarQ_exBlockQ] at hu
        by_cases hex : ∃ j, j < m ∧ u = strBitVar X j
        · simp only [hex, ↓reduceIte] at hu; exact Bool.noConfusion hu
        · simp only [hex, ↓reduceIte] at hu
          exact h u (fun j hj hju => by
            by_cases hjm : j = m
            · subst hjm; exact hum hju
            · exact hex ⟨j, by omega, hju⟩) hu m (Nat.lt_succ_self m))]
      congr 1
      rw [substFVar_exBlockQ X m (fun u => if u = strBitVar X m then .fvar (strBitVar X m) else σ u) φ
        (fun u hu huse j hj => by
          by_cases hum : u = strBitVar X m
          · subst hum; simp only [↓reduceIte, usesVarQ, decide_eq_false_iff_not]
            intro heq; exact Nat.ne_of_lt hj (strBitVar_inj heq).2.symm
          · simp only [hum, ↓reduceIte]
            exact h u (fun j' hj' hju' => by
              by_cases hjm : j' = m
              · subst hjm; exact hum hju'
              · exact hu j' (by omega) hju') huse j (Nat.lt_succ_of_lt hj))]
      congr 1
      apply substFVar_congr; intro q _
      by_cases hqm : q = strBitVar X m
      · subst hqm
        have h1 : ∃ j, j < m + 1 ∧ strBitVar X m = strBitVar X j := ⟨m, Nat.lt_succ_self m, rfl⟩
        have h2 : ¬ ∃ j, j < m ∧ strBitVar X m = strBitVar X j :=
          fun ⟨j, hj, heq⟩ => Nat.ne_of_lt hj (strBitVar_inj heq).2.symm
        simp only [h1, h2, ↓reduceIte]
      · by_cases hlt : ∃ j, j < m ∧ q = strBitVar X j
        · rcases hlt with ⟨j, hj, hqj⟩
          have h1 : ∃ j, j < m + 1 ∧ q = strBitVar X j := ⟨j, Nat.lt_succ_of_lt hj, hqj⟩
          have h2 : ∃ j, j < m ∧ q = strBitVar X j := ⟨j, hj, hqj⟩
          simp only [h1, h2, ↓reduceIte]
        · have h1 : ¬ ∃ j, j < m + 1 ∧ q = strBitVar X j := by
            rintro ⟨j, hj, hqj⟩
            by_cases hjm : j = m
            · subst hjm; exact hqm hqj
            · exact hlt ⟨j, by omega, hqj⟩
          simp only [hqm, hlt, h1, ↓reduceIte]

/-- `substFVar` commutes with `allBlockQ X m` when `σ` avoids all `strBitVar X j` (`j < m`). -/
theorem substFVar_allBlockQ (X : Nat) :
    ∀ (m : Nat) (σ : Nat → QForm) (φ : QForm),
      (∀ u, (∀ j < m, u ≠ strBitVar X j) → usesVarQ u φ = true →
        ∀ j < m, usesVarQ (strBitVar X j) (σ u) = false) →
      substFVar σ (allBlockQ X m φ) =
        allBlockQ X m (substFVar (fun u => if ∃ j, j < m ∧ u = strBitVar X j then .fvar u else σ u) φ)
  | 0, σ, φ, _ => by
      dsimp only [allBlockQ]
      apply substFVar_congr; intro q _
      have h : ¬ ∃ j, j < 0 ∧ q = strBitVar X j := fun ⟨_, hj, _⟩ => Nat.not_lt_zero _ hj
      simp only [h, ↓reduceIte]
  | m + 1, σ, φ, h => by
      dsimp only [allBlockQ, substFVar]
      congr 1
      rw [substFVar_closeOne σ (strBitVar X m) 0 (allBlockQ X m φ) (fun u hum hu => by
        rw [usesVarQ_allBlockQ] at hu
        by_cases hex : ∃ j, j < m ∧ u = strBitVar X j
        · simp only [hex, ↓reduceIte] at hu; exact Bool.noConfusion hu
        · simp only [hex, ↓reduceIte] at hu
          exact h u (fun j hj hju => by
            by_cases hjm : j = m
            · subst hjm; exact hum hju
            · exact hex ⟨j, by omega, hju⟩) hu m (Nat.lt_succ_self m))]
      congr 1
      rw [substFVar_allBlockQ X m (fun u => if u = strBitVar X m then .fvar (strBitVar X m) else σ u) φ
        (fun u hu huse j hj => by
          by_cases hum : u = strBitVar X m
          · subst hum; simp only [↓reduceIte, usesVarQ, decide_eq_false_iff_not]
            intro heq; exact Nat.ne_of_lt hj (strBitVar_inj heq).2.symm
          · simp only [hum, ↓reduceIte]
            exact h u (fun j' hj' hju' => by
              by_cases hjm : j' = m
              · subst hjm; exact hum hju'
              · exact hu j' (by omega) hju') huse j (Nat.lt_succ_of_lt hj))]
      congr 1
      apply substFVar_congr; intro q _
      by_cases hqm : q = strBitVar X m
      · subst hqm
        have h1 : ∃ j, j < m + 1 ∧ strBitVar X m = strBitVar X j := ⟨m, Nat.lt_succ_self m, rfl⟩
        have h2 : ¬ ∃ j, j < m ∧ strBitVar X m = strBitVar X j :=
          fun ⟨j, hj, heq⟩ => Nat.ne_of_lt hj (strBitVar_inj heq).2.symm
        simp only [h1, h2, ↓reduceIte]
      · by_cases hlt : ∃ j, j < m ∧ q = strBitVar X j
        · rcases hlt with ⟨j, hj, hqj⟩
          have h1 : ∃ j, j < m + 1 ∧ q = strBitVar X j := ⟨j, Nat.lt_succ_of_lt hj, hqj⟩
          have h2 : ∃ j, j < m ∧ q = strBitVar X j := ⟨j, hj, hqj⟩
          simp only [h1, h2, ↓reduceIte]
        · have h1 : ¬ ∃ j, j < m + 1 ∧ q = strBitVar X j := by
            rintro ⟨j, hj, hqj⟩
            by_cases hjm : j = m
            · subst hjm; exact hqm hqj
            · exact hlt ⟨j, by omega, hqj⟩
          simp only [hqm, hlt, h1, ↓reduceIte]

/-- Renaming a closed variable across `closeOne` produces identical `QForm`s when the new variable
does not occur free in `φ`. -/
theorem closeOne_rename_eq (v w : Nat) :
    ∀ (k : Nat) (φ : QForm), usesVarQ w φ = false →
      closeOne k w (substFVar (fun u => if u = v then .fvar w else .fvar u) φ) =
        closeOne k v φ
  | _, .bot, _ | _, .top, _ | _, .bvar _, _ => rfl
  | k, .fvar u, hw => by
      simp only [usesVarQ, decide_eq_false_iff_not] at hw
      dsimp only [substFVar]
      by_cases huv : u = v
      · subst huv; simp [closeOne]
      · simp [huv, hw, closeOne]
  | k, .neg φ, hw => congrArg QForm.neg (closeOne_rename_eq v w k φ hw)
  | k, .and φ ψ, hw => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at hw
      exact congrArg₂ QForm.and (closeOne_rename_eq v w k φ hw.1) (closeOne_rename_eq v w k ψ hw.2)
  | k, .or φ ψ, hw => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at hw
      exact congrArg₂ QForm.or (closeOne_rename_eq v w k φ hw.1) (closeOne_rename_eq v w k ψ hw.2)
  | k, .imp φ ψ, hw => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at hw
      exact congrArg₂ QForm.imp (closeOne_rename_eq v w k φ hw.1) (closeOne_rename_eq v w k ψ hw.2)
  | k, .ex φ, hw => congrArg QForm.ex (closeOne_rename_eq v w (k + 1) φ hw)
  | k, .all φ, hw => congrArg QForm.all (closeOne_rename_eq v w (k + 1) φ hw)

/-- Renaming a whole bound block `X ↦ Y` inside `exBlockQ` produces an identical `QForm` when `Y`
does not occur free in `φ`. -/
theorem exBlockQ_rename_eq (X Y : Nat) (hXY : X ≠ Y) :
    ∀ (m : Nat) (φ : QForm), (∀ j < m, usesVarQ (strBitVar Y j) φ = false) →
      exBlockQ Y m (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ) =
        exBlockQ X m φ
  | 0, φ, _ => by simp [exBlockQ, substBlockMap]
  | m + 1, φ, hY => by
      dsimp only [exBlockQ]
      congr 1
      have hsub_eq : substFVar (substBlockMap X (m + 1) fun j => .fvar (strBitVar Y j)) φ =
          substFVar (fun u => if u = strBitVar X m then .fvar (strBitVar Y m) else .fvar u)
            (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ) := by
        clear hY
        induction φ with
        | bot | top | bvar _ => rfl
        | fvar u =>
            dsimp only [substFVar, substBlockMap]
            by_cases hum : u = strBitVar X m
            · subst hum
              simp only [↓reduceIte]
              rw [substBlockMap_other X m _ (strBitVar X m)
                (fun j hj heq => Nat.ne_of_lt hj (strBitVar_inj heq).2.symm)]
              simp [substFVar]
            · simp only [hum, ↓reduceIte]
              by_cases hex : ∃ j, j < m ∧ u = strBitVar X j
              · rcases hex with ⟨j, hj, rfl⟩
                rw [substBlockMap_same X m _ j hj]
                dsimp only [substFVar]
                have hne : strBitVar Y j ≠ strBitVar X m := fun heq => hXY (strBitVar_inj heq).1.symm
                simp only [hne, ↓reduceIte]
              · rw [substBlockMap_other X m _ u (fun j hj h => hex ⟨j, hj, h⟩)]
                simp [substFVar, hum]
        | neg _ ih => exact congrArg QForm.neg ih
        | and _ _ ih1 ih2 => exact congrArg₂ QForm.and ih1 ih2
        | or _ _ ih1 ih2 => exact congrArg₂ QForm.or ih1 ih2
        | imp _ _ ih1 ih2 => exact congrArg₂ QForm.imp ih1 ih2
        | ex _ ih => exact congrArg QForm.ex ih
        | all _ ih => exact congrArg QForm.all ih
      rw [hsub_eq]
      have hcomm := substFVar_exBlockQ Y m
        (fun u => if u = strBitVar X m then .fvar (strBitVar Y m) else .fvar u)
        (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ)
        (fun u hu _ j hj => by
          by_cases hum : u = strBitVar X m
          · subst hum; simp only [↓reduceIte, usesVarQ, decide_eq_false_iff_not]
            intro heq; exact Nat.ne_of_lt hj (strBitVar_inj heq).2.symm
          · simp only [hum, ↓reduceIte, usesVarQ, decide_eq_false_iff_not]
            exact hu j hj)
      have heq_inner : substFVar (fun u => if ∃ j, j < m ∧ u = strBitVar Y j then .fvar u else
          if u = strBitVar X m then .fvar (strBitVar Y m) else .fvar u)
          (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ) =
          substFVar (fun u => if u = strBitVar X m then .fvar (strBitVar Y m) else .fvar u)
          (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ) := by
        apply substFVar_congr; intro q _
        by_cases h1 : ∃ j, j < m ∧ q = strBitVar Y j
        · rcases h1 with ⟨j, hj, rfl⟩
          have hne : strBitVar Y j ≠ strBitVar X m := fun heq => hXY (strBitVar_inj heq).1.symm
          simp [hne, show ∃ j', j' < m ∧ strBitVar Y j = strBitVar Y j' from ⟨j, hj, rfl⟩]
        · simp [h1]
      rw [← heq_inner, ← hcomm, exBlockQ_rename_eq X Y hXY m φ (fun j hj => hY j (Nat.lt_succ_of_lt hj))]
      apply closeOne_rename_eq (strBitVar X m) (strBitVar Y m) 0 (exBlockQ X m φ)
      rw [usesVarQ_exBlockQ]
      split
      · rfl
      · exact hY m (Nat.lt_succ_self m)

/-- Renaming a whole bound block `X ↦ Y` inside `allBlockQ` produces an identical `QForm` when `Y`
does not occur free in `φ`. -/
theorem allBlockQ_rename_eq (X Y : Nat) (hXY : X ≠ Y) :
    ∀ (m : Nat) (φ : QForm), (∀ j < m, usesVarQ (strBitVar Y j) φ = false) →
      allBlockQ Y m (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ) =
        allBlockQ X m φ
  | 0, φ, _ => by simp [allBlockQ, substBlockMap]
  | m + 1, φ, hY => by
      dsimp only [allBlockQ]
      congr 1
      have hsub_eq : substFVar (substBlockMap X (m + 1) fun j => .fvar (strBitVar Y j)) φ =
          substFVar (fun u => if u = strBitVar X m then .fvar (strBitVar Y m) else .fvar u)
            (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ) := by
        clear hY
        induction φ with
        | bot | top | bvar _ => rfl
        | fvar u =>
            dsimp only [substFVar, substBlockMap]
            by_cases hum : u = strBitVar X m
            · subst hum
              simp only [↓reduceIte]
              rw [substBlockMap_other X m _ (strBitVar X m)
                (fun j hj heq => Nat.ne_of_lt hj (strBitVar_inj heq).2.symm)]
              simp [substFVar]
            · simp only [hum, ↓reduceIte]
              by_cases hex : ∃ j, j < m ∧ u = strBitVar X j
              · rcases hex with ⟨j, hj, rfl⟩
                rw [substBlockMap_same X m _ j hj]
                dsimp only [substFVar]
                have hne : strBitVar Y j ≠ strBitVar X m := fun heq => hXY (strBitVar_inj heq).1.symm
                simp only [hne, ↓reduceIte]
              · rw [substBlockMap_other X m _ u (fun j hj h => hex ⟨j, hj, h⟩)]
                simp [substFVar, hum]
        | neg _ ih => exact congrArg QForm.neg ih
        | and _ _ ih1 ih2 => exact congrArg₂ QForm.and ih1 ih2
        | or _ _ ih1 ih2 => exact congrArg₂ QForm.or ih1 ih2
        | imp _ _ ih1 ih2 => exact congrArg₂ QForm.imp ih1 ih2
        | ex _ ih => exact congrArg QForm.ex ih
        | all _ ih => exact congrArg QForm.all ih
      rw [hsub_eq]
      have hcomm := substFVar_allBlockQ Y m
        (fun u => if u = strBitVar X m then .fvar (strBitVar Y m) else .fvar u)
        (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ)
        (fun u hu _ j hj => by
          by_cases hum : u = strBitVar X m
          · subst hum; simp only [↓reduceIte, usesVarQ, decide_eq_false_iff_not]
            intro heq; exact Nat.ne_of_lt hj (strBitVar_inj heq).2.symm
          · simp only [hum, ↓reduceIte, usesVarQ, decide_eq_false_iff_not]
            exact hu j hj)
      have heq_inner : substFVar (fun u => if ∃ j, j < m ∧ u = strBitVar Y j then .fvar u else
          if u = strBitVar X m then .fvar (strBitVar Y m) else .fvar u)
          (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ) =
          substFVar (fun u => if u = strBitVar X m then .fvar (strBitVar Y m) else .fvar u)
          (substFVar (substBlockMap X m fun j => .fvar (strBitVar Y j)) φ) := by
        apply substFVar_congr; intro q _
        by_cases h1 : ∃ j, j < m ∧ q = strBitVar Y j
        · rcases h1 with ⟨j, hj, rfl⟩
          have hne : strBitVar Y j ≠ strBitVar X m := fun heq => hXY (strBitVar_inj heq).1.symm
          simp [hne, show ∃ j', j' < m ∧ strBitVar Y j = strBitVar Y j' from ⟨j, hj, rfl⟩]
        · simp [h1]
      rw [← heq_inner, ← hcomm, allBlockQ_rename_eq X Y hXY m φ (fun j hj => hY j (Nat.lt_succ_of_lt hj))]
      apply closeOne_rename_eq (strBitVar X m) (strBitVar Y m) 0 (allBlockQ X m φ)
      rw [usesVarQ_allBlockQ]
      split
      · rfl
      · exact hY m (Nat.lt_succ_self m)

/-! ## Section 2: Translation Substitution Equalities (`substNum`, `renameStr`, `freshen`) -/

private theorem numTerm_evalLen_congr_num (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ (t : NumTerm), (∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .var y, h => h y (Nat.le_refl y)
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          numTerm_evalLen_congr_num ρ₁ ρ₂ L t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .mul t₁ t₂, h => by
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          numTerm_evalLen_congr_num ρ₁ ρ₂ L t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]

private theorem numTerm_evalLen_updateLen_unused (X m : Nat) (ρ L : Nat → Nat) :
    ∀ (t : NumTerm), t.hasStrVar X = false → t.evalLen ρ (updateEnv L X m) = t.evalLen ρ L
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len Y, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      simp [NumTerm.evalLen, updateEnv, h]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_updateLen_unused X m ρ L t₁ h.1,
          numTerm_evalLen_updateLen_unused X m ρ L t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_updateLen_unused X m ρ L t₁ h.1,
          numTerm_evalLen_updateLen_unused X m ρ L t₂ h.2]

/-- Congruence of `translateS0` under number assignments agreeing up to `φ.maxVar`. -/
theorem translateS0_congr_num :
    ∀ (φ : SigmaB0Form) (ρ₁ ρ₂ L : Nat → Nat),
      (∀ y ≤ φ.maxVar, ρ₁ y = ρ₂ y) → translateS0 ρ₁ L φ = translateS0 ρ₂ L φ
  | .eq t₁ t₂, ρ₁, ρ₂, L, h => by
      dsimp only [translateS0]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          numTerm_evalLen_congr_num ρ₁ ρ₂ L t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .le t₁ t₂, ρ₁, ρ₂, L, h => by
      dsimp only [translateS0]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          numTerm_evalLen_congr_num ρ₁ ρ₂ L t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .lt t₁ t₂, ρ₁, ρ₂, L, h => by
      dsimp only [translateS0]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          numTerm_evalLen_congr_num ρ₁ ρ₂ L t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .mem t X, ρ₁, ρ₂, L, h => by
      dsimp only [translateS0]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L t h]
  | .const _, _, _, _, _ => rfl
  | .neg φ, ρ₁, ρ₂, L, h => congrArg QForm.neg (translateS0_congr_num φ ρ₁ ρ₂ L h)
  | .and φ ψ, ρ₁, ρ₂, L, h => congrArg₂ QForm.and
      (translateS0_congr_num φ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (translateS0_congr_num ψ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .or φ ψ, ρ₁, ρ₂, L, h => congrArg₂ QForm.or
      (translateS0_congr_num φ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (translateS0_congr_num ψ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .bAll x b φ, ρ₁, ρ₂, L, h => by
      dsimp only [translateS0]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L b
        (fun y hy => h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; apply List.map_congr_left; intro k _
      refine translateS0_congr_num φ _ _ L fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp only [updateEnv, hyx, ↓reduceIte]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b φ, ρ₁, ρ₂, L, h => by
      dsimp only [translateS0]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L b
        (fun y hy => h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; apply List.map_congr_left; intro k _
      refine translateS0_congr_num φ _ _ L fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp only [updateEnv, hyx, ↓reduceIte]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- Congruence of `translateSOForm` under number assignments agreeing up to `φ.maxNumVar`. -/
theorem translateSOForm_congr_num :
    ∀ (φ : SOFormula) (ρ₁ ρ₂ L : Nat → Nat),
      (∀ y ≤ φ.maxNumVar, ρ₁ y = ρ₂ y) → translateSOForm ρ₁ L φ = translateSOForm ρ₂ L φ
  | .s0 φ, ρ₁, ρ₂, L, h => translateS0_congr_num φ ρ₁ ρ₂ L h
  | .neg φ, ρ₁, ρ₂, L, h => congrArg QForm.neg (translateSOForm_congr_num φ ρ₁ ρ₂ L h)
  | .and φ ψ, ρ₁, ρ₂, L, h => congrArg₂ QForm.and
      (translateSOForm_congr_num φ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (translateSOForm_congr_num ψ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .or φ ψ, ρ₁, ρ₂, L, h => congrArg₂ QForm.or
      (translateSOForm_congr_num φ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (translateSOForm_congr_num ψ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .imp φ ψ, ρ₁, ρ₂, L, h => congrArg₂ QForm.imp
      (translateSOForm_congr_num φ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))
      (translateSOForm_congr_num ψ ρ₁ ρ₂ L fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
  | .bAll x b φ, ρ₁, ρ₂, L, h => by
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L b
        (fun y hy => h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; apply List.map_congr_left; intro k _
      refine translateSOForm_congr_num φ _ _ L fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp only [updateEnv, hyx, ↓reduceIte]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b φ, ρ₁, ρ₂, L, h => by
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L b
        (fun y hy => h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; apply List.map_congr_left; intro k _
      refine translateSOForm_congr_num φ _ _ L fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp only [updateEnv, hyx, ↓reduceIte]
        exact h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .exStr X t φ, ρ₁, ρ₂, L, h => by
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L t (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          translateSOForm_congr_num φ ρ₁ ρ₂ _ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .allStr X t φ, ρ₁, ρ₂, L, h => by
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_congr_num ρ₁ ρ₂ L t (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          translateSOForm_congr_num φ ρ₁ ρ₂ _ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]

/-- Updating string length `L Z` leaves `translateS0` unchanged when `Z` does not occur in `φ`. -/
theorem translateS0_updateLen_unused (Z m : Nat) :
    ∀ (φ : SigmaB0Form) (ρ L : Nat → Nat),
      φ.hasStrVar Z = false → translateS0 ρ (updateEnv L Z m) φ = translateS0 ρ L φ
  | .eq t₁ t₂, ρ, L, h | .le t₁ t₂, ρ, L, h | .lt t₁ t₂, ρ, L, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateS0]
      rw [numTerm_evalLen_updateLen_unused Z m ρ L t₁ h.1,
          numTerm_evalLen_updateLen_unused Z m ρ L t₂ h.2]
  | .mem t X, ρ, L, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      dsimp only [translateS0]
      rw [numTerm_evalLen_updateLen_unused Z m ρ L t h.1, updateEnv_ne L m h.2]
  | .const _, _, _, _ => rfl
  | .neg φ, ρ, L, h => congrArg QForm.neg (translateS0_updateLen_unused Z m φ ρ L h)
  | .and φ ψ, ρ, L, h | .or φ ψ, ρ, L, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateS0]
      rw [translateS0_updateLen_unused Z m φ ρ L h.1, translateS0_updateLen_unused Z m ψ ρ L h.2]
  | .bAll x b φ, ρ, L, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateS0]
      rw [numTerm_evalLen_updateLen_unused Z m ρ L b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact translateS0_updateLen_unused Z m φ (updateEnv ρ x k) L h.2
  | .bEx x b φ, ρ, L, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateS0]
      rw [numTerm_evalLen_updateLen_unused Z m ρ L b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact translateS0_updateLen_unused Z m φ (updateEnv ρ x k) L h.2

/-- Updating string length `L Z` leaves `translateSOForm` unchanged when `φ.hasFreeStrVar Z = false`. -/
theorem translateSOForm_updateLen_unused (Z m : Nat) :
    ∀ (φ : SOFormula) (ρ L : Nat → Nat),
      φ.hasFreeStrVar Z = false → translateSOForm ρ (updateEnv L Z m) φ = translateSOForm ρ L φ
  | .s0 φ, ρ, L, h => translateS0_updateLen_unused Z m φ ρ L h
  | .neg φ, ρ, L, h => congrArg QForm.neg (translateSOForm_updateLen_unused Z m φ ρ L h)
  | .and φ ψ, ρ, L, h | .or φ ψ, ρ, L, h | .imp φ ψ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [translateSOForm_updateLen_unused Z m φ ρ L h.1,
          translateSOForm_updateLen_unused Z m ψ ρ L h.2]
  | .bAll x b φ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_updateLen_unused Z m ρ L b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact translateSOForm_updateLen_unused Z m φ (updateEnv ρ x k) L h.2
  | .bEx x b φ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_updateLen_unused Z m ρ L b h.1]
      congr 1; apply List.map_congr_left; intro k _
      exact translateSOForm_updateLen_unused Z m φ (updateEnv ρ x k) L h.2
  | .exStr X t φ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_updateLen_unused Z m ρ L t h.1]
      by_cases hXZ : X = Z
      · subst hXZ; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hXZ, ↓reduceIte] at h
        rw [SecondOrderPSpaceExpArith.updateEnv_comm L m (t.evalLen ρ L) (Ne.symm hXZ),
            translateSOForm_updateLen_unused Z m φ ρ _ h.2]
  | .allStr X t φ, ρ, L, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [translateSOForm]
      rw [numTerm_evalLen_updateLen_unused Z m ρ L t h.1]
      by_cases hXZ : X = Z
      · subst hXZ; rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hXZ, ↓reduceIte] at h
        rw [SecondOrderPSpaceExpArith.updateEnv_comm L m (t.evalLen ρ L) (Ne.symm hXZ),
            translateSOForm_updateLen_unused Z m φ ρ _ h.2]

private theorem translateS0_freshen (L : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (renN ρ ρ' : Nat → Nat) (nextN : Nat),
      (∀ y ≤ φ.maxVar, renN y < nextN) →
      (∀ y ≤ φ.maxVar, ρ' (renN y) = ρ y) →
      translateS0 ρ' L (φ.freshen renN nextN).1 = translateS0 ρ L φ
  | .eq t₁ t₂, renN, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, translateS0]
      rw [NumTerm.evalLen_mapVar renN ρ ρ' L t₁ (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_left _ _))),
          NumTerm.evalLen_mapVar renN ρ ρ' L t₂ (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .le t₁ t₂, renN, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, translateS0]
      rw [NumTerm.evalLen_mapVar renN ρ ρ' L t₁ (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_left _ _))),
          NumTerm.evalLen_mapVar renN ρ ρ' L t₂ (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .lt t₁ t₂, renN, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, translateS0]
      rw [NumTerm.evalLen_mapVar renN ρ ρ' L t₁ (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_left _ _))),
          NumTerm.evalLen_mapVar renN ρ ρ' L t₂ (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .mem t X, renN, ρ, ρ', _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, translateS0]
      rw [NumTerm.evalLen_mapVar renN ρ ρ' L t hρ]
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, renN, ρ, ρ', nextN, hlt, hρ =>
      congrArg QForm.neg (translateS0_freshen L φ renN ρ ρ' nextN hlt hρ)
  | .and φ ψ, renN, ρ, ρ', nextN, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, translateS0]
      have hle := SigmaB0Form.freshen_le_snd renN φ nextN
      rw [translateS0_freshen L φ renN ρ ρ' nextN
            (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_left _ _))),
          translateS0_freshen L ψ renN ρ ρ' (φ.freshen renN nextN).2
            (fun y hy => Nat.lt_of_lt_of_le (hlt y (Nat.le_trans hy (Nat.le_max_right _ _))) hle)
            (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .or φ ψ, renN, ρ, ρ', nextN, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, translateS0]
      have hle := SigmaB0Form.freshen_le_snd renN φ nextN
      rw [translateS0_freshen L φ renN ρ ρ' nextN
            (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_left _ _))),
          translateS0_freshen L ψ renN ρ ρ' (φ.freshen renN nextN).2
            (fun y hy => Nat.lt_of_lt_of_le (hlt y (Nat.le_trans hy (Nat.le_max_right _ _))) hle)
            (fun y hy => hρ y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .bAll x b φ, renN, ρ, ρ', nextN, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, translateS0]
      rw [NumTerm.evalLen_mapVar renN ρ ρ' L b
        (fun y hy => hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; apply List.map_congr_left; intro k _
      refine translateS0_freshen L φ (updateEnv renN x nextN) (updateEnv ρ x k)
        (updateEnv ρ' nextN k) (nextN + 1) ?_ ?_
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hlt y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          have hne : renN y ≠ nextN := Nat.ne_of_lt (hlt y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [hne, ↓reduceIte]
          exact hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b φ, renN, ρ, ρ', nextN, hlt, hρ => by
      dsimp only [SigmaB0Form.freshen, translateS0]
      rw [NumTerm.evalLen_mapVar renN ρ ρ' L b
        (fun y hy => hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; apply List.map_congr_left; intro k _
      refine translateS0_freshen L φ (updateEnv renN x nextN) (updateEnv ρ x k)
        (updateEnv ρ' nextN k) (nextN + 1) ?_ ?_
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hlt y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          have hne : renN y ≠ nextN := Nat.ne_of_lt (hlt y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [hne, ↓reduceIte]
          exact hρ y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

private theorem translateS0_substNumRaw (x : Nat) (s : NumTerm) (L : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat),
      φ.boundVarsGe (s.maxVar + 1) →
      translateS0 ρ L (φ.substNumRaw x s) = translateS0 (updateEnv ρ x (s.evalLen ρ L)) L φ
  | .eq t₁ t₂, ρ, _ | .le t₁ t₂, ρ, _ | .lt t₁ t₂, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, translateS0]
      rw [NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
  | .mem t X, ρ, _ => by
      dsimp only [SigmaB0Form.substNumRaw, translateS0]
      rw [NumTerm.evalLen_substNum]
  | .const _, _, _ => rfl
  | .neg φ, ρ, h => congrArg QForm.neg (translateS0_substNumRaw x s L φ ρ h)
  | .and φ ψ, ρ, ⟨h1, h2⟩ => congrArg₂ QForm.and
      (translateS0_substNumRaw x s L φ ρ h1) (translateS0_substNumRaw x s L ψ ρ h2)
  | .or φ ψ, ρ, ⟨h1, h2⟩ => congrArg₂ QForm.or
      (translateS0_substNumRaw x s L φ ρ h1) (translateS0_substNumRaw x s L ψ ρ h2)
  | .bAll y b φ, ρ, ⟨hy, hφ⟩ => by
      dsimp only [SigmaB0Form.substNumRaw, translateS0]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro k _
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte]
        rw [translateS0_substNumRaw x s L φ (updateEnv ρ y k) hφ,
          numTerm_evalLen_congr_num (updateEnv ρ y k) ρ L s (fun u hu => by
            simp [updateEnv, show u ≠ y by omega]),
          SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.evalLen ρ L) hyx]
  | .bEx y b φ, ρ, ⟨hy, hφ⟩ => by
      dsimp only [SigmaB0Form.substNumRaw, translateS0]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro k _
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte]
        rw [translateS0_substNumRaw x s L φ (updateEnv ρ y k) hφ,
          numTerm_evalLen_congr_num (updateEnv ρ y k) ρ L s (fun u hu => by
            simp [updateEnv, show u ≠ y by omega]),
          SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.evalLen ρ L) hyx]

/-- Exact syntactic equality for translating capture-free `SigmaB0Form.substNum`. -/
theorem translateS0_substNum (x : Nat) (s : NumTerm) (φ : SigmaB0Form) (ρ L : Nat → Nat) :
    translateS0 ρ L (φ.substNum x s) = translateS0 (updateEnv ρ x (s.evalLen ρ L)) L φ := by
  dsimp only [SigmaB0Form.substNum]
  let next := max φ.maxVar s.maxVar + 1
  have hbv : (φ.freshen id next).1.boundVarsGe (s.maxVar + 1) :=
    boundVarsGe_mono (by dsimp only [next]; omega) _ (φ.freshen_boundVarsGe id next)
  rw [translateS0_substNumRaw x s L _ ρ hbv]
  exact translateS0_freshen L φ id (updateEnv ρ x (s.evalLen ρ L))
    (updateEnv ρ x (s.evalLen ρ L)) next (fun y hy => by dsimp only [id, next]; omega) (fun _ _ => rfl)

/-- Left inverse of `strBitVar`: recovers `(X, k)` from `strBitVar X k`. -/
def unpairStrBitVar (q : Nat) : Nat × Nat :=
  let cands := (List.range (q + 1)).flatMap fun X => (List.range (q + 1)).map fun k => (X, k)
  (cands.find? fun p => decide (strBitVar p.1 p.2 = q)).getD (0, 0)

private theorem le_strBitVar (X k : Nat) : X ≤ strBitVar X k ∧ k ≤ strBitVar X k := by
  dsimp only [strBitVar]
  refine ⟨Nat.le_add_left X _, ?_⟩
  cases k with
  | zero => exact Nat.zero_le _
  | succ k' =>
      have h1 : 2 * (k' + 1) ≤ (X + (k' + 1)) * (X + (k' + 1) + 1) := by
        have ha : k' + 1 ≤ X + (k' + 1) := by omega
        have hb : 2 ≤ X + (k' + 1) + 1 := by omega
        nlinarith
      omega

/-- Exact left-inverse property `unpairStrBitVar (strBitVar X k) = (X, k)`. -/
@[simp] theorem unpairStrBitVar_strBitVar (X k : Nat) :
    unpairStrBitVar (strBitVar X k) = (X, k) := by
  dsimp only [unpairStrBitVar]
  let q := strBitVar X k
  let cands := (List.range (q + 1)).flatMap fun U => (List.range (q + 1)).map fun j => (U, j)
  have ⟨hX, hk⟩ := le_strBitVar X k
  have hmem : (X, k) ∈ cands := by
    apply List.mem_flatMap.mpr
    exact ⟨X, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩⟩
  cases hf : cands.find? (fun p => decide (strBitVar p.1 p.2 = q)) with
  | none =>
      have hfalse := List.find?_eq_none.mp hf (X, k) hmem
      exact absurd (decide_eq_true rfl) hfalse
  | some p =>
      have hps := List.find?_some (p := fun p : Nat × Nat => decide (strBitVar p.1 p.2 = q)) hf
      have hp : strBitVar p.1 p.2 = q := of_decide_eq_true hps
      have ⟨h1, h2⟩ := strBitVar_inj hp
      simp only [Option.getD_some]
      exact Prod.ext h1 h2

/-- `strBitVar` is surjective onto `Nat` (standard Cantor pairing bijection). -/
theorem strBitVar_surj : ∀ q : Nat, ∃ X k : Nat, strBitVar X k = q
  | 0 => ⟨0, 0, rfl⟩
  | q + 1 => by
      obtain ⟨X, k, hq⟩ := strBitVar_surj q
      cases k with
      | zero =>
          refine ⟨0, X + 1, ?_⟩
          dsimp only [strBitVar] at hq ⊢
          simp only [Nat.add_zero] at hq
          have h1 : (0 + (X + 1)) * (0 + (X + 1) + 1) = X * (X + 1) + 2 * (X + 1) := by ring
          rw [h1]; omega
      | succ k' =>
          refine ⟨X + 1, k', ?_⟩
          dsimp only [strBitVar] at hq ⊢
          have h1 : X + 1 + k' = X + (k' + 1) := by omega
          rw [h1]; omega

/-- Exact right-inverse property `strBitVar (unpairStrBitVar q).1 (unpairStrBitVar q).2 = q`. -/
@[simp] theorem strBitVar_unpair (q : Nat) :
    strBitVar (unpairStrBitVar q).1 (unpairStrBitVar q).2 = q := by
  obtain ⟨X, k, rfl⟩ := strBitVar_surj q
  rw [unpairStrBitVar_strBitVar]

/-- Map propositional bit variables under a string-variable renaming `renS : Nat → Nat`. -/
def mapStrBitVar (renS : Nat → Nat) (q : Nat) : Nat :=
  let p := unpairStrBitVar q
  strBitVar (renS p.1) p.2

/-- `mapStrBitVar renS (strBitVar X k) = strBitVar (renS X) k`. -/
@[simp] theorem mapStrBitVar_strBitVar (renS : Nat → Nat) (X k : Nat) :
    mapStrBitVar renS (strBitVar X k) = strBitVar (renS X) k := by
  simp only [mapStrBitVar, unpairStrBitVar_strBitVar]

/-- `mapStrBitVar id` is the identity on `Nat`. -/
@[simp] theorem mapStrBitVar_id (q : Nat) : mapStrBitVar id q = q := by
  simp only [mapStrBitVar, id, strBitVar_unpair]

/-- Every free propositional variable used by `translateS0 ρ L φ` comes from a string index
`≤ sigmaB0MaxStrVar φ`. -/
theorem usesVarQ_translateS0_le_maxStrVar (q : Nat) :
    ∀ (φ : SigmaB0Form) (ρ L : Nat → Nat),
      usesVarQ q (translateS0 ρ L φ) = true → (unpairStrBitVar q).1 ≤ sigmaB0MaxStrVar φ
  | .eq _ _, _, _, h | .le _ _, _, _, h | .lt _ _, _, _, h | .const _, _, _, h => by
      rw [translateS0, usesVarQ_qBool] at h; cases h
  | .mem t X, ρ, L, h => by
      dsimp only [translateS0] at h
      split at h
      · simp only [usesVarQ, decide_eq_true_eq] at h
        subst h; simp only [unpairStrBitVar_strBitVar, sigmaB0MaxStrVar]
        exact Nat.le_max_right _ _
      · cases h
  | .neg φ, ρ, L, h => usesVarQ_translateS0_le_maxStrVar q φ ρ L h
  | .and φ ψ, ρ, L, h | .or φ ψ, ρ, L, h => by
      simp only [translateS0, usesVarQ, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (usesVarQ_translateS0_le_maxStrVar q φ ρ L h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (usesVarQ_translateS0_le_maxStrVar q ψ ρ L h2) (Nat.le_max_right _ _)
  | .bAll x b φ, ρ, L, h => by
      dsimp only [translateS0] at h
      have hmem : ∀ ks : List Nat,
          usesVarQ q (qConj (ks.map fun k => translateS0 (updateEnv ρ x k) L φ)) = true →
          (unpairStrBitVar q).1 ≤ sigmaB0MaxStrVar φ := by
        intro ks; induction ks with
        | nil => intro h0; cases h0
        | cons k rest ih =>
            intro hc
            simp only [List.map_cons, qConj, usesVarQ, Bool.or_eq_true] at hc
            rcases hc with h1 | h2
            · exact usesVarQ_translateS0_le_maxStrVar q φ (updateEnv ρ x k) L h1
            · exact ih h2
      exact Nat.le_trans (hmem _ h) (Nat.le_max_right _ _)
  | .bEx x b φ, ρ, L, h => by
      dsimp only [translateS0] at h
      have hmem : ∀ ks : List Nat,
          usesVarQ q (qDisj (ks.map fun k => translateS0 (updateEnv ρ x k) L φ)) = true →
          (unpairStrBitVar q).1 ≤ sigmaB0MaxStrVar φ := by
        intro ks; induction ks with
        | nil => intro h0; cases h0
        | cons k rest ih =>
            intro hc
            simp only [List.map_cons, qDisj, usesVarQ, Bool.or_eq_true] at hc
            rcases hc with h1 | h2
            · exact usesVarQ_translateS0_le_maxStrVar q φ (updateEnv ρ x k) L h1
            · exact ih h2
      exact Nat.le_trans (hmem _ h) (Nat.le_max_right _ _)

/-- Every free propositional variable used by `translateSOForm ρ L φ` comes from a string index
`≤ φ.maxStrVar`. -/
theorem usesVarQ_translateSOForm_le_maxStrVar (q : Nat) :
    ∀ (φ : SOFormula) (ρ L : Nat → Nat),
      usesVarQ q (translateSOForm ρ L φ) = true → (unpairStrBitVar q).1 ≤ φ.maxStrVar
  | .s0 φ, ρ, L, h => usesVarQ_translateS0_le_maxStrVar q φ ρ L h
  | .neg φ, ρ, L, h => usesVarQ_translateSOForm_le_maxStrVar q φ ρ L h
  | .and φ ψ, ρ, L, h | .or φ ψ, ρ, L, h | .imp φ ψ, ρ, L, h => by
      simp only [translateSOForm, usesVarQ, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (usesVarQ_translateSOForm_le_maxStrVar q φ ρ L h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (usesVarQ_translateSOForm_le_maxStrVar q ψ ρ L h2) (Nat.le_max_right _ _)
  | .bAll x b φ, ρ, L, h => by
      dsimp only [translateSOForm] at h
      have hmem : ∀ ks : List Nat,
          usesVarQ q (qConj (ks.map fun k => translateSOForm (updateEnv ρ x k) L φ)) = true →
          (unpairStrBitVar q).1 ≤ φ.maxStrVar := by
        intro ks; induction ks with
        | nil => intro h0; cases h0
        | cons k rest ih =>
            intro hc
            simp only [List.map_cons, qConj, usesVarQ, Bool.or_eq_true] at hc
            rcases hc with h1 | h2
            · exact usesVarQ_translateSOForm_le_maxStrVar q φ (updateEnv ρ x k) L h1
            · exact ih h2
      exact Nat.le_trans (hmem _ h) (Nat.le_max_right _ _)
  | .bEx x b φ, ρ, L, h => by
      dsimp only [translateSOForm] at h
      have hmem : ∀ ks : List Nat,
          usesVarQ q (qDisj (ks.map fun k => translateSOForm (updateEnv ρ x k) L φ)) = true →
          (unpairStrBitVar q).1 ≤ φ.maxStrVar := by
        intro ks; induction ks with
        | nil => intro h0; cases h0
        | cons k rest ih =>
            intro hc
            simp only [List.map_cons, qDisj, usesVarQ, Bool.or_eq_true] at hc
            rcases hc with h1 | h2
            · exact usesVarQ_translateSOForm_le_maxStrVar q φ (updateEnv ρ x k) L h1
            · exact ih h2
      exact Nat.le_trans (hmem _ h) (Nat.le_max_right _ _)
  | .exStr X t φ, ρ, L, h => by
      dsimp only [translateSOForm] at h
      rw [usesVarQ_exBlockQ] at h
      by_cases hex : ∃ j, j < t.evalLen ρ L ∧ q = strBitVar X j
      · simp only [hex, ↓reduceIte] at h; exact Bool.noConfusion h
      · simp only [hex, ↓reduceIte] at h
        exact Nat.le_trans (usesVarQ_translateSOForm_le_maxStrVar q φ ρ _ h)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .allStr X t φ, ρ, L, h => by
      dsimp only [translateSOForm] at h
      rw [usesVarQ_allBlockQ] at h
      by_cases hex : ∃ j, j < t.evalLen ρ L ∧ q = strBitVar X j
      · simp only [hex, ↓reduceIte] at h; exact Bool.noConfusion h
      · simp only [hex, ↓reduceIte] at h
        exact Nat.le_trans (usesVarQ_translateSOForm_le_maxStrVar q φ ρ _ h)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- Renaming a closed variable `v ↦ w` commutes with `closeOne` whenever `g v = w` and `g` agrees
with `f` while avoiding `w` on all other variables used by `φ`. -/
theorem renameFVar_closeOne_eq (f g : Nat → Nat) (v w : Nat) :
    ∀ (k : Nat) (φ : QForm),
      g v = w →
      (∀ u, usesVarQ u φ = true → u ≠ v → g u = f u ∧ g u ≠ w) →
      closeOne k w (renameFVar g φ) = renameFVar f (closeOne k v φ)
  | _, .bot, _, _ | _, .top, _, _ | _, .bvar _, _, _ => rfl
  | k, .fvar u, hgv, hother => by
      by_cases huv : u = v
      · subst huv; simp only [renameFVar, substFVar, closeOne, hgv, ↓reduceIte]
      · have ⟨heq, hne⟩ := hother u (by simp [usesVarQ]) huv
        simp only [renameFVar, substFVar, closeOne, huv, ↓reduceIte]
        simp only [hne, ↓reduceIte]
        rw [heq]
  | k, .neg φ, hgv, hother =>
      congrArg QForm.neg (renameFVar_closeOne_eq f g v w k φ hgv hother)
  | k, .and φ ψ, hgv, hother => congrArg₂ QForm.and
      (renameFVar_closeOne_eq f g v w k φ hgv fun u hu => hother u (by simp [usesVarQ, hu]))
      (renameFVar_closeOne_eq f g v w k ψ hgv fun u hu => hother u (by simp [usesVarQ, hu]))
  | k, .or φ ψ, hgv, hother => congrArg₂ QForm.or
      (renameFVar_closeOne_eq f g v w k φ hgv fun u hu => hother u (by simp [usesVarQ, hu]))
      (renameFVar_closeOne_eq f g v w k ψ hgv fun u hu => hother u (by simp [usesVarQ, hu]))
  | k, .imp φ ψ, hgv, hother => congrArg₂ QForm.imp
      (renameFVar_closeOne_eq f g v w k φ hgv fun u hu => hother u (by simp [usesVarQ, hu]))
      (renameFVar_closeOne_eq f g v w k ψ hgv fun u hu => hother u (by simp [usesVarQ, hu]))
  | k, .ex φ, hgv, hother =>
      congrArg QForm.ex (renameFVar_closeOne_eq f g v w (k + 1) φ hgv hother)
  | k, .all φ, hgv, hother =>
      congrArg QForm.all (renameFVar_closeOne_eq f g v w (k + 1) φ hgv hother)

/-- General block-renaming commutation for `exBlockQ` (requires no freshness between `X` and `Y`). -/
theorem renameFVar_exBlockQ_eq (f g : Nat → Nat) (X Y : Nat) :
    ∀ (m : Nat) (φ : QForm),
      (∀ j < m, g (strBitVar X j) = strBitVar Y j) →
      (∀ u, usesVarQ u φ = true → (∀ j < m, u ≠ strBitVar X j) →
        g u = f u ∧ ∀ j < m, g u ≠ strBitVar Y j) →
      exBlockQ Y m (renameFVar g φ) = renameFVar f (exBlockQ X m φ)
  | 0, φ, _, hother => by
      dsimp only [exBlockQ, renameFVar]
      exact substFVar_congr φ fun u hu =>
        congrArg QForm.fvar (hother u hu (fun _ hj => absurd hj (Nat.not_lt_zero _))).1
  | m + 1, φ, hbind, hother => by
      change QForm.ex (closeOne 0 (strBitVar Y m) (exBlockQ Y m (renameFVar g φ))) =
        QForm.ex (renameFVar f (closeOne 0 (strBitVar X m) (exBlockQ X m φ)))
      congr 1
      rw [renameFVar_exBlockQ_eq g g X Y m φ
            (fun j hj => hbind j (Nat.lt_succ_of_lt hj))
            (fun u hu hne => ⟨rfl, fun j hj => by
              by_cases hum : u = strBitVar X m
              · subst hum; rw [hbind m (Nat.lt_succ_self m)]
                intro heq; exact Nat.ne_of_lt hj (strBitVar_inj heq).2.symm
              · exact (hother u hu (fun j' hj' h => by
                  by_cases hjm : j' = m
                  · subst hjm; exact hum h
                  · exact hne j' (by omega) h)).2 j (Nat.lt_succ_of_lt hj)⟩)]
      exact renameFVar_closeOne_eq f g (strBitVar X m) (strBitVar Y m) 0 (exBlockQ X m φ)
        (hbind m (Nat.lt_succ_self m))
        (fun u hu hum => by
          rw [usesVarQ_exBlockQ] at hu
          by_cases hex : ∃ j, j < m ∧ u = strBitVar X j
          · simp only [hex, ↓reduceIte] at hu; exact Bool.noConfusion hu
          · simp only [hex, ↓reduceIte] at hu
            have h := hother u hu (fun j hj hju => by
              by_cases hjm : j = m
              · subst hjm; exact hum hju
              · exact hex ⟨j, by omega, hju⟩)
            exact ⟨h.1, h.2 m (Nat.lt_succ_self m)⟩)

/-- General block-renaming commutation for `allBlockQ` (requires no freshness between `X` and `Y`). -/
theorem renameFVar_allBlockQ_eq (f g : Nat → Nat) (X Y : Nat) :
    ∀ (m : Nat) (φ : QForm),
      (∀ j < m, g (strBitVar X j) = strBitVar Y j) →
      (∀ u, usesVarQ u φ = true → (∀ j < m, u ≠ strBitVar X j) →
        g u = f u ∧ ∀ j < m, g u ≠ strBitVar Y j) →
      allBlockQ Y m (renameFVar g φ) = renameFVar f (allBlockQ X m φ)
  | 0, φ, _, hother => by
      dsimp only [allBlockQ, renameFVar]
      exact substFVar_congr φ fun u hu =>
        congrArg QForm.fvar (hother u hu (fun _ hj => absurd hj (Nat.not_lt_zero _))).1
  | m + 1, φ, hbind, hother => by
      change QForm.all (closeOne 0 (strBitVar Y m) (allBlockQ Y m (renameFVar g φ))) =
        QForm.all (renameFVar f (closeOne 0 (strBitVar X m) (allBlockQ X m φ)))
      congr 1
      rw [renameFVar_allBlockQ_eq g g X Y m φ
            (fun j hj => hbind j (Nat.lt_succ_of_lt hj))
            (fun u hu hne => ⟨rfl, fun j hj => by
              by_cases hum : u = strBitVar X m
              · subst hum; rw [hbind m (Nat.lt_succ_self m)]
                intro heq; exact Nat.ne_of_lt hj (strBitVar_inj heq).2.symm
              · exact (hother u hu (fun j' hj' h => by
                  by_cases hjm : j' = m
                  · subst hjm; exact hum h
                  · exact hne j' (by omega) h)).2 j (Nat.lt_succ_of_lt hj)⟩)]
      exact renameFVar_closeOne_eq f g (strBitVar X m) (strBitVar Y m) 0 (allBlockQ X m φ)
        (hbind m (Nat.lt_succ_self m))
        (fun u hu hum => by
          rw [usesVarQ_allBlockQ] at hu
          by_cases hex : ∃ j, j < m ∧ u = strBitVar X j
          · simp only [hex, ↓reduceIte] at hu; exact Bool.noConfusion hu
          · simp only [hex, ↓reduceIte] at hu
            have h := hother u hu (fun j hj hju => by
              by_cases hjm : j = m
              · subst hjm; exact hum hju
              · exact hex ⟨j, by omega, hju⟩)
            exact ⟨h.1, h.2 m (Nat.lt_succ_self m)⟩)

/-- Exact syntactic translation of `sigmaB0MapStr renS` via `renameFVar (mapStrBitVar renS)`. -/
theorem translateS0_mapStr (renS : Nat → Nat) (ρ L L' : Nat → Nat) :
    ∀ (φ : SigmaB0Form),
      (∀ X ≤ sigmaB0MaxStrVar φ, L' (renS X) = L X) →
      translateS0 ρ L' (sigmaB0MapStr renS φ) =
        renameFVar (mapStrBitVar renS) (translateS0 ρ L φ)
  | .eq t₁ t₂, h => by
      dsimp only [sigmaB0MapStr, translateS0]
      rw [evalLen_numTermMapStr renS ρ L L' t₁ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _))),
          evalLen_numTermMapStr renS ρ L L' t₂ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))]
      cases decide (t₁.evalLen ρ L = t₂.evalLen ρ L) <;> rfl
  | .le t₁ t₂, h => by
      dsimp only [sigmaB0MapStr, translateS0]
      rw [evalLen_numTermMapStr renS ρ L L' t₁ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _))),
          evalLen_numTermMapStr renS ρ L L' t₂ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))]
      cases decide (t₁.evalLen ρ L ≤ t₂.evalLen ρ L) <;> rfl
  | .lt t₁ t₂, h => by
      dsimp only [sigmaB0MapStr, translateS0]
      rw [evalLen_numTermMapStr renS ρ L L' t₁ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _))),
          evalLen_numTermMapStr renS ρ L L' t₂ (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))]
      cases decide (t₁.evalLen ρ L < t₂.evalLen ρ L) <;> rfl
  | .mem t X, h => by
      dsimp only [sigmaB0MapStr, translateS0]
      rw [evalLen_numTermMapStr renS ρ L L' t (fun Y hY => h Y (Nat.le_trans hY (Nat.le_max_left _ _))),
          h X (Nat.le_max_right _ _)]
      by_cases hlt : t.evalLen ρ L < L X
      · simp [hlt, renameFVar, substFVar]
      · simp [hlt, renameFVar, substFVar]
  | .const b, _ => by cases b <;> rfl
  | .neg φ, h => congrArg QForm.neg (translateS0_mapStr renS ρ L L' φ h)
  | .and φ ψ, h => congrArg₂ QForm.and
      (translateS0_mapStr renS ρ L L' φ fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _)))
      (translateS0_mapStr renS ρ L L' ψ fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))
  | .or φ ψ, h => congrArg₂ QForm.or
      (translateS0_mapStr renS ρ L L' φ fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _)))
      (translateS0_mapStr renS ρ L L' ψ fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))
  | .bAll x b φ, h => by
      dsimp only [sigmaB0MapStr, translateS0]
      rw [evalLen_numTermMapStr renS ρ L L' b (fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _))),
          renameFVar, substFVar_qConj, List.map_map]
      congr 1; apply List.map_congr_left; intro k _
      exact translateS0_mapStr renS (updateEnv ρ x k) L L' φ
        (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))
  | .bEx x b φ, h => by
      dsimp only [sigmaB0MapStr, translateS0]
      rw [evalLen_numTermMapStr renS ρ L L' b (fun X hX => h X (Nat.le_trans hX (Nat.le_max_left _ _))),
          renameFVar, substFVar_qDisj, List.map_map]
      congr 1; apply List.map_congr_left; intro k _
      exact translateS0_mapStr renS (updateEnv ρ x k) L L' φ
        (fun X hX => h X (Nat.le_trans hX (Nat.le_max_right _ _)))

/-- Exact syntactic translation of `SOFormula.freshen` via `renameFVar (mapStrBitVar renS)`. -/
theorem translateSOForm_freshen :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat) (ρ ρ' L L' : Nat → Nat),
      (∀ y ≤ φ.maxNumVar, renN y < nextN) →
      (∀ y ≤ φ.maxNumVar, ρ' (renN y) = ρ y) →
      (∀ X ≤ φ.maxStrVar, renS X < nextS) →
      (∀ X ≤ φ.maxStrVar, L' (renS X) = L X) →
      translateSOForm ρ' L' (φ.freshen renN renS nextN nextS).1 =
        renameFVar (mapStrBitVar renS) (translateSOForm ρ L φ)
  | .s0 φ, renN, renS, nextN, _, ρ, ρ', L, L', hltN, heqN, _, heqS => by
      dsimp only [SOFormula.freshen, translateSOForm]
      rw [translateS0_freshen L' (sigmaB0MapStr renS φ) renN ρ ρ' nextN
            (fun y hy => hltN y (by rwa [sigmaB0MapStr_maxVar] at hy))
            (fun y hy => heqN y (by rwa [sigmaB0MapStr_maxVar] at hy)),
          translateS0_mapStr renS ρ L L' φ heqS]
  | .neg φ, renN, renS, nextN, nextS, ρ, ρ', L, L', hltN, heqN, hltS, heqS =>
      congrArg QForm.neg (translateSOForm_freshen φ renN renS nextN nextS ρ ρ' L L' hltN heqN hltS heqS)
  | .and φ ψ, renN, renS, nextN, nextS, ρ, ρ', L, L', hltN, heqN, hltS, heqS => by
      have hs := SOFormula.freshen_next_le φ renN renS nextN nextS
      dsimp only [SOFormula.freshen, translateSOForm, renameFVar, substFVar]
      rw [translateSOForm_freshen φ renN renS nextN nextS ρ ρ' L L'
            (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_left _ _)))
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_left _ _))),
          translateSOForm_freshen ψ renN renS _ _ ρ ρ' L L'
            (fun y hy => Nat.lt_of_lt_of_le (hltN y (Nat.le_trans hy (Nat.le_max_right _ _))) hs.1)
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun X hX => Nat.lt_of_lt_of_le (hltS X (Nat.le_trans hX (Nat.le_max_right _ _))) hs.2)
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))]
      rfl
  | .or φ ψ, renN, renS, nextN, nextS, ρ, ρ', L, L', hltN, heqN, hltS, heqS => by
      have hs := SOFormula.freshen_next_le φ renN renS nextN nextS
      dsimp only [SOFormula.freshen, translateSOForm, renameFVar, substFVar]
      rw [translateSOForm_freshen φ renN renS nextN nextS ρ ρ' L L'
            (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_left _ _)))
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_left _ _))),
          translateSOForm_freshen ψ renN renS _ _ ρ ρ' L L'
            (fun y hy => Nat.lt_of_lt_of_le (hltN y (Nat.le_trans hy (Nat.le_max_right _ _))) hs.1)
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun X hX => Nat.lt_of_lt_of_le (hltS X (Nat.le_trans hX (Nat.le_max_right _ _))) hs.2)
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))]
      rfl
  | .imp φ ψ, renN, renS, nextN, nextS, ρ, ρ', L, L', hltN, heqN, hltS, heqS => by
      have hs := SOFormula.freshen_next_le φ renN renS nextN nextS
      dsimp only [SOFormula.freshen, translateSOForm, renameFVar, substFVar]
      rw [translateSOForm_freshen φ renN renS nextN nextS ρ ρ' L L'
            (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_left _ _)))
            (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_left _ _)))
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_left _ _))),
          translateSOForm_freshen ψ renN renS _ _ ρ ρ' L L'
            (fun y hy => Nat.lt_of_lt_of_le (hltN y (Nat.le_trans hy (Nat.le_max_right _ _))) hs.1)
            (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _)))
            (fun X hX => Nat.lt_of_lt_of_le (hltS X (Nat.le_trans hX (Nat.le_max_right _ _))) hs.2)
            (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))]
      rfl
  | .bAll x b φ, renN, renS, nextN, nextS, ρ, ρ', L, L', hltN, heqN, hltS, heqS => by
      dsimp only [SOFormula.freshen, translateSOForm]
      have hb : ((numTermMapStr renS b).mapVar renN).evalLen ρ' L' = b.evalLen ρ L := by
        rw [NumTerm.evalLen_mapVar renN ρ ρ' L' (numTermMapStr renS b) (fun y hy =>
              heqN y (Nat.le_trans (by rwa [numTermMapStr_maxVar] at hy)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))),
            evalLen_numTermMapStr renS ρ L L' b (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_left _ _)))]
      rw [hb, renameFVar, substFVar_qConj, List.map_map]
      congr 1; apply List.map_congr_left; intro k _
      refine translateSOForm_freshen φ (updateEnv renN x nextN) renS (nextN + 1) nextS
        (updateEnv ρ x k) (updateEnv ρ' nextN k) L L' ?_ ?_
        (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_right _ _)))
        (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hltN y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          have hne : renN y ≠ nextN := Nat.ne_of_lt (hltN y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [hne, ↓reduceIte]
          exact heqN y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .bEx x b φ, renN, renS, nextN, nextS, ρ, ρ', L, L', hltN, heqN, hltS, heqS => by
      dsimp only [SOFormula.freshen, translateSOForm]
      have hb : ((numTermMapStr renS b).mapVar renN).evalLen ρ' L' = b.evalLen ρ L := by
        rw [NumTerm.evalLen_mapVar renN ρ ρ' L' (numTermMapStr renS b) (fun y hy =>
              heqN y (Nat.le_trans (by rwa [numTermMapStr_maxVar] at hy)
                (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))),
            evalLen_numTermMapStr renS ρ L L' b (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_left _ _)))]
      rw [hb, renameFVar, substFVar_qDisj, List.map_map]
      congr 1; apply List.map_congr_left; intro k _
      refine translateSOForm_freshen φ (updateEnv renN x nextN) renS (nextN + 1) nextS
        (updateEnv ρ x k) (updateEnv ρ' nextN k) L L' ?_ ?_
        (fun X hX => hltS X (Nat.le_trans hX (Nat.le_max_right _ _)))
        (fun X hX => heqS X (Nat.le_trans hX (Nat.le_max_right _ _)))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          exact Nat.lt_succ_of_lt (hltN y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp
        · simp only [updateEnv, hyx, ↓reduceIte]
          have hne : renN y ≠ nextN := Nat.ne_of_lt (hltN y (Nat.le_trans hy
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          simp only [hne, ↓reduceIte]
          exact heqN y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | .exStr X t φ, renN, renS, nextN, nextS, ρ, ρ', L, L', hltN, heqN, hltS, heqS => by
      dsimp only [SOFormula.freshen, translateSOForm]
      have ht : ((numTermMapStr renS t).mapVar renN).evalLen ρ' L' = t.evalLen ρ L := by
        rw [NumTerm.evalLen_mapVar renN ρ ρ' L' (numTermMapStr renS t) (fun y hy =>
              heqN y (Nat.le_trans (by rwa [numTermMapStr_maxVar] at hy) (Nat.le_max_left _ _))),
            evalLen_numTermMapStr renS ρ L L' t (fun Y hY => heqS Y
              (Nat.le_trans hY (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      rw [ht]
      set m := t.evalLen ρ L
      have hbody := translateSOForm_freshen φ renN (updateEnv renS X nextS) nextN (nextS + 1)
        ρ ρ' (updateEnv L X m) (updateEnv L' nextS m)
        (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_right _ _)))
        (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _)))
        (fun Y hY => by
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp only [updateEnv, hYX, ↓reduceIte]
            exact Nat.lt_succ_of_lt (hltS Y (Nat.le_trans hY
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
        (fun Y hY => by
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp only [updateEnv, hYX, ↓reduceIte]
            have hne : renS Y ≠ nextS := Nat.ne_of_lt (hltS Y (Nat.le_trans hY
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            simp only [hne, ↓reduceIte]
            exact heqS Y (Nat.le_trans hY (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      rw [hbody]
      refine renameFVar_exBlockQ_eq (mapStrBitVar renS) (mapStrBitVar (updateEnv renS X nextS))
        X nextS m (translateSOForm ρ (updateEnv L X m) φ)
        (fun j _ => by simp [mapStrBitVar_strBitVar, updateEnv])
        (fun u hu hne => ?_)
      set p := unpairStrBitVar u
      have hu_eq : strBitVar p.1 p.2 = u := strBitVar_unpair u
      have hp1_ne : p.1 ≠ X := by
        intro hp1
        by_cases hlt : p.2 < m
        · exact hne p.2 hlt (by rw [← hu_eq, hp1])
        · have hf := usesVarQ_translateSOForm_ge_len X p.2 φ ρ (updateEnv L X m)
            (by simp [updateEnv, hlt])
          have hu' : u = strBitVar X p.2 := by rw [← hp1, hu_eq]
          rw [hu'] at hu
          exact Bool.noConfusion (hf.symm.trans hu)
      have hp1_le : p.1 ≤ φ.maxStrVar := usesVarQ_translateSOForm_le_maxStrVar u φ ρ _ hu
      have hren_lt : renS p.1 < nextS := hltS p.1 (Nat.le_trans hp1_le
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      refine ⟨?_, fun j _ => ?_⟩
      · dsimp only [mapStrBitVar]
        change strBitVar (updateEnv renS X nextS p.1) p.2 = strBitVar (renS p.1) p.2
        simp only [updateEnv, hp1_ne, ↓reduceIte]
      · dsimp only [mapStrBitVar]
        change strBitVar (updateEnv renS X nextS p.1) p.2 ≠ strBitVar nextS j
        simp only [updateEnv, hp1_ne, ↓reduceIte]
        intro heq
        exact Nat.ne_of_lt hren_lt (strBitVar_inj heq).1
  | .allStr X t φ, renN, renS, nextN, nextS, ρ, ρ', L, L', hltN, heqN, hltS, heqS => by
      dsimp only [SOFormula.freshen, translateSOForm]
      have ht : ((numTermMapStr renS t).mapVar renN).evalLen ρ' L' = t.evalLen ρ L := by
        rw [NumTerm.evalLen_mapVar renN ρ ρ' L' (numTermMapStr renS t) (fun y hy =>
              heqN y (Nat.le_trans (by rwa [numTermMapStr_maxVar] at hy) (Nat.le_max_left _ _))),
            evalLen_numTermMapStr renS ρ L L' t (fun Y hY => heqS Y
              (Nat.le_trans hY (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      rw [ht]
      set m := t.evalLen ρ L
      have hbody := translateSOForm_freshen φ renN (updateEnv renS X nextS) nextN (nextS + 1)
        ρ ρ' (updateEnv L X m) (updateEnv L' nextS m)
        (fun y hy => hltN y (Nat.le_trans hy (Nat.le_max_right _ _)))
        (fun y hy => heqN y (Nat.le_trans hy (Nat.le_max_right _ _)))
        (fun Y hY => by
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp only [updateEnv, hYX, ↓reduceIte]
            exact Nat.lt_succ_of_lt (hltS Y (Nat.le_trans hY
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
        (fun Y hY => by
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp only [updateEnv, hYX, ↓reduceIte]
            have hne : renS Y ≠ nextS := Nat.ne_of_lt (hltS Y (Nat.le_trans hY
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            simp only [hne, ↓reduceIte]
            exact heqS Y (Nat.le_trans hY (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      rw [hbody]
      refine renameFVar_allBlockQ_eq (mapStrBitVar renS) (mapStrBitVar (updateEnv renS X nextS))
        X nextS m (translateSOForm ρ (updateEnv L X m) φ)
        (fun j _ => by simp [mapStrBitVar_strBitVar, updateEnv])
        (fun u hu hne => ?_)
      set p := unpairStrBitVar u
      have hu_eq : strBitVar p.1 p.2 = u := strBitVar_unpair u
      have hp1_ne : p.1 ≠ X := by
        intro hp1
        by_cases hlt : p.2 < m
        · exact hne p.2 hlt (by rw [← hu_eq, hp1])
        · have hf := usesVarQ_translateSOForm_ge_len X p.2 φ ρ (updateEnv L X m)
            (by simp [updateEnv, hlt])
          have hu' : u = strBitVar X p.2 := by rw [← hp1, hu_eq]
          rw [hu'] at hu
          exact Bool.noConfusion (hf.symm.trans hu)
      have hp1_le : p.1 ≤ φ.maxStrVar := usesVarQ_translateSOForm_le_maxStrVar u φ ρ _ hu
      have hren_lt : renS p.1 < nextS := hltS p.1 (Nat.le_trans hp1_le
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      refine ⟨?_, fun j _ => ?_⟩
      · dsimp only [mapStrBitVar]
        change strBitVar (updateEnv renS X nextS p.1) p.2 = strBitVar (renS p.1) p.2
        simp only [updateEnv, hp1_ne, ↓reduceIte]
      · dsimp only [mapStrBitVar]
        change strBitVar (updateEnv renS X nextS p.1) p.2 ≠ strBitVar nextS j
        simp only [updateEnv, hp1_ne, ↓reduceIte]
        intro heq
        exact Nat.ne_of_lt hren_lt (strBitVar_inj heq).1
where
  SOFormula.freshen_next_le :
      ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
        nextN ≤ (φ.freshen renN renS nextN nextS).2.1 ∧
        nextS ≤ (φ.freshen renN renS nextN nextS).2.2
    | .s0 φ, renN, renS, nextN, nextS =>
        ⟨SigmaB0Form.freshen_le_snd renN (sigmaB0MapStr renS φ) nextN, Nat.le_refl nextS⟩
    | .neg φ, renN, renS, nextN, nextS => SOFormula.freshen_next_le φ renN renS nextN nextS
    | .and φ ψ, renN, renS, nextN, nextS
    | .or φ ψ, renN, renS, nextN, nextS
    | .imp φ ψ, renN, renS, nextN, nextS => by
        have h1 := SOFormula.freshen_next_le φ renN renS nextN nextS
        let p₁ := φ.freshen renN renS nextN nextS
        have h2 := SOFormula.freshen_next_le ψ renN renS p₁.2.1 p₁.2.2
        exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
    | .bAll x _ φ, renN, renS, nextN, nextS
    | .bEx x _ φ, renN, renS, nextN, nextS => by
        have h := SOFormula.freshen_next_le φ (updateEnv renN x nextN) renS (nextN + 1) nextS
        exact ⟨Nat.le_trans (Nat.le_succ nextN) h.1, h.2⟩
    | .exStr X _ φ, renN, renS, nextN, nextS
    | .allStr X _ φ, renN, renS, nextN, nextS => by
        have h := SOFormula.freshen_next_le φ renN (updateEnv renS X nextS) nextN (nextS + 1)
        exact ⟨h.1, Nat.le_trans (Nat.le_succ nextS) h.2⟩

/-- Identity renaming via `mapStrBitVar id` leaves every `QForm` unchanged. -/
@[simp] theorem renameFVar_mapStrBitVar_id (φ : QForm) :
    renameFVar (mapStrBitVar id) φ = φ := by
  dsimp only [renameFVar]
  calc
    substFVar (fun q => .fvar (mapStrBitVar id q)) φ = substFVar QForm.fvar φ :=
      substFVar_congr φ fun q _ => by simp
    _ = φ := substFVar_id φ

/-- Freshening `φ` with identity maps leaves `translateSOForm` syntactically unchanged. -/
theorem translateSOForm_freshen_id (φ : SOFormula) (nextN nextS : Nat) (ρ L : Nat → Nat)
    (hN : φ.maxNumVar < nextN) (hS : φ.maxStrVar < nextS) :
    translateSOForm ρ L (φ.freshen id id nextN nextS).1 = translateSOForm ρ L φ := by
  rw [translateSOForm_freshen φ id id nextN nextS ρ ρ L L
    (fun y hy => by dsimp only [id]; omega) (fun _ _ => rfl)
    (fun X hX => by dsimp only [id]; omega) (fun _ _ => rfl),
    renameFVar_mapStrBitVar_id]

private theorem numTerm_hasStrVar_false_of_gt :
    ∀ (t : NumTerm) (X : Nat), numTermMaxStrVar t < X → t.hasStrVar X = false
  | .var _, _, _ | .zero, _, _ | .one, _, _ => rfl
  | .len Y, X, h => by
      simp only [numTermMaxStrVar] at h
      simp [NumTerm.hasStrVar, show Y ≠ X by omega]
  | .add t₁ t₂, X, h | .mul t₁ t₂, X, h => by
      simp only [numTermMaxStrVar, Nat.max_lt] at h
      simp [NumTerm.hasStrVar, numTerm_hasStrVar_false_of_gt t₁ X h.1,
        numTerm_hasStrVar_false_of_gt t₂ X h.2]

private theorem translateSOForm_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ (φ : SOFormula) (ρ L : Nat → Nat),
      φ.boundsGe (s.maxVar + 1) (numTermMaxStrVar s + 1) →
      translateSOForm ρ L (φ.substNumRaw x s) =
        translateSOForm (updateEnv ρ x (s.evalLen ρ L)) L φ
  | .s0 φ, ρ, L, _ => translateS0_substNum x s φ ρ L
  | .neg φ, ρ, L, h => congrArg QForm.neg (translateSOForm_substNumRaw x s φ ρ L h)
  | .and φ ψ, ρ, L, ⟨h1, h2⟩ => congrArg₂ QForm.and
      (translateSOForm_substNumRaw x s φ ρ L h1) (translateSOForm_substNumRaw x s ψ ρ L h2)
  | .or φ ψ, ρ, L, ⟨h1, h2⟩ => congrArg₂ QForm.or
      (translateSOForm_substNumRaw x s φ ρ L h1) (translateSOForm_substNumRaw x s ψ ρ L h2)
  | .imp φ ψ, ρ, L, ⟨h1, h2⟩ => congrArg₂ QForm.imp
      (translateSOForm_substNumRaw x s φ ρ L h1) (translateSOForm_substNumRaw x s ψ ρ L h2)
  | .bAll y b φ, ρ, L, ⟨hy, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, translateSOForm]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro k _
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte]
        rw [translateSOForm_substNumRaw x s φ (updateEnv ρ y k) L hφ,
          numTerm_evalLen_congr_num (updateEnv ρ y k) ρ L s (fun u hu => by
            simp [updateEnv, show u ≠ y by omega]),
          SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.evalLen ρ L) hyx]
  | .bEx y b φ, ρ, L, ⟨hy, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, translateSOForm]
      rw [NumTerm.evalLen_substNum]
      congr 1; apply List.map_congr_left; intro k _
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte]
        rw [translateSOForm_substNumRaw x s φ (updateEnv ρ y k) L hφ,
          numTerm_evalLen_congr_num (updateEnv ρ y k) ρ L s (fun u hu => by
            simp [updateEnv, show u ≠ y by omega]),
          SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.evalLen ρ L) hyx]
  | .exStr X t φ, ρ, L, ⟨hX, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, translateSOForm]
      rw [NumTerm.evalLen_substNum]
      congr 1
      rw [translateSOForm_substNumRaw x s φ ρ _ hφ,
        numTerm_evalLen_updateLen_unused X _ ρ L s (numTerm_hasStrVar_false_of_gt s X (by omega))]
  | .allStr X t φ, ρ, L, ⟨hX, hφ⟩ => by
      dsimp only [SOFormula.substNumRaw, translateSOForm]
      rw [NumTerm.evalLen_substNum]
      congr 1
      rw [translateSOForm_substNumRaw x s φ ρ _ hφ,
        numTerm_evalLen_updateLen_unused X _ ρ L s (numTerm_hasStrVar_false_of_gt s X (by omega))]

private theorem soFormula_boundsGe_mono {n₁ n₂ s₁ s₂ : Nat} (hn : n₁ ≤ n₂) (hs : s₁ ≤ s₂) :
    ∀ φ : SOFormula, φ.boundsGe n₂ s₂ → φ.boundsGe n₁ s₁
  | .s0 φ, h => boundVarsGe_mono hn φ h
  | .neg φ, h => soFormula_boundsGe_mono hn hs φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨soFormula_boundsGe_mono hn hs φ h1, soFormula_boundsGe_mono hn hs ψ h2⟩
  | .bAll _ _ φ, ⟨hy, hφ⟩ | .bEx _ _ φ, ⟨hy, hφ⟩ =>
      ⟨Nat.le_trans hn hy, soFormula_boundsGe_mono hn hs φ hφ⟩
  | .exStr _ _ φ, ⟨hX, hφ⟩ | .allStr _ _ φ, ⟨hX, hφ⟩ =>
      ⟨Nat.le_trans hs hX, soFormula_boundsGe_mono hn hs φ hφ⟩

private theorem soFormula_freshen_boundsGe :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
      (φ.freshen renN renS nextN nextS).1.boundsGe nextN nextS
  | .s0 φ, renN, renS, nextN, _ => (sigmaB0MapStr renS φ).freshen_boundVarsGe renN nextN
  | .neg φ, renN, renS, nextN, nextS => soFormula_freshen_boundsGe φ renN renS nextN nextS
  | .and φ ψ, renN, renS, nextN, nextS
  | .or φ ψ, renN, renS, nextN, nextS
  | .imp φ ψ, renN, renS, nextN, nextS => by
      have hle := translateSOForm_freshen.SOFormula.freshen_next_le φ renN renS nextN nextS
      let p₁ := φ.freshen renN renS nextN nextS
      exact ⟨soFormula_freshen_boundsGe φ renN renS nextN nextS,
        soFormula_boundsGe_mono hle.1 hle.2 _
          (soFormula_freshen_boundsGe ψ renN renS p₁.2.1 p₁.2.2)⟩
  | .bAll x _ φ, renN, renS, nextN, nextS
  | .bEx x _ φ, renN, renS, nextN, nextS =>
      ⟨Nat.le_refl nextN,
        soFormula_boundsGe_mono (Nat.le_succ nextN) (Nat.le_refl nextS) _
          (soFormula_freshen_boundsGe φ (updateEnv renN x nextN) renS (nextN + 1) nextS)⟩
  | .exStr X _ φ, renN, renS, nextN, nextS
  | .allStr X _ φ, renN, renS, nextN, nextS =>
      ⟨Nat.le_refl nextS,
        soFormula_boundsGe_mono (Nat.le_refl nextN) (Nat.le_succ nextS) _
          (soFormula_freshen_boundsGe φ renN (updateEnv renS X nextS) nextN (nextS + 1))⟩

/-- Exact syntactic equality for translating capture-free `SOFormula.substNum`. -/
theorem translateSOForm_substNum (x : Nat) (s : NumTerm) :
    ∀ (φ : SOFormula) (ρ L : Nat → Nat),
      translateSOForm ρ L (φ.substNum x s) =
        translateSOForm (updateEnv ρ x (s.evalLen ρ L)) L φ
  | .s0 φ, ρ, L => translateS0_substNum x s φ ρ L
  | .neg φ, ρ, L => congrArg QForm.neg (translateSOForm_substNum x s φ ρ L)
  | .and φ ψ, ρ, L => congrArg₂ QForm.and
      (translateSOForm_substNum x s φ ρ L) (translateSOForm_substNum x s ψ ρ L)
  | .or φ ψ, ρ, L => congrArg₂ QForm.or
      (translateSOForm_substNum x s φ ρ L) (translateSOForm_substNum x s ψ ρ L)
  | .imp φ ψ, ρ, L => congrArg₂ QForm.imp
      (translateSOForm_substNum x s φ ρ L) (translateSOForm_substNum x s ψ ρ L)
  | .bAll y b φ, ρ, L => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
        congr 1; apply List.map_congr_left; intro k _
        rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte]
        by_cases hys : y ≤ s.maxVar
        · simp only [hys, ↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
          let nextN := max φ.maxNumVar (max x (max y s.maxVar)) + 1
          let nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
          have hbv : (φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.boundsGe
              (s.maxVar + 1) (numTermMaxStrVar s + 1) :=
            soFormula_boundsGe_mono (by dsimp only [nextN]; omega) (by dsimp only [nextS]; omega) _
              (soFormula_freshen_boundsGe φ (updateEnv id y nextN) id (nextN + 1) nextS)
          congr 1; apply List.map_congr_left; intro k _
          rw [translateSOForm_substNumRaw x s _ (updateEnv ρ nextN k) L hbv]
          have hs_eq : s.evalLen (updateEnv ρ nextN k) L = s.evalLen ρ L :=
            numTerm_evalLen_congr_num _ _ L s fun u hu => by
              simp [updateEnv, show u ≠ nextN by dsimp only [nextN]; omega]
          rw [hs_eq]
          have hf := translateSOForm_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
            (updateEnv (updateEnv ρ x (s.evalLen ρ L)) y k)
            (updateEnv (updateEnv ρ nextN k) x (s.evalLen ρ L)) L L
            (fun u hu => by
              by_cases huy : u = y
              · subst huy; simp
              · simp only [updateEnv, huy, ↓reduceIte, id]; dsimp only [nextN]; omega)
            (fun u hu => by
              by_cases huy : u = y
              · subst huy
                simp only [updateEnv_same, updateEnv_ne _ _ (show nextN ≠ x by dsimp only [nextN]; omega)]
              · simp only [updateEnv, huy, ↓reduceIte, id]
                by_cases hux : u = x
                · subst hux; simp
                · simp only [hux, ↓reduceIte,
                    show u ≠ nextN by dsimp only [nextN]; omega])
            (fun U hU => by dsimp only [id, nextS]; omega)
            (fun _ _ => rfl)
          rwa [renameFVar_mapStrBitVar_id] at hf
        · simp only [hys, ↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
          congr 1; apply List.map_congr_left; intro k _
          rw [translateSOForm_substNum x s φ (updateEnv ρ y k) L,
            numTerm_evalLen_congr_num (updateEnv ρ y k) ρ L s (fun u hu => by
              simp [updateEnv, show u ≠ y by omega]),
            SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.evalLen ρ L) hyx]
  | .bEx y b φ, ρ, L => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
        congr 1; apply List.map_congr_left; intro k _
        rw [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte]
        by_cases hys : y ≤ s.maxVar
        · simp only [hys, ↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
          let nextN := max φ.maxNumVar (max x (max y s.maxVar)) + 1
          let nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
          have hbv : (φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.boundsGe
              (s.maxVar + 1) (numTermMaxStrVar s + 1) :=
            soFormula_boundsGe_mono (by dsimp only [nextN]; omega) (by dsimp only [nextS]; omega) _
              (soFormula_freshen_boundsGe φ (updateEnv id y nextN) id (nextN + 1) nextS)
          congr 1; apply List.map_congr_left; intro k _
          rw [translateSOForm_substNumRaw x s _ (updateEnv ρ nextN k) L hbv]
          have hs_eq : s.evalLen (updateEnv ρ nextN k) L = s.evalLen ρ L :=
            numTerm_evalLen_congr_num _ _ L s fun u hu => by
              simp [updateEnv, show u ≠ nextN by dsimp only [nextN]; omega]
          rw [hs_eq]
          have hf := translateSOForm_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
            (updateEnv (updateEnv ρ x (s.evalLen ρ L)) y k)
            (updateEnv (updateEnv ρ nextN k) x (s.evalLen ρ L)) L L
            (fun u hu => by
              by_cases huy : u = y
              · subst huy; simp
              · simp only [updateEnv, huy, ↓reduceIte, id]; dsimp only [nextN]; omega)
            (fun u hu => by
              by_cases huy : u = y
              · subst huy
                simp only [updateEnv_same, updateEnv_ne _ _ (show nextN ≠ x by dsimp only [nextN]; omega)]
              · simp only [updateEnv, huy, ↓reduceIte, id]
                by_cases hux : u = x
                · subst hux; simp
                · simp only [hux, ↓reduceIte,
                    show u ≠ nextN by dsimp only [nextN]; omega])
            (fun U hU => by dsimp only [id, nextS]; omega)
            (fun _ _ => rfl)
          rwa [renameFVar_mapStrBitVar_id] at hf
        · simp only [hys, ↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
          congr 1; apply List.map_congr_left; intro k _
          rw [translateSOForm_substNum x s φ (updateEnv ρ y k) L,
            numTerm_evalLen_congr_num (updateEnv ρ y k) ρ L s (fun u hu => by
              simp [updateEnv, show u ≠ y by omega]),
            SecondOrderPSpaceExpArith.updateEnv_comm ρ k (s.evalLen ρ L) hyx]
  | .exStr X t φ, ρ, L => by
      dsimp only [SOFormula.substNum]
      cases hXs : s.hasStrVar X with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
          congr 1
          rw [translateSOForm_substNum x s φ ρ _,
            numTerm_evalLen_updateLen_unused X _ ρ L s hXs]
      | true =>
          simp only [↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
          let nextN := max φ.maxNumVar (max x s.maxVar) + 1
          let nextS := max φ.maxStrVar (max X (numTermMaxStrVar s)) + 1
          set m := t.evalLen (updateEnv ρ x (s.evalLen ρ L)) L
          have hbv : (φ.freshen id (updateEnv id X nextS) nextN (nextS + 1)).1.boundsGe
              (s.maxVar + 1) (numTermMaxStrVar s + 1) :=
            soFormula_boundsGe_mono (by dsimp only [nextN]; omega) (by dsimp only [nextS]; omega) _
              (soFormula_freshen_boundsGe φ id (updateEnv id X nextS) nextN (nextS + 1))
          rw [translateSOForm_substNumRaw x s _ ρ (updateEnv L nextS m) hbv]
          have hs_eq : s.evalLen ρ (updateEnv L nextS m) = s.evalLen ρ L :=
            numTerm_evalLen_updateLen_unused nextS m ρ L s
              (numTerm_hasStrVar_false_of_gt s nextS (by dsimp only [nextS]; omega))
          rw [hs_eq]
          have hf := translateSOForm_freshen φ id (updateEnv id X nextS) nextN (nextS + 1)
            (updateEnv ρ x (s.evalLen ρ L)) (updateEnv ρ x (s.evalLen ρ L))
            (updateEnv L X m) (updateEnv L nextS m)
            (fun u hu => by dsimp only [id, nextN]; omega) (fun _ _ => rfl)
            (fun U hU => by
              by_cases hUX : U = X
              · subst hUX; simp
              · simp only [updateEnv, hUX, ↓reduceIte, id]; dsimp only [nextS]; omega)
            (fun U hU => by
              by_cases hUX : U = X
              · subst hUX; simp
              · simp only [updateEnv, hUX, ↓reduceIte, id,
                  show U ≠ nextS by dsimp only [nextS]; omega])
          rw [hf]
          have hblk := renameFVar_exBlockQ_eq id (mapStrBitVar (updateEnv id X nextS)) X nextS m
            (translateSOForm (updateEnv ρ x (s.evalLen ρ L)) (updateEnv L X m) φ)
            (fun j _ => by simp [mapStrBitVar_strBitVar, updateEnv])
            (fun u hu hne => by
              set p := unpairStrBitVar u
              have hu_eq : strBitVar p.1 p.2 = u := strBitVar_unpair u
              have hp1_ne : p.1 ≠ X := by
                intro hp1
                by_cases hlt : p.2 < m
                · exact hne p.2 hlt (by rw [← hu_eq, hp1])
                · have hgf := usesVarQ_translateSOForm_ge_len X p.2 φ
                    (updateEnv ρ x (s.evalLen ρ L)) (updateEnv L X m) (by simp [updateEnv, hlt])
                  have hu' : u = strBitVar X p.2 := by rw [← hp1, hu_eq]
                  rw [hu'] at hu
                  exact Bool.noConfusion (hgf.symm.trans hu)
              have hp1_le : p.1 ≤ φ.maxStrVar :=
                usesVarQ_translateSOForm_le_maxStrVar u φ _ _ hu
              refine ⟨?_, fun j _ => ?_⟩
              · dsimp only [mapStrBitVar]
                change strBitVar (updateEnv id X nextS p.1) p.2 = u
                simp only [updateEnv, hp1_ne, ↓reduceIte, id, hu_eq]
              · dsimp only [mapStrBitVar]
                change strBitVar (updateEnv id X nextS p.1) p.2 ≠ strBitVar nextS j
                simp only [updateEnv, hp1_ne, ↓reduceIte, id]
                intro heq; have h1 := (strBitVar_inj heq).1; dsimp only [nextS] at h1; omega)
          rw [hblk]; exact substFVar_id _
  | .allStr X t φ, ρ, L => by
      dsimp only [SOFormula.substNum]
      cases hXs : s.hasStrVar X with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
          congr 1
          rw [translateSOForm_substNum x s φ ρ _,
            numTerm_evalLen_updateLen_unused X _ ρ L s hXs]
      | true =>
          simp only [↓reduceIte, translateSOForm, NumTerm.evalLen_substNum]
          let nextN := max φ.maxNumVar (max x s.maxVar) + 1
          let nextS := max φ.maxStrVar (max X (numTermMaxStrVar s)) + 1
          set m := t.evalLen (updateEnv ρ x (s.evalLen ρ L)) L
          have hbv : (φ.freshen id (updateEnv id X nextS) nextN (nextS + 1)).1.boundsGe
              (s.maxVar + 1) (numTermMaxStrVar s + 1) :=
            soFormula_boundsGe_mono (by dsimp only [nextN]; omega) (by dsimp only [nextS]; omega) _
              (soFormula_freshen_boundsGe φ id (updateEnv id X nextS) nextN (nextS + 1))
          rw [translateSOForm_substNumRaw x s _ ρ (updateEnv L nextS m) hbv]
          have hs_eq : s.evalLen ρ (updateEnv L nextS m) = s.evalLen ρ L :=
            numTerm_evalLen_updateLen_unused nextS m ρ L s
              (numTerm_hasStrVar_false_of_gt s nextS (by dsimp only [nextS]; omega))
          rw [hs_eq]
          have hf := translateSOForm_freshen φ id (updateEnv id X nextS) nextN (nextS + 1)
            (updateEnv ρ x (s.evalLen ρ L)) (updateEnv ρ x (s.evalLen ρ L))
            (updateEnv L X m) (updateEnv L nextS m)
            (fun u hu => by dsimp only [id, nextN]; omega) (fun _ _ => rfl)
            (fun U hU => by
              by_cases hUX : U = X
              · subst hUX; simp
              · simp only [updateEnv, hUX, ↓reduceIte, id]; dsimp only [nextS]; omega)
            (fun U hU => by
              by_cases hUX : U = X
              · subst hUX; simp
              · simp only [updateEnv, hUX, ↓reduceIte, id,
                  show U ≠ nextS by dsimp only [nextS]; omega])
          rw [hf]
          have hblk := renameFVar_allBlockQ_eq id (mapStrBitVar (updateEnv id X nextS)) X nextS m
            (translateSOForm (updateEnv ρ x (s.evalLen ρ L)) (updateEnv L X m) φ)
            (fun j _ => by simp [mapStrBitVar_strBitVar, updateEnv])
            (fun u hu hne => by
              set p := unpairStrBitVar u
              have hu_eq : strBitVar p.1 p.2 = u := strBitVar_unpair u
              have hp1_ne : p.1 ≠ X := by
                intro hp1
                by_cases hlt : p.2 < m
                · exact hne p.2 hlt (by rw [← hu_eq, hp1])
                · have hgf := usesVarQ_translateSOForm_ge_len X p.2 φ
                    (updateEnv ρ x (s.evalLen ρ L)) (updateEnv L X m) (by simp [updateEnv, hlt])
                  have hu' : u = strBitVar X p.2 := by rw [← hp1, hu_eq]
                  rw [hu'] at hu
                  exact Bool.noConfusion (hgf.symm.trans hu)
              have hp1_le : p.1 ≤ φ.maxStrVar :=
                usesVarQ_translateSOForm_le_maxStrVar u φ _ _ hu
              refine ⟨?_, fun j _ => ?_⟩
              · dsimp only [mapStrBitVar]
                change strBitVar (updateEnv id X nextS p.1) p.2 = u
                simp only [updateEnv, hp1_ne, ↓reduceIte, id, hu_eq]
              · dsimp only [mapStrBitVar]
                change strBitVar (updateEnv id X nextS p.1) p.2 ≠ strBitVar nextS j
                simp only [updateEnv, hp1_ne, ↓reduceIte, id]
                intro heq; have h1 := (strBitVar_inj heq).1; dsimp only [nextS] at h1; omega)
          rw [hblk]; exact substFVar_id _

private theorem numTerm_evalLen_renameStr (Y Z : Nat) (ρ L : Nat → Nat) :
    ∀ t : NumTerm, (numTermRenameStr Y Z t).evalLen ρ L = t.evalLen ρ (updateEnv L Y (L Z))
  | .var _ | .zero | .one => rfl
  | .len W => by
      dsimp only [numTermRenameStr, NumTerm.evalLen, updateEnv]
      by_cases hWY : W = Y <;> simp [hWY]
  | .add t₁ t₂ => by
      dsimp only [numTermRenameStr, NumTerm.evalLen]
      rw [numTerm_evalLen_renameStr Y Z ρ L t₁, numTerm_evalLen_renameStr Y Z ρ L t₂]
  | .mul t₁ t₂ => by
      dsimp only [numTermRenameStr, NumTerm.evalLen]
      rw [numTerm_evalLen_renameStr Y Z ρ L t₁, numTerm_evalLen_renameStr Y Z ρ L t₂]

/-- Exact syntactic translation of `sigmaB0RenameStr Y Z` via `substBlockMap`. -/
theorem translateS0_renameStr (Y Z : Nat) :
    ∀ (φ : SigmaB0Form) (ρ L : Nat → Nat),
      translateS0 ρ L (sigmaB0RenameStr Y Z φ) =
        substFVar (substBlockMap Y (L Z) fun j => .fvar (strBitVar Z j))
          (translateS0 ρ (updateEnv L Y (L Z)) φ)
  | .eq t₁ t₂, ρ, L => by
      dsimp only [sigmaB0RenameStr, translateS0]
      rw [numTerm_evalLen_renameStr Y Z ρ L t₁, numTerm_evalLen_renameStr Y Z ρ L t₂]
      cases decide (t₁.evalLen ρ (updateEnv L Y (L Z)) = t₂.evalLen ρ (updateEnv L Y (L Z))) <;> rfl
  | .le t₁ t₂, ρ, L => by
      dsimp only [sigmaB0RenameStr, translateS0]
      rw [numTerm_evalLen_renameStr Y Z ρ L t₁, numTerm_evalLen_renameStr Y Z ρ L t₂]
      cases decide (t₁.evalLen ρ (updateEnv L Y (L Z)) ≤ t₂.evalLen ρ (updateEnv L Y (L Z))) <;> rfl
  | .lt t₁ t₂, ρ, L => by
      dsimp only [sigmaB0RenameStr, translateS0]
      rw [numTerm_evalLen_renameStr Y Z ρ L t₁, numTerm_evalLen_renameStr Y Z ρ L t₂]
      cases decide (t₁.evalLen ρ (updateEnv L Y (L Z)) < t₂.evalLen ρ (updateEnv L Y (L Z))) <;> rfl
  | .mem t W, ρ, L => by
      dsimp only [sigmaB0RenameStr, translateS0]
      rw [numTerm_evalLen_renameStr Y Z ρ L t]
      by_cases hWY : W = Y
      · subst hWY
        simp only [↓reduceIte, updateEnv_same]
        by_cases hlt : t.evalLen ρ (updateEnv L W (L Z)) < L Z
        · simp [hlt, substFVar, substBlockMap_same]
        · simp [hlt, substFVar]
      · simp only [hWY, ↓reduceIte, updateEnv_ne _ _ hWY]
        by_cases hlt : t.evalLen ρ (updateEnv L Y (L Z)) < L W
        · simp only [hlt, ↓reduceIte, substFVar]
          rw [substBlockMap_other Y (L Z) _ (strBitVar W _)
            (fun j _ heq => hWY (strBitVar_inj heq).1)]
        · simp [hlt, substFVar]
  | .const b, _, _ => by cases b <;> rfl
  | .neg φ, ρ, L => congrArg QForm.neg (translateS0_renameStr Y Z φ ρ L)
  | .and φ ψ, ρ, L => congrArg₂ QForm.and
      (translateS0_renameStr Y Z φ ρ L) (translateS0_renameStr Y Z ψ ρ L)
  | .or φ ψ, ρ, L => congrArg₂ QForm.or
      (translateS0_renameStr Y Z φ ρ L) (translateS0_renameStr Y Z ψ ρ L)
  | .bAll x b φ, ρ, L => by
      dsimp only [sigmaB0RenameStr, translateS0]
      rw [numTerm_evalLen_renameStr Y Z ρ L b, substFVar_qConj, List.map_map]
      congr 1; apply List.map_congr_left; intro k _
      exact translateS0_renameStr Y Z φ (updateEnv ρ x k) L
  | .bEx x b φ, ρ, L => by
      dsimp only [sigmaB0RenameStr, translateS0]
      rw [numTerm_evalLen_renameStr Y Z ρ L b, substFVar_qDisj, List.map_map]
      congr 1; apply List.map_congr_left; intro k _
      exact translateS0_renameStr Y Z φ (updateEnv ρ x k) L

private theorem substBlockMap_self_eq (Y : Nat) :
    ∀ (m q : Nat), substBlockMap Y m (fun j => .fvar (strBitVar Y j)) q = .fvar q
  | 0, _ => rfl
  | m + 1, q => by
      dsimp only [substBlockMap]
      by_cases h : q = strBitVar Y m
      · subst h; simp
      · simp only [h, ↓reduceIte]; exact substBlockMap_self_eq Y m q

private theorem numTermRenameStr_self (Y : Nat) :
    ∀ t : NumTerm, numTermRenameStr Y Y t = t
  | .var _ | .zero | .one => rfl
  | .len W => by dsimp only [numTermRenameStr]; by_cases h : W = Y <;> simp [h]
  | .add t₁ t₂ => congrArg₂ NumTerm.add (numTermRenameStr_self Y t₁) (numTermRenameStr_self Y t₂)
  | .mul t₁ t₂ => congrArg₂ NumTerm.mul (numTermRenameStr_self Y t₁) (numTermRenameStr_self Y t₂)

private theorem sigmaB0RenameStr_self (Y : Nat) :
    ∀ φ : SigmaB0Form, sigmaB0RenameStr Y Y φ = φ
  | .eq t₁ t₂ => congrArg₂ SigmaB0Form.eq (numTermRenameStr_self Y t₁) (numTermRenameStr_self Y t₂)
  | .le t₁ t₂ => congrArg₂ SigmaB0Form.le (numTermRenameStr_self Y t₁) (numTermRenameStr_self Y t₂)
  | .lt t₁ t₂ => congrArg₂ SigmaB0Form.lt (numTermRenameStr_self Y t₁) (numTermRenameStr_self Y t₂)
  | .mem t W => by
      dsimp only [sigmaB0RenameStr]
      rw [numTermRenameStr_self Y t]; by_cases h : W = Y <;> simp [h]
  | .const _ => rfl
  | .neg φ => congrArg SigmaB0Form.neg (sigmaB0RenameStr_self Y φ)
  | .and φ ψ => congrArg₂ SigmaB0Form.and (sigmaB0RenameStr_self Y φ) (sigmaB0RenameStr_self Y ψ)
  | .or φ ψ => congrArg₂ SigmaB0Form.or (sigmaB0RenameStr_self Y φ) (sigmaB0RenameStr_self Y ψ)
  | .bAll x b φ => congrArg₂ (SigmaB0Form.bAll x)
      (numTermRenameStr_self Y b) (sigmaB0RenameStr_self Y φ)
  | .bEx x b φ => congrArg₂ (SigmaB0Form.bEx x)
      (numTermRenameStr_self Y b) (sigmaB0RenameStr_self Y φ)

private theorem soFormula_renameStr_self (Y : Nat) :
    ∀ φ : SOFormula, φ.renameStr Y Y = φ
  | .s0 φ => congrArg SOFormula.s0 (sigmaB0RenameStr_self Y φ)
  | .neg φ => congrArg SOFormula.neg (soFormula_renameStr_self Y φ)
  | .and φ ψ => congrArg₂ SOFormula.and (soFormula_renameStr_self Y φ) (soFormula_renameStr_self Y ψ)
  | .or φ ψ => congrArg₂ SOFormula.or (soFormula_renameStr_self Y φ) (soFormula_renameStr_self Y ψ)
  | .imp φ ψ => congrArg₂ SOFormula.imp (soFormula_renameStr_self Y φ) (soFormula_renameStr_self Y ψ)
  | .bAll x b φ => congrArg₂ (SOFormula.bAll x)
      (numTermRenameStr_self Y b) (soFormula_renameStr_self Y φ)
  | .bEx x b φ => congrArg₂ (SOFormula.bEx x)
      (numTermRenameStr_self Y b) (soFormula_renameStr_self Y φ)
  | .exStr W t φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTermRenameStr_self Y t]
      by_cases h : W = Y <;> simp [h, soFormula_renameStr_self Y φ]
  | .allStr W t φ => by
      dsimp only [SOFormula.renameStr]
      rw [numTermRenameStr_self Y t]
      by_cases h : W = Y <;> simp [h, soFormula_renameStr_self Y φ]

/-- Exact syntactic translation of `SOFormula.renameStr Y Z` via `substBlockMap`, whenever
`Z = Y` or `Z` does not occur as a bound string quantifier in `φ`. -/
theorem translateSOForm_renameStr (Y Z : Nat) :
    ∀ (φ : SOFormula) (ρ L : Nat → Nat),
      (Z = Y ∨ φ.hasBoundStrVar Z = false) →
      translateSOForm ρ L (φ.renameStr Y Z) =
        substFVar (substBlockMap Y (L Z) fun j => .fvar (strBitVar Z j))
          (translateSOForm ρ (updateEnv L Y (L Z)) φ) := by
  intro φ ρ L hZ
  by_cases hZY : Z = Y
  · subst hZY
    have hL : updateEnv L Z (L Z) = L := by
      funext U; by_cases h : U = Z <;> simp [updateEnv, h]
    rw [soFormula_renameStr_self, hL]
    symm
    calc
      substFVar (substBlockMap Z (L Z) fun j => .fvar (strBitVar Z j)) (translateSOForm ρ L φ)
          = substFVar QForm.fvar (translateSOForm ρ L φ) :=
            substFVar_congr _ fun q _ => substBlockMap_self_eq Z (L Z) q
      _ = translateSOForm ρ L φ := substFVar_id _
  · have hnb : φ.hasBoundStrVar Z = false := hZ.resolve_left hZY
    clear hZ
    induction φ generalizing ρ L with
    | s0 φ₀ => exact translateS0_renameStr Y Z φ₀ ρ L
    | neg φ ih => exact congrArg QForm.neg (ih ρ L hnb)
    | and φ ψ ih1 ih2 =>
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hnb
        exact congrArg₂ QForm.and (ih1 ρ L hnb.1) (ih2 ρ L hnb.2)
    | or φ ψ ih1 ih2 =>
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hnb
        exact congrArg₂ QForm.or (ih1 ρ L hnb.1) (ih2 ρ L hnb.2)
    | imp φ ψ ih1 ih2 =>
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hnb
        exact congrArg₂ QForm.imp (ih1 ρ L hnb.1) (ih2 ρ L hnb.2)
    | bAll x b φ ih =>
        dsimp only [SOFormula.renameStr, translateSOForm]
        rw [numTerm_evalLen_renameStr Y Z ρ L b, substFVar_qConj, List.map_map]
        congr 1; apply List.map_congr_left; intro k _
        exact ih (updateEnv ρ x k) L hnb
    | bEx x b φ ih =>
        dsimp only [SOFormula.renameStr, translateSOForm]
        rw [numTerm_evalLen_renameStr Y Z ρ L b, substFVar_qDisj, List.map_map]
        congr 1; apply List.map_congr_left; intro k _
        exact ih (updateEnv ρ x k) L hnb
    | exStr W t φ ih =>
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnb
        dsimp only [SOFormula.renameStr, translateSOForm]
        rw [numTerm_evalLen_renameStr Y Z ρ L t]
        set m₀ := t.evalLen ρ (updateEnv L Y (L Z))
        by_cases hWY : W = Y
        · subst hWY
          simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
          symm
          calc
            substFVar (substBlockMap W (L Z) fun j => .fvar (strBitVar Z j))
                (exBlockQ W m₀ (translateSOForm ρ (updateEnv L W m₀) φ))
              = substFVar QForm.fvar (exBlockQ W m₀ (translateSOForm ρ (updateEnv L W m₀) φ)) := by
                  refine substFVar_congr _ fun q hq => ?_
                  rw [usesVarQ_exBlockQ] at hq
                  by_cases hex : ∃ j, j < m₀ ∧ q = strBitVar W j
                  · simp only [hex, ↓reduceIte] at hq; exact Bool.noConfusion hq
                  · simp only [hex, ↓reduceIte] at hq
                    apply substBlockMap_other W (L Z) _ q
                    intro j _ hqW
                    have hge : ¬ j < m₀ := fun hj => hex ⟨j, hj, hqW⟩
                    have hf := usesVarQ_translateSOForm_ge_len W j φ ρ (updateEnv L W m₀)
                      (by simp [updateEnv, hge])
                    rw [← hqW] at hf; exact Bool.noConfusion (hf.symm.trans hq)
            _ = exBlockQ W m₀ (translateSOForm ρ (updateEnv L W m₀) φ) := substFVar_id _
        · simp only [hWY, ↓reduceIte]
          rw [substFVar_exBlockQ W m₀ (substBlockMap Y (L Z) fun j => .fvar (strBitVar Z j)) _
            (fun u hu _ k _ => by
              by_cases hex : ∃ j, j < L Z ∧ u = strBitVar Y j
              · rcases hex with ⟨j, hj, rfl⟩
                rw [substBlockMap_same Y (L Z) _ j hj]
                simp only [usesVarQ, decide_eq_false_iff_not]
                intro heq; exact hnb.1 (strBitVar_inj heq).1.symm
              · rw [substBlockMap_other Y (L Z) _ u (fun j hj h => hex ⟨j, hj, h⟩)]
                simp only [usesVarQ, decide_eq_false_iff_not]
                intro heq; exact hu k ‹_› heq)]
          congr 1
          have hLcomm : updateEnv (updateEnv L Y (L Z)) W m₀ =
              updateEnv (updateEnv L W m₀) Y (updateEnv L W m₀ Z) := by
            rw [updateEnv_ne L m₀ (Ne.symm hnb.1),
              SecondOrderPSpaceExpArith.updateEnv_comm L (L Z) m₀ (Ne.symm hWY)]
          rw [hLcomm, ih ρ (updateEnv L W m₀) hnb.2]
          apply substFVar_congr; intro q _
          rw [updateEnv_ne L m₀ (Ne.symm hnb.1)]
          split_ifs with hex
          · rcases hex with ⟨j, _, rfl⟩
            exact substBlockMap_other Y (L Z) _ (strBitVar W j)
              (fun _ _ heq => hWY (strBitVar_inj heq).1)
          · rfl
    | allStr W t φ ih =>
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnb
        dsimp only [SOFormula.renameStr, translateSOForm]
        rw [numTerm_evalLen_renameStr Y Z ρ L t]
        set m₀ := t.evalLen ρ (updateEnv L Y (L Z))
        by_cases hWY : W = Y
        · subst hWY
          simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
          symm
          calc
            substFVar (substBlockMap W (L Z) fun j => .fvar (strBitVar Z j))
                (allBlockQ W m₀ (translateSOForm ρ (updateEnv L W m₀) φ))
              = substFVar QForm.fvar (allBlockQ W m₀ (translateSOForm ρ (updateEnv L W m₀) φ)) := by
                  refine substFVar_congr _ fun q hq => ?_
                  rw [usesVarQ_allBlockQ] at hq
                  by_cases hex : ∃ j, j < m₀ ∧ q = strBitVar W j
                  · simp only [hex, ↓reduceIte] at hq; exact Bool.noConfusion hq
                  · simp only [hex, ↓reduceIte] at hq
                    apply substBlockMap_other W (L Z) _ q
                    intro j _ hqW
                    have hge : ¬ j < m₀ := fun hj => hex ⟨j, hj, hqW⟩
                    have hf := usesVarQ_translateSOForm_ge_len W j φ ρ (updateEnv L W m₀)
                      (by simp [updateEnv, hge])
                    rw [← hqW] at hf; exact Bool.noConfusion (hf.symm.trans hq)
            _ = allBlockQ W m₀ (translateSOForm ρ (updateEnv L W m₀) φ) := substFVar_id _
        · simp only [hWY, ↓reduceIte]
          rw [substFVar_allBlockQ W m₀ (substBlockMap Y (L Z) fun j => .fvar (strBitVar Z j)) _
            (fun u hu _ k _ => by
              by_cases hex : ∃ j, j < L Z ∧ u = strBitVar Y j
              · rcases hex with ⟨j, hj, rfl⟩
                rw [substBlockMap_same Y (L Z) _ j hj]
                simp only [usesVarQ, decide_eq_false_iff_not]
                intro heq; exact hnb.1 (strBitVar_inj heq).1.symm
              · rw [substBlockMap_other Y (L Z) _ u (fun j hj h => hex ⟨j, hj, h⟩)]
                simp only [usesVarQ, decide_eq_false_iff_not]
                intro heq; exact hu k ‹_› heq)]
          congr 1
          have hLcomm : updateEnv (updateEnv L Y (L Z)) W m₀ =
              updateEnv (updateEnv L W m₀) Y (updateEnv L W m₀ Z) := by
            rw [updateEnv_ne L m₀ (Ne.symm hnb.1),
              SecondOrderPSpaceExpArith.updateEnv_comm L (L Z) m₀ (Ne.symm hWY)]
          rw [hLcomm, ih ρ (updateEnv L W m₀) hnb.2]
          apply substFVar_congr; intro q _
          rw [updateEnv_ne L m₀ (Ne.symm hnb.1)]
          split_ifs with hex
          · rcases hex with ⟨j, _, rfl⟩
            exact substBlockMap_other Y (L Z) _ (strBitVar W j)
              (fun _ _ heq => hWY (strBitVar_inj heq).1)
          · rfl

end PNP.SecondOrderPHHierarchy

