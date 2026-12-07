/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SoftLinearLogicComplete

/-!
# Soft Linear Logic (`SLL2`) Polynomial Payload Invariants & Preorder Polish Token Calculus

This choice-free module (`[propext, Quot.sound]` only) provides the syntactic foundation for
**Theorem 3 (Soundness, Lafont 2004)** in `PNP.SoftLinearLogicSound`:

1. **Polynomial Payload and Weight Invariants (Section 1):** `maxNat`, `maxNat_le_of_closed`,
   `sllSteps_maxRank_le`, `lafontWeight_promoted_poly`, and `sllPotential_promoted_poly`.
2. **Unchecked Leftmost-Outermost Reducer (Section 2):** `rawContractRoot?`, `rawNextStep`,
   typing soundness `rawNextStep_sound`, and normal-form completeness `rawNextStep_none_isNormal`.
3. **Preorder Polish Token Calculus (Section 3):** Flat token representation `SLLTok`, `toToks`,
   adjacent-token redex contraction `contractHeadToks`, single-step scanner `stepRawToks`,
   and stream word decoder `decodeWordToks`, with exact simulation proofs on `toToks t`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SoftLinearLogic

/-! ## Section 1: Polynomial Size and Payload Invariants Along `SLLSteps` -/

mutual
/-- Maximum natural-number payload (de Bruijn index, multiplexing rank, or list arity) appearing
anywhere inside an `SLL2` term `t`. -/
def maxNat : SLLTerm → Nat
  | .var i => i
  | .unitVal => 0
  | .letUnit t u => Nat.max (maxNat t) (maxNat u)
  | .lam u => maxNat u
  | .app u v => Nat.max (maxNat u) (maxNat v)
  | .pair u v => Nat.max (maxNat u) (maxNat v)
  | .letPair t u => Nat.max (maxNat t) (maxNat u)
  | .inl t => maxNat t
  | .inr t => maxNat t
  | .caseSum env t u₁ u₂ =>
      Nat.max env.length (Nat.max (maxNatList env)
        (Nat.max (maxNat t) (Nat.max (maxNat u₁) (maxNat u₂))))
  | .tLam u => maxNat u
  | .tApp u => maxNat u
  | .promote args v => Nat.max args.length (Nat.max (maxNatList args) (maxNat v))
  | .letBang r z u => Nat.max r (Nat.max (maxNat z) (maxNat u))

/-- Maximum natural-number payload appearing across a list of `SLL2` terms. -/
def maxNatList : List SLLTerm → Nat
  | [] => 0
  | t :: ts => Nat.max (maxNat t) (maxNatList ts)
end

/-- Every `SLL2` term has size at least `1`. -/
theorem termSize_pos (t : SLLTerm) : 1 ≤ termSize t := by
  cases t <;> simp [termSize]

private theorem list_length_le_termSizeList : ∀ ts : List SLLTerm, ts.length ≤ termSizeList ts
  | [] => Nat.le_refl 0
  | t :: ts => by
      have h1 : 1 ≤ termSize t := termSize_pos t
      have h2 := list_length_le_termSizeList ts
      simp only [List.length_cons, termSizeList]; omega

private theorem maxNat_le_of_closedAt_all :
    (∀ t : SLLTerm, ∀ b : Nat, closedAt b t = true →
      maxNat t ≤ b + termSize t * (maxRank t + 2)) ∧
    (∀ ts : List SLLTerm, ∀ b : Nat, closedAtList b ts = true →
      maxNatList ts ≤ b + termSizeList ts * (maxRankList ts + 2)) := by
  have hun : ∀ {s r S R b m : Nat}, m ≤ b + s * (r + 2) → s ≤ S → r ≤ R → m ≤ b + S * (R + 2) := by
    intro s r S R b m h hs hr; exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul hs (by omega)) b)
  have hshift : ∀ {s r S R d : Nat}, d ≤ R + 2 → 1 + s ≤ S → r ≤ R → d + s * (r + 2) ≤ S * (R + 2) := by
    intro s r S R d hd hs hr
    have h1 := Nat.mul_le_mul_left s (show r + 2 ≤ R + 2 by omega)
    have h2 := Nat.mul_le_mul_right (R + 2) hs; rw [Nat.add_mul, Nat.one_mul] at h2; omega
  refine SLLTerm.inductWithList
    (P := fun t => ∀ b, closedAt b t = true → maxNat t ≤ b + termSize t * (maxRank t + 2))
    (Q := fun ts => ∀ b, closedAtList b ts = true → maxNatList ts ≤ b + termSizeList ts * (maxRankList ts + 2))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x b h; simp only [closedAt, decide_eq_true_eq] at h; simp only [maxNat]; omega
  · intro b _; simp [maxNat]
  · intro t u iht ihu b h; simp only [closedAt, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨hun (iht b h.1) (by simp [termSize]; omega) (by simp [maxRank]),
      hun (ihu b h.2) (by simp [termSize]; omega) (by simp [maxRank])⟩
  · intro u ihu b h
    have h1 := ihu (b + 1) h
    have h2 := hshift (s := termSize u) (r := maxRank u) (S := termSize (.lam u)) (R := maxRank (.lam u))
      (d := 1) (by omega) (by simp [termSize]; omega) (Nat.le_refl _)
    simp only [maxNat]; omega
  · intro u v ihu ihv b h; simp only [closedAt, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨hun (ihu b h.1) (by simp [termSize]; omega) (by simp [maxRank]),
      hun (ihv b h.2) (by simp [termSize]; omega) (by simp [maxRank])⟩
  · intro u v ihu ihv b h; simp only [closedAt, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨hun (ihu b h.1) (by simp [termSize]; omega) (by simp [maxRank]),
      hun (ihv b h.2) (by simp [termSize]; omega) (by simp [maxRank])⟩
  · intro t u iht ihu b h; simp only [closedAt, Bool.and_eq_true] at h
    have h2 := hshift (s := termSize u) (r := maxRank u) (S := termSize (.letPair t u)) (R := maxRank (.letPair t u))
      (d := 2) (by omega) (by simp [termSize]; omega) (by simp [maxRank])
    exact Nat.max_le.mpr ⟨hun (iht b h.1) (by simp [termSize]; omega) (by simp [maxRank]),
      by have := ihu (b + 2) h.2; omega⟩
  · intro t iht b h; exact hun (iht b h) (by simp [termSize]) (by simp [maxRank])
  · intro t iht b h; exact hun (iht b h) (by simp [termSize]) (by simp [maxRank])
  · intro env t u₁ u₂ ihe iht ih1 ih2 b h
    simp only [closedAt, Bool.and_eq_true] at h; rcases h with ⟨⟨⟨he, ht⟩, h1⟩, h2⟩
    let S := termSize (.caseSum env t u₁ u₂); let R := maxRank (.caseSum env t u₁ u₂)
    have hlen : env.length ≤ termSizeList env := list_length_le_termSizeList env
    have hbr : ∀ u, termSize u + (1 + termSizeList env) ≤ S → maxRank u ≤ R →
        maxNat u ≤ env.length + 1 + termSize u * (maxRank u + 2) → maxNat u ≤ b + S * (R + 2) := by
      intro u hs hr hu
      have hsub := Nat.mul_le_mul_left (termSize u) (show maxRank u + 2 ≤ R + 2 by omega)
      have hmul := Nat.mul_le_mul_right (R + 2) hs; rw [Nat.add_mul] at hmul
      have h1e : env.length + 1 ≤ (1 + termSizeList env) * (R + 2) :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (1 + termSizeList env) (Nat.succ_pos _))
      omega
    have hlen_le : env.length ≤ b + S * (R + 2) :=
      Nat.le_trans (by dsimp only [S]; simp [termSize]; omega)
        (Nat.le_trans (Nat.le_mul_of_pos_right S (Nat.succ_pos _)) (Nat.le_add_left _ b))
    simp only [maxNat]; change Nat.max _ (Nat.max _ (Nat.max _ (Nat.max _ _))) ≤ b + S * (R + 2)
    refine Nat.max_le.mpr ⟨hlen_le, Nat.max_le.mpr ⟨hun (ihe b he) (by dsimp only [S]; simp [termSize]; omega)
      (by dsimp only [R]; simp [maxRank]), Nat.max_le.mpr ⟨hun (iht b ht) (by dsimp only [S]; simp [termSize]; omega)
      (by dsimp only [R]; simp [maxRank]), Nat.max_le.mpr
      ⟨hbr u₁ (by dsimp only [S]; simp [termSize]; omega) (by dsimp only [R]; simp [maxRank]) (ih1 _ h1),
       hbr u₂ (by dsimp only [S]; simp [termSize]; omega) (by dsimp only [R]; simp [maxRank]) (ih2 _ h2)⟩⟩⟩⟩
  · intro u ihu b h; exact hun (ihu b h) (by simp [termSize]) (by simp [maxRank])
  · intro u ihu b h; exact hun (ihu b h) (by simp [termSize]) (by simp [maxRank])
  · intro args v iha ihv b h; simp only [closedAt, Bool.and_eq_true] at h
    let S := termSize (.promote args v); let R := maxRank (.promote args v)
    have hlen := list_length_le_termSizeList args
    have hmv : args.length + termSize v * (maxRank v + 2) ≤ S * (R + 2) := by
      have hsub := Nat.mul_le_mul_left (termSize v) (show maxRank v + 2 ≤ R + 2 by dsimp only [R]; simp [maxRank])
      have hmul := Nat.mul_le_mul_right (R + 2)
        (show termSizeList args + termSize v ≤ S by dsimp only [S]; simp [termSize])
      rw [Nat.add_mul] at hmul
      have hla : args.length ≤ termSizeList args * (R + 2) :=
        Nat.le_trans hlen (Nat.le_mul_of_pos_right (termSizeList args) (Nat.succ_pos _))
      omega
    have hlen_le : args.length ≤ b + S * (R + 2) :=
      Nat.le_trans (by dsimp only [S]; simp [termSize]; omega)
        (Nat.le_trans (Nat.le_mul_of_pos_right S (Nat.succ_pos _)) (Nat.le_add_left _ b))
    simp only [maxNat]; change Nat.max _ (Nat.max _ _) ≤ b + S * (R + 2)
    exact Nat.max_le.mpr ⟨hlen_le, Nat.max_le.mpr ⟨hun (iha b h.1) (by dsimp only [S]; simp [termSize]; omega)
      (by dsimp only [R]; simp [maxRank]), by have := ihv args.length h.2; omega⟩⟩
  · intro r z u ihz ihu b h; simp only [closedAt, Bool.and_eq_true] at h
    let S := termSize (.letBang r z u); let R := maxRank (.letBang r z u)
    have hr_le : r ≤ R := by dsimp only [R]; simp [maxRank]
    have hrz : r ≤ S * (R + 2) := Nat.le_trans (by omega) (Nat.mul_le_mul_right (R + 2) (termSize_pos _))
    have hmu := hshift (s := termSize u) (r := maxRank u) (S := S) (R := R) (d := r)
      (by omega) (by dsimp only [S]; simp [termSize]; omega) (by dsimp only [R]; simp [maxRank])
    simp only [maxNat]; change Nat.max _ (Nat.max _ _) ≤ b + S * (R + 2)
    exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨hun (ihz b h.1) (by dsimp only [S]; simp [termSize]; omega)
      (by dsimp only [R]; simp [maxRank]), by have := ihu (b + r) h.2; omega⟩⟩
  · intro b _; simp [maxNatList]
  · intro t ts iht ihts b h; simp only [closedAtList, Bool.and_eq_true] at h
    exact Nat.max_le.mpr ⟨hun (iht b h.1) (by simp [termSizeList]) (by simp [maxRankList]),
      hun (ihts b h.2) (by simp [termSizeList]) (by simp [maxRankList])⟩

/-- For any closed `SLL2` term `t`, every natural-number payload in `t` is bounded by
`termSize t * (maxRank t + 2)`. -/
theorem maxNat_le_of_closed {t : SLLTerm} (hc : closedAt 0 t = true) :
    maxNat t ≤ termSize t * (maxRank t + 2) := by
  simpa using maxNat_le_of_closedAt_all.1 t 0 hc

/-- Multi-step reduction `SLLSteps` never increases `maxRank`. -/
theorem sllSteps_maxRank_le {t t' : SLLTerm} {n : Nat} (hs : SLLSteps t n t') :
    maxRank t' ≤ maxRank t := by
  induction hs with
  | refl => exact Nat.le_refl _
  | step h _ ih => exact Nat.le_trans ih (sllStep_maxRank_le.1 h)

/-- Polynomial Lafont weight bound on `.app P (promoteWordSLL m w)`. -/
theorem lafontWeight_promoted_poly (P : SLLTerm) (m : Nat) :
    let D := Nat.max (boxDepth P) (m + 1)
    ∃ C : Nat, ∀ w : SLLWord,
      lafontWeight (.app P (promoteWordSLL m w)) ≤ C * (w.length + 1) ^ D := by
  intro D
  let kP := maxRank P + 1
  let C0 := 2 * termSize P * kP ^ D + (2 * m + 40) * kP ^ D
  refine ⟨C0, fun w => ?_⟩
  let n1 := w.length + 1
  have hn1 : 1 ≤ n1 := Nat.succ_pos _
  let k := maxRank (.app P (promoteWordSLL m w))
  let K := Nat.max k 1
  have hK : 1 ≤ K := Nat.le_max_right k 1
  have hprom_rank : ∀ j : Nat, maxRank (promoteWordSLL j w) = maxRank (churchWordRaw w) ∧
      boxDepth (promoteWordSLL j w) = j ∧ termSize (promoteWordSLL j w) ≤ j + termSize (churchWordRaw w) := by
    intro j; induction j with
    | zero => exact ⟨rfl, (churchWordRaw_metrics w 0).1, by simp [promoteWordSLL]⟩
    | succ j ih =>
        exact ⟨by simp [promoteWordSLL, maxRank, maxRankList, ih.1],
          by simp [promoteWordSLL, boxDepth, boxDepthList, ih.2.1],
          by simp only [promoteWordSLL, termSize, termSizeList]; omega⟩
  obtain ⟨_, hrank_w, _⟩ := churchWordRaw_metrics w k
  have hk_le : K ≤ kP * n1 := by
    have h1 : k ≤ maxRank P + w.length := by
      have hm : maxRank (promoteWordSLL m w) ≤ w.length := (hprom_rank m).1 ▸ hrank_w
      exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_trans hm (Nat.le_add_left _ _)⟩
    have hw_le : w.length ≤ kP * w.length :=
      Nat.le_trans (by omega) (Nat.mul_le_mul_right w.length (Nat.succ_pos (maxRank P)))
    dsimp only [K, kP, n1] at hw_le ⊢
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  have hpow_le : ∀ {a b : Nat}, a ≤ b → ∀ e : Nat, a ^ e ≤ b ^ e := by
    intro a b hab e; induction e with
    | zero => exact Nat.le_refl 1
    | succ e ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih hab
  have hpow_mono : ∀ {e₁ e₂ : Nat}, e₁ ≤ e₂ → K ^ e₁ ≤ K ^ e₂ := fun he =>
    Nat.pow_le_pow_right hK he
  have hP_wt : lafontWeightAt k P ≤ 2 * termSize P * kP ^ D * n1 ^ D := by
    have hexp := (lafontWeightAt_le_exp_boxDepth k).1 P
    have hbd : boxDepth P ≤ D := Nat.le_max_left _ _
    have hpow : K ^ boxDepth P ≤ kP ^ D * n1 ^ D := by
      rw [← Nat.mul_pow]
      exact Nat.le_trans (hpow_mono hbd) (hpow_le hk_le D)
    have hmul := Nat.mul_le_mul_left (2 * termSize P) hpow
    rw [← Nat.mul_assoc] at hmul
    dsimp only [K] at hexp hmul ⊢
    omega
  have hw_sz : termSize (churchWordRaw w) ≤ 3 * (w.length + 6) + 1 := by
    have h1 := (termSize_le_lafontWeightAt 0).1 (churchWordRaw w)
    have h2 := (churchWordRaw_metrics w 0).2.2
    omega
  have hpw_wt : lafontWeightAt k (promoteWordSLL m w) + 1 ≤ (2 * m + 40) * kP ^ D * n1 ^ D := by
    have hexp := (lafontWeightAt_le_exp_boxDepth k).1 (promoteWordSLL m w)
    have hbd : boxDepth (promoteWordSLL m w) = m := (hprom_rank m).2.1
    have hmD : m + 1 ≤ D := Nat.le_max_right _ _
    have hKm : K ^ m ≤ kP ^ m * n1 ^ m := by
      rw [← Nat.mul_pow]; exact hpow_le hk_le m
    have hkP_pos : 1 ≤ kP := Nat.succ_pos _
    have hkP_m : kP ^ m ≤ kP ^ D := Nat.pow_le_pow_right hkP_pos (by omega)
    have hn1_m1 : n1 * n1 ^ m ≤ n1 ^ D := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right hn1 hmD
    have hts2 : 2 * termSize (promoteWordSLL m w) + 1 ≤ (2 * m + 40) * n1 := by
      have htsm := (hprom_rank m).2.2
      dsimp only [n1]; nlinarith
    have h4 : (2 * termSize (promoteWordSLL m w) + 1) * K ^ m ≤ (2 * m + 40) * kP ^ D * n1 ^ D := by
      calc (2 * termSize (promoteWordSLL m w) + 1) * K ^ m
          ≤ ((2 * m + 40) * n1) * (kP ^ m * n1 ^ m) := Nat.mul_le_mul hts2 hKm
        _ = (2 * m + 40) * kP ^ m * (n1 * n1 ^ m) := by ring
        _ ≤ (2 * m + 40) * kP ^ D * n1 ^ D :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hkP_m) hn1_m1
    have hKm1 : 1 ≤ K ^ m := Nat.one_le_pow _ _ hK
    rw [hbd] at hexp
    change lafontWeightAt k (promoteWordSLL m w) + 1 ≤ _
    rw [Nat.add_mul, Nat.one_mul] at h4
    dsimp only [K] at h4 hKm1
    omega
  change lafontWeightAt k P + lafontWeightAt k (promoteWordSLL m w) + 1 ≤ C0 * n1 ^ D
  dsimp only [C0]
  rw [Nat.add_mul]
  omega

/-- Polynomial potential bound `sllPotential (.app P (promoteWordSLL m w)) ≤ C * (|w| + 1) ^ (3 * D)`. -/
theorem sllPotential_promoted_poly (P : SLLTerm) (m : Nat) :
    let D := Nat.max (boxDepth P) (m + 1)
    ∃ C : Nat, ∀ w : SLLWord,
      sllPotential (.app P (promoteWordSLL m w)) ≤ C * (w.length + 1) ^ (3 * D) := by
  intro D
  obtain ⟨C0, hC0⟩ := lafontWeight_promoted_poly P m
  refine ⟨(3 * C0 + 2) ^ 3, fun w => ?_⟩
  let n1 := w.length + 1
  have hp1 : 1 ≤ n1 ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hlin : 3 * lafontWeight (.app P (promoteWordSLL m w)) + 2 ≤ (3 * C0 + 2) * n1 ^ D := by
    have h3 : 3 * lafontWeight (.app P (promoteWordSLL m w)) ≤ 3 * C0 * n1 ^ D := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 (hC0 w)
    rw [Nat.add_mul]; omega
  have hpow : ∀ {a b : Nat}, a ≤ b → a ^ 3 ≤ b ^ 3 := fun hab => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul hab hab) hab
  have hcub := Nat.le_trans (sllPotential_le_cube _) (hpow hlin)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm D 3] at hcub
  exact hcub

/-! ## Section 2: Unchecked Preorder Reducer `rawNextStep` and Typing Soundness -/

/-- Unchecked root-level redex contraction matching all 9 `SLLStep` root rules without runtime
linearity or closedness checks. -/
def rawContractRoot? : SLLTerm → Option SLLTerm
  | .letUnit .unitVal u => some u
  | .app (.lam u) v => some (subst1 v u)
  | .letPair (.pair v₁ v₂) u => some (subst2 v₁ v₂ u)
  | .caseSum env (.inl v) u₁ _ => some (substCase v env u₁)
  | .caseSum env (.inr v) _ u₂ => some (substCase v env u₂)
  | .tApp (.tLam u) => some u
  | .letBang r (.promote args v) u => some (reduceBang r args v u)
  | .app (.letBang r z u) v => some (.letBang r z (.app u (rename (· + r) v)))
  | .letPair (.letBang r z u) w => some (.letBang r z (.letPair u (rename (liftRen 2 (· + r)) w)))
  | _ => none

private def rawStepOr2 {α β γ : Type} (f : α → γ) (g : β → γ) (oa : Option α) (ob : Option β) : Option γ :=
  match oa with | some a => some (f a) | none => ob.map g

mutual
/-- Unchecked leftmost-outermost single-step reducer matching preorder Polish traversal order
(visiting `caseSum`'s scrutinee `t` before its shared environment `env`). -/
def rawNextStep (t : SLLTerm) : Option SLLTerm :=
  match rawContractRoot? t with
  | some t' => some t'
  | none =>
      match t with
      | .var _ | .unitVal => none
      | .letUnit a b => rawStepOr2 (fun a' => .letUnit a' b) (fun b' => .letUnit a b')
          (rawNextStep a) (rawNextStep b)
      | .lam u => (rawNextStep u).map .lam
      | .app u v => rawStepOr2 (fun u' => .app u' v) (fun v' => .app u v')
          (rawNextStep u) (rawNextStep v)
      | .pair u v => rawStepOr2 (fun u' => .pair u' v) (fun v' => .pair u v')
          (rawNextStep u) (rawNextStep v)
      | .letPair a b => rawStepOr2 (fun a' => .letPair a' b) (fun b' => .letPair a b')
          (rawNextStep a) (rawNextStep b)
      | .inl u => (rawNextStep u).map .inl
      | .inr u => (rawNextStep u).map .inr
      | .caseSum env s u₁ u₂ =>
          match rawNextStep s with
          | some s' => some (.caseSum env s' u₁ u₂)
          | none =>
              match rawNextStepList env with
              | some env' => some (.caseSum env' s u₁ u₂)
              | none => rawStepOr2 (fun u₁' => .caseSum env s u₁' u₂) (fun u₂' => .caseSum env s u₁ u₂')
                  (rawNextStep u₁) (rawNextStep u₂)
      | .tLam u => (rawNextStep u).map .tLam
      | .tApp u => (rawNextStep u).map .tApp
      | .promote args v =>
          rawStepOr2 (fun args' => .promote args' v) (fun v' => .promote args v')
            (rawNextStepList args) (rawNextStep v)
      | .letBang r z u =>
          rawStepOr2 (fun z' => .letBang r z' u) (fun u' => .letBang r z u')
            (rawNextStep z) (rawNextStep u)

/-- Unchecked leftmost single-step reducer on a list of `SLLTerm`s. -/
def rawNextStepList : List SLLTerm → Option (List SLLTerm)
  | [] => none
  | t :: ts => rawStepOr2 (fun t' => t' :: ts) (fun ts' => t :: ts') (rawNextStep t) (rawNextStepList ts)
end

private theorem hasTypeList_length_eq {Γ : LinCtx} {ts : List SLLTerm} {As : List SLLTy}
    (h : HasTypeList Γ ts As) : ts.length = As.length := by
  cases h with
  | nil _ => rfl
  | cons _ _ htl => exact congrArg Nat.succ (hasTypeList_length_eq htl)

private theorem rawContractRoot_sound {Γ : LinCtx} {t t' : SLLTerm} {A : SLLTy}
    (ht : HasType Γ t A) (h : rawContractRoot? t = some t') : SLLStep t t' := by
  cases t with
  | letUnit a u =>
      cases a <;> simp [rawContractRoot?] at h
      subst h; exact .betaUnit
  | app u v =>
      cases u <;> simp [rawContractRoot?] at h
      · subst h
        cases ht with | lolliE _ hlam _ =>
        cases hlam with | lolliI hu =>
        exact .betaLam (hasType_occCount_le_one hu 0)
      · subst h; exact .commBangApp
  | letPair a u =>
      cases a <;> simp [rawContractRoot?] at h
      · subst h
        cases ht with | tensorE _ _ hu =>
        exact .betaPair (hasType_occCount_le_one hu 0) (hasType_occCount_le_one hu 1)
      · subst h; exact .commBangPair
  | caseSum env s u₁ u₂ =>
      cases s <;> simp [rawContractRoot?] at h
      · subst h
        cases ht with | oplusE _ _ henv hu₁ _ =>
        have hcl := (hasType_occCount_and_closed.1 hu₁).2
        simp only [List.length_cons, List.length_map] at hcl
        rw [← hasTypeList_length_eq henv] at hcl
        exact .betaInl (hasType_occCount_le_one hu₁ 0) (fun i _ => hasType_occCount_le_one hu₁ (i + 1)) hcl
      · subst h
        cases ht with | oplusE _ _ henv _ hu₂ =>
        have hcl := (hasType_occCount_and_closed.1 hu₂).2
        simp only [List.length_cons, List.length_map] at hcl
        rw [← hasTypeList_length_eq henv] at hcl
        exact .betaInr (hasType_occCount_le_one hu₂ 0) (fun i _ => hasType_occCount_le_one hu₂ (i + 1)) hcl
  | tApp u =>
      cases u <;> simp [rawContractRoot?] at h
      subst h; exact .betaTy
  | letBang r z u =>
      cases z <;> simp [rawContractRoot?] at h
      subst h
      cases ht with | multiplex _ _ hprom hu =>
      cases hprom with | softProm hargs hv =>
      have hlen : _ = _ := hasTypeList_length_eq hargs
      simp only [List.length_map] at hlen
      have hcl := (hasType_occCount_and_closed.1 hv).2
      simp only [List.length_map] at hcl
      rw [← hlen] at hcl
      exact .betaBang (fun j _ => hasType_occCount_le_one hu j) hcl
  | _ => simp [rawContractRoot?] at h

/-- On any well-typed term `HasType Γ t A`, `rawNextStep t = some t'` witnesses `SLLStep t t'`. -/
theorem rawNextStep_sound :
    (∀ t, ∀ {Γ t' A}, HasType Γ t A → rawNextStep t = some t' → SLLStep t t') ∧
    (∀ ts, ∀ {Γ ts' As}, HasTypeList Γ ts As → rawNextStepList ts = some ts' → SLLStepList ts ts') := by
  have hstep2 : ∀ {α β γ : Type} {f1 : α → γ} {f2 : β → γ} {o1 : Option α} {o2 : Option β} {z : γ},
      rawStepOr2 f1 f2 o1 o2 = some z → (∃ a, o1 = some a ∧ z = f1 a) ∨ (∃ b, o2 = some b ∧ z = f2 b) := by
    intro α β γ f1 f2 o1 o2 z h
    cases o1 with
    | some a => simp [rawStepOr2] at h; exact Or.inl ⟨a, rfl, h.symm⟩
    | none => simp only [rawStepOr2, Option.map_eq_some_iff] at h; rcases h with ⟨b, hb, rfl⟩; exact Or.inr ⟨b, hb, rfl⟩
  refine SLLTerm.inductWithList
    (P := fun t => ∀ {Γ t' A}, HasType Γ t A → rawNextStep t = some t' → SLLStep t t')
    (Q := fun ts => ∀ {Γ ts' As}, HasTypeList Γ ts As → rawNextStepList ts = some ts' → SLLStepList ts ts')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ h; simp [rawNextStep, rawContractRoot?] at h
  · intro _ _ _ _ h; simp [rawNextStep, rawContractRoot?] at h
  · intro a b iha ihb _ _ _ ht h; rw [rawNextStep] at h
    cases hr : rawContractRoot? (.letUnit a b) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound ht hr
    | none =>
        simp only [hr] at h; cases ht with | unitE _ ha hb =>
        rcases hstep2 h with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
        · exact .stepLetUnitL (iha ha ha')
        · exact .stepLetUnitR (ihb hb hb')
  · intro u ihu _ _ _ ht h; rw [rawNextStep] at h; simp only [rawContractRoot?, Option.map_eq_some_iff] at h
    rcases h with ⟨u', hu', rfl⟩; cases ht with | lolliI hu => exact .stepLam (ihu hu hu')
  · intro u v ihu ihv _ _ _ ht h; rw [rawNextStep] at h
    cases hr : rawContractRoot? (.app u v) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound ht hr
    | none =>
        simp only [hr] at h; cases ht with | lolliE _ hu hv =>
        rcases hstep2 h with ⟨u', hu', rfl⟩ | ⟨v', hv', rfl⟩
        · exact .stepAppL (ihu hu hu')
        · exact .stepAppR (ihv hv hv')
  · intro u v ihu ihv _ _ _ ht h; rw [rawNextStep] at h; simp only [rawContractRoot?] at h
    cases ht with | tensorI _ hu hv =>
    rcases hstep2 h with ⟨u', hu', rfl⟩ | ⟨v', hv', rfl⟩
    · exact .stepPairL (ihu hu hu')
    · exact .stepPairR (ihv hv hv')
  · intro a b iha ihb _ _ _ ht h; rw [rawNextStep] at h
    cases hr : rawContractRoot? (.letPair a b) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound ht hr
    | none =>
        simp only [hr] at h; cases ht with | tensorE _ ha hb =>
        rcases hstep2 h with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
        · exact .stepLetPairL (iha ha ha')
        · exact .stepLetPairR (ihb hb hb')
  · intro u ihu _ _ _ ht h; rw [rawNextStep] at h; simp only [rawContractRoot?, Option.map_eq_some_iff] at h
    rcases h with ⟨u', hu', rfl⟩; cases ht with | oplusIL hu => exact .stepInl (ihu hu hu')
  · intro u ihu _ _ _ ht h; rw [rawNextStep] at h; simp only [rawContractRoot?, Option.map_eq_some_iff] at h
    rcases h with ⟨u', hu', rfl⟩; cases ht with | oplusIR hu => exact .stepInr (ihu hu hu')
  · intro env s u₁ u₂ ihe ihs ih1 ih2 _ _ _ ht h; rw [rawNextStep] at h
    cases hr : rawContractRoot? (.caseSum env s u₁ u₂) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound ht hr
    | none =>
        simp only [hr] at h; cases ht with | oplusE _ hs henv hu₁ hu₂ =>
        cases hs' : rawNextStep s with
        | some s' => simp [hs'] at h; subst h; exact .stepCaseScrut (ihs hs hs')
        | none =>
            simp only [hs'] at h
            cases he' : rawNextStepList env with
            | some env' => simp [he'] at h; subst h; exact .stepCaseEnv (ihe henv he')
            | none =>
                simp only [he'] at h
                rcases hstep2 h with ⟨u₁', h1', rfl⟩ | ⟨u₂', h2', rfl⟩
                · exact .stepCaseL (ih1 hu₁ h1')
                · exact .stepCaseR (ih2 hu₂ h2')
  · intro u ihu _ _ _ ht h; rw [rawNextStep] at h; simp only [rawContractRoot?, Option.map_eq_some_iff] at h
    rcases h with ⟨u', hu', rfl⟩; cases ht with | forallI hu => exact .stepTLam (ihu hu hu')
  · intro u ihu _ _ _ ht h; rw [rawNextStep] at h
    cases hr : rawContractRoot? (.tApp u) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound ht hr
    | none =>
        simp only [hr, Option.map_eq_some_iff] at h
        rcases h with ⟨u', hu', rfl⟩; cases ht with | forallE _ hu => exact .stepTApp (ihu hu hu')
  · intro args v iha ihv _ _ _ ht h; rw [rawNextStep] at h; simp only [rawContractRoot?] at h
    cases ht with | softProm hargs hv =>
    rcases hstep2 h with ⟨args', ha', rfl⟩ | ⟨v', hv', rfl⟩
    · exact .stepPromoteArgs (iha hargs ha')
    · exact .stepPromoteBody (ihv hv hv')
  · intro r z u ihz ihu _ _ _ ht h; rw [rawNextStep] at h
    cases hr : rawContractRoot? (.letBang r z u) with
    | some r' => simp [hr] at h; subst h; exact rawContractRoot_sound ht hr
    | none =>
        simp only [hr] at h; cases ht with | multiplex _ _ hz hu =>
        rcases hstep2 h with ⟨z', hz', rfl⟩ | ⟨u', hu', rfl⟩
        · exact .stepBangScrut (ihz hz hz')
        · exact .stepBangBody (ihu hu hu')
  · intro _ _ _ _ h; simp [rawNextStepList] at h
  · intro t ts iht ihts _ _ _ ht h; rw [rawNextStepList] at h
    cases ht with | cons _ h1 h2 =>
    rcases hstep2 h with ⟨t', ht', rfl⟩ | ⟨ts'', hts'', rfl⟩
    · exact .head (iht h1 ht')
    · exact .tail (ihts h2 hts'')

/-- Whenever `rawNextStep t = none`, the term `t` is in normal form (`IsNormal t`). -/
theorem rawNextStep_none_isNormal :
    (∀ t t', SLLStep t t' → rawNextStep t ≠ none) ∧
    (∀ ts ts', SLLStepList ts ts' → rawNextStepList ts ≠ none) := by
  refine SLLStep.inductWithList
    (P := fun t _ _ => rawNextStep t ≠ none)
    (Q := fun ts _ _ => rawNextStepList ts ≠ none)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; simp [rawNextStep, rawContractRoot?]
  · intro _ _ _; simp [rawNextStep, rawContractRoot?]
  · intro _ _ _ _ _; simp [rawNextStep, rawContractRoot?]
  · intro _ _ _ _ _ _ _; simp [rawNextStep, rawContractRoot?]
  · intro _ _ _ _ _ _ _; simp [rawNextStep, rawContractRoot?]
  · intro _; simp [rawNextStep, rawContractRoot?]
  · intro _ _ _ _ _ _; simp [rawNextStep, rawContractRoot?]
  · intro _ _ _ _; simp [rawNextStep, rawContractRoot?]
  · intro _ _ _ _; simp [rawNextStep, rawContractRoot?]
  · intro t _ u _ ih; rw [rawNextStep]; cases rawContractRoot? (.letUnit t u) <;> [skip; simp]
    cases h : rawNextStep t <;> [exact absurd h ih; simp [rawStepOr2]]
  · intro t u _ _ ih; rw [rawNextStep]; cases rawContractRoot? (.letUnit t u) <;> [skip; simp]
    cases rawNextStep t <;> [cases h : rawNextStep u <;> [exact absurd h ih; simp [rawStepOr2]]; simp [rawStepOr2]]
  · intro u _ _ ih; rw [rawNextStep]; simp only [rawContractRoot?]
    cases h : rawNextStep u <;> [exact absurd h ih; simp]
  · intro u _ v _ ih; rw [rawNextStep]; cases rawContractRoot? (.app u v) <;> [skip; simp]
    cases h : rawNextStep u <;> [exact absurd h ih; simp [rawStepOr2]]
  · intro u v _ _ ih; rw [rawNextStep]; cases rawContractRoot? (.app u v) <;> [skip; simp]
    cases rawNextStep u <;> [cases h : rawNextStep v <;> [exact absurd h ih; simp [rawStepOr2]]; simp [rawStepOr2]]
  · intro u _ v _ ih; rw [rawNextStep]; simp only [rawContractRoot?]
    cases h : rawNextStep u <;> [exact absurd h ih; simp [rawStepOr2]]
  · intro u v _ _ ih; rw [rawNextStep]; simp only [rawContractRoot?]
    cases rawNextStep u <;> [cases h : rawNextStep v <;> [exact absurd h ih; simp [rawStepOr2]]; simp [rawStepOr2]]
  · intro t _ u _ ih; rw [rawNextStep]; cases rawContractRoot? (.letPair t u) <;> [skip; simp]
    cases h : rawNextStep t <;> [exact absurd h ih; simp [rawStepOr2]]
  · intro t u _ _ ih; rw [rawNextStep]; cases rawContractRoot? (.letPair t u) <;> [skip; simp]
    cases rawNextStep t <;> [cases h : rawNextStep u <;> [exact absurd h ih; simp [rawStepOr2]]; simp [rawStepOr2]]
  · intro u _ _ ih; rw [rawNextStep]; simp only [rawContractRoot?]
    cases h : rawNextStep u <;> [exact absurd h ih; simp]
  · intro u _ _ ih; rw [rawNextStep]; simp only [rawContractRoot?]
    cases h : rawNextStep u <;> [exact absurd h ih; simp]
  · intro env _ s u₁ u₂ _ ih; rw [rawNextStep]; cases rawContractRoot? (.caseSum env s u₁ u₂) <;> [skip; simp]
    cases rawNextStep s <;> [cases h : rawNextStepList env <;> [exact absurd h ih; simp]; simp]
  · intro env s _ u₁ u₂ _ ih; rw [rawNextStep]; cases rawContractRoot? (.caseSum env s u₁ u₂) <;> [skip; simp]
    cases h : rawNextStep s <;> [exact absurd h ih; simp]
  · intro env s u₁ _ u₂ _ ih; rw [rawNextStep]; cases rawContractRoot? (.caseSum env s u₁ u₂) <;> [skip; simp]
    cases rawNextStep s <;> [cases rawNextStepList env <;> [cases h : rawNextStep u₁ <;> [exact absurd h ih;
      simp [rawStepOr2]]; simp]; simp]
  · intro env s u₁ u₂ _ _ ih; rw [rawNextStep]; cases rawContractRoot? (.caseSum env s u₁ u₂) <;> [skip; simp]
    cases rawNextStep s <;> [cases rawNextStepList env <;> [cases rawNextStep u₁ <;> [cases h : rawNextStep u₂ <;>
      [exact absurd h ih; simp [rawStepOr2]]; simp [rawStepOr2]]; simp]; simp]
  · intro u _ _ ih; rw [rawNextStep]; simp only [rawContractRoot?]
    cases h : rawNextStep u <;> [exact absurd h ih; simp]
  · intro u _ _ ih; rw [rawNextStep]; cases rawContractRoot? (.tApp u) <;> [skip; simp]
    cases h : rawNextStep u <;> [exact absurd h ih; simp]
  · intro args _ v _ ih; rw [rawNextStep]; simp only [rawContractRoot?]
    cases h : rawNextStepList args <;> [exact absurd h ih; simp [rawStepOr2]]
  · intro args v _ _ ih; rw [rawNextStep]; simp only [rawContractRoot?]
    cases rawNextStepList args <;> [cases h : rawNextStep v <;> [exact absurd h ih; simp [rawStepOr2]];
      simp [rawStepOr2]]
  · intro r z _ u _ ih; rw [rawNextStep]; cases rawContractRoot? (.letBang r z u) <;> [skip; simp]
    cases h : rawNextStep z <;> [exact absurd h ih; simp [rawStepOr2]]
  · intro r z u _ _ ih; rw [rawNextStep]; cases rawContractRoot? (.letBang r z u) <;> [skip; simp]
    cases rawNextStep z <;> [cases h : rawNextStep u <;> [exact absurd h ih; simp [rawStepOr2]]; simp [rawStepOr2]]
  · intro t _ ts _ ih; rw [rawNextStepList]; cases h : rawNextStep t <;> [exact absurd h ih; simp [rawStepOr2]]
  · intro t ts _ _ ih; rw [rawNextStepList]
    cases rawNextStep t <;> [cases h : rawNextStepList ts <;> [exact absurd h ih; simp [rawStepOr2]]; simp [rawStepOr2]]

/-! ## Section 3: Preorder Polish Token Calculus and Exact Equivalence with `rawNextStep` -/

/-- Preorder Polish token alphabet for `SLL2` terms (14 constructors; `caseSum` places its
scrutinee immediately after the token so every `SLLStep` root redex is an adjacent token pair). -/
inductive SLLTok where
  | var (i : Nat)
  | unitVal
  | letUnit
  | lam
  | app
  | pair
  | letPair
  | inl
  | inr
  | caseSum (m : Nat)
  | tLam
  | tApp
  | promote (m : Nat)
  | letBang (r : Nat)
  deriving DecidableEq

/-- Number of immediate child subterms following `tok` in preorder Polish serialization. -/
def SLLTok.arity : SLLTok → Nat
  | .var _ | .unitVal => 0
  | .lam | .inl | .inr | .tLam | .tApp => 1
  | .letUnit | .app | .pair | .letPair | .letBang _ => 2
  | .promote m => m + 1
  | .caseSum m => m + 3

/-- Natural-number payload of a token (`0` for payload-free constructors). -/
def SLLTok.payload : SLLTok → Nat
  | .var i => i
  | .caseSum m => m
  | .promote m => m
  | .letBang r => r
  | _ => 0

mutual
/-- Preorder Polish serialization of an `SLL2` term (`caseSum` serializes `scrut` first). -/
def toToks : SLLTerm → List SLLTok
  | .var i => [.var i]
  | .unitVal => [.unitVal]
  | .letUnit a b => .letUnit :: (toToks a ++ toToks b)
  | .lam u => .lam :: toToks u
  | .app u v => .app :: (toToks u ++ toToks v)
  | .pair u v => .pair :: (toToks u ++ toToks v)
  | .letPair a b => .letPair :: (toToks a ++ toToks b)
  | .inl u => .inl :: toToks u
  | .inr u => .inr :: toToks u
  | .caseSum env s u₁ u₂ => .caseSum env.length :: (toToks s ++ toToksList env ++ toToks u₁ ++ toToks u₂)
  | .tLam u => .tLam :: toToks u
  | .tApp u => .tApp :: toToks u
  | .promote args v => .promote args.length :: (toToksList args ++ toToks v)
  | .letBang r z u => .letBang r :: (toToks z ++ toToks u)

/-- Concatenated preorder Polish serialization of a list of `SLL2` terms. -/
def toToksList : List SLLTerm → List SLLTok
  | [] => []
  | t :: ts => toToks t ++ toToksList ts
end

/-- Preorder token length equals `termSize` (and `termSizeList`). -/
theorem toToks_length_all :
    (∀ t : SLLTerm, (toToks t).length = termSize t) ∧
    (∀ ts : List SLLTerm, (toToksList ts).length = termSizeList ts) := by
  refine SLLTerm.inductWithList
    (P := fun t => (toToks t).length = termSize t)
    (Q := fun ts => (toToksList ts).length = termSizeList ts)
    (fun _ => rfl) rfl
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2])
    (fun _ h1 => by simp [toToks, termSize, h1])
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2])
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2])
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2])
    (fun _ h1 => by simp [toToks, termSize, h1])
    (fun _ h1 => by simp [toToks, termSize, h1])
    (fun _ _ _ _ he hs h1 h2 => by simp [toToks, termSize, he, hs, h1, h2]; omega)
    (fun _ h1 => by simp [toToks, termSize, h1])
    (fun _ h1 => by simp [toToks, termSize, h1])
    (fun _ _ ha hv => by simp [toToks, termSize, ha, hv])
    (fun _ _ _ hz hu => by simp [toToks, termSize, hz, hu])
    rfl
    (fun _ _ h1 h2 => by simp [toToksList, termSizeList, h1, h2])

/-- Every token payload in `toToks t` (resp. `toToksList ts`) is bounded by `maxNat t` (resp. `maxNatList ts`). -/
theorem toToks_payload_le_all :
    (∀ t : SLLTerm, ∀ tok ∈ toToks t, tok.payload ≤ maxNat t) ∧
    (∀ ts : List SLLTerm, ∀ tok ∈ toToksList ts, tok.payload ≤ maxNatList ts) := by
  have hun : ∀ {m : Nat} {ts : List SLLTok} {tok0 : SLLTok}, tok0.payload = 0 →
      (∀ tok ∈ ts, tok.payload ≤ m) → ∀ tok ∈ tok0 :: ts, tok.payload ≤ m := fun h0 h tok hm => by
    rcases List.mem_cons.mp hm with rfl | hm; omega; exact h tok hm
  have hbin : ∀ {m₁ m₂ : Nat} {t₁ t₂ : List SLLTok} {tok0 : SLLTok}, tok0.payload = 0 →
      (∀ tok ∈ t₁, tok.payload ≤ m₁) → (∀ tok ∈ t₂, tok.payload ≤ m₂) →
      ∀ tok ∈ tok0 :: (t₁ ++ t₂), tok.payload ≤ Nat.max m₁ m₂ := fun h0 h1 h2 tok hm => by
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | h | h
    · omega
    · exact Nat.le_trans (h1 _ h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (h2 _ h) (Nat.le_max_right _ _)
  refine SLLTerm.inductWithList
    (P := fun t => ∀ tok ∈ toToks t, tok.payload ≤ maxNat t)
    (Q := fun ts => ∀ tok ∈ toToksList ts, tok.payload ≤ maxNatList ts)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x tok h; simp [toToks] at h; subst h; exact Nat.le_refl _
  · intro tok h; simp [toToks] at h; subst h; exact Nat.le_refl _
  · exact fun _ _ ha hb => hbin rfl ha hb
  · exact fun _ hu => hun rfl hu
  · exact fun _ _ hu hv => hbin rfl hu hv
  · exact fun _ _ hu hv => hbin rfl hu hv
  · exact fun _ _ ha hb => hbin rfl ha hb
  · exact fun _ hu => hun rfl hu
  · exact fun _ hu => hun rfl hu
  · intro env s u₁ u₂ he hs h1 h2 tok h; simp only [toToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | (((h | h) | h) | h)
    · simp [SLLTok.payload, maxNat]
    · have := hs _ h; simp [maxNat]; omega
    · have := he _ h; simp [maxNat]; omega
    · have := h1 _ h; simp [maxNat]; omega
    · have := h2 _ h; simp [maxNat]; omega
  · exact fun _ hu => hun rfl hu
  · exact fun _ hu => hun rfl hu
  · intro args v ha hv tok h; simp only [toToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · simp [SLLTok.payload, maxNat]
    · have := ha _ h; simp [maxNat]; omega
    · have := hv _ h; simp [maxNat]; omega
  · intro r z u hz hu tok h; simp only [toToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · simp [SLLTok.payload, maxNat]
    · have := hz _ h; simp [maxNat]; omega
    · have := hu _ h; simp [maxNat]; omega
  · intro _ h; simp [toToksList] at h
  · intro t ts ht hts tok h; simp only [toToksList, List.mem_append] at h
    rcases h with h | h
    · exact Nat.le_trans (ht _ h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hts _ h) (Nat.le_max_right _ _)

/-- Fuel-bounded single-step state transition for splitting `need` complete preorder subtrees. -/
def splitTokStep (st : Nat × List SLLTok × List SLLTok) : Nat × List SLLTok × List SLLTok :=
  match st.1, st.2.2 with
  | 0, _ => st
  | _ + 1, [] => st
  | need + 1, tok :: rem => (need + tok.arity, tok :: st.2.1, rem)

/-- Split one complete preorder subtree from `ts`, returning `(subtree, remainder)`. -/
def splitSubtree (ts : List SLLTok) : List SLLTok × List SLLTok :=
  let res := Nat.iterate splitTokStep ts.length (1, [], ts)
  (res.2.1.reverse, res.2.2)

/-- `splitTokStep` is a no-op once the required subtree counter reaches `0`. -/
theorem splitTokStep_zero (revAcc rem : List SLLTok) :
    ∀ n : Nat, Nat.iterate splitTokStep n (0, revAcc, rem) = (0, revAcc, rem)
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact splitTokStep_zero revAcc rem n

/-- Exact subtree-splitting invariant for `splitTokStep` on `toToks t` and `toToksList ts`. -/
theorem splitTokStep_iter_toToks_all :
    (∀ t : SLLTerm, ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToks t).length (need + 1, revAcc, toToks t ++ suf) =
        (need, (toToks t).reverse ++ revAcc, suf)) ∧
    (∀ ts : List SLLTerm, ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToksList ts).length (need + ts.length, revAcc, toToksList ts ++ suf) =
        (need, (toToksList ts).reverse ++ revAcc, suf)) := by
  have hun : ∀ (tok : SLLTok) {body : List SLLTok}, tok.arity = 1 →
      (∀ need revAcc suf, Nat.iterate splitTokStep body.length (need + 1, revAcc, body ++ suf) =
        (need, body.reverse ++ revAcc, suf)) →
      ∀ need revAcc suf, Nat.iterate splitTokStep (tok :: body).length (need + 1, revAcc, (tok :: body) ++ suf) =
        (need, (tok :: body).reverse ++ revAcc, suf) := by
    intro tok body har ih need revAcc suf
    simp only [List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [splitTokStep]; rw [har, ih need (tok :: revAcc) suf]; simp
  have hbin : ∀ (tok : SLLTok) {ta tb : List SLLTok}, tok.arity = 2 →
      (∀ need revAcc suf, Nat.iterate splitTokStep ta.length (need + 1, revAcc, ta ++ suf) =
        (need, ta.reverse ++ revAcc, suf)) →
      (∀ need revAcc suf, Nat.iterate splitTokStep tb.length (need + 1, revAcc, tb ++ suf) =
        (need, tb.reverse ++ revAcc, suf)) →
      ∀ need revAcc suf, Nat.iterate splitTokStep (tok :: (ta ++ tb)).length
        (need + 1, revAcc, (tok :: (ta ++ tb)) ++ suf) = (need, (tok :: (ta ++ tb)).reverse ++ revAcc, suf) := by
    intro tok ta tb har iha ihb need revAcc suf
    simp only [List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [splitTokStep]; rw [har, Nat.add_comm ta.length,
      Function.iterate_add_apply, show need + 2 = (need + 1) + 1 by omega,
      iha (need + 1) (tok :: revAcc) (tb ++ suf), ihb need (ta.reverse ++ tok :: revAcc) suf]; simp
  refine SLLTerm.inductWithList
    (P := fun t => ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToks t).length (need + 1, revAcc, toToks t ++ suf) =
        (need, (toToks t).reverse ++ revAcc, suf))
    (Q := fun ts => ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToksList ts).length (need + ts.length, revAcc, toToksList ts ++ suf) =
        (need, (toToksList ts).reverse ++ revAcc, suf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; rfl
  · intro _ _ _; rfl
  · exact fun _ _ iha ihb => hbin .letUnit rfl iha ihb
  · exact fun _ ihu => hun .lam rfl ihu
  · exact fun _ _ ihu ihv => hbin .app rfl ihu ihv
  · exact fun _ _ ihu ihv => hbin .pair rfl ihu ihv
  · exact fun _ _ iha ihb => hbin .letPair rfl iha ihb
  · exact fun _ ihu => hun .inl rfl ihu
  · exact fun _ ihu => hun .inr rfl ihu
  · intro env s u₁ u₂ ihe ihs ih1 ih2 need revAcc suf
    simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [splitTokStep, SLLTok.arity]
    rw [show (toToks s).length + ((toToksList env).length + ((toToks u₁).length + (toToks u₂).length)) =
      (toToks u₂).length + ((toToks u₁).length + ((toToksList env).length + (toToks s).length)) by omega]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
    rw [show need + (env.length + 3) = (need + 2 + env.length) + 1 by omega, ihs, ihe,
      show need + 2 = (need + 1) + 1 by omega, ih1, ih2]; simp
  · exact fun _ ihu => hun .tLam rfl ihu
  · exact fun _ ihu => hun .tApp rfl ihu
  · intro args v iha ihv need revAcc suf
    simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [splitTokStep, SLLTok.arity]
    rw [Nat.add_comm (toToksList args).length, Function.iterate_add_apply,
      show need + (args.length + 1) = (need + 1) + args.length by omega,
      iha (need + 1) (.promote args.length :: revAcc) (toToks v ++ suf),
      ihv need ((toToksList args).reverse ++ .promote args.length :: revAcc) suf]; simp
  · exact fun r _ _ ihz ihu => hbin (.letBang r) rfl ihz ihu
  · intro _ _ _; simp [toToksList]
  · intro t ts iht ihts need revAcc suf
    simp only [toToksList, List.length_append, List.length_cons, List.reverse_append, List.append_assoc]
    rw [Nat.add_comm (toToks t).length, Function.iterate_add_apply,
      show need + (ts.length + 1) = (need + ts.length) + 1 by omega,
      iht (need + ts.length) revAcc (toToksList ts ++ suf),
      ihts need ((toToks t).reverse ++ revAcc) suf]

/-- `splitSubtree (toToks t ++ suf) = (toToks t, suf)` for every term `t` and suffix `suf`. -/
theorem splitSubtree_toToks (t : SLLTerm) (suf : List SLLTok) :
    splitSubtree (toToks t ++ suf) = (toToks t, suf) := by
  unfold splitSubtree
  rw [List.length_append, Nat.add_comm, Function.iterate_add_apply,
    splitTokStep_iter_toToks_all.1 t 0 [] suf, splitTokStep_zero]
  simp

/-- Split `m` consecutive preorder subtrees into a list of `m` token lists plus the remaining suffix. -/
def splitManySubtrees : Nat → List SLLTok → List (List SLLTok) × List SLLTok
  | 0, rem => ([], rem)
  | m + 1, rem =>
      let (hd, rem₁) := splitSubtree rem
      let (tl, rem₂) := splitManySubtrees m rem₁
      (hd :: tl, rem₂)

/-- `splitManySubtrees ts.length (toToksList ts ++ suf) = (ts.map toToks, suf)`. -/
theorem splitManySubtrees_toToksList :
    ∀ (ts : List SLLTerm) (suf : List SLLTok),
      splitManySubtrees ts.length (toToksList ts ++ suf) = (ts.map toToks, suf)
  | [], suf => rfl
  | t :: ts, suf => by
      simp only [List.length_cons, toToksList, List.append_assoc, splitManySubtrees,
        splitSubtree_toToks, splitManySubtrees_toToksList ts suf, List.map_cons]

/-- Depth-stack child-frame expansion for preorder variable traversal (freezing `caseSum` branches
and `promote` bodies identically to `rename` and `subst`). -/
def pushChildDepths (d : Option Nat) : SLLTok → List (Option Nat) → List (Option Nat)
  | .var _, stk => stk
  | .unitVal, stk => stk
  | .letUnit, stk => d :: d :: stk
  | .lam, stk => d.map (· + 1) :: stk
  | .app, stk => d :: d :: stk
  | .pair, stk => d :: d :: stk
  | .letPair, stk => d :: d.map (· + 2) :: stk
  | .inl, stk => d :: stk
  | .inr, stk => d :: stk
  | .caseSum m, stk => d :: (List.replicate m d ++ (none :: none :: stk))
  | .tLam, stk => d :: stk
  | .tApp, stk => d :: stk
  | .promote m, stk => List.replicate m d ++ (none :: stk)
  | .letBang r, stk => d :: d.map (· + r) :: stk

/-- Single-step preorder variable-map state transition parameterized by a variable replacement
callback `onVar (d i : Nat) : List SLLTok`. -/
def mapVarTokStep (onVar : Nat → Nat → List SLLTok)
    (st : List (Option Nat) × List SLLTok × List SLLTok) :
    List (Option Nat) × List SLLTok × List SLLTok :=
  match st.1, st.2.2 with
  | d :: stk, tok :: rem =>
      let outToks := match d, tok with
        | some b, .var i => (onVar b i).reverse
        | _, _ => [tok]
      (pushChildDepths d tok stk, outToks ++ st.2.1, rem)
  | _, _ => st

/-- Preorder variable-map driver on a token stream starting at initial depth `d₀`. -/
def mapVarToks (onVar : Nat → Nat → List SLLTok) (d₀ : Nat) (ts : List SLLTok) : List SLLTok :=
  (Nat.iterate (mapVarTokStep onVar) ts.length ([some d₀], [], ts)).2.1.reverse

private theorem mapVarTokStep_none_all (onVar : Nat → Nat → List SLLTok) :
    (∀ t : SLLTerm, ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks t).length (none :: stk, revAcc, toToks t ++ suf) =
        (stk, (toToks t).reverse ++ revAcc, suf)) ∧
    (∀ ts : List SLLTerm, ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToksList ts).length
        (List.replicate ts.length none ++ stk, revAcc, toToksList ts ++ suf) =
        (stk, (toToksList ts).reverse ++ revAcc, suf)) := by
  have hun : ∀ (tok : SLLTok) {body : List SLLTok}, (∀ stk, pushChildDepths none tok stk = none :: stk) →
      (∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) body.length (none :: stk, revAcc, body ++ suf) =
        (stk, body.reverse ++ revAcc, suf)) →
      ∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (tok :: body).length
        (none :: stk, revAcc, (tok :: body) ++ suf) = (stk, (tok :: body).reverse ++ revAcc, suf) := by
    intro tok body hp ih stk revAcc suf
    simp only [List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [mapVarTokStep];
      rw [hp, List.singleton_append, ih stk (tok :: revAcc) suf]; simp
  have hbin : ∀ (tok : SLLTok) {ta tb : List SLLTok},
      (∀ stk, pushChildDepths none tok stk = none :: none :: stk) →
      (∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) ta.length (none :: stk, revAcc, ta ++ suf) =
        (stk, ta.reverse ++ revAcc, suf)) →
      (∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) tb.length (none :: stk, revAcc, tb ++ suf) =
        (stk, tb.reverse ++ revAcc, suf)) →
      ∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (tok :: (ta ++ tb)).length
        (none :: stk, revAcc, (tok :: (ta ++ tb)) ++ suf) =
        (stk, (tok :: (ta ++ tb)).reverse ++ revAcc, suf) := by
    intro tok ta tb hp iha ihb stk revAcc suf
    simp only [List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [mapVarTokStep]
    rw [hp, List.singleton_append, Nat.add_comm ta.length, Function.iterate_add_apply, iha, ihb]; simp
  refine SLLTerm.inductWithList
    (P := fun t => ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks t).length (none :: stk, revAcc, toToks t ++ suf) =
        (stk, (toToks t).reverse ++ revAcc, suf))
    (Q := fun ts => ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToksList ts).length
        (List.replicate ts.length none ++ stk, revAcc, toToksList ts ++ suf) =
        (stk, (toToksList ts).reverse ++ revAcc, suf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; rfl
  · intro _ _ _; rfl
  · exact fun _ _ iha ihb => hbin .letUnit (fun _ => rfl) iha ihb
  · exact fun _ ihu => hun .lam (fun _ => rfl) ihu
  · exact fun _ _ ihu ihv => hbin .app (fun _ => rfl) ihu ihv
  · exact fun _ _ ihu ihv => hbin .pair (fun _ => rfl) ihu ihv
  · exact fun _ _ iha ihb => hbin .letPair (fun _ => rfl) iha ihb
  · exact fun _ ihu => hun .inl (fun _ => rfl) ihu
  · exact fun _ ihu => hun .inr (fun _ => rfl) ihu
  · intro env s u₁ u₂ ihe ihs ih1 ih2 stk revAcc suf
    simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [show (toToks s).length + ((toToksList env).length + ((toToks u₁).length + (toToks u₂).length)) =
      (toToks u₂).length + ((toToks u₁).length + ((toToksList env).length + (toToks s).length)) by omega]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply, ihs, ihe, ih1, ih2]; simp
  · exact fun _ ihu => hun .tLam (fun _ => rfl) ihu
  · exact fun _ ihu => hun .tApp (fun _ => rfl) ihu
  · intro args v iha ihv stk revAcc suf
    simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [Nat.add_comm (toToksList args).length, Function.iterate_add_apply, iha, ihv]; simp
  · exact fun r _ _ ihz ihu => hbin (.letBang r) (fun _ => rfl) ihz ihu
  · intro _ _ _; simp [toToksList]
  · intro t ts iht ihts stk revAcc suf
    simp only [toToksList, List.length_append, List.length_cons, List.replicate_succ,
      List.cons_append, List.reverse_append, List.append_assoc]
    rw [Nat.add_comm (toToks t).length, Function.iterate_add_apply, iht, ihts]

private theorem liftSubst_add_eq (a b : Nat) (σ : Nat → SLLTerm) :
    ∀ x, liftSubst b (liftSubst a σ) x = liftSubst (b + a) σ x := by
  intro x
  simp only [liftSubst]
  by_cases h1 : x < b
  · have h1' : x < b + a := by omega
    simp only [h1, h1', ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x - b < a
    · have h2' : x < b + a := by omega
      simp only [h2, h2', ↓reduceIte, rename]
      exact congrArg SLLTerm.var (by omega)
    · have h2' : ¬ x < b + a := by omega
      simp only [h2, h2', ↓reduceIte]
      rw [rename_comp_all.1, show x - b - a = x - (b + a) by omega]
      apply rename_congr.1; intro y; omega

/-- Exact binder-depth-tracking substitution simulation for `mapVarTokStep` on `toToks t` and `toToksList ts`. -/
theorem mapVarTokStep_subst_all (σ : Nat → SLLTerm) (onVar : Nat → Nat → List SLLTok)
    (hon : ∀ b x, onVar b x = toToks (liftSubst b σ x)) :
    (∀ t : SLLTerm, ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks t).length (some b :: stk, revAcc, toToks t ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) t)).reverse ++ revAcc, suf)) ∧
    (∀ ts : List SLLTerm, ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToksList ts).length
        (List.replicate ts.length (some b) ++ stk, revAcc, toToksList ts ++ suf) =
        (stk, (toToksList (substList (liftSubst b σ) ts)).reverse ++ revAcc, suf)) := by
  have hnone := mapVarTokStep_none_all onVar
  have hun : ∀ (tok : SLLTok) (mk : SLLTerm → SLLTerm) (u : SLLTerm),
      (∀ x, toToks (mk x) = tok :: toToks x) → (∀ ρ x, subst ρ (mk x) = mk (subst ρ x)) →
      (∀ b stk revAcc rem, mapVarTokStep onVar (some b :: stk, revAcc, tok :: rem) = (some b :: stk, tok :: revAcc,
        rem)) →
      (∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks u).length
        (some b :: stk, revAcc, toToks u ++ suf) = (stk, (toToks (subst (liftSubst b σ) u)).reverse ++ revAcc, suf)) →
      ∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks (mk u)).length
        (some b :: stk, revAcc, toToks (mk u) ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) (mk u))).reverse ++ revAcc, suf) := by
    intro tok mk u hmk hsub hst ih b stk revAcc suf
    simp only [hmk, hsub, List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_succ_apply, hst, ih b stk (tok :: revAcc) suf]; simp
  have hbin : ∀ (tok : SLLTok) (mk : SLLTerm → SLLTerm → SLLTerm) (a c : SLLTerm),
      (∀ x y, toToks (mk x y) = tok :: (toToks x ++ toToks y)) →
      (∀ ρ x y, subst ρ (mk x y) = mk (subst ρ x) (subst ρ y)) →
      (∀ b stk revAcc rem, mapVarTokStep onVar (some b :: stk, revAcc, tok :: rem) =
        (some b :: some b :: stk, tok :: revAcc, rem)) →
      (∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks a).length
        (some b :: stk, revAcc, toToks a ++ suf) = (stk, (toToks (subst (liftSubst b σ) a)).reverse ++ revAcc, suf)) →
      (∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks c).length
        (some b :: stk, revAcc, toToks c ++ suf) = (stk, (toToks (subst (liftSubst b σ) c)).reverse ++ revAcc, suf)) →
      ∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks (mk a c)).length
        (some b :: stk, revAcc, toToks (mk a c) ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) (mk a c))).reverse ++ revAcc, suf) := by
    intro tok mk a c hmk hsub hst iha ihc b stk revAcc suf
    simp only [hmk, hsub, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply, hst, Nat.add_comm (toToks a).length, Function.iterate_add_apply, iha, ihc]; simp
  refine SLLTerm.inductWithList
    (P := fun t => ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks t).length (some b :: stk, revAcc, toToks t ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) t)).reverse ++ revAcc, suf))
    (Q := fun ts => ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToksList ts).length
        (List.replicate ts.length (some b) ++ stk, revAcc, toToksList ts ++ suf) =
        (stk, (toToksList (substList (liftSubst b σ) ts)).reverse ++ revAcc, suf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x b stk revAcc suf; simp [toToks, mapVarTokStep, pushChildDepths, subst, hon]
  · intro _ _ _ _; rfl
  · exact fun a c iha ihc => hbin .letUnit .letUnit a c (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) iha ihc
  · intro u ihu b stk revAcc suf
    simp only [toToks, subst, List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_some, List.singleton_append]
    rw [ihu (b + 1), subst_congr.1 u (liftSubst (b + 1) σ) (liftSubst 1 (liftSubst b σ))
      (fun x => by rw [liftSubst_add_eq, Nat.add_comm])]; simp
  · exact fun u v ihu ihv => hbin .app .app u v (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) ihu ihv
  · exact fun u v ihu ihv => hbin .pair .pair u v (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) ihu ihv
  · intro a c iha ihc b stk revAcc suf
    simp only [toToks, subst, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [Option.map_some, Nat.add_comm (toToks a).length, Function.iterate_add_apply, iha, ihc (b + 2),
      subst_congr.1 c (liftSubst (b + 2) σ) (liftSubst 2 (liftSubst b σ))
      (fun x => by rw [liftSubst_add_eq, Nat.add_comm])]; simp
  · exact fun u ihu => hun .inl .inl u (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) ihu
  · exact fun u ihu => hun .inr .inr u (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) ihu
  · intro env s u₁ u₂ ihe ihs _ _ b stk revAcc suf
    have hlen_sub : (substList (liftSubst b σ) env).length = env.length := by
      clear * -; induction env with | nil => rfl | cons _ _ ih => simp [substList, ih]
    simp only [toToks, subst, hlen_sub, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [show (toToks s).length + ((toToksList env).length + ((toToks u₁).length + (toToks u₂).length)) =
      (toToks u₂).length + ((toToks u₁).length + ((toToksList env).length + (toToks s).length)) by omega]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      ihs, ihe, hnone.1 u₁, hnone.1 u₂]; simp
  · exact fun u ihu => hun .tLam .tLam u (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) ihu
  · exact fun u ihu => hun .tApp .tApp u (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) ihu
  · intro args v iha _ b stk revAcc suf
    have hlen_sub : (substList (liftSubst b σ) args).length = args.length := by
      clear * -; induction args with | nil => rfl | cons _ _ ih => simp [substList, ih]
    simp only [toToks, subst, hlen_sub, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [Nat.add_comm (toToksList args).length, Function.iterate_add_apply, iha, hnone.1 v]; simp
  · intro r z u ihz ihu b stk revAcc suf
    simp only [toToks, subst, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [Option.map_some, Nat.add_comm (toToks z).length, Function.iterate_add_apply, ihz, ihu (b + r),
      subst_congr.1 u (liftSubst (b + r) σ) (liftSubst r (liftSubst b σ))
      (fun x => by rw [liftSubst_add_eq, Nat.add_comm])]; simp
  · intro _ _ _ _; simp [toToksList, substList]
  · intro t ts iht ihts b stk revAcc suf
    simp only [toToksList, substList, List.length_append, List.length_cons, List.replicate_succ,
      List.cons_append, List.reverse_append, List.append_assoc]
    rw [Nat.add_comm (toToks t).length, Function.iterate_add_apply, iht, ihts]

private theorem rename_eq_subst_var (ρ : Nat → Nat) :
    ∀ t : SLLTerm, rename ρ t = subst (fun x => .var (ρ x)) t := by
  have hall : (∀ t, ∀ ρ, rename ρ t = subst (fun x => .var (ρ x)) t) ∧
      (∀ ts, ∀ ρ, renameList ρ ts = substList (fun x => .var (ρ x)) ts) := by
    refine SLLTerm.inductWithList
      (P := fun t => ∀ ρ, rename ρ t = subst (fun x => .var (ρ x)) t)
      (Q := fun ts => ∀ ρ, renameList ρ ts = substList (fun x => .var (ρ x)) ts)
      (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ h1 h2 ρ => by simp [rename, subst, h1, h2])
      (fun u h1 ρ => by
        simp only [rename, subst, h1]
        exact congrArg SLLTerm.lam (subst_congr.1 u _ _ fun x => by
          simp only [liftRen, liftSubst, rename]; split_ifs; rfl; congr 1; omega))
      (fun _ _ h1 h2 ρ => by simp [rename, subst, h1, h2])
      (fun _ _ h1 h2 ρ => by simp [rename, subst, h1, h2])
      (fun _ u h1 h2 ρ => by
        simp only [rename, subst, h1, h2]
        exact congrArg (SLLTerm.letPair _) (subst_congr.1 u _ _ fun x => by
          simp only [liftRen, liftSubst, rename]; split_ifs; rfl; congr 1; omega))
      (fun _ h1 ρ => by simp [rename, subst, h1])
      (fun _ h1 ρ => by simp [rename, subst, h1])
      (fun _ _ _ _ he hs _ _ ρ => by simp [rename, subst, he, hs])
      (fun _ h1 ρ => by simp [rename, subst, h1])
      (fun _ h1 ρ => by simp [rename, subst, h1])
      (fun _ _ ha _ ρ => by simp [rename, subst, ha])
      (fun r _ u hz hu ρ => by
        simp only [rename, subst, hz, hu]
        exact congrArg (SLLTerm.letBang r _) (subst_congr.1 u _ _ fun x => by
          simp only [liftRen, liftSubst, rename]; split_ifs; rfl; congr 1; omega))
      (fun _ => rfl)
      (fun _ _ h1 h2 ρ => by simp [renameList, substList, h1, h2])
  exact fun t => hall.1 t ρ

/-- Shift all free variables at or above `d₀` by `+shift` in a preorder token stream. -/
def shiftToks (d₀ shift : Nat) (ts : List SLLTok) : List SLLTok :=
  mapVarToks (fun b x => [.var (if x < b then x else x + shift)]) d₀ ts

/-- `shiftToks d₀ shift (toToks t) = toToks (rename (liftRen d₀ (· + shift)) t)`. -/
theorem shiftToks_toToks (d₀ shift : Nat) (t : SLLTerm) :
    shiftToks d₀ shift (toToks t) = toToks (rename (liftRen d₀ (· + shift)) t) := by
  unfold shiftToks mapVarToks
  have h := (mapVarTokStep_subst_all (fun x => .var (x + shift))
    (fun b x => [.var (if x < b then x else x + shift)]) fun b x => by
      simp only [liftSubst, rename]
      by_cases hx : x < b
      · simp [hx, toToks]
      · simp only [hx, ↓reduceIte, toToks]; congr 2; omega).1 t d₀ [] [] []
  simp only [List.append_nil] at h
  rw [h, List.reverse_reverse, rename_eq_subst_var]
  congr 1
  exact subst_congr.1 t _ _ fun x => by
    simp only [liftSubst, liftRen, rename]
    by_cases hx : x < d₀
    · simp [hx]
    · simp only [hx, ↓reduceIte]; congr 1; omega

/-- Apply `rename (bangCopyRen r m j)` directly to a preorder token stream. -/
def bangCopyRenToks (r m j : Nat) (ts : List SLLTok) : List SLLTok :=
  mapVarToks (fun b x => [.var (if x < b then x else b + bangCopyRen r m j (x - b))]) 0 ts

/-- `bangCopyRenToks r m j (toToks t) = toToks (rename (bangCopyRen r m j) t)`. -/
theorem bangCopyRenToks_toToks (r m j : Nat) (t : SLLTerm) :
    bangCopyRenToks r m j (toToks t) = toToks (rename (bangCopyRen r m j) t) := by
  unfold bangCopyRenToks mapVarToks
  have h := (mapVarTokStep_subst_all (fun x => .var (bangCopyRen r m j x))
    (fun b x => [.var (if x < b then x else b + bangCopyRen r m j (x - b))]) fun b x => by
      simp only [liftSubst, rename]
      by_cases hx : x < b
      · simp [hx, toToks]
      · simp only [hx, ↓reduceIte, toToks]; congr 2; omega).1 t 0 [] [] []
  simp only [List.append_nil] at h
  rw [h, List.reverse_reverse, rename_eq_subst_var]
  exact congrArg toToks (subst_congr.1 t _ _ fun x => by
    simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, rename, Nat.add_zero])

/-- Generalized parallel substitution on preorder token streams, covering `subst1`, `subst2`,
`substCase`, and `bangSubstMap` in a single pass. -/
def substGenToks (vals : List (List SLLTok)) (drop shiftOut : Nat) (defZero : Bool)
    (ts : List SLLTok) : List SLLTok :=
  mapVarToks (fun b x =>
    if x < b then [.var x]
    else if x - b < drop then shiftToks 0 b (vals[x - b]?.getD [.var 0])
    else if defZero then [.var b]
    else [.var (b + shiftOut + ((x - b) - drop))]) 0 ts

/-- `substGenToks` realizes `subst` for any prefix-list substitution map. -/
theorem substGenToks_toToks (vs : List SLLTerm) (shiftOut : Nat) (defZero : Bool) (u : SLLTerm) :
    substGenToks (vs.map toToks) vs.length shiftOut defZero (toToks u) =
      toToks (subst (fun x =>
        if x < vs.length then vs[x]?.getD (.var 0)
        else if defZero then .var 0
        else .var (shiftOut + (x - vs.length))) u) := by
  let σ : Nat → SLLTerm := fun x =>
    if x < vs.length then vs[x]?.getD (.var 0)
    else if defZero then .var 0
    else .var (shiftOut + (x - vs.length))
  let vsT : List (List SLLTok) := vs.map toToks
  have hon : ∀ b x,
      (if x < b then [.var x]
       else if x - b < vs.length then shiftToks 0 b (vsT[x - b]?.getD [.var 0])
       else if defZero then [.var b]
       else [.var (b + shiftOut + ((x - b) - vs.length))]) = toToks (liftSubst b σ x) := by
    intro b x
    simp only [liftSubst, σ]
    by_cases hx : x < b
    · simp [hx, toToks]
    · simp only [hx, ↓reduceIte]
      by_cases hd : x - b < vs.length
      · simp only [hd, ↓reduceIte, vsT, List.getElem?_map]
        have hget : vs[x - b]? = some vs[x - b] := List.getElem?_eq_getElem hd
        rw [hget]; simp only [Option.map_some, Option.getD_some]
        rw [shiftToks_toToks 0 b]
        congr 1; exact rename_congr.1 _ _ _ fun y => by
          simp only [liftRen, Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
      · simp only [hd, ↓reduceIte]
        cases defZero with
        | true => simp [rename, toToks]
        | false => simp [rename, toToks]; omega
  unfold substGenToks mapVarToks
  have h := (mapVarTokStep_subst_all σ _ hon).1 u 0 [] [] []
  simp only [List.append_nil] at h
  rw [h, List.reverse_reverse]
  congr 1; exact subst_congr.1 u _ _ fun x => by
    simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero, rename_id_all.1]; rfl

/-- Token-level `wrapLetBangs r 0 args core`. -/
def wrapLetBangsToks (r : Nat) (args : List (List SLLTok)) (core : List SLLTok) : List SLLTok :=
  let rec go (depth : Nat) : List (List SLLTok) → List SLLTok
    | [] => core
    | s :: rest => .letBang r :: (shiftToks 0 (depth * r) s ++ go (depth + 1) rest)
  go 0 args

/-- `wrapLetBangsToks r (args.map toToks) (toToks core) = toToks (wrapLetBangs r 0 args core)`. -/
theorem wrapLetBangsToks_toToks (r : Nat) (args : List SLLTerm) (core : SLLTerm) :
    wrapLetBangsToks r (args.map toToks) (toToks core) = toToks (wrapLetBangs r 0 args core) := by
  suffices ∀ depth, wrapLetBangsToks.go r (toToks core) depth (args.map toToks) =
      toToks (wrapLetBangs r depth args core) from this 0
  induction args with
  | nil => intro _; rfl
  | cons s rest ih =>
      intro depth
      simp only [List.map_cons, wrapLetBangsToks.go, wrapLetBangs, toToks, ih (depth + 1)]
      have hren : rename (liftRen 0 (· + depth * r)) s = rename (· + depth * r) s :=
        rename_congr.1 s _ _ fun y => by
          simp only [liftRen, Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
      rw [shiftToks_toToks 0 (depth * r) s, hren]

/-- Attempt a root redex contraction at the head of `rem`, returning `some (contracted ++ rest)`
when the leading two tokens form one of the 9 `SLLStep` root redexes. -/
def contractHeadToks : List SLLTok → Option (List SLLTok)
  | .letUnit :: .unitVal :: rest => some rest
  | .app :: .lam :: rest =>
      let (u, rest₁) := splitSubtree rest
      let (v, rest₂) := splitSubtree rest₁
      some (substGenToks [v] 1 0 false u ++ rest₂)
  | .letPair :: .pair :: rest =>
      let (v₁, rest₁) := splitSubtree rest
      let (v₂, rest₂) := splitSubtree rest₁
      let (u, rest₃) := splitSubtree rest₂
      some (substGenToks [v₁, v₂] 2 0 false u ++ rest₃)
  | .caseSum m :: .inl :: rest =>
      let (v, rest₁) := splitSubtree rest
      let (env, rest₂) := splitManySubtrees m rest₁
      let (u₁, rest₃) := splitSubtree rest₂
      let (_, rest₄) := splitSubtree rest₃
      some (substGenToks (v :: env) (m + 1) 0 true u₁ ++ rest₄)
  | .caseSum m :: .inr :: rest =>
      let (v, rest₁) := splitSubtree rest
      let (env, rest₂) := splitManySubtrees m rest₁
      let (_, rest₃) := splitSubtree rest₂
      let (u₂, rest₄) := splitSubtree rest₃
      some (substGenToks (v :: env) (m + 1) 0 true u₂ ++ rest₄)
  | .tApp :: .tLam :: rest => some rest
  | .letBang r :: .promote m :: rest =>
      let (args, rest₁) := splitManySubtrees m rest
      let (v, rest₂) := splitSubtree rest₁
      let (u, rest₃) := splitSubtree rest₂
      let vals := (List.range r).map (fun j => bangCopyRenToks r m j v)
      let body := substGenToks vals r (m * r) false u
      some (wrapLetBangsToks r args body ++ rest₃)
  | .app :: .letBang r :: rest =>
      let (z, rest₁) := splitSubtree rest
      let (u, rest₂) := splitSubtree rest₁
      let (v, rest₃) := splitSubtree rest₂
      some (.letBang r :: (z ++ (.app :: (u ++ shiftToks 0 r v)) ++ rest₃))
  | .letPair :: .letBang r :: rest =>
      let (z, rest₁) := splitSubtree rest
      let (u, rest₂) := splitSubtree rest₁
      let (w, rest₃) := splitSubtree rest₂
      some (.letBang r :: (z ++ (.letPair :: (u ++ shiftToks 2 r w)) ++ rest₃))
  | _ => none

/-- `contractHeadToks` matches `rawContractRoot?` on serialized terms. -/
theorem contractHeadToks_toToks (t : SLLTerm) (suf : List SLLTok) :
    contractHeadToks (toToks t ++ suf) = (rawContractRoot? t).map (fun t' => toToks t' ++ suf) := by
  cases t with
  | letUnit a u =>
      cases a <;> simp [toToks, contractHeadToks, rawContractRoot?]
  | app u v =>
      cases u with
      | lam body =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadToks, rawContractRoot?,
            Option.map_some, splitSubtree_toToks, Option.some.injEq]
          have h := substGenToks_toToks [v] 0 false body
          simp only [List.map_cons, List.map_nil, List.length_singleton] at h
          rw [h]; congr 2; unfold subst1
          exact subst_congr.1 body _ _ fun x => by cases x with | zero => simp | succ n => simp
      | letBang r z body =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadToks, rawContractRoot?,
            Option.map_some, splitSubtree_toToks, Option.some.injEq, shiftToks_toToks]
          have hren : rename (liftRen 0 (· + r)) v = rename (· + r) v :=
            rename_congr.1 v _ _ fun x => by
              simp only [liftRen, Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, Nat.sub_zero]
          rw [hren]
      | _ => simp [toToks, contractHeadToks, rawContractRoot?]
  | letPair a u =>
      cases a with
      | pair v₁ v₂ =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadToks, rawContractRoot?,
            Option.map_some, splitSubtree_toToks, Option.some.injEq]
          have h := substGenToks_toToks [v₁, v₂] 0 false u
          simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h
          rw [h]; congr 2; unfold subst2
          exact subst_congr.1 u _ _ fun x => by
            cases x with | zero => simp | succ n => cases n with | zero => simp | succ m => simp
      | letBang r z body =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadToks, rawContractRoot?,
            Option.map_some, splitSubtree_toToks, shiftToks_toToks]
      | _ => simp [toToks, contractHeadToks, rawContractRoot?]
  | caseSum env s u₁ u₂ =>
      cases s with
      | inl v =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadToks, rawContractRoot?,
            Option.map_some, splitSubtree_toToks, splitManySubtrees_toToksList, Option.some.injEq]
          have h := substGenToks_toToks (v :: env) 0 true u₁
          simp only [List.map_cons, List.length_cons] at h
          rw [h]; congr 2; unfold substCase
          exact subst_congr.1 u₁ _ _ fun x => by
            cases x with
            | zero => simp [caseSubstMap]
            | succ n =>
                simp only [caseSubstMap]
                by_cases hn : n < env.length
                · simp [hn]
                · simp only [show ¬ n + 1 < env.length + 1 by omega, ↓reduceIte]
                  rw [List.getElem?_eq_none (by omega)]; rfl
      | inr v =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadToks, rawContractRoot?,
            Option.map_some, splitSubtree_toToks, splitManySubtrees_toToksList, Option.some.injEq]
          have h := substGenToks_toToks (v :: env) 0 true u₂
          simp only [List.map_cons, List.length_cons] at h
          rw [h]; congr 2; unfold substCase
          exact subst_congr.1 u₂ _ _ fun x => by
            cases x with
            | zero => simp [caseSubstMap]
            | succ n =>
                simp only [caseSubstMap]
                by_cases hn : n < env.length
                · simp [hn]
                · simp only [show ¬ n + 1 < env.length + 1 by omega, ↓reduceIte]
                  rw [List.getElem?_eq_none (by omega)]; rfl
      | _ => simp [toToks, contractHeadToks, rawContractRoot?]
  | tApp u =>
      cases u <;> simp [toToks, contractHeadToks, rawContractRoot?]
  | letBang r z u =>
      cases z with
      | promote args v =>
          simp only [toToks, List.cons_append, List.append_assoc, contractHeadToks, rawContractRoot?,
            Option.map_some, splitSubtree_toToks, splitManySubtrees_toToksList, Option.some.injEq]
          let vs : List SLLTerm := (List.range r).map (fun j => rename (bangCopyRen r args.length j) v)
          have hvs_map : vs.map toToks = (List.range r).map (fun j => bangCopyRenToks r args.length j (toToks v)) := by
            simp only [vs, List.map_map]; apply List.map_congr_left
            intro j _; simp [bangCopyRenToks_toToks]
          have hvs_len : vs.length = r := by simp [vs]
          have hsub := substGenToks_toToks vs (args.length * r) false u
          rw [hvs_map, hvs_len] at hsub
          rw [hsub, wrapLetBangsToks_toToks]
          congr 2; unfold reduceBang; congr 1
          exact subst_congr.1 u _ _ fun x => by
            simp only [bangSubstMap]
            by_cases hx : x < r
            · simp only [hx, ↓reduceIte, vs, List.getElem?_map, List.getElem?_range hx,
                Option.map_some, Option.getD_some]
            · simp [hx]
      | _ => simp [toToks, contractHeadToks, rawContractRoot?]
  | _ => simp [toToks, contractHeadToks, rawContractRoot?]

/-- Single-step scan transition for `stepRawToks`: `(done, revPref, rem)`. -/
def scanTokStep (st : Bool × List SLLTok × List SLLTok) : Bool × List SLLTok × List SLLTok :=
  if st.1 then st
  else
    match contractHeadToks st.2.2 with
    | some contracted => (true, st.2.1, contracted)
    | none =>
        match st.2.2 with
        | [] => (true, st.2.1, [])
        | tok :: rest => (false, tok :: st.2.1, rest)

/-- Single-step leftmost-outermost token reducer: contracts the first redex if one exists,
otherwise returns `ts` unchanged. -/
def stepRawToks (ts : List SLLTok) : List SLLTok :=
  let res := Nat.iterate scanTokStep ts.length (false, [], ts)
  res.2.1.reverse ++ res.2.2

/-- `scanTokStep` is idempotent once `done = true`. -/
theorem scanTokStep_done (revPref rem : List SLLTok) :
    ∀ n : Nat, Nat.iterate scanTokStep n (true, revPref, rem) = (true, revPref, rem)
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact scanTokStep_done revPref rem n

/-- Exact leftmost-outermost scanning invariant for `scanTokStep` on `toToks t` and `toToksList ts`. -/
theorem scanTokStep_toToks_all :
    (∀ t : SLLTerm, ∀ revPref suf,
      let res := Nat.iterate scanTokStep (toToks t).length (false, revPref, toToks t ++ suf)
      match rawNextStep t with
      | some t' => res.1 = true ∧ res.2.1.reverse ++ res.2.2 = revPref.reverse ++ toToks t' ++ suf
      | none => res = (false, (toToks t).reverse ++ revPref, suf)) ∧
    (∀ ts : List SLLTerm, ∀ revPref suf,
      let res := Nat.iterate scanTokStep (toToksList ts).length (false, revPref, toToksList ts ++ suf)
      match rawNextStepList ts with
      | some ts' => res.1 = true ∧ res.2.1.reverse ++ res.2.2 = revPref.reverse ++ toToksList ts' ++ suf
      | none => res = (false, (toToksList ts).reverse ++ revPref, suf)) := by
  have hpush : ∀ {tok : SLLTok} {revPref rem : List SLLTok},
      contractHeadToks (tok :: rem) = none →
      scanTokStep (false, revPref, tok :: rem) = (false, tok :: revPref, rem) := fun h => by
    simp [scanTokStep, h]
  have hdone : ∀ {n : Nat} {st : Bool × List SLLTok × List SLLTok},
      st.1 = true → Nat.iterate scanTokStep n st = st := by
    intro n st h; rcases st with ⟨d, rp, rm⟩; simp only at h; subst h; exact scanTokStep_done rp rm n
  have h_unary_nc : ∀ (tok : SLLTok) (mk : SLLTerm → SLLTerm) (u : SLLTerm)
      (hmk : ∀ x, toToks (mk x) = tok :: toToks x)
      (hch : ∀ rem, contractHeadToks (tok :: rem) = none)
      (hrn : rawNextStep (mk u) = (rawNextStep u).map mk)
      (ihu : ∀ revPref suf, let res := Nat.iterate scanTokStep (toToks u).length (false, revPref, toToks u ++ suf)
        match rawNextStep u with
        | some u' => res.1 = true ∧ res.2.1.reverse ++ res.2.2 = revPref.reverse ++ toToks u' ++ suf
        | none => res = (false, (toToks u).reverse ++ revPref, suf)) (revPref suf : List SLLTok),
      let res := Nat.iterate scanTokStep (toToks (mk u)).length (false, revPref, toToks (mk u) ++ suf)
      match rawNextStep (mk u) with
      | some t' => res.1 = true ∧ res.2.1.reverse ++ res.2.2 = revPref.reverse ++ toToks t' ++ suf
      | none => res = (false, (toToks (mk u)).reverse ++ revPref, suf) := by
    intro tok mk u hmk hch hrn ihu revPref suf
    dsimp only; rw [hrn, hmk]
    simp only [List.cons_append, List.length_cons]
    rw [Function.iterate_succ_apply, hpush (hch _)]
    have hu := ihu (tok :: revPref) suf
    cases hu' : rawNextStep u with
    | some u' =>
        rw [hu'] at hu
        simp only [Option.map_some, hu.1, hu.2, hmk, List.cons_append, List.reverse_cons, List.append_assoc,
          List.nil_append, true_and]
    | none =>
        rw [hu'] at hu
        simp only [Option.map_none, hu, List.reverse_cons, List.append_assoc, List.singleton_append]
  have h_bin : ∀ (tok : SLLTok) (mk : SLLTerm → SLLTerm → SLLTerm) (a b : SLLTerm)
      (hmk : ∀ x y, toToks (mk x y) = tok :: (toToks x ++ toToks y))
      (hrn : rawNextStep (mk a b) = match rawContractRoot? (mk a b) with
        | some r => some r | none => rawStepOr2 (fun a' => mk a' b) (fun b' => mk a b') (rawNextStep a) (rawNextStep b))
      (iha : ∀ revPref suf, let res := Nat.iterate scanTokStep (toToks a).length (false, revPref, toToks a ++ suf)
        match rawNextStep a with
        | some a' => res.1 = true ∧ res.2.1.reverse ++ res.2.2 = revPref.reverse ++ toToks a' ++ suf
        | none => res = (false, (toToks a).reverse ++ revPref, suf))
      (ihb : ∀ revPref suf, let res := Nat.iterate scanTokStep (toToks b).length (false, revPref, toToks b ++ suf)
        match rawNextStep b with
        | some b' => res.1 = true ∧ res.2.1.reverse ++ res.2.2 = revPref.reverse ++ toToks b' ++ suf
        | none => res = (false, (toToks b).reverse ++ revPref, suf)) (revPref suf : List SLLTok),
      let res := Nat.iterate scanTokStep (toToks (mk a b)).length (false, revPref, toToks (mk a b) ++ suf)
      match rawNextStep (mk a b) with
      | some t' => res.1 = true ∧ res.2.1.reverse ++ res.2.2 = revPref.reverse ++ toToks t' ++ suf
      | none => res = (false, (toToks (mk a b)).reverse ++ revPref, suf) := by
    intro tok mk a b hmk hrn iha ihb revPref suf
    dsimp only; rw [hrn]
    have hch := contractHeadToks_toToks (mk a b) suf
    cases hr : rawContractRoot? (mk a b) with
    | some r =>
        rw [hr] at hch
        simp only [hmk, List.cons_append, List.length_cons, Function.iterate_succ_apply,
          scanTokStep, Bool.false_eq_true, ↓reduceIte, Option.map_some] at hch ⊢
        rw [hch, scanTokStep_done]; exact ⟨rfl, by simp [List.append_assoc]⟩
    | none =>
        rw [hr] at hch
        simp only [hmk, List.cons_append, List.length_cons, List.length_append, List.append_assoc] at hch ⊢
        rw [Function.iterate_succ_apply, hpush hch, Nat.add_comm (toToks a).length, Function.iterate_add_apply]
        have ha := iha (tok :: revPref) (toToks b ++ suf)
        cases ha' : rawNextStep a with
        | some a' =>
            rw [ha'] at ha; rw [hdone ha.1]
            simp only [rawStepOr2, ha.1, ha.2, hmk, List.cons_append, List.reverse_cons, List.append_assoc,
              List.nil_append, true_and]
        | none =>
            rw [ha'] at ha; rw [ha]
            have hb := ihb ((toToks a).reverse ++ tok :: revPref) suf
            cases hb' : rawNextStep b with
            | some b' =>
                rw [hb'] at hb
                simp only [rawStepOr2, Option.map_some, hb.1, hb.2, hmk, List.cons_append, List.reverse_append,
                  List.reverse_reverse, List.reverse_cons, List.append_assoc, List.nil_append, true_and]
            | none =>
                rw [hb'] at hb; simp only [rawStepOr2, Option.map_none, hb, List.reverse_cons,
                  List.reverse_append, List.append_assoc, List.singleton_append]
  refine SLLTerm.inductWithList
    (P := fun t => ∀ revPref suf,
      let res := Nat.iterate scanTokStep (toToks t).length (false, revPref, toToks t ++ suf)
      match rawNextStep t with
      | some t' => res.1 = true ∧ res.2.1.reverse ++ res.2.2 = revPref.reverse ++ toToks t' ++ suf
      | none => res = (false, (toToks t).reverse ++ revPref, suf))
    (Q := fun ts => ∀ revPref suf,
      let res := Nat.iterate scanTokStep (toToksList ts).length (false, revPref, toToksList ts ++ suf)
      match rawNextStepList ts with
      | some ts' => res.1 = true ∧ res.2.1.reverse ++ res.2.2 = revPref.reverse ++ toToksList ts' ++ suf
      | none => res = (false, (toToksList ts).reverse ++ revPref, suf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x revPref suf; simp [toToks, rawNextStep, rawContractRoot?, scanTokStep, contractHeadToks]
  · intro revPref suf; simp [toToks, rawNextStep, rawContractRoot?, scanTokStep, contractHeadToks]
  · exact fun a b iha ihb => h_bin .letUnit .letUnit a b (fun _ _ => rfl) (by rw [rawNextStep]) iha ihb
  · exact fun u ihu => h_unary_nc .lam .lam u (fun _ => rfl) (fun _ => rfl) (by rw [rawNextStep]; rfl) ihu
  · exact fun u v ihu ihv => h_bin .app .app u v (fun _ _ => rfl) (by rw [rawNextStep]) ihu ihv
  · exact fun u v ihu ihv => h_bin .pair .pair u v (fun _ _ => rfl) (by rw [rawNextStep]) ihu ihv
  · exact fun a b iha ihb => h_bin .letPair .letPair a b (fun _ _ => rfl) (by rw [rawNextStep]) iha ihb
  · exact fun u ihu => h_unary_nc .inl .inl u (fun _ => rfl) (fun _ => rfl) (by rw [rawNextStep]; rfl) ihu
  · exact fun u ihu => h_unary_nc .inr .inr u (fun _ => rfl) (fun _ => rfl) (by rw [rawNextStep]; rfl) ihu
  · intro env s u₁ u₂ ihe ihs ih1 ih2 revPref suf
    dsimp only; rw [rawNextStep]
    have hch := contractHeadToks_toToks (.caseSum env s u₁ u₂) suf
    cases hr : rawContractRoot? (.caseSum env s u₁ u₂) with
    | some r =>
        rw [hr] at hch
        simp only [toToks, List.cons_append, List.length_cons, Function.iterate_succ_apply,
          scanTokStep, Bool.false_eq_true, ↓reduceIte, Option.map_some] at hch ⊢
        rw [hch, scanTokStep_done]; exact ⟨rfl, by simp [List.append_assoc]⟩
    | none =>
        rw [hr] at hch
        simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.append_assoc] at hch ⊢
        rw [Function.iterate_succ_apply, hpush hch]
        rw [show (toToks s).length + ((toToksList env).length + ((toToks u₁).length + (toToks u₂).length)) =
          (toToks u₂).length + ((toToks u₁).length + ((toToksList env).length + (toToks s).length)) by omega]
        rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
        have hs := ihs (.caseSum env.length :: revPref) (toToksList env ++ (toToks u₁ ++ (toToks u₂ ++ suf)))
        cases hs' : rawNextStep s with
        | some s' =>
            rw [hs'] at hs; rw [hdone hs.1, hdone hs.1, hdone hs.1]
            simp only [hs.1, hs.2, toToks, List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append,
              true_and]
        | none =>
            rw [hs'] at hs; rw [hs]
            have he := ihe ((toToks s).reverse ++ .caseSum env.length :: revPref) (toToks u₁ ++ (toToks u₂ ++ suf))
            cases he' : rawNextStepList env with
            | some env' =>
                rw [he'] at he; rw [hdone he.1, hdone he.1]
                have hlen_e : env'.length = env.length := by
                  clear * - he'; induction env generalizing env' with
                  | nil => simp [rawNextStepList] at he'
                  | cons t ts ih =>
                      rw [rawNextStepList] at he'
                      cases ht' : rawNextStep t with
                      | some t' => simp [rawStepOr2, ht'] at he'; subst he'; rfl
                      | none =>
                          simp only [rawStepOr2, ht', Option.map_eq_some_iff] at he'
                          rcases he' with ⟨ts', hts', rfl⟩; simp [ih ts' hts']
                simp only [he.1, he.2, toToks, hlen_e, List.cons_append, List.reverse_append, List.reverse_reverse,
                  List.reverse_cons, List.append_assoc, List.nil_append, true_and]
            | none =>
                rw [he'] at he; rw [he]
                have h1 := ih1 ((toToksList env).reverse ++ ((toToks s).reverse ++ .caseSum env.length :: revPref))
                  (toToks u₂ ++ suf)
                cases h1' : rawNextStep u₁ with
                | some u₁' =>
                    rw [h1'] at h1; rw [hdone h1.1]
                    simp only [rawStepOr2, h1.1, h1.2, toToks, List.cons_append, List.reverse_append,
                      List.reverse_reverse,
                      List.reverse_cons, List.append_assoc, List.nil_append, true_and]
                | none =>
                    rw [h1'] at h1; rw [h1]
                    have h2 := ih2 ((toToks u₁).reverse ++ ((toToksList env).reverse ++ ((toToks s).reverse ++
                      .caseSum env.length :: revPref))) suf
                    cases h2' : rawNextStep u₂ with
                    | some u₂' =>
                        rw [h2'] at h2
                        simp only [rawStepOr2, Option.map_some, h2.1, h2.2, toToks, List.cons_append,
                        List.reverse_append,
                          List.reverse_reverse, List.reverse_cons, List.append_assoc, List.nil_append, true_and]
                    | none =>
                        rw [h2'] at h2
                        simp only [rawStepOr2, Option.map_none, h2, List.reverse_cons, List.reverse_append,
                          List.append_assoc, List.singleton_append]
  · exact fun u ihu => h_unary_nc .tLam .tLam u (fun _ => rfl) (fun _ => rfl) (by rw [rawNextStep]; rfl) ihu
  · intro u ihu revPref suf
    dsimp only; rw [rawNextStep]
    have hch := contractHeadToks_toToks (.tApp u) suf
    cases hr : rawContractRoot? (.tApp u) with
    | some r =>
        rw [hr] at hch
        simp only [toToks, List.cons_append, List.length_cons, Function.iterate_succ_apply,
          scanTokStep, Bool.false_eq_true, ↓reduceIte, Option.map_some] at hch ⊢
        rw [hch, scanTokStep_done]; exact ⟨rfl, by simp [List.append_assoc]⟩
    | none =>
        rw [hr] at hch
        simp only [toToks, List.cons_append, List.length_cons] at hch ⊢
        rw [Function.iterate_succ_apply, hpush hch]
        have hu := ihu (.tApp :: revPref) suf
        cases hu' : rawNextStep u with
        | some u' =>
            rw [hu'] at hu
            simp only [Option.map_some, hu.1, hu.2, toToks, List.cons_append, List.reverse_cons, List.append_assoc,
              List.nil_append, true_and]
        | none =>
            rw [hu'] at hu
            simp only [Option.map_none, hu, List.reverse_cons, List.append_assoc, List.singleton_append]
  · intro args v iha ihv revPref suf
    dsimp only; rw [rawNextStep]; simp only [rawContractRoot?]
    have hch : contractHeadToks (.promote args.length :: (toToksList args ++ toToks v ++ suf)) = none := rfl
    simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.append_assoc] at hch ⊢
    rw [Function.iterate_succ_apply, hpush hch, Nat.add_comm (toToksList args).length, Function.iterate_add_apply]
    have ha := iha (.promote args.length :: revPref) (toToks v ++ suf)
    cases ha' : rawNextStepList args with
    | some args' =>
        rw [ha'] at ha; rw [hdone ha.1]
        have hlen_a : args'.length = args.length := by
          clear * - ha'; induction args generalizing args' with
          | nil => simp [rawNextStepList] at ha'
          | cons t ts ih =>
              rw [rawNextStepList] at ha'
              cases ht' : rawNextStep t with
              | some t' => simp [rawStepOr2, ht'] at ha'; subst ha'; rfl
              | none =>
                  simp only [rawStepOr2, ht', Option.map_eq_some_iff] at ha'
                  rcases ha' with ⟨ts', hts', rfl⟩; simp [ih ts' hts']
        simp only [rawStepOr2, ha.1, ha.2, toToks, hlen_a, List.cons_append, List.reverse_cons, List.append_assoc,
          List.nil_append, true_and]
    | none =>
        rw [ha'] at ha; rw [ha]
        have hv := ihv ((toToksList args).reverse ++ .promote args.length :: revPref) suf
        cases hv' : rawNextStep v with
        | some v' =>
            rw [hv'] at hv
            simp only [rawStepOr2, Option.map_some, hv.1, hv.2, toToks, List.cons_append, List.reverse_append,
              List.reverse_reverse, List.reverse_cons, List.append_assoc, List.nil_append, true_and]
        | none =>
            rw [hv'] at hv; simp only [rawStepOr2, Option.map_none, hv, List.reverse_cons,
              List.reverse_append, List.append_assoc, List.singleton_append]
  · exact fun r z u ihz ihu => h_bin (.letBang r) (.letBang r) z u (fun _ _ => rfl) (by rw [rawNextStep]) ihz ihu
  · intro revPref suf; simp [toToksList, rawNextStepList]
  · intro t ts iht ihts revPref suf
    dsimp only; rw [rawNextStepList]
    simp only [toToksList, List.length_append, List.append_assoc]
    rw [Nat.add_comm (toToks t).length, Function.iterate_add_apply]
    have ht := iht revPref (toToksList ts ++ suf)
    cases ht' : rawNextStep t with
    | some t' =>
        rw [ht'] at ht; rw [hdone ht.1]
        simp only [rawStepOr2, ht.1, ht.2, toToksList, List.append_assoc, true_and]
    | none =>
        rw [ht'] at ht; rw [ht]
        have hts := ihts ((toToks t).reverse ++ revPref) suf
        cases hts' : rawNextStepList ts with
        | some ts' =>
            rw [hts'] at hts
            simp only [rawStepOr2, Option.map_some, hts.1, hts.2, toToksList, List.reverse_append,
              List.reverse_reverse, List.append_assoc, true_and]
        | none =>
            rw [hts'] at hts; simp only [rawStepOr2, Option.map_none, hts, List.reverse_append, List.append_assoc]

/-- Exact simulation of `rawNextStep` on preorder Polish token streams:
`stepRawToks (toToks t) = toToks ((rawNextStep t).getD t)`. -/
theorem stepRawToks_toToks (t : SLLTerm) :
    stepRawToks (toToks t) = match rawNextStep t with | some t' => toToks t' | none => toToks t := by
  unfold stepRawToks
  have h := scanTokStep_toToks_all.1 t [] []
  simp only [List.append_nil] at h
  cases hn : rawNextStep t with
  | some t' => rw [hn] at h; simpa using h.2
  | none => rw [hn] at h; rw [h]; simp

/-- Single-step decoder state transition `(done, tags, revOut, rem)` for reading `decodeWordSLL`
directly from a preorder Polish token stream. -/
def decodeTokStep (st : Bool × List (Option Bool) × SLLWord × List SLLTok) :
    Bool × List (Option Bool) × SLLWord × List SLLTok :=
  if st.1 then st
  else
    match st.2.2.2 with
    | .letBang r :: .var i :: rest =>
        let tag := (st.2.1[i]?).join
        (false, List.replicate r tag ++ st.2.1, st.2.2.1, rest)
    | .lam :: rest =>
        (false, none :: st.2.1, st.2.2.1, rest)
    | .app :: .var i :: rest =>
        match (st.2.1[i]?).join with
        | some b => (false, st.2.1, b :: st.2.2.1, rest)
        | none => (true, st.2.1, st.2.2.1, [])
    | _ => (true, st.2.1, st.2.2.1, [])

/-- Token-level decoder realizing `decodeWordSLL` on preorder Polish token streams. -/
def decodeWordToks : List SLLTok → SLLWord
  | .tLam :: .lam :: .lam :: body =>
      let res := Nat.iterate decodeTokStep body.length (false, [some true, some false], [], body)
      res.2.2.1.reverse
  | _ => []

/-- `decodeTokStep` is idempotent once `done = true`. -/
theorem decodeTokStep_done (tags : List (Option Bool)) (revOut : SLLWord) (rem : List SLLTok) :
    ∀ n, Nat.iterate decodeTokStep n (true, tags, revOut, rem) = (true, tags, revOut, rem)
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact decodeTokStep_done tags revOut rem n

/-- `decodeTokStep` iterated over `toToks t` computes `decodeWordBody`. -/
theorem decodeTokStep_toToks :
    ∀ (t : SLLTerm) (n : Nat) (tags : List (Option Bool)) (revOut : SLLWord),
      (toToks t).length ≤ n →
      (Nat.iterate decodeTokStep n (false, tags, revOut, toToks t)).2.2.1.reverse =
        revOut.reverse ++ decodeWordBody tags t
  | .letBang r z u, n, tags, revOut, hn => by
      cases z with
      | var i =>
          cases n with
          | zero => simp [toToks] at hn
          | succ n' =>
              rw [Function.iterate_succ_apply]
              simp only [toToks, List.cons_append, List.nil_append, decodeTokStep, Bool.false_eq_true, ↓reduceIte]
              have hn' : (toToks u).length ≤ n' := by simp [toToks] at hn; omega
              exact decodeTokStep_toToks u n' (List.replicate r (tags[i]?).join ++ tags) revOut hn'
      | _ =>
          cases n with
          | zero => simp [toToks] at hn
          | succ n' =>
              rw [Function.iterate_succ_apply]
              simp [toToks, decodeTokStep, decodeTokStep_done, decodeWordBody]
  | .lam u, n, tags, revOut, hn => by
      cases n with
      | zero => simp [toToks] at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          simp only [toToks, decodeTokStep, Bool.false_eq_true, ↓reduceIte]
          have hn' : (toToks u).length ≤ n' := by simp [toToks] at hn; omega
          exact decodeTokStep_toToks u n' (none :: tags) revOut hn'
  | .app u v, n, tags, revOut, hn => by
      cases u with
      | var i =>
          cases n with
          | zero => simp [toToks] at hn
          | succ n' =>
              rw [Function.iterate_succ_apply]
              simp only [toToks, List.cons_append, List.nil_append, decodeTokStep, Bool.false_eq_true, ↓reduceIte]
              cases hget : (tags[i]?).join with
              | none => simp [decodeTokStep_done, decodeWordBody, hget]
              | some b =>
                  have hn' : (toToks v).length ≤ n' := by simp [toToks] at hn; omega
                  rw [decodeTokStep_toToks v n' tags (b :: revOut) hn']
                  simp [decodeWordBody, hget, List.reverse_cons, List.append_assoc]
      | _ =>
          cases n with
          | zero => simp [toToks] at hn
          | succ n' =>
              rw [Function.iterate_succ_apply]
              simp [toToks, decodeTokStep, decodeTokStep_done, decodeWordBody]
  | .var _, n, _, _, hn | .unitVal, n, _, _, hn | .letUnit _ _, n, _, _, hn
  | .pair _ _, n, _, _, hn | .letPair _ _, n, _, _, hn | .inl _, n, _, _, hn
  | .inr _, n, _, _, hn | .caseSum _ _ _ _, n, _, _, hn | .tLam _, n, _, _, hn
  | .tApp _, n, _, _, hn | .promote _ _, n, _, _, hn => by
      cases n with
      | zero => simp [toToks] at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          simp [toToks, decodeTokStep, decodeTokStep_done, decodeWordBody]

/-- `decodeWordToks (toToks t) = decodeWordSLL t` for every `SLL2` term `t`. -/
theorem decodeWordToks_toToks (t : SLLTerm) : decodeWordToks (toToks t) = decodeWordSLL t := by
  cases t with
  | tLam u =>
      cases u with
      | lam v =>
          cases v with
          | lam body =>
              simp only [toToks, decodeWordToks, decodeWordSLL]
              simpa using decodeTokStep_toToks body (toToks body).length [some true, some false] [] (Nat.le_refl _)
          | _ => simp [toToks, decodeWordToks, decodeWordSLL]
      | _ => simp [toToks, decodeWordToks, decodeWordSLL]
  | _ => simp [toToks, decodeWordToks, decodeWordSLL]


end PNP.SoftLinearLogic
