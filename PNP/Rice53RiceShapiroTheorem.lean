/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rice53RicesTheoremCore
import Mathlib.Data.Set.Card

/-!
# The Rice–Shapiro Theorem and Exact Arithmetical Classification (Rice 1953)

This module formalizes the full bidirectional **Rice–Shapiro Theorem** characterizing
recursively enumerable extensional index sets, together with the exact arithmetical
classification of canonical semantic index sets (`FIN`, `INF`, `TOT`, `COFIN`, `EQ_L`,
`HAS_AT_LEAST_K`) and kernel-verified concrete `Nat.Partrec.Code` witnesses, following
H. G. Rice, *Classes of recursively enumerable sets and their decision problems*,
Transactions of the American Mathematical Society 74(2):358–366 (March 1953),
`doi:10.1090/s0002-9947-1953-0053041-6`.

## Main Results

1. **Effective Scott-Openness (`IsEffectivelyOpen`):**
   - `FiniteMemberCodes 𝒜 := { k : ℕ | ∃ D : Finset ℕ, finsetCode D = k ∧ (D : Set ℕ) ∈ 𝒜 }`,
   - `IsEffectivelyOpen 𝒜` requires that (i) an RE set `L` belongs to `𝒜` iff some finite
     subset `D ⊆ L` belongs to `𝒜`, and (ii) `FiniteMemberCodes 𝒜` is recursively enumerable.
2. **Flagship Theorem 2 — Rice–Shapiro Theorem (`rice53_rice_shapiro_theorem`):**
   - **Forward (`rice53_shapiro_forward`):** `REPred (IndexSet 𝒜) → IsEffectivelyOpen 𝒜`,
     proved via upward monotonicity (`shapiro_monotone`, using `Partrec.merge'` and `smn`
     to reduce `Kᶜ` to `IndexSet 𝒜`), finite-support compactness (`shapiro_finite_support`,
     halting enumeration at the stage when `x ∈ K` terminates so `Kᶜ ≤_m IndexSet 𝒜`), and
     pullback along `codeOfBitmask` (`shapiro_finite_members_re`).
   - **Backward (`rice53_shapiro_backward`):** `IsEffectivelyOpen 𝒜 → REPred (IndexSet 𝒜)`,
     proved by an explicit dovetailing semidecider over bitmask–stage pairs `(k, t)` verifying
     that `k` is enumerated in `FiniteMemberCodes 𝒜` by stage `t` and every element of
     `decodeFinset k` enters `WStage t e`.
3. **Flagship Theorem 3 — Exact Arithmetical Classification & Concrete Witnesses
   (`rice53_classification_and_witnesses`):**
   - `FIN := { e | (W e).Finite }` is neither `RE` nor `co-RE`.
   - `INF := { e | (W e).Infinite }` is neither `RE` nor `co-RE`.
   - `TOT := { e | ∀ n, (phi e n).Dom }` (`= { e | W e = Set.univ }`) is neither `RE` nor `co-RE`.
   - `COFIN := { e | (W e)ᶜ.Finite }` is neither `RE` nor `co-RE`.
   - `EQ_L L := { e | W e = L }` for any nonempty RE set `L` is neither `RE` nor `co-RE`
     (while `EQ_L ∅ = EMPTY` is `co-RE \ RE`).
   - `HAS_AT_LEAST_K k := { e | (k : ENat) ≤ (W e).encard }` is `RE` yet not `co-RE` for
     every `k ≥ 1` (proved directly via `rice53_shapiro_backward`!).
   - Concrete kernel-verified `Nat.Partrec.Code` programs `emptyCode` (`∅`),
     `singletonZeroCode` (`{0}`), `univCode` (`Set.univ`), and `codeOfFinset {1, 3}`
     (`{1, 3}`, bitmask `10`) proved directly inside the Lean kernel.
-/

namespace PNP.Rice53

open Encodable Denumerable
open Nat.Partrec (Code)

/-! ## Section 1: Effective Scott-Openness and Finite-Member Bitmask Index Sets -/

/-- The canonical finite-member index set of `𝒜`: bitmask codes `finsetCode D` of finite sets
`D : Finset ℕ` whose coercion `(D : Set ℕ)` belongs to `𝒜`. -/
def FiniteMemberCodes (𝒜 : Set (Set ℕ)) : Set ℕ :=
  { k : ℕ | ∃ D : Finset ℕ, finsetCode D = k ∧ (D : Set ℕ) ∈ 𝒜 }

/-- Membership in `FiniteMemberCodes 𝒜` is equivalent to `(decodeFinset k : Set ℕ) ∈ 𝒜`. -/
@[simp]
theorem mem_FiniteMemberCodes_iff (𝒜 : Set (Set ℕ)) (k : ℕ) :
    k ∈ FiniteMemberCodes 𝒜 ↔ (decodeFinset k : Set ℕ) ∈ 𝒜 := by
  constructor
  · rintro ⟨D, rfl, hD⟩
    simpa using hD
  · intro hk
    exact ⟨decodeFinset k, finsetCode_decodeFinset k, hk⟩

/-- **Effective Scott-Openness (`IsEffectivelyOpen 𝒜`):** `𝒜` is compact and upward-monotone
on RE sets (an RE set `L` belongs to `𝒜` iff some finite `D ⊆ L` belongs to `𝒜`), and its
canonical finite-member index set `FiniteMemberCodes 𝒜` is recursively enumerable. -/
def IsEffectivelyOpen (𝒜 : Set (Set ℕ)) : Prop :=
  (∀ L : Set ℕ, isRE L → (L ∈ 𝒜 ↔ ∃ D : Finset ℕ, (D : Set ℕ) ⊆ L ∧ (D : Set ℕ) ∈ 𝒜)) ∧
    REPred (FiniteMemberCodes 𝒜)

/-! ## Section 2: Forward Direction of Rice–Shapiro (Necessity) -/

/-- **Upward Monotonicity (`shapiro_monotone`):** If `IndexSet 𝒜` is `RE`, then `𝒜` is
upward-closed on RE sets (`L₁ ⊆ L₂ → L₁ ∈ 𝒜 → L₂ ∈ 𝒜`). Otherwise `Kᶜ ≤_m IndexSet 𝒜`. -/
theorem shapiro_monotone {𝒜 : Set (Set ℕ)} (hRE : REPred (IndexSet 𝒜))
    {L₁ L₂ : Set ℕ} (h₁ : isRE L₁) (h₂ : isRE L₂) (hSub : L₁ ⊆ L₂) (hMem : L₁ ∈ 𝒜) :
    L₂ ∈ 𝒜 := by
  by_contra hNotMem
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  have hf₁ : Partrec (fun p : ℕ × ℕ => phi e₁ p.2) :=
    partrec₂_phi.comp (Computable.const e₁) Computable.snd
  have hf₂ : Partrec (fun p : ℕ × ℕ => (phi p.1 p.1).bind fun _ => phi e₂ p.2) :=
    (partrec₂_phi.comp Computable.fst Computable.fst).bind
      (partrec₂_phi.comp (Computable.const e₂) (Computable.snd.comp Computable.fst)).to₂
  obtain ⟨g, hgRec, hgSpec⟩ := Partrec.merge' hf₁ hf₂
  have hg₂ : Partrec₂ (fun x y : ℕ => g (x, y)) := hgRec
  obtain ⟨s, hsComp, hsEval⟩ := smn hg₂
  have hRed : ManyOneRed Kᶜ (IndexSet 𝒜) := by
    refine ⟨s, hsComp, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have hW : W (s x) = W e₂ := by
        ext y
        simp only [W, Set.mem_ofPred_eq, hsEval]
        rw [(hgSpec (x, y)).2]
        simp only [Part.bind_dom]
        constructor
        · rintro (hy₁ | ⟨_, hy₂⟩)
          · exact hSub hy₁
          · exact hy₂
        · intro hy₂
          exact Or.inr ⟨hx, hy₂⟩
      simp only [Set.mem_compl_iff, IndexSet, Set.mem_ofPred_eq, hW]
      exact ⟨fun h => absurd hx h, fun h => absurd h hNotMem⟩
    · have hW : W (s x) = W e₁ := by
        ext y
        simp only [W, Set.mem_ofPred_eq, hsEval]
        rw [(hgSpec (x, y)).2]
        simp only [Part.bind_dom]
        constructor
        · rintro (hy₁ | ⟨hdom, _⟩)
          · exact hy₁
          · exact absurd hdom hx
        · intro hy₁
          exact Or.inl hy₁
      simp only [Set.mem_compl_iff, IndexSet, Set.mem_ofPred_eq, hW]
      exact ⟨fun _ => hMem, fun _ => hx⟩
  exact not_re_of_K_compl_red hRed hRE

/-- **Finite-Support Compactness (`shapiro_finite_support`):** If `IndexSet 𝒜` is `RE` and an
RE set `L` belongs to `𝒜`, then some finite subset `D ⊆ L` already belongs to `𝒜`. Otherwise
constructing `g(x)` to simulate `L` while `x ∉ K` and freeze at a finite stage if `x ∈ K`
reduces `Kᶜ` to `IndexSet 𝒜`. -/
theorem shapiro_finite_support {𝒜 : Set (Set ℕ)} (hRE : REPred (IndexSet 𝒜))
    {L : Set ℕ} (hL : isRE L) (hMem : L ∈ 𝒜) :
    ∃ D : Finset ℕ, (D : Set ℕ) ⊆ L ∧ (D : Set ℕ) ∈ 𝒜 := by
  by_contra hNoFin
  push Not at hNoFin
  obtain ⟨e, rfl⟩ := hL
  have hStep : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      (phiN p.2 e p.1.2).isSome && !(phiN p.2 p.1.1 p.1.1).isSome) := by
    have h1 : Primrec (fun p : (ℕ × ℕ) × ℕ => (phiN p.2 e p.1.2).isSome) :=
      Primrec.option_isSome.comp <|
        primrec_phiN.comp <|
          (Primrec.snd.pair (Primrec.const e)).pair (Primrec.snd.comp Primrec.fst)
    have h2 : Primrec (fun p : (ℕ × ℕ) × ℕ => !(phiN p.2 p.1.1 p.1.1).isSome) :=
      Primrec.not.comp <|
        Primrec.option_isSome.comp <|
          primrec_phiN.comp <|
            (Primrec.snd.pair (Primrec.fst.comp Primrec.fst)).pair
              (Primrec.fst.comp Primrec.fst)
    exact Primrec.and.comp h1 h2
  let pred : (ℕ × ℕ) → ℕ →. Bool := fun p k =>
    Part.some ((phiN k e p.2).isSome && !(phiN k p.1 p.1).isSome)
  have hg : Partrec₂ (fun x y : ℕ => Nat.rfind (pred (x, y))) :=
    Partrec.rfind hStep.to_comp.partrec
  obtain ⟨s, hsComp, hsEval⟩ := smn hg
  have hRed : ManyOneRed Kᶜ (IndexSet 𝒜) := by
    refine ⟨s, hsComp, fun x => ?_⟩
    by_cases hx : x ∈ K
    · obtain ⟨k₀, hk₀⟩ := (mem_W_iff_exists_stage x x).mp hx
      have hSub : W (s x) ⊆ W e := by
        intro y hy
        have hdom : (Nat.rfind (pred (x, y))).Dom := by simpa [W, hsEval] using hy
        rw [Nat.rfind_dom] at hdom
        obtain ⟨k, hk, _⟩ := hdom
        have htrue : (phiN k e y).isSome = true ∧ (phiN k x x).isSome = false := by
          simpa [pred, Part.mem_some_iff, Bool.and_eq_true] using hk
        exact WStage_subset_W k e htrue.1
      have hFin : (W (s x)).Finite := by
        refine (Finset.range k₀).finite_toSet.subset fun y hy => ?_
        have hdom : (Nat.rfind (pred (x, y))).Dom := by simpa [W, hsEval] using hy
        rw [Nat.rfind_dom] at hdom
        obtain ⟨k, hk, _⟩ := hdom
        have htrue : (phiN k e y).isSome = true ∧ (phiN k x x).isSome = false := by
          simpa [pred, Part.mem_some_iff, Bool.and_eq_true] using hk
        have hlt : k < k₀ := by
          by_contra hge
          have hle : k₀ ≤ k := Nat.le_of_not_lt hge
          have hkmono : x ∈ WStage k x := WStage_mono hle x hk₀
          have : (phiN k x x).isSome = true := hkmono
          rw [htrue.2] at this
          exact Bool.false_ne_true this
        have hylt : y < k := WStage_lt k e y htrue.1
        exact Finset.mem_range.mpr (lt_trans hylt hlt)
      have hNotIn : W (s x) ∉ 𝒜 := by
        have hcoe : (hFin.toFinset : Set ℕ) = W (s x) := hFin.coe_toFinset
        rw [← hcoe]
        exact hNoFin hFin.toFinset (by rwa [hcoe])
      simp only [Set.mem_compl_iff, IndexSet, Set.mem_ofPred_eq]
      exact ⟨fun h => absurd hx h, fun h => absurd h hNotIn⟩
    · have hW : W (s x) = W e := by
        ext y
        simp only [W, Set.mem_ofPred_eq, hsEval]
        rw [Nat.rfind_dom]
        constructor
        · rintro ⟨k, hk, _⟩
          have htrue : (phiN k e y).isSome = true := by
            have := (by simpa [pred, Part.mem_some_iff, Bool.and_eq_true] using hk :
              (phiN k e y).isSome = true ∧ (phiN k x x).isSome = false)
            exact this.1
          exact WStage_subset_W k e htrue
        · intro hy
          obtain ⟨k, hk⟩ := (mem_W_iff_exists_stage e y).mp hy
          have hnone : (phiN k x x).isSome = false := by
            cases hval : (phiN k x x).isSome
            · rfl
            · exact absurd (WStage_subset_W k x hval) hx
          refine ⟨k, ?_, fun _ => trivial⟩
          have : (phiN k e y).isSome = true := hk
          simp [pred, this, Option.isSome_eq_false_iff.mp hnone]
      simp only [Set.mem_compl_iff, IndexSet, Set.mem_ofPred_eq, hW]
      exact ⟨fun _ => hMem, fun _ => hx⟩
  exact not_re_of_K_compl_red hRed hRE

/-- **Finite-Member Enumeration (`shapiro_finite_members_re`):** If `IndexSet 𝒜` is `RE`, then
`FiniteMemberCodes 𝒜` is `RE`, obtained by pulling back `IndexSet 𝒜` along the primitive-
recursive bitmask compiler `k ↦ encode (codeOfBitmask k)`. -/
theorem shapiro_finite_members_re {𝒜 : Set (Set ℕ)} (hRE : REPred (IndexSet 𝒜)) :
    REPred (FiniteMemberCodes 𝒜) := by
  have hRed : ManyOneRed (FiniteMemberCodes 𝒜) (IndexSet 𝒜) := by
    refine ⟨fun k => encode (codeOfBitmask k),
      (Primrec.encode.comp primrec_codeOfBitmask).to_comp, fun k => ?_⟩
    rw [mem_FiniteMemberCodes_iff, IndexSet, Set.mem_ofPred_eq, W_codeOfBitmask]
  exact hRed.re_of hRE

/-- **Rice–Shapiro Forward Direction (Necessity):** Every recursively enumerable extensional
index set `IndexSet 𝒜` arises from an effectively Scott-open family `𝒜`. -/
theorem rice53_shapiro_forward {𝒜 : Set (Set ℕ)} (hRE : REPred (IndexSet 𝒜)) :
    IsEffectivelyOpen 𝒜 := by
  refine ⟨fun L hL => ⟨shapiro_finite_support hRE hL, ?_⟩, shapiro_finite_members_re hRE⟩
  rintro ⟨D, hSub, hD⟩
  exact shapiro_monotone hRE (isRE_finset D) hL hSub hD

/-! ## Section 3: Backward Direction of Rice–Shapiro (Sufficiency) and Main Equivalence -/

/-- Executable primitive-recursive verifier checking whether every bit set in `k` belongs to
the finite stage `WStage t e`. -/
def allInStage (k t e : ℕ) : Bool :=
  (List.range k).foldl (fun acc x => acc && (!k.testBit x || (phiN t e x).isSome)) true

private theorem foldl_and_bool (l : List ℕ) (p : ℕ → Bool) (init : Bool) :
    l.foldl (fun acc x => acc && p x) init = true ↔ init = true ∧ ∀ x ∈ l, p x = true := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

/-- `allInStage k t e = true` iff `(decodeFinset k : Set ℕ) ⊆ WStage t e`. -/
theorem allInStage_eq_true_iff (k t e : ℕ) :
    allInStage k t e = true ↔ (decodeFinset k : Set ℕ) ⊆ WStage t e := by
  unfold allInStage
  rw [foldl_and_bool]
  simp only [true_and, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h x hx
    have hbit : k.testBit x = true := (mem_decodeFinset_iff k x).mp (Finset.mem_coe.mp hx)
    have hlt : x < k := lt_of_testBit_eq_true hbit
    rcases h x hlt with hfalse | hsome
    · rw [hbit] at hfalse
      exact absurd hfalse.symm Bool.false_ne_true
    · exact hsome
  · intro h x _
    cases hbit : k.testBit x
    · exact Or.inl rfl
    · right
      exact h (Finset.mem_coe.mpr ((mem_decodeFinset_iff k x).mpr hbit))

/-- `allInStage` is primitive recursive in `((k, t), e)`. -/
theorem primrec_allInStage :
    Primrec (fun a : (ℕ × ℕ) × ℕ => allInStage a.1.1 a.1.2 a.2) := by
  unfold allInStage
  have hList : Primrec (fun a : (ℕ × ℕ) × ℕ => List.range a.1.1) :=
    Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)
  have hStep : Primrec₂ (fun (a : (ℕ × ℕ) × ℕ) (sx : Bool × ℕ) =>
      sx.1 && (!(a.1.1.testBit sx.2) || (phiN a.1.2 a.2 sx.2).isSome)) := by
    have hbit : Primrec (fun p : ((ℕ × ℕ) × ℕ) × (Bool × ℕ) => !(p.1.1.1.testBit p.2.2)) :=
      Primrec.not.comp <|
        primrec₂_testBit.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)
    have hphi : Primrec (fun p : ((ℕ × ℕ) × ℕ) × (Bool × ℕ) =>
        (phiN p.1.1.2 p.1.2 p.2.2).isSome) :=
      Primrec.option_isSome.comp <|
        primrec_phiN.comp <|
          ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.comp Primrec.fst)).pair
            (Primrec.snd.comp Primrec.snd)
    exact Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.or.comp hbit hphi)
  exact Primrec.list_foldl hList (Primrec.const true) hStep

/-- **Rice–Shapiro Backward Direction (Sufficiency):** Every effectively Scott-open family `𝒜`
has a recursively enumerable index set `IndexSet 𝒜`, witnessed by an explicit dovetailing
semidecider over bitmask–stage pairs `(k, t)`. -/
theorem rice53_shapiro_backward {𝒜 : Set (Set ℕ)} (hOpen : IsEffectivelyOpen 𝒜) :
    REPred (IndexSet 𝒜) := by
  obtain ⟨hChar, hFinRE⟩ := hOpen
  obtain ⟨eA, heA⟩ := (isRE_iff_rePred (FiniteMemberCodes 𝒜)).mpr hFinRE
  have hStep : Primrec₂ (fun e p : ℕ =>
      (phiN p.unpair.2 eA p.unpair.1).isSome && allInStage p.unpair.1 p.unpair.2 e) := by
    have h1 : Primrec (fun q : ℕ × ℕ => (phiN q.2.unpair.2 eA q.2.unpair.1).isSome) :=
      Primrec.option_isSome.comp <|
        primrec_phiN.comp <|
          ((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const eA)).pair
            (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
    have h2 : Primrec (fun q : ℕ × ℕ => allInStage q.2.unpair.1 q.2.unpair.2 q.1) :=
      primrec_allInStage.comp <|
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).pair
          Primrec.fst
    exact Primrec.and.comp h1 h2
  let pred : ℕ → ℕ →. Bool := fun e p =>
    Part.some ((phiN p.unpair.2 eA p.unpair.1).isSome && allInStage p.unpair.1 p.unpair.2 e)
  have hSearch : Partrec (fun e : ℕ => Nat.rfind (pred e)) :=
    Partrec.rfind hStep.to_comp.partrec
  refine hSearch.dom_re.of_eq fun e => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨p, hp, _⟩
    have hboth : (phiN p.unpair.2 eA p.unpair.1).isSome = true ∧
        allInStage p.unpair.1 p.unpair.2 e = true := by
      simpa [pred, Part.mem_some_iff, Bool.and_eq_true] using hp
    have hkMem : p.unpair.1 ∈ FiniteMemberCodes 𝒜 := by
      rw [← heA]
      exact WStage_subset_W p.unpair.2 eA hboth.1
    have hDMem : (decodeFinset p.unpair.1 : Set ℕ) ∈ 𝒜 :=
      (mem_FiniteMemberCodes_iff 𝒜 p.unpair.1).mp hkMem
    have hDSub : (decodeFinset p.unpair.1 : Set ℕ) ⊆ W e :=
      ((allInStage_eq_true_iff p.unpair.1 p.unpair.2 e).mp hboth.2).trans
        (WStage_subset_W p.unpair.2 e)
    exact (hChar (W e) (isRE_W e)).mpr ⟨decodeFinset p.unpair.1, hDSub, hDMem⟩
  · intro he
    obtain ⟨D, hDSub, hDMem⟩ := (hChar (W e) (isRE_W e)).mp he
    have hkMem : finsetCode D ∈ W eA := by
      rw [heA, mem_FiniteMemberCodes_iff]
      simpa using hDMem
    obtain ⟨t₀, ht₀⟩ := (mem_W_iff_exists_stage eA (finsetCode D)).mp hkMem
    obtain ⟨t₁, ht₁⟩ := finset_subset_WStage_of_subset_W hDSub
    let t := max t₀ t₁
    refine ⟨Nat.pair (finsetCode D) t, ?_, fun _ => trivial⟩
    have h1 : (phiN t eA (finsetCode D)).isSome = true :=
      WStage_mono (le_max_left t₀ t₁) eA ht₀
    have h2 : allInStage (finsetCode D) t e = true := by
      rw [allInStage_eq_true_iff, decodeFinset_finsetCode]
      exact ht₁.trans (WStage_mono (le_max_right t₀ t₁) e)
    simp [pred, h1, h2]

/-- **Flagship Theorem 2 — The Rice–Shapiro Theorem (`rice53_rice_shapiro_theorem`):**
For every family `𝒜 : Set (Set ℕ)` of sets of natural numbers, its extensional index set
`IndexSet 𝒜 = { e | W e ∈ 𝒜 }` is recursively enumerable if and only if `𝒜` is effectively
Scott-open (`IsEffectivelyOpen 𝒜`). -/
theorem rice53_rice_shapiro_theorem (𝒜 : Set (Set ℕ)) :
    REPred (IndexSet 𝒜) ↔ IsEffectivelyOpen 𝒜 :=
  ⟨rice53_shapiro_forward, rice53_shapiro_backward⟩

/-! ## Section 4: Exact Arithmetical Classification (`FIN`, `INF`, `TOT`, `COFIN`, `EQ_L`, `HAS_AT_LEAST_K`) -/

/-- The index set of finite RE sets: `FIN := { e : ℕ | (W e).Finite }`. -/
def FIN : Set ℕ :=
  { e : ℕ | (W e).Finite }

/-- The index set of infinite RE sets: `INF := { e : ℕ | (W e).Infinite }`. -/
def INF : Set ℕ :=
  { e : ℕ | (W e).Infinite }

/-- The index set of total partial recursive functions: `TOT := { e : ℕ | ∀ n, (phi e n).Dom }`. -/
def TOT : Set ℕ :=
  { e : ℕ | ∀ n : ℕ, (phi e n).Dom }

/-- The index set of cofinite RE sets: `COFIN := { e : ℕ | (W e)ᶜ.Finite }`. -/
def COFIN : Set ℕ :=
  { e : ℕ | (W e)ᶜ.Finite }

/-- The index set of all codes enumerating a fixed set `L : Set ℕ`: `EQ_L L := { e | W e = L }`. -/
def EQ_L (L : Set ℕ) : Set ℕ :=
  { e : ℕ | W e = L }

/-- The index set of RE sets containing at least `k` elements, formulated via `Set.encard`
(`ENat`) so that infinite RE sets satisfy `(k : ENat) ≤ (W e).encard` for every `k : ℕ`
(unlike `Set.ncard`, which returns `0` on infinite sets in Mathlib). -/
def HAS_AT_LEAST_K (k : ℕ) : Set ℕ :=
  { e : ℕ | (k : ENat) ≤ (W e).encard }

/-- `Set.univ` is recursively enumerable (witnessed by `Code.zero`). -/
theorem isRE_univ : isRE (Set.univ : Set ℕ) :=
  ⟨encode Code.zero, W_encode_zero⟩

/-- `∅` is recursively enumerable (witnessed by `codeOfFinset ∅`). -/
theorem isRE_empty : isRE (∅ : Set ℕ) := by
  simpa using isRE_finset ∅

/-- `TOT` coincides with the index set `{ e | W e = Set.univ }`. -/
theorem TOT_eq_IndexSet_univ : TOT = IndexSet { (Set.univ : Set ℕ) } := by
  ext e
  simp [TOT, IndexSet, W, Set.eq_univ_iff_forall]

/-- `FIN` is neither `RE` nor `co-RE`. -/
theorem FIN_not_re_not_core : ¬ REPred FIN ∧ ¬ REPred FINᶜ := by
  constructor
  · intro hRE
    have hIdx : REPred (IndexSet { L : Set ℕ | L.Finite }) := hRE
    have hUnivFin : (Set.univ : Set ℕ).Finite :=
      shapiro_monotone hIdx isRE_empty isRE_univ (Set.empty_subset _) Set.finite_empty
    exact Set.infinite_univ hUnivFin
  · intro hCoRE
    have hInf : REPred (IndexSet { L : Set ℕ | L.Infinite }) :=
      hCoRE.of_eq fun _ => Iff.rfl
    obtain ⟨D, _, hDInf⟩ := shapiro_finite_support hInf isRE_univ Set.infinite_univ
    exact hDInf D.finite_toSet

/-- `INF` is neither `RE` nor `co-RE`. -/
theorem INF_not_re_not_core : ¬ REPred INF ∧ ¬ REPred INFᶜ := by
  constructor
  · intro hRE
    exact FIN_not_re_not_core.2 (hRE.of_eq fun _ => Iff.rfl)
  · intro hCoRE
    exact FIN_not_re_not_core.1 <| hCoRE.of_eq fun e => by
      change ¬ ¬ (W e).Finite ↔ (W e).Finite
      exact not_not

/-- `TOT` (`= { e | W e = Set.univ }`) is neither `RE` nor `co-RE`. -/
theorem TOT_not_re_not_core : ¬ REPred TOT ∧ ¬ REPred TOTᶜ := by
  constructor
  · intro hRE
    have hIdx : REPred (IndexSet { (Set.univ : Set ℕ) }) := by
      rwa [← TOT_eq_IndexSet_univ]
    obtain ⟨D, _, hDUniv⟩ := shapiro_finite_support hIdx isRE_univ rfl
    have hUnivFin : (Set.univ : Set ℕ).Finite := hDUniv ▸ D.finite_toSet
    exact Set.infinite_univ hUnivFin
  · intro hCoRE
    have hIdx : REPred (IndexSet { L : Set ℕ | L ≠ Set.univ }) :=
      hCoRE.of_eq fun e => by
        change e ∈ TOTᶜ ↔ e ∈ IndexSet { L : Set ℕ | L ≠ Set.univ }
        rw [Set.mem_compl_iff, TOT_eq_IndexSet_univ]
        simp [IndexSet]
    have hNe : (Set.univ : Set ℕ) ≠ Set.univ :=
      shapiro_monotone hIdx isRE_empty isRE_univ (Set.empty_subset _)
        (Set.empty_ne_univ)
    exact hNe rfl

/-- `COFIN` is neither `RE` nor `co-RE`. -/
theorem COFIN_not_re_not_core : ¬ REPred COFIN ∧ ¬ REPred COFINᶜ := by
  constructor
  · intro hRE
    have hIdx : REPred (IndexSet { L : Set ℕ | Lᶜ.Finite }) := hRE
    obtain ⟨D, _, hDCofin⟩ := shapiro_finite_support hIdx isRE_univ (by simp)
    have hUnivFin : (Set.univ : Set ℕ).Finite := by
      have hunion : ((D : Set ℕ) ∪ (D : Set ℕ)ᶜ).Finite :=
        D.finite_toSet.union hDCofin
      simpa [Set.union_compl_self] using hunion
    exact Set.infinite_univ hUnivFin
  · intro hCoRE
    have hIdx : REPred (IndexSet { L : Set ℕ | Lᶜ.Infinite }) :=
      hCoRE.of_eq fun _ => Iff.rfl
    have hUnivComplInf : (Set.univ : Set ℕ)ᶜ.Infinite :=
      shapiro_monotone hIdx isRE_empty isRE_univ (Set.empty_subset _)
        (by simpa using Set.infinite_univ)
    exact hUnivComplInf (by simp)

/-- For every nonempty RE set `L`, `EQ_L L = { e | W e = L }` is neither `RE` nor `co-RE`. -/
theorem EQ_L_not_re_not_core {L : Set ℕ} (hRE_L : isRE L) (hNonempty : L.Nonempty) :
    ¬ REPred (EQ_L L) ∧ ¬ REPred (EQ_L L)ᶜ := by
  constructor
  · intro hRE
    have hIdx : REPred (IndexSet { L }) := hRE
    by_cases hFin : L.Finite
    · have hEqUniv : (Set.univ : Set ℕ) = L :=
        shapiro_monotone hIdx hRE_L isRE_univ (Set.subset_univ L) rfl
      exact Set.infinite_univ (hEqUniv ▸ hFin)
    · obtain ⟨D, _, hDEq⟩ := shapiro_finite_support hIdx hRE_L rfl
      exact hFin (hDEq ▸ D.finite_toSet)
  · intro hCoRE
    have hIdx : REPred (IndexSet { S : Set ℕ | S ≠ L }) :=
      hCoRE.of_eq fun e => by
        change e ∈ (EQ_L L)ᶜ ↔ e ∈ IndexSet { S : Set ℕ | S ≠ L }
        simp [EQ_L, IndexSet]
    have hEmptyNe : (∅ : Set ℕ) ≠ L := by
      intro h
      rcases hNonempty with ⟨x, hx⟩
      rw [← h] at hx
      exact hx
    have hLNe : L ≠ L :=
      shapiro_monotone hIdx isRE_empty hRE_L (Set.empty_subset L) hEmptyNe
    exact hLNe rfl

/-- Cardinality helper: `(k : ENat) ≤ L.encard` iff `L` contains a `Finset ℕ` of size at
least `k`. -/
theorem encard_ge_iff_exists_finset (L : Set ℕ) (k : ℕ) :
    (k : ENat) ≤ L.encard ↔ ∃ D : Finset ℕ, (D : Set ℕ) ⊆ L ∧ k ≤ D.card := by
  constructor
  · intro h
    by_cases hFin : L.Finite
    · refine ⟨hFin.toFinset, by simp, ?_⟩
      rw [hFin.encard_eq_coe_toFinset_card] at h
      exact Nat.cast_le.mp h
    · have hInf : L.Infinite := hFin
      obtain ⟨D, hDSub, hDCard⟩ := hInf.exists_subset_card_eq k
      exact ⟨D, hDSub, le_of_eq hDCard.symm⟩
  · rintro ⟨D, hSub, hCard⟩
    calc
      (k : ENat) ≤ (D.card : ENat) := Nat.cast_le.mpr hCard
      _ = (D : Set ℕ).encard := (Set.encard_coe_eq_coe_finsetCard D).symm
      _ ≤ L.encard := Set.encard_le_encard hSub

/-- Executable primitive-recursive bit-population counter for natural numbers. -/
def bitCount (m : ℕ) : ℕ :=
  (List.range m).foldl (fun acc x => if m.testBit x then acc + 1 else acc) 0

private theorem foldl_count_step (l : List ℕ) (p : ℕ → Bool) (init : ℕ) :
    l.foldl (fun acc x => if p x then acc + 1 else acc) init = init + l.countP p := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.countP_cons]
    cases p a <;> simp only [↓reduceIte, Bool.false_eq_true, ih] <;> omega

/-- `bitCount m` equals `(decodeFinset m).card`. -/
theorem bitCount_eq_card (m : ℕ) : bitCount m = (decodeFinset m).card := by
  unfold bitCount decodeFinset
  rw [foldl_count_step, zero_add]
  have hnodup : (List.range m).Nodup := List.nodup_range
  rw [Finset.card_filter]
  have hrange : (Finset.range m).val = ↑(List.range m) := rfl
  rw [Finset.sum_eq_multiset_sum, hrange]
  clear hnodup hrange
  induction List.range m with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons, Multiset.map_coe, List.map_cons, Multiset.sum_coe, List.sum_cons]
    have ih' : tl.countP (fun x => m.testBit x) =
        (tl.map fun x => if m.testBit x = true then 1 else 0).sum := by
      simpa using ih
    rw [ih']
    cases m.testBit a <;> simp [Nat.add_comm]

/-- `bitCount` is primitive recursive. -/
theorem primrec_bitCount : Primrec bitCount := by
  unfold bitCount
  have hStep : Primrec₂ (fun (m : ℕ) (sx : ℕ × ℕ) =>
      cond (m.testBit sx.2) (sx.1 + 1) sx.1) :=
    Primrec.cond
      (primrec₂_testBit.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  refine (Primrec.list_foldl Primrec.list_range (Primrec.const 0) hStep).of_eq fun m => ?_
  congr 1
  funext acc x
  cases m.testBit x <;> rfl

/-- **`HAS_AT_LEAST_K k ∈ RE \ co-RE` for every `k ≥ 1`:** Proved directly via
`rice53_shapiro_backward` and `IndexSet_not_core_of_empty_not_mem`. -/
theorem HAS_AT_LEAST_K_in_re_not_core {k : ℕ} (hk : 1 ≤ k) :
    REPred (HAS_AT_LEAST_K k) ∧ ¬ REPred (HAS_AT_LEAST_K k)ᶜ ∧
      ¬ ComputablePred (HAS_AT_LEAST_K k) := by
  let 𝒜 : Set (Set ℕ) := { L : Set ℕ | (k : ENat) ≤ L.encard }
  have hEq : HAS_AT_LEAST_K k = IndexSet 𝒜 := rfl
  have hRE : REPred (HAS_AT_LEAST_K k) := by
    rw [hEq]
    apply rice53_shapiro_backward
    refine ⟨fun L _ => ?_, ?_⟩
    · rw [show (L ∈ 𝒜) ↔ (k : ENat) ≤ L.encard from Iff.rfl, encard_ge_iff_exists_finset]
      constructor
      · rintro ⟨D, hSub, hCard⟩
        refine ⟨D, hSub, ?_⟩
        change (k : ENat) ≤ (D : Set ℕ).encard
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact Nat.cast_le.mpr hCard
      · rintro ⟨D, hSub, hMem⟩
        refine ⟨D, hSub, ?_⟩
        change (k : ENat) ≤ (D : Set ℕ).encard at hMem
        rw [Set.encard_coe_eq_coe_finsetCard] at hMem
        exact Nat.cast_le.mp hMem
    · have hPrim : PrimrecPred (fun m : ℕ => k ≤ bitCount m) :=
        Primrec.nat_le.comp (Primrec.const k) primrec_bitCount
      refine hPrim.computablePred.to_re.of_eq fun m => ?_
      change k ≤ bitCount m ↔ m ∈ FiniteMemberCodes 𝒜
      rw [mem_FiniteMemberCodes_iff, bitCount_eq_card]
      change k ≤ (decodeFinset m).card ↔ (k : ENat) ≤ (decodeFinset m : Set ℕ).encard
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_le.symm
  have hNotCore : ¬ REPred (HAS_AT_LEAST_K k)ᶜ := by
    rw [hEq]
    apply IndexSet_not_core_of_empty_not_mem
    · change ¬ ((k : ENat) ≤ (∅ : Set ℕ).encard)
      simp only [Set.encard_empty, nonpos_iff_eq_zero, Nat.cast_eq_zero]
      omega
    · refine ⟨encode Code.zero, ?_⟩
      change (k : ENat) ≤ (W (encode Code.zero)).encard
      rw [W_encode_zero, Set.Infinite.encard_eq Set.infinite_univ]
      exact le_top
  have hNotComp : ¬ ComputablePred (HAS_AT_LEAST_K k) := fun h => hNotCore h.not.to_re
  exact ⟨hRE, hNotCore, hNotComp⟩

/-! ## Section 5: Kernel-Verified Concrete `Nat.Partrec.Code` Witnesses -/

private theorem eval_pair_id_zero (x : ℕ) :
    (Code.pair Code.id Code.zero).eval x = Part.some (Nat.pair x 0) := by
  simp [Code.eval, Seq.seq, pure, PFun.pure]

private theorem eval_comp_pair_id_zero (c : Code) (x : ℕ) :
    (Code.comp c (Code.pair Code.id Code.zero)).eval x = c.eval (Nat.pair x 0) := by
  show Part.bind ((Code.pair Code.id Code.zero).eval x) (fun n => c.eval n) = c.eval (Nat.pair x 0)
  rw [eval_pair_id_zero, Part.bind_some]

private theorem eval_succ_zero (z : ℕ) :
    (Code.comp Code.succ Code.zero).eval z = Part.some 1 := by
  show Part.bind (Part.some 0) (fun n => Part.some (Nat.succ n)) = Part.some 1
  rw [Part.bind_some]

/-- Explicit `Nat.Partrec.Code` program that diverges on every input (`W = ∅`). -/
def emptyCode : Code :=
  Code.comp (Code.rfind' (Code.comp Code.succ Code.zero)) (Code.pair Code.id Code.zero)

/-- `emptyCode` diverges on every input `x : ℕ`. -/
theorem eval_emptyCode (x : ℕ) : emptyCode.eval x = Part.none := by
  rw [emptyCode, eval_comp_pair_id_zero]
  let f : ℕ →. Bool := fun n =>
    Part.map (fun m : ℕ => decide (m = 0))
      ((Code.comp Code.succ Code.zero).eval (Nat.pair x (n + 0)))
  have heval : (Code.rfind' (Code.comp Code.succ Code.zero)).eval (Nat.pair x 0) =
      (Nat.rfind f).map (· + 0) := by
    simp only [Code.eval, Nat.unpaired, Nat.unpair_pair, Part.map_eq_map, f]
  rw [heval]
  apply Part.ext
  intro y
  refine ⟨?_, fun h => False.elim h.fst⟩
  intro hy
  have hdom : (Nat.rfind f).Dom := (Part.dom_iff_mem.mpr ⟨y, hy⟩)
  rw [Nat.rfind_dom] at hdom
  obtain ⟨k, hk, _⟩ := hdom
  have hfk : f k = Part.some false := by
    simp [f, eval_succ_zero]
  rw [hfk, Part.mem_some_iff] at hk
  exact False.elim (Bool.false_ne_true hk.symm)

/-- The RE set of `emptyCode` is `∅`. -/
theorem W_emptyCode : W (encode emptyCode) = ∅ := by
  ext x
  simp [W, eval_emptyCode]

/-- Explicit `Nat.Partrec.Code` program halting solely on input `0` (`W = {0}`). -/
def singletonZeroCode : Code :=
  Code.comp (Code.rfind' Code.left) (Code.pair Code.id Code.zero)

/-- The RE set of `singletonZeroCode` is `{0}`. -/
theorem W_singletonZeroCode : W (encode singletonZeroCode) = {0} := by
  ext x
  rw [W_encode]
  change (singletonZeroCode.eval x).Dom ↔ x = 0
  rw [singletonZeroCode, eval_comp_pair_id_zero]
  let f : ℕ →. Bool := fun n =>
    Part.map (fun m : ℕ => decide (m = 0)) (Part.some (Nat.unpair (Nat.pair x (n + 0))).1)
  have heval : (Code.rfind' Code.left).eval (Nat.pair x 0) = (Nat.rfind f).map (· + 0) := by
    simp only [Code.eval, Nat.unpaired, Nat.unpair_pair, Part.map_eq_map, PFun.coe_val, f]
  rw [heval]
  change (Nat.rfind f).Dom ↔ x = 0
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, _⟩
    simpa [f, Nat.unpair_pair] using hn
  · rintro rfl
    refine ⟨0, ?_, fun {m} hm => False.elim (Nat.not_lt_zero m hm)⟩
    simp [f, Nat.unpair_pair]

/-- Explicit `Nat.Partrec.Code` program halting on every input (`W = Set.univ`). -/
def univCode : Code :=
  Code.zero

/-- The RE set of `univCode` is `Set.univ`. -/
theorem W_univCode : W (encode univCode) = Set.univ :=
  W_encode_zero

/-- Kernel-verified bitmask value `finsetCode {1, 3} = 10` (`2^1 + 2^3 = 10`). -/
theorem finsetCode_one_three : finsetCode ({1, 3} : Finset ℕ) = 10 := by
  decide

/-- Kernel-verified RE-set specification for `codeOfFinset {1, 3}` with explicit element
membership and non-membership checks. -/
theorem W_codeOfFinset_one_three :
    W (encode (codeOfFinset ({1, 3} : Finset ℕ))) = ({1, 3} : Set ℕ) ∧
      0 ∉ W (encode (codeOfFinset ({1, 3} : Finset ℕ))) ∧
      1 ∈ W (encode (codeOfFinset ({1, 3} : Finset ℕ))) ∧
      2 ∉ W (encode (codeOfFinset ({1, 3} : Finset ℕ))) ∧
      3 ∈ W (encode (codeOfFinset ({1, 3} : Finset ℕ))) := by
  have hW : W (encode (codeOfFinset ({1, 3} : Finset ℕ))) = ({1, 3} : Set ℕ) := by
    simpa using W_codeOfFinset ({1, 3} : Finset ℕ)
  refine ⟨hW, ?_, ?_, ?_, ?_⟩ <;> simp [hW]

/-- **Flagship Theorem 3 — Exact Arithmetical Classification & Concrete Witnesses
(`rice53_classification_and_witnesses`):** Consolidates the Rice–Shapiro classification of
`FIN`, `INF`, `TOT`, `COFIN`, `HAS_AT_LEAST_K`, and kernel-verified concrete `Nat.Partrec.Code`
witnesses (`emptyCode`, `singletonZeroCode`, `univCode`, and `codeOfFinset {1, 3}`). -/
theorem rice53_classification_and_witnesses :
    (¬ REPred FIN ∧ ¬ REPred FINᶜ) ∧
    (¬ REPred INF ∧ ¬ REPred INFᶜ) ∧
    (¬ REPred TOT ∧ ¬ REPred TOTᶜ) ∧
    (¬ REPred COFIN ∧ ¬ REPred COFINᶜ) ∧
    (∀ k : ℕ, 1 ≤ k →
      REPred (HAS_AT_LEAST_K k) ∧ ¬ REPred (HAS_AT_LEAST_K k)ᶜ ∧
        ¬ ComputablePred (HAS_AT_LEAST_K k)) ∧
    (encode emptyCode ∈ EMPTY ∧ encode emptyCode ∈ FIN ∧
      encode singletonZeroCode ∈ NONEMPTY ∧ encode singletonZeroCode ∈ FIN ∧
      encode univCode ∈ TOT ∧ encode univCode ∈ INF ∧ encode univCode ∈ COFIN ∧
      encode (codeOfFinset ({1, 3} : Finset ℕ)) ∈ FIN ∧
      encode (codeOfFinset ({1, 3} : Finset ℕ)) ∈ HAS_AT_LEAST_K 2 ∧
      encode (codeOfFinset ({1, 3} : Finset ℕ)) ∉ HAS_AT_LEAST_K 3) := by
  refine ⟨FIN_not_re_not_core, INF_not_re_not_core, TOT_not_re_not_core, COFIN_not_re_not_core,
    fun _ hk => HAS_AT_LEAST_K_in_re_not_core hk, ?_⟩
  have h13 : W (encode (codeOfFinset ({1, 3} : Finset ℕ))) = ({1, 3} : Set ℕ) :=
    W_codeOfFinset_one_three.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact W_emptyCode
  · rw [FIN, Set.mem_ofPred_eq, W_emptyCode]
    exact Set.finite_empty
  · rw [NONEMPTY, Set.mem_ofPred_eq, W_singletonZeroCode]
    exact Set.singleton_nonempty 0
  · rw [FIN, Set.mem_ofPred_eq, W_singletonZeroCode]
    exact Set.finite_singleton 0
  · intro n
    have : n ∈ W (encode univCode) := by rw [W_univCode]; trivial
    exact this
  · rw [INF, Set.mem_ofPred_eq, W_univCode]
    exact Set.infinite_univ
  · rw [COFIN, Set.mem_ofPred_eq, W_univCode]
    simp
  · rw [FIN, Set.mem_ofPred_eq, h13]
    exact Set.toFinite ({1, 3} : Set ℕ)
  · rw [HAS_AT_LEAST_K, Set.mem_ofPred_eq, h13]
    have hcoe : (({1, 3} : Finset ℕ) : Set ℕ) = ({1, 3} : Set ℕ) := by simp
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard]
    decide
  · rw [HAS_AT_LEAST_K, Set.mem_ofPred_eq, h13]
    have hcoe : (({1, 3} : Finset ℕ) : Set ℕ) = ({1, 3} : Set ℕ) := by simp
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard]
    decide

end PNP.Rice53
