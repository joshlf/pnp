/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.RelativizedSipserCollapseDriver
import PNP.BussHierarchyArbitraryLevelFreeCut
import PNP.BussHierarchyBBAndMax

/-!
# Relativized Infinite Strict Separation `Tⁱ₂(α) ⊊ Sⁱ⁺¹₂(α)` for Every `i ≥ 1`

This module establishes the second half of Buss's relativized bounded arithmetic hierarchy
separation at every level `i ≥ 1`:

1. **Inclusion (`fullT2i_le_fullS2i_succ`):** Every unrestricted `Tⁱ₂(α)` sequent derivation
   embeds constructively into `FullS2iProof (i + 1) Γ Δ` for all `i : Nat` via the
   minimal-violation witness reduction to `relS2i_succ_ind_step`.
2. **Upper Bound (`fullS2i_succ_proves_bbPiSipserForm`):** For every `i ≥ 1`, `Sⁱ⁺¹₂(α)`
   proves the `Π^b_i(α)` bounded collection instance `bbPiSipserForm i` via
   `fullS2i_succ_proves_bbPiB_i`.
3. **Lower Bound (`fullT2i_refutes_bbPiSipserForm`):** For every `i ≥ 1`, no
   `FullT2iProof i [] [bbPiSipserForm i]` exists. Eliminating free cuts reduces any candidate
   proof to a free-cut-free `Σ^b_i(α)`-cut derivation (`BoundedRelLKBProof .ind i i 0`), which
   an interactive adversary refutes against `SipserFormsWitness` (`sipser_forms_collapse` with
   `m + 1` rows), binary-searching `Σ^b_i(α)`-IND hypotheses and falsifying candidate `BBΠ^b_i`
   sequence entries on unplanted rows.
4. **Combined Separation (`t2i_strictly_below_s2i_succ_alpha`):** `Tⁱ₂(α) ⊊ Sⁱ⁺¹₂(α)` for
   every `i ≥ 1`, completing the half-rung transitions alongside Buss (*Contemp. Math.* 106,
   1990), Krajíček–Pudlák–Takeuti (*APAL* 52, 1991), and Zambella (*JSL* 61, 1996).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedBussTi2VsSiSuccSeparation

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing (seqGetNat pairNat fstNat_pairNat)
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.BussHierarchyArbitraryLevel
open PNP.BussHierarchyOracleAlgebra
open PNP.BussHierarchyWitnessing
open PNP.BussHierarchyBBAndMax
open PNP.RelativizedHastadSwitchingCore
open PNP.RelativizedSipserCollapseCore
open PNP.RelativizedSipserCollapseDriver

/-! ## Section 1: Inclusion `Tⁱ₂(α) ⊆ Sⁱ⁺¹₂(α)` & `Sⁱ⁺¹₂(α) ⊢ BBΠⁱ_b(α)` Upper Bound -/

private theorem relPV1Term_subst_id_loc {ctx : Nat} :
    ∀ t : RelPV1Term ctx, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app _ args =>
      congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_subst_id_loc (args i))

private theorem relPV1Term_rename_id_loc {ctx : Nat} :
    ∀ t : RelPV1Term ctx, t.rename id = t
  | .var _ => rfl
  | .app _ args =>
      congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_rename_id_loc (args i))

private theorem relBussForm_rename_id_loc {ctx : Nat} :
    ∀ φ : RelBussForm ctx, φ.rename id = φ
  | .bot => rfl
  | .top => rfl
  | .eq a b =>
      congrArg₂ RelBussForm.eq (relPV1Term_rename_id_loc a) (relPV1Term_rename_id_loc b)
  | .le a b =>
      congrArg₂ RelBussForm.le (relPV1Term_rename_id_loc a) (relPV1Term_rename_id_loc b)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_id_loc φ)
  | .conj φ ψ =>
      congrArg₂ RelBussForm.conj (relBussForm_rename_id_loc φ) (relBussForm_rename_id_loc ψ)
  | .disj φ ψ =>
      congrArg₂ RelBussForm.disj (relBussForm_rename_id_loc φ) (relBussForm_rename_id_loc ψ)
  | .impl φ ψ =>
      congrArg₂ RelBussForm.impl (relBussForm_rename_id_loc φ) (relBussForm_rename_id_loc ψ)
  | .exB b φ =>
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.exB (relPV1Term_rename_id_loc b)
        (by rw [hl]; exact relBussForm_rename_id_loc φ)
  | .allB b φ =>
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.allB (relPV1Term_rename_id_loc b)
        (by rw [hl]; exact relBussForm_rename_id_loc φ)
  | .exSharp b φ =>
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.exSharp (relPV1Term_rename_id_loc b)
        (by rw [hl]; exact relBussForm_rename_id_loc φ)
  | .allSharp b φ =>
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.allSharp (relPV1Term_rename_id_loc b)
        (by rw [hl]; exact relBussForm_rename_id_loc φ)

private theorem relBussForm_subst_var_loc {a b : Nat} (r : Fin a → Fin b) :
    ∀ φ : RelBussForm a, φ.subst (fun i => .var (r i)) = φ.rename r
  | .bot => rfl
  | .top => rfl
  | .eq t₁ t₂ =>
      congrArg₂ RelBussForm.eq (relPV1Term_subst_var r t₁) (relPV1Term_subst_var r t₂)
  | .le t₁ t₂ =>
      congrArg₂ RelBussForm.le (relPV1Term_subst_var r t₁) (relPV1Term_subst_var r t₂)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_var_loc r φ)
  | .conj φ ψ =>
      congrArg₂ RelBussForm.conj (relBussForm_subst_var_loc r φ) (relBussForm_subst_var_loc r ψ)
  | .disj φ ψ =>
      congrArg₂ RelBussForm.disj (relBussForm_subst_var_loc r φ) (relBussForm_subst_var_loc r ψ)
  | .impl φ ψ =>
      congrArg₂ RelBussForm.impl (relBussForm_subst_var_loc r φ) (relBussForm_subst_var_loc r ψ)
  | .exB t φ => by
      have hL : liftRelSubst (fun i => .var (r i)) = fun i => .var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      exact congrArg₂ RelBussForm.exB (relPV1Term_subst_var r t)
        (by rw [hL]; exact relBussForm_subst_var_loc (liftRen r) φ)
  | .allB t φ => by
      have hL : liftRelSubst (fun i => .var (r i)) = fun i => .var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      exact congrArg₂ RelBussForm.allB (relPV1Term_subst_var r t)
        (by rw [hL]; exact relBussForm_subst_var_loc (liftRen r) φ)
  | .exSharp t φ => by
      have hL : liftRelSubst (fun i => .var (r i)) = fun i => .var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      exact congrArg₂ RelBussForm.exSharp (relPV1Term_subst_var r t)
        (by rw [hL]; exact relBussForm_subst_var_loc (liftRen r) φ)
  | .allSharp t φ => by
      have hL : liftRelSubst (fun i => .var (r i)) = fun i => .var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      exact congrArg₂ RelBussForm.allSharp (relPV1Term_subst_var r t)
        (by rw [hL]; exact relBussForm_subst_var_loc (liftRen r) φ)

private theorem relBussForm_subst_id_loc {ctx : Nat} (φ : RelBussForm ctx) :
    φ.subst RelPV1Term.var = φ := by
  simpa [relBussForm_rename_id_loc] using (relBussForm_subst_var_loc (id : Fin ctx → Fin ctx) φ)

private theorem relBussForm_subst_relSubstOne_renameLift_loc {c : Nat}
    (u : RelPV1Term c) (φ : RelBussForm c) :
    (φ.rename Fin.succ).subst (relSubstOne u) = φ := by
  rw [relBussForm_subst_rename]
  have hf : (fun j : Fin c => relSubstOne u (Fin.succ j)) = RelPV1Term.var := by
    funext j; rfl
  rw [hf]
  exact relBussForm_subst_id_loc φ

private theorem allRelSigmaKb_cons_loc {i ctx : Nat} {φ : RelBussForm ctx}
    {L : List (RelBussForm ctx)} (hφ : IsRelSigmaKb i φ = true) (hL : AllRelSigmaKb i L) :
    AllRelSigmaKb i (φ :: L) := fun _ hm =>
  (List.mem_cons.mp hm).elim (· ▸ hφ) (hL _)

private theorem allRelSigmaKb_nil_loc (i ctx : Nat) :
    AllRelSigmaKb i ([] : List (RelBussForm ctx)) := fun _ hm => nomatch hm

private theorem isRelLowerKb_succ_of_sigma {i ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigmaKb i φ = true) : IsRelLowerKb (i + 1) φ = true := by
  cases i with
  | zero => exact h
  | succ k =>
      dsimp only [IsRelLowerKb]
      simp [h]

private def relS2i_succ_le_pred_succ {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb fLvl Δ)
    (a b : RelPV1Term ctx) (hm : .le (relSuccTerm a) b ∈ Γ) :
    RelLKBProof mode fLvl indLvl Γ (.le a b :: Δ) := by
  have h1 : RelLKBProof mode fLvl indLvl Γ
      (.conj (.le a b) (.neg (.eq a b)) :: Δ) :=
    relLKB_hierImpl hΔ (.basic (.succLeToLt a b))
      (.ax hm List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl))
  exact RelLKBProof.cut (.conj (.le a b) (.neg (.eq a b)))
    (isRelSigmaKb_of_isRelSigma0b fLvl rfl)
    (.weaken (fun _ h => h) (fun _ h => (List.mem_cons.mp h).elim
      (fun h' => h' ▸ List.mem_cons_self) (fun h' => .tail _ (.tail _ h')))
      (allRelSigmaKb_cons_loc (isRelSigmaKb_of_isRelSigma0b fLvl rfl) hΔ) h1)
    (.conjL (.ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_of_isRelSigma0b fLvl rfl)))

private def fullRelLKB_ind_derived_succ {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx) (hφ : IsRelSigmaKb i φ = true)
    (hBase : FullS2iProof (i + 1) Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (hStep : FullS2iProof (i + 1)
      (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    FullS2iProof (i + 1) Γ (φ.subst (relSubstOne t) :: Δ) := by
  let φ0 := φ.subst (relSubstOne relZeroTerm)
  let φS := φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))
  let badBody : RelBussForm (ctx + 1) :=
    .conj (.conj φ (.le (relSuccTerm (.var 0)) (t.rename Fin.succ))) (.neg φS)
  let badWitness : RelBussForm ctx := .exB t badBody
  have hφ0_s : IsRelSigmaKb (i + 1) φ0 = true := by
    apply isRelSigmaKb_succ
    rw [isRelSigmaKb_subst]
    exact hφ
  have hφS_i : IsRelSigmaKb i φS = true := by
    dsimp only [φS]
    rw [isRelSigmaKb_subst]
    exact hφ
  have hφS_s : IsRelSigmaKb (i + 1) φS = true := isRelSigmaKb_succ i hφS_i
  have hφS_low : IsRelLowerKb (i + 1) φS = true := isRelLowerKb_succ_of_sigma hφS_i
  have hBad_s : IsRelSigmaKb (i + 1) badWitness = true := by
    dsimp only [badWitness, badBody]
    rw [isRelSigmaKb_exB_succ_eq, isRelSigmaKb_conj_eq, Bool.and_eq_true,
      isRelSigmaKb_conj_eq, Bool.and_eq_true, isRelSigmaKb_neg_eq]
    exact ⟨⟨isRelSigmaKb_succ i hφ, isRelSigmaKb_of_isRelSigma0b (i + 1) rfl⟩, hφS_low⟩
  have hS2_ind : S2iProof (i + 1) [φ0] [φ.subst (relSubstOne t), badWitness] := by
    apply RelLKBProof.weaken (fun _ h => h)
      (fun _ hm => (List.mem_cons.mp hm).elim (fun h' => h' ▸ List.mem_cons_self)
        (fun hm' => (List.mem_cons.mp hm').elim (fun h' => h' ▸ .tail _ List.mem_cons_self)
          (fun hc => False.elim ((List.mem_nil_iff _).mp hc))))
      (allRelSigmaKb_cons_loc (isRelSigmaKb_succ i (by rw [isRelSigmaKb_subst]; exact hφ))
        (allRelSigmaKb_cons_loc hBad_s (allRelSigmaKb_nil_loc _ _)))
    apply relS2i_succ_ind_step φ t hφ
      (allRelSigmaKb_cons_loc hBad_s (allRelSigmaKb_nil_loc _ _))
    · exact .ax List.mem_cons_self List.mem_cons_self hφ0_s
    · simp only [List.map_cons, List.map_nil]
      have hRenEq : (badWitness.rename Fin.succ) =
          .exB (t.rename Fin.succ) (badBody.rename (liftRen Fin.succ)) := rfl
      have hBadRen_s : IsRelSigmaKb (i + 1) (badWitness.rename Fin.succ) = true := by
        rw [isRelSigmaKb_rename]; exact hBad_s
      apply RelLKBProof.weaken (fun _ h => h)
        (fun δ hm => (List.mem_cons.mp hm).elim (fun h => h ▸ .tail _ List.mem_cons_self)
          (fun hm' => (List.mem_cons.mp hm').elim (fun h => h ▸ List.mem_cons_self)
            (fun hc => False.elim ((List.mem_nil_iff _).mp hc))))
        (allRelSigmaKb_cons_loc hBadRen_s (allRelSigmaKb_cons_loc hφS_s (allRelSigmaKb_nil_loc _ _)))
      rw [hRenEq]
      apply RelLKBProof.exBR (.var 0) (Nat.succ_le_succ (Nat.zero_le i))
        (allRelSigmaKb_cons_loc hφS_s (allRelSigmaKb_nil_loc _ _))
      · exact relS2i_succ_le_pred_succ
          (allRelSigmaKb_cons_loc hφS_s (allRelSigmaKb_nil_loc _ _))
          (.var 0) (t.rename Fin.succ) (.tail _ List.mem_cons_self)
      · have hSubEq : (badBody.rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) =
            badBody := by
          rw [relBussForm_subst_rename]
          have hf : (fun j : Fin (ctx + 1) => relSubstOne (.var 0) (liftRen Fin.succ j)) =
              RelPV1Term.var := by
            funext j; cases j using Fin.cases <;> rfl
          rw [hf]
          exact relBussForm_subst_id_loc badBody
        rw [hSubEq]
        dsimp only [badBody]
        have hΔs : AllRelSigmaKb (i + 1) [φS] :=
          allRelSigmaKb_cons_loc hφS_s (allRelSigmaKb_nil_loc _ _)
        apply RelLKBProof.conjR hΔs
        · apply RelLKBProof.conjR hΔs
          · exact .ax List.mem_cons_self List.mem_cons_self (isRelSigmaKb_succ i hφ)
          · exact .ax (.tail _ List.mem_cons_self) List.mem_cons_self
              (isRelSigmaKb_of_isRelSigma0b (i + 1) rfl)
        · exact RelLKBProof.negR hφS_low (.ax List.mem_cons_self List.mem_cons_self hφS_s)
  have hFull_ind : FullS2iProof (i + 1) [φ0] [φ.subst (relSubstOne t), badWitness] :=
    BussHierarchyArbitraryLevel.relLKB_to_fullRelLKB hS2_ind
  have hRefuteBad : FullS2iProof (i + 1) (badWitness :: Γ) Δ := by
    apply FullRelLKBProof.exBL
    apply FullRelLKBProof.weaken
      (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ .tail _ List.mem_cons_self)
        (fun h' => .tail _ (.tail _ h')))
      (fun _ h => h)
    apply FullRelLKBProof.conjL
    apply FullRelLKBProof.conjL
    apply FullRelLKBProof.weaken
      (Γ₁ := .neg φS :: φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (fun γ hm => (List.mem_cons.mp hm).elim
        (· ▸ .tail _ (.tail _ List.mem_cons_self))
        (fun h' => (List.mem_cons.mp h').elim
          (· ▸ List.mem_cons_self)
          (fun h'' => (List.mem_cons.mp h'').elim
            (· ▸ .tail _ List.mem_cons_self)
            (fun h''' => .tail _ (.tail _ (.tail _ h'''))))))
      (fun _ h => h)
    apply FullRelLKBProof.negL
    exact FullRelLKBProof.weaken
      (fun γ hm => (List.mem_cons.mp hm).elim
        (· ▸ List.mem_cons_self)
        (fun h' => (List.mem_cons.mp h').elim
          (· ▸ .tail _ List.mem_cons_self)
          (fun h'' => .tail _ (.tail _ h''))))
      (fun _ h => (List.mem_cons.mp h).elim
        (fun h' => h' ▸ List.mem_cons_self) (fun h' => .tail _ h')) hStep
  have hCutBad : FullS2iProof (i + 1) (φ0 :: Γ) (φ.subst (relSubstOne t) :: Δ) :=
    .cut badWitness
      (.weaken (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun hc => False.elim (by cases hc)))
        (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ .tail _ List.mem_cons_self)
          (fun hm' => (List.mem_cons.mp hm').elim (· ▸ List.mem_cons_self)
            (fun hc => False.elim (by cases hc)))) hFull_ind)
      (.weaken (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h' => .tail _ (.tail _ h')))
        (fun δ h' => .tail _ h') hRefuteBad)
  exact .cut φ0
    (.weaken (fun _ h => h)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h' => .tail _ (.tail _ h'))) hBase)
    hCutBad

/-- **Unrestricted inclusion (`Tⁱ₂(α) ⊆ Sⁱ⁺¹₂(α)`):** every `FullT2iProof i Γ Δ` embeds
constructively into `FullS2iProof (i + 1) Γ Δ` for every `i : Nat`. -/
def fullT2i_le_fullS2i_succ {i : Nat} : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    FullT2iProof i Γ Δ → FullS2iProof (i + 1) Γ Δ
  | _, _, _, .ax h1 h2 => .ax h1 h2
  | _, _, _, .basicAx hax hm => .basicAx hax hm
  | _, _, _, .botL h => .botL h
  | _, _, _, .topR h => .topR h
  | _, _, _, .weaken h1 h2 d => .weaken h1 h2 (fullT2i_le_fullS2i_succ d)
  | _, _, _, .eqRefl t h => .eqRefl t h
  | _, _, _, .eqSubst t₁ t₂ φ => .eqSubst t₁ t₂ φ
  | _, _, _, .negL d => .negL (fullT2i_le_fullS2i_succ d)
  | _, _, _, .negR d => .negR (fullT2i_le_fullS2i_succ d)
  | _, _, _, .conjL d => .conjL (fullT2i_le_fullS2i_succ d)
  | _, _, _, .conjR d₁ d₂ => .conjR (fullT2i_le_fullS2i_succ d₁) (fullT2i_le_fullS2i_succ d₂)
  | _, _, _, .disjL d₁ d₂ => .disjL (fullT2i_le_fullS2i_succ d₁) (fullT2i_le_fullS2i_succ d₂)
  | _, _, _, .disjR d => .disjR (fullT2i_le_fullS2i_succ d)
  | _, _, _, .implL d₁ d₂ => .implL (fullT2i_le_fullS2i_succ d₁) (fullT2i_le_fullS2i_succ d₂)
  | _, _, _, .implR d => .implR (fullT2i_le_fullS2i_succ d)
  | _, _, _, .cut A d₁ d₂ => .cut A (fullT2i_le_fullS2i_succ d₁) (fullT2i_le_fullS2i_succ d₂)
  | _, _, _, .exBL d => .exBL (fullT2i_le_fullS2i_succ d)
  | _, _, _, .exBR u d₁ d₂ => .exBR u (fullT2i_le_fullS2i_succ d₁) (fullT2i_le_fullS2i_succ d₂)
  | _, _, _, .allBL u d₁ d₂ => .allBL u (fullT2i_le_fullS2i_succ d₁) (fullT2i_le_fullS2i_succ d₂)
  | _, _, _, .allBR d => .allBR (fullT2i_le_fullS2i_succ d)
  | _, _, _, .exSharpL d => .exSharpL (fullT2i_le_fullS2i_succ d)
  | _, _, _, .exSharpR u d₁ d₂ =>
      .exSharpR u (fullT2i_le_fullS2i_succ d₁) (fullT2i_le_fullS2i_succ d₂)
  | _, _, _, .allSharpL u d₁ d₂ =>
      .allSharpL u (fullT2i_le_fullS2i_succ d₁) (fullT2i_le_fullS2i_succ d₂)
  | _, _, _, .allSharpR d => .allSharpR (fullT2i_le_fullS2i_succ d)
  | _, _, _, .pind _ _ h _ _ _ => absurd h (by decide)
  | _, _, _, .ind φ t _ hφ d₀ ds =>
      fullRelLKB_ind_derived_succ φ t hφ
        (fullT2i_le_fullS2i_succ d₀) (fullT2i_le_fullS2i_succ ds)

/-- **Upper bound (`Sⁱ⁺¹₂(α) ⊢ BBΠⁱ_b(α)`):** for every `i ≥ 1`, `FullS2iProof (i + 1)` derives
the relativized Sipser bounded collection principle `bbPiSipserForm i`. -/
def fullS2i_succ_proves_bbPiSipserForm {i : Nat} (hi : 1 ≤ i) :
    FullS2iProof (i + 1) [] [bbPiSipserForm i] := by
  have hPi := (sipserPiInner_class hi).1
  have hBB := fullS2i_succ_proves_bbPiB_i (i := i)
    (.var (ctx := 1) 0) (iterDblTerm 2 (.var (ctx := 1) 0)) (sipserPiInner i) hPi
  rw [iterDblTerm_rename] at hBB
  exact hBB

/-! ## Section 2: Formula Closure, `bbPiSipserForm` Shapes & Adversary Locking -/

/-- Decidable union predicate `Σ^b_i(α) ∪ Π^b_i(α)` for `FormTask i`. -/
def IsFormTask (i : Nat) {ctx : Nat} (φ : RelBussForm ctx) : Bool :=
  IsRelSigmaKb i φ || IsRelPiKb i φ

private theorem isFormTask_of_sigma {i ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigmaKb i φ = true) : IsFormTask i φ = true := by
  simp [IsFormTask, h]

private theorem isFormTask_of_pi {i ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelPiKb i φ = true) : IsFormTask i φ = true := by
  simp [IsFormTask, h]

private theorem isFormTask_of_sigma0b {i ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = true) : IsFormTask i φ = true :=
  isFormTask_of_sigma (isRelSigmaKb_of_isRelSigma0b i h)

private theorem isFormTask_rename {i c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : RelBussForm c₁) :
    IsFormTask i (φ.rename r) = IsFormTask i φ := by
  simp [IsFormTask, isRelSigmaKb_rename, isRelPiKb_rename]

private theorem isFormTask_subst {i c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (φ : RelBussForm c₁) :
    IsFormTask i (φ.subst σ) = IsFormTask i φ := by
  simp [IsFormTask, isRelSigmaKb_subst, isRelPiKb_subst]

private theorem isRelLowerKb_implies_formTask {i ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelLowerKb i φ = true) : IsFormTask i φ = true :=
  isFormTask_of_sigma (isRelSigmaKb_of_isRelLowerKb h)

private theorem isFormTask_neg_inv {i ctx : Nat} {φ : RelBussForm ctx}
    (h : IsFormTask i (.neg φ) = true) : IsFormTask i φ = true := by
  cases i with
  | zero =>
      simp only [IsFormTask, isRelSigmaKb_zero, isRelPiKb_zero, IsRelSigma0b, Bool.or_self] at h
      exact isFormTask_of_sigma0b h
  | succ k =>
      cases k with
      | zero =>
          have hS : IsRelSigmaKb 1 (.neg φ) = IsRelSigma0b φ := rfl
          have hP : IsRelPiKb 1 (.neg φ) = IsRelSigma1b φ := rfl
          rw [IsFormTask, hS, hP, Bool.or_eq_true] at h
          exact h.elim isFormTask_of_sigma0b (fun h1 => isFormTask_of_sigma h1)
      | succ k' =>
          have hS : IsRelSigmaKb (k' + 2) (.neg φ) = IsRelLowerKb (k' + 2) φ := rfl
          have hP : IsRelPiKb (k' + 2) (.neg φ) = IsRelLowerKb (k' + 2) φ := rfl
          have hL : IsRelLowerKb (k' + 2) φ = true := by
            simpa [IsFormTask, hS, hP] using h
          exact isRelLowerKb_implies_formTask hL

private theorem isFormTask_conj_inv {i ctx : Nat} {φ ψ : RelBussForm ctx}
    (h : IsFormTask i (.conj φ ψ) = true) :
    IsFormTask i φ = true ∧ IsFormTask i ψ = true := by
  simp only [IsFormTask, isRelSigmaKb_conj_eq, isRelPiKb_conj_eq, Bool.or_eq_true,
    Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨isFormTask_of_sigma h1, isFormTask_of_sigma h2⟩
  · exact ⟨isFormTask_of_pi h1, isFormTask_of_pi h2⟩

private theorem isFormTask_disj_inv {i ctx : Nat} {φ ψ : RelBussForm ctx}
    (h : IsFormTask i (.disj φ ψ) = true) :
    IsFormTask i φ = true ∧ IsFormTask i ψ = true := by
  simp only [IsFormTask, isRelSigmaKb_disj_eq, isRelPiKb_disj_eq, Bool.or_eq_true,
    Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨isFormTask_of_sigma h1, isFormTask_of_sigma h2⟩
  · exact ⟨isFormTask_of_pi h1, isFormTask_of_pi h2⟩

private theorem isFormTask_impl_inv {i ctx : Nat} {φ ψ : RelBussForm ctx}
    (h : IsFormTask i (.impl φ ψ) = true) :
    IsFormTask i φ = true ∧ IsFormTask i ψ = true := by
  cases i with
  | zero =>
      simp only [IsFormTask, isRelSigmaKb_zero, isRelPiKb_zero, IsRelSigma0b,
        Bool.or_self, Bool.and_eq_true] at h
      exact ⟨isFormTask_of_sigma0b h.1, isFormTask_of_sigma0b h.2⟩
  | succ k =>
      cases k with
      | zero =>
          have hS : IsRelSigmaKb 1 (.impl φ ψ) = (IsRelSigma0b φ && IsRelSigma1b ψ) := rfl
          have hP : IsRelPiKb 1 (.impl φ ψ) = (IsRelSigma1b φ && IsRelPi1b ψ) := rfl
          rw [IsFormTask, hS, hP, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨isFormTask_of_sigma0b h1, isFormTask_of_sigma h2⟩
          · exact ⟨isFormTask_of_sigma h1, isFormTask_of_pi h2⟩
      | succ k' =>
          simp only [IsFormTask, isRelSigmaKb_impl_eq, isRelPiKb_impl_succ2, Bool.or_eq_true,
            Bool.and_eq_true] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨isRelLowerKb_implies_formTask h1, isFormTask_of_sigma h2⟩
          · exact ⟨isRelLowerKb_implies_formTask h1, isFormTask_of_pi h2⟩

private theorem isFormTask_exB_inv {i ctx : Nat} {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)} (h : IsFormTask i (.exB t φ) = true) :
    IsFormTask i φ = true := by
  cases i with
  | zero => simp [IsFormTask, IsRelSigma0b] at h
  | succ k =>
      cases k with
      | zero =>
          have hS : IsRelSigmaKb 1 (.exB t φ) = IsRelSigma1b φ := rfl
          have hP : IsRelPiKb 1 (.exB t φ) = false := rfl
          rw [IsFormTask, hS, hP, Bool.or_false] at h
          exact isFormTask_of_sigma h
      | succ k' =>
          simp only [IsFormTask, isRelSigmaKb_exB_succ_eq, Bool.or_eq_true] at h
          rcases h with hs | hp
          · exact isFormTask_of_sigma hs
          · exact isFormTask_of_sigma (isRelSigmaKb_succ (k' + 1) hp)

private theorem isFormTask_allB_inv {i ctx : Nat} {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)} (h : IsFormTask i (.allB t φ) = true) :
    IsFormTask i φ = true := by
  cases i with
  | zero => simp [IsFormTask, IsRelSigma0b] at h
  | succ k =>
      cases k with
      | zero =>
          have hS : IsRelSigmaKb 1 (.allB t φ) = false := rfl
          have hP : IsRelPiKb 1 (.allB t φ) = IsRelPi1b φ := rfl
          rw [IsFormTask, hS, hP, Bool.false_or] at h
          exact isFormTask_of_pi h
      | succ k' =>
          simp only [IsFormTask, isRelPiKb_allB_succ_eq, Bool.or_eq_true] at h
          rcases h with hs | hp
          · exact isFormTask_of_pi (isRelPiKb_succ (k' + 1) hs)
          · exact isFormTask_of_pi hp

private theorem isFormTask_exSharp_inv {i ctx : Nat} {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)} (h : IsFormTask i (.exSharp t φ) = true) :
    IsFormTask i φ = true := by
  simpa [IsFormTask, isRelSigmaKb_exSharp_eq, isRelPiKb_exSharp_eq] using h

private theorem isFormTask_allSharp_inv {i ctx : Nat} {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)} (h : IsFormTask i (.allSharp t φ) = true) :
    IsFormTask i φ = true := by
  simpa [IsFormTask, isRelSigmaKb_allSharp_eq, isRelPiKb_allSharp_eq] using h

/-- Monotone partial-oracle state `(planted, queried)` over `(m + 1) * B` coordinates. -/
structure AdvStateForms (m B : Nat) where
  -- List of row indices `Fin (m + 1)` where a `true` witness bit has been planted.
  planted : List (Fin (m + 1))
  -- Partial log of fixed surviving block coordinates in `(m + 1) * B`.
  queried : EnvList ((m + 1) * B)
  -- Active invariant: every planted row contains at least one logged `true` coordinate.
  hPlanted : ∀ r ∈ planted, ∃ pos : Fin B, queried.lookup (joinBlockIdx r pos) = some true
  -- Unplanted invariant: any row absent from `planted` has zero logged `true` coordinates.
  hUnplanted : ∀ r : Fin (m + 1), r ∉ planted →
    ∀ pos : Fin B, queried.lookup (joinBlockIdx r pos) ≠ some true

private def AdvStateForms.le {m B : Nat} (s₁ s₂ : AdvStateForms m B) : Prop :=
  (∀ r ∈ s₁.planted, r ∈ s₂.planted) ∧
    ∀ idx b, s₁.queried.lookup idx = some b → s₂.queried.lookup idx = some b

private theorem AdvStateForms.le_refl {m B : Nat} (st : AdvStateForms m B) : st.le st :=
  ⟨fun _ h => h, fun _ _ h => h⟩

private theorem AdvStateForms.le_trans {m B : Nat} {s₁ s₂ s₃ : AdvStateForms m B}
    (h₁₂ : s₁.le s₂) (h₂₃ : s₂.le s₃) : s₁.le s₃ :=
  ⟨fun r hr => h₂₃.1 r (h₁₂.1 r hr), fun idx b h => h₂₃.2 idx b (h₁₂.2 idx b h)⟩

private theorem envMatch_of_advLe {m B : Nat} {s₁ s₂ : AdvStateForms m B}
    (hle : s₁.le s₂) {y : Fin ((m + 1) * B) → Bool} (hm : EnvMatch s₂.queried y) :
    EnvMatch s₁.queried y :=
  fun idx b hl => hm idx b (hle.2 idx b hl)

private theorem envMatch_witness_of_advLe {m B : Nat} {s₁ s₂ : AdvStateForms m B}
    (hle : s₁.le s₂) : EnvMatch s₁.queried (witnessEnv s₂.queried) :=
  envMatch_of_advLe hle (envMatch_witnessEnv s₂.queried)

private def emptyAdvStateForms (m B : Nat) : AdvStateForms m B where
  planted := []
  queried := []
  hPlanted := fun _ hm => nomatch hm
  hUnplanted := fun _ _ _ h => by simp at h

private theorem lookup_cons_of_none {D : Nat} {q : EnvList D} {idx j : Fin D} {v b : Bool}
    (hnone : q.lookup idx = none) (hlook : ((idx, v) :: q).lookup j = some b) :
    q.lookup j = some b ∨ (j = idx ∧ b = v) := by
  by_cases hj : j = idx
  · subst hj
    simp only [List.lookup, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
    exact Or.inr ⟨rfl, hlook.symm⟩
  · simp only [List.lookup, beq_false_of_ne hj] at hlook
    exact Or.inl hlook

private theorem joinBlockIdx_ne_of_row_ne {D B : Nat} (hB : 0 < B)
    {r₁ r₂ : Fin D} (hne : r₁ ≠ r₂) (p₁ p₂ : Fin B) :
    joinBlockIdx r₁ p₁ ≠ joinBlockIdx r₂ p₂ := by
  intro heq
  have hsp := congrArg (splitBlockIdx hB) heq
  rw [splitBlockIdx_joinBlockIdx hB, splitBlockIdx_joinBlockIdx hB] at hsp
  exact hne (congrArg Prod.fst hsp)

private theorem lookup_cons_of_row_ne {D B : Nat} (hB : 0 < B)
    {q : EnvList (D * B)} {r₁ r₂ : Fin D} (hne : r₁ ≠ r₂) (p₁ p₂ : Fin B) (v : Bool) :
    ((joinBlockIdx r₁ p₁, v) :: q).lookup (joinBlockIdx r₂ p₂) = q.lookup (joinBlockIdx r₂ p₂) := by
  have hidx := joinBlockIdx_ne_of_row_ne hB hne p₁ p₂
  simp [List.lookup, beq_false_of_ne (Ne.symm hidx)]

private theorem witnessEnv_cons_false_of_none {D : Nat} (q : EnvList D)
    {idx : Fin D} (hnone : q.lookup idx = none) :
    witnessEnv ((idx, false) :: q) = witnessEnv q := by
  funext j
  by_cases hj : j = idx
  · subst hj; simp [witnessEnv, hnone, List.lookup]
  · simp [witnessEnv, List.lookup, beq_false_of_ne hj]

private def evalAndLogLoop {D : Nat} {α : Type} : BlockDT D α → EnvList D → α × EnvList D
  | .leaf a, q => (a, q)
  | .node idx l r, q =>
      match q.lookup idx with
      | some false => evalAndLogLoop l q
      | some true => evalAndLogLoop r q
      | none => evalAndLogLoop l ((idx, false) :: q)

private theorem evalAndLogLoop_spec {D : Nat} {α : Type} :
    ∀ (dt : BlockDT D α) (q : EnvList D),
      (evalAndLogLoop dt q).1 = dt.eval (witnessEnv q) ∧
      witnessEnv (evalAndLogLoop dt q).2 = witnessEnv q ∧
      (∀ j b, q.lookup j = some b → (evalAndLogLoop dt q).2.lookup j = some b) ∧
      (∀ y : Fin D → Bool, EnvMatch (evalAndLogLoop dt q).2 y →
        dt.eval y = (evalAndLogLoop dt q).1) ∧
      (evalAndLogLoop dt q).2.length ≤ q.length + dt.height ∧
      (∀ j : Fin D, (evalAndLogLoop dt q).2.lookup j = some true → q.lookup j = some true)
  | .leaf a, q =>
      ⟨rfl, rfl, fun _ _ h => h, fun _ _ => rfl, Nat.le_add_right _ _, fun _ h => h⟩
  | .node idx l r, q => by
      cases hlook : q.lookup idx with
      | some b =>
          cases b with
          | false =>
              simp only [evalAndLogLoop, hlook, BlockDT.height]
              obtain ⟨h1, h2, h3, h4, h5, h6⟩ := evalAndLogLoop_spec l q
              refine ⟨by simpa [BlockDT.eval, witnessEnv, hlook] using h1, h2, h3,
                fun y hy => ?_, by omega, h6⟩
              have hy0 : y idx = false := hy idx false (h3 idx false hlook)
              simpa [BlockDT.eval, hy0] using h4 y hy
          | true =>
              simp only [evalAndLogLoop, hlook, BlockDT.height]
              obtain ⟨h1, h2, h3, h4, h5, h6⟩ := evalAndLogLoop_spec r q
              refine ⟨by simpa [BlockDT.eval, witnessEnv, hlook] using h1, h2, h3,
                fun y hy => ?_, by omega, h6⟩
              have hy1 : y idx = true := hy idx true (h3 idx true hlook)
              simpa [BlockDT.eval, hy1] using h4 y hy
      | none =>
          simp only [evalAndLogLoop, hlook, BlockDT.height]
          have hw1 : witnessEnv ((idx, false) :: q) = witnessEnv q :=
            witnessEnv_cons_false_of_none q hlook
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := evalAndLogLoop_spec l ((idx, false) :: q)
          refine ⟨by rw [h1, hw1]; simp [BlockDT.eval, witnessEnv, hlook], by rw [h2, hw1],
            fun j b hj => h3 j b ?_, fun y hy => ?_,
            by rw [List.length_cons] at h5; omega, fun j hj => ?_⟩
          · by_cases hji : j = idx
            · subst hji; rw [hlook] at hj; cases hj
            · simp [List.lookup, beq_false_of_ne hji, hj]
          · have hq1 : (evalAndLogLoop l ((idx, false) :: q)).2.lookup idx = some false :=
              h3 idx false (by simp [List.lookup])
            have hy0 : y idx = false := hy idx false hq1
            simpa [BlockDT.eval, hy0] using h4 y hy
          · rcases lookup_cons_of_none hlook (h6 j hj) with hj' | ⟨_, hc⟩
            · exact hj'
            · cases hc

private def evalAndLogDT {m B : Nat} {α : Type} (st : AdvStateForms m B)
    (dt : BlockDT ((m + 1) * B) α) :
    { p : α × AdvStateForms m B //
      p.1 = dt.eval (witnessEnv st.queried) ∧
      st.le p.2 ∧
      p.2.planted = st.planted ∧
      witnessEnv p.2.queried = witnessEnv st.queried ∧
      (∀ y : Fin ((m + 1) * B) → Bool, EnvMatch p.2.queried y → dt.eval y = p.1) ∧
      p.2.queried.length ≤ st.queried.length + dt.height } :=
  let res := evalAndLogLoop dt st.queried
  let hsp := evalAndLogLoop_spec dt st.queried
  let st' : AdvStateForms m B := {
    planted := st.planted
    queried := res.2
    hPlanted := fun r hr => by
      obtain ⟨pos, hpos⟩ := st.hPlanted r hr
      exact ⟨pos, hsp.2.2.1 _ true hpos⟩
    hUnplanted := fun r hr pos htrue =>
      st.hUnplanted r hr pos (hsp.2.2.2.2.2 _ htrue)
  }
  ⟨(res.1, st'), hsp.1, ⟨fun _ h => h, hsp.2.2.1⟩, rfl, hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩

private theorem list_find_none_not_mem {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.find? p = none → ∀ a ∈ l, p a = false
  | [], _, _, hmem => by cases hmem
  | x :: xs, hf, a, hmem => by
      simp only [List.find?] at hf
      cases hx : p x with
      | true => simp [hx] at hf
      | false =>
          simp only [hx] at hf
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact hx
          · exact list_find_none_not_mem p xs hf a hmem'

private theorem nodup_card_le_loc {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have hna : a ∉ t := (List.nodup_cons.mp hnd).1
      have ih := nodup_card_le_loc t (l₂.erase a) hnd_t fun b hb => by
        have hne : b ≠ a := fun h => hna (h ▸ hb)
        exact List.mem_erase_of_ne hne |>.mpr (hsub b (List.mem_cons_of_mem _ hb))
      have her := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      simp only [List.length_cons]
      omega

private theorem lookup_eq_none_of_not_mem_fst {D : Nat} :
    ∀ (q : EnvList D) (idx : Fin D),
      (∀ p ∈ q, p.1 ≠ idx) → q.lookup idx = none
  | [], _, _ => rfl
  | (k, v) :: rest, idx, h => by
      have hne : idx ≠ k := fun heq => h (k, v) List.mem_cons_self heq.symm
      simp only [List.lookup, beq_false_of_ne hne]
      exact lookup_eq_none_of_not_mem_fst rest idx fun p hp => h p (List.mem_cons_of_mem _ hp)

private def pickFreshCol {D B : Nat} (hB : 0 < B) (q : EnvList (D * B))
    (r : Fin D) (hq : q.length < B) :
    { pos : Fin B // q.lookup (joinBlockIdx r pos) = none } :=
  let pred : Fin B → Bool := fun pos => !(q.any (fun p => p.1 == joinBlockIdx r pos))
  match hfind : (List.finRange B).find? pred with
  | some pos =>
      ⟨pos, by
        have hp := List.find?_some hfind
        simp only [pred, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hp
        exact lookup_eq_none_of_not_mem_fst q (joinBlockIdx r pos) fun p hpq => hp p hpq⟩
  | none =>
      False.elim (by
        have hall : ∀ pos : Fin B, ∃ p ∈ q, p.1 = joinBlockIdx r pos := fun pos => by
          have hf := list_find_none_not_mem pred (List.finRange B) hfind pos (List.mem_finRange pos)
          simp only [pred, Bool.not_eq_false', List.any_eq_true, beq_iff_eq] at hf
          exact hf
        let keys : List (Fin (D * B)) := (List.finRange B).map (joinBlockIdx r)
        have hnd : keys.Nodup := by
          refine List.Nodup.map (fun p₁ p₂ heq => ?_) (List.nodup_finRange B)
          have hsp := congrArg (splitBlockIdx hB) heq
          rw [splitBlockIdx_joinBlockIdx hB, splitBlockIdx_joinBlockIdx hB] at hsp
          exact congrArg Prod.snd hsp
        have hsub : ∀ k ∈ keys, k ∈ q.map Prod.fst := fun k hk => by
          rcases List.mem_map.mp hk with ⟨pos, _, rfl⟩
          obtain ⟨p, hpq, hpe⟩ := hall pos
          exact List.mem_map.mpr ⟨p, hpq, hpe⟩
        have hle := nodup_card_le_loc keys (q.map Prod.fst) hnd hsub
        simp only [keys, List.length_map, List.length_finRange] at hle
        omega)

private def pickUnplantedRow {m B : Nat} (st : AdvStateForms m B)
    (hlen : st.planted.length < m + 1) :
    { r : Fin (m + 1) // r ∉ st.planted } :=
  let pred : Fin (m + 1) → Bool := fun r => !(st.planted.any (fun r' => r' == r))
  match hfind : (List.finRange (m + 1)).find? pred with
  | some r =>
      ⟨r, by
        have hp := List.find?_some hfind
        simp only [pred, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hp
        intro hmem
        exact hp r hmem rfl⟩
  | none =>
      False.elim (by
        have hall : ∀ r : Fin (m + 1), r ∈ st.planted := fun r => by
          have hf := list_find_none_not_mem pred (List.finRange (m + 1)) hfind r
            (List.mem_finRange r)
          simp only [pred, Bool.not_eq_false', List.any_eq_true, beq_iff_eq] at hf
          rcases hf with ⟨r', hr', heq⟩
          exact heq ▸ hr'
        have hle := nodup_card_le_loc (List.finRange (m + 1)) st.planted
          (List.nodup_finRange (m + 1)) (fun r _ => hall r)
        simp only [List.length_finRange] at hle
        omega)

private def plantRow {m B : Nat} (hB : 0 < B) (st : AdvStateForms m B)
    (r : Fin (m + 1)) (hq : st.queried.length < B) :
    { p : Fin B × AdvStateForms m B //
      st.le p.2 ∧
      p.2.queried.lookup (joinBlockIdx r p.1) = some true ∧
      p.2.planted.length ≤ st.planted.length + 1 ∧
      p.2.queried.length ≤ st.queried.length + 1 } :=
  match hfind : (List.finRange B).find?
      (fun pos => st.queried.lookup (joinBlockIdx r pos) == some true) with
  | some pos =>
      let hl : st.queried.lookup (joinBlockIdx r pos) = some true := by
        simpa using List.find?_some hfind
      ⟨(pos, st), st.le_refl, hl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | none =>
      have hrNot : r ∉ st.planted := fun hrMem => by
        obtain ⟨p0, hp0⟩ := st.hPlanted r hrMem
        have hnone := list_find_none_not_mem
          (fun pos => st.queried.lookup (joinBlockIdx r pos) == some true)
          (List.finRange B) hfind p0 (List.mem_finRange p0)
        simp [hp0] at hnone
      let colWit := pickFreshCol hB st.queried r hq
      let pos := colWit.1
      let hnone := colWit.2
      let q' := (joinBlockIdx r pos, true) :: st.queried
      let st' : AdvStateForms m B := {
        planted := r :: st.planted
        queried := q'
        hPlanted := fun r' hr' => by
          rcases List.mem_cons.mp hr' with rfl | hrOld
          · exact ⟨pos, by simp [q', List.lookup]⟩
          · obtain ⟨p', hp'⟩ := st.hPlanted r' hrOld
            have hne : r ≠ r' := fun h => hrNot (h ▸ hrOld)
            refine ⟨p', ?_⟩
            rw [lookup_cons_of_row_ne hB hne]
            exact hp'
        hUnplanted := fun r' hr' p' hl => by
          have hne : r ≠ r' := fun h => hr' (h ▸ List.mem_cons_self)
          rw [lookup_cons_of_row_ne hB hne] at hl
          exact st.hUnplanted r' (fun hm => hr' (.tail _ hm)) p' hl
      }
      ⟨(pos, st'),
        ⟨fun _ h => .tail _ h, fun idx b hl => by
          by_cases heq : idx = joinBlockIdx r pos
          · subst heq; rw [hnone] at hl; cases hl
          · simp [st', q', List.lookup, beq_false_of_ne heq, hl]⟩,
        by simp [st', q', List.lookup],
        by simp [st'],
        by simp [st', q']⟩

private def falsifyCoord {m B : Nat} (st : AdvStateForms m B)
    (r : Fin (m + 1)) (pos : Fin B) (hrUn : r ∉ st.planted) :
    { st' : AdvStateForms m B //
      st.le st' ∧
      st'.planted = st.planted ∧
      st'.queried.lookup (joinBlockIdx r pos) = some false ∧
      st'.queried.length ≤ st.queried.length + 1 } :=
  match hlook : st.queried.lookup (joinBlockIdx r pos) with
  | some false => ⟨st, st.le_refl, rfl, hlook, Nat.le_add_right _ _⟩
  | some true => False.elim (st.hUnplanted r hrUn pos hlook)
  | none =>
      let idx := joinBlockIdx r pos
      let q' := (idx, false) :: st.queried
      let st' : AdvStateForms m B := {
        planted := st.planted
        queried := q'
        hPlanted := fun r' hr' => by
          obtain ⟨p', hp'⟩ := st.hPlanted r' hr'
          refine ⟨p', ?_⟩
          by_cases heq : joinBlockIdx r' p' = idx
          · simp [q', heq]
            exfalso
            have hsp := congrArg (splitBlockIdx (Nat.zero_lt_of_lt pos.2)) heq
            rw [splitBlockIdx_joinBlockIdx, splitBlockIdx_joinBlockIdx] at hsp
            have hrr : r' = r := congrArg Prod.fst hsp
            exact hrUn (hrr ▸ hr')
          · simp [q', List.lookup, beq_false_of_ne heq, hp']
        hUnplanted := fun r' hr' p' hl => by
          rcases lookup_cons_of_none hlook hl with hOld | ⟨_, hF⟩
          · exact st.hUnplanted r' hr' p' hOld
          · cases hF
      }
      ⟨st',
        ⟨fun _ h => h, fun j b hj => by
          by_cases hji : j = idx
          · subst hji; rw [hlook] at hj; cases hj
          · simp [st', q', List.lookup, beq_false_of_ne hji, hj]⟩,
        rfl,
        by simp [st', q', idx, List.lookup],
        by simp [st', q']⟩

/-- Semantic lock: `γ` holds under `refOracle dec y` for every surviving assignment `y`
extending `st.queried`. -/
def LockedTrue {m B : Nat} (dec : Nat → Option (Sum Bool (Fin ((m + 1) * B))))
    (st : AdvStateForms m B) {ctx : Nat} (ρ : Fin ctx → Nat) (γ : RelBussForm ctx) : Prop :=
  ∀ y : Fin ((m + 1) * B) → Bool, EnvMatch st.queried y → RelSat (refOracle dec y) ρ γ

/-- Semantic lock: `δ` fails under `refOracle dec y` for every surviving assignment `y`
extending `st.queried`. -/
def LockedFalse {m B : Nat} (dec : Nat → Option (Sum Bool (Fin ((m + 1) * B))))
    (st : AdvStateForms m B) {ctx : Nat} (ρ : Fin ctx → Nat) (δ : RelBussForm ctx) : Prop :=
  ∀ y : Fin ((m + 1) * B) → Bool, EnvMatch st.queried y → ¬ RelSat (refOracle dec y) ρ δ

private theorem lockedTrue_mono {m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))}
    {s₁ s₂ : AdvStateForms m B} (hle : s₁.le s₂) {ctx : Nat} {ρ : Fin ctx → Nat}
    {γ : RelBussForm ctx} (h : LockedTrue dec s₁ ρ γ) : LockedTrue dec s₂ ρ γ :=
  fun y hy => h y (envMatch_of_advLe hle hy)

private theorem lockedFalse_mono {m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))}
    {s₁ s₂ : AdvStateForms m B} (hle : s₁.le s₂) {ctx : Nat} {ρ : Fin ctx → Nat}
    {δ : RelBussForm ctx} (h : LockedFalse dec s₁ ρ δ) : LockedFalse dec s₂ ρ δ :=
  fun y hy => h y (envMatch_of_advLe hle hy)

private theorem lockedTrue_rename_succ {m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))}
    {st : AdvStateForms m B} {ctx : Nat} (v : Nat) {ρ : Fin ctx → Nat}
    {γ : RelBussForm ctx} (h : LockedTrue dec st ρ γ) :
    LockedTrue dec st (consEnv v ρ) (γ.rename Fin.succ) :=
  fun y hy => (relSat_rename (refOracle dec y) Fin.succ (consEnv v ρ) γ).mpr (h y hy)

private theorem lockedFalse_rename_succ {m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))}
    {st : AdvStateForms m B} {ctx : Nat} (v : Nat) {ρ : Fin ctx → Nat}
    {δ : RelBussForm ctx} (h : LockedFalse dec st ρ δ) :
    LockedFalse dec st (consEnv v ρ) (δ.rename Fin.succ) :=
  fun y hy hs => h y hy ((relSat_rename (refOracle dec y) Fin.succ (consEnv v ρ) δ).mp hs)

private def lockFormTask {d : Nat} {topOPVs : List (OPV1Task (d + 1))}
    {forms : ∀ l' : Nat, l' < d + 1 → List (FormTask (l' + 1))} {extraPoly : PolyBound}
    (W : SipserFormsWitness (d + 1) topOPVs forms extraPoly)
    (st : AdvStateForms W.m W.B) {ctx : Nat} (φ : RelBussForm ctx)
    (hφ : IsFormTask (d + 1) φ = true) (P : PolyBound) (ρ : Fin ctx → Nat)
    (hρ : maxBitLen ρ ≤ P.eval W.m)
    (hMem : ⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp hφ⟩ ∈ forms d (Nat.lt_succ_self d)) :
    { p : Bool × AdvStateForms W.m W.B //
      st.le p.2 ∧
      p.2.planted = st.planted ∧
      witnessEnv p.2.queried = witnessEnv st.queried ∧
      p.2.queried.length ≤ st.queried.length + W.Hmax ∧
      (if p.1 then LockedTrue W.dec p.2 ρ φ else LockedFalse W.dec p.2 ρ φ) } :=
  let ft : FormTask (d + 1) := ⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp hφ⟩
  let dt := W.formTree d (Nat.lt_succ_self d) ft hMem ρ hρ
  let res := evalAndLogDT st dt
  let hSpec := W.hFormSpec d (Nat.lt_succ_self d) ft hMem ρ hρ
  ⟨res.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1,
    Nat.le_trans res.2.2.2.2.2.2 (Nat.add_le_add_left hSpec.1 _), by
    cases hb : res.1.1 with
    | true =>
        simp only [↓reduceIte]
        intro y hy
        have hev := res.2.2.2.2.2.1 y hy
        rw [hb] at hev
        exact (hSpec.2 y).mp hev
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        intro y hy hsat
        have hev := res.2.2.2.2.2.1 y hy
        rw [hb] at hev
        have htr := (hSpec.2 y).mpr hsat
        rw [htr] at hev
        cases hev⟩

private def lockTermVal {d : Nat} {topOPVs : List (OPV1Task (d + 1))}
    {forms : ∀ l' : Nat, l' < d + 1 → List (FormTask (l' + 1))} {extraPoly : PolyBound}
    (W : SipserFormsWitness (d + 1) topOPVs forms extraPoly)
    (st : AdvStateForms W.m W.B) {ctx : Nat} (t : RelPV1Term ctx) (P : PolyBound)
    (ρ : Fin ctx → Nat) (hρ : maxBitLen ρ ≤ P.eval W.m)
    (hMem : ⟨ctx, RelOraclePV1Func_i.ofRelPV1 (d + 1) t.toFunc, P⟩ ∈ topOPVs) :
    { p : Nat × AdvStateForms W.m W.B //
      st.le p.2 ∧
      p.2.planted = st.planted ∧
      witnessEnv p.2.queried = witnessEnv st.queried ∧
      p.2.queried.length ≤ st.queried.length + W.Hmax ∧
      (∀ y : Fin ((W.m + 1) * W.B) → Bool, EnvMatch p.2.queried y →
        evalRelTerm (refOracle W.dec y) ρ t = p.1) ∧
      bitLen p.1 ≤ ((relLenPoly t.toFunc).comp P).eval W.m } :=
  let task : OPV1Task (d + 1) := ⟨ctx, RelOraclePV1Func_i.ofRelPV1 (d + 1) t.toFunc, P⟩
  let dt := W.compileTask task hMem ρ hρ
  let res := evalAndLogDT st dt
  let hSpec := W.hTaskSpec task hMem ρ hρ
  ⟨res.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1,
    Nat.le_trans res.2.2.2.2.2.2 (Nat.add_le_add_left hSpec.1 _),
    fun y hy => by
      have hev := res.2.2.2.2.2.1 y hy
      rw [hSpec.2 y] at hev
      rw [evalRelOPV1_i_ofRelPV1, evalRelPV1_termToFunc] at hev
      exact hev,
    by
      have hv : res.1.1 = evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t := by
        rw [res.2.1, hSpec.2, evalRelOPV1_i_ofRelPV1, evalRelPV1_termToFunc]
      rw [hv, ← evalRelPV1_termToFunc]
      exact Nat.le_trans
        (relPV1_poly_bitLen (refOracle W.dec (witnessEnv st.queried)) t.toFunc ρ)
        (Nat.le_trans ((relLenPoly t.toFunc).eval_mono hρ) (PolyBound.le_eval_comp _ _ _))⟩

/-! ## Section 3: Exact `bbPiSipserForm` Shapes & Bridge Lemmas -/

/-- Root `bbPiSipserForm i` relocated to parameter variable `x : Fin ctx` (`ρ x = 2^m - 1`). -/
def rootPiForm (i ctx : Nat) (x : Fin ctx) : RelBussForm ctx :=
  (bbPiSipserForm i).rename (fun _ => x)

/-- Inner `Π^b_i(α)` Sipser formula placed in context `(col, row, ctx)` reading root `x`. -/
def sipserPiAt (i ctx : Nat) (x : Fin ctx) : RelBussForm (ctx + 2) :=
  (sipserPiInner i).rename (liftRen (liftRen (fun _ : Fin 1 => x)))

private theorem isRelPiKb_sipserPiAt {i ctx : Nat} (hi : 1 ≤ i) (x : Fin ctx) :
    IsRelPiKb i (sipserPiAt i ctx x) = true := by
  dsimp only [sipserPiAt]
  rw [isRelPiKb_rename]
  exact (sipserPiInner_class hi).1

/-- Antecedent shape (`Γ`): `∀# r ≤ |x|, ∃ c ≤ 2^(4m) - 1, sipserPiAt i ctx x`. -/
def antForm (i ctx : Nat) (x : Fin ctx) : RelBussForm ctx :=
  .allSharp (.var x) (.exB (iterDblTerm 2 (.var x.succ)) (sipserPiAt i ctx x))

/-- Consequent shape (`Δ`): `relBBCollectionForm (.var x) (iterDblTerm 2 (.var x)) (sipserPiAt i)`. -/
def conseqForm (i ctx : Nat) (x : Fin ctx) : RelBussForm ctx :=
  (relBBCollectionForm (.var 0) (iterDblTerm 2 (.var 0)) (sipserPiInner i)).rename (fun _ => x)

private theorem rootPiForm_eq_impl (i ctx : Nat) (x : Fin ctx) :
    rootPiForm i ctx x = .impl (antForm i ctx x) (conseqForm i ctx x) := by
  dsimp only [rootPiForm, bbPiSipserForm, antForm, conseqForm, RelBussForm.rename]
  congr 1
  simp only [RelBussForm.rename, RelPV1Term.rename, iterDblTerm_rename]
  rfl

private theorem antForm_rename_succ (i ctx : Nat) (x : Fin ctx) :
    (antForm i ctx x).rename Fin.succ = antForm i (ctx + 1) x.succ := by
  dsimp only [antForm, sipserPiAt, RelBussForm.rename]
  simp only [RelPV1Term.rename, iterDblTerm_rename, relBussForm_rename_rename]
  congr 1; congr 1; congr 1
  funext j; fin_cases j <;> rfl

private theorem conseqForm_rename_succ (i ctx : Nat) (x : Fin ctx) :
    (conseqForm i ctx x).rename Fin.succ = conseqForm i (ctx + 1) x.succ := by
  dsimp only [conseqForm]
  rw [relBussForm_rename_rename]

private theorem rootPiForm_rename_succ (i ctx : Nat) (x : Fin ctx) :
    (rootPiForm i ctx x).rename Fin.succ = rootPiForm i (ctx + 1) x.succ := by
  rw [rootPiForm_eq_impl, rootPiForm_eq_impl]
  simp only [RelBussForm.rename, antForm_rename_succ, conseqForm_rename_succ]

private theorem isFormTask_antForm_false {i ctx : Nat} (hi : 1 ≤ i) (x : Fin ctx) :
    IsFormTask i (antForm i ctx x) = false := by
  dsimp only [antForm, sipserPiAt, IsFormTask]
  rw [isRelSigmaKb_allSharp_eq, isRelPiKb_allSharp_eq]
  cases i with
  | zero => omega
  | succ k =>
      cases k with
      | zero =>
          have hS : IsRelSigmaKb 1 (.exB (iterDblTerm 2 (.var x.succ))
              ((sipserPiInner 1).rename (liftRen (liftRen (fun _ : Fin 1 => x))))) =
              IsRelSigma1b ((sipserPiInner 1).rename (liftRen (liftRen (fun _ : Fin 1 => x)))) := rfl
          have hP : IsRelPiKb 1 (.exB (iterDblTerm 2 (.var x.succ))
              ((sipserPiInner 1).rename (liftRen (liftRen (fun _ : Fin 1 => x))))) = false := rfl
          rw [hS, hP, Bool.or_false]
          change IsRelSigmaKb 1 ((sipserPiInner 1).rename (liftRen (liftRen (fun _ : Fin 1 => x)))) = false
          rw [isRelSigmaKb_rename]
          exact (sipserPiInner_class (by omega)).2
      | succ k' =>
          simp only [isRelSigmaKb_exB_succ_eq]
          have hpi : IsRelPiKb (k' + 2) (.exB (iterDblTerm 2 (.var x.succ))
              ((sipserPiInner (k' + 2)).rename (liftRen (liftRen (fun _ : Fin 1 => x))))) =
              IsRelSigmaKb (k' + 1) ((sipserPiInner (k' + 2)).rename
                (liftRen (liftRen (fun _ : Fin 1 => x)))) := rfl
          rw [hpi, isRelSigmaKb_rename, isRelSigmaKb_rename]
          have hf := (sipserPiInner_class (i := k' + 2) (by omega)).2
          have hf1 : IsRelSigmaKb (k' + 1) (sipserPiInner (k' + 2)) = false := by
            cases h1 : IsRelSigmaKb (k' + 1) (sipserPiInner (k' + 2)) with
            | false => rfl
            | true =>
                have h2 := isRelSigmaKb_succ (k' + 1) h1
                rw [h2] at hf; cases hf
          simp [hf, hf1]

private theorem isFormTask_rootPiForm_false {i ctx : Nat} (hi : 1 ≤ i) (x : Fin ctx) :
    IsFormTask i (rootPiForm i ctx x) = false := by
  rw [rootPiForm_eq_impl]
  cases hf : IsFormTask i (.impl (antForm i ctx x) (conseqForm i ctx x)) with
  | false => rfl
  | true =>
      exfalso
      have h1 := (isFormTask_impl_inv hf).1
      rw [isFormTask_antForm_false hi x] at h1
      cases h1

private theorem isFormTask_conseqForm_false {i ctx : Nat} (hi : 1 ≤ i) (x : Fin ctx) :
    IsFormTask i (conseqForm i ctx x) = false := by
  dsimp only [conseqForm, relBBCollectionForm]
  rw [isFormTask_rename]
  cases i with
  | zero => omega
  | succ k =>
      have hS := (sipserPiInner_class hi).2
      cases k with
      | zero =>
          have hS1 : IsRelSigmaKb 1 (.exB (relBBSmashBound (.var 0) (iterDblTerm 2 (.var 0)))
              (.allSharp (.var 1) ((sipserPiInner 1).subst
                (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0)))))) =
              IsRelSigma1b (.allSharp (.var 1) ((sipserPiInner 1).subst
                (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))) := rfl
          have hP1 : IsRelPiKb 1 (.exB (relBBSmashBound (.var 0) (iterDblTerm 2 (.var 0)))
              (.allSharp (.var 1) ((sipserPiInner 1).subst
                (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0)))))) = false := rfl
          simp only [RelBussForm.rename, IsFormTask]
          change (IsRelSigmaKb 1 (.exB (relBBSmashBound (.var 0) (iterDblTerm 2 (.var 0)))
              (.allSharp (.var 1) ((sipserPiInner 1).subst
                (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))) ) ||
            IsRelPiKb 1 (.exB (relBBSmashBound (.var 0) (iterDblTerm 2 (.var 0)))
              (.allSharp (.var 1) ((sipserPiInner 1).subst
                (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))))) = false
          rw [hS1, hP1, Bool.or_false]
          change IsRelSigmaKb 1 (.allSharp (.var 1) ((sipserPiInner 1).subst
            (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))) = false
          rw [isRelSigmaKb_allSharp_eq, isRelSigmaKb_subst]
          exact hS
      | succ k' =>
          simp only [RelBussForm.rename, IsFormTask, isRelSigmaKb_exB_succ_eq,
            isRelSigmaKb_allSharp_eq, isRelSigmaKb_subst]
          have hP : IsRelPiKb (k' + 2) (.exB (relBBSmashBound (.var 0) (iterDblTerm 2 (.var 0)))
              (.allSharp ((RelPV1Term.var 0).rename Fin.succ) ((sipserPiInner (k' + 2)).subst
                (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0)))))) =
              IsRelSigmaKb (k' + 1) (.allSharp ((RelPV1Term.var 0).rename Fin.succ)
                ((sipserPiInner (k' + 2)).subst
                  (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))) := rfl
          rw [hP, isRelSigmaKb_allSharp_eq, isRelSigmaKb_subst]
          have hf1 : IsRelSigmaKb (k' + 1) (sipserPiInner (k' + 2)) = false := by
            cases h1 : IsRelSigmaKb (k' + 1) (sipserPiInner (k' + 2)) with
            | false => rfl
            | true =>
                have h2 := isRelSigmaKb_succ (k' + 1) h1
                rw [h2] at hS; cases hS
          simp [hS, hf1]

/-- Predicate distinguishing non-`.allSharp`-headed `.exB` formulas (`antRow` / `FormTask`)
from `conseqForm`. -/
def isExNotAllSharp : ∀ {ctx : Nat}, RelBussForm ctx → Bool
  | _, .exB _ (.allSharp _ _) => false
  | _, .exB _ _ => true
  | _, _ => false

/-- Antecedent invariant (`Γ`): every `γ ∈ Γ` is an `antForm`, a `LockedTrue` `exPiRow`
(not `.allSharp`-headed), or a `LockedTrue` `FormTask i`. -/
inductive GammaOK {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin ((m + 1) * B))))
    (st : AdvStateForms m B) {ctx : Nat} (ρ : Fin ctx → Nat) : RelBussForm ctx → Prop
  | ant {x : Fin ctx} :
      ρ x = 2 ^ m - 1 → GammaOK dec st ρ (antForm (d + 1) ctx x)
  | antRow {t : RelPV1Term ctx} {body : RelBussForm (ctx + 1)} :
      isExNotAllSharp (.exB t body) = true →
      IsRelPiKb (d + 1) body = true →
      LockedTrue dec st ρ (.exB t body) →
      GammaOK dec st ρ (.exB t body)
  | form {γ : RelBussForm ctx} :
      IsFormTask (d + 1) γ = true →
      LockedTrue dec st ρ γ →
      GammaOK dec st ρ γ

/-- Consequent invariant (`Δ`): every `δ ∈ Δ` is `rootPiForm`, `conseqForm`, or a
`LockedFalse` `FormTask i`. -/
inductive DeltaOK {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin ((m + 1) * B))))
    (st : AdvStateForms m B) {ctx : Nat} (ρ : Fin ctx → Nat) : RelBussForm ctx → Prop
  | rootPi {x : Fin ctx} :
      ρ x = 2 ^ m - 1 → DeltaOK dec st ρ (rootPiForm (d + 1) ctx x)
  | conseq {x : Fin ctx} :
      ρ x = 2 ^ m - 1 → DeltaOK dec st ρ (conseqForm (d + 1) ctx x)
  | form {δ : RelBussForm ctx} :
      IsFormTask (d + 1) δ = true →
      LockedFalse dec st ρ δ →
      DeltaOK dec st ρ δ

private theorem gammaOK_mono {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))}
    {s₁ s₂ : AdvStateForms m B} (hle : s₁.le s₂) {ctx : Nat} {ρ : Fin ctx → Nat}
    {γ : RelBussForm ctx} (h : GammaOK (d := d) dec s₁ ρ γ) :
    GammaOK (d := d) dec s₂ ρ γ := by
  cases h with
  | ant hx => exact .ant hx
  | antRow hna hpi hl => exact .antRow hna hpi (lockedTrue_mono hle hl)
  | form hft hl => exact .form hft (lockedTrue_mono hle hl)

private theorem deltaOK_mono {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))}
    {s₁ s₂ : AdvStateForms m B} (hle : s₁.le s₂) {ctx : Nat} {ρ : Fin ctx → Nat}
    {δ : RelBussForm ctx} (h : DeltaOK (d := d) dec s₁ ρ δ) :
    DeltaOK (d := d) dec s₂ ρ δ := by
  cases h with
  | rootPi hx => exact .rootPi hx
  | conseq hx => exact .conseq hx
  | form hft hl => exact .form hft (lockedFalse_mono hle hl)

private theorem isExNotAllSharp_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ φ : RelBussForm c₁, isExNotAllSharp φ = true → isExNotAllSharp (φ.rename r) = true
  | .exB _ (.allSharp _ _), h => by cases h
  | .exB _ .bot, _ | .exB _ .top, _ | .exB _ (.eq _ _), _ | .exB _ (.le _ _), _
  | .exB _ (.neg _), _ | .exB _ (.conj _ _), _ | .exB _ (.disj _ _), _
  | .exB _ (.impl _ _), _ | .exB _ (.exB _ _), _ | .exB _ (.allB _ _), _
  | .exB _ (.exSharp _ _), _ => rfl
  | .bot, h | .top, h | .eq _ _, h | .le _ _, h | .neg _, h | .conj _ _, h | .disj _ _, h
  | .impl _ _, h | .allB _ _, h | .exSharp _ _, h | .allSharp _ _, h => by cases h

private theorem gammaOK_rename_succ {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))}
    {st : AdvStateForms m B} {ctx : Nat} (v : Nat) {ρ : Fin ctx → Nat}
    {γ : RelBussForm ctx} (h : GammaOK (d := d) dec st ρ γ) :
    GammaOK (d := d) dec st (consEnv v ρ) (γ.rename Fin.succ) := by
  cases h with
  | ant hx =>
      rw [antForm_rename_succ]
      exact .ant (by simpa [consEnv] using hx)
  | @antRow t body hna hpi hl =>
      change GammaOK (d := d) dec st (consEnv v ρ)
        (.exB (t.rename Fin.succ) (body.rename (liftRen Fin.succ)))
      exact .antRow (isExNotAllSharp_rename Fin.succ (.exB t body) hna)
        (by rw [isRelPiKb_rename]; exact hpi) (lockedTrue_rename_succ v hl)
  | form hft hl =>
      exact .form (by rw [isFormTask_rename]; exact hft) (lockedTrue_rename_succ v hl)

private theorem deltaOK_rename_succ {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))}
    {st : AdvStateForms m B} {ctx : Nat} (v : Nat) {ρ : Fin ctx → Nat}
    {δ : RelBussForm ctx} (h : DeltaOK (d := d) dec st ρ δ) :
    DeltaOK (d := d) dec st (consEnv v ρ) (δ.rename Fin.succ) := by
  cases h with
  | rootPi hx =>
      rw [rootPiForm_rename_succ]
      exact .rootPi (by simpa [consEnv] using hx)
  | conseq hx =>
      rw [conseqForm_rename_succ]
      exact .conseq (by simpa [consEnv] using hx)
  | form hft hl =>
      exact .form (by rw [isFormTask_rename]; exact hft) (lockedFalse_rename_succ v hl)

private theorem isExNotAllSharp_conseqForm_false (i ctx : Nat) (x : Fin ctx) :
    isExNotAllSharp (conseqForm i ctx x) = false :=
  rfl

private theorem gammaOK_deltaOK_ax_false {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))}
    {st : AdvStateForms m B} {ctx : Nat} {ρ : Fin ctx → Nat} {φ : RelBussForm ctx}
    (hG : GammaOK (d := d) dec st ρ φ) (hD : DeltaOK (d := d) dec st ρ φ) : False := by
  cases hG with
  | ant _ =>
      cases hD with
      | form hft _ =>
          rw [isFormTask_antForm_false (Nat.succ_pos d)] at hft
          cases hft
  | antRow hna _ hlG =>
      cases hD with
      | @conseq x _ =>
          have hc : isExNotAllSharp (conseqForm (d + 1) ctx x) = false := rfl
          dsimp only [conseqForm, relBBCollectionForm, RelBussForm.rename, isExNotAllSharp] at hna
          cases hna
      | form _ hlD =>
          exact hlD (witnessEnv st.queried) (envMatch_witnessEnv _)
            (hlG (witnessEnv st.queried) (envMatch_witnessEnv _))
  | form hft hlG =>
      cases hD with
      | rootPi _ =>
          rw [isFormTask_rootPiForm_false (Nat.succ_pos d)] at hft
          cases hft
      | conseq _ =>
          rw [isFormTask_conseqForm_false (Nat.succ_pos d)] at hft
          cases hft
      | form _ hlD =>
          exact hlD (witnessEnv st.queried) (envMatch_witnessEnv _)
            (hlG (witnessEnv st.queried) (envMatch_witnessEnv _))

/-! ## Section 4: `antForm` Planting & `conseqForm` Unplanted-Row Falsification Bridges -/

private theorem dblTerm_subst_loc {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) (t : RelPV1Term c₁) :
    (dblTerm t).subst σ = dblTerm (t.subst σ) := by
  simp only [dblTerm, relPredTerm, relSmashTerm, relS0Term, relOneTerm, relZeroTerm,
    RelPV1Term.subst, relVec2]
  congr 1; funext _; congr 1; funext j; fin_cases j
  · rfl
  · simp [RelPV1Term.subst]; funext _; congr 1; funext _; congr 1
    funext z; exact Fin.elim0 z

private theorem iterDblTerm_subst_loc : ∀ (k : Nat) {c₁ c₂ : Nat}
    (σ : Fin c₁ → RelPV1Term c₂) (t : RelPV1Term c₁),
    (iterDblTerm k t).subst σ = iterDblTerm k (t.subst σ)
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, σ, t => by
      simp only [iterDblTerm, dblTerm_subst_loc, iterDblTerm_subst_loc k σ t]

private theorem antRow_lockedTrue_of_planted {d : Nat}
    {topOPVs : List (OPV1Task (d + 1))}
    {forms : ∀ l' : Nat, l' < d + 1 → List (FormTask (l' + 1))} {extraPoly : PolyBound}
    (W : SipserFormsWitness (d + 1) topOPVs forms extraPoly)
    (st : AdvStateForms W.m W.B) {ctx : Nat} (ρ : Fin ctx → Nat) (x : Fin ctx)
    (hx : ρ x = 2 ^ W.m - 1) (u : RelPV1Term ctx)
    (rVal : Nat) (hr : rVal < W.m + 1) (pos : Fin W.B)
    (hu : ∀ y : Fin ((W.m + 1) * W.B) → Bool, EnvMatch st.queried y →
      evalRelTerm (refOracle W.dec y) ρ u = rVal)
    (hTrue : st.queried.lookup (joinBlockIdx ⟨rVal, hr⟩ pos) = some true) :
    GammaOK (d := d) W.dec st ρ
      ((RelBussForm.exB (iterDblTerm 2 (.var x.succ)) (sipserPiAt (d + 1) ctx x)).subst
        (relSubstOne u)) := by
  have hm1 : 1 ≤ W.m := Nat.le_trans (by decide : 1 ≤ 6) W.hm
  let body : RelBussForm (ctx + 1) :=
    (sipserPiAt (d + 1) ctx x).subst (liftRelSubst (relSubstOne u))
  have hExEq :
      ((RelBussForm.exB (iterDblTerm 2 (.var x.succ)) (sipserPiAt (d + 1) ctx x)).subst
        (relSubstOne u)) =
        RelBussForm.exB (iterDblTerm 2 (.var x)) body := by
    simp only [RelBussForm.subst, iterDblTerm_subst_loc, RelPV1Term.subst, relSubstOne,
      Fin.cases_succ, body]
  rw [hExEq]
  have hPi : IsRelPiKb (d + 1) body = true := by
    dsimp only [body]
    rw [isRelPiKb_subst]
    exact isRelPiKb_sipserPiAt (Nat.succ_pos d) x
  have hNotAll : isExNotAllSharp (.exB (iterDblTerm 2 (.var x)) body) = true := by
    dsimp only [body, sipserPiAt, sipserPiInner, sipserSubGate, RelBussForm.rename,
      RelBussForm.subst, isExNotAllSharp]
    rfl
  refine .antRow hNotAll hPi fun y hy => ?_
  let col : Fin (2 ^ (4 * W.m)) := W.survEmbed ⟨rVal, hr⟩ pos
  have hbd : evalRelTerm (refOracle W.dec y) ρ (iterDblTerm 2 (.var x)) = 2 ^ (4 * W.m) - 1 := by
    have he := evalRelTerm_iterDblTerm (refOracle W.dec y) ρ (.var x) hm1 hx 2
    simpa only [show 2 ^ 2 * W.m = 4 * W.m by ring] using he
  refine ⟨col.1, ?_, ?_⟩
  · rw [hbd]; exact Nat.le_pred_of_lt col.2
  · dsimp only [body, sipserPiAt]
    rw [relSat_subst, relSat_rename]
    let ρ3 : Fin 3 → Nat := fun j => match j with
      | ⟨0, _⟩ => col.1
      | ⟨1, _⟩ => rVal
      | ⟨2, _⟩ => 2 ^ W.m - 1
    have hEnvEq : (fun j : Fin 3 => evalRelTerm (refOracle W.dec y) (consEnv col.1 ρ)
        (liftRelSubst (relSubstOne u) (liftRen (liftRen (fun _ : Fin 1 => x)) j))) = ρ3 := by
      funext j; fin_cases j
      · rfl
      · change evalRelTerm (refOracle W.dec y) (consEnv col.1 ρ) (u.rename Fin.succ) = rVal
        rw [evalRelTerm_weaken]; exact hu y hy
      · change consEnv col.1 ρ x.succ = 2 ^ W.m - 1
        exact hx
    rw [hEnvEq]
    change RelSat (refOracle W.dec y) ρ3
      (sipserSubGate 0 (d + 1) true (.var 2) (relVec2 (.var 1) (.var 0)))
    rw [relSat_sipserSubGate_iff (refOracle W.dec y) (d + 1) 0 true ρ3 (.var 2)
      (relVec2 (.var 1) (.var 0)) hm1 rfl]
    have hArgs : (fun j : Fin 2 =>
        evalRelTerm (refOracle W.dec y) ρ3 (relVec2 (.var (ctx := 3) 1) (.var 0) j)) =
        vec2 rVal col.1 := by
      funext j; fin_cases j <;> rfl
    rw [hArgs]
    have hbr := W.hSipserBridge y ⟨rVal, hr⟩ col
    rw [find?_finRange_some_of_inj (W.survEmbed ⟨rVal, hr⟩) (W.hSurvInj ⟨rVal, hr⟩) pos] at hbr
    rw [hbr]
    exact hy _ true hTrue

private theorem seqGetNat_pair2_lt_two_pow {m uVal r : Nat} :
    seqGetNat (pairNat (pairNat (2 ^ (4 * m) - 1) (2 ^ m - 1)) uVal) r < 2 ^ (4 * m) := by
  dsimp only [seqGetNat]
  rw [fstNat_pairNat, fstNat_pairNat, bitLen_pow2_sub_one_loc (4 * m)]
  exact Nat.mod_lt _ (Nat.two_pow_pos (4 * m))

private def conseqAll_falsify_of_unplanted {d : Nat}
    {topOPVs : List (OPV1Task (d + 1))}
    {forms : ∀ l' : Nat, l' < d + 1 → List (FormTask (l' + 1))} {extraPoly : PolyBound}
    (W : SipserFormsWitness (d + 1) topOPVs forms extraPoly)
    (st : AdvStateForms W.m W.B) {ctx : Nat} (ρ : Fin ctx → Nat) (x : Fin ctx)
    (hx : ρ x = 2 ^ W.m - 1) (u : RelPV1Term ctx)
    (uVal : Nat) (hu : ∀ y : Fin ((W.m + 1) * W.B) → Bool, EnvMatch st.queried y →
      evalRelTerm (refOracle W.dec y) ρ u = uVal)
    (r : Fin (W.m + 1)) (hrUn : r ∉ st.planted) :
    { st' : AdvStateForms W.m W.B //
      st.le st' ∧
      st'.planted = st.planted ∧
      st'.queried.length ≤ st.queried.length + 1 ∧
      DeltaOK (d := d) W.dec st' ρ
        (((RelBussForm.allSharp (.var 1) ((sipserPiInner (d + 1)).subst
          (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))).rename
            (liftRen (fun _ : Fin 1 => x))).subst (relSubstOne u)) } :=
  let form := (((RelBussForm.allSharp (.var 1) ((sipserPiInner (d + 1)).subst
    (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))).rename
      (liftRen (fun _ : Fin 1 => x))).subst (relSubstOne u))
  have hFT : IsFormTask (d + 1) form = true := by
    apply isFormTask_of_pi
    dsimp only [form, RelBussForm.rename, RelBussForm.subst]
    rw [isRelPiKb_allSharp_eq, isRelPiKb_subst, isRelPiKb_rename, isRelPiKb_subst]
    exact (sipserPiInner_class (Nat.succ_pos d)).1
  let cVal : Nat := seqGetNat (pairNat (pairNat (2 ^ (4 * W.m) - 1) (2 ^ W.m - 1)) uVal) r.1
  let col : Fin (2 ^ (4 * W.m)) := ⟨cVal, seqGetNat_pair2_lt_two_pow⟩
  let bodyCore : RelBussForm (ctx + 1) :=
    ((((sipserPiInner (d + 1)).subst (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0)))).rename
      (liftRen (liftRen (fun _ : Fin 1 => x)))).subst (liftRelSubst (relSubstOne u)))
  have hFormEq : form = .allSharp (.var x) bodyCore := rfl
  have hm1 : 1 ≤ W.m := Nat.le_trans (by decide : 1 ≤ 6) W.hm
  have hEvalBody : ∀ y : Fin ((W.m + 1) * W.B) → Bool, EnvMatch st.queried y →
      (RelSat (refOracle W.dec y) (consEnv r.1 ρ) bodyCore ↔
        evalSipserSubGate (refOracle W.dec y) 0 (d + 1) true (2 ^ W.m - 1) (vec2 r.1 col.1) = true) :=
    fun y hy => by
      dsimp only [bodyCore]
      rw [relSat_subst, relSat_rename, relSat_subst]
      let ρ3 : Fin 3 → Nat := fun j => match j with
        | ⟨0, _⟩ => cVal
        | ⟨1, _⟩ => r.1
        | ⟨2, _⟩ => 2 ^ W.m - 1
      have hEnvEq : (fun j : Fin 3 => evalRelTerm (refOracle W.dec y)
          (fun k : Fin 3 => evalRelTerm (refOracle W.dec y) (consEnv r.1 ρ)
            (liftRelSubst (relSubstOne u) (liftRen (liftRen (fun _ : Fin 1 => x)) k)))
          (relBBSeqSubst (.var (ctx := 1) 0) (iterDblTerm 2 (.var 0)) j)) = ρ3 := by
        let ρSeq : Fin 3 → Nat := fun k => match k with
          | ⟨0, _⟩ => r.1
          | ⟨1, _⟩ => uVal
          | ⟨2, _⟩ => 2 ^ W.m - 1
        have hSubEnv : (fun k : Fin 3 => evalRelTerm (refOracle W.dec y) (consEnv r.1 ρ)
            (liftRelSubst (relSubstOne u) (liftRen (liftRen (fun _ : Fin 1 => x)) k))) = ρSeq := by
          funext k; fin_cases k
          · rfl
          · change evalRelTerm (refOracle W.dec y) (consEnv r.1 ρ) (u.rename Fin.succ) = uVal
            rw [evalRelTerm_weaken]; exact hu y hy
          · change consEnv r.1 ρ x.succ = 2 ^ W.m - 1
            exact hx
        rw [hSubEnv]
        funext j; fin_cases j
        · dsimp only [relBBSeqSubst, relBBSeqGenSubst, relBBSeqSubstRaw]
          rw [evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_pair]
          have heB : evalRelTerm (refOracle W.dec y) ρSeq
              (((iterDblTerm 2 (.var (ctx := 1) 0)).rename Fin.succ).rename Fin.succ) =
              2 ^ (4 * W.m) - 1 := by
            rw [evalRelTerm_rename, evalRelTerm_rename]
            have he := evalRelTerm_iterDblTerm (refOracle W.dec y)
              (fun i : Fin 1 => ρSeq i.succ.succ) (.var 0) hm1 rfl 2
            simpa only [show 2 ^ 2 * W.m = 4 * W.m by ring] using he
          have heN : evalRelTerm (refOracle W.dec y) ρSeq
              (((RelPV1Term.var (ctx := 1) 0).rename Fin.succ).rename Fin.succ) = 2 ^ W.m - 1 := rfl
          have heU : evalRelTerm (refOracle W.dec y) ρSeq (.var (ctx := 3) 1) = uVal := rfl
          have heJ : evalRelTerm (refOracle W.dec y) ρSeq (.var (ctx := 3) 0) = r.1 := rfl
          rw [heB, heN, heU, heJ]
        · rfl
        · rfl
      rw [hEnvEq]
      change RelSat (refOracle W.dec y) ρ3
        (sipserSubGate 0 (d + 1) true (.var 2) (relVec2 (.var 1) (.var 0))) ↔ _
      rw [relSat_sipserSubGate_iff (refOracle W.dec y) (d + 1) 0 true ρ3 (.var 2)
        (relVec2 (.var 1) (.var 0)) hm1 rfl]
      have hArgs : (fun j : Fin 2 =>
          evalRelTerm (refOracle W.dec y) ρ3 (relVec2 (.var (ctx := 3) 1) (.var 0) j)) =
          vec2 r.1 col.1 := by
        funext j; fin_cases j <;> rfl
      rw [hArgs]
  have hRowLe : ∀ y : Fin ((W.m + 1) * W.B) → Bool,
      r.1 ≤ bitLen (evalRelTerm (refOracle W.dec y) ρ (.var x)) := fun y => by
    change r.1 ≤ bitLen (ρ x)
    rw [hx, bitLen_pow2_sub_one_loc W.m]
    exact Nat.le_of_lt_succ r.2
  match hfind : (List.finRange W.B).find? (fun pos => decide (W.survEmbed r pos = col)) with
  | none =>
      ⟨st, st.le_refl, rfl, Nat.le_add_right _ _, .form hFT fun y hy hSat => by
        change RelSat (refOracle W.dec y) ρ (.allSharp (.var x) bodyCore) at hSat
        have hBody := hSat r.1 (hRowLe y)
        have hGate := (hEvalBody y hy).mp hBody
        have hbr := W.hSipserBridge y r col
        rw [hfind] at hbr
        rw [hbr] at hGate
        cases hGate⟩
  | some pos =>
      let res := falsifyCoord st r pos hrUn
      ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.2, .form hFT fun y hy hSat => by
        change RelSat (refOracle W.dec y) ρ (.allSharp (.var x) bodyCore) at hSat
        have hBody := hSat r.1 (hRowLe y)
        have hGate := (hEvalBody y (envMatch_of_advLe res.2.1 hy)).mp hBody
        have hbr := W.hSipserBridge y r col
        rw [hfind] at hbr
        rw [hbr] at hGate
        have hyF : y (joinBlockIdx r pos) = false := hy _ false res.2.2.2.1
        dsimp only at hGate
        rw [hyF] at hGate
        cases hGate⟩

private theorem relBBSmashBound_rename_loc {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (a b : RelPV1Term c₁) :
    (relBBSmashBound a b).rename r = relBBSmashBound (a.rename r) (b.rename r) := by
  simp only [relBBSmashBound, relSmashTerm, relS1Term, RelPV1Term.rename, relVec2]
  congr 1; funext j; fin_cases j
  · congr 1
  · rfl

private theorem conseqForm_unfold (i ctx : Nat) (x : Fin ctx) :
    conseqForm i ctx x =
      .exB (relBBSmashBound (.var x) (iterDblTerm 2 (.var x)))
        ((RelBussForm.allSharp (.var 1) ((sipserPiInner i).subst
          (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))).rename
            (liftRen (fun _ : Fin 1 => x))) := by
  dsimp only [conseqForm, relBBCollectionForm, RelBussForm.rename]
  rw [relBBSmashBound_rename_loc, iterDblTerm_rename]
  simp only [RelPV1Term.rename]
  rfl

/-! ## Section 5: Task Collection, Binary-Search IND, Adversary Walk & Separation -/

private def mkFormTaskOpt (d : Nat) {ctx : Nat} (φ : RelBussForm ctx) (P : PolyBound) :
    List (FormTask (d + 1)) :=
  if h : IsFormTask (d + 1) φ = true then
    [⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp h⟩]
  else
    []

private theorem mem_mkFormTaskOpt {d ctx : Nat} {φ : RelBussForm ctx} {P : PolyBound}
    (h : IsFormTask (d + 1) φ = true) :
    ⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp h⟩ ∈ mkFormTaskOpt d φ P := by
  simp [mkFormTaskOpt, h]

private def mkOPVTask (d : Nat) {ctx : Nat} (t : RelPV1Term ctx) (P : PolyBound) : OPV1Task d :=
  ⟨ctx, RelOraclePV1Func_i.ofRelPV1 d t.toFunc, P⟩

private def collectProofOPVs (d : Nat) :
    ∀ {h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      PolyBound → BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ Δ → List (OPV1Task (d + 1))
  | _, _, _, _, _, .ax _ _ | _, _, _, _, _, .basicAx _ _
  | _, _, _, _, _, .botL _ | _, _, _, _, _, .topR _
  | _, _, _, _, _, .eqRefl _ _ | _, _, _, _, _, .eqSubst _ _ _ _ => []
  | _, _, _, _, P, .weaken _ _ sub | _, _, _, _, P, .negL sub
  | _, _, _, _, P, .negR sub | _, _, _, _, P, .conjL sub
  | _, _, _, _, P, .disjR sub | _, _, _, _, P, .implR sub =>
      collectProofOPVs d P sub
  | _, _, _, _, P, .conjR d₁ d₂ | _, _, _, _, P, .disjL d₁ d₂
  | _, _, _, _, P, .implL d₁ d₂ | _, _, _, _, P, .cut _ _ d₁ d₂
  | _, _, _, _, P, .allBL _ d₁ d₂ | _, _, _, _, P, .exSharpR _ d₁ d₂ =>
      collectProofOPVs d P d₁ ++ collectProofOPVs d P d₂
  | _, _, _, _, P, .exBR u d₁ d₂ | _, _, _, _, P, .allSharpL u d₁ d₂ =>
      mkOPVTask (d + 1) u P :: (collectProofOPVs d P d₁ ++ collectProofOPVs d P d₂)
  | _, _, _, _, P, .exBL (t := t) sub | _, _, _, _, P, .allBR (t := t) sub
  | _, _, _, _, P, .exSharpL (t := t) sub | _, _, _, _, P, .allSharpR (t := t) sub =>
      collectProofOPVs d (P.max ((relLenPoly t.toFunc).comp P)) sub
  | _, _, _, _, _, .pind _ _ h _ _ _ => nomatch h
  | _, _, _, _, P, .ind _ t _ _ d₀ ds =>
      mkOPVTask (d + 1) t P ::
        (collectProofOPVs d P d₀ ++ collectProofOPVs d (P.max ((relLenPoly t.toFunc).comp P)) ds)

private theorem collectProofOPVs_ind {d h ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (P : PolyBound) (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hm : IndMode.ind = IndMode.ind) (hφ : IsRelSigmaKb (d + 1) φ = true)
    (d₀ : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ds : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h
      (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    collectProofOPVs d P (.ind φ t hm hφ d₀ ds) =
      mkOPVTask (d + 1) t P ::
        (collectProofOPVs d P d₀ ++
          collectProofOPVs d (P.max ((relLenPoly t.toFunc).comp P)) ds) := by
  cases hm; rfl

private def collectProofFormTasks (d : Nat) :
    ∀ {h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      PolyBound → BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ Δ → List (FormTask (d + 1))
  | _, _, _, _, _, .ax _ _ | _, _, _, _, _, .basicAx _ _
  | _, _, _, _, _, .botL _ | _, _, _, _, _, .topR _
  | _, _, _, _, _, .eqRefl _ _ | _, _, _, _, _, .eqSubst _ _ _ _ => []
  | _, _, _, _, P, .weaken _ _ sub | _, _, _, _, P, .conjL sub | _, _, _, _, P, .disjR sub =>
      ([] : List (FormTask (d + 1))) ++ collectProofFormTasks d P sub
  | _, _, _, _, P, .negL (φ := φ) sub | _, _, _, _, P, .negR (φ := φ) sub =>
      ([] : List (FormTask (d + 1))) ++ mkFormTaskOpt d φ P ++ collectProofFormTasks d P sub
  | _, _, _, _, P, .conjR (φ := φ) (ψ := ψ) d₁ d₂
  | _, _, _, _, P, .disjL (φ := φ) (ψ := ψ) d₁ d₂
  | _, _, _, _, P, .implL (φ := φ) (ψ := ψ) d₁ d₂ =>
      ([] : List (FormTask (d + 1))) ++ mkFormTaskOpt d φ P ++ mkFormTaskOpt d ψ P ++
        collectProofFormTasks d P d₁ ++ collectProofFormTasks d P d₂
  | _, _, _, _, P, .implR (φ := φ) (ψ := ψ) sub =>
      ([] : List (FormTask (d + 1))) ++ mkFormTaskOpt d φ P ++ mkFormTaskOpt d ψ P ++
        collectProofFormTasks d P sub
  | _, _, _, _, P, .cut A _ d₁ d₂ =>
      ([] : List (FormTask (d + 1))) ++ mkFormTaskOpt d A P ++
        collectProofFormTasks d P d₁ ++ collectProofFormTasks d P d₂
  | _, _, _, _, P, .exBL (t := t) (φ := φ) sub
  | _, _, _, _, P, .allBR (t := t) (φ := φ) sub =>
      let P' := P.max ((relLenPoly t.toFunc).comp P)
      ([] : List (FormTask (d + 1))) ++ mkFormTaskOpt d (.le (.var 0) (t.rename Fin.succ)) P' ++
        mkFormTaskOpt d φ P' ++ collectProofFormTasks d P' sub
  | _, _, _, _, P, .exBR (t := t) (φ := φ) u d₁ d₂
  | _, _, _, _, P, .allBL (t := t) (φ := φ) u d₁ d₂ =>
      ([] : List (FormTask (d + 1))) ++ mkFormTaskOpt d (.le u t) P ++
        mkFormTaskOpt d (φ.subst (relSubstOne u)) P ++
        collectProofFormTasks d P d₁ ++ collectProofFormTasks d P d₂
  | _, _, _, _, P, .exSharpL (t := t) (φ := φ) sub
  | _, _, _, _, P, .allSharpR (t := t) (φ := φ) sub =>
      let P' := P.max ((relLenPoly t.toFunc).comp P)
      ([] : List (FormTask (d + 1))) ++
        mkFormTaskOpt d (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) P' ++
        mkFormTaskOpt d φ P' ++ collectProofFormTasks d P' sub
  | _, _, _, _, P, .exSharpR (t := t) (φ := φ) u d₁ d₂
  | _, _, _, _, P, .allSharpL (t := t) (φ := φ) u d₁ d₂ =>
      ([] : List (FormTask (d + 1))) ++ mkFormTaskOpt d (.le u (relBitLenTerm t)) P ++
        mkFormTaskOpt d (φ.subst (relSubstOne u)) P ++
        collectProofFormTasks d P d₁ ++ collectProofFormTasks d P d₂
  | _, _, _, _, _, .pind _ _ h _ _ _ => nomatch h
  | _, _, _, _, P, .ind φ t _ _ d₀ ds =>
      let P' := P.max ((relLenPoly t.toFunc).comp P)
      ([] : List (FormTask (d + 1))) ++ mkFormTaskOpt d (φ.subst (relSubstOne relZeroTerm)) P ++
        mkFormTaskOpt d φ P' ++
        mkFormTaskOpt d (.le (relSuccTerm (.var 0)) (t.rename Fin.succ)) P' ++
        mkFormTaskOpt d (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))) P' ++
        collectProofFormTasks d P d₀ ++ collectProofFormTasks d P' ds

private theorem collectProofFormTasks_ind {d h ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (P : PolyBound) (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hm : IndMode.ind = IndMode.ind) (hφ : IsRelSigmaKb (d + 1) φ = true)
    (d₀ : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ds : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h
      (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    collectProofFormTasks d P (.ind φ t hm hφ d₀ ds) =
      let P' := P.max ((relLenPoly t.toFunc).comp P)
      ([] : List (FormTask (d + 1))) ++ mkFormTaskOpt d (φ.subst (relSubstOne relZeroTerm)) P ++
        mkFormTaskOpt d φ P' ++
        mkFormTaskOpt d (.le (relSuccTerm (.var 0)) (t.rename Fin.succ)) P' ++
        mkFormTaskOpt d (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))) P' ++
        collectProofFormTasks d P d₀ ++ collectProofFormTasks d P' ds := by
  cases hm; rfl

private def plantedBound :
    ∀ {d h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ Δ → Nat
  | _, _, _, _, _, .ax _ _ | _, _, _, _, _, .basicAx _ _
  | _, _, _, _, _, .botL _ | _, _, _, _, _, .topR _
  | _, _, _, _, _, .eqRefl _ _ | _, _, _, _, _, .eqSubst _ _ _ _ => 0
  | _, _, _, _, _, .weaken _ _ sub | _, _, _, _, _, .negL sub | _, _, _, _, _, .negR sub
  | _, _, _, _, _, .conjL sub | _, _, _, _, _, .disjR sub | _, _, _, _, _, .implR sub
  | _, _, _, _, _, .exBL sub | _, _, _, _, _, .allBR sub
  | _, _, _, _, _, .exSharpL sub | _, _, _, _, _, .allSharpR sub => plantedBound sub
  | _, _, _, _, _, .conjR d₁ d₂ | _, _, _, _, _, .disjL d₁ d₂
  | _, _, _, _, _, .implL d₁ d₂ | _, _, _, _, _, .cut _ _ d₁ d₂
  | _, _, _, _, _, .exBR _ d₁ d₂ | _, _, _, _, _, .allBL _ d₁ d₂
  | _, _, _, _, _, .exSharpR _ d₁ d₂ =>
      max (plantedBound d₁) (plantedBound d₂)
  | _, _, _, _, _, .ind _ _ _ _ d₀ ds =>
      max (plantedBound d₀) (plantedBound ds)
  | _, _, _, _, _, .allSharpL _ d₁ d₂ =>
      max (plantedBound d₁) (plantedBound d₂ + 1)
  | _, _, _, _, _, .pind _ _ h _ _ _ => nomatch h

private theorem plantedBound_ind {d h ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hm : IndMode.ind = IndMode.ind) (hφ : IsRelSigmaKb (d + 1) φ = true)
    (d₀ : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ds : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h
      (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    plantedBound (.ind φ t hm hφ d₀ ds) = max (plantedBound d₀) (plantedBound ds) := by
  cases hm; rfl

private def falsifyBound :
    ∀ {d h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ Δ → Nat
  | _, _, _, _, _, .ax _ _ | _, _, _, _, _, .basicAx _ _
  | _, _, _, _, _, .botL _ | _, _, _, _, _, .topR _
  | _, _, _, _, _, .eqRefl _ _ | _, _, _, _, _, .eqSubst _ _ _ _ => 0
  | _, _, _, _, _, .weaken _ _ sub | _, _, _, _, _, .negL sub | _, _, _, _, _, .negR sub
  | _, _, _, _, _, .conjL sub | _, _, _, _, _, .disjR sub | _, _, _, _, _, .implR sub
  | _, _, _, _, _, .exBL sub | _, _, _, _, _, .allBR sub
  | _, _, _, _, _, .exSharpL sub | _, _, _, _, _, .allSharpR sub => falsifyBound sub
  | _, _, _, _, _, .conjR d₁ d₂ | _, _, _, _, _, .disjL d₁ d₂
  | _, _, _, _, _, .implL d₁ d₂ | _, _, _, _, _, .cut _ _ d₁ d₂
  | _, _, _, _, _, .allBL _ d₁ d₂ | _, _, _, _, _, .exSharpR _ d₁ d₂
  | _, _, _, _, _, .allSharpL _ d₁ d₂ =>
      max (falsifyBound d₁) (falsifyBound d₂)
  | _, _, _, _, _, .ind _ _ _ _ d₀ ds =>
      max (falsifyBound d₀) (falsifyBound ds)
  | _, _, _, _, _, .exBR _ d₁ d₂ =>
      max (falsifyBound d₁) (falsifyBound d₂ + 1)
  | _, _, _, _, _, .pind _ _ h _ _ _ => nomatch h

private theorem falsifyBound_ind {d h ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hm : IndMode.ind = IndMode.ind) (hφ : IsRelSigmaKb (d + 1) φ = true)
    (d₀ : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ds : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h
      (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    falsifyBound (.ind φ t hm hφ d₀ ds) = max (falsifyBound d₀) (falsifyBound ds) := by
  cases hm; rfl

private def dtCallsBound :
    ∀ {d h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      PolyBound → BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ Δ → PolyBound
  | _, _, _, _, _, _, .ax _ _ | _, _, _, _, _, _, .basicAx _ _
  | _, _, _, _, _, _, .botL _ | _, _, _, _, _, _, .topR _
  | _, _, _, _, _, _, .eqRefl _ _ | _, _, _, _, _, _, .eqSubst _ _ _ _ => PolyBound.const 0
  | _, _, _, _, _, P, .weaken _ _ sub | _, _, _, _, _, P, .conjL sub
  | _, _, _, _, _, P, .disjR sub => dtCallsBound P sub
  | _, _, _, _, _, P, .negL sub | _, _, _, _, _, P, .negR sub =>
      (dtCallsBound P sub).add (PolyBound.const 1)
  | _, _, _, _, _, P, .conjR d₁ d₂ | _, _, _, _, _, P, .disjL d₁ d₂
  | _, _, _, _, _, P, .implL d₁ d₂ | _, _, _, _, _, P, .exBR _ d₁ d₂
  | _, _, _, _, _, P, .allBL _ d₁ d₂ | _, _, _, _, _, P, .exSharpR _ d₁ d₂
  | _, _, _, _, _, P, .allSharpL _ d₁ d₂ =>
      ((dtCallsBound P d₁).max (dtCallsBound P d₂)).add (PolyBound.const 2)
  | _, _, _, _, _, P, .implR sub => (dtCallsBound P sub).add (PolyBound.const 2)
  | _, _, _, _, _, P, .cut _ _ d₁ d₂ =>
      ((dtCallsBound P d₁).max (dtCallsBound P d₂)).add (PolyBound.const 1)
  | _, _, _, _, _, P, .exBL (t := t) sub | _, _, _, _, _, P, .allBR (t := t) sub
  | _, _, _, _, _, P, .exSharpL (t := t) sub | _, _, _, _, _, P, .allSharpR (t := t) sub =>
      (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) sub).add (PolyBound.const 2)
  | _, _, _, _, _, _, .pind _ _ h _ _ _ => nomatch h
  | _, _, _, _, _, P, .ind _ t _ _ d₀ ds =>
      ((dtCallsBound P d₀).max
        (((relLenPoly t.toFunc).comp P).add
          (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) ds))).add
        (PolyBound.const 4)

private theorem dtCallsBound_ind {d h ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (P : PolyBound) (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hm : IndMode.ind = IndMode.ind) (hφ : IsRelSigmaKb (d + 1) φ = true)
    (d₀ : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ds : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h
      (φ :: .le (relSuccTerm (.var 0)) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map (·.rename Fin.succ))) :
    dtCallsBound P (.ind φ t hm hφ d₀ ds) =
      ((dtCallsBound P d₀).max
        (((relLenPoly t.toFunc).comp P).add
          (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) ds))).add
        (PolyBound.const 4) := by
  cases hm; rfl

private theorem bitLen_mono_loc {a b : Nat} (h : a ≤ b) : bitLen a ≤ bitLen b :=
  bitLen_mono h

private theorem bitLen_le_self_loc : ∀ x : Nat, bitLen x ≤ x
  | 0 => by simp
  | x + 1 => by
      rw [bitLen_pos (by omega)]
      have := bitLen_le_self_loc ((x + 1) / 2)
      omega

private theorem maxBitLen_consEnv_loc {ctx : Nat} (v : Nat) (ρ : Fin ctx → Nat) :
    maxBitLen (consEnv v ρ) = Nat.max (bitLen v) (maxBitLen ρ) :=
  maxBitLen_consEnv v ρ

private def indBinSearch {d : Nat} {topOPVs : List (OPV1Task (d + 1))}
    {forms : ∀ l' : Nat, l' < d + 1 → List (FormTask (l' + 1))} {extraPoly : PolyBound}
    (W : SipserFormsWitness (d + 1) topOPVs forms extraPoly)
    {ctx : Nat} (φ : RelBussForm (ctx + 1)) (hφ : IsFormTask (d + 1) φ = true)
    (P' : PolyBound) (ρ : Fin ctx → Nat) (hρ : maxBitLen ρ ≤ P'.eval W.m)
    (hMem : ⟨ctx + 1, φ, P', Bool.or_eq_true _ _ |>.mp hφ⟩ ∈ forms d (Nat.lt_succ_self d))
    (tVal : Nat) (htVal : bitLen tVal ≤ P'.eval W.m) :
    ∀ (lo hi : Nat) (st : AdvStateForms W.m W.B),
      lo < hi → hi ≤ tVal →
      LockedTrue W.dec st (consEnv lo ρ) φ →
      LockedFalse W.dec st (consEnv hi ρ) φ →
      { res : Nat × AdvStateForms W.m W.B //
        res.1 + 1 ≤ tVal ∧
        st.le res.2 ∧
        res.2.planted = st.planted ∧
        res.2.queried.length ≤ st.queried.length + bitLen (hi - lo - 1) * W.Hmax ∧
        LockedTrue W.dec res.2 (consEnv res.1 ρ) φ ∧
        LockedFalse W.dec res.2 (consEnv (res.1 + 1) ρ) φ }
  | lo, hi, st, hlt, hhi, hLo, hHi =>
      if hdone : lo + 1 = hi then
        ⟨(lo, st), by omega, st.le_refl, rfl, Nat.le_add_right _ _, hLo, by rw [hdone]; exact hHi⟩
      else
        let mid := (lo + hi) / 2
        have hMidLo : lo < mid := by dsimp only [mid]; omega
        have hMidHi : mid < hi := by dsimp only [mid]; omega
        have hMidLe : maxBitLen (consEnv mid ρ) ≤ P'.eval W.m := by
          rw [maxBitLen_consEnv_loc]
          exact Nat.max_le.mpr ⟨Nat.le_trans (bitLen_mono_loc (by omega)) htVal, hρ⟩
        let lk := lockFormTask W st φ hφ P' (consEnv mid ρ) hMidLe hMem
        let st1 := lk.1.2
        have hnPos : 1 ≤ hi - lo - 1 := by omega
        have hBitStep : ∀ k : Nat, k ≤ (hi - lo - 1) / 2 →
            bitLen k * W.Hmax + W.Hmax ≤ bitLen (hi - lo - 1) * W.Hmax := fun k hk => by
          have hb : bitLen k + 1 ≤ bitLen (hi - lo - 1) := by
            have hdiv := bitLen_pos (x := hi - lo - 1) (by omega : hi - lo - 1 ≠ 0)
            have hm := bitLen_mono_loc hk
            omega
          calc bitLen k * W.Hmax + W.Hmax
              = (bitLen k + 1) * W.Hmax := by ring
            _ ≤ bitLen (hi - lo - 1) * W.Hmax := Nat.mul_le_mul_right W.Hmax hb
        match hb : lk.1.1 with
        | true =>
            have hMidT : LockedTrue W.dec st1 (consEnv mid ρ) φ := by
              have hl := lk.2.2.2.2.2
              simpa [hb] using hl
            have recCall := indBinSearch W φ hφ P' ρ hρ hMem tVal htVal mid hi st1
              hMidHi hhi hMidT (lockedFalse_mono lk.2.1 hHi)
            ⟨recCall.1, recCall.2.1, AdvStateForms.le_trans lk.2.1 recCall.2.2.1,
              by rw [recCall.2.2.2.1, lk.2.2.1],
              by
                have hLen : recCall.1.2.queried.length ≤
                    lk.1.2.queried.length + bitLen (hi - mid - 1) * W.Hmax := recCall.2.2.2.2.1
                have hLk := lk.2.2.2.2.1
                have hK : hi - mid - 1 ≤ (hi - lo - 1) / 2 := by dsimp only [mid]; omega
                have hB := hBitStep (hi - mid - 1) hK
                omega,
              recCall.2.2.2.2.2.1, recCall.2.2.2.2.2.2⟩
        | false =>
            have hMidF : LockedFalse W.dec st1 (consEnv mid ρ) φ := by
              have hl := lk.2.2.2.2.2
              simpa [hb] using hl
            have recCall := indBinSearch W φ hφ P' ρ hρ hMem tVal htVal lo mid st1
              hMidLo (by omega) (lockedTrue_mono lk.2.1 hLo) hMidF
            ⟨recCall.1, recCall.2.1, AdvStateForms.le_trans lk.2.1 recCall.2.2.1,
              by rw [recCall.2.2.2.1, lk.2.2.1],
              by
                have hLen : recCall.1.2.queried.length ≤
                    lk.1.2.queried.length + bitLen (mid - lo - 1) * W.Hmax := recCall.2.2.2.2.1
                have hLk := lk.2.2.2.2.1
                have hK : mid - lo - 1 ≤ (hi - lo - 1) / 2 := by dsimp only [mid]; omega
                have hB := hBitStep (mid - lo - 1) hK
                omega,
              recCall.2.2.2.2.2.1, recCall.2.2.2.2.2.2⟩
termination_by lo hi => hi - lo

private theorem polyBound_const_eval (k m : Nat) : (PolyBound.const k).eval m = k + 1 := by
  simp [PolyBound.eval, PolyBound.const]

private theorem gammaOK_of_isFormTask {d m B ctx : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))} {st : AdvStateForms m B}
    {ρ : Fin ctx → Nat} {γ : RelBussForm ctx}
    (hFT : IsFormTask (d + 1) γ = true) (hG : GammaOK (d := d) dec st ρ γ) :
    LockedTrue dec st ρ γ :=
  match hG with
  | .ant (x := x) _ => by
      have hc := isFormTask_antForm_false (Nat.succ_pos d) x
      rw [hc] at hFT; cases hFT
  | .antRow _ _ hl => hl
  | .form _ hl => hl

private theorem deltaOK_of_isFormTask {d m B ctx : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))} {st : AdvStateForms m B}
    {ρ : Fin ctx → Nat} {δ : RelBussForm ctx}
    (hFT : IsFormTask (d + 1) δ = true) (hD : DeltaOK (d := d) dec st ρ δ) :
    LockedFalse dec st ρ δ :=
  match hD with
  | .rootPi (x := x) _ => by
      have hc := isFormTask_rootPiForm_false (Nat.succ_pos d) x
      rw [hc] at hFT; cases hFT
  | .conseq (x := x) _ => by
      have hc := isFormTask_conseqForm_false (Nat.succ_pos d) x
      rw [hc] at hFT; cases hFT
  | .form _ hl => hl

private theorem isRelSigma0b_rootPiForm_false {i ctx : Nat} (x : Fin ctx) :
    IsRelSigma0b (rootPiForm i ctx x) = false := by
  rw [rootPiForm_eq_impl]
  rfl

private theorem isRelSigma0b_conseqForm_false {i ctx : Nat} (x : Fin ctx) :
    IsRelSigma0b (conseqForm i ctx x) = false := by
  rw [conseqForm_unfold]
  rfl

private theorem deltaOK_impl_cases {d m B ctx : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))} {st : AdvStateForms m B}
    {ρ : Fin ctx → Nat} {φ ψ : RelBussForm ctx}
    (hD : DeltaOK (d := d) dec st ρ (.impl φ ψ)) :
    (∃ x : Fin ctx, φ = antForm (d + 1) ctx x ∧ ψ = conseqForm (d + 1) ctx x ∧
      ρ x = 2 ^ m - 1) ∨
    (IsFormTask (d + 1) (.impl φ ψ) = true ∧ LockedFalse dec st ρ (.impl φ ψ)) :=
  let aux : ∀ χ : RelBussForm ctx, DeltaOK (d := d) dec st ρ χ →
      ∀ a b : RelBussForm ctx, χ = .impl a b →
        (∃ x : Fin ctx, a = antForm (d + 1) ctx x ∧ b = conseqForm (d + 1) ctx x ∧
          ρ x = 2 ^ m - 1) ∨
        (IsFormTask (d + 1) (.impl a b) = true ∧ LockedFalse dec st ρ (.impl a b)) :=
    fun χ hχ a b heq =>
      match hχ with
      | .rootPi (x := x) hx => by
          rw [rootPiForm_eq_impl] at heq
          injection heq with _ h1 h2
          exact Or.inl ⟨x, h1.symm, h2.symm, hx⟩
      | .conseq _ => by
          rw [conseqForm_unfold] at heq
          cases heq
      | .form hft hl => by
          subst heq
          exact Or.inr ⟨hft, hl⟩
  aux (.impl φ ψ) hD φ ψ rfl

private theorem gammaOK_exB_payload {d m B ctx : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))} {st : AdvStateForms m B}
    {ρ : Fin ctx → Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (hG : GammaOK (d := d) dec st ρ (.exB t φ)) :
    IsFormTask (d + 1) φ = true ∧ LockedTrue dec st ρ (.exB t φ) :=
  let aux : ∀ χ : RelBussForm ctx, GammaOK (d := d) dec st ρ χ →
      ∀ t' : RelPV1Term ctx, ∀ body : RelBussForm (ctx + 1), χ = .exB t' body →
        IsFormTask (d + 1) body = true ∧ LockedTrue dec st ρ (.exB t' body) :=
    fun χ hχ t' body heq =>
      match hχ with
      | .ant _ => by cases heq
      | .antRow _ hpi hl => by
          injection heq with _ h1 h2
          subst h1; subst h2
          exact ⟨isFormTask_of_pi hpi, hl⟩
      | .form hft hl => by
          subst heq
          exact ⟨isFormTask_exB_inv hft, hl⟩
  aux (.exB t φ) hG t φ rfl

private theorem deltaOK_exB_cases {d m B ctx : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))} {st : AdvStateForms m B}
    {ρ : Fin ctx → Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (hD : DeltaOK (d := d) dec st ρ (.exB t φ)) :
    (∃ x : Fin ctx,
      φ = ((RelBussForm.allSharp (.var 1) ((sipserPiInner (d + 1)).subst
        (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))).rename
          (liftRen (fun _ : Fin 1 => x))) ∧
      ρ x = 2 ^ m - 1) ∨
    (IsFormTask (d + 1) (.exB t φ) = true ∧ LockedFalse dec st ρ (.exB t φ)) :=
  let aux : ∀ χ : RelBussForm ctx, DeltaOK (d := d) dec st ρ χ →
      ∀ t' : RelPV1Term ctx, ∀ body : RelBussForm (ctx + 1), χ = .exB t' body →
        (∃ x : Fin ctx,
          body = ((RelBussForm.allSharp (.var 1) ((sipserPiInner (d + 1)).subst
            (relBBSeqSubst (.var 0) (iterDblTerm 2 (.var 0))))).rename
              (liftRen (fun _ : Fin 1 => x))) ∧
          ρ x = 2 ^ m - 1) ∨
        (IsFormTask (d + 1) (.exB t' body) = true ∧ LockedFalse dec st ρ (.exB t' body)) :=
    fun χ hχ t' body heq =>
      match hχ with
      | .rootPi _ => by rw [rootPiForm_eq_impl] at heq; cases heq
      | .conseq (x := x) hx => by
          rw [conseqForm_unfold] at heq
          injection heq with _ _ h2
          exact Or.inl ⟨x, h2.symm, hx⟩
      | .form hft hl => by subst heq; exact Or.inr ⟨hft, hl⟩
  aux (.exB t φ) hD t φ rfl

private theorem gammaOK_allSharp_cases {d m B ctx : Nat}
    {dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))} {st : AdvStateForms m B}
    {ρ : Fin ctx → Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (hG : GammaOK (d := d) dec st ρ (.allSharp t φ)) :
    (∃ x : Fin ctx, t = .var x ∧
      φ = .exB (iterDblTerm 2 (.var x.succ)) (sipserPiAt (d + 1) ctx x) ∧
      ρ x = 2 ^ m - 1) ∨
    (IsFormTask (d + 1) (.allSharp t φ) = true ∧ LockedTrue dec st ρ (.allSharp t φ)) :=
  let aux : ∀ χ : RelBussForm ctx, GammaOK (d := d) dec st ρ χ →
      ∀ t' : RelPV1Term ctx, ∀ body : RelBussForm (ctx + 1), χ = .allSharp t' body →
        (∃ x : Fin ctx, t' = .var x ∧
          body = .exB (iterDblTerm 2 (.var x.succ)) (sipserPiAt (d + 1) ctx x) ∧
          ρ x = 2 ^ m - 1) ∨
        (IsFormTask (d + 1) (.allSharp t' body) = true ∧
          LockedTrue dec st ρ (.allSharp t' body)) :=
    fun χ hχ t' body heq =>
      match hχ with
      | .ant (x := x) hx => by
          dsimp only [antForm] at heq
          injection heq with _ h1 h2
          exact Or.inl ⟨x, h1.symm, h2.symm, hx⟩
      | .antRow _ _ _ => by cases heq
      | .form hft hl => by subst heq; exact Or.inr ⟨hft, hl⟩
  aux (.allSharp t φ) hG t φ rfl

private theorem mul_add_one_le_loc {a b h : Nat} (hle : a + 1 ≤ b) : a * h + h ≤ b * h := by
  calc a * h + h = (a + 1) * h := by ring
    _ ≤ b * h := Nat.mul_le_mul_right h hle

private theorem mul_add_two_le_loc {a b h : Nat} (hle : a + 2 ≤ b) : a * h + h + h ≤ b * h := by
  calc a * h + h + h = (a + 2) * h := by ring
    _ ≤ b * h := Nat.mul_le_mul_right h hle

private theorem dtCalls_max_left {a b : PolyBound} {c m : Nat} :
    a.eval m + c ≤ ((a.max b).add (PolyBound.const c)).eval m := by
  have hA := PolyBound.le_eval_add (a.max b) (PolyBound.const c) m
  have hM := PolyBound.le_eval_max_left a b m
  rw [polyBound_const_eval] at hA; omega

private theorem dtCalls_max_right {a b : PolyBound} {c m : Nat} :
    b.eval m + c ≤ ((a.max b).add (PolyBound.const c)).eval m := by
  have hA := PolyBound.le_eval_add (a.max b) (PolyBound.const c) m
  have hM := PolyBound.le_eval_max_right a b m
  rw [polyBound_const_eval] at hA; omega

private theorem walkDeriv {d : Nat}
    {topOPVs : List (OPV1Task (d + 1))}
    {forms : ∀ l' : Nat, l' < d + 1 → List (FormTask (l' + 1))} {extraPoly : PolyBound}
    (W : SipserFormsWitness (d + 1) topOPVs forms extraPoly) :
    ∀ {h ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
      (π : BoundedRelLKBProof .ind (d + 1) (d + 1) 0 h Γ Δ)
      (P : PolyBound) (st : AdvStateForms W.m W.B) (ρ : Fin ctx → Nat),
      maxBitLen ρ ≤ P.eval W.m →
      (∀ t ∈ collectProofOPVs d P π, t ∈ topOPVs) →
      (∀ ft ∈ collectProofFormTasks d P π, ft ∈ forms d (Nat.lt_succ_self d)) →
      st.planted.length + plantedBound π < W.m + 1 →
      st.queried.length + (dtCallsBound P π).eval W.m * W.Hmax +
        falsifyBound π + plantedBound π < W.B →
      (∀ γ ∈ Γ, GammaOK (d := d) W.dec st ρ γ) →
      (∀ δ ∈ Δ, DeltaOK (d := d) W.dec st ρ δ) →
      False
  | _, ctx, Γ, Δ, π, P, st, ρ, hρ, hOPVs, hForms, hPl, hQr, hΓ, hΔ =>
      match π with
      | .ax h1 h2 =>
          gammaOK_deltaOK_ax_false (hΓ _ h1) (hΔ _ h2)
      | .basicAx hax hm =>
          match hΔ _ hm with
          | .rootPi (x := x) _ => by
              have h0 := relHierAx_isRelSigma0b hax
              rw [isRelSigma0b_rootPiForm_false x] at h0
              cases h0
          | .conseq (x := x) _ => by
              have h0 := relHierAx_isRelSigma0b hax
              rw [isRelSigma0b_conseqForm_false x] at h0
              cases h0
          | .form _ hl =>
              hl (witnessEnv st.queried) (envMatch_witnessEnv _)
                (relHierAx_sound (refOracle W.dec (witnessEnv st.queried)) ρ hax)
      | .botL hbot =>
          match hΓ _ hbot with
          | .form _ hl => hl (witnessEnv st.queried) (envMatch_witnessEnv _)
      | .topR htop =>
          match hΔ _ htop with
          | .form _ hl => hl (witnessEnv st.queried) (envMatch_witnessEnv _) trivial
      | .eqRefl t heq =>
          match hΔ _ heq with
          | .form _ hl => hl (witnessEnv st.queried) (envMatch_witnessEnv _) rfl
      | .eqSubst t₁ t₂ φ hσ =>
          let y₀ := witnessEnv st.queried
          have hm := envMatch_witnessEnv st.queried
          have hσ1 : IsRelSigma0b (φ.subst (relSubstOne t₁)) = true := by
            rw [isRelSigma0b_subst]; exact hσ
          have hσ2 : IsRelSigma0b (φ.subst (relSubstOne t₂)) = true := by
            rw [isRelSigma0b_subst]; exact hσ
          have hlEq := gammaOK_of_isFormTask (isFormTask_of_sigma0b rfl)
            (hΓ (.eq t₁ t₂) List.mem_cons_self)
          have hl1 := gammaOK_of_isFormTask (isFormTask_of_sigma0b hσ1)
            (hΓ (φ.subst (relSubstOne t₁)) (.tail _ List.mem_cons_self))
          have hl2 := deltaOK_of_isFormTask (isFormTask_of_sigma0b hσ2)
            (hΔ (φ.subst (relSubstOne t₂)) List.mem_cons_self)
          have heq : evalRelTerm (refOracle W.dec y₀) ρ t₁ =
              evalRelTerm (refOracle W.dec y₀) ρ t₂ := hlEq y₀ hm
          have h1 : RelSat (refOracle W.dec y₀) ρ (φ.subst (relSubstOne t₁)) := hl1 y₀ hm
          have h2 : RelSat (refOracle W.dec y₀) ρ (φ.subst (relSubstOne t₂)) := by
            rw [relSat_substOne] at h1 ⊢
            rwa [← heq]
          hl2 y₀ hm h2
      | .weaken h1 h2 sub =>
          walkDeriv W sub P st ρ hρ hOPVs hForms
            (by dsimp only [plantedBound] at hPl; exact hPl)
            (by dsimp only [dtCallsBound, falsifyBound, plantedBound] at hQr; exact hQr)
            (fun γ hm => hΓ γ (h1 γ hm)) (fun δ hm => hΔ δ (h2 δ hm))
      | .negL (φ := φ) sub =>
          match hΓ (.neg φ) List.mem_cons_self with
          | .form hft hlNeg =>
              have hφFT : IsFormTask (d + 1) φ = true := isFormTask_neg_inv hft
              have hMem : ⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp hφFT⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_right _ (mem_mkFormTaskOpt hφFT)))
              let lk := lockFormTask W st φ hφFT P ρ hρ hMem
              have hFalse : LockedFalse W.dec lk.1.2 ρ φ := by
                cases hb : lk.1.1 with
                | false => have := lk.2.2.2.2.2; simpa [hb] using this
                | true =>
                    exfalso
                    have hT : RelSat (refOracle W.dec (witnessEnv lk.1.2.queried)) ρ φ := by
                      have := lk.2.2.2.2.2
                      simp only [hb, ↓reduceIte] at this
                      exact this _ (envMatch_witnessEnv _)
                    rw [lk.2.2.2.1] at hT
                    exact hlNeg (witnessEnv st.queried) (envMatch_witnessEnv _) hT
              have hDtLe : ((dtCallsBound P sub).eval W.m + 1) ≤ (dtCallsBound P (.negL sub)).eval W.m := by
                dsimp only [dtCallsBound]
                have hA := PolyBound.le_eval_add (dtCallsBound P sub) (PolyBound.const 1) W.m
                rw [polyBound_const_eval] at hA; omega
              walkDeriv W sub P lk.1.2 ρ hρ
                (fun t ht => hOPVs t ht)
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by dsimp only [plantedBound] at hPl; rw [lk.2.2.1]; exact hPl)
                (by
                  dsimp only [falsifyBound, plantedBound] at hQr
                  have := lk.2.2.2.2.1
                  have h1 : (dtCallsBound P sub).eval W.m * W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.negL sub)).eval W.m * W.Hmax := by
                    calc (dtCallsBound P sub).eval W.m * W.Hmax + W.Hmax
                        = ((dtCallsBound P sub).eval W.m + 1) * W.Hmax := by ring
                      _ ≤ (dtCallsBound P (.negL sub)).eval W.m * W.Hmax :=
                          Nat.mul_le_mul_right W.Hmax hDtLe
                  omega)
                (fun γ hm => gammaOK_mono lk.2.1 (hΓ γ (.tail _ hm)))
                (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hφFT hFalse)
                  (fun hm' => deltaOK_mono lk.2.1 (hΔ δ hm')))
      | .negR (φ := φ) sub =>
          match hΔ (.neg φ) List.mem_cons_self with
          | .form hft hlNeg =>
              have hφFT : IsFormTask (d + 1) φ = true := isFormTask_neg_inv hft
              have hMem : ⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp hφFT⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_right _ (mem_mkFormTaskOpt hφFT)))
              let lk := lockFormTask W st φ hφFT P ρ hρ hMem
              have hTrue : LockedTrue W.dec lk.1.2 ρ φ := by
                cases hb : lk.1.1 with
                | true => have := lk.2.2.2.2.2; simpa [hb] using this
                | false =>
                    exfalso
                    have hF : ¬ RelSat (refOracle W.dec (witnessEnv lk.1.2.queried)) ρ φ := by
                      have := lk.2.2.2.2.2
                      simp only [hb, Bool.false_eq_true, ↓reduceIte] at this
                      exact this _ (envMatch_witnessEnv _)
                    rw [lk.2.2.2.1] at hF
                    exact hlNeg (witnessEnv st.queried) (envMatch_witnessEnv _) hF
              have hDtLe : ((dtCallsBound P sub).eval W.m + 1) ≤ (dtCallsBound P (.negR sub)).eval W.m := by
                dsimp only [dtCallsBound]
                have hA := PolyBound.le_eval_add (dtCallsBound P sub) (PolyBound.const 1) W.m
                rw [polyBound_const_eval] at hA; omega
              walkDeriv W sub P lk.1.2 ρ hρ
                hOPVs
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by dsimp only [plantedBound] at hPl; rw [lk.2.2.1]; exact hPl)
                (by
                  dsimp only [falsifyBound, plantedBound] at hQr
                  have := lk.2.2.2.2.1
                  have h1 : (dtCallsBound P sub).eval W.m * W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.negR sub)).eval W.m * W.Hmax := by
                    calc (dtCallsBound P sub).eval W.m * W.Hmax + W.Hmax
                        = ((dtCallsBound P sub).eval W.m + 1) * W.Hmax := by ring
                      _ ≤ (dtCallsBound P (.negR sub)).eval W.m * W.Hmax :=
                          Nat.mul_le_mul_right W.Hmax hDtLe
                  omega)
                (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hφFT hTrue)
                  (fun hm' => gammaOK_mono lk.2.1 (hΓ γ hm')))
                (fun δ hm => deltaOK_mono lk.2.1 (hΔ δ (.tail _ hm)))
      | .conjL (φ := φ) (ψ := ψ) sub =>
          match hΓ (.conj φ ψ) List.mem_cons_self with
          | .form hft hlConj =>
              have hBoth := isFormTask_conj_inv hft
              have hφT : LockedTrue W.dec st ρ φ := fun y hy => (hlConj y hy).1
              have hψT : LockedTrue W.dec st ρ ψ := fun y hy => (hlConj y hy).2
              walkDeriv W sub P st ρ hρ hOPVs
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by dsimp only [plantedBound] at hPl; exact hPl)
                (by dsimp only [dtCallsBound, falsifyBound, plantedBound] at hQr; exact hQr)
                (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.1 hφT)
                  (fun hm1 => (List.mem_cons.mp hm1).elim (fun h => by subst h; exact .form hBoth.2 hψT)
                    (fun hm2 => hΓ γ (.tail _ hm2))))
                hΔ
      | .disjR (φ := φ) (ψ := ψ) sub =>
          match hΔ (.disj φ ψ) List.mem_cons_self with
          | .form hft hlDisj =>
              have hBoth := isFormTask_disj_inv hft
              have hφF : LockedFalse W.dec st ρ φ := fun y hy h => hlDisj y hy (Or.inl h)
              have hψF : LockedFalse W.dec st ρ ψ := fun y hy h => hlDisj y hy (Or.inr h)
              walkDeriv W sub P st ρ hρ hOPVs
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by dsimp only [plantedBound] at hPl; exact hPl)
                (by dsimp only [dtCallsBound, falsifyBound, plantedBound] at hQr; exact hQr)
                hΓ
                (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.1 hφF)
                  (fun hm1 => (List.mem_cons.mp hm1).elim (fun h => by subst h; exact .form hBoth.2 hψF)
                    (fun hm2 => hΔ δ (.tail _ hm2))))
      | .implR (φ := φ) (ψ := ψ) sub =>
          match deltaOK_impl_cases (hΔ (.impl φ ψ) List.mem_cons_self) with
          | .inl ⟨x, hφEq, hψEq, hx⟩ =>
              have hDtLe : (dtCallsBound P sub).eval W.m ≤
                  (dtCallsBound P (.implR sub)).eval W.m := by
                dsimp only [dtCallsBound]
                have := PolyBound.le_eval_add (dtCallsBound P sub) (PolyBound.const 2) W.m
                omega
              walkDeriv W sub P st ρ hρ hOPVs
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by dsimp only [plantedBound] at hPl; exact hPl)
                (by dsimp only [falsifyBound, plantedBound] at hQr
                    have := Nat.mul_le_mul_right W.Hmax hDtLe; omega)
                (fun γ hm => (List.mem_cons.mp hm).elim
                  (fun h => by subst h; rw [hφEq]; exact .ant hx) (hΓ γ))
                (fun δ hm => (List.mem_cons.mp hm).elim
                  (fun h => by subst h; rw [hψEq]; exact .conseq hx)
                  (fun hm' => hΔ δ (.tail _ hm')))
          | .inr ⟨hft, hlImpl⟩ =>
              have hBoth := isFormTask_impl_inv hft
              have hMem1 : ⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp hBoth.1⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hBoth.1))))
              have hMem2 : ⟨ctx, ψ, P, Bool.or_eq_true _ _ |>.mp hBoth.2⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_right _ (mem_mkFormTaskOpt hBoth.2)))
              let lk1 := lockFormTask W st φ hBoth.1 P ρ hρ hMem1
              let lk2 := lockFormTask W lk1.1.2 ψ hBoth.2 P ρ hρ hMem2
              have hφT : LockedTrue W.dec lk2.1.2 ρ φ := by
                apply lockedTrue_mono lk2.2.1
                cases hb : lk1.1.1 with
                | true => have := lk1.2.2.2.2.2; simpa [hb] using this
                | false =>
                    exfalso
                    have hF : ¬ RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ := by
                      have := lk1.2.2.2.2.2
                      simp only [hb, Bool.false_eq_true, ↓reduceIte] at this
                      have h := this _ (envMatch_witnessEnv _)
                      rwa [lk1.2.2.2.1] at h
                    exact hlImpl (witnessEnv st.queried) (envMatch_witnessEnv _) (fun h => absurd h hF)
              have hψF : LockedFalse W.dec lk2.1.2 ρ ψ := by
                cases hb : lk2.1.1 with
                | false => have := lk2.2.2.2.2.2; simpa [hb] using this
                | true =>
                    exfalso
                    have hT : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ ψ := by
                      have := lk2.2.2.2.2.2
                      simp only [hb, ↓reduceIte] at this
                      have h := this _ (envMatch_witnessEnv _)
                      rwa [lk2.2.2.2.1, lk1.2.2.2.1] at h
                    exact hlImpl (witnessEnv st.queried) (envMatch_witnessEnv _) (fun _ => hT)
              have hDtLe : (dtCallsBound P sub).eval W.m + 2 ≤
                  (dtCallsBound P (.implR sub)).eval W.m := by
                dsimp only [dtCallsBound]
                have hA := PolyBound.le_eval_add (dtCallsBound P sub) (PolyBound.const 2) W.m
                rw [polyBound_const_eval] at hA; omega
              walkDeriv W sub P lk2.1.2 ρ hρ hOPVs
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by dsimp only [plantedBound] at hPl; rw [lk2.2.2.1, lk1.2.2.1]; exact hPl)
                (by
                  dsimp only [falsifyBound, plantedBound] at hQr
                  have := lk1.2.2.2.2.1; have := lk2.2.2.2.2.1
                  have h1 : (dtCallsBound P sub).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.implR sub)).eval W.m * W.Hmax := by
                    calc (dtCallsBound P sub).eval W.m * W.Hmax + W.Hmax + W.Hmax
                        = ((dtCallsBound P sub).eval W.m + 2) * W.Hmax := by ring
                      _ ≤ (dtCallsBound P (.implR sub)).eval W.m * W.Hmax :=
                          Nat.mul_le_mul_right W.Hmax hDtLe
                  omega)
                (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.1 hφT)
                  (fun hm' => gammaOK_mono (AdvStateForms.le_trans lk1.2.1 lk2.2.1) (hΓ γ hm')))
                (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.2 hψF)
                  (fun hm' => deltaOK_mono (AdvStateForms.le_trans lk1.2.1 lk2.2.1) (hΔ δ (.tail _ hm'))))
      | .conjR (φ := φ) (ψ := ψ) d₁ d₂ =>
          match hΔ (.conj φ ψ) List.mem_cons_self with
          | .form hft hlConj =>
              have hBoth := isFormTask_conj_inv hft
              have hMem1 : ⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp hBoth.1⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hBoth.1)))))
              have hMem2 : ⟨ctx, ψ, P, Bool.or_eq_true _ _ |>.mp hBoth.2⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hBoth.2))))
              let lk1 := lockFormTask W st φ hBoth.1 P ρ hρ hMem1
              have hDtLe1 : (dtCallsBound P d₁).eval W.m + 2 ≤
                  (dtCallsBound P (.conjR d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_left
              have hDtLe2 : (dtCallsBound P d₂).eval W.m + 2 ≤
                  (dtCallsBound P (.conjR d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_right
              match hb1 : lk1.1.1 with
              | false =>
                  have hF1 : LockedFalse W.dec lk1.1.2 ρ φ := by
                    have hl := lk1.2.2.2.2.2; simpa [hb1] using hl
                  have hDt1 : (dtCallsBound P d₁).eval W.m * W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.conjR d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_one_le_loc (by omega)
                  walkDeriv W d₁ P lk1.1.2 ρ hρ
                    (fun t ht => hOPVs t (List.mem_append_left _ ht))
                    (fun ft hft => hForms ft (List.mem_append_left _ (List.mem_append_right _ hft)))
                    (by have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lk1.2.2.1]; omega)
                    (by have := Nat.le_max_left (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lk1.2.2.2.2.1; omega)
                    (fun γ hm => gammaOK_mono lk1.2.1 (hΓ γ hm))
                    (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.1 hF1)
                      (fun hm' => deltaOK_mono lk1.2.1 (hΔ δ (.tail _ hm'))))
              | true =>
                  let lk2 := lockFormTask W lk1.1.2 ψ hBoth.2 P ρ hρ hMem2
                  have hF2 : LockedFalse W.dec lk2.1.2 ρ ψ := by
                    cases hb2 : lk2.1.1 with
                    | false => have hl := lk2.2.2.2.2.2; simpa [hb2] using hl
                    | true =>
                        exfalso
                        have hT1 : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ := by
                          have hl := lk1.2.2.2.2.2; simp only [hb1, ↓reduceIte] at hl
                          have h := hl _ (envMatch_witnessEnv _)
                          rwa [lk1.2.2.2.1] at h
                        have hT2 : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ ψ := by
                          have hl := lk2.2.2.2.2.2; simp only [hb2, ↓reduceIte] at hl
                          have h := hl _ (envMatch_witnessEnv _)
                          rwa [lk2.2.2.2.1, lk1.2.2.2.1] at h
                        exact hlConj (witnessEnv st.queried) (envMatch_witnessEnv _) ⟨hT1, hT2⟩
                  have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.conjR d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_two_le_loc hDtLe2
                  walkDeriv W d₂ P lk2.1.2 ρ hρ
                    (fun t ht => hOPVs t (List.mem_append_right _ ht))
                    (fun ft hft => hForms ft (List.mem_append_right _ hft))
                    (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lk2.2.2.1, lk1.2.2.1]; omega)
                    (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lk1.2.2.2.2.1; have := lk2.2.2.2.2.1; omega)
                    (fun γ hm => gammaOK_mono (AdvStateForms.le_trans lk1.2.1 lk2.2.1) (hΓ γ hm))
                    (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.2 hF2)
                      (fun hm' => deltaOK_mono (AdvStateForms.le_trans lk1.2.1 lk2.2.1)
                        (hΔ δ (.tail _ hm'))))
      | .disjL (φ := φ) (ψ := ψ) d₁ d₂ =>
          match hΓ (.disj φ ψ) List.mem_cons_self with
          | .form hft hlDisj =>
              have hBoth := isFormTask_disj_inv hft
              have hMem1 : ⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp hBoth.1⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hBoth.1)))))
              have hMem2 : ⟨ctx, ψ, P, Bool.or_eq_true _ _ |>.mp hBoth.2⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hBoth.2))))
              let lk1 := lockFormTask W st φ hBoth.1 P ρ hρ hMem1
              have hDtLe1 : (dtCallsBound P d₁).eval W.m + 2 ≤
                  (dtCallsBound P (.disjL d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_left
              have hDtLe2 : (dtCallsBound P d₂).eval W.m + 2 ≤
                  (dtCallsBound P (.disjL d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_right
              match hb1 : lk1.1.1 with
              | true =>
                  have hT1 : LockedTrue W.dec lk1.1.2 ρ φ := by
                    have hl := lk1.2.2.2.2.2; simpa [hb1] using hl
                  have hDt1 : (dtCallsBound P d₁).eval W.m * W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.disjL d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_one_le_loc (by omega)
                  walkDeriv W d₁ P lk1.1.2 ρ hρ
                    (fun t ht => hOPVs t (List.mem_append_left _ ht))
                    (fun ft hft => hForms ft (List.mem_append_left _ (List.mem_append_right _ hft)))
                    (by have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lk1.2.2.1]; omega)
                    (by have := Nat.le_max_left (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lk1.2.2.2.2.1; omega)
                    (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.1 hT1)
                      (fun hm' => gammaOK_mono lk1.2.1 (hΓ γ (.tail _ hm'))))
                    (fun δ hm => deltaOK_mono lk1.2.1 (hΔ δ hm))
              | false =>
                  let lk2 := lockFormTask W lk1.1.2 ψ hBoth.2 P ρ hρ hMem2
                  have hT2 : LockedTrue W.dec lk2.1.2 ρ ψ := by
                    cases hb2 : lk2.1.1 with
                    | true => have hl := lk2.2.2.2.2.2; simpa [hb2] using hl
                    | false =>
                        exfalso
                        have hF1 : ¬ RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ := by
                          have hl := lk1.2.2.2.2.2
                          simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hl
                          have h := hl _ (envMatch_witnessEnv _)
                          rwa [lk1.2.2.2.1] at h
                        have hF2 : ¬ RelSat (refOracle W.dec (witnessEnv st.queried)) ρ ψ := by
                          have hl := lk2.2.2.2.2.2
                          simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hl
                          have h := hl _ (envMatch_witnessEnv _)
                          rwa [lk2.2.2.2.1, lk1.2.2.2.1] at h
                        rcases hlDisj (witnessEnv st.queried) (envMatch_witnessEnv _) with h1 | h2
                        · exact hF1 h1
                        · exact hF2 h2
                  have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.disjL d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_two_le_loc hDtLe2
                  walkDeriv W d₂ P lk2.1.2 ρ hρ
                    (fun t ht => hOPVs t (List.mem_append_right _ ht))
                    (fun ft hft => hForms ft (List.mem_append_right _ hft))
                    (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lk2.2.2.1, lk1.2.2.1]; omega)
                    (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lk1.2.2.2.2.1; have := lk2.2.2.2.2.1; omega)
                    (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.2 hT2)
                      (fun hm' => gammaOK_mono (AdvStateForms.le_trans lk1.2.1 lk2.2.1)
                        (hΓ γ (.tail _ hm'))))
                    (fun δ hm => deltaOK_mono (AdvStateForms.le_trans lk1.2.1 lk2.2.1) (hΔ δ hm))
      | .implL (φ := φ) (ψ := ψ) d₁ d₂ =>
          match hΓ (.impl φ ψ) List.mem_cons_self with
          | .form hft hlImpl =>
              have hBoth := isFormTask_impl_inv hft
              have hMem1 : ⟨ctx, φ, P, Bool.or_eq_true _ _ |>.mp hBoth.1⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hBoth.1)))))
              have hMem2 : ⟨ctx, ψ, P, Bool.or_eq_true _ _ |>.mp hBoth.2⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hBoth.2))))
              let lk1 := lockFormTask W st φ hBoth.1 P ρ hρ hMem1
              have hDtLe1 : (dtCallsBound P d₁).eval W.m + 2 ≤
                  (dtCallsBound P (.implL d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_left
              have hDtLe2 : (dtCallsBound P d₂).eval W.m + 2 ≤
                  (dtCallsBound P (.implL d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_right
              match hb1 : lk1.1.1 with
              | false =>
                  have hF1 : LockedFalse W.dec lk1.1.2 ρ φ := by
                    have hl := lk1.2.2.2.2.2; simpa [hb1] using hl
                  have hDt1 : (dtCallsBound P d₁).eval W.m * W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.implL d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_one_le_loc (by omega)
                  walkDeriv W d₁ P lk1.1.2 ρ hρ
                    (fun t ht => hOPVs t (List.mem_append_left _ ht))
                    (fun ft hft => hForms ft (List.mem_append_left _ (List.mem_append_right _ hft)))
                    (by have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lk1.2.2.1]; omega)
                    (by have := Nat.le_max_left (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lk1.2.2.2.2.1; omega)
                    (fun γ hm => gammaOK_mono lk1.2.1 (hΓ γ (.tail _ hm)))
                    (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.1 hF1)
                      (fun hm' => deltaOK_mono lk1.2.1 (hΔ δ hm')))
              | true =>
                  let lk2 := lockFormTask W lk1.1.2 ψ hBoth.2 P ρ hρ hMem2
                  have hT2 : LockedTrue W.dec lk2.1.2 ρ ψ := by
                    cases hb2 : lk2.1.1 with
                    | true => have hl := lk2.2.2.2.2.2; simpa [hb2] using hl
                    | false =>
                        exfalso
                        have hT1 : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ := by
                          have hl := lk1.2.2.2.2.2; simp only [hb1, ↓reduceIte] at hl
                          have h := hl _ (envMatch_witnessEnv _)
                          rwa [lk1.2.2.2.1] at h
                        have hF2 : ¬ RelSat (refOracle W.dec (witnessEnv st.queried)) ρ ψ := by
                          have hl := lk2.2.2.2.2.2
                          simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hl
                          have h := hl _ (envMatch_witnessEnv _)
                          rwa [lk2.2.2.2.1, lk1.2.2.2.1] at h
                        exact hF2 (hlImpl (witnessEnv st.queried) (envMatch_witnessEnv _) hT1)
                  have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.implL d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_two_le_loc hDtLe2
                  walkDeriv W d₂ P lk2.1.2 ρ hρ
                    (fun t ht => hOPVs t (List.mem_append_right _ ht))
                    (fun ft hft => hForms ft (List.mem_append_right _ hft))
                    (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lk2.2.2.1, lk1.2.2.1]; omega)
                    (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lk1.2.2.2.2.1; have := lk2.2.2.2.2.1; omega)
                    (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hBoth.2 hT2)
                      (fun hm' => gammaOK_mono (AdvStateForms.le_trans lk1.2.1 lk2.2.1)
                        (hΓ γ (.tail _ hm'))))
                    (fun δ hm => deltaOK_mono (AdvStateForms.le_trans lk1.2.1 lk2.2.1) (hΔ δ hm))
      | .cut A hc d₁ d₂ =>
          have hSigA : IsRelSigmaKb (d + 1) A = true := hc.elim id (fun h => absurd h (by omega))
          have hAFT : IsFormTask (d + 1) A = true := isFormTask_of_sigma hSigA
          have hMemA : ⟨ctx, A, P, Bool.or_eq_true _ _ |>.mp hAFT⟩ ∈
              forms d (Nat.lt_succ_self d) :=
            hForms _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (mem_mkFormTaskOpt hAFT))))
          let lk := lockFormTask W st A hAFT P ρ hρ hMemA
          have hDtLe1 : (dtCallsBound P d₁).eval W.m + 1 ≤
              (dtCallsBound P (.cut A hc d₁ d₂)).eval W.m := by
            dsimp only [dtCallsBound]; exact dtCalls_max_left
          have hDtLe2 : (dtCallsBound P d₂).eval W.m + 1 ≤
              (dtCallsBound P (.cut A hc d₁ d₂)).eval W.m := by
            dsimp only [dtCallsBound]; exact dtCalls_max_right
          match hb : lk.1.1 with
          | false =>
              have hFA : LockedFalse W.dec lk.1.2 ρ A := by
                have hl := lk.2.2.2.2.2; simpa [hb] using hl
              have hDt1 : (dtCallsBound P d₁).eval W.m * W.Hmax + W.Hmax ≤
                  (dtCallsBound P (.cut A hc d₁ d₂)).eval W.m * W.Hmax :=
                mul_add_one_le_loc hDtLe1
              walkDeriv W d₁ P lk.1.2 ρ hρ
                (fun t ht => hOPVs t (List.mem_append_left _ ht))
                (fun ft hft => hForms ft (List.mem_append_left _ (List.mem_append_right _ hft)))
                (by have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                    dsimp only [plantedBound] at hPl; rw [lk.2.2.1]; omega)
                (by have := Nat.le_max_left (falsifyBound d₁) (falsifyBound d₂)
                    have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                    dsimp only [falsifyBound, plantedBound] at hQr
                    have := lk.2.2.2.2.1; omega)
                (fun γ hm => gammaOK_mono lk.2.1 (hΓ γ hm))
                (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hAFT hFA)
                  (fun hm' => deltaOK_mono lk.2.1 (hΔ δ hm')))
          | true =>
              have hTA : LockedTrue W.dec lk.1.2 ρ A := by
                have hl := lk.2.2.2.2.2; simpa [hb] using hl
              have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax ≤
                  (dtCallsBound P (.cut A hc d₁ d₂)).eval W.m * W.Hmax :=
                mul_add_one_le_loc hDtLe2
              walkDeriv W d₂ P lk.1.2 ρ hρ
                (fun t ht => hOPVs t (List.mem_append_right _ ht))
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                    dsimp only [plantedBound] at hPl; rw [lk.2.2.1]; omega)
                (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂)
                    have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                    dsimp only [falsifyBound, plantedBound] at hQr
                    have := lk.2.2.2.2.1; omega)
                (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hAFT hTA)
                  (fun hm' => gammaOK_mono lk.2.1 (hΓ γ hm')))
                (fun δ hm => deltaOK_mono lk.2.1 (hΔ δ hm))
      | .exBL (t := t) (φ := φ) sub =>
          have hExStep : ∀ (hφFT : IsFormTask (d + 1) φ = true)
              (hlEx : LockedTrue W.dec st ρ (.exB t φ)), False := fun hφFT hlEx => by
            let y₀ := witnessEnv st.queried
            have hSat : ∃ v ≤ evalRelTerm (refOracle W.dec y₀) ρ t,
                RelSat (refOracle W.dec y₀) (consEnv v ρ) φ :=
              hlEx y₀ (envMatch_witnessEnv _)
            let vVal := Classical.choose hSat
            have hvSpec := Classical.choose_spec hSat
            let P' := P.max ((relLenPoly t.toFunc).comp P)
            have hvBL : bitLen vVal ≤ P'.eval W.m := by
              have h1 := bitLen_mono_loc hvSpec.1
              have h2 : bitLen (evalRelTerm (refOracle W.dec y₀) ρ t) ≤
                  ((relLenPoly t.toFunc).comp P).eval W.m := by
                rw [← evalRelPV1_termToFunc]
                exact Nat.le_trans (relPV1_poly_bitLen (refOracle W.dec y₀) t.toFunc ρ)
                  (Nat.le_trans ((relLenPoly t.toFunc).eval_mono hρ) (PolyBound.le_eval_comp _ _ _))
              exact Nat.le_trans (Nat.le_trans h1 h2) (PolyBound.le_eval_max_right _ _ _)
            have hρ' : maxBitLen (consEnv vVal ρ) ≤ P'.eval W.m := by
              rw [maxBitLen_consEnv_loc]
              exact Nat.max_le.mpr ⟨hvBL, Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ _)⟩
            have hLeFT : IsFormTask (d + 1) (.le (.var 0) (t.rename Fin.succ)) = true :=
              isFormTask_of_sigma0b rfl
            have hMemLe : ⟨ctx + 1, .le (.var 0) (t.rename Fin.succ), P',
                Bool.or_eq_true _ _ |>.mp hLeFT⟩ ∈ forms d (Nat.lt_succ_self d) :=
              hForms _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (mem_mkFormTaskOpt hLeFT))))
            have hMemφ : ⟨ctx + 1, φ, P', Bool.or_eq_true _ _ |>.mp hφFT⟩ ∈
                forms d (Nat.lt_succ_self d) :=
              hForms _ (List.mem_append_left _ (List.mem_append_right _ (mem_mkFormTaskOpt hφFT)))
            let lk1 := lockFormTask W st (.le (.var 0) (t.rename Fin.succ)) hLeFT P'
              (consEnv vVal ρ) hρ' hMemLe
            have hLeT : LockedTrue W.dec lk1.1.2 (consEnv vVal ρ)
                (.le (.var 0) (t.rename Fin.succ)) := by
              cases hb1 : lk1.1.1 with
              | true => have hl := lk1.2.2.2.2.2; simpa [hb1] using hl
              | false =>
                  exfalso
                  have hF : ¬ RelSat (refOracle W.dec (witnessEnv lk1.1.2.queried))
                      (consEnv vVal ρ) (.le (.var 0) (t.rename Fin.succ)) := by
                    have hl := lk1.2.2.2.2.2
                    simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hl
                    exact hl _ (envMatch_witnessEnv _)
                  rw [lk1.2.2.2.1] at hF
                  apply hF
                  change vVal ≤ evalRelTerm (refOracle W.dec y₀) (consEnv vVal ρ) (t.rename Fin.succ)
                  rw [evalRelTerm_weaken]; exact hvSpec.1
            let lk2 := lockFormTask W lk1.1.2 φ hφFT P' (consEnv vVal ρ) hρ' hMemφ
            have hφT : LockedTrue W.dec lk2.1.2 (consEnv vVal ρ) φ := by
              cases hb2 : lk2.1.1 with
              | true => have hl := lk2.2.2.2.2.2; simpa [hb2] using hl
              | false =>
                  exfalso
                  have hF : ¬ RelSat (refOracle W.dec (witnessEnv lk2.1.2.queried))
                      (consEnv vVal ρ) φ := by
                    have hl := lk2.2.2.2.2.2
                    simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hl
                    exact hl _ (envMatch_witnessEnv _)
                  rw [lk2.2.2.2.1, lk1.2.2.2.1] at hF
                  exact hF hvSpec.2
            have hDtLe : (dtCallsBound P' sub).eval W.m + 2 ≤
                (dtCallsBound P (.exBL sub)).eval W.m := by
              dsimp only [dtCallsBound, P']
              have hA := PolyBound.le_eval_add
                (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) sub)
                (PolyBound.const 2) W.m
              rw [polyBound_const_eval] at hA; omega
            have hDt : (dtCallsBound P' sub).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                (dtCallsBound P (.exBL sub)).eval W.m * W.Hmax := by
              calc (dtCallsBound P' sub).eval W.m * W.Hmax + W.Hmax + W.Hmax
                  = ((dtCallsBound P' sub).eval W.m + 2) * W.Hmax := by ring
                _ ≤ (dtCallsBound P (.exBL sub)).eval W.m * W.Hmax :=
                    Nat.mul_le_mul_right W.Hmax hDtLe
            have hLe12 := AdvStateForms.le_trans lk1.2.1 lk2.2.1
            exact walkDeriv W sub P' lk2.1.2 (consEnv vVal ρ) hρ'
              hOPVs
              (fun ft hft => hForms ft (List.mem_append_right _ hft))
              (by dsimp only [plantedBound] at hPl; rw [lk2.2.2.1, lk1.2.2.1]; exact hPl)
              (by dsimp only [falsifyBound, plantedBound] at hQr
                  have := lk1.2.2.2.2.1; have := lk2.2.2.2.2.1
                  omega)
              (fun γ hm => (List.mem_cons.mp hm).elim
                (fun h => by subst h; exact .form hLeFT (lockedTrue_mono lk2.2.1 hLeT))
                (fun hm1 => (List.mem_cons.mp hm1).elim
                  (fun h => by subst h; exact .form hφFT hφT)
                  (fun hm2 => by
                    rcases List.mem_map.mp hm2 with ⟨γ₀, hγ₀, rfl⟩
                    exact gammaOK_rename_succ vVal (gammaOK_mono hLe12 (hΓ γ₀ (.tail _ hγ₀))))))
              (fun δ hm => by
                rcases List.mem_map.mp hm with ⟨δ₀, hδ₀, rfl⟩
                exact deltaOK_rename_succ vVal (deltaOK_mono hLe12 (hΔ δ₀ hδ₀)))
          have ⟨hφFT, hlEx⟩ := gammaOK_exB_payload (hΓ (.exB t φ) List.mem_cons_self)
          hExStep hφFT hlEx
      | .exBR (t := t) (φ := φ) u d₁ d₂ =>
          have hDtLe1 : (dtCallsBound P d₁).eval W.m + 2 ≤
              (dtCallsBound P (.exBR u d₁ d₂)).eval W.m := by
            dsimp only [dtCallsBound]; exact dtCalls_max_left
          have hDtLe2 : (dtCallsBound P d₂).eval W.m + 2 ≤
              (dtCallsBound P (.exBR u d₁ d₂)).eval W.m := by
            dsimp only [dtCallsBound]; exact dtCalls_max_right
          have hLeFT : IsFormTask (d + 1) (.le u t) = true := isFormTask_of_sigma0b rfl
          have hMemLe : ⟨ctx, .le u t, P, Bool.or_eq_true _ _ |>.mp hLeFT⟩ ∈
              forms d (Nat.lt_succ_self d) :=
            hForms _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (mem_mkFormTaskOpt hLeFT)))))
          let lkLe := lockFormTask W st (.le u t) hLeFT P ρ hρ hMemLe
          match hbLe : lkLe.1.1 with
          | false =>
              have hLeF : LockedFalse W.dec lkLe.1.2 ρ (.le u t) := by
                have hl := lkLe.2.2.2.2.2; simpa [hbLe] using hl
              have hDt1 : (dtCallsBound P d₁).eval W.m * W.Hmax + W.Hmax ≤
                  (dtCallsBound P (.exBR u d₁ d₂)).eval W.m * W.Hmax :=
                mul_add_one_le_loc (by omega)
              walkDeriv W d₁ P lkLe.1.2 ρ hρ
                (fun t' ht => hOPVs t' (.tail _ (List.mem_append_left _ ht)))
                (fun ft hft => hForms ft (List.mem_append_left _ (List.mem_append_right _ hft)))
                (by have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                    dsimp only [plantedBound] at hPl; rw [lkLe.2.2.1]; omega)
                (by have := Nat.le_max_left (falsifyBound d₁) (falsifyBound d₂ + 1)
                    have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                    dsimp only [falsifyBound, plantedBound] at hQr
                    have := lkLe.2.2.2.2.1; omega)
                (fun γ hm => gammaOK_mono lkLe.2.1 (hΓ γ hm))
                (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hLeFT hLeF)
                  (fun hm' => deltaOK_mono lkLe.2.1 (hΔ δ (.tail _ hm'))))
          | true =>
              have hLeT : LockedTrue W.dec lkLe.1.2 ρ (.le u t) := by
                have hl := lkLe.2.2.2.2.2; simpa [hbLe] using hl
              match deltaOK_exB_cases (hΔ (.exB t φ) List.mem_cons_self) with
              | .inl ⟨x, hφEq, hx⟩ =>
                  have hMemU : mkOPVTask (d + 1) u P ∈ topOPVs :=
                    hOPVs _ List.mem_cons_self
                  let lkU := lockTermVal W lkLe.1.2 u P ρ hρ hMemU
                  have hUnPl : lkU.1.2.planted.length < W.m + 1 := by
                    have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                    dsimp only [plantedBound] at hPl
                    rw [lkU.2.2.1, lkLe.2.2.1]
                    omega
                  let rWit := pickUnplantedRow lkU.1.2 hUnPl
                  let res := conseqAll_falsify_of_unplanted W lkU.1.2 ρ x hx u lkU.1.1
                    lkU.2.2.2.2.2.1 rWit.1 rWit.2
                  have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.exBR u d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_two_le_loc hDtLe2
                  have hAllLe := AdvStateForms.le_trans lkLe.2.1
                    (AdvStateForms.le_trans lkU.2.1 res.2.1)
                  walkDeriv W d₂ P res.1 ρ hρ
                    (fun t' ht => hOPVs t' (.tail _ (List.mem_append_right _ ht)))
                    (fun ft hft => hForms ft (List.mem_append_right _ hft))
                    (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl
                        rw [res.2.2.1, lkU.2.2.1, lkLe.2.2.1]; omega)
                    (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂ + 1)
                        have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lkLe.2.2.2.2.1; have := lkU.2.2.2.2.1; have := res.2.2.2.1
                        omega)
                    (fun γ hm => gammaOK_mono hAllLe (hΓ γ hm))
                    (fun δ hm => (List.mem_cons.mp hm).elim
                      (fun h => by subst h; rw [hφEq]; exact res.2.2.2.2)
                      (fun hm' => deltaOK_mono hAllLe (hΔ δ (.tail _ hm'))))
              | .inr ⟨hft, hlEx⟩ =>
                  have hSubFT : IsFormTask (d + 1) (φ.subst (relSubstOne u)) = true := by
                    rw [isFormTask_subst]; exact isFormTask_exB_inv hft
                  have hMemSub : ⟨ctx, φ.subst (relSubstOne u), P, Bool.or_eq_true _ _ |>.mp hSubFT⟩ ∈
                      forms d (Nat.lt_succ_self d) :=
                    hForms _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_right _ (mem_mkFormTaskOpt hSubFT))))
                  let lkSub := lockFormTask W lkLe.1.2 (φ.subst (relSubstOne u)) hSubFT P ρ hρ hMemSub
                  have hSubF : LockedFalse W.dec lkSub.1.2 ρ (φ.subst (relSubstOne u)) := by
                    cases hbS : lkSub.1.1 with
                    | false => have hl := lkSub.2.2.2.2.2; simpa [hbS] using hl
                    | true =>
                        exfalso
                        let y₀ := witnessEnv lkSub.1.2.queried
                        have hLeSat : RelSat (refOracle W.dec y₀) ρ (.le u t) :=
                          hLeT y₀ (envMatch_of_advLe lkSub.2.1 (envMatch_witnessEnv _))
                        have hPhiSat : RelSat (refOracle W.dec y₀) ρ (φ.subst (relSubstOne u)) := by
                          have hl := lkSub.2.2.2.2.2; simp only [hbS, ↓reduceIte] at hl
                          exact hl y₀ (envMatch_witnessEnv _)
                        rw [relSat_substOne] at hPhiSat
                        have hExSat : RelSat (refOracle W.dec y₀) ρ (.exB t φ) :=
                          ⟨evalRelTerm (refOracle W.dec y₀) ρ u, hLeSat, hPhiSat⟩
                        have hy₀ : y₀ = witnessEnv st.queried := by
                          dsimp only [y₀]; rw [lkSub.2.2.2.1, lkLe.2.2.2.1]
                        rw [hy₀] at hExSat
                        exact hlEx (witnessEnv st.queried) (envMatch_witnessEnv _) hExSat
                  have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.exBR u d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_two_le_loc hDtLe2
                  have hAllLe := AdvStateForms.le_trans lkLe.2.1 lkSub.2.1
                  walkDeriv W d₂ P lkSub.1.2 ρ hρ
                    (fun t' ht => hOPVs t' (.tail _ (List.mem_append_right _ ht)))
                    (fun ft hft => hForms ft (List.mem_append_right _ hft))
                    (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lkSub.2.2.1, lkLe.2.2.1]; omega)
                    (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂ + 1)
                        have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lkLe.2.2.2.2.1; have := lkSub.2.2.2.2.1; omega)
                    (fun γ hm => gammaOK_mono hAllLe (hΓ γ hm))
                    (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hSubFT hSubF)
                      (fun hm' => deltaOK_mono hAllLe (hΔ δ (.tail _ hm'))))
      | .allBL (t := t) (φ := φ) u d₁ d₂ =>
          match hΓ (.allB t φ) List.mem_cons_self with
          | .form hft hlAll =>
              have hLeFT : IsFormTask (d + 1) (.le u t) = true := isFormTask_of_sigma0b rfl
              have hSubFT : IsFormTask (d + 1) (φ.subst (relSubstOne u)) = true := by
                rw [isFormTask_subst]; exact isFormTask_allB_inv hft
              have hMemLe : ⟨ctx, .le u t, P, Bool.or_eq_true _ _ |>.mp hLeFT⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hLeFT)))))
              have hMemSub : ⟨ctx, φ.subst (relSubstOne u), P, Bool.or_eq_true _ _ |>.mp hSubFT⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hSubFT))))
              have hDtLe1 : (dtCallsBound P d₁).eval W.m + 2 ≤
                  (dtCallsBound P (.allBL u d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_left
              have hDtLe2 : (dtCallsBound P d₂).eval W.m + 2 ≤
                  (dtCallsBound P (.allBL u d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_right
              let lkLe := lockFormTask W st (.le u t) hLeFT P ρ hρ hMemLe
              match hbLe : lkLe.1.1 with
              | false =>
                  have hLeF : LockedFalse W.dec lkLe.1.2 ρ (.le u t) := by
                    have hl := lkLe.2.2.2.2.2; simpa [hbLe] using hl
                  have hDt1 : (dtCallsBound P d₁).eval W.m * W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.allBL u d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_one_le_loc (by omega)
                  walkDeriv W d₁ P lkLe.1.2 ρ hρ
                    (fun t' ht => hOPVs t' (List.mem_append_left _ ht))
                    (fun ft hft => hForms ft (List.mem_append_left _ (List.mem_append_right _ hft)))
                    (by have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lkLe.2.2.1]; omega)
                    (by have := Nat.le_max_left (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lkLe.2.2.2.2.1; omega)
                    (fun γ hm => gammaOK_mono lkLe.2.1 (hΓ γ (.tail _ hm)))
                    (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hLeFT hLeF)
                      (fun hm' => deltaOK_mono lkLe.2.1 (hΔ δ hm')))
              | true =>
                  let lkSub := lockFormTask W lkLe.1.2 (φ.subst (relSubstOne u)) hSubFT P ρ hρ hMemSub
                  have hSubT : LockedTrue W.dec lkSub.1.2 ρ (φ.subst (relSubstOne u)) := by
                    cases hbS : lkSub.1.1 with
                    | true => have hl := lkSub.2.2.2.2.2; simpa [hbS] using hl
                    | false =>
                        exfalso
                        let y₀ := witnessEnv lkSub.1.2.queried
                        have hLeSat : RelSat (refOracle W.dec y₀) ρ (.le u t) := by
                          have hl := lkLe.2.2.2.2.2; simp only [hbLe, ↓reduceIte] at hl
                          exact hl y₀ (envMatch_of_advLe lkSub.2.1 (envMatch_witnessEnv _))
                        have hy₀ : y₀ = witnessEnv st.queried := by
                          dsimp only [y₀]; rw [lkSub.2.2.2.1, lkLe.2.2.2.1]
                        have hAllSat : RelSat (refOracle W.dec y₀) ρ (.allB t φ) := by
                          rw [hy₀]; exact hlAll _ (envMatch_witnessEnv _)
                        have hSatU := hAllSat (evalRelTerm (refOracle W.dec y₀) ρ u) hLeSat
                        rw [← relSat_substOne] at hSatU
                        have hl := lkSub.2.2.2.2.2
                        simp only [hbS, Bool.false_eq_true, ↓reduceIte] at hl
                        exact hl y₀ (envMatch_witnessEnv _) hSatU
                  have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.allBL u d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_two_le_loc hDtLe2
                  have hAllLe := AdvStateForms.le_trans lkLe.2.1 lkSub.2.1
                  walkDeriv W d₂ P lkSub.1.2 ρ hρ
                    (fun t' ht => hOPVs t' (List.mem_append_right _ ht))
                    (fun ft hft => hForms ft (List.mem_append_right _ hft))
                    (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lkSub.2.2.1, lkLe.2.2.1]; omega)
                    (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lkLe.2.2.2.2.1; have := lkSub.2.2.2.2.1; omega)
                    (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hSubFT hSubT)
                      (fun hm' => gammaOK_mono hAllLe (hΓ γ (.tail _ hm'))))
                    (fun δ hm => deltaOK_mono hAllLe (hΔ δ hm))
      | .allBR (t := t) (φ := φ) sub =>
          match hΔ (.allB t φ) List.mem_cons_self with
          | .form hft hlAll =>
              have hφFT : IsFormTask (d + 1) φ = true := isFormTask_allB_inv hft
              let y₀ := witnessEnv st.queried
              have hNotSat : ¬ RelSat (refOracle W.dec y₀) ρ (.allB t φ) :=
                hlAll y₀ (envMatch_witnessEnv _)
              have hExFail : ∃ v ≤ evalRelTerm (refOracle W.dec y₀) ρ t,
                  ¬ RelSat (refOracle W.dec y₀) (consEnv v ρ) φ := by
                by_contra hAll
                apply hNotSat
                intro v hv
                by_contra hvF
                exact hAll ⟨v, hv, hvF⟩
              let vVal := Classical.choose hExFail
              have hvSpec := Classical.choose_spec hExFail
              let P' := P.max ((relLenPoly t.toFunc).comp P)
              have hvBL : bitLen vVal ≤ P'.eval W.m := by
                have h1 := bitLen_mono_loc hvSpec.1
                have h2 : bitLen (evalRelTerm (refOracle W.dec y₀) ρ t) ≤
                    ((relLenPoly t.toFunc).comp P).eval W.m := by
                  rw [← evalRelPV1_termToFunc]
                  exact Nat.le_trans (relPV1_poly_bitLen (refOracle W.dec y₀) t.toFunc ρ)
                    (Nat.le_trans ((relLenPoly t.toFunc).eval_mono hρ) (PolyBound.le_eval_comp _ _ _))
                exact Nat.le_trans (Nat.le_trans h1 h2) (PolyBound.le_eval_max_right _ _ _)
              have hρ' : maxBitLen (consEnv vVal ρ) ≤ P'.eval W.m := by
                rw [maxBitLen_consEnv_loc]
                exact Nat.max_le.mpr ⟨hvBL, Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ _)⟩
              have hLeFT : IsFormTask (d + 1) (.le (.var 0) (t.rename Fin.succ)) = true :=
                isFormTask_of_sigma0b rfl
              have hMemLe : ⟨ctx + 1, .le (.var 0) (t.rename Fin.succ), P',
                  Bool.or_eq_true _ _ |>.mp hLeFT⟩ ∈ forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hLeFT))))
              have hMemφ : ⟨ctx + 1, φ, P', Bool.or_eq_true _ _ |>.mp hφFT⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_right _ (mem_mkFormTaskOpt hφFT)))
              let lk1 := lockFormTask W st (.le (.var 0) (t.rename Fin.succ)) hLeFT P'
                (consEnv vVal ρ) hρ' hMemLe
              have hLeT : LockedTrue W.dec lk1.1.2 (consEnv vVal ρ)
                  (.le (.var 0) (t.rename Fin.succ)) := by
                cases hb1 : lk1.1.1 with
                | true => have hl := lk1.2.2.2.2.2; simpa [hb1] using hl
                | false =>
                    exfalso
                    have hF : ¬ RelSat (refOracle W.dec (witnessEnv lk1.1.2.queried))
                        (consEnv vVal ρ) (.le (.var 0) (t.rename Fin.succ)) := by
                      have hl := lk1.2.2.2.2.2; simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hl
                      exact hl _ (envMatch_witnessEnv _)
                    rw [lk1.2.2.2.1] at hF
                    apply hF
                    change vVal ≤ evalRelTerm (refOracle W.dec y₀) (consEnv vVal ρ) (t.rename Fin.succ)
                    rw [evalRelTerm_weaken]; exact hvSpec.1
              let lk2 := lockFormTask W lk1.1.2 φ hφFT P' (consEnv vVal ρ) hρ' hMemφ
              have hφF : LockedFalse W.dec lk2.1.2 (consEnv vVal ρ) φ := by
                cases hb2 : lk2.1.1 with
                | false => have hl := lk2.2.2.2.2.2; simpa [hb2] using hl
                | true =>
                    exfalso
                    have hT : RelSat (refOracle W.dec (witnessEnv lk2.1.2.queried))
                        (consEnv vVal ρ) φ := by
                      have hl := lk2.2.2.2.2.2; simp only [hb2, ↓reduceIte] at hl
                      exact hl _ (envMatch_witnessEnv _)
                    rw [lk2.2.2.2.1, lk1.2.2.2.1] at hT
                    exact hvSpec.2 hT
              have hDtLe : (dtCallsBound P' sub).eval W.m + 2 ≤
                  (dtCallsBound P (.allBR sub)).eval W.m := by
                dsimp only [dtCallsBound, P']
                have hA := PolyBound.le_eval_add
                  (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) sub)
                  (PolyBound.const 2) W.m
                rw [polyBound_const_eval] at hA; omega
              have hDt : (dtCallsBound P' sub).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                  (dtCallsBound P (.allBR sub)).eval W.m * W.Hmax := by
                calc (dtCallsBound P' sub).eval W.m * W.Hmax + W.Hmax + W.Hmax
                    = ((dtCallsBound P' sub).eval W.m + 2) * W.Hmax := by ring
                  _ ≤ (dtCallsBound P (.allBR sub)).eval W.m * W.Hmax :=
                      Nat.mul_le_mul_right W.Hmax hDtLe
              have hAllLe := AdvStateForms.le_trans lk1.2.1 lk2.2.1
              walkDeriv W sub P' lk2.1.2 (consEnv vVal ρ) hρ'
                hOPVs
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by dsimp only [plantedBound] at hPl; rw [lk2.2.2.1, lk1.2.2.1]; exact hPl)
                (by dsimp only [falsifyBound, plantedBound] at hQr
                    have := lk1.2.2.2.2.1; have := lk2.2.2.2.2.1
                    omega)
                (fun γ hm => (List.mem_cons.mp hm).elim
                  (fun h => by subst h; exact .form hLeFT (lockedTrue_mono lk2.2.1 hLeT))
                  (fun hm' => by
                    rcases List.mem_map.mp hm' with ⟨γ₀, hγ₀, rfl⟩
                    exact gammaOK_rename_succ vVal (gammaOK_mono hAllLe (hΓ γ₀ hγ₀))))
                (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hφFT hφF)
                  (fun hm' => by
                    rcases List.mem_map.mp hm' with ⟨δ₀, hδ₀, rfl⟩
                    exact deltaOK_rename_succ vVal (deltaOK_mono hAllLe (hΔ δ₀ (.tail _ hδ₀)))))
      | .exSharpL (t := t) (φ := φ) sub =>
          match hΓ (.exSharp t φ) List.mem_cons_self with
          | .form hft hlEx =>
              have hφFT : IsFormTask (d + 1) φ = true := isFormTask_exSharp_inv hft
              let y₀ := witnessEnv st.queried
              have hSat : ∃ v ≤ bitLen (evalRelTerm (refOracle W.dec y₀) ρ t),
                  RelSat (refOracle W.dec y₀) (consEnv v ρ) φ :=
                hlEx y₀ (envMatch_witnessEnv _)
              let vVal := Classical.choose hSat
              have hvSpec := Classical.choose_spec hSat
              let P' := P.max ((relLenPoly t.toFunc).comp P)
              have hvBL : bitLen vVal ≤ P'.eval W.m := by
                have h1 := Nat.le_trans (bitLen_mono_loc hvSpec.1) (bitLen_le_self_loc _)
                have h2 : bitLen (evalRelTerm (refOracle W.dec y₀) ρ t) ≤
                    ((relLenPoly t.toFunc).comp P).eval W.m := by
                  rw [← evalRelPV1_termToFunc]
                  exact Nat.le_trans (relPV1_poly_bitLen (refOracle W.dec y₀) t.toFunc ρ)
                    (Nat.le_trans ((relLenPoly t.toFunc).eval_mono hρ) (PolyBound.le_eval_comp _ _ _))
                exact Nat.le_trans (Nat.le_trans h1 h2) (PolyBound.le_eval_max_right _ _ _)
              have hρ' : maxBitLen (consEnv vVal ρ) ≤ P'.eval W.m := by
                rw [maxBitLen_consEnv_loc]
                exact Nat.max_le.mpr ⟨hvBL, Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ _)⟩
              have hLeFT : IsFormTask (d + 1)
                  (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) = true :=
                isFormTask_of_sigma0b rfl
              have hMemLe : ⟨ctx + 1, .le (.var 0) (relBitLenTerm (t.rename Fin.succ)), P',
                  Bool.or_eq_true _ _ |>.mp hLeFT⟩ ∈ forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hLeFT))))
              have hMemφ : ⟨ctx + 1, φ, P', Bool.or_eq_true _ _ |>.mp hφFT⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_right _ (mem_mkFormTaskOpt hφFT)))
              let lk1 := lockFormTask W st (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)))
                hLeFT P' (consEnv vVal ρ) hρ' hMemLe
              have hLeT : LockedTrue W.dec lk1.1.2 (consEnv vVal ρ)
                  (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) := by
                cases hb1 : lk1.1.1 with
                | true => have hl := lk1.2.2.2.2.2; simpa [hb1] using hl
                | false =>
                    exfalso
                    have hF : ¬ RelSat (refOracle W.dec (witnessEnv lk1.1.2.queried))
                        (consEnv vVal ρ) (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) := by
                      have hl := lk1.2.2.2.2.2; simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hl
                      exact hl _ (envMatch_witnessEnv _)
                    rw [lk1.2.2.2.1] at hF
                    apply hF
                    change vVal ≤ evalRelTerm (refOracle W.dec y₀) (consEnv vVal ρ)
                      (relBitLenTerm (t.rename Fin.succ))
                    rw [evalRelTerm_bitLen, evalRelTerm_weaken]; exact hvSpec.1
              let lk2 := lockFormTask W lk1.1.2 φ hφFT P' (consEnv vVal ρ) hρ' hMemφ
              have hφT : LockedTrue W.dec lk2.1.2 (consEnv vVal ρ) φ := by
                cases hb2 : lk2.1.1 with
                | true => have hl := lk2.2.2.2.2.2; simpa [hb2] using hl
                | false =>
                    exfalso
                    have hF : ¬ RelSat (refOracle W.dec (witnessEnv lk2.1.2.queried))
                        (consEnv vVal ρ) φ := by
                      have hl := lk2.2.2.2.2.2; simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hl
                      exact hl _ (envMatch_witnessEnv _)
                    rw [lk2.2.2.2.1, lk1.2.2.2.1] at hF
                    exact hF hvSpec.2
              have hDtLe : (dtCallsBound P' sub).eval W.m + 2 ≤
                  (dtCallsBound P (.exSharpL sub)).eval W.m := by
                dsimp only [dtCallsBound, P']
                have hA := PolyBound.le_eval_add
                  (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) sub)
                  (PolyBound.const 2) W.m
                rw [polyBound_const_eval] at hA; omega
              have hDt : (dtCallsBound P' sub).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                  (dtCallsBound P (.exSharpL sub)).eval W.m * W.Hmax := by
                calc (dtCallsBound P' sub).eval W.m * W.Hmax + W.Hmax + W.Hmax
                    = ((dtCallsBound P' sub).eval W.m + 2) * W.Hmax := by ring
                  _ ≤ (dtCallsBound P (.exSharpL sub)).eval W.m * W.Hmax :=
                      Nat.mul_le_mul_right W.Hmax hDtLe
              have hAllLe := AdvStateForms.le_trans lk1.2.1 lk2.2.1
              walkDeriv W sub P' lk2.1.2 (consEnv vVal ρ) hρ'
                hOPVs
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by dsimp only [plantedBound] at hPl; rw [lk2.2.2.1, lk1.2.2.1]; exact hPl)
                (by dsimp only [falsifyBound, plantedBound] at hQr
                    have := lk1.2.2.2.2.1; have := lk2.2.2.2.2.1
                    omega)
                (fun γ hm => (List.mem_cons.mp hm).elim
                  (fun h => by subst h; exact .form hLeFT (lockedTrue_mono lk2.2.1 hLeT))
                  (fun hm1 => (List.mem_cons.mp hm1).elim
                    (fun h => by subst h; exact .form hφFT hφT)
                    (fun hm2 => by
                      rcases List.mem_map.mp hm2 with ⟨γ₀, hγ₀, rfl⟩
                      exact gammaOK_rename_succ vVal (gammaOK_mono hAllLe (hΓ γ₀ (.tail _ hγ₀))))))
                (fun δ hm => by
                  rcases List.mem_map.mp hm with ⟨δ₀, hδ₀, rfl⟩
                  exact deltaOK_rename_succ vVal (deltaOK_mono hAllLe (hΔ δ₀ hδ₀)))
      | .exSharpR (t := t) (φ := φ) u d₁ d₂ =>
          match hΔ (.exSharp t φ) List.mem_cons_self with
          | .form hft hlEx =>
              have hLeFT : IsFormTask (d + 1) (.le u (relBitLenTerm t)) = true :=
                isFormTask_of_sigma0b rfl
              have hSubFT : IsFormTask (d + 1) (φ.subst (relSubstOne u)) = true := by
                rw [isFormTask_subst]; exact isFormTask_exSharp_inv hft
              have hMemLe : ⟨ctx, .le u (relBitLenTerm t), P, Bool.or_eq_true _ _ |>.mp hLeFT⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hLeFT)))))
              have hMemSub : ⟨ctx, φ.subst (relSubstOne u), P, Bool.or_eq_true _ _ |>.mp hSubFT⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hSubFT))))
              have hDtLe1 : (dtCallsBound P d₁).eval W.m + 2 ≤
                  (dtCallsBound P (.exSharpR u d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_left
              have hDtLe2 : (dtCallsBound P d₂).eval W.m + 2 ≤
                  (dtCallsBound P (.exSharpR u d₁ d₂)).eval W.m := by
                dsimp only [dtCallsBound]; exact dtCalls_max_right
              let lkLe := lockFormTask W st (.le u (relBitLenTerm t)) hLeFT P ρ hρ hMemLe
              match hbLe : lkLe.1.1 with
              | false =>
                  have hLeF : LockedFalse W.dec lkLe.1.2 ρ (.le u (relBitLenTerm t)) := by
                    have hl := lkLe.2.2.2.2.2; simpa [hbLe] using hl
                  have hDt1 : (dtCallsBound P d₁).eval W.m * W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.exSharpR u d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_one_le_loc (by omega)
                  walkDeriv W d₁ P lkLe.1.2 ρ hρ
                    (fun t' ht => hOPVs t' (List.mem_append_left _ ht))
                    (fun ft hft => hForms ft (List.mem_append_left _ (List.mem_append_right _ hft)))
                    (by have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lkLe.2.2.1]; omega)
                    (by have := Nat.le_max_left (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lkLe.2.2.2.2.1; omega)
                    (fun γ hm => gammaOK_mono lkLe.2.1 (hΓ γ hm))
                    (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hLeFT hLeF)
                      (fun hm' => deltaOK_mono lkLe.2.1 (hΔ δ (.tail _ hm'))))
              | true =>
                  let lkSub := lockFormTask W lkLe.1.2 (φ.subst (relSubstOne u)) hSubFT P ρ hρ hMemSub
                  have hSubF : LockedFalse W.dec lkSub.1.2 ρ (φ.subst (relSubstOne u)) := by
                    cases hbS : lkSub.1.1 with
                    | false => have hl := lkSub.2.2.2.2.2; simpa [hbS] using hl
                    | true =>
                        exfalso
                        let y₀ := witnessEnv lkSub.1.2.queried
                        have hLeSat : RelSat (refOracle W.dec y₀) ρ (.le u (relBitLenTerm t)) := by
                          have hl := lkLe.2.2.2.2.2; simp only [hbLe, ↓reduceIte] at hl
                          exact hl y₀ (envMatch_of_advLe lkSub.2.1 (envMatch_witnessEnv _))
                        have hPhiSat : RelSat (refOracle W.dec y₀) ρ (φ.subst (relSubstOne u)) := by
                          have hl := lkSub.2.2.2.2.2; simp only [hbS, ↓reduceIte] at hl
                          exact hl y₀ (envMatch_witnessEnv _)
                        rw [relSat_substOne] at hPhiSat
                        have hLe' : evalRelTerm (refOracle W.dec y₀) ρ u ≤
                            bitLen (evalRelTerm (refOracle W.dec y₀) ρ t) := by
                          simpa [RelSat, evalRelTerm_bitLen] using hLeSat
                        have hExSat : RelSat (refOracle W.dec y₀) ρ (.exSharp t φ) :=
                          ⟨evalRelTerm (refOracle W.dec y₀) ρ u, hLe', hPhiSat⟩
                        have hy₀ : y₀ = witnessEnv st.queried := by
                          dsimp only [y₀]; rw [lkSub.2.2.2.1, lkLe.2.2.2.1]
                        rw [hy₀] at hExSat
                        exact hlEx (witnessEnv st.queried) (envMatch_witnessEnv _) hExSat
                  have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.exSharpR u d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_two_le_loc hDtLe2
                  have hAllLe := AdvStateForms.le_trans lkLe.2.1 lkSub.2.1
                  walkDeriv W d₂ P lkSub.1.2 ρ hρ
                    (fun t' ht => hOPVs t' (List.mem_append_right _ ht))
                    (fun ft hft => hForms ft (List.mem_append_right _ hft))
                    (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [plantedBound] at hPl; rw [lkSub.2.2.1, lkLe.2.2.1]; omega)
                    (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lkLe.2.2.2.2.1; have := lkSub.2.2.2.2.1; omega)
                    (fun γ hm => gammaOK_mono hAllLe (hΓ γ hm))
                    (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hSubFT hSubF)
                      (fun hm' => deltaOK_mono hAllLe (hΔ δ (.tail _ hm'))))
      | .allSharpL (t := t) (φ := φ) u d₁ d₂ =>
          have hDtLe1 : (dtCallsBound P d₁).eval W.m + 2 ≤
              (dtCallsBound P (.allSharpL u d₁ d₂)).eval W.m := by
            dsimp only [dtCallsBound]; exact dtCalls_max_left
          have hDtLe2 : (dtCallsBound P d₂).eval W.m + 2 ≤
              (dtCallsBound P (.allSharpL u d₁ d₂)).eval W.m := by
            dsimp only [dtCallsBound]; exact dtCalls_max_right
          have hLeFT : IsFormTask (d + 1) (.le u (relBitLenTerm t)) = true :=
            isFormTask_of_sigma0b rfl
          have hMemLe : ⟨ctx, .le u (relBitLenTerm t), P, Bool.or_eq_true _ _ |>.mp hLeFT⟩ ∈
              forms d (Nat.lt_succ_self d) :=
            hForms _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (mem_mkFormTaskOpt hLeFT)))))
          let lkLe := lockFormTask W st (.le u (relBitLenTerm t)) hLeFT P ρ hρ hMemLe
          match hbLe : lkLe.1.1 with
          | false =>
              have hLeF : LockedFalse W.dec lkLe.1.2 ρ (.le u (relBitLenTerm t)) := by
                have hl := lkLe.2.2.2.2.2; simpa [hbLe] using hl
              have hDt1 : (dtCallsBound P d₁).eval W.m * W.Hmax + W.Hmax ≤
                  (dtCallsBound P (.allSharpL u d₁ d₂)).eval W.m * W.Hmax :=
                mul_add_one_le_loc (by omega)
              walkDeriv W d₁ P lkLe.1.2 ρ hρ
                (fun t' ht => hOPVs t' (.tail _ (List.mem_append_left _ ht)))
                (fun ft hft => hForms ft (List.mem_append_left _ (List.mem_append_right _ hft)))
                (by have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂ + 1)
                    dsimp only [plantedBound] at hPl; rw [lkLe.2.2.1]; omega)
                (by have := Nat.le_max_left (falsifyBound d₁) (falsifyBound d₂)
                    have := Nat.le_max_left (plantedBound d₁) (plantedBound d₂ + 1)
                    dsimp only [falsifyBound, plantedBound] at hQr
                    have := lkLe.2.2.2.2.1; omega)
                (fun γ hm => gammaOK_mono lkLe.2.1 (hΓ γ (.tail _ hm)))
                (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hLeFT hLeF)
                  (fun hm' => deltaOK_mono lkLe.2.1 (hΔ δ hm')))
          | true =>
              have hLeT : LockedTrue W.dec lkLe.1.2 ρ (.le u (relBitLenTerm t)) := by
                have hl := lkLe.2.2.2.2.2; simpa [hbLe] using hl
              match gammaOK_allSharp_cases (hΓ (.allSharp t φ) List.mem_cons_self) with
              | .inl ⟨x, htEq, hφEq, hx⟩ =>
                  have hMemU : mkOPVTask (d + 1) u P ∈ topOPVs :=
                    hOPVs _ List.mem_cons_self
                  let lkU := lockTermVal W lkLe.1.2 u P ρ hρ hMemU
                  have hrLt : lkU.1.1 < W.m + 1 := by
                    let y₀ := witnessEnv lkU.1.2.queried
                    have hLeSat : evalRelTerm (refOracle W.dec y₀) ρ u ≤
                        bitLen (evalRelTerm (refOracle W.dec y₀) ρ t) := by
                      have h := hLeT y₀ (envMatch_of_advLe lkU.2.1 (envMatch_witnessEnv _))
                      simpa [RelSat, evalRelTerm_bitLen] using h
                    have huEq : evalRelTerm (refOracle W.dec y₀) ρ u = lkU.1.1 :=
                      lkU.2.2.2.2.2.1 y₀ (envMatch_witnessEnv _)
                    have htEval : evalRelTerm (refOracle W.dec y₀) ρ t = ρ x := by
                      rw [htEq]; rfl
                    rw [huEq, htEval, hx, bitLen_pow2_sub_one_loc W.m] at hLeSat
                    omega
                  have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.allSharpL u d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_two_le_loc hDtLe2
                  have hQCap : lkU.1.2.queried.length < W.B := by
                    have := lkLe.2.2.2.2.1; have := lkU.2.2.2.2.1; omega
                  let pl := plantRow W.hBpos lkU.1.2 ⟨lkU.1.1, hrLt⟩ hQCap
                  have hAllLe := AdvStateForms.le_trans lkLe.2.1
                    (AdvStateForms.le_trans lkU.2.1 pl.2.1)
                  have hAntRow : GammaOK (d := d) W.dec pl.1.2 ρ (φ.subst (relSubstOne u)) := by
                    rw [hφEq]
                    exact antRow_lockedTrue_of_planted W pl.1.2 ρ x hx u lkU.1.1 hrLt pl.1.1
                      (fun y hy => lkU.2.2.2.2.2.1 y (envMatch_of_advLe pl.2.1 hy)) pl.2.2.1
                  walkDeriv W d₂ P pl.1.2 ρ hρ
                    (fun t' ht => hOPVs t' (.tail _ (List.mem_append_right _ ht)))
                    (fun ft hft => hForms ft (List.mem_append_right _ hft))
                    (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂ + 1)
                        have hPlLen : pl.1.2.planted.length ≤ lkU.1.2.planted.length + 1 :=
                          pl.2.2.2.1
                        have hP2 : lkU.1.2.planted.length = lkLe.1.2.planted.length :=
                          congrArg List.length lkU.2.2.1
                        have hP3 : lkLe.1.2.planted.length = st.planted.length :=
                          congrArg List.length lkLe.2.2.1
                        dsimp only [plantedBound] at hPl; omega)
                    (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂ + 1)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lkLe.2.2.2.2.1; have := lkU.2.2.2.2.1; have := pl.2.2.2.2
                        omega)
                    (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact hAntRow)
                      (fun hm' => gammaOK_mono hAllLe (hΓ γ (.tail _ hm'))))
                    (fun δ hm => deltaOK_mono hAllLe (hΔ δ hm))
              | .inr ⟨hft, hlAll⟩ =>
                  have hSubFT : IsFormTask (d + 1) (φ.subst (relSubstOne u)) = true := by
                    rw [isFormTask_subst]; exact isFormTask_allSharp_inv hft
                  have hMemSub : ⟨ctx, φ.subst (relSubstOne u), P, Bool.or_eq_true _ _ |>.mp hSubFT⟩ ∈
                      forms d (Nat.lt_succ_self d) :=
                    hForms _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_right _ (mem_mkFormTaskOpt hSubFT))))
                  let lkSub := lockFormTask W lkLe.1.2 (φ.subst (relSubstOne u)) hSubFT P ρ hρ hMemSub
                  have hSubT : LockedTrue W.dec lkSub.1.2 ρ (φ.subst (relSubstOne u)) := by
                    cases hbS : lkSub.1.1 with
                    | true => have hl := lkSub.2.2.2.2.2; simpa [hbS] using hl
                    | false =>
                        exfalso
                        let y₀ := witnessEnv lkSub.1.2.queried
                        have hLeSat : RelSat (refOracle W.dec y₀) ρ (.le u (relBitLenTerm t)) :=
                          hLeT y₀ (envMatch_of_advLe lkSub.2.1 (envMatch_witnessEnv _))
                        have hy₀ : y₀ = witnessEnv st.queried := by
                          dsimp only [y₀]; rw [lkSub.2.2.2.1, lkLe.2.2.2.1]
                        have hAllSat : RelSat (refOracle W.dec y₀) ρ (.allSharp t φ) := by
                          rw [hy₀]; exact hlAll _ (envMatch_witnessEnv _)
                        have hLe' : evalRelTerm (refOracle W.dec y₀) ρ u ≤
                            bitLen (evalRelTerm (refOracle W.dec y₀) ρ t) := by
                          simpa [RelSat, evalRelTerm_bitLen] using hLeSat
                        have hSatU := hAllSat (evalRelTerm (refOracle W.dec y₀) ρ u) hLe'
                        rw [← relSat_substOne] at hSatU
                        have hl := lkSub.2.2.2.2.2; simp only [hbS, Bool.false_eq_true, ↓reduceIte] at hl
                        exact hl y₀ (envMatch_witnessEnv _) hSatU
                  have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                      (dtCallsBound P (.allSharpL u d₁ d₂)).eval W.m * W.Hmax :=
                    mul_add_two_le_loc hDtLe2
                  have hAllLe := AdvStateForms.le_trans lkLe.2.1 lkSub.2.1
                  walkDeriv W d₂ P lkSub.1.2 ρ hρ
                    (fun t' ht => hOPVs t' (.tail _ (List.mem_append_right _ ht)))
                    (fun ft hft => hForms ft (List.mem_append_right _ hft))
                    (by have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂ + 1)
                        dsimp only [plantedBound] at hPl; rw [lkSub.2.2.1, lkLe.2.2.1]; omega)
                    (by have := Nat.le_max_right (falsifyBound d₁) (falsifyBound d₂)
                        have := Nat.le_max_right (plantedBound d₁) (plantedBound d₂ + 1)
                        dsimp only [falsifyBound, plantedBound] at hQr
                        have := lkLe.2.2.2.2.1; have := lkSub.2.2.2.2.1; omega)
                    (fun γ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hSubFT hSubT)
                      (fun hm' => gammaOK_mono hAllLe (hΓ γ (.tail _ hm'))))
                    (fun δ hm => deltaOK_mono hAllLe (hΔ δ hm))
      | .allSharpR (t := t) (φ := φ) sub =>
          match hΔ (.allSharp t φ) List.mem_cons_self with
          | .form hft hlAll =>
              have hφFT : IsFormTask (d + 1) φ = true := isFormTask_allSharp_inv hft
              let y₀ := witnessEnv st.queried
              have hNotSat : ¬ RelSat (refOracle W.dec y₀) ρ (.allSharp t φ) :=
                hlAll y₀ (envMatch_witnessEnv _)
              have hExFail : ∃ v ≤ bitLen (evalRelTerm (refOracle W.dec y₀) ρ t),
                  ¬ RelSat (refOracle W.dec y₀) (consEnv v ρ) φ := by
                by_contra hAll
                apply hNotSat
                intro v hv
                by_contra hvF
                exact hAll ⟨v, hv, hvF⟩
              let vVal := Classical.choose hExFail
              have hvSpec := Classical.choose_spec hExFail
              let P' := P.max ((relLenPoly t.toFunc).comp P)
              have hvBL : bitLen vVal ≤ P'.eval W.m := by
                have h1 := Nat.le_trans (bitLen_mono_loc hvSpec.1) (bitLen_le_self_loc _)
                have h2 : bitLen (evalRelTerm (refOracle W.dec y₀) ρ t) ≤
                    ((relLenPoly t.toFunc).comp P).eval W.m := by
                  rw [← evalRelPV1_termToFunc]
                  exact Nat.le_trans (relPV1_poly_bitLen (refOracle W.dec y₀) t.toFunc ρ)
                    (Nat.le_trans ((relLenPoly t.toFunc).eval_mono hρ) (PolyBound.le_eval_comp _ _ _))
                exact Nat.le_trans (Nat.le_trans h1 h2) (PolyBound.le_eval_max_right _ _ _)
              have hρ' : maxBitLen (consEnv vVal ρ) ≤ P'.eval W.m := by
                rw [maxBitLen_consEnv_loc]
                exact Nat.max_le.mpr ⟨hvBL, Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ _)⟩
              have hLeFT : IsFormTask (d + 1)
                  (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) = true :=
                isFormTask_of_sigma0b rfl
              have hMemLe : ⟨ctx + 1, .le (.var 0) (relBitLenTerm (t.rename Fin.succ)), P',
                  Bool.or_eq_true _ _ |>.mp hLeFT⟩ ∈ forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_right _ (mem_mkFormTaskOpt hLeFT))))
              have hMemφ : ⟨ctx + 1, φ, P', Bool.or_eq_true _ _ |>.mp hφFT⟩ ∈
                  forms d (Nat.lt_succ_self d) :=
                hForms _ (List.mem_append_left _ (List.mem_append_right _ (mem_mkFormTaskOpt hφFT)))
              let lk1 := lockFormTask W st (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)))
                hLeFT P' (consEnv vVal ρ) hρ' hMemLe
              have hLeT : LockedTrue W.dec lk1.1.2 (consEnv vVal ρ)
                  (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) := by
                cases hb1 : lk1.1.1 with
                | true => have hl := lk1.2.2.2.2.2; simpa [hb1] using hl
                | false =>
                    exfalso
                    have hF : ¬ RelSat (refOracle W.dec (witnessEnv lk1.1.2.queried))
                        (consEnv vVal ρ) (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) := by
                      have hl := lk1.2.2.2.2.2; simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hl
                      exact hl _ (envMatch_witnessEnv _)
                    rw [lk1.2.2.2.1] at hF
                    apply hF
                    change vVal ≤ evalRelTerm (refOracle W.dec y₀) (consEnv vVal ρ)
                      (relBitLenTerm (t.rename Fin.succ))
                    rw [evalRelTerm_bitLen, evalRelTerm_weaken]; exact hvSpec.1
              let lk2 := lockFormTask W lk1.1.2 φ hφFT P' (consEnv vVal ρ) hρ' hMemφ
              have hφF : LockedFalse W.dec lk2.1.2 (consEnv vVal ρ) φ := by
                cases hb2 : lk2.1.1 with
                | false => have hl := lk2.2.2.2.2.2; simpa [hb2] using hl
                | true =>
                    exfalso
                    have hT : RelSat (refOracle W.dec (witnessEnv lk2.1.2.queried))
                        (consEnv vVal ρ) φ := by
                      have hl := lk2.2.2.2.2.2; simp only [hb2, ↓reduceIte] at hl
                      exact hl _ (envMatch_witnessEnv _)
                    rw [lk2.2.2.2.1, lk1.2.2.2.1] at hT
                    exact hvSpec.2 hT
              have hDtLe : (dtCallsBound P' sub).eval W.m + 2 ≤
                  (dtCallsBound P (.allSharpR sub)).eval W.m := by
                dsimp only [dtCallsBound, P']
                have hA := PolyBound.le_eval_add
                  (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) sub)
                  (PolyBound.const 2) W.m
                rw [polyBound_const_eval] at hA; omega
              have hDt : (dtCallsBound P' sub).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                  (dtCallsBound P (.allSharpR sub)).eval W.m * W.Hmax := by
                calc (dtCallsBound P' sub).eval W.m * W.Hmax + W.Hmax + W.Hmax
                    = ((dtCallsBound P' sub).eval W.m + 2) * W.Hmax := by ring
                  _ ≤ (dtCallsBound P (.allSharpR sub)).eval W.m * W.Hmax :=
                      Nat.mul_le_mul_right W.Hmax hDtLe
              have hAllLe := AdvStateForms.le_trans lk1.2.1 lk2.2.1
              walkDeriv W sub P' lk2.1.2 (consEnv vVal ρ) hρ'
                hOPVs
                (fun ft hft => hForms ft (List.mem_append_right _ hft))
                (by dsimp only [plantedBound] at hPl; rw [lk2.2.2.1, lk1.2.2.1]; exact hPl)
                (by dsimp only [falsifyBound, plantedBound] at hQr
                    have := lk1.2.2.2.2.1; have := lk2.2.2.2.2.1
                    omega)
                (fun γ hm => (List.mem_cons.mp hm).elim
                  (fun h => by subst h; exact .form hLeFT (lockedTrue_mono lk2.2.1 hLeT))
                  (fun hm' => by
                    rcases List.mem_map.mp hm' with ⟨γ₀, hγ₀, rfl⟩
                    exact gammaOK_rename_succ vVal (gammaOK_mono hAllLe (hΓ γ₀ hγ₀))))
                (fun δ hm => (List.mem_cons.mp hm).elim (fun h => by subst h; exact .form hφFT hφF)
                  (fun hm' => by
                    rcases List.mem_map.mp hm' with ⟨δ₀, hδ₀, rfl⟩
                    exact deltaOK_rename_succ vVal (deltaOK_mono hAllLe (hΔ δ₀ (.tail _ hδ₀)))))
      | .pind _ _ hm _ _ _ => absurd hm (by decide)
      | .ind φ t rfl hφ d₀ ds =>
          have hφFT : IsFormTask (d + 1) φ = true := isFormTask_of_sigma hφ
          have hPhiTFT : IsFormTask (d + 1) (φ.subst (relSubstOne t)) = true := by
            rw [isFormTask_subst]; exact hφFT
          have hPhi0FT : IsFormTask (d + 1) (φ.subst (relSubstOne relZeroTerm)) = true := by
            rw [isFormTask_subst]; exact hφFT
          have hlPhiT : LockedFalse W.dec st ρ (φ.subst (relSubstOne t)) :=
            deltaOK_of_isFormTask hPhiTFT (hΔ _ List.mem_cons_self)
          have hMemT : mkOPVTask (d + 1) t P ∈ topOPVs := by
            apply hOPVs
            rw [collectProofOPVs_ind]
            exact List.mem_cons_self
          let lkT := lockTermVal W st t P ρ hρ hMemT
          let tVal := lkT.1.1
          have hMem0 : ⟨ctx, φ.subst (relSubstOne relZeroTerm), P,
              Bool.or_eq_true _ _ |>.mp hPhi0FT⟩ ∈ forms d (Nat.lt_succ_self d) := by
            apply hForms
            rw [collectProofFormTasks_ind]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (mem_mkFormTaskOpt hPhi0FT))))))
          let lk0 := lockFormTask W lkT.1.2 (φ.subst (relSubstOne relZeroTerm)) hPhi0FT P ρ hρ hMem0
          match hb0 : lk0.1.1 with
          | false =>
              have h0F : LockedFalse W.dec lk0.1.2 ρ (φ.subst (relSubstOne relZeroTerm)) := by
                have hl := lk0.2.2.2.2.2; simpa [hb0] using hl
              have hDtLe0 : (dtCallsBound P d₀).eval W.m + 4 ≤
                  (dtCallsBound P (.ind φ t rfl hφ d₀ ds)).eval W.m := by
                rw [dtCallsBound_ind]
                have hA := PolyBound.le_eval_add
                  ((dtCallsBound P d₀).max
                    (((relLenPoly t.toFunc).comp P).add
                      (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) ds)))
                  (PolyBound.const 4) W.m
                have hM := PolyBound.le_eval_max_left (dtCallsBound P d₀)
                  (((relLenPoly t.toFunc).comp P).add
                    (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) ds)) W.m
                rw [polyBound_const_eval] at hA; omega
              have hDt0 : (dtCallsBound P d₀).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                  (dtCallsBound P (.ind φ t rfl hφ d₀ ds)).eval W.m * W.Hmax := by
                calc (dtCallsBound P d₀).eval W.m * W.Hmax + W.Hmax + W.Hmax
                    = ((dtCallsBound P d₀).eval W.m + 2) * W.Hmax := by ring
                  _ ≤ (dtCallsBound P (.ind φ t rfl hφ d₀ ds)).eval W.m * W.Hmax :=
                      Nat.mul_le_mul_right W.Hmax (by omega)
              have hAllLe := AdvStateForms.le_trans lkT.2.1 lk0.2.1
              have hFal0 : falsifyBound d₀ ≤ falsifyBound (.ind φ t rfl hφ d₀ ds) := by
                rw [falsifyBound_ind]; exact Nat.le_max_left _ _
              have hPl0 : plantedBound d₀ ≤ plantedBound (.ind φ t rfl hφ d₀ ds) := by
                rw [plantedBound_ind]; exact Nat.le_max_left _ _
              walkDeriv W d₀ P lk0.1.2 ρ hρ
                (fun t' ht => hOPVs t' (by
                  rw [collectProofOPVs_ind]
                  exact .tail _ (List.mem_append_left _ ht)))
                (fun ft hft => hForms ft (by
                  rw [collectProofFormTasks_ind]
                  exact List.mem_append_left _ (List.mem_append_right _ hft)))
                (by rw [lk0.2.2.1, lkT.2.2.1]; omega)
                (by have := lkT.2.2.2.2.1; have := lk0.2.2.2.2.1
                    omega)
                (fun γ hm => gammaOK_mono hAllLe (hΓ γ hm))
                (fun δ hm => (List.mem_cons.mp hm).elim
                  (fun h => by subst h; exact .form hPhi0FT h0F)
                  (fun hm' => deltaOK_mono hAllLe (hΔ δ (.tail _ hm'))))
          | true =>
              let L := (relLenPoly t.toFunc).comp P
              let P' := P.max L
              have htValP' : bitLen tVal ≤ P'.eval W.m :=
                Nat.le_trans lkT.2.2.2.2.2.2 (PolyBound.le_eval_max_right P L W.m)
              have hρP' : maxBitLen ρ ≤ P'.eval W.m :=
                Nat.le_trans hρ (PolyBound.le_eval_max_left P L W.m)
              have hMemφ : ⟨ctx + 1, φ, P', Bool.or_eq_true _ _ |>.mp hφFT⟩ ∈
                  forms d (Nat.lt_succ_self d) := by
                apply hForms
                rw [collectProofFormTasks_ind]
                exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_right _ (mem_mkFormTaskOpt hφFT)))))
              have hAllLe0 := AdvStateForms.le_trans lkT.2.1 lk0.2.1
              have h0T : LockedTrue W.dec lk0.1.2 (consEnv 0 ρ) φ := fun y hy => by
                have hSat : RelSat (refOracle W.dec y) ρ (φ.subst (relSubstOne relZeroTerm)) := by
                  have hl := lk0.2.2.2.2.2; simp only [hb0, ↓reduceIte] at hl
                  exact hl y hy
                rw [relSat_substOne, evalRelTerm_zero] at hSat
                exact hSat
              have hTF : LockedFalse W.dec lk0.1.2 (consEnv tVal ρ) φ := fun y hy hSat => by
                have hF := hlPhiT y (envMatch_of_advLe hAllLe0 hy)
                apply hF
                rw [relSat_substOne]
                have htEq := lkT.2.2.2.2.2.1 y (envMatch_of_advLe lk0.2.1 hy)
                rw [htEq]; exact hSat
              have htPos : 0 < tVal := by
                by_contra h0
                have ht0 : tVal = 0 := by omega
                have h1 := h0T (witnessEnv lk0.1.2.queried) (envMatch_witnessEnv _)
                rw [← ht0] at h1
                exact hTF (witnessEnv lk0.1.2.queried) (envMatch_witnessEnv _) h1
              let sr := indBinSearch W φ hφFT P' ρ hρP' hMemφ tVal htValP' 0 tVal lk0.1.2
                htPos (le_refl _) h0T hTF
              let sVal := sr.1.1
              let st3 := sr.1.2
              have hAllLe3 := AdvStateForms.le_trans hAllLe0 sr.2.2.1
              have hsBL : bitLen sVal ≤ P'.eval W.m :=
                Nat.le_trans (bitLen_mono_loc (by omega : sVal ≤ tVal)) htValP'
              have hρs : maxBitLen (consEnv sVal ρ) ≤ P'.eval W.m := by
                rw [maxBitLen_consEnv_loc]; exact Nat.max_le.mpr ⟨hsBL, hρP'⟩
              have hLeFT : IsFormTask (d + 1)
                  (.le (relSuccTerm (.var 0)) (t.rename Fin.succ)) = true :=
                isFormTask_of_sigma0b rfl
              have hLeSuccT : LockedTrue W.dec st3 (consEnv sVal ρ)
                  (.le (relSuccTerm (.var 0)) (t.rename Fin.succ)) := fun y hy => by
                change evalRelTerm (refOracle W.dec y) (consEnv sVal ρ) (relSuccTerm (.var 0)) ≤
                  evalRelTerm (refOracle W.dec y) (consEnv sVal ρ) (t.rename Fin.succ)
                rw [evalRelTerm_succ, evalRelTerm_weaken]
                have htEq := lkT.2.2.2.2.2.1 y
                  (envMatch_of_advLe (AdvStateForms.le_trans lk0.2.1 sr.2.2.1) hy)
                change sVal + 1 ≤ evalRelTerm (refOracle W.dec y) ρ t
                rw [htEq]; exact sr.2.1
              have hSuccFT : IsFormTask (d + 1)
                  (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))) = true := by
                rw [isFormTask_subst]; exact hφFT
              have hSuccF : LockedFalse W.dec st3 (consEnv sVal ρ)
                  (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))) := fun y hy hSat => by
                rw [relSat_substZeroInPlace, evalRelTerm_succ] at hSat
                change RelSat (refOracle W.dec y) (consEnv (sVal + 1) ρ) φ at hSat
                exact sr.2.2.2.2.2.2 y hy hSat
              have hBitLe : bitLen (tVal - 0 - 1) ≤ L.eval W.m :=
                Nat.le_trans (bitLen_mono_loc (by omega : tVal - 0 - 1 ≤ tVal)) lkT.2.2.2.2.2.2
              have hDtLeS : (L.eval W.m + (dtCallsBound P' ds).eval W.m) + 2 ≤
                  (dtCallsBound P (.ind φ t rfl hφ d₀ ds)).eval W.m := by
                rw [dtCallsBound_ind]
                dsimp only [L, P']
                have hA := PolyBound.le_eval_add
                  ((dtCallsBound P d₀).max
                    (((relLenPoly t.toFunc).comp P).add
                      (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) ds)))
                  (PolyBound.const 4) W.m
                have hM := PolyBound.le_eval_max_right (dtCallsBound P d₀)
                  (((relLenPoly t.toFunc).comp P).add
                    (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) ds)) W.m
                have hB := PolyBound.le_eval_add ((relLenPoly t.toFunc).comp P)
                  (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) ds) W.m
                rw [polyBound_const_eval] at hA; omega
              have hDtS : bitLen (tVal - 0 - 1) * W.Hmax +
                  (dtCallsBound P' ds).eval W.m * W.Hmax + W.Hmax + W.Hmax ≤
                  (dtCallsBound P (.ind φ t rfl hφ d₀ ds)).eval W.m * W.Hmax := by
                have hM1 : bitLen (tVal - 0 - 1) * W.Hmax ≤ L.eval W.m * W.Hmax :=
                  Nat.mul_le_mul_right W.Hmax hBitLe
                have hM2 : ((L.eval W.m + (dtCallsBound P' ds).eval W.m) + 2) * W.Hmax ≤
                    (dtCallsBound P (.ind φ t rfl hφ d₀ ds)).eval W.m * W.Hmax :=
                  Nat.mul_le_mul_right W.Hmax hDtLeS
                calc bitLen (tVal - 0 - 1) * W.Hmax +
                      (dtCallsBound P' ds).eval W.m * W.Hmax + W.Hmax + W.Hmax
                    ≤ L.eval W.m * W.Hmax + (dtCallsBound P' ds).eval W.m * W.Hmax +
                        W.Hmax + W.Hmax := by omega
                  _ = ((L.eval W.m + (dtCallsBound P' ds).eval W.m) + 2) * W.Hmax := by ring
                  _ ≤ (dtCallsBound P (.ind φ t rfl hφ d₀ ds)).eval W.m * W.Hmax := hM2
              have hFalS : falsifyBound ds ≤ falsifyBound (.ind φ t rfl hφ d₀ ds) := by
                rw [falsifyBound_ind]; exact Nat.le_max_right _ _
              have hPlS : plantedBound ds ≤ plantedBound (.ind φ t rfl hφ d₀ ds) := by
                rw [plantedBound_ind]; exact Nat.le_max_right _ _
              have hLenT := lkT.2.2.2.2.1
              have hLen0 := lk0.2.2.2.2.1
              have hLenSr : st3.queried.length ≤
                  lk0.1.2.queried.length + bitLen (tVal - 0 - 1) * W.Hmax := sr.2.2.2.2.1
              walkDeriv W ds P' st3 (consEnv sVal ρ) hρs
                (fun t' ht => hOPVs t' (by
                  rw [collectProofOPVs_ind]
                  exact .tail _ (List.mem_append_right _ ht)))
                (fun ft hft => hForms ft (by
                  rw [collectProofFormTasks_ind]
                  exact List.mem_append_right _ hft))
                (by rw [sr.2.2.2.1, lk0.2.2.1, lkT.2.2.1]; omega)
                (by omega)
                (fun γ hm => (List.mem_cons.mp hm).elim
                  (fun h => by subst h; exact .form hφFT sr.2.2.2.2.2.1)
                  (fun hm1 => (List.mem_cons.mp hm1).elim
                    (fun h => by subst h; exact .form hLeFT hLeSuccT)
                    (fun hm2 => by
                      rcases List.mem_map.mp hm2 with ⟨γ₀, hγ₀, rfl⟩
                      exact gammaOK_rename_succ sVal (gammaOK_mono hAllLe3 (hΓ γ₀ hγ₀)))))
                (fun δ hm => (List.mem_cons.mp hm).elim
                  (fun h => by subst h; exact .form hSuccFT hSuccF)
                  (fun hm' => by
                    rcases List.mem_map.mp hm' with ⟨δ₀, hδ₀, rfl⟩
                    exact deltaOK_rename_succ sVal (deltaOK_mono hAllLe3 (hΔ δ₀ (.tail _ hδ₀)))))

/-- **Lower bound (`Tⁱ₂(α) ⊬ BBΠⁱ_b(α)`):** for every `i ≥ 1`, no unrestricted
`FullT2iProof i [] [bbPiSipserForm i]` exists. -/
theorem fullT2i_refutes_bbPiSipserForm {i : Nat} (hi : 1 ≤ i) :
    ¬ Nonempty (FullT2iProof i [] [bbPiSipserForm i]) := by
  rintro ⟨π0⟩
  cases i with
  | zero => omega
  | succ d =>
      let ⟨_, πFree⟩ := fullRelLKB_elim_bounded (anchorLvl := d + 1) (Nat.le_refl (d + 1)) π0
      let P0 : PolyBound := { coeff := 1, deg := 1 }
      let topOPVs := collectProofOPVs d P0 πFree
      let forms : ∀ l' : Nat, l' < d + 1 → List (FormTask (l' + 1)) := fun l' _ =>
        if h : l' = d then h ▸ collectProofFormTasks d P0 πFree else []
      let extraPoly : PolyBound :=
        (PolyBound.const (2 ^ (plantedBound πFree + 1))).add
          ((dtCallsBound P0 πFree).add (PolyBound.const (falsifyBound πFree + plantedBound πFree)))
      obtain ⟨W⟩ := sipser_forms_collapse (d + 1) (Nat.succ_pos d) topOPVs forms extraPoly
      have hm6 : 6 ≤ W.m := W.hm
      have hExLt : extraPoly.eval W.m < 2 ^ (W.m / 2) := W.hExtra
      have hTwoPow : 2 ^ (plantedBound πFree + 1) < 2 ^ (W.m / 2) := by
        have h1 := PolyBound.le_eval_add (PolyBound.const (2 ^ (plantedBound πFree + 1)))
          ((dtCallsBound P0 πFree).add (PolyBound.const (falsifyBound πFree + plantedBound πFree)))
          W.m
        change _ ≤ extraPoly.eval W.m at h1
        have hEq : (PolyBound.const (2 ^ (plantedBound πFree + 1))).eval W.m =
            2 ^ (plantedBound πFree + 1) + 1 := by
          simp [PolyBound.eval, PolyBound.const]
        rw [hEq] at h1
        omega
      have hPlBound : plantedBound πFree + 1 < W.m / 2 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hTwoPow
      have hPlCap : (emptyAdvStateForms W.m W.B).planted.length + plantedBound πFree < W.m + 1 := by
        dsimp only [emptyAdvStateForms, List.length_nil]
        omega
      have hRightSum : (dtCallsBound P0 πFree).eval W.m + (falsifyBound πFree + plantedBound πFree) <
          2 ^ (W.m / 2) := by
        have h1 := PolyBound.le_eval_add (PolyBound.const (2 ^ (plantedBound πFree + 1)))
          ((dtCallsBound P0 πFree).add (PolyBound.const (falsifyBound πFree + plantedBound πFree)))
          W.m
        change _ ≤ extraPoly.eval W.m at h1
        have h2 := PolyBound.le_eval_add (dtCallsBound P0 πFree)
          (PolyBound.const (falsifyBound πFree + plantedBound πFree)) W.m
        have hEq : (PolyBound.const (falsifyBound πFree + plantedBound πFree)).eval W.m =
            (falsifyBound πFree + plantedBound πFree) + 1 := by
          simp [PolyBound.eval, PolyBound.const]
        rw [hEq] at h2
        omega
      have hDtLt : (dtCallsBound P0 πFree).eval W.m < 2 ^ (W.m / 2) := by omega
      have hFalPl : falsifyBound πFree + plantedBound πFree < 2 ^ (W.m / 2) := by omega
      have hPowSq : 2 ^ (W.m / 2) * 2 ^ (W.m / 2) ≤ 2 ^ W.m := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hQCap : (emptyAdvStateForms W.m W.B).queried.length +
          (dtCallsBound P0 πFree).eval W.m * W.Hmax + falsifyBound πFree + plantedBound πFree <
          W.B := by
        have hMul : (dtCallsBound P0 πFree).eval W.m * W.Hmax ≤ 2 ^ W.m :=
          Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hDtLt) (Nat.le_of_lt W.hHmax)) hPowSq
        have hHalfLe : 2 ^ (W.m / 2) ≤ 2 ^ W.m :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h2B : 2 * 2 ^ W.m ≤ W.B := by
          have hpow : 2 ^ (W.m + 1) ≤ 2 ^ (3 * W.m) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_succ'] at hpow
          exact Nat.le_trans hpow W.hBsurplus
        dsimp only [emptyAdvStateForms, List.length_nil]
        omega
      let ρ0 : Fin 1 → Nat := fun _ => 2 ^ W.m - 1
      have hρ0 : maxBitLen ρ0 ≤ P0.eval W.m := by
        have hmEq : maxBitLen ρ0 = W.m := by
          simp only [ρ0, maxBitLen, bitLen_pow2_sub_one_loc W.m]
          exact Nat.max_zero W.m
        rw [hmEq]
        simp only [P0, PolyBound.eval, Nat.one_mul, Nat.pow_one]
        omega
      have hForms0 : ∀ ft ∈ collectProofFormTasks d P0 πFree, ft ∈ forms d (Nat.lt_succ_self d) :=
        fun ft hft => by simp only [forms, ↓reduceDIte]; exact hft
      have hΔ0 : ∀ δ ∈ [bbPiSipserForm (d + 1)],
          DeltaOK (d := d) W.dec (emptyAdvStateForms W.m W.B) ρ0 δ := fun δ hm => by
        rcases List.mem_cons.mp hm with rfl | hnil
        · have hid : rootPiForm (d + 1) 1 (0 : Fin 1) = bbPiSipserForm (d + 1) := by
            have hidF : (fun _ : Fin 1 => (0 : Fin 1)) = id := by
              funext j; exact (Fin.eq_zero j).symm
            dsimp only [rootPiForm]
            rw [hidF]
            exact relBussForm_rename_id_loc _
          rw [← hid]
          exact .rootPi (x := 0) rfl
        · cases hnil
      exact walkDeriv W πFree P0 (emptyAdvStateForms W.m W.B) ρ0 hρ0 (fun _ h => h) hForms0
        hPlCap hQCap (fun _ h => nomatch h) hΔ0

/-- **Unconditional Relativized Infinite Strict Separation `Tⁱ₂(α) ⊊ Sⁱ⁺¹₂(α)` (`∀ i ≥ 1`):**
for every `i ≥ 1`, `Tⁱ₂(α)` embeds into `Sⁱ⁺¹₂(α)`, `Sⁱ⁺¹₂(α)` proves `bbPiSipserForm i`,
and `Tⁱ₂(α)` refutes it. -/
theorem t2i_strictly_below_s2i_succ_alpha {i : Nat} (hi : 1 ≤ i) :
    (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      Nonempty (FullT2iProof i Γ Δ) → Nonempty (FullS2iProof (i + 1) Γ Δ)) ∧
    Nonempty (FullS2iProof (i + 1) [] [bbPiSipserForm i]) ∧
    ¬ Nonempty (FullT2iProof i [] [bbPiSipserForm i]) :=
  ⟨fun ⟨π⟩ => ⟨fullT2i_le_fullS2i_succ π⟩,
   ⟨fullS2i_succ_proves_bbPiSipserForm hi⟩,
   fullT2i_refutes_bbPiSipserForm hi⟩

end PNP.RelativizedBussTi2VsSiSuccSeparation

