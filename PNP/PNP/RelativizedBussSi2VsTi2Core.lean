import PNP.RelativizedSipserCollapseDriver
import PNP.BussHierarchyArbitraryLevelFreeCut
import PNP.BussHierarchyBBAndMax

/-!
# Core Adversary & Sipser Shape Infrastructure for `S^i_2(α) ⊊ T^i_2(α)`

Provides the core components shared by the arbitrary-level relativized KPT separation
`S^i_2(α) ⊊ T^i_2(α)` (`∀ i ≥ 1`):
1. Unrestricted `fullS2i_le_fullT2i : FullS2iProof i Γ Δ → FullT2iProof i Γ Δ` and the
   constructive upper bound `fullT2i_proves_maxSipserForm : FullT2iProof i [] [maxSipserForm i]`.
2. Monotone adversary state `AdvState`, `evalAndLogDT` (preserving `witnessEnv` identically while
   logging `≤ dt.height` coordinates), `activateRow` via `pickFreshCol`, and semantic `LockedTrue`.
3. Disjoint 6-shape classification (`shape1Form` .. `shape6Form`) of `maxSipserForm i` tails,
   `DeltaFormulaOK` invariant, row/column bridge lemmas (`maxSipserGuard_true_implies_le_T_rows`,
   `shape6Body_lockedFalse_of_active`), and polynomial-cost DT locking helpers (`lockSigmaFormula`,
   `lockNegPiBody`, `lockTermValue`, `scanAndLockDelta`, `lockAllRange`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedBussSi2VsTi2Core

open PNP.PV1BoundedArithmetic
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.BussHierarchyArbitraryLevel
open PNP.BussHierarchyOracleAlgebra
open PNP.BussHierarchyWitnessing
open PNP.BussHierarchyBBAndMax
open PNP.RelativizedHastadSwitchingCore
open PNP.RelativizedSipserCollapseCore
open PNP.RelativizedSipserCollapseDriver

/-! ## Section 1: Unrestricted `FullS2iProof i ⊆ FullT2iProof i` & Upper Bound -/

private theorem relPV1Term_subst_id_loc {ctx : Nat} :
    ∀ t : RelPV1Term ctx, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app _ args =>
      congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_subst_id_loc (args i))

private theorem relPV1Term_rename_subst_loc {a b c : Nat}
    (σ : Fin a → RelPV1Term b) (r : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app _ args =>
      congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_rename_subst_loc σ r (args i))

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
  | .exB t φ =>
      have hl : liftRelSubst (fun i : Fin a => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.exB (relPV1Term_subst_var r t)
        (by rw [hl]; exact relBussForm_subst_var_loc (liftRen r) φ)
  | .allB t φ =>
      have hl : liftRelSubst (fun i : Fin a => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.allB (relPV1Term_subst_var r t)
        (by rw [hl]; exact relBussForm_subst_var_loc (liftRen r) φ)
  | .exSharp t φ =>
      have hl : liftRelSubst (fun i : Fin a => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.exSharp (relPV1Term_subst_var r t)
        (by rw [hl]; exact relBussForm_subst_var_loc (liftRen r) φ)
  | .allSharp t φ =>
      have hl : liftRelSubst (fun i : Fin a => (RelPV1Term.var (r i) : RelPV1Term b)) =
          fun i => .var (liftRen r i) := by
        funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.allSharp (relPV1Term_subst_var r t)
        (by rw [hl]; exact relBussForm_subst_var_loc (liftRen r) φ)

private def fullRelLKB_hierImpl {mode : IndMode} {indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} {A B : RelBussForm ctx}
    (hImpl : RelHierAx ctx (.impl A B))
    (hA : FullRelLKBProof mode indLvl Γ (A :: Δ)) :
    FullRelLKBProof mode indLvl Γ (B :: Δ) :=
  .cut (.impl A B)
    (.basicAx hImpl List.mem_cons_self)
    (.implL
      (.weaken (fun _ hm => hm)
        (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h' => .tail _ (.tail _ h'))) hA)
      (.ax List.mem_cons_self List.mem_cons_self))

private def fullRelLKB_eqSymm {mode : IndMode} {indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (t₁ t₂ : RelPV1Term ctx)
    (heq : FullRelLKBProof mode indLvl Γ (.eq t₁ t₂ :: Δ)) :
    FullRelLKBProof mode indLvl Γ (.eq t₂ t₁ :: Δ) := by
  let ψ : RelBussForm (ctx + 1) := .eq (.var 0) (t₁.rename Fin.succ)
  have h1 : ψ.subst (relSubstOne t₁) = .eq t₁ t₁ := by
    simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
      relPV1Term_subst_rename]
    congr 1; exact relPV1Term_subst_id_loc t₁
  have h2 : ψ.subst (relSubstOne t₂) = .eq t₂ t₁ := by
    simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
      relPV1Term_subst_rename]
    congr 1; exact relPV1Term_subst_id_loc t₁
  have hsub : FullRelLKBProof mode indLvl
      (.eq t₁ t₂ :: .eq t₁ t₁ :: Γ) (.eq t₂ t₁ :: Δ) := by
    have he := FullRelLKBProof.eqSubst (mode := mode) (indLvl := indLvl)
      (Γ := Γ) (Δ := Δ) t₁ t₂ ψ
    rwa [h1, h2] at he
  have hclean : FullRelLKBProof mode indLvl (.eq t₁ t₂ :: Γ) (.eq t₂ t₁ :: Δ) :=
    .cut (.eq t₁ t₁)
      (.eqRefl t₁ List.mem_cons_self)
      (.weaken (fun γ hm => (List.mem_cons.mp hm).elim
        (· ▸ .tail _ List.mem_cons_self) (fun h' => (List.mem_cons.mp h').elim
          (· ▸ List.mem_cons_self) (fun h'' => .tail _ (.tail _ h''))))
        (fun _ hm => hm) hsub)
  exact .cut (.eq t₁ t₂)
    (.weaken (fun _ hm => hm)
      (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h' => .tail _ (.tail _ h'))) heq)
    (.weaken (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
      (fun h' => .tail _ h')) (fun _ hm => hm) hclean)

private def fullRelLKB_cutEqSubstR {mode : IndMode} {indLvl ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (t₁ t₂ : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1))
    (heq : FullRelLKBProof mode indLvl Γ (.eq t₁ t₂ :: Δ))
    (hφ : FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne t₁) :: Δ)) :
    FullRelLKBProof mode indLvl Γ (φ.subst (relSubstOne t₂) :: Δ) :=
  .cut (.eq t₁ t₂)
    (.weaken (fun _ hm => hm)
      (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h' => .tail _ (.tail _ h'))) heq)
    (.cut (φ.subst (relSubstOne t₁))
      (.weaken (fun _ hm => .tail _ hm)
        (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
          (fun h' => .tail _ (.tail _ h'))) hφ)
      (.weaken (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ .tail _ List.mem_cons_self)
        (fun h' => (List.mem_cons.mp h').elim (· ▸ List.mem_cons_self)
          (fun h'' => .tail _ (.tail _ h''))))
        (fun _ hm => hm) (FullRelLKBProof.eqSubst t₁ t₂ φ)))

private def fullRelLKB_pind_derived {i ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (φ : RelBussForm (ctx + 1)) (t : RelPV1Term ctx)
    (hφ : IsRelSigmaKb i φ = true)
    (hBase : FullT2iProof i Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (hStep : FullT2iProof i
      (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    FullT2iProof i Γ (φ.subst (relSubstOne t) :: Δ) := by
  let t1 : RelPV1Term (ctx + 1) := t.rename Fin.succ
  let ψ : RelBussForm (ctx + 1) :=
    φ.subst (relSubstZeroInPlace (relPrefixBitsTerm t1 (.var 0)))
  have hψ : IsRelSigmaKb i ψ = true := by simp only [ψ, isRelSigmaKb_subst, hφ]
  have hψ_substOne : ∀ u : RelPV1Term ctx,
      ψ.subst (relSubstOne u) = φ.subst (relSubstOne (relPrefixBitsTerm t u)) := fun u => by
    simp only [ψ, relBussForm_subst_subst]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        simp only [relSubstZeroInPlace, Fin.cases_zero, relPrefixBitsTerm_subst, relSubstOne]
        congr 1; simp only [t1, relPV1Term_subst_rename]; exact relPV1Term_subst_id_loc t
    | succ _ => rfl
  have hψ_succ : ψ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
      φ.subst (relSubstZeroInPlace (relPrefixBitsTerm t1 (relSuccTerm (.var 0)))) := by
    simp only [ψ, relBussForm_subst_subst]
    congr 1; funext j; cases j using Fin.cases with
    | zero =>
        simp only [relSubstZeroInPlace, Fin.cases_zero, relPrefixBitsTerm_subst]
        congr 1; simp only [t1, relPV1Term_subst_rename]
        exact relPV1Term_subst_var Fin.succ t
    | succ _ => rfl
  have hInd : FullT2iProof i Γ (ψ.subst (relSubstOne (relBitLenTerm t)) :: Δ) := by
    apply FullRelLKBProof.ind ψ (relBitLenTerm t) rfl hψ
    · rw [hψ_substOne relZeroTerm]
      exact fullRelLKB_cutEqSubstR relZeroTerm (relPrefixBitsTerm t relZeroTerm) φ
        (fullRelLKB_eqSymm _ _ (.basicAx (relHier_prefixBitsZero t) List.mem_cons_self)) hBase
    · rw [hψ_succ]
      let xNext : RelPV1Term (ctx + 1) := relPrefixBitsTerm t1 (relSuccTerm (.var 0))
      let Γ1 : List (RelBussForm (ctx + 1)) :=
        ψ :: .le (relSuccTerm (.var 0)) ((relBitLenTerm t).rename Fin.succ) ::
          Γ.map (·.rename Fin.succ)
      let Δ1 : List (RelBussForm (ctx + 1)) := Δ.map (·.rename Fin.succ)
      have hstepEq : FullT2iProof i Γ1
          (.eq (relPrefixBitsTerm t1 (.var 0)) (relHalfTerm xNext) :: Δ1) := by
        apply fullRelLKB_eqSymm
        refine fullRelLKB_hierImpl (relHier_prefixBitsStep t1 (.var 0)) ?_
        have hle_eq : (relBitLenTerm t).rename Fin.succ = relBitLenTerm t1 := rfl
        exact .ax (.tail _ (by rw [← hle_eq]; exact List.mem_cons_self)) List.mem_cons_self
      have hφHalf : FullT2iProof i Γ1
          (φ.subst (relSubstZeroInPlace (relHalfTerm xNext)) :: Δ1) := by
        let φL : RelBussForm (ctx + 2) :=
          φ.subst (Fin.cases (.var 0) (fun j => .var j.succ.succ))
        have hφLu : ∀ u : RelPV1Term (ctx + 1),
            φL.subst (relSubstOne u) = φ.subst (relSubstZeroInPlace u) := fun u => by
          simp only [φL, relBussForm_subst_subst]
          congr 1; funext j; cases j using Fin.cases <;> rfl
        have hsub := fullRelLKB_cutEqSubstR (relPrefixBitsTerm t1 (.var 0)) (relHalfTerm xNext)
          φL hstepEq (by rw [hφLu]; exact .ax List.mem_cons_self List.mem_cons_self)
        rwa [hφLu] at hsub
      have hInst := hStep.subst (relSubstZeroInPlace xNext)
      have hHalf_sub : (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))).subst
          (relSubstZeroInPlace xNext) = φ.subst (relSubstZeroInPlace (relHalfTerm xNext)) := by
        rw [relBussForm_subst_subst]
        congr 1; funext j; cases j using Fin.cases <;> rfl
      have hL_sub : ∀ L : List (RelBussForm ctx),
          (L.map (·.rename Fin.succ)).map (·.subst (relSubstZeroInPlace xNext)) =
            L.map (·.rename Fin.succ) := fun L => by
        induction L with
        | nil => rfl
        | cons γ L' ih =>
            simp only [List.map_cons, ih, relBussForm_subst_rename]
            congr 1; exact relBussForm_subst_var_loc Fin.succ γ
      simp only [List.map_cons, hHalf_sub, hL_sub] at hInst
      exact .cut (φ.subst (relSubstZeroInPlace (relHalfTerm xNext)))
        (.weaken (fun _ h => h)
          (fun δ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => .tail _ (.tail _ h))) hφHalf)
        (.weaken
          (fun γ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
            (fun h => .tail _ (.tail _ (.tail _ h))))
          (fun _ h => h) hInst)
  rw [hψ_substOne (relBitLenTerm t)] at hInd
  exact fullRelLKB_cutEqSubstR (relPrefixBitsTerm t (relBitLenTerm t)) t φ
    (.basicAx (relHier_prefixBitsSelf t) List.mem_cons_self) hInd

/-- Unrestricted embedding `S^i_2(α) ⊆ T^i_2(α)` (`FullS2iProof i Γ Δ → FullT2iProof i Γ Δ`)
for every hierarchy level `i : Nat` and every endsequent `Γ ⊢ Δ`. -/
def fullS2i_le_fullT2i {i : Nat} : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    FullS2iProof i Γ Δ → FullT2iProof i Γ Δ
  | _, _, _, .ax h1 h2 => .ax h1 h2
  | _, _, _, .basicAx hax hm => .basicAx hax hm
  | _, _, _, .botL h => .botL h
  | _, _, _, .topR h => .topR h
  | _, _, _, .weaken h1 h2 d => .weaken h1 h2 (fullS2i_le_fullT2i d)
  | _, _, _, .eqRefl t h => .eqRefl t h
  | _, _, _, .eqSubst t₁ t₂ φ => .eqSubst t₁ t₂ φ
  | _, _, _, .negL d => .negL (fullS2i_le_fullT2i d)
  | _, _, _, .negR d => .negR (fullS2i_le_fullT2i d)
  | _, _, _, .conjL d => .conjL (fullS2i_le_fullT2i d)
  | _, _, _, .conjR d₁ d₂ => .conjR (fullS2i_le_fullT2i d₁) (fullS2i_le_fullT2i d₂)
  | _, _, _, .disjL d₁ d₂ => .disjL (fullS2i_le_fullT2i d₁) (fullS2i_le_fullT2i d₂)
  | _, _, _, .disjR d => .disjR (fullS2i_le_fullT2i d)
  | _, _, _, .implL d₁ d₂ => .implL (fullS2i_le_fullT2i d₁) (fullS2i_le_fullT2i d₂)
  | _, _, _, .implR d => .implR (fullS2i_le_fullT2i d)
  | _, _, _, .cut A d₁ d₂ => .cut A (fullS2i_le_fullT2i d₁) (fullS2i_le_fullT2i d₂)
  | _, _, _, .exBL d => .exBL (fullS2i_le_fullT2i d)
  | _, _, _, .exBR u d₁ d₂ => .exBR u (fullS2i_le_fullT2i d₁) (fullS2i_le_fullT2i d₂)
  | _, _, _, .allBL u d₁ d₂ => .allBL u (fullS2i_le_fullT2i d₁) (fullS2i_le_fullT2i d₂)
  | _, _, _, .allBR d => .allBR (fullS2i_le_fullT2i d)
  | _, _, _, .exSharpL d => .exSharpL (fullS2i_le_fullT2i d)
  | _, _, _, .exSharpR u d₁ d₂ =>
      .exSharpR u (fullS2i_le_fullT2i d₁) (fullS2i_le_fullT2i d₂)
  | _, _, _, .allSharpL u d₁ d₂ =>
      .allSharpL u (fullS2i_le_fullT2i d₁) (fullS2i_le_fullT2i d₂)
  | _, _, _, .allSharpR d => .allSharpR (fullS2i_le_fullT2i d)
  | _, _, _, .pind φ t _ hφ d₀ ds =>
      fullRelLKB_pind_derived φ t hφ (fullS2i_le_fullT2i d₀) (fullS2i_le_fullT2i ds)
  | _, _, _, .ind _ _ h _ _ _ => absurd h (by decide)

/-- **Upper bound (`T^i_2(α) ⊢ maxSipserForm i` for every `i ≥ 1`):**
`T^i_2(α)` formally proves the maximal-witness sentence `maxSipserForm i` via
`ti2Conserv_proves_relSigmaKb_max` instantiated with trivial base witness `0 ≤ x_0`. -/
def fullT2i_proves_maxSipserForm {i : Nat} (hi : 1 ≤ i) :
    FullT2iProof i [] [maxSipserForm i] := by
  have hEx : FullT2iProof i [] [.exB (.var 0) (maxSipserGuard i)] := by
    refine .exBR relZeroTerm (.basicAx (.basic (.leZero (.var 0))) List.mem_cons_self) ?_
    simp only [maxSipserGuard, RelBussForm.subst, relZeroTerm_subst_loc]
    exact .disjR (.eqRefl relZeroTerm List.mem_cons_self)
  have hMax : FullT2iProof i [.exB (.var 0) (maxSipserGuard i)] [maxSipserForm i] :=
    BussHierarchyArbitraryLevel.relLKB_to_fullRelLKB
      (ti2Conserv_proves_relSigmaKb_max hi (.var 0) (maxSipserGuard i)
        (isRelSigmaKb_maxSipserGuard hi))
  exact .cut (.exB (.var 0) (maxSipserGuard i))
    (.weaken (fun _ hm => hm)
      (fun _ hm => (List.mem_cons.mp hm).elim (· ▸ List.mem_cons_self)
        (fun h => by cases h)) hEx) hMax

/-! ## Section 2: Adversary State, Monotone DT Evaluation & Fresh Column Activation -/

/-- Monotone partial oracle state `(T_rows, queried)` over `2 ^ m` rows of chunk width `B`:
rows `1 .. T_rows` each contain an active `true` witness at some surviving column, while every
row `> T_rows` has no `true` query entry anywhere in its `B`-chunk. -/
structure AdvState (m B : Nat) where
  -- Number of currently activated positive rows `1 .. T_rows`
  T_rows : Nat
  -- Partial log of fixed surviving block coordinates in `(2 ^ m) * B`
  queried : EnvList (2 ^ m * B)
  -- Active invariant: every row `1 ≤ r ≤ T_rows` contains at least one logged `true` coordinate
  hActive : ∀ r : Fin (2 ^ m), 1 ≤ r.1 → r.1 ≤ T_rows →
    ∃ pos : Fin B, queried.lookup (joinBlockIdx r pos) = some true
  -- Inactive invariant: no row `r > T_rows` has any logged `true` coordinate
  hInactive : ∀ r : Fin (2 ^ m), T_rows < r.1 →
    ∀ pos : Fin B, queried.lookup (joinBlockIdx r pos) ≠ some true

/-- Monotonicity ordering `st₁.le st₂` on adversary states (`T_rows` nondecreasing and logged
queries preserved). -/
def AdvState.le {m B : Nat} (st₁ st₂ : AdvState m B) : Prop :=
  st₁.T_rows ≤ st₂.T_rows ∧
    ∀ idx b, st₁.queried.lookup idx = some b → st₂.queried.lookup idx = some b

/-- Reflexivity of `AdvState.le`. -/
theorem AdvState.le_refl {m B : Nat} (st : AdvState m B) : st.le st :=
  ⟨Nat.le_refl _, fun _ _ h => h⟩

/-- Transitivity of `AdvState.le`. -/
theorem AdvState.le_trans {m B : Nat} {s₁ s₂ s₃ : AdvState m B}
    (h₁₂ : s₁.le s₂) (h₂₃ : s₂.le s₃) : s₁.le s₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, fun idx b hl => h₂₃.2 idx b (h₁₂.2 idx b hl)⟩

/-- Monotonicity backward transport for `EnvMatch`. -/
theorem envMatch_of_advLe {m B : Nat} {s₁ s₂ : AdvState m B}
    (hle : s₁.le s₂) {y : Fin (2 ^ m * B) → Bool} (hm : EnvMatch s₂.queried y) :
    EnvMatch s₁.queried y :=
  fun idx b hl => hm idx b (hle.2 idx b hl)

/-- `witnessEnv s₂.queried` extends `s₁.queried` whenever `s₁.le s₂`. -/
theorem envMatch_witness_of_advLe {m B : Nat} {s₁ s₂ : AdvState m B}
    (hle : s₁.le s₂) : EnvMatch s₁.queried (witnessEnv s₂.queried) :=
  envMatch_of_advLe hle (envMatch_witnessEnv s₂.queried)

/-- Initial empty adversary state (`T_rows = 0`, `queried = []`). -/
def emptyAdvState (m B : Nat) : AdvState m B where
  T_rows := 0
  queried := []
  hActive := fun _ h1 h0 => absurd (Nat.le_trans h1 h0) (by decide)
  hInactive := fun _ _ _ h => by simp at h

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

private theorem lookup_cons_of_row_ne {m B : Nat} (hB : 0 < B)
    {q : EnvList (2 ^ m * B)} {r₁ r₂ : Fin (2 ^ m)} (hne : r₁ ≠ r₂)
    (p₁ p₂ : Fin B) (v : Bool) :
    ((joinBlockIdx r₁ p₁, v) :: q).lookup (joinBlockIdx r₂ p₂) =
      q.lookup (joinBlockIdx r₂ p₂) := by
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

/-- Evaluate `dt` along `witnessEnv st.queried` while prepending any newly encountered unqueried
branch coordinates as `false`, preserving `T_rows` and `witnessEnv` identically. -/
def evalAndLogDT {m B : Nat} {α : Type} (st : AdvState m B)
    (dt : BlockDT (2 ^ m * B) α) :
    { p : α × AdvState m B //
      p.1 = dt.eval (witnessEnv st.queried) ∧
      st.le p.2 ∧
      p.2.T_rows = st.T_rows ∧
      witnessEnv p.2.queried = witnessEnv st.queried ∧
      (∀ y : Fin (2 ^ m * B) → Bool, EnvMatch p.2.queried y → dt.eval y = p.1) ∧
      p.2.queried.length ≤ st.queried.length + dt.height } :=
  let res := evalAndLogLoop dt st.queried
  let hsp := evalAndLogLoop_spec dt st.queried
  let st' : AdvState m B := {
    T_rows := st.T_rows
    queried := res.2
    hActive := fun r hr1 hrT => by
      obtain ⟨pos, hpos⟩ := st.hActive r hr1 hrT
      exact ⟨pos, hsp.2.2.1 _ true hpos⟩
    hInactive := fun r hrT pos htrue =>
      st.hInactive r hrT pos (hsp.2.2.2.2.2 _ htrue)
  }
  ⟨(res.1, st'), hsp.1, ⟨Nat.le_refl _, hsp.2.2.1⟩, rfl, hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩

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

/-- Cardinality bound for a duplicate-free list contained in another list. -/
theorem nodup_card_le_of_subset_core {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ a ∈ l₁, a ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have hna : a ∉ t := (List.nodup_cons.mp hnd).1
      have ih := nodup_card_le_of_subset_core t (l₂.erase a) hnd_t fun b hb => by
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

private def pickFreshCol {m B : Nat} (hB : 0 < B) (q : EnvList (2 ^ m * B))
    (r : Fin (2 ^ m)) (hq : q.length < B) :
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
          have hf := list_find_none_not_mem pred (List.finRange B) hfind pos
            (List.mem_finRange pos)
          simp only [pred, Bool.not_eq_false', List.any_eq_true, beq_iff_eq] at hf
          exact hf
        let keys : List (Fin (2 ^ m * B)) := (List.finRange B).map (joinBlockIdx r)
        have hnd : keys.Nodup := by
          refine List.Nodup.map (fun p₁ p₂ heq => ?_) (List.nodup_finRange B)
          have hsp := congrArg (splitBlockIdx hB) heq
          rw [splitBlockIdx_joinBlockIdx hB, splitBlockIdx_joinBlockIdx hB] at hsp
          exact congrArg Prod.snd hsp
        have hsub : ∀ k ∈ keys, k ∈ q.map Prod.fst := fun k hk => by
          rcases List.mem_map.mp hk with ⟨pos, _, rfl⟩
          obtain ⟨p, hpq, hpe⟩ := hall pos
          exact List.mem_map.mpr ⟨p, hpq, hpe⟩
        have hle := nodup_card_le_of_subset_core keys (q.map Prod.fst) hnd hsub
        simp only [keys, List.length_map, List.length_finRange] at hle
        omega)

/-- Activate the next fresh row `st.T_rows + 1` at an unqueried surviving column `pos : Fin B`. -/
def activateRow {m B : Nat} (hB : 0 < B) (st : AdvState m B)
    (hT : st.T_rows + 1 < 2 ^ m) (hq : st.queried.length < B) :
    { st' : AdvState m B //
      st.le st' ∧
      st'.T_rows = st.T_rows + 1 ∧
      st'.queried.length = st.queried.length + 1 } :=
  let r : Fin (2 ^ m) := ⟨st.T_rows + 1, hT⟩
  let colWit := pickFreshCol hB st.queried r hq
  let pos : Fin B := colWit.1
  let hnone : st.queried.lookup (joinBlockIdx r pos) = none := colWit.2
  let q' := (joinBlockIdx r pos, true) :: st.queried
  let st' : AdvState m B := {
    T_rows := st.T_rows + 1
    queried := q'
    hActive := fun r' hr1 hrT => by
      by_cases heq : r'.1 = st.T_rows + 1
      · have hrr : r' = r := Fin.ext heq
        subst hrr
        exact ⟨pos, by simp [q', List.lookup]⟩
      · have hrOld : r'.1 ≤ st.T_rows := by omega
        obtain ⟨p', hp'⟩ := st.hActive r' hr1 hrOld
        have hne : r ≠ r' := fun h => heq (congrArg Fin.val h.symm)
        refine ⟨p', ?_⟩
        rw [lookup_cons_of_row_ne hB hne]
        exact hp'
    hInactive := fun r' hrT p' hlook => by
      have hne : r ≠ r' := fun h => by
        have hv := congrArg Fin.val h
        change st.T_rows + 1 = r'.1 at hv
        omega
      rw [lookup_cons_of_row_ne hB hne] at hlook
      exact st.hInactive r' (by omega) p' hlook
  }
  ⟨st', ⟨Nat.le_succ _, fun idx b hl => by
      by_cases heq : idx = joinBlockIdx r pos
      · subst heq; rw [hnone] at hl; cases hl
      · simp [st', q', List.lookup, beq_false_of_ne heq, hl]⟩,
    rfl, by simp [st', q']⟩

/-- Semantic lock invariant: formula `γ` holds under `refOracle dec y` for every surviving
assignment `y` extending `st.queried`. -/
def LockedTrue {m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) (γ : RelBussForm ctx) : Prop :=
  ∀ y : Fin (2 ^ m * B) → Bool, EnvMatch st.queried y → RelSat (refOracle dec y) ρ γ

/-- `LockedTrue` is preserved under monotone extension `s₁.le s₂`. -/
theorem lockedTrue_mono {m B : Nat} {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))}
    {s₁ s₂ : AdvState m B} (hle : s₁.le s₂) {ctx : Nat} {ρ : Fin ctx → Nat} {γ : RelBussForm ctx}
    (hl : LockedTrue dec s₁ ρ γ) : LockedTrue dec s₂ ρ γ :=
  fun y hy => hl y (envMatch_of_advLe hle hy)

/-- `LockedTrue` evaluates to `RelSat` at `witnessEnv st.queried`. -/
theorem lockedTrue_eval {m B : Nat} {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))}
    {st : AdvState m B} {ctx : Nat} {ρ : Fin ctx → Nat} {γ : RelBussForm ctx}
    (hl : LockedTrue dec st ρ γ) :
    RelSat (refOracle dec (witnessEnv st.queried)) ρ γ :=
  hl (witnessEnv st.queried) (envMatch_witnessEnv st.queried)

/-! ## Section 3: Six Syntactic Tails of `maxSipserForm i`, Hierarchy Class, & Bridges -/

/-- `IsRelSigmaKb k (.neg φ) = true → IsRelSigmaKb k φ = true`. -/
theorem isRelSigmaKb_of_neg {k ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigmaKb k (.neg φ) = true) : IsRelSigmaKb k φ = true := by
  rw [isRelSigmaKb_neg_eq] at h
  exact isRelSigmaKb_of_isRelLowerKb h

/-- `IsRelSigmaKb k (.impl φ ψ) = true → IsRelSigmaKb k φ = true ∧ IsRelSigmaKb k ψ = true`. -/
theorem isRelSigmaKb_of_impl {k ctx : Nat} {φ ψ : RelBussForm ctx}
    (h : IsRelSigmaKb k (.impl φ ψ) = true) :
    IsRelSigmaKb k φ = true ∧ IsRelSigmaKb k ψ = true := by
  rw [isRelSigmaKb_impl_eq, Bool.and_eq_true] at h
  exact ⟨isRelSigmaKb_of_isRelLowerKb h.1, h.2⟩

/-- `IsRelSigmaKb (d + 1) (.allB t φ) = true → 1 ≤ d ∧ IsRelPiKb d φ = true`. -/
theorem isRelSigmaKb_of_allB {d ctx : Nat} {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)} (h : IsRelSigmaKb (d + 1) (.allB t φ) = true) :
    (1 ≤ d) ∧ IsRelPiKb d φ = true := by
  cases d with
  | zero => dsimp only [IsRelSigmaKb, relSigmaPiPair, IsRelSigma1b] at h; cases h
  | succ e =>
      rw [isRelSigmaKb_allB_succ2] at h
      exact ⟨Nat.succ_pos e, h⟩

/-- `IsRelSigmaKb (d + 1) (.exB t φ) = true → IsRelSigmaKb (d + 1) φ = true`. -/
theorem isRelSigmaKb_of_exB {d ctx : Nat} {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)} (h : IsRelSigmaKb (d + 1) (.exB t φ) = true) :
    IsRelSigmaKb (d + 1) φ = true := by
  rw [isRelSigmaKb_exB_succ_eq] at h; exact h

private theorem isRelPiKb_relDualNegK_sipserSubGate_false :
    ∀ (rem : Nat), 1 ≤ rem →
      ∀ (nextIdx : Nat) {ctx c₂ : Nat}
        (tRoot : RelPV1Term ctx) (args : Fin (nextIdx + 2) → RelPV1Term ctx)
        (σ : Fin ctx → RelPV1Term c₂),
      IsRelPiKb rem (relDualNegK ((sipserSubGate nextIdx rem true tRoot args).subst σ)) = false ∧
      IsRelSigmaKb rem (relDualNegK ((sipserSubGate nextIdx rem false tRoot args).subst σ)) = false
  | 0, h1, _, _, _, _, _, _ => by omega
  | 1, _, nextIdx, _, _, tRoot, args, σ => by
      refine ⟨?_, ?_⟩
      · simp [sipserSubGate, RelBussForm.subst, relDualNegK, IsRelPiKb, relSigmaPiPair, IsRelPi1b]
      · simp [sipserSubGate, RelBussForm.subst, relDualNegK, IsRelSigmaKb, relSigmaPiPair,
          IsRelSigma1b]
  | k + 2, _, nextIdx, _, _, tRoot, args, σ => by
      refine ⟨?_, ?_⟩
      · simp only [sipserSubGate, Bool.true_eq_false, ↓reduceIte, RelBussForm.subst, relDualNegK]
        change IsRelSigmaKb (k + 1) _ = false
        exact (isRelPiKb_relDualNegK_sipserSubGate_false (k + 1) (by omega) (nextIdx + 1)
          (tRoot.rename Fin.succ)
          (Fin.snoc (fun j => (args j).rename Fin.succ) (RelPV1Term.var 0))
          (liftRelSubst σ)).2
      · simp only [sipserSubGate, Bool.false_eq_true, ↓reduceIte, RelBussForm.subst, relDualNegK]
        change IsRelPiKb (k + 1) _ = false
        exact (isRelPiKb_relDualNegK_sipserSubGate_false (k + 1) (by omega) (nextIdx + 1)
          (tRoot.rename Fin.succ)
          (Fin.snoc (fun j => (args j).rename Fin.succ) (RelPV1Term.var 0))
          (liftRelSubst σ)).1

/-- Inner negated Sipser gate body appearing under the column quantifier in `shape6Form`. -/
def shape6Body (i ctx : Nat) (x : Fin ctx) (z c : RelPV1Term ctx) : RelBussForm ctx :=
  relDualNegK ((sipserSubGate 0 (i - 1) true
      (RelPV1Term.var (ctx := 3) 2) (relVec2 (.var 1) (.var 0))).subst
    (Fin.cases c (Fin.cases z (fun _ => .var x))))

/-- Tail shape 6 (`∀ c ≤ W_2(x), shape6Body x z c`) in `maxSipserForm i`. -/
def shape6Form (i ctx : Nat) (x : Fin ctx) (z : RelPV1Term ctx) : RelBussForm ctx :=
  .allB (iterDblTerm 2 (.var x)) (shape6Body i (ctx + 1) x.succ (z.rename Fin.succ) (.var 0))

/-- Tail shape 5 (`z ≠ 0 ∧ shape6Form x z`) in `maxSipserForm i`. -/
def shape5Form (i ctx : Nat) (x : Fin ctx) (z : RelPV1Term ctx) : RelBussForm ctx :=
  .conj (.neg (.eq z relZeroTerm)) (shape6Form i ctx x z)

/-- Tail shape 4 (`u + 1 ≤ z → shape5Form x z`) in `maxSipserForm i`. -/
def shape4Form (i ctx : Nat) (x : Fin ctx) (u z : RelPV1Term ctx) : RelBussForm ctx :=
  .impl (.le (relSuccTerm u) z) (shape5Form i ctx x z)

/-- Tail shape 3 (`∀ z ≤ x, shape4Form x u z`) in `maxSipserForm i`. -/
def shape3Form (i ctx : Nat) (x : Fin ctx) (u : RelPV1Term ctx) : RelBussForm ctx :=
  .allB (.var x) (shape4Form i (ctx + 1) x.succ (u.rename Fin.succ) (.var 0))

/-- Tail shape 2 (`maxSipserGuard u ∧ shape3Form x u`) in `maxSipserForm i`. -/
def shape2Form (i ctx : Nat) (x : Fin ctx) (u : RelPV1Term ctx) : RelBussForm ctx :=
  .conj ((maxSipserGuard i).subst (Fin.cases u (fun _ => .var x))) (shape3Form i ctx x u)

/-- Tail shape 1 (`(maxSipserForm i).rename (fun _ => x)`). -/
def shape1Form (i ctx : Nat) (x : Fin ctx) : RelBussForm ctx :=
  (maxSipserForm i).rename (fun _ => x)

private theorem shape6Body_rename {i c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x : Fin c₁) (z c : RelPV1Term c₁) :
    (shape6Body i c₁ x z c).rename r = shape6Body i c₂ (r x) (z.rename r) (c.rename r) := by
  simp only [shape6Body, relDualNegK_rename, relBussForm_rename_subst]
  congr 2; funext j; cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases <;> rfl

private theorem shape6Form_rename {i c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x : Fin c₁) (z : RelPV1Term c₁) :
    (shape6Form i c₁ x z).rename r = shape6Form i c₂ (r x) (z.rename r) := by
  simp only [shape6Form, RelBussForm.rename, iterDblTerm_rename, shape6Body_rename]
  have hrz : (z.rename Fin.succ).rename (liftRen r) = (z.rename r).rename Fin.succ := by
    rw [relPV1Term_rename_rename, relPV1Term_rename_rename]; rfl
  rw [hrz]; rfl

private theorem shape5Form_rename {i c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x : Fin c₁) (z : RelPV1Term c₁) :
    (shape5Form i c₁ x z).rename r = shape5Form i c₂ (r x) (z.rename r) := by
  simp only [shape5Form, RelBussForm.rename, relZeroTerm_rename_loc, shape6Form_rename]

private theorem shape4Form_rename {i c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x : Fin c₁) (u z : RelPV1Term c₁) :
    (shape4Form i c₁ x u z).rename r = shape4Form i c₂ (r x) (u.rename r) (z.rename r) := by
  simp only [shape4Form, RelBussForm.rename, BussHierarchyArbitraryLevel.relSuccTerm_rename,
    shape5Form_rename]

private theorem shape3Form_rename {i c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x : Fin c₁) (u : RelPV1Term c₁) :
    (shape3Form i c₁ x u).rename r = shape3Form i c₂ (r x) (u.rename r) := by
  simp only [shape3Form, RelBussForm.rename, shape4Form_rename]
  have hru : (u.rename Fin.succ).rename (liftRen r) = (u.rename r).rename Fin.succ := by
    rw [relPV1Term_rename_rename, relPV1Term_rename_rename]; rfl
  rw [hru]; rfl

private theorem shape2Form_rename {i c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (x : Fin c₁) (u : RelPV1Term c₁) :
    (shape2Form i c₁ x u).rename r = shape2Form i c₂ (r x) (u.rename r) := by
  simp only [shape2Form, RelBussForm.rename, shape3Form_rename, relBussForm_rename_subst]
  congr 2; funext j; cases j using Fin.cases <;> rfl

private theorem shape1Form_rename {i c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (x : Fin c₁) :
    (shape1Form i c₁ x).rename r = shape1Form i c₂ (r x) := by
  simp only [shape1Form, relBussForm_rename_rename]

private theorem shape1Form_eq_exB {i ctx : Nat} (x : Fin ctx) :
    shape1Form i ctx x =
      .exB (.var x)
        (.conj ((maxSipserGuard i).rename (liftRen (fun _ => x)))
          (.allB (.var x.succ)
            (.impl (.le (relSuccTerm (.var 1)) (.var 0))
              (relDualNegK (((maxSipserGuard i).rename relShift1Ren).rename
                (liftRen (liftRen (fun _ => x)))))))) := by
  simp only [shape1Form, maxSipserForm, relMaxWitnessForm_i, RelBussForm.rename,
    RelPV1Term.rename, BussHierarchyArbitraryLevel.relSuccTerm_rename, relDualNegK_rename]
  rfl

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

private theorem shape1_body_substOne {i ctx : Nat} (x : Fin ctx) (u : RelPV1Term ctx) :
    (RelBussForm.conj ((maxSipserGuard i).rename (liftRen (fun _ => x)))
      (.allB (.var x.succ)
        (.impl (.le (relSuccTerm (.var 1)) (.var 0))
          (relDualNegK (((maxSipserGuard i).rename relShift1Ren).rename
            (liftRen (liftRen (fun _ => x)))))))).subst (relSubstOne u) =
      shape2Form i ctx x u := by
  have hL : ((maxSipserGuard i).rename (liftRen (fun _ => x))).subst (relSubstOne u) =
      (maxSipserGuard i).subst (Fin.cases u (fun _ => .var x)) := by
    rw [relBussForm_subst_rename]
    congr 1; funext j; cases j using Fin.cases <;> rfl
  have hSub : ((relDualNegK (((maxSipserGuard i).rename relShift1Ren).rename
      (liftRen (liftRen (fun _ => x))))).subst (liftRelSubst (relSubstOne u))) =
      .conj (.neg (.eq (.var 0) relZeroTerm))
        (.allB (iterDblTerm 2 (.var x.succ))
          (relDualNegK ((sipserSubGate 0 (i - 1) true
              (RelPV1Term.var (ctx := 3) 2) (relVec2 (.var 1) (.var 0))).subst
            (Fin.cases (.var 0) (Fin.cases (.var 1) (fun _ => .var x.succ.succ)))))) := by
    rw [relDualNegK_subst, relBussForm_rename_rename, relBussForm_subst_rename]
    have hs : ((maxSipserGuard i).subst (fun j =>
        liftRelSubst (relSubstOne u)
          (liftRen (liftRen (fun _ => x)) (relShift1Ren j)))) =
        (maxSipserGuard i).subst (Fin.cases (.var 0) (fun _ => .var x.succ)) := by
      congr 1; funext j; cases j using Fin.cases <;> rfl
    rw [hs]
    simp only [maxSipserGuard, sipserSigmaForm, RelBussForm.subst, relDualNegK,
      relZeroTerm_subst_loc]
    congr 1
    simp only [RelBussForm.subst, iterDblTerm_subst_loc, RelPV1Term.subst, Fin.cases_succ,
      relDualNegK_subst]
    congr 1
    exact congrArg
      (fun (s : Fin 3 → RelPV1Term (ctx + 2)) => relDualNegK ((sipserSubGate 0 (i - 1) true
          (RelPV1Term.var (ctx := 3) 2) (relVec2 (.var 1) (.var 0))).subst s))
      (by funext j; cases j using Fin.cases with
        | zero => rfl
        | succ k => cases k using Fin.cases <;> rfl)
  have hAllB : (RelBussForm.allB (.var x.succ)
      (.impl (.le (relSuccTerm (.var 1)) (.var 0))
        (relDualNegK (((maxSipserGuard i).rename relShift1Ren).rename
          (liftRen (liftRen (fun _ => x))))))).subst (relSubstOne u) =
      shape3Form i ctx x u := by
    simp only [RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_succ,
      relSuccTerm_subst_loc, Fin.cases_zero]
    change RelBussForm.allB (.var x) (.impl (.le (relSuccTerm (u.rename Fin.succ)) (.var 0)) _) =
      shape3Form i ctx x u
    rw [hSub]; rfl
  change RelBussForm.conj
      (((maxSipserGuard i).rename (liftRen (fun _ => x))).subst (relSubstOne u))
      ((RelBussForm.allB (.var x.succ)
        (.impl (.le (relSuccTerm (.var 1)) (.var 0))
          (relDualNegK (((maxSipserGuard i).rename relShift1Ren).rename
            (liftRen (liftRen (fun _ => x))))))).subst (relSubstOne u)) =
    RelBussForm.conj ((maxSipserGuard i).subst (Fin.cases u (fun _ => .var x)))
      (shape3Form i ctx x u)
  rw [hL, hAllB]

/-- Every `shape6Body` lies in `Σ^b_{d+1}(α)`. -/
theorem isRelSigmaKb_shape6Body {d ctx : Nat} (x : Fin ctx) (z c : RelPV1Term ctx) :
    IsRelSigmaKb (d + 1) (shape6Body (d + 1) ctx x z c) = true := by
  dsimp only [shape6Body]
  simp only [Nat.add_sub_cancel]
  cases d with
  | zero =>
      simp [sipserSubGate, RelBussForm.subst, relDualNegK, IsRelSigmaKb, relSigmaPiPair,
        IsRelSigma1b, IsRelSigma0b]
  | succ e =>
      have hPi : IsRelPiKb (e + 1)
          ((sipserSubGate 0 (e + 1) true (RelPV1Term.var (ctx := 3) 2)
              (relVec2 (.var 1) (.var 0))).subst
            (Fin.cases c (Fin.cases z (fun _ => .var x)))) = true := by
        rw [isRelPiKb_subst]
        exact (sipserSubGate_class (e + 1) 0 true
          (RelPV1Term.var (ctx := 3) 2) (relVec2 (.var 1) (.var 0))).2.1 (Nat.succ_pos e) rfl |>.1
      exact isRelSigmaKb_step (isRelSigmaKb_relDualNegK hPi)

/-- `shape6Form` never belongs to `Σ^b_{d+1}(α)`. -/
theorem isRelSigmaKb_shape6_false {d ctx : Nat} (x : Fin ctx) (z : RelPV1Term ctx) :
    IsRelSigmaKb (d + 1) (shape6Form (d + 1) ctx x z) = false := by
  dsimp only [shape6Form, shape6Body]
  simp only [Nat.add_sub_cancel]
  cases d with
  | zero => rfl
  | succ e =>
      change IsRelPiKb (e + 1) _ = false
      exact (isRelPiKb_relDualNegK_sipserSubGate_false (e + 1) (Nat.succ_pos e) 0 _ _ _).1

/-- `shape5Form` never belongs to `Σ^b_{d+1}(α)`. -/
theorem isRelSigmaKb_shape5_false {d ctx : Nat} (x : Fin ctx) (z : RelPV1Term ctx) :
    IsRelSigmaKb (d + 1) (shape5Form (d + 1) ctx x z) = false := by
  simp [shape5Form, isRelSigmaKb_conj_eq, isRelSigmaKb_shape6_false]

/-- `shape4Form` never belongs to `Σ^b_{d+1}(α)`. -/
theorem isRelSigmaKb_shape4_false {d ctx : Nat} (x : Fin ctx) (u z : RelPV1Term ctx) :
    IsRelSigmaKb (d + 1) (shape4Form (d + 1) ctx x u z) = false := by
  simp [shape4Form, isRelSigmaKb_impl_eq, isRelSigmaKb_shape5_false]

/-- `shape3Form` never belongs to `Σ^b_{d+1}(α)`. -/
theorem isRelSigmaKb_shape3_false {d ctx : Nat} (x : Fin ctx) (u : RelPV1Term ctx) :
    IsRelSigmaKb (d + 1) (shape3Form (d + 1) ctx x u) = false := by
  dsimp only [shape3Form, shape4Form, shape5Form, shape6Form, shape6Body]
  simp only [Nat.add_sub_cancel]
  cases d with
  | zero => rfl
  | succ e =>
      change IsRelPiKb (e + 1) _ = false
      cases e with
      | zero =>
          simp [IsRelPiKb, relSigmaPiPair, IsRelPi1b, sipserSubGate, RelBussForm.subst, relDualNegK]
      | succ f =>
          simp only [isRelPiKb_impl_succ2, isRelPiKb_conj_eq, isRelPiKb_allB_succ_eq]
          have hfalse := (isRelPiKb_relDualNegK_sipserSubGate_false (f + 2) (by omega) 0
            (RelPV1Term.var (ctx := 3) 2) (relVec2 (.var 1) (.var 0))
            (Fin.cases (.var 0) (Fin.cases (.var 1) (fun _ => .var x.succ.succ)))).1
          simp [RelPV1Term.rename, hfalse]

/-- `shape2Form` never belongs to `Σ^b_{d+1}(α)`. -/
theorem isRelSigmaKb_shape2_false {d ctx : Nat} (x : Fin ctx) (u : RelPV1Term ctx) :
    IsRelSigmaKb (d + 1) (shape2Form (d + 1) ctx x u) = false := by
  simp [shape2Form, isRelSigmaKb_conj_eq, isRelSigmaKb_shape3_false]

/-- Row bridge: if `maxSipserGuard (d + 1)` holds at `u ≤ 2 ^ m - 1` under `witnessEnv st.queried`,
then `eval u ≤ st.T_rows`. -/
theorem maxSipserGuard_true_implies_le_T_rows
    {d m B : Nat} (hm : 6 ≤ m) (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (survEmbed : Fin (2 ^ m) → Fin B → Fin (2 ^ (4 * m)))
    (hBridge : ∀ (y : Fin (2 ^ m * B) → Bool) (row : Fin (2 ^ m)) (col : Fin (2 ^ (4 * m))),
      evalSipserSubGate (refOracle dec y) 0 d true (2 ^ m - 1) (vec2 row.1 col.1) =
        match List.find? (fun pos => decide (survEmbed row pos = col)) (List.finRange B) with
        | some pos => y (joinBlockIdx row pos)
        | none => false)
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) (x : Fin ctx) (u : RelPV1Term ctx)
    (hx : ρ x = 2 ^ m - 1)
    (hle : evalRelTerm (refOracle dec (witnessEnv st.queried)) ρ u ≤ 2 ^ m - 1)
    (hsat : RelSat (refOracle dec (witnessEnv st.queried)) ρ
      ((maxSipserGuard (d + 1)).subst (Fin.cases u (fun _ => .var x)))) :
    evalRelTerm (refOracle dec (witnessEnv st.queried)) ρ u ≤ st.T_rows := by
  let α := refOracle dec (witnessEnv st.queried)
  let uVal := evalRelTerm α ρ u
  rw [relSat_subst] at hsat
  have hce : (fun j : Fin 2 => evalRelTerm α ρ (Fin.cases u (fun _ => .var x) j)) =
      consEnv uVal (fun _ => 2 ^ m - 1) := by
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ k => simp [Fin.eq_zero k, evalRelTerm, hx]; rfl
  rw [hce] at hsat
  dsimp only [maxSipserGuard, RelSat] at hsat
  rcases hsat with h0 | hsig
  · simp only [evalRelTerm, evalRelTerm_zero, consEnv_zero] at h0
    have hu0 : uVal = 0 := h0
    change uVal ≤ st.T_rows
    rw [hu0]
    exact Nat.zero_le _
  · dsimp only [sipserSigmaForm, RelSat] at hsig
    rcases hsig with ⟨c, hc, hgate⟩
    have hc_bd : c < 2 ^ (4 * m) := by
      have hid := evalRelTerm_iterDblTerm α (consEnv uVal (fun _ => 2 ^ m - 1))
        (RelPV1Term.var (ctx := 2) 1) (m := m) (by omega) rfl 2
      rw [show (2 ^ 2 * m) = 4 * m by omega] at hid
      rw [hid] at hc
      have hpos : 0 < 2 ^ (4 * m) := Nat.two_pow_pos _
      omega
    have hu_bd : uVal < 2 ^ m := by
      have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
      have hu_le : uVal ≤ 2 ^ m - 1 := hle
      omega
    have hv2 : evalRelTerm α (consEnv c (consEnv uVal (fun (_ : Fin 1) => 2 ^ m - 1)))
        (RelPV1Term.var (ctx := 3) 2) = 2 ^ m - 1 := rfl
    have hiff := relSat_sipserSubGate_iff α d 0 true
      (consEnv c (consEnv uVal (fun (_ : Fin 1) => 2 ^ m - 1)))
      (RelPV1Term.var (ctx := 3) 2)
      (relVec2 (RelPV1Term.var (ctx := 3) 1) (RelPV1Term.var (ctx := 3) 0)) (by omega) hv2
    have hev : evalSipserSubGate α 0 d true (2 ^ m - 1) (vec2 uVal c) = true := by
      have h1 := hiff.mp hgate
      have hargs : (fun j : Fin 2 =>
          evalRelTerm α (consEnv c (consEnv uVal (fun (_ : Fin 1) => 2 ^ m - 1)))
            (relVec2 (RelPV1Term.var (ctx := 3) 1) (RelPV1Term.var (ctx := 3) 0) j)) =
          vec2 uVal c := by
        funext j; fin_cases j <;> rfl
      simpa [hargs] using h1
    have hbr := hBridge (witnessEnv st.queried) ⟨uVal, hu_bd⟩ ⟨c, hc_bd⟩
    rw [hev] at hbr
    cases hf : List.find?
        (fun pos => decide (survEmbed ⟨uVal, hu_bd⟩ pos = ⟨c, hc_bd⟩))
        (List.finRange B) with
    | none => rw [hf] at hbr; cases hbr
    | some pos =>
        rw [hf] at hbr
        have htrue : st.queried.lookup (joinBlockIdx ⟨uVal, hu_bd⟩ pos) = some true := by
          dsimp only [witnessEnv] at hbr
          cases hl : st.queried.lookup (joinBlockIdx ⟨uVal, hu_bd⟩ pos) with
          | none => rw [hl] at hbr; cases hbr
          | some b => cases b with
            | false => rw [hl] at hbr; cases hbr
            | true => rfl
        by_contra hgt
        have hlt : st.T_rows < uVal := Nat.lt_of_not_le hgt
        exact st.hInactive ⟨uVal, hu_bd⟩ hlt pos htrue

/-- Column bridge: for any active row `1 ≤ zv ≤ st.T_rows`, picking `col := survEmbed zv pos`
from `st.hActive` locks `shape6Body` false for every `y` extending `st.queried`. -/
theorem shape6Body_lockedFalse_of_active
    {d m B : Nat} (hm : 6 ≤ m) (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (survEmbed : Fin (2 ^ m) → Fin B → Fin (2 ^ (4 * m)))
    (hSurvInj : ∀ row, Function.Injective (survEmbed row))
    (hBridge : ∀ (y : Fin (2 ^ m * B) → Bool) (row : Fin (2 ^ m)) (col : Fin (2 ^ (4 * m))),
      evalSipserSubGate (refOracle dec y) 0 d true (2 ^ m - 1) (vec2 row.1 col.1) =
        match List.find? (fun pos => decide (survEmbed row pos = col)) (List.finRange B) with
        | some pos => y (joinBlockIdx row pos)
        | none => false)
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) (x : Fin ctx) (z : RelPV1Term ctx)
    (hx : ρ x = 2 ^ m - 1)
    {zv : Nat} (hz1 : 1 ≤ zv) (hzT : zv ≤ st.T_rows) (hz2 : zv < 2 ^ m)
    (hzLock : LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) :
    ∃ _ : Fin B, ∃ cVal : Nat,
      cVal ≤ 2 ^ (4 * m) - 1 ∧
      ∀ y : Fin (2 ^ m * B) → Bool, EnvMatch st.queried y →
        ¬ RelSat (refOracle dec y) (consEnv cVal ρ)
          (shape6Body (d + 1) (ctx + 1) x.succ (z.rename Fin.succ) (.var 0)) := by
  obtain ⟨pos, hpos⟩ := st.hActive ⟨zv, hz2⟩ hz1 hzT
  let col : Fin (2 ^ (4 * m)) := survEmbed ⟨zv, hz2⟩ pos
  refine ⟨pos, col.1, ?_, fun y hy hsat => ?_⟩
  · have := col.2; omega
  · have hypos : y (joinBlockIdx ⟨zv, hz2⟩ pos) = true := hy _ true hpos
    have hz_eq : evalRelTerm (refOracle dec y) ρ z = zv := by
      have h := hzLock y hy
      simp only [RelSat, evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ] at h
      exact h.symm
    have hsat' : ¬ RelSat (refOracle dec y)
        (consEnv col.1 (consEnv zv (fun _ => 2 ^ m - 1)))
        (sipserSubGate 0 d true
          (RelPV1Term.var (ctx := 3) 2) (relVec2 (.var 1) (.var 0))) := by
      dsimp only [shape6Body] at hsat
      simp only [Nat.add_sub_cancel] at hsat
      rw [relSat_relDualNegK_iff, relSat_subst] at hsat
      have hce : (fun j : Fin 3 =>
          evalRelTerm (refOracle dec y) (consEnv col.1 ρ)
            (Fin.cases (.var 0) (Fin.cases (z.rename Fin.succ) (fun _ => .var x.succ)) j)) =
          consEnv col.1 (consEnv zv (fun _ => 2 ^ m - 1)) := by
        funext j; cases j using Fin.cases with
        | zero => rfl
        | succ k => cases k using Fin.cases with
          | zero => simp [evalRelTerm_rename, consEnv_succ, hz_eq]
          | succ _ => simp [evalRelTerm, consEnv_succ, hx]; rfl
      rwa [hce] at hsat
    apply hsat'
    have hiff := relSat_sipserSubGate_iff (refOracle dec y) d 0 true
      (consEnv col.1 (consEnv zv (fun (_ : Fin 1) => 2 ^ m - 1)))
      (RelPV1Term.var (ctx := 3) 2)
      (relVec2 (RelPV1Term.var (ctx := 3) 1) (RelPV1Term.var (ctx := 3) 0))
      (m := m) (by omega) rfl
    apply hiff.mpr
    have hargs : (fun j : Fin 2 =>
        evalRelTerm (refOracle dec y)
          (consEnv col.1 (consEnv zv (fun (_ : Fin 1) => 2 ^ m - 1)))
          (relVec2 (RelPV1Term.var (ctx := 3) 1) (RelPV1Term.var (ctx := 3) 0) j)) =
        vec2 zv col.1 := by
      funext j; fin_cases j <;> rfl
    rw [hargs, hBridge y ⟨zv, hz2⟩ col]
    have hfind : List.find?
        (fun p => decide (survEmbed ⟨zv, hz2⟩ p = col)) (List.finRange B) = some pos := by
      have hpred : ∀ p : Fin B,
          decide (survEmbed ⟨zv, hz2⟩ p = col) = decide (p = pos) := fun p => by
        by_cases hp : p = pos
        · subst hp; simp [col]
        · have hne : survEmbed ⟨zv, hz2⟩ p ≠ col := fun h => hp (hSurvInj ⟨zv, hz2⟩ h)
          simp [hp, hne]
      have hfind_gen : ∀ l : List (Fin B), pos ∈ l →
          List.find? (fun p => decide (survEmbed ⟨zv, hz2⟩ p = col)) l = some pos := by
        intro l hm
        induction l with
        | nil => cases hm
        | cons a l ih =>
            dsimp only [List.find?]
            rw [hpred a]
            by_cases ha : a = pos
            · simp [ha]
            · simp [ha]
              exact ih (by rcases List.mem_cons.mp hm with rfl | hm' <;>
                [exact absurd rfl ha; exact hm'])
      exact hfind_gen (List.finRange B) (List.mem_finRange pos)
    simpa only [hfind] using hypos

/-- RHS formula invariant for `Δ`: every formula in `Δ` is either an `IsRelSigmaKb (d + 1)` formula
currently false under `witnessEnv st.queried`, or one of the 6 disjoint `maxSipserForm` tail shapes. -/
inductive DeltaFormulaOK {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) : RelBussForm ctx → Prop
  | isSigma {δ : RelBussForm ctx} : IsRelSigmaKb (d + 1) δ = true →
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ δ →
      DeltaFormulaOK dec st ρ δ
  | shape1 {x : Fin ctx} : ρ x = 2 ^ m - 1 →
      DeltaFormulaOK dec st ρ (shape1Form (d + 1) ctx x)
  | shape2 {x : Fin ctx} {u : RelPV1Term ctx} : ρ x = 2 ^ m - 1 →
      (∃ uv ≤ 2 ^ m - 1,
        LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ))) →
      DeltaFormulaOK dec st ρ (shape2Form (d + 1) ctx x u)
  | shape3 {x : Fin ctx} {u : RelPV1Term ctx} : ρ x = 2 ^ m - 1 →
      (∃ uv ≤ st.T_rows,
        LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ))) →
      DeltaFormulaOK dec st ρ (shape3Form (d + 1) ctx x u)
  | shape4 {x : Fin ctx} {u z : RelPV1Term ctx} : ρ x = 2 ^ m - 1 →
      (∃ uv zv, uv ≤ st.T_rows ∧ 1 ≤ zv ∧ zv ≤ st.T_rows ∧ uv < zv ∧
        LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ)) ∧
        LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) →
      DeltaFormulaOK dec st ρ (shape4Form (d + 1) ctx x u z)
  | shape5 {x : Fin ctx} {z : RelPV1Term ctx} : ρ x = 2 ^ m - 1 →
      (∃ zv, 1 ≤ zv ∧ zv ≤ st.T_rows ∧
        LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) →
      DeltaFormulaOK dec st ρ (shape5Form (d + 1) ctx x z)
  | shape6 {x : Fin ctx} {z : RelPV1Term ctx} : ρ x = 2 ^ m - 1 →
      (∃ zv, 1 ≤ zv ∧ zv ≤ st.T_rows ∧
        LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) →
      DeltaFormulaOK dec st ρ (shape6Form (d + 1) ctx x z)

/-- Eliminator for `DeltaFormulaOK` on `.neg φ`. -/
theorem deltaFormulaOK_neg {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {φ : RelBussForm ctx}
    (h : DeltaFormulaOK (d := d) dec st ρ (.neg φ)) :
    IsRelSigmaKb (d + 1) (.neg φ) = true ∧
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.neg φ) := by
  generalize heq : RelBussForm.neg φ = γ at h
  cases h with
  | isSigma hs hnot => subst heq; exact ⟨hs, hnot⟩
  | shape1 => rw [shape1Form_eq_exB] at heq; cases heq
  | shape2 => dsimp only [shape2Form] at heq; cases heq
  | shape3 => dsimp only [shape3Form] at heq; cases heq
  | shape4 => dsimp only [shape4Form] at heq; cases heq
  | shape5 => dsimp only [shape5Form] at heq; cases heq
  | shape6 => dsimp only [shape6Form] at heq; cases heq

/-- Eliminator for `DeltaFormulaOK` on `.disj φ ψ`. -/
theorem deltaFormulaOK_disj {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {φ ψ : RelBussForm ctx}
    (h : DeltaFormulaOK (d := d) dec st ρ (.disj φ ψ)) :
    IsRelSigmaKb (d + 1) (.disj φ ψ) = true ∧
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.disj φ ψ) := by
  generalize heq : RelBussForm.disj φ ψ = γ at h
  cases h with
  | isSigma hs hnot => subst heq; exact ⟨hs, hnot⟩
  | shape1 => rw [shape1Form_eq_exB] at heq; cases heq
  | shape2 => dsimp only [shape2Form] at heq; cases heq
  | shape3 => dsimp only [shape3Form] at heq; cases heq
  | shape4 => dsimp only [shape4Form] at heq; cases heq
  | shape5 => dsimp only [shape5Form] at heq; cases heq
  | shape6 => dsimp only [shape6Form] at heq; cases heq

/-- Eliminator for `DeltaFormulaOK` on `.exSharp t φ`. -/
theorem deltaFormulaOK_exSharp {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (h : DeltaFormulaOK (d := d) dec st ρ (.exSharp t φ)) :
    IsRelSigmaKb (d + 1) (.exSharp t φ) = true ∧
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.exSharp t φ) := by
  generalize heq : RelBussForm.exSharp t φ = γ at h
  cases h with
  | isSigma hs hnot => subst heq; exact ⟨hs, hnot⟩
  | shape1 => rw [shape1Form_eq_exB] at heq; cases heq
  | shape2 => dsimp only [shape2Form] at heq; cases heq
  | shape3 => dsimp only [shape3Form] at heq; cases heq
  | shape4 => dsimp only [shape4Form] at heq; cases heq
  | shape5 => dsimp only [shape5Form] at heq; cases heq
  | shape6 => dsimp only [shape6Form] at heq; cases heq

/-- Eliminator for `DeltaFormulaOK` on `.allSharp t φ`. -/
theorem deltaFormulaOK_allSharp {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (h : DeltaFormulaOK (d := d) dec st ρ (.allSharp t φ)) :
    IsRelSigmaKb (d + 1) (.allSharp t φ) = true ∧
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.allSharp t φ) := by
  generalize heq : RelBussForm.allSharp t φ = γ at h
  cases h with
  | isSigma hs hnot => subst heq; exact ⟨hs, hnot⟩
  | shape1 => rw [shape1Form_eq_exB] at heq; cases heq
  | shape2 => dsimp only [shape2Form] at heq; cases heq
  | shape3 => dsimp only [shape3Form] at heq; cases heq
  | shape4 => dsimp only [shape4Form] at heq; cases heq
  | shape5 => dsimp only [shape5Form] at heq; cases heq
  | shape6 => dsimp only [shape6Form] at heq; cases heq

/-- Disjoint classification of `DeltaFormulaOK` on `.conj φ ψ` (`isSigma`, `shape2`, or `shape5`). -/
inductive ConjDeltaView {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) (φ ψ : RelBussForm ctx) : Prop
  | isSigma : IsRelSigmaKb (d + 1) (.conj φ ψ) = true →
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.conj φ ψ) →
      ConjDeltaView dec st ρ φ ψ
  | isShape2 (x : Fin ctx) (u : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      φ = (maxSipserGuard (d + 1)).subst (Fin.cases u (fun _ => .var x)) →
      ψ = shape3Form (d + 1) ctx x u →
      (∃ uv ≤ 2 ^ m - 1,
        LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ))) →
      ConjDeltaView dec st ρ φ ψ
  | isShape5 (x : Fin ctx) (z : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      φ = .neg (.eq z relZeroTerm) →
      ψ = shape6Form (d + 1) ctx x z →
      (∃ zv, 1 ≤ zv ∧ zv ≤ st.T_rows ∧
        LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) →
      ConjDeltaView dec st ρ φ ψ

/-- Extract `ConjDeltaView` from `DeltaFormulaOK` on `.conj φ ψ`. -/
theorem deltaFormulaOK_conj {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {φ ψ : RelBussForm ctx}
    (h : DeltaFormulaOK (d := d) dec st ρ (.conj φ ψ)) :
    ConjDeltaView (d := d) dec st ρ φ ψ := by
  generalize heq : RelBussForm.conj φ ψ = γ at h
  cases h with
  | isSigma hs hnot => subst heq; exact .isSigma hs hnot
  | shape1 => rw [shape1Form_eq_exB] at heq; cases heq
  | shape2 hx hu =>
      dsimp only [shape2Form] at heq
      cases heq
      exact .isShape2 _ _ hx rfl rfl hu
  | shape3 => dsimp only [shape3Form] at heq; cases heq
  | shape4 => dsimp only [shape4Form] at heq; cases heq
  | shape5 hx hz =>
      dsimp only [shape5Form] at heq
      cases heq
      exact .isShape5 _ _ hx rfl rfl hz
  | shape6 => dsimp only [shape6Form] at heq; cases heq

/-- Disjoint classification of `DeltaFormulaOK` on `.impl φ ψ` (`isSigma` or `shape4`). -/
inductive ImplDeltaView {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) (φ ψ : RelBussForm ctx) : Prop
  | isSigma : IsRelSigmaKb (d + 1) (.impl φ ψ) = true →
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.impl φ ψ) →
      ImplDeltaView dec st ρ φ ψ
  | isShape4 (x : Fin ctx) (u z : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      φ = .le (relSuccTerm u) z →
      ψ = shape5Form (d + 1) ctx x z →
      (∃ uv zv, uv ≤ st.T_rows ∧ 1 ≤ zv ∧ zv ≤ st.T_rows ∧ uv < zv ∧
        LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ)) ∧
        LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) →
      ImplDeltaView dec st ρ φ ψ

/-- Extract `ImplDeltaView` from `DeltaFormulaOK` on `.impl φ ψ`. -/
theorem deltaFormulaOK_impl {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {φ ψ : RelBussForm ctx}
    (h : DeltaFormulaOK (d := d) dec st ρ (.impl φ ψ)) :
    ImplDeltaView (d := d) dec st ρ φ ψ := by
  generalize heq : RelBussForm.impl φ ψ = γ at h
  cases h with
  | isSigma hs hnot => subst heq; exact .isSigma hs hnot
  | shape1 => rw [shape1Form_eq_exB] at heq; cases heq
  | shape2 => dsimp only [shape2Form] at heq; cases heq
  | shape3 => dsimp only [shape3Form] at heq; cases heq
  | shape4 hx huv =>
      dsimp only [shape4Form] at heq
      cases heq
      exact .isShape4 _ _ _ hx rfl rfl huv
  | shape5 => dsimp only [shape5Form] at heq; cases heq
  | shape6 => dsimp only [shape6Form] at heq; cases heq

/-- Disjoint classification of `DeltaFormulaOK` on `.exB t φ` (`isSigma` or `shape1`). -/
inductive ExBDeltaView {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) : Prop
  | isSigma : IsRelSigmaKb (d + 1) (.exB t φ) = true →
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.exB t φ) →
      ExBDeltaView dec st ρ t φ
  | isShape1 (x : Fin ctx) : ρ x = 2 ^ m - 1 →
      t = .var x →
      (∀ u : RelPV1Term ctx, φ.subst (relSubstOne u) = shape2Form (d + 1) ctx x u) →
      ExBDeltaView dec st ρ t φ

/-- Extract `ExBDeltaView` from `DeltaFormulaOK` on `.exB t φ`. -/
theorem deltaFormulaOK_exB {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (h : DeltaFormulaOK (d := d) dec st ρ (.exB t φ)) :
    ExBDeltaView (d := d) dec st ρ t φ := by
  generalize heq : RelBussForm.exB t φ = γ at h
  cases h with
  | isSigma hs hnot => subst heq; exact .isSigma hs hnot
  | @shape1 x hx =>
      rw [shape1Form_eq_exB] at heq
      cases heq
      exact .isShape1 x hx rfl (fun u => shape1_body_substOne x u)
  | shape2 => dsimp only [shape2Form] at heq; cases heq
  | shape3 => dsimp only [shape3Form] at heq; cases heq
  | shape4 => dsimp only [shape4Form] at heq; cases heq
  | shape5 => dsimp only [shape5Form] at heq; cases heq
  | shape6 => dsimp only [shape6Form] at heq; cases heq

/-- Disjoint classification of `DeltaFormulaOK` on `.allB t φ` (`isSigma`, `shape3`, or `shape6`). -/
inductive AllBDeltaView {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) : Prop
  | isSigma : IsRelSigmaKb (d + 1) (.allB t φ) = true →
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.allB t φ) →
      AllBDeltaView dec st ρ t φ
  | isShape3 (x : Fin ctx) (u : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      t = .var x →
      φ = shape4Form (d + 1) (ctx + 1) x.succ (u.rename Fin.succ) (.var 0) →
      (∃ uv ≤ st.T_rows,
        LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ))) →
      AllBDeltaView dec st ρ t φ
  | isShape6 (x : Fin ctx) (z : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      t = iterDblTerm 2 (.var x) →
      φ = shape6Body (d + 1) (ctx + 1) x.succ (z.rename Fin.succ) (.var 0) →
      (∃ zv, 1 ≤ zv ∧ zv ≤ st.T_rows ∧
        LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) →
      AllBDeltaView dec st ρ t φ

/-- Extract `AllBDeltaView` from `DeltaFormulaOK` on `.allB t φ`. -/
theorem deltaFormulaOK_allB {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (h : DeltaFormulaOK (d := d) dec st ρ (.allB t φ)) :
    AllBDeltaView (d := d) dec st ρ t φ := by
  generalize heq : RelBussForm.allB t φ = γ at h
  cases h with
  | isSigma hs hnot => subst heq; exact .isSigma hs hnot
  | shape1 => rw [shape1Form_eq_exB] at heq; cases heq
  | shape2 => dsimp only [shape2Form] at heq; cases heq
  | shape3 hx hu =>
      dsimp only [shape3Form] at heq
      cases heq
      exact .isShape3 _ _ hx rfl rfl hu
  | shape4 => dsimp only [shape4Form] at heq; cases heq
  | shape5 => dsimp only [shape5Form] at heq; cases heq
  | shape6 hx hz =>
      dsimp only [shape6Form] at heq
      cases heq
      exact .isShape6 _ _ hx rfl rfl hz

/-- Preservation of `DeltaFormulaOK` across constant-`witnessEnv` DT evaluations. -/
theorem deltaFormulaOK_of_const_witnessEnv
    {d m B : Nat} {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))}
    {s₁ s₂ : AdvState m B} (hle : s₁.le s₂)
    (hw : witnessEnv s₂.queried = witnessEnv s₁.queried)
    {ctx : Nat} {ρ : Fin ctx → Nat} {δ : RelBussForm ctx}
    (hd : DeltaFormulaOK (d := d) dec s₁ ρ δ) :
    DeltaFormulaOK (d := d) dec s₂ ρ δ := by
  cases hd with
  | isSigma hs hnot => exact .isSigma hs (by rwa [hw])
  | shape1 hx => exact .shape1 hx
  | shape2 hx h =>
      rcases h with ⟨uv, huv, hl⟩
      exact .shape2 hx ⟨uv, huv, lockedTrue_mono hle hl⟩
  | shape3 hx h =>
      rcases h with ⟨uv, huv, hl⟩
      exact .shape3 hx ⟨uv, Nat.le_trans huv hle.1, lockedTrue_mono hle hl⟩
  | shape4 hx h =>
      rcases h with ⟨uv, zv, huv, hz1, hzT, hlt, hlu, hlz⟩
      exact .shape4 hx ⟨uv, zv, Nat.le_trans huv hle.1, hz1, Nat.le_trans hzT hle.1, hlt,
        lockedTrue_mono hle hlu, lockedTrue_mono hle hlz⟩
  | shape5 hx h =>
      rcases h with ⟨zv, hz1, hzT, hlz⟩
      exact .shape5 hx ⟨zv, hz1, Nat.le_trans hzT hle.1, lockedTrue_mono hle hlz⟩
  | shape6 hx h =>
      rcases h with ⟨zv, hz1, hzT, hlz⟩
      exact .shape6 hx ⟨zv, hz1, Nat.le_trans hzT hle.1, lockedTrue_mono hle hlz⟩

/-- Weakening `DeltaFormulaOK` under `.rename Fin.succ` into `consEnv v ρ`. -/
theorem deltaFormulaOK_rename_succ
    {d m B : Nat} {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))}
    {st : AdvState m B} {ctx : Nat} {v : Nat} {ρ : Fin ctx → Nat} {δ : RelBussForm ctx}
    (hd : DeltaFormulaOK (d := d) dec st ρ δ) :
    DeltaFormulaOK (d := d) dec st (consEnv v ρ) (δ.rename Fin.succ) := by
  have hLockRen : ∀ {w : Nat} {t : RelPV1Term ctx},
      LockedTrue dec st (consEnv w ρ) (.eq (.var 0) (t.rename Fin.succ)) →
      LockedTrue dec st (consEnv w (consEnv v ρ))
        (.eq (.var 0) ((t.rename Fin.succ).rename Fin.succ)) := by
    intro w t hl y hy
    have h0 := hl y hy
    simp only [RelSat, evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ] at h0 ⊢
    exact h0
  cases hd with
  | isSigma hs hnot =>
      refine .isSigma (by rw [isRelSigmaKb_rename]; exact hs) fun h => hnot ?_
      rw [relSat_rename] at h
      simpa only [consEnv_succ] using h
  | shape1 hx => rw [shape1Form_rename]; exact .shape1 (by simpa [consEnv_succ] using hx)
  | shape2 hx h =>
      rcases h with ⟨uv, huv, hl⟩
      rw [shape2Form_rename]
      exact .shape2 (by simpa [consEnv_succ] using hx) ⟨uv, huv, hLockRen hl⟩
  | shape3 hx h =>
      rcases h with ⟨uv, huv, hl⟩
      rw [shape3Form_rename]
      exact .shape3 (by simpa [consEnv_succ] using hx) ⟨uv, huv, hLockRen hl⟩
  | shape4 hx h =>
      rcases h with ⟨uv, zv, huv, hz1, hzT, hlt, hlu, hlz⟩
      rw [shape4Form_rename]
      exact .shape4 (by simpa [consEnv_succ] using hx)
        ⟨uv, zv, huv, hz1, hzT, hlt, hLockRen hlu, hLockRen hlz⟩
  | shape5 hx h =>
      rcases h with ⟨zv, hz1, hzT, hlz⟩
      rw [shape5Form_rename]
      exact .shape5 (by simpa [consEnv_succ] using hx) ⟨zv, hz1, hzT, hLockRen hlz⟩
  | shape6 hx h =>
      rcases h with ⟨zv, hz1, hzT, hlz⟩
      rw [shape6Form_rename]
      exact .shape6 (by simpa [consEnv_succ] using hx) ⟨zv, hz1, hzT, hLockRen hlz⟩

/-- List-level preservation of `DeltaFormulaOK` across constant-`witnessEnv` DT evaluations. -/
theorem deltaListOK_of_const_witnessEnv
    {d m B : Nat} {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))}
    {s₁ s₂ : AdvState m B} (hle : s₁.le s₂)
    (hw : witnessEnv s₂.queried = witnessEnv s₁.queried)
    {ctx : Nat} {ρ : Fin ctx → Nat} {Δ : List (RelBussForm ctx)}
    (hΔ : ∀ δ ∈ Δ, DeltaFormulaOK (d := d) dec s₁ ρ δ) :
    ∀ δ ∈ Δ, DeltaFormulaOK (d := d) dec s₂ ρ δ :=
  fun δ h => deltaFormulaOK_of_const_witnessEnv hle hw (hΔ δ h)

/-- Preservation of non-`Σ^b_{d+1}` `DeltaFormulaOK` shapes under arbitrary `s₁.le s₂`
(even when new rows are activated). -/
theorem deltaShape_preserved_of_advLe
    {d m B : Nat} {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))}
    {s₁ s₂ : AdvState m B} (hle : s₁.le s₂)
    {ctx : Nat} {ρ : Fin ctx → Nat} {δ : RelBussForm ctx}
    (hd : DeltaFormulaOK (d := d) dec s₁ ρ δ)
    (hsf : IsRelSigmaKb (d + 1) δ = false) :
    DeltaFormulaOK (d := d) dec s₂ ρ δ := by
  cases hd with
  | isSigma hs _ => rw [hs] at hsf; cases hsf
  | shape1 hx => exact .shape1 hx
  | shape2 hx h =>
      rcases h with ⟨uv, huv, hl⟩
      exact .shape2 hx ⟨uv, huv, lockedTrue_mono hle hl⟩
  | shape3 hx h =>
      rcases h with ⟨uv, huv, hl⟩
      exact .shape3 hx ⟨uv, Nat.le_trans huv hle.1, lockedTrue_mono hle hl⟩
  | shape4 hx h =>
      rcases h with ⟨uv, zv, huv, hz1, hzT, hlt, hlu, hlz⟩
      exact .shape4 hx ⟨uv, zv, Nat.le_trans huv hle.1, hz1, Nat.le_trans hzT hle.1, hlt,
        lockedTrue_mono hle hlu, lockedTrue_mono hle hlz⟩
  | shape5 hx h =>
      rcases h with ⟨zv, hz1, hzT, hlz⟩
      exact .shape5 hx ⟨zv, hz1, Nat.le_trans hzT hle.1, lockedTrue_mono hle hlz⟩
  | shape6 hx h =>
      rcases h with ⟨zv, hz1, hzT, hlz⟩
      exact .shape6 hx ⟨zv, hz1, Nat.le_trans hzT hle.1, lockedTrue_mono hle hlz⟩

/-! ## Section 4: Collapsed DT Locking & Range Helpers -/

/-- `OPV1Task d` verifying witnesses of a `Σ^b_{d+1}(α)` formula `A` under `P`. -/
def checkTask (d : Nat) {ctx : Nat} (A : RelBussForm ctx) (P : PolyBound) : OPV1Task d :=
  ⟨ctx + 1, relWitnessCheckOPV1_i d A, P.max ((relWitBoundPoly2 A).comp P)⟩

/-- `OPV1Task d` verifying witnesses of `relDualNegK φ` for `φ ∈ Π^b_d(α)` (`d ≥ 1`). -/
def dualNegCheckTask (d : Nat) {ctx : Nat} (φ : RelBussForm ctx) (P : PolyBound) : OPV1Task d :=
  match d with
  | 0 => checkTask 0 φ P
  | e + 1 => ⟨ctx + 1, (relWitnessCheckOPV1_i e (relDualNegK φ)).lift,
      P.max ((relWitBoundPoly2 (relDualNegK φ)).comp P)⟩

/-- Collect all `checkTask d A P` tasks for `Σ^b_{d+1}(α)` formulas appearing in list `L`. -/
def collectFormTasks (d : Nat) (P : PolyBound) {ctx : Nat}
    (L : List (RelBussForm ctx)) : List (OPV1Task d) :=
  L.filterMap fun A => if IsRelSigmaKb (d + 1) A then some (checkTask d A P) else none

/-- Membership lemma for `collectFormTasks`. -/
theorem mem_collectFormTasks {d : Nat} {P : PolyBound} {ctx : Nat}
    {L : List (RelBussForm ctx)} {A : RelBussForm ctx}
    (hm : A ∈ L) (hS : IsRelSigmaKb (d + 1) A = true) :
    checkTask d A P ∈ collectFormTasks d P L := by
  refine List.mem_filterMap.mpr ⟨A, hm, ?_⟩
  simp [hS]

/-- Bit-length polynomial bound for evaluating term `t` at environment `ρ` bounded by `P`. -/
theorem relTerm_bitLen_le_poly {m : Nat} (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (P : PolyBound) (hρ : maxBitLen ρ ≤ P.eval m) (t : RelPV1Term ctx) :
    bitLen (evalRelTerm α ρ t) ≤ ((relLenPoly t.toFunc).comp P).eval m := by
  rw [← evalRelPV1_termToFunc]
  exact Nat.le_trans (Nat.le_trans (relPV1_poly_bitLen α t.toFunc ρ)
    (PolyBound.eval_mono (relLenPoly t.toFunc) hρ))
    (PolyBound.le_eval_comp (relLenPoly t.toFunc) P m)

/-- Evaluate and lock a currently-true `Σ^b_{d+1}(α)` formula `A` using its collapsed DT in
`W.compileTask` without changing `T_rows` or `witnessEnv`. -/
noncomputable def lockSigmaFormula
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    (st : AdvState W.m W.B) {ctx : Nat} (ρ : Fin ctx → Nat)
    (P : PolyBound) (hρ : maxBitLen ρ ≤ P.eval W.m)
    (A : RelBussForm ctx) (hS : IsRelSigmaKb (d + 1) A = true)
    (hMem : checkTask d A P ∈ topOPVs)
    (hsat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ A) :
    { st' : AdvState W.m W.B //
      st.le st' ∧
      st'.T_rows = st.T_rows ∧
      witnessEnv st'.queried = witnessEnv st.queried ∧
      st'.queried.length ≤ st.queried.length + W.Hmax ∧
      LockedTrue W.dec st' ρ A } := by
  let task := checkTask d A P
  obtain ⟨w, hwLt, hwWit⟩ := Classical.indefiniteDescription _
    (relSat_implies_bounded_witnessBoolK (refOracle W.dec (witnessEnv st.queried)) A ρ hsat)
  have hxs : maxBitLen (consEnv w ρ) ≤ task.inMaxBLPoly.eval W.m := by
    rw [maxBitLen_consEnv]
    have hwBL : bitLen w ≤ (relWitBoundPoly2 A).eval (maxBitLen ρ) :=
      bitLen_le_iff_lt_two_pow.mpr hwLt
    have hcomp : (relWitBoundPoly2 A).eval (maxBitLen ρ) ≤
        ((relWitBoundPoly2 A).comp P).eval W.m :=
      Nat.le_trans (PolyBound.eval_mono (relWitBoundPoly2 A) hρ)
        (PolyBound.le_eval_comp (relWitBoundPoly2 A) P W.m)
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans hwBL hcomp)
      (PolyBound.le_eval_max_right _ _ W.m),
      Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
  let dt := W.compileTask task hMem (consEnv w ρ) hxs
  have hspec := W.hTaskSpec task hMem (consEnv w ρ) hxs
  let res := evalAndLogDT st dt
  have hdt1 : res.1.1 = 1 := by
    rw [res.2.1, hspec.2 (witnessEnv st.queried)]
    dsimp only [task, checkTask]
    rw [(relOracleCheckers_correct (refOracle W.dec (witnessEnv st.queried)) d).2.2.2 A ρ w hS,
      hwWit]
    simp
  refine ⟨res.1.2, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1,
    Nat.le_trans res.2.2.2.2.2.2 (Nat.add_le_add_left hspec.1 _), ?_⟩
  intro y hy
  have hev := res.2.2.2.2.2.1 y hy
  rw [hdt1, hspec.2 y] at hev
  dsimp only [task, checkTask] at hev
  rw [(relOracleCheckers_correct (refOracle W.dec y) d).2.2.2 A ρ w hS] at hev
  cases hbw : relWitnessBoolK (refOracle W.dec y) ρ w A with
  | false => rw [hbw] at hev; cases hev
  | true => exact relWitnessBoolK_implies_relSat (refOracle W.dec y) ρ w A hbw

/-- Evaluate and lock the negation of a currently-false `Π^b_d(α)` formula (`1 ≤ d`) using
`dualNegCheckTask`, preventing `φ` from ever flipping true on later row activations. -/
noncomputable def lockNegPiBody
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    (hd : 1 ≤ d) (st : AdvState W.m W.B) {ctx : Nat} (ρ : Fin ctx → Nat)
    (P : PolyBound) (hρ : maxBitLen ρ ≤ P.eval W.m)
    (φ : RelBussForm ctx) (hPi : IsRelPiKb d φ = true)
    (hMem : dualNegCheckTask d φ P ∈ topOPVs)
    (hnot : ¬ RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ) :
    { st' : AdvState W.m W.B //
      st.le st' ∧
      st'.T_rows = st.T_rows ∧
      witnessEnv st'.queried = witnessEnv st.queried ∧
      st'.queried.length ≤ st.queried.length + W.Hmax ∧
      (∀ y : Fin (2 ^ W.m * W.B) → Bool, EnvMatch st'.queried y →
        ¬ RelSat (refOracle W.dec y) ρ φ) } := by
  cases d with
  | zero => omega
  | succ e =>
      let task := dualNegCheckTask (e + 1) φ P
      have hS : IsRelSigmaKb (e + 1) (relDualNegK φ) = true := isRelSigmaKb_relDualNegK hPi
      have hsatD : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ (relDualNegK φ) :=
        (relSat_relDualNegK_iff _ ρ φ).mpr hnot
      obtain ⟨w, hwLt, hwWit⟩ := Classical.indefiniteDescription _
        (relSat_implies_bounded_witnessBoolK (refOracle W.dec (witnessEnv st.queried))
          (relDualNegK φ) ρ hsatD)
      have hxs : maxBitLen (consEnv w ρ) ≤ task.inMaxBLPoly.eval W.m := by
        rw [maxBitLen_consEnv]
        have hwBL : bitLen w ≤ (relWitBoundPoly2 (relDualNegK φ)).eval (maxBitLen ρ) :=
          bitLen_le_iff_lt_two_pow.mpr hwLt
        have hcomp : (relWitBoundPoly2 (relDualNegK φ)).eval (maxBitLen ρ) ≤
            ((relWitBoundPoly2 (relDualNegK φ)).comp P).eval W.m :=
          Nat.le_trans (PolyBound.eval_mono (relWitBoundPoly2 (relDualNegK φ)) hρ)
            (PolyBound.le_eval_comp (relWitBoundPoly2 (relDualNegK φ)) P W.m)
        exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans hwBL hcomp)
          (PolyBound.le_eval_max_right _ _ W.m),
          Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
      let dt := W.compileTask task hMem (consEnv w ρ) hxs
      have hspec := W.hTaskSpec task hMem (consEnv w ρ) hxs
      let res := evalAndLogDT st dt
      have hdt1 : res.1.1 = 1 := by
        rw [res.2.1, hspec.2 (witnessEnv st.queried)]
        dsimp only [task, dualNegCheckTask]
        rw [evalRelOPV1_i_lift,
          (relOracleCheckers_correct (refOracle W.dec (witnessEnv st.queried)) e).2.2.2
            (relDualNegK φ) ρ w hS, hwWit]
        simp
      refine ⟨res.1.2, res.2.2.1, res.2.2.2.1, res.2.2.2.2.1,
        Nat.le_trans res.2.2.2.2.2.2 (Nat.add_le_add_left hspec.1 _), ?_⟩
      intro y hy
      have hev := res.2.2.2.2.2.1 y hy
      rw [hdt1, hspec.2 y] at hev
      dsimp only [task, dualNegCheckTask] at hev
      rw [evalRelOPV1_i_lift,
        (relOracleCheckers_correct (refOracle W.dec y) e).2.2.2 (relDualNegK φ) ρ w hS] at hev
      cases hbw : relWitnessBoolK (refOracle W.dec y) ρ w (relDualNegK φ) with
      | false => rw [hbw] at hev; cases hev
      | true =>
          exact (relSat_relDualNegK_iff (refOracle W.dec y) ρ φ).mp
            (relWitnessBoolK_implies_relSat (refOracle W.dec y) ρ w (relDualNegK φ) hbw)

/-- Evaluate term `t` under `witnessEnv st.queried` and lock its equality `.eq (.var 0) t`
permanently across all future extensions of `st`. -/
noncomputable def lockTermValue
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    (st : AdvState W.m W.B) {ctx : Nat} (ρ : Fin ctx → Nat)
    (P P' : PolyBound) (hρ : maxBitLen ρ ≤ P.eval W.m)
    (t : RelPV1Term ctx)
    (hP' : P.max ((relLenPoly t.toFunc).comp P) = P')
    (hMem : checkTask d (.eq (.var 0) (t.rename Fin.succ)) P' ∈ topOPVs) :
    { p : Nat × AdvState W.m W.B //
      p.1 = evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t ∧
      st.le p.2 ∧
      p.2.T_rows = st.T_rows ∧
      witnessEnv p.2.queried = witnessEnv st.queried ∧
      p.2.queried.length ≤ st.queried.length + W.Hmax ∧
      LockedTrue W.dec p.2 (consEnv p.1 ρ) (.eq (.var 0) (t.rename Fin.succ)) } := by
  let v := evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t
  have hvBL : maxBitLen (consEnv v ρ) ≤ P'.eval W.m := by
    rw [← hP', maxBitLen_consEnv]
    have htBL : bitLen v ≤ ((relLenPoly t.toFunc).comp P).eval W.m :=
      relTerm_bitLen_le_poly _ ρ P hρ t
    exact Nat.max_le.mpr ⟨Nat.le_trans htBL (PolyBound.le_eval_max_right _ _ W.m),
      Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
  have hsat : RelSat (refOracle W.dec (witnessEnv st.queried)) (consEnv v ρ)
      (.eq (.var 0) (t.rename Fin.succ)) := by
    simp only [RelSat, evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ]
    rfl
  let res := lockSigmaFormula W st (consEnv v ρ) P' hvBL (.eq (.var 0) (t.rename Fin.succ))
    (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hMem hsat
  exact ⟨(v, res.1), rfl, res.2⟩

/-- Scan `Δ`: either every `δ ∈ Δ` satisfies `DeltaFormulaOK`, or the first `Σ^b_{d+1}(α)` formula
that became true at `st` is immediately locked and returned with at most `W.Hmax` queries. -/
noncomputable def scanAndLockDelta
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    (st : AdvState W.m W.B) {ctx : Nat} (ρ : Fin ctx → Nat)
    (P : PolyBound) (hρ : maxBitLen ρ ≤ P.eval W.m) :
    (Δ : List (RelBussForm ctx)) →
    (∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs) →
    (∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = false →
      DeltaFormulaOK (d := d) W.dec st ρ δ) →
    (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st ρ δ) ⊕'
    { p : AdvState W.m W.B × RelBussForm ctx //
      st.le p.1 ∧
      p.1.T_rows = st.T_rows ∧
      p.1.queried.length ≤ st.queried.length + W.Hmax ∧
      p.2 ∈ Δ ∧
      IsRelSigmaKb (d + 1) p.2 = true ∧
      LockedTrue W.dec p.1 ρ p.2 }
  | [], _, _ => PSum.inl fun _ h => by cases h
  | δ :: rest, hMem, hShape => by
      by_cases hS : IsRelSigmaKb (d + 1) δ = true
      · by_cases hsat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ δ
        · let lk := lockSigmaFormula W st ρ P hρ δ hS
            (hMem δ List.mem_cons_self hS) hsat
          exact PSum.inr ⟨(lk.1, δ), lk.2.1, lk.2.2.1, lk.2.2.2.2.1, List.mem_cons_self, hS,
            lk.2.2.2.2.2⟩
        · match scanAndLockDelta W st ρ P hρ rest
              (fun a ha => hMem a (.tail _ ha))
              (fun a ha => hShape a (.tail _ ha)) with
          | PSum.inl hall =>
              exact PSum.inl fun a ha => by
                rcases List.mem_cons.mp ha with rfl | ha'
                · exact .isSigma hS hsat
                · exact hall a ha'
          | PSum.inr ⟨⟨st', w⟩, hle, hT, hq, hw_mem, hw_sig, hw_lock⟩ =>
              exact PSum.inr ⟨⟨st', w⟩, hle, hT, hq, .tail _ hw_mem, hw_sig, hw_lock⟩
      · have hsf : IsRelSigmaKb (d + 1) δ = false := Bool.eq_false_iff.mpr hS
        match scanAndLockDelta W st ρ P hρ rest
            (fun a ha => hMem a (.tail _ ha))
            (fun a ha => hShape a (.tail _ ha)) with
        | PSum.inl hall =>
            exact PSum.inl fun a ha => by
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact hShape a List.mem_cons_self hsf
              · exact hall a ha'
        | PSum.inr ⟨⟨st', w⟩, hle, hT, hq, hw_mem, hw_sig, hw_lock⟩ =>
            exact PSum.inr ⟨⟨st', w⟩, hle, hT, hq, .tail _ hw_mem, hw_sig, hw_lock⟩

section FindUnverified
open Classical

/-- Search `[0 .. k]` for the least `v` where `φ(v)` fails under `witnessEnv st.queried`. -/
noncomputable def findUnverified? {m B : Nat}
    (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelBussForm (ctx + 1)) :
    (k : Nat) →
      Option { v : Nat //
        v ≤ k ∧ ¬ RelSat (refOracle dec (witnessEnv st.queried)) (consEnv v ρ) φ }
  | 0 =>
      if h : RelSat (refOracle dec (witnessEnv st.queried)) (consEnv 0 ρ) φ then none
      else some ⟨0, Nat.le_refl 0, h⟩
  | k + 1 =>
      match findUnverified? dec st ρ φ k with
      | some w => some ⟨w.1, Nat.le_trans w.2.1 (Nat.le_succ k), w.2.2⟩
      | none =>
          if h : RelSat (refOracle dec (witnessEnv st.queried)) (consEnv (k + 1) ρ) φ then none
          else some ⟨k + 1, Nat.le_refl (k + 1), h⟩

/-- If `findUnverified? ... k = none`, then `φ(v)` holds for all `v ≤ k`. -/
theorem findUnverified_none_iff {m B : Nat}
    (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelBussForm (ctx + 1)) :
    ∀ (k : Nat), findUnverified? dec st ρ φ k = none →
      ∀ v ≤ k, RelSat (refOracle dec (witnessEnv st.queried)) (consEnv v ρ) φ
  | 0, hf, v, hv => by
      have hv0 : v = 0 := by omega
      subst hv0
      dsimp only [findUnverified?] at hf
      split_ifs at hf with h
      exact h
  | k + 1, hf, v, hv => by
      dsimp only [findUnverified?] at hf
      cases hprev : findUnverified? dec st ρ φ k with
      | some w => rw [hprev] at hf; cases hf
      | none =>
          rw [hprev] at hf
          by_cases hvle : v ≤ k
          · exact findUnverified_none_iff dec st ρ φ k hprev v hvle
          · have hveq : v = k + 1 := by omega
            subst hveq
            split_ifs at hf with h
            exact h

end FindUnverified

/-- Lock `φ(v)` for all `v ∈ [0 .. k]` not already in `locked`, keeping `T_rows` and `witnessEnv`
constant and adding at most `(k + 1) * W.Hmax` queries. -/
noncomputable def lockAllRange
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    {ctx : Nat} (ρ : Fin ctx → Nat) (P' : PolyBound) (φ : RelBussForm (ctx + 1))
    (hS : IsRelSigmaKb (d + 1) φ = true)
    (hMem : checkTask d φ P' ∈ topOPVs)
    (bound : Nat)
    (hP' : ∀ v ≤ bound, maxBitLen (consEnv v ρ) ≤ P'.eval W.m) :
    ∀ (k : Nat), k ≤ bound → (st : AdvState W.m W.B) →
      (locked : List Nat) →
      (∀ v ≤ bound, RelSat (refOracle W.dec (witnessEnv st.queried)) (consEnv v ρ) φ) →
      (∀ v ∈ locked, v ≤ bound ∧ LockedTrue W.dec st (consEnv v ρ) φ) →
      { st' : AdvState W.m W.B //
        st.le st' ∧
        st'.T_rows = st.T_rows ∧
        witnessEnv st'.queried = witnessEnv st.queried ∧
        st'.queried.length ≤ st.queried.length + (k + 1) * W.Hmax ∧
        (∀ v ≤ bound, (v ∈ locked ∨ v ≤ k) → LockedTrue W.dec st' (consEnv v ρ) φ) }
  | 0, hk, st, locked, hAll, hMemL => by
      by_cases h0 : 0 ∈ locked
      · exact ⟨st, AdvState.le_refl st, rfl, rfl, Nat.le_add_right _ _, fun v _ hvl =>
          hvl.elim (fun hm => (hMemL v hm).2)
            (fun hv0 => by
              have hvz : v = 0 := by omega
              rw [hvz]; exact (hMemL 0 h0).2)⟩
      · have lk := lockSigmaFormula W st (consEnv 0 ρ) P' (hP' 0 hk) φ hS hMem (hAll 0 hk)
        exact ⟨lk.1, lk.2.1, lk.2.2.1, lk.2.2.2.1,
          Nat.le_trans lk.2.2.2.2.1 (by omega), fun v _ hvl => by
            rcases hvl with hm | hv0
            · exact lockedTrue_mono lk.2.1 (hMemL v hm).2
            · have hvz : v = 0 := by omega
              rw [hvz]; exact lk.2.2.2.2.2⟩
  | k + 1, hk, st, locked, hAll, hMemL => by
      let ih := lockAllRange W ρ P' φ hS hMem bound hP' k (Nat.le_trans (Nat.le_succ k) hk)
        st locked hAll hMemL
      let st₁ := ih.1
      by_cases hmem : k + 1 ∈ locked
      · refine ⟨st₁, ih.2.1, ih.2.2.1, ih.2.2.2.1,
          Nat.le_trans ih.2.2.2.2.1 (by simp only [Nat.add_mul, Nat.one_mul]; omega),
          fun v hv hvl => ?_⟩
        rcases hvl with hm | hvk
        · exact ih.2.2.2.2.2 v hv (Or.inl hm)
        · by_cases hle : v ≤ k
          · exact ih.2.2.2.2.2 v hv (Or.inr hle)
          · have hvk' : v = k + 1 := by omega
            rw [hvk']; exact ih.2.2.2.2.2 (k + 1) hk (Or.inl hmem)
      · have hAll₁ : RelSat (refOracle W.dec (witnessEnv st₁.queried)) (consEnv (k + 1) ρ) φ := by
          rw [ih.2.2.2.1]; exact hAll (k + 1) hk
        have lk := lockSigmaFormula W st₁ (consEnv (k + 1) ρ) P' (hP' (k + 1) hk) φ hS hMem hAll₁
        refine ⟨lk.1, AdvState.le_trans ih.2.1 lk.2.1, lk.2.2.1.trans ih.2.2.1,
          lk.2.2.2.1.trans ih.2.2.2.1,
          Nat.le_trans lk.2.2.2.2.1 (by
            have hih : st₁.queried.length ≤ st.queried.length + (k + 1) * W.Hmax :=
              ih.2.2.2.2.1
            simp only [Nat.add_mul, Nat.one_mul] at hih ⊢
            omega),
          fun v hv hvl => ?_⟩
        rcases hvl with hm | hvk
        · exact lockedTrue_mono lk.2.1 (ih.2.2.2.2.2 v hv (Or.inl hm))
        · by_cases hle : v ≤ k
          · exact lockedTrue_mono lk.2.1 (ih.2.2.2.2.2 v hv (Or.inr hle))
          · have hvk' : v = k + 1 := by omega
            rw [hvk']; exact lk.2.2.2.2.2

/-- Pigeonhole cover: a duplicate-free list of length `≥ bound + 1` in `[0 .. bound]` covers every
element `v ≤ bound`. -/
theorem nodup_range_cover {bound : Nat} :
    ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x ≤ bound) → bound + 1 ≤ l.length →
      ∀ v ≤ bound, v ∈ l := fun l hnd hbd hlen v hv => by
  by_contra hnv
  have hsub : ∀ a ∈ v :: l, a ∈ List.range (bound + 1) := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact List.mem_range.mpr (by omega)
    · exact List.mem_range.mpr (Nat.lt_succ_of_le (hbd a ha'))
  have hnd' : (v :: l).Nodup := List.nodup_cons.mpr ⟨hnv, hnd⟩
  have hle := nodup_card_le_of_subset_core (v :: l) (List.range (bound + 1)) hnd' hsub
  simp only [List.length_cons, List.length_range] at hle
  omega

end PNP.RelativizedBussSi2VsTi2Core
