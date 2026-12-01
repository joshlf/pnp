import PNP.RelativizedBussSi2VsTi2Core

/-!
# Unconditional Relativized Strict Separation `S^i_2(α) ⊊ T^i_2(α)` (`∀ i ≥ 1`)

Completes the unconditional relativized KPT separation `S^i_2(α) ⊊ T^i_2(α)` for every hierarchy
level `i ≥ 1` (Krajíček–Pudlák–Takeuti, *APAL* 52 (1991); Zambella, *JSL* 61 (1996)):

1. **Decision-Tree Extraction on Free-Cut-Free `S^{d+1}_2(α)` Proofs (`walkDeriv`):**
   Given a `SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly` collapsing every `Σ^b_{d+1}(α)`
   and dual-negated `Π^b_d(α)` query task in a free-cut-free `BoundedRelLKBProof .pind (d+1) (d+1)`
   proof `π` of `[] ⊢ [maxSipserForm (d + 1)]`, walks `π` from the empty adversary state
   `(T_rows = 0, queried = [])` preserving `Δ ∈ DeltaFormulaOK` while keeping `T_rows` bounded by
   `rowsBound` (`< 2^m - 1`) and logged queries bounded by `dtCallsBound * Hmax + rowsBound`
   (`< B`). Every `∀x ≤ |t|` (`allSharpR`) uses `findUnverified?` + `lockAllRange` (`bitLen t + 1`
   pigeonhole), every `Σ^b_{d+1}`-PIND (`pind`) uses binary discrete IVT (`walkPindLoop`,
   `bitLen t` steps), and every `maxSipserForm` tail (`shape1Form .. shape6Form`) maintains the
   monotone witness-locking invariant until `shape6Body` is contradicted on an active row.
2. **Main Theorems (`fullS2i_refutes_maxSipserForm`, `s2i_strictly_below_t2i_alpha`):**
   - `fullS2i_refutes_maxSipserForm`: for every `i ≥ 1`, `¬ Nonempty (FullS2iProof i [] [maxSipserForm i])`.
   - `s2i_strictly_below_t2i_alpha`: for every `i ≥ 1`, `S^i_2(α) ⊆ T^i_2(α)`,
     `T^i_2(α) ⊢ maxSipserForm i`, and `S^i_2(α) ⊬ maxSipserForm i`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedBussSi2VsTi2Separation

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
open PNP.RelativizedBussSi2VsTi2Core

/-! ## Section 1: Proof OPV Task Collection & Polynomial Row / Query Envelopes -/

private def collectFormTasks (d : Nat) (P : PolyBound) {ctx : Nat}
    (L : List (RelBussForm ctx)) : List (OPV1Task d) :=
  L.filterMap fun A => if IsRelSigmaKb (d + 1) A then some (checkTask d A P) else none

private theorem mem_collectFormTasks {d : Nat} {P : PolyBound} {ctx : Nat}
    {L : List (RelBussForm ctx)} {A : RelBussForm ctx}
    (hm : A ∈ L) (hS : IsRelSigmaKb (d + 1) A = true) :
    checkTask d A P ∈ collectFormTasks d P L := by
  refine List.mem_filterMap.mpr ⟨A, hm, ?_⟩
  simp [hS]

private def collectProofOPVs (d : Nat) :
    ∀ {r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      PolyBound → BoundedRelLKBProof .pind (d + 1) (d + 1) r h Γ Δ → List (OPV1Task d)
  | _, _, _, Γ, Δ, P, π =>
      let base := collectFormTasks d P Γ ++ collectFormTasks d P Δ
      match π with
      | .ax _ _ | .basicAx _ _ | .botL _ | .topR _ | .eqRefl _ _ | .eqSubst _ _ _ _ => base
      | .weaken _ _ sub | .negL sub | .conjL sub | .disjR sub =>
          base ++ collectProofOPVs d P sub
      | .negR (φ := φ) sub | .implR (φ := φ) sub =>
          base ++ [checkTask d φ P] ++ collectProofOPVs d P sub
      | .conjR (φ := φ) (ψ := ψ) d₁ d₂ | .disjL (φ := φ) (ψ := ψ) d₁ d₂
      | .implL (φ := φ) (ψ := ψ) d₁ d₂ =>
          base ++ [checkTask d φ P, checkTask d ψ P] ++
            collectProofOPVs d P d₁ ++ collectProofOPVs d P d₂
      | .cut A _ d₁ d₂ =>
          base ++ [checkTask d A P] ++ collectProofOPVs d P d₁ ++ collectProofOPVs d P d₂
      | .exBL (t := t) (φ := φ) sub =>
          let P' := P.max ((relLenPoly t.toFunc).comp P)
          base ++
            [checkTask d (.le (.var 0) (t.rename Fin.succ)) P', checkTask d φ P'] ++
            collectProofOPVs d P' sub
      | .exBR (t := t) (φ := φ) u d₁ d₂ =>
          let P' := P.max ((relLenPoly u.toFunc).comp P)
          base ++
            [checkTask d (.le u t) P, checkTask d (φ.subst (relSubstOne u)) P,
             checkTask d (.eq (.var 0) (u.rename Fin.succ)) P'] ++
            collectProofOPVs d P d₁ ++ collectProofOPVs d P d₂
      | .allBL (t := t) u d₁ d₂ =>
          base ++ [checkTask d (.le u t) P] ++
            collectProofOPVs d P d₁ ++ collectProofOPVs d P d₂
      | .allBR (t := t) (φ := φ) sub =>
          let P' := P.max ((relLenPoly t.toFunc).comp P)
          base ++
            [checkTask d (.le (.var 0) (t.rename Fin.succ)) P', dualNegCheckTask d φ P'] ++
            collectProofOPVs d P' sub
      | .exSharpL (t := t) (φ := φ) sub =>
          let P' := P.max ((relLenPoly t.toFunc).comp P)
          base ++
            [checkTask d (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) P',
             checkTask d φ P'] ++
            collectProofOPVs d P' sub
      | .exSharpR (t := t) (φ := φ) u d₁ d₂ =>
          base ++
            [checkTask d (.le u (relBitLenTerm t)) P,
             checkTask d (φ.subst (relSubstOne u)) P] ++
            collectProofOPVs d P d₁ ++ collectProofOPVs d P d₂
      | .allSharpL (t := t) u d₁ d₂ =>
          base ++ [checkTask d (.le u (relBitLenTerm t)) P] ++
            collectProofOPVs d P d₁ ++ collectProofOPVs d P d₂
      | .allSharpR (t := t) (φ := φ) sub =>
          let P' := P.max ((relLenPoly t.toFunc).comp P)
          base ++
            [checkTask d (.eq (.var 0) (t.rename Fin.succ)) P',
             checkTask d (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) P',
             checkTask d φ P'] ++
            collectProofOPVs d P' sub
      | .pind φ t _ _ d₀ ds =>
          let P' := P.max ((relLenPoly t.toFunc).comp P)
          base ++
            [checkTask d (.eq (.var 0) (t.rename Fin.succ)) P',
             checkTask d (φ.subst (relSubstOne t)) P,
             checkTask d (φ.subst (relSubstOne relZeroTerm)) P,
             checkTask d φ P'] ++
            collectProofOPVs d P d₀ ++ collectProofOPVs d P' ds
      | .ind _ _ h _ _ _ => absurd h (by decide)

private def rowsBound :
    ∀ {d r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      PolyBound → BoundedRelLKBProof .pind (d + 1) (d + 1) r h Γ Δ → PolyBound
  | _, _, _, _, _, _, _, .ax _ _ | _, _, _, _, _, _, _, .basicAx _ _
  | _, _, _, _, _, _, _, .botL _ | _, _, _, _, _, _, _, .topR _
  | _, _, _, _, _, _, _, .eqRefl _ _ | _, _, _, _, _, _, _, .eqSubst _ _ _ _ =>
      PolyBound.const 0
  | _, _, _, _, _, _, P, .weaken _ _ sub | _, _, _, _, _, _, P, .negL sub
  | _, _, _, _, _, _, P, .negR sub | _, _, _, _, _, _, P, .conjL sub
  | _, _, _, _, _, _, P, .disjR sub | _, _, _, _, _, _, P, .implR sub =>
      rowsBound P sub
  | _, _, _, _, _, _, P, .conjR d₁ d₂ | _, _, _, _, _, _, P, .implL d₁ d₂
  | _, _, _, _, _, _, P, .cut _ _ d₁ d₂ | _, _, _, _, _, _, P, .exBR _ d₁ d₂
  | _, _, _, _, _, _, P, .allBL _ d₁ d₂ | _, _, _, _, _, _, P, .exSharpR _ d₁ d₂
  | _, _, _, _, _, _, P, .allSharpL _ d₁ d₂ =>
      (rowsBound P d₁).add (rowsBound P d₂)
  | _, _, _, _, _, _, P, .disjL d₁ d₂ => (rowsBound P d₁).max (rowsBound P d₂)
  | _, _, _, _, _, _, P, .exBL (t := t) sub
  | _, _, _, _, _, _, P, .exSharpL (t := t) sub =>
      rowsBound (P.max ((relLenPoly t.toFunc).comp P)) sub
  | _, _, _, _, _, _, P, .allBR (t := t) sub =>
      (rowsBound (P.max ((relLenPoly t.toFunc).comp P)) sub).add (PolyBound.const 1)
  | _, _, _, _, _, _, P, .allSharpR (t := t) sub =>
      let L := (relLenPoly t.toFunc).comp P
      (L.add (PolyBound.const 1)).mul (rowsBound (P.max L) sub)
  | _, _, _, _, _, _, P, .pind _ t _ _ d₀ ds =>
      let L := (relLenPoly t.toFunc).comp P
      (rowsBound P d₀).add (L.mul (rowsBound (P.max L) ds))
  | _, _, _, _, _, _, _, .ind _ _ h _ _ _ => absurd h (by decide)

private def dtCallsBound :
    ∀ {d r h ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      PolyBound → BoundedRelLKBProof .pind (d + 1) (d + 1) r h Γ Δ → PolyBound
  | _, _, _, _, _, _, _, .ax _ _ | _, _, _, _, _, _, _, .basicAx _ _
  | _, _, _, _, _, _, _, .botL _ | _, _, _, _, _, _, _, .topR _
  | _, _, _, _, _, _, _, .eqRefl _ _ | _, _, _, _, _, _, _, .eqSubst _ _ _ _ =>
      PolyBound.const 0
  | _, _, _, _, _, _, P, .weaken _ _ sub | _, _, _, _, _, _, P, .negL sub
  | _, _, _, _, _, _, P, .conjL sub | _, _, _, _, _, _, P, .disjR sub =>
      dtCallsBound P sub
  | _, _, _, _, _, _, P, .negR sub | _, _, _, _, _, _, P, .implR sub =>
      (dtCallsBound P sub).add (PolyBound.const 1)
  | _, _, _, _, _, _, P, .conjR d₁ d₂ | _, _, _, _, _, _, P, .exBR _ d₁ d₂ =>
      (dtCallsBound P d₁).add ((dtCallsBound P d₂).add (PolyBound.const 4))
  | _, _, _, _, _, _, P, .disjL d₁ d₂ =>
      ((dtCallsBound P d₁).max (dtCallsBound P d₂)).add (PolyBound.const 1)
  | _, _, _, _, _, _, P, .implL d₁ d₂ | _, _, _, _, _, _, P, .exSharpR _ d₁ d₂ =>
      (dtCallsBound P d₁).add ((dtCallsBound P d₂).add (PolyBound.const 3))
  | _, _, _, _, _, _, P, .cut _ _ d₁ d₂ | _, _, _, _, _, _, P, .allBL _ d₁ d₂
  | _, _, _, _, _, _, P, .allSharpL _ d₁ d₂ =>
      (dtCallsBound P d₁).add ((dtCallsBound P d₂).add (PolyBound.const 2))
  | _, _, _, _, _, _, P, .exBL (t := t) sub
  | _, _, _, _, _, _, P, .exSharpL (t := t) sub =>
      (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) sub).add (PolyBound.const 2)
  | _, _, _, _, _, _, P, .allBR (t := t) sub =>
      (dtCallsBound (P.max ((relLenPoly t.toFunc).comp P)) sub).add (PolyBound.const 3)
  | _, _, _, _, _, _, P, .allSharpR (t := t) sub =>
      let L := (relLenPoly t.toFunc).comp P
      (PolyBound.const 1).add
        ((L.add (PolyBound.const 1)).mul ((dtCallsBound (P.max L) sub).add (PolyBound.const 3)))
  | _, _, _, _, _, _, P, .pind _ t _ _ d₀ ds =>
      let L := (relLenPoly t.toFunc).comp P
      (dtCallsBound P d₀).add
        ((L.mul ((dtCallsBound (P.max L) ds).add (PolyBound.const 2))).add (PolyBound.const 4))
  | _, _, _, _, _, _, _, .ind _ _ h _ _ _ => absurd h (by decide)

private theorem relTerm_bitLen_le_poly {m : Nat} (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (P : PolyBound) (hρ : maxBitLen ρ ≤ P.eval m) (t : RelPV1Term ctx) :
    bitLen (evalRelTerm α ρ t) ≤ ((relLenPoly t.toFunc).comp P).eval m := by
  rw [← evalRelPV1_termToFunc]
  exact Nat.le_trans (Nat.le_trans (relPV1_poly_bitLen α t.toFunc ρ)
    (PolyBound.eval_mono (relLenPoly t.toFunc) hρ))
    (PolyBound.le_eval_comp (relLenPoly t.toFunc) P m)

private theorem lockedEq_eval {m B : Nat} {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))}
    {st : AdvState m B} {ctx : Nat} {ρ : Fin ctx → Nat} {v : Nat} {t : RelPV1Term ctx}
    (hl : LockedTrue dec st (consEnv v ρ) (.eq (.var 0) (t.rename Fin.succ)))
    {y : Fin (2 ^ m * B) → Bool} (hy : EnvMatch st.queried y) :
    evalRelTerm (refOracle dec y) ρ t = v := by
  have h := hl y hy
  simp only [RelSat, evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ] at h
  exact h.symm

/-! ## Section 2: Factored Adversary Walk Helpers (`WalkOut`, `allSharpR`, `pind`) -/

private abbrev WalkOut {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    (st : AdvState W.m W.B) (rB qB : Nat) {ctx : Nat} (ρ : Fin ctx → Nat)
    (Δ : List (RelBussForm ctx)) : Type :=
  { p : AdvState W.m W.B × RelBussForm ctx //
    st.le p.1 ∧
    p.1.T_rows ≤ st.T_rows + rB ∧
    p.1.queried.length ≤ st.queried.length + qB ∧
    p.2 ∈ Δ ∧
    IsRelSigmaKb (d + 1) p.2 = true ∧
    LockedTrue W.dec p.1 ρ p.2 }

section TypeElimHelpers
open Classical

private noncomputable def memConsCase {α C : Type} {a b : α} {l : List α}
    (h : a ∈ b :: l) (onHead : a = b → C) (onTail : a ∈ l → C) : C :=
  if heq : a = b then onHead heq else onTail ((List.mem_cons.mp h).resolve_left heq)

private noncomputable def mapMemUnpack {α β : Type} {f : α → β} {l : List α} {y : β}
    (h : y ∈ l.map f) : { x : α // x ∈ l ∧ f x = y } :=
  let d := Classical.indefiniteDescription _ (List.mem_map.mp h)
  ⟨d.1, d.2.1, d.2.2⟩

private theorem bitLen_le_self_sep : ∀ n : Nat, bitLen n ≤ n
  | 0 => by simp [bitLen_zero]
  | n + 1 => by
      rw [bitLen_pos (Nat.succ_ne_zero n)]
      have hdiv : (n + 1) / 2 ≤ n := by omega
      exact Nat.succ_le_succ (Nat.le_trans (bitLen_le_self_sep _) hdiv)

end TypeElimHelpers

private noncomputable def finishAfterPrincipal
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    (P : PolyBound) {ctx : Nat} (ρ : Fin ctx → Nat) (hρ : maxBitLen ρ ≤ P.eval W.m)
    (st : AdvState W.m W.B) {rB₁ qB₁ rB₂ qB₂ rB qB : Nat}
    (P₀ : RelBussForm ctx) (Δ ΔOut : List (RelBussForm ctx))
    (hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs)
    (hΔ : ∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st ρ δ)
    (hSubDelta : ∀ w ∈ Δ, w ∈ ΔOut)
    (hBd : rB₁ ≤ rB ∧ qB₁ ≤ qB ∧ rB₁ + rB₂ ≤ rB ∧ qB₁ + qB₂ ≤ qB ∧ qB₁ + W.Hmax ≤ qB)
    (out₁ : WalkOut W st rB₁ qB₁ ρ (P₀ :: Δ))
    (cont : ∀ (st₁ : AdvState W.m W.B),
      st.le st₁ →
      st₁.T_rows ≤ st.T_rows + rB₁ →
      st₁.queried.length ≤ st.queried.length + qB₁ →
      LockedTrue W.dec st₁ ρ P₀ →
      (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st₁ ρ δ) →
      WalkOut W st₁ rB₂ qB₂ ρ ΔOut) :
    WalkOut W st rB qB ρ ΔOut := by
  rcases out₁ with ⟨⟨st₁, w₁⟩, hle₁, hR₁, hq₁, hm₁, hS₁, hl₁⟩
  dsimp only at hR₁ hq₁
  rcases hBd with ⟨hRB₁, hQB₁, hR12, hQ12, hQScan⟩
  refine memConsCase hm₁ (fun heq => ?_) (fun hm' =>
    ⟨(st₁, w₁), hle₁, Nat.le_trans hR₁ (Nat.add_le_add_left hRB₁ _),
      Nat.le_trans hq₁ (Nat.add_le_add_left hQB₁ _), hSubDelta w₁ hm', hS₁, hl₁⟩)
  match scanAndLockDelta W st₁ ρ P hρ Δ hMemDelta
      (fun δ hm hsf => deltaShape_preserved_of_advLe hle₁ (hΔ δ hm) hsf) with
  | PSum.inr ⟨⟨st₂, w₀⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ =>
      dsimp only at hR₂ hq₂
      have hR₂' : st₂.T_rows ≤ st.T_rows + rB := by rw [hR₂]; omega
      have hq₂' : st₂.queried.length ≤ st.queried.length + qB := by omega
      exact ⟨(st₂, w₀), AdvState.le_trans hle₁ hle₂, hR₂', hq₂',
        hSubDelta w₀ hm₂, hS₂, hl₂⟩
  | PSum.inl hΔ₁ =>
      have ⟨⟨stF, wF⟩, hleF, hRF, hqF, hmF, hSF, hlF⟩ :=
        cont st₁ hle₁ hR₁ hq₁ (heq ▸ hl₁) hΔ₁
      dsimp only at hRF hqF
      have hRF' : stF.T_rows ≤ st.T_rows + rB := by omega
      have hqF' : stF.queried.length ≤ st.queried.length + qB := by omega
      exact ⟨(stF, wF), AdvState.le_trans hle₁ hleF, hRF', hqF', hmF, hSF, hlF⟩

private noncomputable def liftRenamedOut
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    {st : AdvState W.m W.B} {rB qB rBOut qBOut : Nat} {ctx : Nat} {v : Nat} {ρ : Fin ctx → Nat}
    {H : RelBussForm (ctx + 1)} {Δ ΔOut : List (RelBussForm ctx)}
    (hSub : ∀ w ∈ Δ, w ∈ ΔOut)
    (hBd : rB ≤ rBOut ∧ qB ≤ qBOut)
    (out : WalkOut W st rB qB (consEnv v ρ) (H :: Δ.map (·.rename Fin.succ)))
    (onH : ∀ (st' : AdvState W.m W.B),
      st.le st' → st'.T_rows ≤ st.T_rows + rB →
      st'.queried.length ≤ st.queried.length + qB →
      IsRelSigmaKb (d + 1) H = true →
      LockedTrue W.dec st' (consEnv v ρ) H →
      WalkOut W st rBOut qBOut ρ ΔOut) :
    WalkOut W st rBOut qBOut ρ ΔOut := by
  rcases out with ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩
  dsimp only at hR hq
  have ⟨hRB, hQB⟩ := hBd
  refine memConsCase hm (fun heq => onH st' hle hR hq (heq ▸ hS) (heq ▸ hl)) (fun hm1 => ?_)
  let ⟨w₀, hw₀_mem, hw₀_eq⟩ := mapMemUnpack hm1
  have hR' : st'.T_rows ≤ st.T_rows + rBOut := by omega
  have hq' : st'.queried.length ≤ st.queried.length + qBOut := by omega
  exact ⟨(st', w₀), hle, hR', hq', hSub w₀ hw₀_mem,
    by rw [← isRelSigmaKb_rename (d + 1) Fin.succ w₀, hw₀_eq]; exact hS,
    fun y hy => by
      have h := hl y hy
      rw [← hw₀_eq, relSat_rename] at h
      simpa only [consEnv_succ] using h⟩

private noncomputable def walkAllSharpLoop
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    {ctx : Nat} (ρ : Fin ctx → Nat) (P P' : PolyBound)
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (Δ : List (RelBussForm ctx))
    (stBase : AdvState W.m W.B) (tVal bound : Nat) (hBlen : bitLen tVal = bound)
    (hP' : P.max ((relLenPoly t.toFunc).comp P) = P')
    (hρ : maxBitLen ρ ≤ P.eval W.m)
    (hφS : IsRelSigmaKb (d + 1) φ = true)
    (hMemLe : checkTask d (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) P' ∈ topOPVs)
    (hMemPhi : checkTask d φ P' ∈ topOPVs)
    (hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs)
    (rowStep dtStep : Nat)
    (walkSub :
      ∀ (st0 : AdvState W.m W.B) (_hBase : stBase.le st0) (v : Nat), v ≤ bound →
        st0.T_rows + rowStep < 2 ^ W.m - 1 →
        st0.queried.length + dtStep * W.Hmax + rowStep < W.B →
        LockedTrue W.dec st0 (consEnv v ρ) (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) →
        ¬ RelSat (refOracle W.dec (witnessEnv st0.queried)) (consEnv v ρ) φ →
        (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st0 ρ δ) →
        WalkOut W st0 rowStep (dtStep * W.Hmax + rowStep) (consEnv v ρ)
          (φ :: Δ.map (·.rename Fin.succ))) :
    ∀ (rem : Nat) (st : AdvState W.m W.B) (_hBase : stBase.le st) (locked : List Nat),
      LockedTrue W.dec st (consEnv tVal ρ) (.eq (.var 0) (t.rename Fin.succ)) →
      locked.Nodup →
      (∀ x ∈ locked, x ≤ bound ∧ LockedTrue W.dec st (consEnv x ρ) φ) →
      bound + 1 ≤ locked.length + rem →
      st.T_rows + rem * rowStep < 2 ^ W.m - 1 →
      st.queried.length + (rem * (dtStep + 2) + (bound + 1)) * W.Hmax + rem * rowStep < W.B →
      (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st ρ δ) →
      WalkOut W st (rem * rowStep)
        ((rem * (dtStep + 2) + (bound + 1)) * W.Hmax + rem * rowStep) ρ
        (.allSharp t φ :: Δ)
  | rem, st, hBase, locked, htLock, hNodup, hMemL, hLen, hRowCap, hQCap, hΔ =>
      have hP'Bd : ∀ v ≤ bound, maxBitLen (consEnv v ρ) ≤ P'.eval W.m := fun v hv => by
        rw [← hP', maxBitLen_consEnv]
        have htEval := lockedEq_eval htLock (envMatch_witnessEnv st.queried)
        have hBLv : bitLen v ≤ bound := by
          rw [← hBlen]; exact bitLen_mono (by rw [← hBlen] at hv; exact Nat.le_trans hv (bitLen_le_self_sep _))
        have htBL : bound ≤ ((relLenPoly t.toFunc).comp P).eval W.m := by
          rw [← hBlen, ← htEval]; exact relTerm_bitLen_le_poly _ ρ P hρ t
        exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans hBLv htBL)
          (PolyBound.le_eval_max_right _ _ W.m),
          Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
      match hf : findUnverified? W.dec st ρ φ bound with
      | none =>
          let hAll := findUnverified_none_iff W.dec st ρ φ bound hf
          let lr := lockAllRange W ρ P' φ hφS hMemPhi bound hP'Bd bound (Nat.le_refl bound)
            st locked hAll hMemL
          have hRLr : lr.1.T_rows ≤ st.T_rows + rem * rowStep := by
            rw [lr.2.2.1]; exact Nat.le_add_right _ _
          have hQLr : lr.1.queried.length ≤
              st.queried.length + ((rem * (dtStep + 2) + (bound + 1)) * W.Hmax + rem * rowStep) :=
            Nat.le_trans lr.2.2.2.2.1 (by simp only [Nat.add_mul, Nat.one_mul]; omega)
          ⟨(lr.1, .allSharp t φ), lr.2.1, hRLr, hQLr,
            List.mem_cons_self, by rw [isRelSigmaKb_allSharp_eq]; exact hφS,
            fun y hy => by
              simp only [RelSat]; intro v hv
              have htEq := lockedEq_eval htLock (envMatch_of_advLe lr.2.1 hy)
              rw [htEq, hBlen] at hv
              exact lr.2.2.2.2.2 v hv (Or.inr hv) y hy⟩
      | some ⟨v, hvBd, hvNot⟩ =>
          match rem, hLen, hRowCap, hQCap with
          | 0, hLen0, _, _ =>
              False.elim (hvNot (lockedTrue_eval (hMemL v
                (nodup_range_cover locked hNodup (fun x hx => (hMemL x hx).1) hLen0 v hvBd)).2))
          | r' + 1, hLenS, hRowS, hQS => by
              have hvNotLocked : v ∉ locked := fun hvm => hvNot (lockedTrue_eval (hMemL v hvm).2)
              have hsatLe : RelSat (refOracle W.dec (witnessEnv st.queried)) (consEnv v ρ)
                  (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) := by
                have htEq := lockedEq_eval htLock (envMatch_witnessEnv st.queried)
                simp only [RelSat, evalRelTerm, evalRelTerm_bitLen, evalRelTerm_rename,
                  consEnv_zero, consEnv_succ, htEq, hBlen]
                exact hvBd
              let lkLe := lockSigmaFormula W st (consEnv v ρ) P' (hP'Bd v hvBd)
                (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)))
                (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hMemLe hsatLe
              let st₁ := lkLe.1
              have hR1 : st₁.T_rows = st.T_rows := lkLe.2.2.1
              have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lkLe.2.2.2.2.1
              have hRow₁ : st₁.T_rows + rowStep < 2 ^ W.m - 1 := by
                rw [hR1]; rw [Nat.succ_mul] at hRowS; omega
              have hQ₁ : st₁.queried.length + dtStep * W.Hmax + rowStep < W.B := by
                simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at hQS; omega
              have hvNot₁ : ¬ RelSat (refOracle W.dec (witnessEnv st₁.queried)) (consEnv v ρ) φ := by
                rw [lkLe.2.2.2.1]; exact hvNot
              have hΔ₁ : ∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st₁ ρ δ :=
                deltaListOK_of_const_witnessEnv lkLe.2.1 lkLe.2.2.2.1 hΔ
              have outSub := liftRenamedOut W
                (ΔOut := .allSharp t φ :: Δ)
                (rBOut := (r' + 1) * rowStep)
                (qBOut := (r' * (dtStep + 2) + dtStep + 1 + (bound + 1)) * W.Hmax +
                  (r' + 1) * rowStep)
                (fun _ h => .tail _ h)
                ⟨by rw [Nat.succ_mul]; omega,
                 by simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul]; omega⟩
                (walkSub st₁ (AdvState.le_trans hBase lkLe.2.1) v hvBd hRow₁ hQ₁
                  lkLe.2.2.2.2.2 hvNot₁ hΔ₁)
                fun st₂ hle₂ hR₂ hq₂ _ hlφ => by
                  match scanAndLockDelta W st₂ ρ P hρ Δ hMemDelta
                      (fun δ hm hsf => deltaShape_preserved_of_advLe
                        (AdvState.le_trans lkLe.2.1 hle₂) (hΔ δ hm) hsf) with
                  | PSum.inr ⟨⟨st₃, w0⟩, hle₃, hR₃, hq₃, hm₃, hS₃, hl₃⟩ =>
                      dsimp only at hR₂ hq₂ hR₃ hq₃
                      have hR3' : st₃.T_rows ≤ st₁.T_rows + (r' + 1) * rowStep := by
                        rw [hR₃, Nat.succ_mul]; omega
                      have hq3' : st₃.queried.length ≤ st₁.queried.length +
                          ((r' * (dtStep + 2) + dtStep + 1 + (bound + 1)) * W.Hmax +
                            (r' + 1) * rowStep) := by
                        simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul]; omega
                      exact ⟨(st₃, w0), AdvState.le_trans hle₂ hle₃, hR3', hq3',
                        .tail _ hm₃, hS₃, hl₃⟩
                  | PSum.inl hΔ₂ =>
                      have hMemL' : ∀ x ∈ v :: locked,
                          x ≤ bound ∧ LockedTrue W.dec st₂ (consEnv x ρ) φ := fun x hx =>
                        (List.mem_cons.mp hx).elim
                          (fun heqx => by rw [heqx]; exact ⟨hvBd, hlφ⟩)
                          (fun hx' => ⟨(hMemL x hx').1, lockedTrue_mono
                            (AdvState.le_trans lkLe.2.1 hle₂) (hMemL x hx').2⟩)
                      have hRow' : st₂.T_rows + r' * rowStep < 2 ^ W.m - 1 := by
                        rw [Nat.succ_mul] at hRowS; omega
                      have hQ' : st₂.queried.length +
                          (r' * (dtStep + 2) + (bound + 1)) * W.Hmax + r' * rowStep < W.B := by
                        simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at hQS ⊢; omega
                      have outRec := walkAllSharpLoop W ρ P P' t φ Δ stBase tVal bound hBlen
                        hP' hρ hφS hMemLe hMemPhi hMemDelta rowStep dtStep walkSub r' st₂
                        (AdvState.le_trans hBase (AdvState.le_trans lkLe.2.1 hle₂))
                        (v :: locked)
                        (lockedTrue_mono (AdvState.le_trans lkLe.2.1 hle₂) htLock)
                        (List.nodup_cons.mpr ⟨hvNotLocked, hNodup⟩) hMemL'
                        (by simp only [List.length_cons]; omega) hRow' hQ' hΔ₂
                      rcases outRec with ⟨⟨stF, wF⟩, hleF, hRF, hqF, hmF, hSF, hlF⟩
                      dsimp only at hRF hqF
                      have hRF' : stF.T_rows ≤ st₁.T_rows + (r' + 1) * rowStep := by
                        rw [Nat.succ_mul]; omega
                      have hqF' : stF.queried.length ≤ st₁.queried.length +
                          ((r' * (dtStep + 2) + dtStep + 1 + (bound + 1)) * W.Hmax +
                            (r' + 1) * rowStep) := by
                        simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at hqF ⊢; omega
                      exact ⟨(stF, wF), AdvState.le_trans hle₂ hleF, hRF', hqF',
                        hmF, hSF, hlF⟩
              rcases outSub with ⟨⟨stF, wF⟩, hleF, hRF, hqF, hmF, hSF, hlF⟩
              dsimp only at hRF hqF
              have hRF' : stF.T_rows ≤ st.T_rows + (r' + 1) * rowStep := by
                rw [hR1] at hRF; exact hRF
              have hqF' : stF.queried.length ≤ st.queried.length +
                  (((r' + 1) * (dtStep + 2) + (bound + 1)) * W.Hmax + (r' + 1) * rowStep) := by
                simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at hqF ⊢; omega
              exact ⟨(stF, wF), AdvState.le_trans lkLe.2.1 hleF, hRF', hqF', hmF, hSF, hlF⟩

private noncomputable def walkPindLoop
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly)
    {ctx : Nat} (ρ : Fin ctx → Nat) (P P' : PolyBound)
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (Δ : List (RelBussForm ctx))
    (stBase : AdvState W.m W.B) (tVal bound : Nat) (_hBlen : bitLen tVal = bound)
    (hP' : P.max ((relLenPoly t.toFunc).comp P) = P')
    (hρ : maxBitLen ρ ≤ P.eval W.m)
    (hφS : IsRelSigmaKb (d + 1) φ = true)
    (hMemPhi : checkTask d φ P' ∈ topOPVs)
    (hMemPhiT : checkTask d (φ.subst (relSubstOne t)) P ∈ topOPVs)
    (hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs)
    (rowStep dtStep : Nat)
    (walkStep :
      ∀ (st0 : AdvState W.m W.B) (_hBase : stBase.le st0) (sNext : Nat), sNext ≤ tVal →
        st0.T_rows + rowStep < 2 ^ W.m - 1 →
        st0.queried.length + dtStep * W.Hmax + rowStep < W.B →
        LockedTrue W.dec st0 (consEnv sNext ρ)
          (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))) →
        ¬ RelSat (refOracle W.dec (witnessEnv st0.queried)) (consEnv sNext ρ) φ →
        (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st0 ρ δ) →
        WalkOut W st0 rowStep (dtStep * W.Hmax + rowStep) (consEnv sNext ρ)
          (φ :: Δ.map (·.rename Fin.succ))) :
    ∀ (rem : Nat), rem ≤ bound → (st : AdvState W.m W.B) → stBase.le st →
      LockedTrue W.dec st (consEnv tVal ρ) (.eq (.var 0) (t.rename Fin.succ)) →
      LockedTrue W.dec st (consEnv (tVal / 2 ^ rem) ρ) φ →
      st.T_rows + rem * rowStep < 2 ^ W.m - 1 →
      st.queried.length + (rem * (dtStep + 2) + 1) * W.Hmax + rem * rowStep < W.B →
      (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st ρ δ) →
      WalkOut W st (rem * rowStep) ((rem * (dtStep + 2) + 1) * W.Hmax + rem * rowStep) ρ
        (φ.subst (relSubstOne t) :: Δ)
  | 0, _, st, _, htLock, hsLock, _, _, _ => by
      simp only [Nat.pow_zero, Nat.div_one] at hsLock
      refine ⟨(st, φ.subst (relSubstOne t)), AdvState.le_refl st,
        Nat.le_add_right _ _, Nat.le_add_right _ _, List.mem_cons_self,
        by rw [isRelSigmaKb_subst]; exact hφS, fun y hy => ?_⟩
      rw [relSat_substOne, lockedEq_eval htLock hy]
      exact hsLock y hy
  | r' + 1, hrem, st, hBase, htLock, hsLock, hRowS, hQS, hΔ => by
      let sNext := tVal / 2 ^ r'
      have hsNext_le : sNext ≤ tVal := Nat.div_le_self _ _
      have hHalfLock : LockedTrue W.dec st (consEnv sNext ρ)
          (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))) := fun y hy => by
        rw [relSat_substZeroInPlace]
        simp only [evalRelTerm, evalRelTerm_half, consEnv_zero, sNext]
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
        exact hsLock y hy
      have hP's : maxBitLen (consEnv sNext ρ) ≤ P'.eval W.m := by
        rw [← hP', maxBitLen_consEnv]
        have htEval := lockedEq_eval htLock (envMatch_witnessEnv st.queried)
        have hsBL : bitLen sNext ≤ bitLen tVal := bitLen_mono hsNext_le
        have htBL : bitLen tVal ≤ ((relLenPoly t.toFunc).comp P).eval W.m := by
          rw [← htEval]; exact relTerm_bitLen_le_poly _ ρ P hρ t
        exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans hsBL htBL)
          (PolyBound.le_eval_max_right _ _ W.m),
          Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
      if hsatNext : RelSat (refOracle W.dec (witnessEnv st.queried)) (consEnv sNext ρ) φ then
        let lk := lockSigmaFormula W st (consEnv sNext ρ) P' hP's φ hφS hMemPhi hsatNext
        let st₁ := lk.1
        have hR1 : st₁.T_rows = st.T_rows := lk.2.2.1
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
        have hRow₁ : st₁.T_rows + r' * rowStep < 2 ^ W.m - 1 := by
          rw [hR1]; rw [Nat.succ_mul] at hRowS; omega
        have hQ₁ : st₁.queried.length + (r' * (dtStep + 2) + 1) * W.Hmax + r' * rowStep < W.B := by
          simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at hQS ⊢; omega
        have outRec := walkPindLoop W ρ P P' t φ Δ stBase tVal bound _hBlen hP' hρ hφS
          hMemPhi hMemPhiT hMemDelta rowStep dtStep walkStep r' (Nat.le_of_succ_le hrem) st₁
          (AdvState.le_trans hBase lk.2.1) (lockedTrue_mono lk.2.1 htLock) lk.2.2.2.2.2 hRow₁
          hQ₁ (deltaListOK_of_const_witnessEnv lk.2.1 lk.2.2.2.1 hΔ)
        rcases outRec with ⟨⟨stF, wF⟩, hleF, hRF, hqF, hmF, hSF, hlF⟩
        dsimp only at hRF hqF
        have hRF' : stF.T_rows ≤ st.T_rows + (r' + 1) * rowStep := by
          rw [hR1] at hRF; rw [Nat.succ_mul]; omega
        have hqF' : stF.queried.length ≤ st.queried.length +
            (((r' + 1) * (dtStep + 2) + 1) * W.Hmax + (r' + 1) * rowStep) := by
          simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at hqF ⊢; omega
        exact ⟨(stF, wF), AdvState.le_trans lk.2.1 hleF, hRF', hqF', hmF, hSF, hlF⟩
      else
        have hRowSub : st.T_rows + rowStep < 2 ^ W.m - 1 := by
          rw [Nat.succ_mul] at hRowS; omega
        have hQSub : st.queried.length + dtStep * W.Hmax + rowStep < W.B := by
          simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at hQS; omega
        exact liftRenamedOut W (fun _ h => .tail _ h) ⟨by rw [Nat.succ_mul]; omega,
          by simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul]; omega⟩
          (walkStep st hBase sNext hsNext_le hRowSub hQSub hHalfLock hsatNext hΔ)
          fun st₁ hle₁ hR₁ hq₁ _ hlφ => by
            match scanAndLockDelta W st₁ ρ P hρ Δ hMemDelta
                (fun δ hm hsf => deltaShape_preserved_of_advLe hle₁ (hΔ δ hm) hsf) with
            | PSum.inr ⟨⟨st₂, w0⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ =>
                dsimp only at hR₂ hq₂
                have hR₂' : st₂.T_rows ≤ st.T_rows + (r' + 1) * rowStep := by
                  rw [hR₂, Nat.succ_mul]; omega
                have hq₂' : st₂.queried.length ≤ st.queried.length +
                    (((r' + 1) * (dtStep + 2) + 1) * W.Hmax + (r' + 1) * rowStep) := by
                  simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul]; omega
                exact ⟨(st₂, w0), AdvState.le_trans hle₁ hle₂, hR₂', hq₂',
                  .tail _ hm₂, hS₂, hl₂⟩
            | PSum.inl hΔ₁ =>
                if hsatT : RelSat (refOracle W.dec (witnessEnv st₁.queried)) ρ
                    (φ.subst (relSubstOne t)) then
                  let lkT := lockSigmaFormula W st₁ ρ P hρ (φ.subst (relSubstOne t))
                    (by rw [isRelSigmaKb_subst]; exact hφS) hMemPhiT hsatT
                  have hRT : lkT.1.T_rows = st₁.T_rows := lkT.2.2.1
                  have h1 : lkT.1.queried.length ≤ st₁.queried.length + W.Hmax := lkT.2.2.2.2.1
                  have hRT' : lkT.1.T_rows ≤ st.T_rows + (r' + 1) * rowStep := by
                    rw [hRT, Nat.succ_mul]; omega
                  have hqT' : lkT.1.queried.length ≤ st.queried.length +
                      (((r' + 1) * (dtStep + 2) + 1) * W.Hmax + (r' + 1) * rowStep) := by
                    simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul]; omega
                  exact ⟨(lkT.1, φ.subst (relSubstOne t)), AdvState.le_trans hle₁ lkT.2.1,
                    hRT', hqT',
                    List.mem_cons_self, by rw [isRelSigmaKb_subst]; exact hφS, lkT.2.2.2.2.2⟩
                else
                  have hRowNext : st₁.T_rows + r' * rowStep < 2 ^ W.m - 1 := by
                    rw [Nat.succ_mul] at hRowS; omega
                  have hQNext : st₁.queried.length + (r' * (dtStep + 2) + 1) * W.Hmax +
                      r' * rowStep < W.B := by
                    simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at hQS ⊢; omega
                  have outRec := walkPindLoop W ρ P P' t φ Δ stBase tVal bound _hBlen hP' hρ hφS
                    hMemPhi hMemPhiT hMemDelta rowStep dtStep walkStep r'
                    (Nat.le_of_succ_le hrem) st₁ (AdvState.le_trans hBase hle₁)
                    (lockedTrue_mono hle₁ htLock) hlφ hRowNext hQNext hΔ₁
                  rcases outRec with ⟨⟨stF, wF⟩, hleF, hRF, hqF, hmF, hSF, hlF⟩
                  dsimp only at hRF hqF
                  have hRF' : stF.T_rows ≤ st.T_rows + (r' + 1) * rowStep := by
                    rw [Nat.succ_mul]; omega
                  have hqF' : stF.queried.length ≤ st.queried.length +
                      (((r' + 1) * (dtStep + 2) + 1) * W.Hmax + (r' + 1) * rowStep) := by
                    simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at hqF ⊢; omega
                  exact ⟨(stF, wF), AdvState.le_trans hle₁ hleF, hRF', hqF', hmF, hSF, hlF⟩


private theorem pb_add_const (p : PolyBound) (k m : Nat) :
    p.eval m + k ≤ (p.add (PolyBound.const k)).eval m := by
  have h := PolyBound.le_eval_add p (PolyBound.const k) m
  rw [PolyBound.eval_const] at h; omega

private theorem pb_add2_const (p q : PolyBound) (k m : Nat) :
    p.eval m + q.eval m + k ≤ (p.add (q.add (PolyBound.const k))).eval m := by
  have h1 := PolyBound.le_eval_add p (q.add (PolyBound.const k)) m
  have h2 := pb_add_const q k m
  omega

private theorem pb_max_add_const_left (p q : PolyBound) (k m : Nat) :
    p.eval m + k ≤ ((p.max q).add (PolyBound.const k)).eval m := by
  have h1 := PolyBound.le_eval_max_left p q m
  have h2 := pb_add_const (p.max q) k m
  omega

private theorem pb_max_add_const_right (p q : PolyBound) (k m : Nat) :
    q.eval m + k ≤ ((p.max q).add (PolyBound.const k)).eval m := by
  have h1 := PolyBound.le_eval_max_right p q m
  have h2 := pb_add_const (p.max q) k m
  omega

private theorem pb_allSharpR_rows (L r : PolyBound) (m : Nat) :
    (L.eval m + 1) * r.eval m ≤ ((L.add (PolyBound.const 1)).mul r).eval m := by
  rw [PolyBound.eval_mul]
  exact Nat.mul_le_mul_right _ (pb_add_const L 1 m)

private theorem pb_allSharpR_dt (L q : PolyBound) (m : Nat) :
    1 + (L.eval m + 1) * (q.eval m + 3) ≤
      ((PolyBound.const 1).add ((L.add (PolyBound.const 1)).mul (q.add (PolyBound.const 3)))).eval m := by
  have h1 := PolyBound.le_eval_add (PolyBound.const 1)
    ((L.add (PolyBound.const 1)).mul (q.add (PolyBound.const 3))) m
  rw [PolyBound.eval_const, PolyBound.eval_mul] at h1
  have h2 := Nat.mul_le_mul (pb_add_const L 1 m) (pb_add_const q 3 m)
  omega

private theorem pb_pind_rows (r₀ L rS : PolyBound) (m : Nat) :
    r₀.eval m + L.eval m * rS.eval m ≤ (r₀.add (L.mul rS)).eval m := by
  have h := PolyBound.le_eval_add r₀ (L.mul rS) m
  rw [PolyBound.eval_mul] at h; exact h

private theorem pb_pind_dt (q₀ L qS : PolyBound) (m : Nat) :
    q₀.eval m + (L.eval m * (qS.eval m + 2) + 4) ≤
      (q₀.add ((L.mul (qS.add (PolyBound.const 2))).add (PolyBound.const 4))).eval m := by
  have h1 := PolyBound.le_eval_add q₀ ((L.mul (qS.add (PolyBound.const 2))).add (PolyBound.const 4)) m
  have h2 := pb_add_const (L.mul (qS.add (PolyBound.const 2))) 4 m
  rw [PolyBound.eval_mul] at h2
  have h3 := Nat.mul_le_mul_left (L.eval m) (pb_add_const qS 2 m)
  omega

private theorem pb_add_const_mul (p : PolyBound) (k m H : Nat) :
    p.eval m * H + k * H ≤ (p.add (PolyBound.const k)).eval m * H := by
  simpa only [Nat.add_mul] using Nat.mul_le_mul_right H (pb_add_const p k m)

private theorem pb_add2_const_mul (p q : PolyBound) (k m H : Nat) :
    p.eval m * H + q.eval m * H + k * H ≤ (p.add (q.add (PolyBound.const k))).eval m * H := by
  simpa only [Nat.add_mul] using Nat.mul_le_mul_right H (pb_add2_const p q k m)

private theorem pb_max_add_const_mul_left (p q : PolyBound) (k m H : Nat) :
    p.eval m * H + k * H ≤ ((p.max q).add (PolyBound.const k)).eval m * H := by
  simpa only [Nat.add_mul] using Nat.mul_le_mul_right H (pb_max_add_const_left p q k m)

private theorem pb_max_add_const_mul_right (p q : PolyBound) (k m H : Nat) :
    q.eval m * H + k * H ≤ ((p.max q).add (PolyBound.const k)).eval m * H := by
  simpa only [Nat.add_mul] using Nat.mul_le_mul_right H (pb_max_add_const_right p q k m)

private theorem pb_allSharpR_dt_mul (L q : PolyBound) (m H : Nat) :
    (1 + (L.eval m + 1) * (q.eval m + 3)) * H ≤
      ((PolyBound.const 1).add ((L.add (PolyBound.const 1)).mul (q.add (PolyBound.const 3)))).eval m *
        H :=
  Nat.mul_le_mul_right H (pb_allSharpR_dt L q m)

private theorem pb_pind_dt_mul (q₀ L qS : PolyBound) (m H : Nat) :
    q₀.eval m * H + (L.eval m * (qS.eval m + 2) + 4) * H ≤
      (q₀.add ((L.mul (qS.add (PolyBound.const 2))).add (PolyBound.const 4))).eval m * H := by
  simpa only [Nat.add_mul] using Nat.mul_le_mul_right H (pb_pind_dt q₀ L qS m)

private inductive ConjDeltaType {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) (φ ψ : RelBussForm ctx) : Type
  | isSigma : IsRelSigmaKb (d + 1) (.conj φ ψ) = true →
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.conj φ ψ) →
      ConjDeltaType dec st ρ φ ψ
  | isShape2 (x : Fin ctx) (u : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      φ = (maxSipserGuard (d + 1)).subst (Fin.cases u (fun _ => .var x)) →
      ψ = shape3Form (d + 1) ctx x u →
      (∃ uv ≤ 2 ^ m - 1,
        LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ))) →
      ConjDeltaType dec st ρ φ ψ
  | isShape5 (x : Fin ctx) (z : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      φ = .neg (.eq z relZeroTerm) →
      ψ = shape6Form (d + 1) ctx x z →
      (∃ zv, 1 ≤ zv ∧ zv ≤ st.T_rows ∧
        LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) →
      ConjDeltaType dec st ρ φ ψ

private noncomputable def conjDeltaView {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {φ ψ : RelBussForm ctx}
    (h : DeltaFormulaOK (d := d) dec st ρ (.conj φ ψ)) :
    ConjDeltaType (d := d) dec st ρ φ ψ := by
  classical
  if hSig : IsRelSigmaKb (d + 1) (.conj φ ψ) = true then
    have hNot : ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.conj φ ψ) := by
      rcases deltaFormulaOK_conj h with ⟨_, hn⟩ | ⟨x, u, _, _, hψ, _⟩ | ⟨x, z, _, _, hψ, _⟩
      · exact hn
      · rw [isRelSigmaKb_conj_eq, hψ, isRelSigmaKb_shape3_false, Bool.and_false] at hSig
        cases hSig
      · rw [isRelSigmaKb_conj_eq, hψ, isRelSigmaKb_shape6_false, Bool.and_false] at hSig
        cases hSig
    exact .isSigma hSig hNot
  else
    if hNeg : ∃ z, φ = .neg (.eq z relZeroTerm) then
      have hex : ∃ x z, ρ x = 2 ^ m - 1 ∧ φ = .neg (.eq z relZeroTerm) ∧
          ψ = shape6Form (d + 1) ctx x z ∧
          (∃ zv, 1 ≤ zv ∧ zv ≤ st.T_rows ∧
            LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) := by
        rcases deltaFormulaOK_conj h with ⟨hs, _⟩ | ⟨_, _, _, hφ, _, _⟩ | ⟨x, z, hx, hφ, hψ, hz⟩
        · exact False.elim (hSig hs)
        · rcases hNeg with ⟨z', hz'⟩
          rw [hz'] at hφ
          simp [maxSipserGuard, RelBussForm.subst] at hφ
        · exact ⟨x, z, hx, hφ, hψ, hz⟩
      obtain ⟨x, hx⟩ := Classical.indefiniteDescription _ hex
      obtain ⟨z, hx, hφ, hψ, hz⟩ := Classical.indefiniteDescription _ hx
      exact .isShape5 x z hx hφ hψ hz
    else
      have hex : ∃ x u, ρ x = 2 ^ m - 1 ∧
          φ = (maxSipserGuard (d + 1)).subst (Fin.cases u (fun _ => .var x)) ∧
          ψ = shape3Form (d + 1) ctx x u ∧
          (∃ uv ≤ 2 ^ m - 1,
            LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ))) := by
        rcases deltaFormulaOK_conj h with ⟨hs, _⟩ | ⟨x, u, hx, hφ, hψ, hu⟩ | ⟨_, z, _, hφ, _, _⟩
        · exact False.elim (hSig hs)
        · exact ⟨x, u, hx, hφ, hψ, hu⟩
        · exact False.elim (hNeg ⟨z, hφ⟩)
      obtain ⟨x, hx⟩ := Classical.indefiniteDescription _ hex
      obtain ⟨u, hx, hφ, hψ, hu⟩ := Classical.indefiniteDescription _ hx
      exact .isShape2 x u hx hφ hψ hu

private inductive ImplDeltaType {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat) (φ ψ : RelBussForm ctx) : Type
  | isSigma : IsRelSigmaKb (d + 1) (.impl φ ψ) = true →
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.impl φ ψ) →
      ImplDeltaType dec st ρ φ ψ
  | isShape4 (x : Fin ctx) (u z : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      φ = .le (relSuccTerm u) z →
      ψ = shape5Form (d + 1) ctx x z →
      (∃ uv zv, uv ≤ st.T_rows ∧ 1 ≤ zv ∧ zv ≤ st.T_rows ∧ uv < zv ∧
        LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ)) ∧
        LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) →
      ImplDeltaType dec st ρ φ ψ

private noncomputable def implDeltaView {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {φ ψ : RelBussForm ctx}
    (h : DeltaFormulaOK (d := d) dec st ρ (.impl φ ψ)) :
    ImplDeltaType (d := d) dec st ρ φ ψ := by
  classical
  if hSig : IsRelSigmaKb (d + 1) (.impl φ ψ) = true then
    have hNot : ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.impl φ ψ) := by
      rcases deltaFormulaOK_impl h with ⟨_, hn⟩ | ⟨x, u, z, hx, hφ, hψ, _⟩
      · exact hn
      · have hf := isRelSigmaKb_shape4_false (d := d) x u z
        have heq : RelBussForm.impl φ ψ = shape4Form (d + 1) ctx x u z := by
          rw [hφ, hψ]; rfl
        rw [heq, hf] at hSig; cases hSig
    exact .isSigma hSig hNot
  else
    have hex : ∃ x u z, ρ x = 2 ^ m - 1 ∧ φ = .le (relSuccTerm u) z ∧
        ψ = shape5Form (d + 1) ctx x z ∧
        (∃ uv zv, uv ≤ st.T_rows ∧ 1 ≤ zv ∧ zv ≤ st.T_rows ∧ uv < zv ∧
          LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ)) ∧
          LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) := by
      rcases deltaFormulaOK_impl h with ⟨hs, _⟩ | ⟨x, u, z, hx, hφ, hψ, huv⟩
      · exact False.elim (hSig hs)
      · exact ⟨x, u, z, hx, hφ, hψ, huv⟩
    obtain ⟨x, hx⟩ := Classical.indefiniteDescription _ hex
    obtain ⟨u, hx⟩ := Classical.indefiniteDescription _ hx
    obtain ⟨z, hx, hφ, hψ, huv⟩ := Classical.indefiniteDescription _ hx
    exact .isShape4 x u z hx hφ hψ huv

private inductive ExBDeltaType {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) : Type
  | isSigma : IsRelSigmaKb (d + 1) (.exB t φ) = true →
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.exB t φ) →
      ExBDeltaType dec st ρ t φ
  | isShape1 (x : Fin ctx) : ρ x = 2 ^ m - 1 →
      t = .var x →
      (∀ u : RelPV1Term ctx, φ.subst (relSubstOne u) = shape2Form (d + 1) ctx x u) →
      ExBDeltaType dec st ρ t φ

private noncomputable def exBDeltaView {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (h : DeltaFormulaOK (d := d) dec st ρ (.exB t φ)) :
    ExBDeltaType (d := d) dec st ρ t φ := by
  classical
  if hSig : IsRelSigmaKb (d + 1) (.exB t φ) = true then
    have hNot : ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.exB t φ) := by
      rcases deltaFormulaOK_exB h with ⟨_, hn⟩ | ⟨x, _, _, hφu⟩
      · exact hn
      · have hφS := isRelSigmaKb_of_exB hSig
        rw [← isRelSigmaKb_subst (d + 1) (relSubstOne t), hφu t, isRelSigmaKb_shape2_false] at hφS
        cases hφS
    exact .isSigma hSig hNot
  else
    have hex : ∃ x, ρ x = 2 ^ m - 1 ∧ t = .var x ∧
        (∀ u : RelPV1Term ctx, φ.subst (relSubstOne u) = shape2Form (d + 1) ctx x u) := by
      rcases deltaFormulaOK_exB h with ⟨hs, _⟩ | ⟨x, hx, ht, hφu⟩
      · exact False.elim (hSig hs)
      · exact ⟨x, hx, ht, hφu⟩
    obtain ⟨x, hx, ht, hφu⟩ := Classical.indefiniteDescription _ hex
    exact .isShape1 x hx ht hφu

private inductive AllBDeltaType {d m B : Nat} (dec : Nat → Option (Sum Bool (Fin (2 ^ m * B))))
    (st : AdvState m B) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) : Type
  | isSigma : IsRelSigmaKb (d + 1) (.allB t φ) = true →
      ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.allB t φ) →
      AllBDeltaType dec st ρ t φ
  | isShape3 (x : Fin ctx) (u : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      t = .var x →
      φ = shape4Form (d + 1) (ctx + 1) x.succ (u.rename Fin.succ) (.var 0) →
      (∃ uv ≤ st.T_rows,
        LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ))) →
      AllBDeltaType dec st ρ t φ
  | isShape6 (x : Fin ctx) (z : RelPV1Term ctx) : ρ x = 2 ^ m - 1 →
      t = iterDblTerm 2 (.var x) →
      φ = shape6Body (d + 1) (ctx + 1) x.succ (z.rename Fin.succ) (.var 0) →
      (∃ zv, 1 ≤ zv ∧ zv ≤ st.T_rows ∧
        LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) →
      AllBDeltaType dec st ρ t φ

private noncomputable def allBDeltaView {d m B : Nat}
    {dec : Nat → Option (Sum Bool (Fin (2 ^ m * B)))} {st : AdvState m B} {ctx : Nat}
    {ρ : Fin ctx → Nat} {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)}
    (h : DeltaFormulaOK (d := d) dec st ρ (.allB t φ)) :
    AllBDeltaType (d := d) dec st ρ t φ := by
  classical
  if hSig : IsRelSigmaKb (d + 1) (.allB t φ) = true then
    have hNot : ¬ RelSat (refOracle dec (witnessEnv st.queried)) ρ (.allB t φ) := by
      rcases deltaFormulaOK_allB h with ⟨_, hn⟩ | ⟨x, u, _, ht, hφ, _⟩ | ⟨x, z, _, ht, hφ, _⟩
      · exact hn
      · have hf := isRelSigmaKb_shape3_false (d := d) x u
        have heq : RelBussForm.allB t φ = shape3Form (d + 1) ctx x u := by
          rw [ht, hφ]; rfl
        rw [heq, hf] at hSig; cases hSig
      · have hf := isRelSigmaKb_shape6_false (d := d) x z
        have heq : RelBussForm.allB t φ = shape6Form (d + 1) ctx x z := by
          rw [ht, hφ]; rfl
        rw [heq, hf] at hSig; cases hSig
    exact .isSigma hSig hNot
  else
    if htVar : ∃ x : Fin ctx, t = .var x then
      have hex : ∃ (x : Fin ctx) (u : RelPV1Term ctx), ρ x = 2 ^ m - 1 ∧ t = .var x ∧
          φ = shape4Form (d + 1) (ctx + 1) x.succ (u.rename Fin.succ) (.var 0) ∧
          (∃ uv ≤ st.T_rows,
            LockedTrue dec st (consEnv uv ρ) (.eq (.var 0) (u.rename Fin.succ))) := by
        rcases deltaFormulaOK_allB h with ⟨hs, _⟩ | ⟨x, u, hx, ht, hφ, hu⟩ | ⟨_, _, _, ht, _, _⟩
        · exact False.elim (hSig hs)
        · exact ⟨x, u, hx, ht, hφ, hu⟩
        · rcases htVar with ⟨x', hx'⟩; rw [hx'] at ht; dsimp only [iterDblTerm, dblTerm] at ht; cases ht
      obtain ⟨x, hx⟩ := Classical.indefiniteDescription _ hex
      obtain ⟨u, hx, ht, hφ, hu⟩ := Classical.indefiniteDescription _ hx
      exact .isShape3 x u hx ht hφ hu
    else
      have hex : ∃ (x : Fin ctx) (z : RelPV1Term ctx),
          ρ x = 2 ^ m - 1 ∧ t = iterDblTerm 2 (.var x) ∧
          φ = shape6Body (d + 1) (ctx + 1) x.succ (z.rename Fin.succ) (.var 0) ∧
          (∃ zv, 1 ≤ zv ∧ zv ≤ st.T_rows ∧
            LockedTrue dec st (consEnv zv ρ) (.eq (.var 0) (z.rename Fin.succ))) := by
        rcases deltaFormulaOK_allB h with ⟨hs, _⟩ | ⟨x, _, _, ht, _, _⟩ | ⟨x, z, hx, ht, hφ, hz⟩
        · exact False.elim (hSig hs)
        · exact False.elim (htVar ⟨x, ht⟩)
        · exact ⟨x, z, hx, ht, hφ, hz⟩
      obtain ⟨x, hx⟩ := Classical.indefiniteDescription _ hex
      obtain ⟨z, hx, ht, hφ, hz⟩ := Classical.indefiniteDescription _ hx
      exact .isShape6 x z hx ht hφ hz

open Classical in
private noncomputable def walkDeriv
    {d : Nat} {topOPVs : List (OPV1Task d)} {extraPoly : PolyBound}
    (W : SipserKPTWitness d topOPVs (fun m => 2 ^ m) extraPoly) :
    ∀ {h ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
      (π : BoundedRelLKBProof .pind (d + 1) (d + 1) 0 h Γ Δ)
      (P : PolyBound) (st : AdvState W.m W.B) (ρ : Fin ctx → Nat),
      maxBitLen ρ ≤ P.eval W.m →
      (∀ task ∈ collectProofOPVs d P π, task ∈ topOPVs) →
      st.T_rows + (rowsBound P π).eval W.m < 2 ^ W.m - 1 →
      st.queried.length + (dtCallsBound P π).eval W.m * W.Hmax +
        (rowsBound P π).eval W.m < W.B →
      (∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st ρ γ) →
      (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st ρ δ) →
      WalkOut W st ((rowsBound P π).eval W.m)
        ((dtCallsBound P π).eval W.m * W.Hmax + (rowsBound P π).eval W.m) ρ Δ
  | _, _, _, _, .ax hG hD, _, st, _, _, _, _, _, hΓ, _ =>
      let hγ := hΓ _ hG
      ⟨(st, _), AdvState.le_refl st, by simp [rowsBound], by simp [dtCallsBound, rowsBound],
        hD, hγ.1, hγ.2⟩
  | _, _, _, _, .basicAx hax hm, _, st, ρ, _, _, _, _, _, _ =>
      ⟨(st, _), AdvState.le_refl st, by simp [rowsBound], by simp [dtCallsBound, rowsBound],
        hm, isRelSigmaKb_of_isRelSigma0b (d + 1) (relHierAx_isRelSigma0b hax),
        fun y _ => relHierAx_sound (refOracle W.dec y) ρ hax⟩
  | _, _, _, _, .botL hG, _, _, _, _, _, _, _, hΓ, _ =>
      False.elim (by have hbot := lockedTrue_eval (hΓ .bot hG).2; simp [RelSat] at hbot)
  | _, _, _, _, .topR hm, _, st, _, _, _, _, _, _, _ =>
      ⟨(st, .top), AdvState.le_refl st, by simp [rowsBound], by simp [dtCallsBound, rowsBound],
        hm, isRelSigmaKb_of_isRelSigma0b (d + 1) rfl, fun _ _ => trivial⟩
  | _, _, _, _, .eqRefl t hm, _, st, _, _, _, _, _, _, _ =>
      ⟨(st, .eq t t), AdvState.le_refl st, by simp [rowsBound], by simp [dtCallsBound, rowsBound],
        hm, isRelSigmaKb_of_isRelSigma0b (d + 1) rfl, fun _ _ => rfl⟩
  | _, _, _, _, .eqSubst t₁ t₂ φ h0b, _, st, ρ, _, _, _, _, hΓ, _ =>
      let heq := (hΓ (.eq t₁ t₂) List.mem_cons_self).2
      let hφ := (hΓ (φ.subst (relSubstOne t₁)) (.tail _ List.mem_cons_self)).2
      ⟨(st, φ.subst (relSubstOne t₂)), AdvState.le_refl st, by simp [rowsBound],
        by simp [dtCallsBound, rowsBound], List.mem_cons_self,
        isRelSigmaKb_of_isRelSigma0b (d + 1) (by rw [isRelSigma0b_subst]; exact h0b),
        fun y hy => by
          have e1 := heq y hy
          have e2 := hφ y hy
          simp only [RelSat] at e1
          rw [relSat_substOne] at e2 ⊢
          rwa [← e1]⟩
  | _, _, _, _, .weaken hG hD sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      let ⟨p, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W sub P st ρ hρ
        (fun t ht => hTasks t (List.mem_append_right _ ht)) hRow hQ
        (fun γ hm => hΓ γ (hG γ hm)) (fun δ hm => hΔ δ (hD δ hm))
      ⟨p, hle, hR, hq, hD p.2 hm, hS, hl⟩
  | _, _, _, Δ, .negL (φ := φ) sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      let hNeg := hΓ (.neg φ) List.mem_cons_self
      let hφS : IsRelSigmaKb (d + 1) φ = true := isRelSigmaKb_of_neg hNeg.1
      have hΔ' : ∀ δ ∈ φ :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
        (List.mem_cons.mp hm).elim
          (fun heq => by rw [heq]; exact .isSigma hφS (lockedTrue_eval hNeg.2))
          (fun hm' => hΔ δ hm')
      let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W sub P st ρ hρ
        (fun t ht => hTasks t (List.mem_append_right _ ht)) hRow hQ
        (fun γ hm => hΓ γ (.tail _ hm)) hΔ'
      memConsCase hm
        (fun heq => False.elim (by
          have h1 := hNeg.2 (witnessEnv st'.queried) (envMatch_witness_of_advLe hle)
          have h2 := lockedTrue_eval hl
          rw [heq] at h2
          exact h1 h2))
        (fun hm' => ⟨⟨st', w⟩, hle, hR, hq, hm', hS, hl⟩)
  | _, _, Γ, _, .negR (Δ := Δ) (φ := φ) sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ => by
      let hNeg := deltaFormulaOK_neg (hΔ (.neg φ) List.mem_cons_self)
      let hφS : IsRelSigmaKb (d + 1) φ = true := isRelSigmaKb_of_neg hNeg.1
      have hsat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ :=
        Classical.byContradiction fun h => hNeg.2 h
      have hMemPhi : checkTask d φ P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      let lk := lockSigmaFormula W st ρ P hρ φ hφS hMemPhi hsat
      let st₁ := lk.1
      have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
      have hΓ₁ : ∀ γ ∈ φ :: Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
        fun γ hm => (List.mem_cons.mp hm).elim
          (fun heq => by rw [heq]; exact ⟨hφS, lk.2.2.2.2.2⟩)
          (fun hm' => ⟨(hΓ γ hm').1, lockedTrue_mono lk.2.1 (hΓ γ hm').2⟩)
      have hΔ₁ : ∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st₁ ρ δ :=
        deltaListOK_of_const_witnessEnv lk.2.1 lk.2.2.2.1 fun δ hm => hΔ δ (.tail _ hm)
      have hRow₁ : st₁.T_rows + (rowsBound P sub).eval W.m < 2 ^ W.m - 1 := by
        rw [lk.2.2.1]; simpa [rowsBound] using hRow
      have hDt := Nat.mul_le_mul_right W.Hmax (pb_add_const (dtCallsBound P sub) 1 W.m)
      rw [Nat.add_mul, Nat.one_mul] at hDt
      have hQ₁ : st₁.queried.length + (dtCallsBound P sub).eval W.m * W.Hmax +
          (rowsBound P sub).eval W.m < W.B := by
        dsimp only [dtCallsBound, rowsBound] at hQ; omega
      let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W sub P st₁ ρ hρ
        (fun t ht => hTasks t (List.mem_append_right _ ht)) hRow₁ hQ₁ hΓ₁ hΔ₁
      dsimp only at hR hq
      have hR' : st'.T_rows ≤ st.T_rows + (rowsBound P (.negR sub)).eval W.m := by
        rw [lk.2.2.1] at hR; exact hR
      have hq' : st'.queried.length ≤ st.queried.length +
          ((dtCallsBound P (.negR sub)).eval W.m * W.Hmax + (rowsBound P (.negR sub)).eval W.m) := by
        dsimp only [dtCallsBound, rowsBound]; omega
      exact ⟨(st', w), AdvState.le_trans lk.2.1 hle, hR', hq', .tail _ hm, hS, hl⟩
  | _, _, _, Δ, .conjL (φ := φ) (ψ := ψ) sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      let hConj := hΓ (.conj φ ψ) List.mem_cons_self
      have hS_both : IsRelSigmaKb (d + 1) φ = true ∧ IsRelSigmaKb (d + 1) ψ = true := by
        simpa [isRelSigmaKb_conj_eq, Bool.and_eq_true] using hConj.1
      have hΓ' : ∀ γ ∈ φ :: ψ :: _, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st ρ γ :=
        fun γ hm => (List.mem_cons.mp hm).elim
          (fun heq => by rw [heq]; exact ⟨hS_both.1, fun y hy => (hConj.2 y hy).1⟩)
          (fun hm1 => (List.mem_cons.mp hm1).elim
            (fun heq => by rw [heq]; exact ⟨hS_both.2, fun y hy => (hConj.2 y hy).2⟩)
            (fun hm' => hΓ γ (.tail _ hm')))
      walkDeriv W sub P st ρ hρ (fun t ht => hTasks t (List.mem_append_right _ ht)) hRow hQ hΓ' hΔ
  | _, _, Γ, _, .conjR (Δ := Δ) (φ := φ) (ψ := ψ) d₁ d₂, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (mem_collectFormTasks (.tail _ hm) hS)))))
      have hMemPhi : checkTask d φ P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self)))
      have hMemPsi : checkTask d ψ P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ List.mem_cons_self))))
      have hTasks₁ : ∀ task ∈ collectProofOPVs d P d₁, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_left _ (List.mem_append_right _ ht))
      have hTasks₂ : ∀ task ∈ collectProofOPVs d P d₂, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      have hΔTail : ∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm => hΔ δ (.tail _ hm)
      have hRowAdd := PolyBound.le_eval_add (rowsBound P d₁) (rowsBound P d₂) W.m
      have hDtAdd := pb_add2_const_mul (dtCallsBound P d₁) (dtCallsBound P d₂) 4 W.m W.Hmax
      have hR₁Bd : st.T_rows + (rowsBound P d₁).eval W.m < 2 ^ W.m - 1 := by
        dsimp only [rowsBound] at hRow; omega
      have hQ₁Bd : st.queried.length + (dtCallsBound P d₁).eval W.m * W.Hmax +
          (rowsBound P d₁).eval W.m < W.B := by
        dsimp only [dtCallsBound, rowsBound] at hQ; omega
      match conjDeltaView (hΔ (.conj φ ψ) List.mem_cons_self) with
      | .isSigma hConjS hConjNot =>
          have hS_both : IsRelSigmaKb (d + 1) φ = true ∧ IsRelSigmaKb (d + 1) ψ = true := by
            simpa [isRelSigmaKb_conj_eq, Bool.and_eq_true] using hConjS
          if hφSat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ then
            have hψNot : ¬ RelSat (refOracle W.dec (witnessEnv st.queried)) ρ ψ :=
              fun h => hConjNot ⟨hφSat, h⟩
            let lkφ := lockSigmaFormula W st ρ P hρ φ hS_both.1 hMemPhi hφSat
            let st₁ := lkφ.1
            have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lkφ.2.2.2.2.1
            have hRφ : st₁.T_rows = st.T_rows := lkφ.2.2.1
            have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
              rw [hRφ]; dsimp only [rowsBound] at hRow; omega
            have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                (rowsBound P d₂).eval W.m < W.B := by
              dsimp only [dtCallsBound, rowsBound] at hQ; omega
            have hΓ₁ : ∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
              fun γ hm => ⟨(hΓ γ hm).1, lockedTrue_mono lkφ.2.1 (hΓ γ hm).2⟩
            have hw1 : witnessEnv st₁.queried = witnessEnv st.queried := lkφ.2.2.2.1
            have hΔ₁ : ∀ δ ∈ ψ :: Δ, DeltaFormulaOK (d := d) W.dec st₁ ρ δ := fun δ hm =>
              (List.mem_cons.mp hm).elim
                (fun heq => by rw [heq]; exact .isSigma hS_both.2 (by rw [hw1]; exact hψNot))
                (fun hm' => deltaFormulaOK_of_const_witnessEnv lkφ.2.1 lkφ.2.2.2.1 (hΔTail δ hm'))
            let ⟨⟨st₂, w⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
              walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₁ hΔ₁
            have hR₂' : st₂.T_rows ≤ st.T_rows + (rowsBound P d₂).eval W.m := by
              dsimp only at hR₂; rwa [hRφ] at hR₂
            have hq₂' : st₂.queried.length ≤ st₁.queried.length +
                ((dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m) := hq₂
            memConsCase hm₂
              (fun heq => ⟨(st₂, .conj φ ψ), AdvState.le_trans lkφ.2.1 hle₂,
                by dsimp only; dsimp only [rowsBound]; omega,
                by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
                List.mem_cons_self, hConjS,
                fun y hy => ⟨lkφ.2.2.2.2.2 y (envMatch_of_advLe hle₂ hy), by rw [← heq]; exact hl₂ y hy⟩⟩)
              (fun hm' => ⟨(st₂, w), AdvState.le_trans lkφ.2.1 hle₂,
                by dsimp only; dsimp only [rowsBound]; omega,
                by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
                .tail _ hm', hS₂, hl₂⟩)
          else
            have hΔ₀ : ∀ δ ∈ φ :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
              (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hS_both.1 hφSat)
                (fun hm' => hΔTail δ hm')
            finishAfterPrincipal W P ρ hρ st
              (rB₂ := (rowsBound P d₂).eval W.m)
              (qB₂ := (dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m)
              φ Δ (.conj φ ψ :: Δ) hMemDelta hΔTail (fun _ hw => .tail _ hw)
              (by dsimp only [dtCallsBound, rowsBound]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
              (walkDeriv W d₁ P st ρ hρ hTasks₁ hR₁Bd hQ₁Bd hΓ hΔ₀)
              fun st₁ hle₁ hR₁ hq₁ hlφ hΔ₁ => by
                if hψSat : RelSat (refOracle W.dec (witnessEnv st₁.queried)) ρ ψ then
                  let lkψ := lockSigmaFormula W st₁ ρ P hρ ψ hS_both.2 hMemPsi hψSat
                  have h1 : lkψ.1.queried.length ≤ st₁.queried.length + W.Hmax := lkψ.2.2.2.2.1
                  have hWLe : W.Hmax ≤ (dtCallsBound P d₂).eval W.m * W.Hmax :=
                    Nat.le_mul_of_pos_left W.Hmax ((dtCallsBound P d₂).eval_pos W.m)
                  exact ⟨(lkψ.1, .conj φ ψ), lkψ.2.1,
                    by dsimp only; rw [lkψ.2.2.1]; exact Nat.le_add_right _ _,
                    by dsimp only; omega, List.mem_cons_self, hConjS,
                    fun y hy => ⟨hlφ y (envMatch_of_advLe lkψ.2.1 hy), lkψ.2.2.2.2.2 y hy⟩⟩
                else
                  have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
                    dsimp only [rowsBound] at hRow; omega
                  have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                      (rowsBound P d₂).eval W.m < W.B := by
                    dsimp only [dtCallsBound, rowsBound] at hQ; omega
                  have hΓ₁ : ∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
                    fun γ hm => ⟨(hΓ γ hm).1, lockedTrue_mono hle₁ (hΓ γ hm).2⟩
                  have hΔ₂ : ∀ δ ∈ ψ :: Δ, DeltaFormulaOK (d := d) W.dec st₁ ρ δ := fun δ hm =>
                    (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hS_both.2 hψSat)
                      (fun hm' => hΔ₁ δ hm')
                  let ⟨⟨st₂, w₂⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
                    walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₁ hΔ₂
                  dsimp only at hR₂ hq₂
                  exact memConsCase hm₂
                    (fun heq => ⟨(st₂, .conj φ ψ), hle₂, by dsimp only; omega, by dsimp only; omega,
                      List.mem_cons_self, hConjS,
                      fun y hy => ⟨hlφ y (envMatch_of_advLe hle₂ hy), by rw [← heq]; exact hl₂ y hy⟩⟩)
                    (fun hm' => ⟨(st₂, w₂), hle₂, by dsimp only; omega, by dsimp only; omega,
                      .tail _ hm', hS₂, hl₂⟩)
      | .isShape2 x u hx hφeq hψeq hUex => by
          obtain ⟨uv, huvBd, huLock⟩ := Classical.indefiniteDescription _ hUex
          have hGuardS : IsRelSigmaKb (d + 1) φ = true := by
            rw [hφeq, isRelSigmaKb_subst]; exact isRelSigmaKb_maxSipserGuard (Nat.succ_pos d)
          if hGsat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ then
            have hu_le_T : uv ≤ st.T_rows := by
              have huEq := lockedEq_eval huLock (envMatch_witnessEnv st.queried)
              rw [← huEq]
              exact maxSipserGuard_true_implies_le_T_rows W.hm W.dec W.survEmbed W.hSipserBridge
                st ρ x u hx (by rw [huEq]; exact huvBd) (by rwa [← hφeq])
            have hRow₂ : st.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
              dsimp only [rowsBound] at hRow; omega
            have hQ₂ : st.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                (rowsBound P d₂).eval W.m < W.B := by
              dsimp only [dtCallsBound, rowsBound] at hQ; omega
            have hΔ₁ : ∀ δ ∈ ψ :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
              (List.mem_cons.mp hm).elim
                (fun heq => by rw [heq, hψeq]; exact .shape3 hx ⟨uv, hu_le_T, huLock⟩)
                (fun hm' => hΔTail δ hm')
            let ⟨⟨st₂, w₂⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
              walkDeriv W d₂ P st ρ hρ hTasks₂ hRow₂ hQ₂ hΓ hΔ₁
            dsimp only at hR₂ hq₂
            exact memConsCase hm₂
              (fun heq => False.elim (by rw [heq, hψeq, isRelSigmaKb_shape3_false] at hS₂; cases hS₂))
              (fun hm' => ⟨(st₂, w₂), hle₂,
                by dsimp only; dsimp only [rowsBound]; omega,
                by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
                .tail _ hm', hS₂, hl₂⟩)
          else
            have hΔ₀ : ∀ δ ∈ φ :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
              (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hGuardS hGsat)
                (fun hm' => hΔTail δ hm')
            exact finishAfterPrincipal W P ρ hρ st
              (rB₂ := (rowsBound P d₂).eval W.m)
              (qB₂ := (dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m)
              φ Δ (.conj φ ψ :: Δ) hMemDelta hΔTail (fun _ hw => .tail _ hw)
              (by dsimp only [dtCallsBound, rowsBound]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
              (walkDeriv W d₁ P st ρ hρ hTasks₁ hR₁Bd hQ₁Bd hΓ hΔ₀)
              fun st₁ hle₁ hR₁ hq₁ hlφ hΔ₁ => by
                have huLock₁ := lockedTrue_mono hle₁ huLock
                have hu_le_T : uv ≤ st₁.T_rows := by
                  have huEq := lockedEq_eval huLock₁ (envMatch_witnessEnv st₁.queried)
                  rw [← huEq]
                  exact maxSipserGuard_true_implies_le_T_rows W.hm W.dec W.survEmbed W.hSipserBridge
                    st₁ ρ x u hx (by rw [huEq]; exact huvBd) (by rw [← hφeq]; exact lockedTrue_eval hlφ)
                have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
                  dsimp only [rowsBound] at hRow; omega
                have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                    (rowsBound P d₂).eval W.m < W.B := by
                  dsimp only [dtCallsBound, rowsBound] at hQ; omega
                have hΓ₁ : ∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
                  fun γ hm => ⟨(hΓ γ hm).1, lockedTrue_mono hle₁ (hΓ γ hm).2⟩
                have hΔ₂ : ∀ δ ∈ ψ :: Δ, DeltaFormulaOK (d := d) W.dec st₁ ρ δ := fun δ hm =>
                  (List.mem_cons.mp hm).elim
                    (fun heq => by rw [heq, hψeq]; exact .shape3 hx ⟨uv, hu_le_T, huLock₁⟩)
                    (fun hm' => hΔ₁ δ hm')
                let ⟨⟨st₂, w₂⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
                  walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₁ hΔ₂
                dsimp only at hR₂ hq₂
                exact memConsCase hm₂
                  (fun heq => False.elim (by rw [heq, hψeq, isRelSigmaKb_shape3_false] at hS₂; cases hS₂))
                  (fun hm' => ⟨(st₂, w₂), hle₂, by dsimp only; omega, by dsimp only; omega,
                    .tail _ hm', hS₂, hl₂⟩)
      | .isShape5 x z hx hφeq hψeq hZex => by
          obtain ⟨zv, hz1, hzT, hzLock⟩ := Classical.indefiniteDescription _ hZex
          have hRow₂ : st.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
            dsimp only [rowsBound] at hRow; omega
          have hQ₂ : st.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
              (rowsBound P d₂).eval W.m < W.B := by
            dsimp only [dtCallsBound, rowsBound] at hQ; omega
          have hΔ₂ : ∀ δ ∈ ψ :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
            (List.mem_cons.mp hm).elim
              (fun heq => by rw [heq, hψeq]; exact .shape6 hx ⟨zv, hz1, hzT, hzLock⟩)
              (fun hm' => hΔTail δ hm')
          let ⟨⟨st₂, w₂⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
            walkDeriv W d₂ P st ρ hρ hTasks₂ hRow₂ hQ₂ hΓ hΔ₂
          dsimp only at hR₂ hq₂
          exact memConsCase hm₂
            (fun heq => False.elim (by rw [heq, hψeq, isRelSigmaKb_shape6_false] at hS₂; cases hS₂))
            (fun hm' => ⟨(st₂, w₂), hle₂,
              by dsimp only; dsimp only [rowsBound]; omega,
              by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
              .tail _ hm', hS₂, hl₂⟩)
  | _, _, _, Δ, .disjL (Γ := Γ) (φ := φ) (ψ := ψ) d₁ d₂, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      let hDisj := hΓ (.disj φ ψ) List.mem_cons_self
      have hS_both : IsRelSigmaKb (d + 1) φ = true ∧ IsRelSigmaKb (d + 1) ψ = true := by
        simpa [isRelSigmaKb_disj_eq, Bool.and_eq_true] using hDisj.1
      have hMemPhi : checkTask d φ P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self)))
      have hMemPsi : checkTask d ψ P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ List.mem_cons_self))))
      have hTasks₁ : ∀ task ∈ collectProofOPVs d P d₁, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_left _ (List.mem_append_right _ ht))
      have hTasks₂ : ∀ task ∈ collectProofOPVs d P d₂, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      have hDt1 : (dtCallsBound P d₁).eval W.m * W.Hmax + W.Hmax ≤
          (dtCallsBound P (.disjL d₁ d₂)).eval W.m * W.Hmax := by
        simpa [dtCallsBound, Nat.one_mul] using
          pb_max_add_const_mul_left (dtCallsBound P d₁) (dtCallsBound P d₂) 1 W.m W.Hmax
      have hDt2 : (dtCallsBound P d₂).eval W.m * W.Hmax + W.Hmax ≤
          (dtCallsBound P (.disjL d₁ d₂)).eval W.m * W.Hmax := by
        simpa [dtCallsBound, Nat.one_mul] using
          pb_max_add_const_mul_right (dtCallsBound P d₁) (dtCallsBound P d₂) 1 W.m W.Hmax
      have hrm1 := PolyBound.le_eval_max_left (rowsBound P d₁) (rowsBound P d₂) W.m
      have hrm2 := PolyBound.le_eval_max_right (rowsBound P d₁) (rowsBound P d₂) W.m
      if hφSat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ then
        let lk := lockSigmaFormula W st ρ P hρ φ hS_both.1 hMemPhi hφSat
        let st₁ := lk.1
        have hRow₁ : st₁.T_rows + (rowsBound P d₁).eval W.m < 2 ^ W.m - 1 := by
          rw [lk.2.2.1]; dsimp only [rowsBound] at hRow; omega
        have hQ₁ : st₁.queried.length + (dtCallsBound P d₁).eval W.m * W.Hmax +
            (rowsBound P d₁).eval W.m < W.B := by
          have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
          dsimp only [dtCallsBound, rowsBound] at hQ hDt1; omega
        have hΓ₁ : ∀ γ ∈ φ :: Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
          fun γ hm => (List.mem_cons.mp hm).elim
            (fun heq => by rw [heq]; exact ⟨hS_both.1, lk.2.2.2.2.2⟩)
            (fun hm' => ⟨(hΓ γ (.tail _ hm')).1, lockedTrue_mono lk.2.1 (hΓ γ (.tail _ hm')).2⟩)
        let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W d₁ P st₁ ρ hρ hTasks₁ hRow₁ hQ₁
          hΓ₁ (deltaListOK_of_const_witnessEnv lk.2.1 lk.2.2.2.1 hΔ)
        have hR' : st'.T_rows ≤ st₁.T_rows + (rowsBound P d₁).eval W.m := hR
        have hq' : st'.queried.length ≤ st₁.queried.length +
            ((dtCallsBound P d₁).eval W.m * W.Hmax + (rowsBound P d₁).eval W.m) := hq
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
        ⟨(st', w), AdvState.le_trans lk.2.1 hle,
          by dsimp only; rw [lk.2.2.1] at hR'; dsimp only [rowsBound]; omega,
          by dsimp only; dsimp only [dtCallsBound, rowsBound] at hDt1 ⊢; omega,
          hm, hS, hl⟩
      else
        have hψSat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ ψ :=
          (lockedTrue_eval hDisj.2).elim (fun h => False.elim (hφSat h)) id
        let lk := lockSigmaFormula W st ρ P hρ ψ hS_both.2 hMemPsi hψSat
        let st₁ := lk.1
        have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
          rw [lk.2.2.1]; dsimp only [rowsBound] at hRow; omega
        have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
            (rowsBound P d₂).eval W.m < W.B := by
          have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
          dsimp only [dtCallsBound, rowsBound] at hQ hDt2; omega
        have hΓ₂ : ∀ γ ∈ ψ :: Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
          fun γ hm => (List.mem_cons.mp hm).elim
            (fun heq => by rw [heq]; exact ⟨hS_both.2, lk.2.2.2.2.2⟩)
            (fun hm' => ⟨(hΓ γ (.tail _ hm')).1, lockedTrue_mono lk.2.1 (hΓ γ (.tail _ hm')).2⟩)
        let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂
          hΓ₂ (deltaListOK_of_const_witnessEnv lk.2.1 lk.2.2.2.1 hΔ)
        have hR' : st'.T_rows ≤ st₁.T_rows + (rowsBound P d₂).eval W.m := hR
        have hq' : st'.queried.length ≤ st₁.queried.length +
            ((dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m) := hq
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
        ⟨(st', w), AdvState.le_trans lk.2.1 hle,
          by dsimp only; rw [lk.2.2.1] at hR'; dsimp only [rowsBound]; omega,
          by dsimp only; dsimp only [dtCallsBound, rowsBound] at hDt2 ⊢; omega,
          hm, hS, hl⟩
  | _, _, _, _, .disjR (Δ := Δ) (φ := φ) (ψ := ψ) sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      let hDisj := deltaFormulaOK_disj (hΔ (.disj φ ψ) List.mem_cons_self)
      have hS_both : IsRelSigmaKb (d + 1) φ = true ∧ IsRelSigmaKb (d + 1) ψ = true := by
        simpa [isRelSigmaKb_disj_eq, Bool.and_eq_true] using hDisj.1
      have hΔ' : ∀ δ ∈ φ :: ψ :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
        (List.mem_cons.mp hm).elim
          (fun heq => by rw [heq]; exact .isSigma hS_both.1 (fun h => hDisj.2 (Or.inl h)))
          (fun hm1 => (List.mem_cons.mp hm1).elim
            (fun heq2 => by rw [heq2]; exact .isSigma hS_both.2 (fun h => hDisj.2 (Or.inr h)))
            (fun hm' => hΔ δ (.tail _ hm')))
      let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W sub P st ρ hρ
        (fun t ht => hTasks t (List.mem_append_right _ ht)) hRow hQ hΓ hΔ'
      memConsCase hm
        (fun heq => ⟨(st', .disj φ ψ), hle, hR, hq, List.mem_cons_self, hDisj.1,
          fun y hy => Or.inl (by rw [← heq]; exact hl y hy)⟩)
        (fun hm1 => memConsCase hm1
          (fun heq2 => ⟨(st', .disj φ ψ), hle, hR, hq, List.mem_cons_self, hDisj.1,
            fun y hy => Or.inr (by rw [← heq2]; exact hl y hy)⟩)
          (fun hm' => ⟨(st', w), hle, hR, hq, .tail _ hm', hS, hl⟩))
  | _, _, _, Δ, .implL (Γ := Γ) (φ := φ) (ψ := ψ) d₁ d₂, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      let hImpl := hΓ (.impl φ ψ) List.mem_cons_self
      have hS_both := isRelSigmaKb_of_impl hImpl.1
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (mem_collectFormTasks hm hS)))))
      have hMemPsi : checkTask d ψ P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ List.mem_cons_self))))
      have hTasks₁ : ∀ task ∈ collectProofOPVs d P d₁, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_left _ (List.mem_append_right _ ht))
      have hTasks₂ : ∀ task ∈ collectProofOPVs d P d₂, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      have hRowAdd := PolyBound.le_eval_add (rowsBound P d₁) (rowsBound P d₂) W.m
      have hDtAdd := pb_add2_const_mul (dtCallsBound P d₁) (dtCallsBound P d₂) 3 W.m W.Hmax
      if hφSat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ then
        let lk := lockSigmaFormula W st ρ P hρ ψ hS_both.2 hMemPsi (lockedTrue_eval hImpl.2 hφSat)
        let st₁ := lk.1
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
        have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
          rw [lk.2.2.1]; dsimp only [rowsBound] at hRow; omega
        have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
            (rowsBound P d₂).eval W.m < W.B := by
          dsimp only [dtCallsBound, rowsBound] at hQ; omega
        have hΓ₂ : ∀ γ ∈ ψ :: Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
          fun γ hm => (List.mem_cons.mp hm).elim
            (fun heq => by rw [heq]; exact ⟨hS_both.2, lk.2.2.2.2.2⟩)
            (fun hm' => ⟨(hΓ γ (.tail _ hm')).1, lockedTrue_mono lk.2.1 (hΓ γ (.tail _ hm')).2⟩)
        let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂
          hΓ₂ (deltaListOK_of_const_witnessEnv lk.2.1 lk.2.2.2.1 hΔ)
        have hR' : st'.T_rows ≤ st₁.T_rows + (rowsBound P d₂).eval W.m := hR
        have hq' : st'.queried.length ≤ st₁.queried.length +
            ((dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m) := hq
        ⟨(st', w), AdvState.le_trans lk.2.1 hle,
          by dsimp only; rw [lk.2.2.1] at hR'; dsimp only [rowsBound]; omega,
          by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
          hm, hS, hl⟩
      else
        have hRow₁ : st.T_rows + (rowsBound P d₁).eval W.m < 2 ^ W.m - 1 := by
          dsimp only [rowsBound] at hRow; omega
        have hQ₁ : st.queried.length + (dtCallsBound P d₁).eval W.m * W.Hmax +
            (rowsBound P d₁).eval W.m < W.B := by
          dsimp only [dtCallsBound, rowsBound] at hQ; omega
        have hΔ₀ : ∀ δ ∈ φ :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
          (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hS_both.1 hφSat)
            (fun hm' => hΔ δ hm')
        finishAfterPrincipal W P ρ hρ st φ Δ Δ hMemDelta hΔ (fun _ hw => hw)
          (by dsimp only [dtCallsBound, rowsBound]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
          (walkDeriv W d₁ P st ρ hρ hTasks₁ hRow₁ hQ₁ (fun γ hm => hΓ γ (.tail _ hm)) hΔ₀)
          fun st₁ hle₁ _ _ hlφ hΔ₁ =>
            have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
              dsimp only [rowsBound] at hRow; omega
            have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                (rowsBound P d₂).eval W.m < W.B := by
              dsimp only [dtCallsBound, rowsBound] at hQ; omega
            have hΓ₂ : ∀ γ ∈ ψ :: Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
              fun γ hm => (List.mem_cons.mp hm).elim
                (fun heq => by
                  rw [heq]
                  exact ⟨hS_both.2, fun y hy => hImpl.2 y (envMatch_of_advLe hle₁ hy) (hlφ y hy)⟩)
                (fun hm' => ⟨(hΓ γ (.tail _ hm')).1, lockedTrue_mono hle₁ (hΓ γ (.tail _ hm')).2⟩)
            walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₂ hΔ₁
  | _, _, Γ, _, .implR (Δ := Δ) (φ := φ) (ψ := ψ) sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      have hDtAdd := pb_add_const_mul (dtCallsBound P sub) 1 W.m W.Hmax
      match implDeltaView (hΔ (.impl φ ψ) List.mem_cons_self) with
      | .isSigma hImplS hImplNot => by
          have hS_both := isRelSigmaKb_of_impl hImplS
          have hφSat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ φ :=
            Classical.byContradiction fun h => hImplNot fun hp => False.elim (h hp)
          have hψNot : ¬ RelSat (refOracle W.dec (witnessEnv st.queried)) ρ ψ :=
            fun hq => hImplNot fun _ => hq
          have hMemPhi : checkTask d φ P ∈ topOPVs :=
            hTasks _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
          let lk := lockSigmaFormula W st ρ P hρ φ hS_both.1 hMemPhi hφSat
          let st₁ := lk.1
          have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
          have hΓ₁ : ∀ γ ∈ φ :: Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
            fun γ hm => (List.mem_cons.mp hm).elim
              (fun heq => by rw [heq]; exact ⟨hS_both.1, lk.2.2.2.2.2⟩)
              (fun hm' => ⟨(hΓ γ hm').1, lockedTrue_mono lk.2.1 (hΓ γ hm').2⟩)
          have hw1 : witnessEnv st₁.queried = witnessEnv st.queried := lk.2.2.2.1
          have hΔ₁ : ∀ δ ∈ ψ :: Δ, DeltaFormulaOK (d := d) W.dec st₁ ρ δ := fun δ hm =>
            (List.mem_cons.mp hm).elim
              (fun heq => by rw [heq]; exact .isSigma hS_both.2 (by rw [hw1]; exact hψNot))
              (fun hm' => deltaFormulaOK_of_const_witnessEnv lk.2.1 lk.2.2.2.1
                (hΔ δ (.tail _ hm')))
          have hRow₁ : st₁.T_rows + (rowsBound P sub).eval W.m < 2 ^ W.m - 1 := by
            rw [lk.2.2.1]; simpa [rowsBound] using hRow
          have hQ₁ : st₁.queried.length + (dtCallsBound P sub).eval W.m * W.Hmax +
              (rowsBound P sub).eval W.m < W.B := by
            dsimp only [dtCallsBound, rowsBound] at hQ; omega
          let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W sub P st₁ ρ hρ
            (fun t ht => hTasks t (List.mem_append_right _ ht)) hRow₁ hQ₁ hΓ₁ hΔ₁
          dsimp only at hR hq
          exact memConsCase hm
            (fun heq => ⟨(st', .impl φ ψ), AdvState.le_trans lk.2.1 hle,
              by dsimp only; rw [lk.2.2.1] at hR; exact hR,
              by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
              List.mem_cons_self, hImplS, fun y hy _ => by rw [← heq]; exact hl y hy⟩)
            (fun hm' => ⟨(st', w), AdvState.le_trans lk.2.1 hle,
              by dsimp only; rw [lk.2.2.1] at hR; exact hR,
              by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
              .tail _ hm', hS, hl⟩)
      | .isShape4 x _ z hx hφeq hψeq hUex => by
          obtain ⟨uv, huv⟩ := Classical.indefiniteDescription _ hUex
          obtain ⟨zv, _, hz1, hzT, _, huLock, hzLock⟩ := Classical.indefiniteDescription _ huv
          have hΓ₁ : ∀ γ ∈ φ :: Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st ρ γ :=
            fun γ hm => (List.mem_cons.mp hm).elim
              (fun heq => by
                rw [heq, hφeq]
                refine ⟨isRelSigmaKb_of_isRelSigma0b (d + 1) rfl, fun y hy => ?_⟩
                have huEq := lockedEq_eval huLock hy
                have hzEq := lockedEq_eval hzLock hy
                simp only [RelSat, evalRelTerm_succ, huEq, hzEq]; omega)
              (fun hm' => hΓ γ hm')
          have hΔ₁ : ∀ δ ∈ ψ :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
            (List.mem_cons.mp hm).elim
              (fun heq => by rw [heq, hψeq]; exact .shape5 hx ⟨zv, hz1, hzT, hzLock⟩)
              (fun hm' => hΔ δ (.tail _ hm'))
          have hRow₁ : st.T_rows + (rowsBound P sub).eval W.m < 2 ^ W.m - 1 := by
            simpa [rowsBound] using hRow
          have hQ₁ : st.queried.length + (dtCallsBound P sub).eval W.m * W.Hmax +
              (rowsBound P sub).eval W.m < W.B := by
            dsimp only [dtCallsBound, rowsBound] at hQ; omega
          let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W sub P st ρ hρ
            (fun t ht => hTasks t (List.mem_append_right _ ht)) hRow₁ hQ₁ hΓ₁ hΔ₁
          dsimp only at hR hq
          exact memConsCase hm
            (fun heq => False.elim (by rw [heq, hψeq, isRelSigmaKb_shape5_false] at hS; cases hS))
            (fun hm' => ⟨(st', w), hle, hR,
              by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
              .tail _ hm', hS, hl⟩)
  | _, _, Γ, _, .cut (Δ := Δ) A hA d₁ d₂, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      have hAS : IsRelSigmaKb (d + 1) A = true := hA.elim id (fun h => absurd h (Nat.not_lt_zero _))
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (mem_collectFormTasks hm hS)))))
      have hMemA : checkTask d A P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self)))
      have hTasks₁ : ∀ task ∈ collectProofOPVs d P d₁, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_left _ (List.mem_append_right _ ht))
      have hTasks₂ : ∀ task ∈ collectProofOPVs d P d₂, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      have hRowAdd := PolyBound.le_eval_add (rowsBound P d₁) (rowsBound P d₂) W.m
      have hDtAdd := pb_add2_const_mul (dtCallsBound P d₁) (dtCallsBound P d₂) 2 W.m W.Hmax
      if hASat : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ A then
        let lk := lockSigmaFormula W st ρ P hρ A hAS hMemA hASat
        let st₁ := lk.1
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
        have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
          rw [lk.2.2.1]; dsimp only [rowsBound] at hRow; omega
        have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
            (rowsBound P d₂).eval W.m < W.B := by
          dsimp only [dtCallsBound, rowsBound] at hQ; omega
        have hΓ₂ : ∀ γ ∈ A :: Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
          fun γ hm => (List.mem_cons.mp hm).elim
            (fun heq => by rw [heq]; exact ⟨hAS, lk.2.2.2.2.2⟩)
            (fun hm' => ⟨(hΓ γ hm').1, lockedTrue_mono lk.2.1 (hΓ γ hm').2⟩)
        let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂
          hΓ₂ (deltaListOK_of_const_witnessEnv lk.2.1 lk.2.2.2.1 hΔ)
        have hR' : st'.T_rows ≤ st₁.T_rows + (rowsBound P d₂).eval W.m := hR
        have hq' : st'.queried.length ≤ st₁.queried.length +
            ((dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m) := hq
        ⟨(st', w), AdvState.le_trans lk.2.1 hle,
          by dsimp only; rw [lk.2.2.1] at hR'; dsimp only [rowsBound]; omega,
          by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
          hm, hS, hl⟩
      else
        have hRow₁ : st.T_rows + (rowsBound P d₁).eval W.m < 2 ^ W.m - 1 := by
          dsimp only [rowsBound] at hRow; omega
        have hQ₁ : st.queried.length + (dtCallsBound P d₁).eval W.m * W.Hmax +
            (rowsBound P d₁).eval W.m < W.B := by
          dsimp only [dtCallsBound, rowsBound] at hQ; omega
        have hΔ₀ : ∀ δ ∈ A :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
          (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hAS hASat)
            (fun hm' => hΔ δ hm')
        finishAfterPrincipal W P ρ hρ st A Δ Δ hMemDelta hΔ (fun _ hw => hw)
          (by dsimp only [dtCallsBound, rowsBound]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
          (walkDeriv W d₁ P st ρ hρ hTasks₁ hRow₁ hQ₁ hΓ hΔ₀)
          fun st₁ hle₁ _ _ hlA hΔ₁ =>
            have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
              dsimp only [rowsBound] at hRow; omega
            have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                (rowsBound P d₂).eval W.m < W.B := by
              dsimp only [dtCallsBound, rowsBound] at hQ; omega
            have hΓ₂ : ∀ γ ∈ A :: Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
              fun γ hm => (List.mem_cons.mp hm).elim
                (fun heq => by rw [heq]; exact ⟨hAS, hlA⟩)
                (fun hm' => ⟨(hΓ γ hm').1, lockedTrue_mono hle₁ (hΓ γ hm').2⟩)
            walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₂ hΔ₁
  | _, _, _, _, .exBL (Γ := Γ) (Δ := Δ) (t := t) (φ := φ) sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ => by
      let P' := P.max ((relLenPoly t.toFunc).comp P)
      have hRowEq : (rowsBound P (.exBL sub)).eval W.m = (rowsBound P' sub).eval W.m := rfl
      have hDtEq : (dtCallsBound P (.exBL sub)).eval W.m =
          ((dtCallsBound P' sub).add (PolyBound.const 2)).eval W.m := rfl
      rw [hRowEq] at hRow
      rw [hRowEq, hDtEq] at hQ
      let hEx := hΓ (.exB t φ) List.mem_cons_self
      let hφS : IsRelSigmaKb (d + 1) φ = true := isRelSigmaKb_of_exB hEx.1
      obtain ⟨v, hvLe, hvSat⟩ := Classical.indefiniteDescription _ (lockedTrue_eval hEx.2)
      have hvP' : maxBitLen (consEnv v ρ) ≤ P'.eval W.m := by
        rw [maxBitLen_consEnv]
        have hvBL : bitLen v ≤ ((relLenPoly t.toFunc).comp P).eval W.m :=
          Nat.le_trans (bitLen_mono hvLe) (relTerm_bitLen_le_poly _ ρ P hρ t)
        exact Nat.max_le.mpr ⟨Nat.le_trans hvBL (PolyBound.le_eval_max_right _ _ W.m),
          Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
      have hMemLe : checkTask d (.le (.var 0) (t.rename Fin.succ)) P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      have hMemPhi : checkTask d φ P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ List.mem_cons_self)))
      have hLeSat : RelSat (refOracle W.dec (witnessEnv st.queried)) (consEnv v ρ)
          (.le (.var 0) (t.rename Fin.succ)) := by
        simp only [RelSat, evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ]; exact hvLe
      let lkLe := lockSigmaFormula W st (consEnv v ρ) P' hvP'
        (.le (.var 0) (t.rename Fin.succ)) (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hMemLe hLeSat
      let st₁ := lkLe.1
      have hvSat₁ : RelSat (refOracle W.dec (witnessEnv st₁.queried)) (consEnv v ρ) φ := by
        rw [lkLe.2.2.2.1]; exact hvSat
      let lkPhi := lockSigmaFormula W st₁ (consEnv v ρ) P' hvP' φ hφS hMemPhi hvSat₁
      let st₂ := lkPhi.1
      have hle02 : st.le st₂ := AdvState.le_trans lkLe.2.1 lkPhi.2.1
      have hw02 : witnessEnv st₂.queried = witnessEnv st.queried :=
        lkPhi.2.2.2.1.trans lkLe.2.2.2.1
      have hΓ₂ : ∀ γ ∈ .le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ),
          IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₂ (consEnv v ρ) γ := fun γ hm =>
        (List.mem_cons.mp hm).elim
          (fun heq => by
            rw [heq]; exact ⟨isRelSigmaKb_of_isRelSigma0b (d + 1) rfl,
              lockedTrue_mono lkPhi.2.1 lkLe.2.2.2.2.2⟩)
          (fun hm1 => (List.mem_cons.mp hm1).elim
            (fun heq => by rw [heq]; exact ⟨hφS, lkPhi.2.2.2.2.2⟩)
            (fun hm2 => by
              rcases List.mem_map.mp hm2 with ⟨γ₀, hγ₀, rfl⟩
              exact ⟨by rw [isRelSigmaKb_rename]; exact (hΓ γ₀ (.tail _ hγ₀)).1,
                fun y hy => by
                  simp only [relSat_rename, consEnv_succ]
                  exact (hΓ γ₀ (.tail _ hγ₀)).2 y (envMatch_of_advLe hle02 hy)⟩))
      have hΔ₂ : ∀ δ ∈ Δ.map (·.rename Fin.succ),
          DeltaFormulaOK (d := d) W.dec st₂ (consEnv v ρ) δ := fun δ hm => by
        rcases List.mem_map.mp hm with ⟨δ₀, hδ₀, rfl⟩
        exact deltaFormulaOK_rename_succ (deltaFormulaOK_of_const_witnessEnv hle02 hw02 (hΔ δ₀ hδ₀))
      have hRow₂ : st₂.T_rows + (rowsBound P' sub).eval W.m < 2 ^ W.m - 1 := by
        rw [lkPhi.2.2.1, lkLe.2.2.1]; omega
      have hDtAdd := pb_add_const_mul (dtCallsBound P' sub) 2 W.m W.Hmax
      have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lkLe.2.2.2.2.1
      have h2 : st₂.queried.length ≤ st₁.queried.length + W.Hmax := lkPhi.2.2.2.2.1
      have hQ₂ : st₂.queried.length + (dtCallsBound P' sub).eval W.m * W.Hmax +
          (rowsBound P' sub).eval W.m < W.B := by
        omega
      let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W sub P' st₂ (consEnv v ρ) hvP'
        (fun t ht => hTasks t (List.mem_append_right _ ht)) hRow₂ hQ₂ hΓ₂ hΔ₂
      dsimp only at hR hq
      let ⟨w₀, hw₀_mem, hw₀_eq⟩ := mapMemUnpack hm
      exact ⟨(st', w₀), AdvState.le_trans hle02 hle,
        by dsimp only; rw [hRowEq, lkPhi.2.2.1, lkLe.2.2.1] at *; exact hR,
        by dsimp only; rw [hRowEq, hDtEq]; omega,
        hw₀_mem, by rw [← isRelSigmaKb_rename (d + 1) Fin.succ w₀, hw₀_eq]; exact hS,
        fun y hy => by
          have h := hl y hy
          rw [← hw₀_eq, relSat_rename] at h
          simpa only [consEnv_succ] using h⟩
  | _, _, Γ, _, .exBR (Δ := Δ) (t := t) (φ := φ) u d₁ d₂, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      let P' := P.max ((relLenPoly u.toFunc).comp P)
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (mem_collectFormTasks (.tail _ hm) hS)))))
      have hMemLe : checkTask d (.le u t) P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self)))
      have hMemPhiU : checkTask d (φ.subst (relSubstOne u)) P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ List.mem_cons_self))))
      have hMemUEq : checkTask d (.eq (.var 0) (u.rename Fin.succ)) P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ (.tail _ List.mem_cons_self)))))
      have hTasks₁ : ∀ task ∈ collectProofOPVs d P d₁, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_left _ (List.mem_append_right _ ht))
      have hTasks₂ : ∀ task ∈ collectProofOPVs d P d₂, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      have hΔTail : ∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm => hΔ δ (.tail _ hm)
      have hRowAdd := PolyBound.le_eval_add (rowsBound P d₁) (rowsBound P d₂) W.m
      have hDtAdd := pb_add2_const_mul (dtCallsBound P d₁) (dtCallsBound P d₂) 4 W.m W.Hmax
      have hRow₁ : st.T_rows + (rowsBound P d₁).eval W.m < 2 ^ W.m - 1 := by
        dsimp only [rowsBound] at hRow; omega
      have hQ₁ : st.queried.length + (dtCallsBound P d₁).eval W.m * W.Hmax +
          (rowsBound P d₁).eval W.m < W.B := by
        dsimp only [dtCallsBound, rowsBound] at hQ; omega
      match exBDeltaView (hΔ (.exB t φ) List.mem_cons_self) with
      | .isSigma hExS hExNot => by
          have hφS := isRelSigmaKb_of_exB hExS
          have hφuS : IsRelSigmaKb (d + 1) (φ.subst (relSubstOne u)) = true := by
            rw [isRelSigmaKb_subst]; exact hφS
          if hleSat : evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ u ≤
              evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t then
            let lkLe := lockSigmaFormula W st ρ P hρ (.le u t)
              (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hMemLe hleSat
            let st₁ := lkLe.1
            have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lkLe.2.2.2.2.1
            if hφuSat : RelSat (refOracle W.dec (witnessEnv st₁.queried)) ρ
                (φ.subst (relSubstOne u)) then
              let lkφ := lockSigmaFormula W st₁ ρ P hρ (φ.subst (relSubstOne u))
                hφuS hMemPhiU hφuSat
              have h2 : lkφ.1.queried.length ≤ st₁.queried.length + W.Hmax := lkφ.2.2.2.2.1
              exact ⟨(lkφ.1, .exB t φ), AdvState.le_trans lkLe.2.1 lkφ.2.1,
                by dsimp only; rw [lkφ.2.2.1, lkLe.2.2.1]; exact Nat.le_add_right _ _,
                by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
                List.mem_cons_self, hExS,
                fun y hy => by
                  have hφY := lkφ.2.2.2.2.2 y hy; rw [relSat_substOne] at hφY
                  exact ⟨_, lkLe.2.2.2.2.2 y (envMatch_of_advLe lkφ.2.1 hy), hφY⟩⟩
            else
              have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
                rw [lkLe.2.2.1]; dsimp only [rowsBound] at hRow; omega
              have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                  (rowsBound P d₂).eval W.m < W.B := by
                dsimp only [dtCallsBound, rowsBound] at hQ; omega
              have hΓ₁ : ∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
                fun γ hm => ⟨(hΓ γ hm).1, lockedTrue_mono lkLe.2.1 (hΓ γ hm).2⟩
              have hΔ₁ : ∀ δ ∈ φ.subst (relSubstOne u) :: Δ,
                  DeltaFormulaOK (d := d) W.dec st₁ ρ δ := fun δ hm =>
                (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hφuS hφuSat)
                  (fun hm' => deltaFormulaOK_of_const_witnessEnv lkLe.2.1 lkLe.2.2.2.1 (hΔTail δ hm'))
              let ⟨⟨st₂, w₂⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
                walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₁ hΔ₁
              dsimp only at hR₂ hq₂
              exact memConsCase hm₂
                (fun heq => ⟨(st₂, .exB t φ), AdvState.le_trans lkLe.2.1 hle₂,
                  by dsimp only; rw [lkLe.2.2.1] at hR₂; dsimp only [rowsBound]; omega,
                  by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
                  List.mem_cons_self, hExS,
                  fun y hy => by
                    have hφY := hl₂ y hy; rw [heq, relSat_substOne] at hφY
                    exact ⟨_, lkLe.2.2.2.2.2 y (envMatch_of_advLe hle₂ hy), hφY⟩⟩)
                (fun hm' => ⟨(st₂, w₂), AdvState.le_trans lkLe.2.1 hle₂,
                  by dsimp only; rw [lkLe.2.2.1] at hR₂; dsimp only [rowsBound]; omega,
                  by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
                  .tail _ hm', hS₂, hl₂⟩)
          else
            have hΔ₀ : ∀ δ ∈ .le u t :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
              (List.mem_cons.mp hm).elim
                (fun heq => by rw [heq]; exact .isSigma (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hleSat)
                (fun hm' => hΔTail δ hm')
            exact finishAfterPrincipal W P ρ hρ st
              (rB₂ := (rowsBound P d₂).eval W.m)
              (qB₂ := (dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m)
              (.le u t) Δ (.exB t φ :: Δ) hMemDelta hΔTail (fun _ hw => .tail _ hw)
              (by dsimp only [dtCallsBound, rowsBound]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
              (walkDeriv W d₁ P st ρ hρ hTasks₁ hRow₁ hQ₁ hΓ hΔ₀)
              fun st₁ hle₁ hR₁ hq₁ hlLe hΔ₁ => by
                if hφuSat : RelSat (refOracle W.dec (witnessEnv st₁.queried)) ρ
                    (φ.subst (relSubstOne u)) then
                  let lkφ := lockSigmaFormula W st₁ ρ P hρ (φ.subst (relSubstOne u))
                    hφuS hMemPhiU hφuSat
                  have h1 : lkφ.1.queried.length ≤ st₁.queried.length + W.Hmax := lkφ.2.2.2.2.1
                  have hWLe : W.Hmax ≤ (dtCallsBound P d₂).eval W.m * W.Hmax :=
                    Nat.le_mul_of_pos_left W.Hmax ((dtCallsBound P d₂).eval_pos W.m)
                  exact ⟨(lkφ.1, .exB t φ), lkφ.2.1,
                    by dsimp only; rw [lkφ.2.2.1]; exact Nat.le_add_right _ _,
                    by dsimp only; omega, List.mem_cons_self, hExS,
                    fun y hy => by
                      have hφY := lkφ.2.2.2.2.2 y hy; rw [relSat_substOne] at hφY
                      exact ⟨_, hlLe y (envMatch_of_advLe lkφ.2.1 hy), hφY⟩⟩
                else
                  have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
                    dsimp only [rowsBound] at hRow; omega
                  have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                      (rowsBound P d₂).eval W.m < W.B := by
                    dsimp only [dtCallsBound, rowsBound] at hQ; omega
                  have hΓ₁ : ∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
                    fun γ hm => ⟨(hΓ γ hm).1, lockedTrue_mono hle₁ (hΓ γ hm).2⟩
                  have hΔ₂ : ∀ δ ∈ φ.subst (relSubstOne u) :: Δ,
                      DeltaFormulaOK (d := d) W.dec st₁ ρ δ := fun δ hm =>
                    (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hφuS hφuSat)
                      (fun hm' => hΔ₁ δ hm')
                  let ⟨⟨st₂, w₂⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
                    walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₁ hΔ₂
                  dsimp only at hR₂ hq₂
                  exact memConsCase hm₂
                    (fun heq => ⟨(st₂, .exB t φ), hle₂, by dsimp only; omega, by dsimp only; omega,
                      List.mem_cons_self, hExS, fun y hy => by
                        have hφY := hl₂ y hy; rw [heq, relSat_substOne] at hφY
                        exact ⟨_, hlLe y (envMatch_of_advLe hle₂ hy), hφY⟩⟩)
                    (fun hm' => ⟨(st₂, w₂), hle₂, by dsimp only; omega, by dsimp only; omega,
                      .tail _ hm', hS₂, hl₂⟩)
      | .isShape1 x hx hteq hφu => by
          if hleSat : evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ u ≤
              evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t then
            let lt := lockTermValue W st ρ P P' hρ u rfl hMemUEq
            let uv := lt.1.1; let st₁ := lt.1.2
            have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lt.2.2.2.2.2.1
            have huvBd : uv ≤ 2 ^ W.m - 1 := by
              have htEval : evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t =
                  2 ^ W.m - 1 := by rw [hteq]; simp [evalRelTerm, hx]
              have huvEq : uv = evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ u := lt.2.1
              rw [huvEq, ← htEval]; exact hleSat
            have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
              rw [lt.2.2.2.1]; dsimp only [rowsBound] at hRow; omega
            have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                (rowsBound P d₂).eval W.m < W.B := by
              dsimp only [dtCallsBound, rowsBound] at hQ; omega
            have hΓ₁ : ∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
              fun γ hm => ⟨(hΓ γ hm).1, lockedTrue_mono lt.2.2.1 (hΓ γ hm).2⟩
            have hΔ₁ : ∀ δ ∈ φ.subst (relSubstOne u) :: Δ,
                DeltaFormulaOK (d := d) W.dec st₁ ρ δ := fun δ hm =>
              (List.mem_cons.mp hm).elim
                (fun heq => by rw [heq, hφu u]; exact .shape2 hx ⟨uv, huvBd, lt.2.2.2.2.2.2⟩)
                (fun hm' => deltaFormulaOK_of_const_witnessEnv lt.2.2.1 lt.2.2.2.2.1 (hΔTail δ hm'))
            let ⟨⟨st₂, w₂⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
              walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₁ hΔ₁
            dsimp only at hR₂ hq₂
            exact memConsCase hm₂
              (fun heq => False.elim (by rw [heq, hφu u, isRelSigmaKb_shape2_false] at hS₂; cases hS₂))
              (fun hm' => ⟨(st₂, w₂), AdvState.le_trans lt.2.2.1 hle₂,
                by dsimp only; rw [lt.2.2.2.1] at hR₂; dsimp only [rowsBound]; omega,
                by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
                .tail _ hm', hS₂, hl₂⟩)
          else
            have hΔ₀ : ∀ δ ∈ .le u t :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
              (List.mem_cons.mp hm).elim
                (fun heq => by rw [heq]; exact .isSigma (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hleSat)
                (fun hm' => hΔTail δ hm')
            exact finishAfterPrincipal W P ρ hρ st
              (rB₂ := (rowsBound P d₂).eval W.m)
              (qB₂ := (dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m + W.Hmax)
              (.le u t) Δ (.exB t φ :: Δ) hMemDelta hΔTail (fun _ hw => .tail _ hw)
              (by dsimp only [dtCallsBound, rowsBound]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
              (walkDeriv W d₁ P st ρ hρ hTasks₁ hRow₁ hQ₁ hΓ hΔ₀)
              fun st₁ hle₁ hR₁ hq₁ hlLe hΔ₁ => by
                let lt := lockTermValue W st₁ ρ P P' hρ u rfl hMemUEq
                let uv := lt.1.1; let st₂ := lt.1.2
                have h1 : st₂.queried.length ≤ st₁.queried.length + W.Hmax := lt.2.2.2.2.2.1
                have huvBd : uv ≤ 2 ^ W.m - 1 := by
                  have hle1 := lockedTrue_eval hlLe
                  have htEval : evalRelTerm (refOracle W.dec (witnessEnv st₁.queried)) ρ t =
                      2 ^ W.m - 1 := by rw [hteq]; simp [evalRelTerm, hx]
                  have huvEq : uv = evalRelTerm (refOracle W.dec (witnessEnv st₁.queried)) ρ u := lt.2.1
                  rw [huvEq, ← htEval]; exact hle1
                have hRow₂ : st₂.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
                  rw [lt.2.2.2.1]; dsimp only [rowsBound] at hRow; omega
                have hQ₂ : st₂.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                    (rowsBound P d₂).eval W.m < W.B := by
                  dsimp only [dtCallsBound, rowsBound] at hQ; omega
                have hle02 : st.le st₂ := AdvState.le_trans hle₁ lt.2.2.1
                have hΓ₂ : ∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₂ ρ γ :=
                  fun γ hm => ⟨(hΓ γ hm).1, lockedTrue_mono hle02 (hΓ γ hm).2⟩
                have hΔ₂ : ∀ δ ∈ φ.subst (relSubstOne u) :: Δ,
                    DeltaFormulaOK (d := d) W.dec st₂ ρ δ := fun δ hm =>
                  (List.mem_cons.mp hm).elim
                    (fun heq => by rw [heq, hφu u]; exact .shape2 hx ⟨uv, huvBd, lt.2.2.2.2.2.2⟩)
                    (fun hm' => deltaFormulaOK_of_const_witnessEnv lt.2.2.1 lt.2.2.2.2.1 (hΔ₁ δ hm'))
                let ⟨⟨st₃, w₃⟩, hle₃, hR₃, hq₃, hm₃, hS₃, hl₃⟩ :=
                  walkDeriv W d₂ P st₂ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₂ hΔ₂
                dsimp only at hR₃ hq₃
                exact memConsCase hm₃
                  (fun heq => False.elim (by rw [heq, hφu u, isRelSigmaKb_shape2_false] at hS₃; cases hS₃))
                  (fun hm' => ⟨(st₃, w₃), AdvState.le_trans lt.2.2.1 hle₃,
                    by dsimp only; rw [lt.2.2.2.1] at hR₃; exact hR₃, by dsimp only; omega,
                    .tail _ hm', hS₃, hl₃⟩)
  | _, _, _, _, .allBL (Γ := Γ) (Δ := Δ) (t := t) (φ := φ) u d₁ d₂, P, st, ρ, hρ, hTasks, hRow, hQ,
      hΓ, hΔ =>
      let hAll := hΓ (.allB t φ) List.mem_cons_self
      have hφS : IsRelSigmaKb (d + 1) φ = true :=
        isRelSigmaKb_succ_of_isRelPiKb d (isRelSigmaKb_of_allB hAll.1).2
      have hφuS : IsRelSigmaKb (d + 1) (φ.subst (relSubstOne u)) = true := by
        rw [isRelSigmaKb_subst]; exact hφS
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (mem_collectFormTasks hm hS)))))
      have hMemLe : checkTask d (.le u t) P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self)))
      have hTasks₁ : ∀ task ∈ collectProofOPVs d P d₁, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_left _ (List.mem_append_right _ ht))
      have hTasks₂ : ∀ task ∈ collectProofOPVs d P d₂, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      have hRowAdd := PolyBound.le_eval_add (rowsBound P d₁) (rowsBound P d₂) W.m
      have hDtAdd := pb_add2_const_mul (dtCallsBound P d₁) (dtCallsBound P d₂) 2 W.m W.Hmax
      if hleSat : evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ u ≤
          evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t then
        let lk := lockSigmaFormula W st ρ P hρ (.le u t)
          (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hMemLe hleSat
        let st₁ := lk.1
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
        have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
          rw [lk.2.2.1]; dsimp only [rowsBound] at hRow; omega
        have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
            (rowsBound P d₂).eval W.m < W.B := by
          dsimp only [dtCallsBound, rowsBound] at hQ; omega
        have hΓ₂ : ∀ γ ∈ φ.subst (relSubstOne u) :: Γ,
            IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ := fun γ hm =>
          (List.mem_cons.mp hm).elim
            (fun heq => by
              rw [heq]; exact ⟨hφuS, fun y hy => by
                rw [relSat_substOne]
                exact hAll.2 y (envMatch_of_advLe lk.2.1 hy) _ (lk.2.2.2.2.2 y hy)⟩)
            (fun hm' => ⟨(hΓ γ (.tail _ hm')).1, lockedTrue_mono lk.2.1 (hΓ γ (.tail _ hm')).2⟩)
        let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂
          hΓ₂ (deltaListOK_of_const_witnessEnv lk.2.1 lk.2.2.2.1 hΔ)
        have hR' : st'.T_rows ≤ st₁.T_rows + (rowsBound P d₂).eval W.m := hR
        have hq' : st'.queried.length ≤ st₁.queried.length +
            ((dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m) := hq
        ⟨(st', w), AdvState.le_trans lk.2.1 hle,
          by dsimp only; rw [lk.2.2.1] at hR'; dsimp only [rowsBound]; omega,
          by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
          hm, hS, hl⟩
      else
        have hRow₁ : st.T_rows + (rowsBound P d₁).eval W.m < 2 ^ W.m - 1 := by
          dsimp only [rowsBound] at hRow; omega
        have hQ₁ : st.queried.length + (dtCallsBound P d₁).eval W.m * W.Hmax +
            (rowsBound P d₁).eval W.m < W.B := by
          dsimp only [dtCallsBound, rowsBound] at hQ; omega
        have hΔ₀ : ∀ δ ∈ .le u t :: Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
          (List.mem_cons.mp hm).elim
            (fun heq => by rw [heq]; exact .isSigma (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hleSat)
            (fun hm' => hΔ δ hm')
        finishAfterPrincipal W P ρ hρ st (.le u t) Δ Δ hMemDelta hΔ (fun _ hw => hw)
          (by dsimp only [dtCallsBound, rowsBound]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
          (walkDeriv W d₁ P st ρ hρ hTasks₁ hRow₁ hQ₁ (fun γ hm => hΓ γ (.tail _ hm)) hΔ₀)
          fun st₁ hle₁ _ _ hlLe hΔ₁ =>
            have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
              dsimp only [rowsBound] at hRow; omega
            have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                (rowsBound P d₂).eval W.m < W.B := by
              dsimp only [dtCallsBound, rowsBound] at hQ; omega
            have hΓ₂ : ∀ γ ∈ φ.subst (relSubstOne u) :: Γ,
                IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ := fun γ hm =>
              (List.mem_cons.mp hm).elim
                (fun heq => by
                  rw [heq]; exact ⟨hφuS, fun y hy => by
                    rw [relSat_substOne]
                    exact hAll.2 y (envMatch_of_advLe hle₁ hy) _ (hlLe y hy)⟩)
                (fun hm' => ⟨(hΓ γ (.tail _ hm')).1, lockedTrue_mono hle₁ (hΓ γ (.tail _ hm')).2⟩)
            walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₂ hΔ₁
  | _, _, Γ, _, .allBR (Δ := Δ) (t := t) (φ := φ) sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ => by
      let P' := P.max ((relLenPoly t.toFunc).comp P)
      have hRowEq : (rowsBound P (.allBR sub)).eval W.m =
          ((rowsBound P' sub).add (PolyBound.const 1)).eval W.m := rfl
      have hDtEq : (dtCallsBound P (.allBR sub)).eval W.m =
          ((dtCallsBound P' sub).add (PolyBound.const 3)).eval W.m := rfl
      rw [hRowEq] at hRow
      rw [hRowEq, hDtEq] at hQ
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (mem_collectFormTasks (.tail _ hm) hS))))
      have hMemLe : checkTask d (.le (.var 0) (t.rename Fin.succ)) P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      have hMemDual : dualNegCheckTask d φ P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ List.mem_cons_self)))
      have hTasksSub : ∀ task ∈ collectProofOPVs d P' sub, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      exact match allBDeltaView (hΔ (.allB t φ) List.mem_cons_self) with
      | .isSigma hAllS hAllNot => by
          have hAllSplit := isRelSigmaKb_of_allB hAllS
          have hφS : IsRelSigmaKb (d + 1) φ = true := isRelSigmaKb_succ_of_isRelPiKb d hAllSplit.2
          have hExNot : ∃ v ≤ evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t,
              ¬ RelSat (refOracle W.dec (witnessEnv st.queried)) (consEnv v ρ) φ :=
            Classical.byContradiction fun h => hAllNot fun v hv =>
              Classical.byContradiction fun hnot => h ⟨v, hv, hnot⟩
          obtain ⟨v, hvLe, hvNot⟩ := Classical.indefiniteDescription _ hExNot
          have hvP' : maxBitLen (consEnv v ρ) ≤ P'.eval W.m := by
            rw [maxBitLen_consEnv]
            have hvBL : bitLen v ≤ ((relLenPoly t.toFunc).comp P).eval W.m :=
              Nat.le_trans (bitLen_mono hvLe) (relTerm_bitLen_le_poly _ ρ P hρ t)
            exact Nat.max_le.mpr ⟨Nat.le_trans hvBL (PolyBound.le_eval_max_right _ _ W.m),
              Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
          have hLeSat : RelSat (refOracle W.dec (witnessEnv st.queried)) (consEnv v ρ)
              (.le (.var 0) (t.rename Fin.succ)) := by
            simp only [RelSat, evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ]; exact hvLe
          let lkLe := lockSigmaFormula W st (consEnv v ρ) P' hvP'
            (.le (.var 0) (t.rename Fin.succ)) (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl)
            hMemLe hLeSat
          let st₁ := lkLe.1
          have hvNot₁ : ¬ RelSat (refOracle W.dec (witnessEnv st₁.queried)) (consEnv v ρ) φ := by
            rw [lkLe.2.2.2.1]; exact hvNot
          let lkNeg := lockNegPiBody W hAllSplit.1 st₁ (consEnv v ρ) P' hvP'
            φ hAllSplit.2 hMemDual hvNot₁
          let st₂ := lkNeg.1
          have hle02 : st.le st₂ := AdvState.le_trans lkLe.2.1 lkNeg.2.1
          have hw02 : witnessEnv st₂.queried = witnessEnv st.queried :=
            lkNeg.2.2.2.1.trans lkLe.2.2.2.1
          have hΓ₂ : ∀ γ ∈ .le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ),
              IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₂ (consEnv v ρ) γ := by
            intro γ hm
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact ⟨isRelSigmaKb_of_isRelSigma0b (d + 1) rfl,
                lockedTrue_mono lkNeg.2.1 lkLe.2.2.2.2.2⟩
            rcases List.mem_map.mp hm1 with ⟨γ₀, hγ₀, rfl⟩
            exact ⟨by rw [isRelSigmaKb_rename]; exact (hΓ γ₀ hγ₀).1,
              fun y hy => by
                simp only [relSat_rename, consEnv_succ]
                exact (hΓ γ₀ hγ₀).2 y (envMatch_of_advLe hle02 hy)⟩
          have hw2 : witnessEnv st₂.queried = witnessEnv st₁.queried := lkNeg.2.2.2.1
          have hΔ₂ : ∀ δ ∈ φ :: Δ.map (·.rename Fin.succ),
              DeltaFormulaOK (d := d) W.dec st₂ (consEnv v ρ) δ := fun δ hm =>
            (List.mem_cons.mp hm).elim
              (fun heq => by rw [heq]; exact .isSigma hφS (by rw [hw2]; exact hvNot₁))
              (fun hm1 => by
                rcases List.mem_map.mp hm1 with ⟨δ₀, hδ₀, rfl⟩
                exact deltaFormulaOK_rename_succ
                  (deltaFormulaOK_of_const_witnessEnv hle02 hw02 (hΔ δ₀ (.tail _ hδ₀))))
          have hRowAdd := pb_add_const (rowsBound P' sub) 1 W.m
          have hDtAdd := pb_add_const_mul (dtCallsBound P' sub) 3 W.m W.Hmax
          have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lkLe.2.2.2.2.1
          have h2 : st₂.queried.length ≤ st₁.queried.length + W.Hmax := lkNeg.2.2.2.2.1
          have hR1 : st₁.T_rows = st.T_rows := lkLe.2.2.1
          have hR2 : st₂.T_rows = st₁.T_rows := lkNeg.2.2.1
          have hRow₂ : st₂.T_rows + (rowsBound P' sub).eval W.m < 2 ^ W.m - 1 := by
            rw [hR2, hR1]; omega
          have hQ₂ : st₂.queried.length + (dtCallsBound P' sub).eval W.m * W.Hmax +
              (rowsBound P' sub).eval W.m < W.B := by
            omega
          have outSub := liftRenamedOut W
            (ΔOut := .allB t φ :: Δ)
            (rBOut := (rowsBound P' sub).eval W.m)
            (qBOut := (dtCallsBound P' sub).eval W.m * W.Hmax + (rowsBound P' sub).eval W.m)
            (fun _ h => .tail _ h) ⟨by omega, by omega⟩
            (walkDeriv W sub P' st₂ (consEnv v ρ) hvP' hTasksSub hRow₂ hQ₂ hΓ₂ hΔ₂)
            fun stOut hleOut _ _ _ hl =>
              False.elim (lkNeg.2.2.2.2.2 (witnessEnv stOut.queried)
                (envMatch_of_advLe hleOut (envMatch_witnessEnv _)) (lockedTrue_eval hl))
          rcases outSub with ⟨⟨stOut, wOut⟩, hle, hR, hq, hm, hS, hl⟩
          dsimp only at hR hq
          exact ⟨(stOut, wOut), AdvState.le_trans hle02 hle,
            by dsimp only; rw [hRowEq]; rw [hR2, hR1] at hR; omega,
            by dsimp only; rw [hRowEq, hDtEq]; omega,
            hm, hS, hl⟩
      | .isShape3 x u hx hteq hφeq hUex => by
          obtain ⟨uv, huvT, huLock⟩ := Classical.indefiniteDescription _ hUex
          have hRowAdd := pb_add_const (rowsBound P' sub) 1 W.m
          have hDtAdd := pb_add_const_mul (dtCallsBound P' sub) 3 W.m W.Hmax
          have hT_lt : st.T_rows + 1 < 2 ^ W.m := by
            have hpos : 0 < 2 ^ W.m := Nat.two_pow_pos W.m; omega
          have hq_lt : st.queried.length < W.B := by omega
          let act := activateRow W.hBpos st hT_lt hq_lt
          let st₁ := act.1; let zNew := st₁.T_rows
          have hz1' : st₁.T_rows = st.T_rows + 1 := act.2.2.1
          match scanAndLockDelta W st₁ ρ P hρ Δ hMemDelta
              (fun δ hm hsf => deltaShape_preserved_of_advLe act.2.1 (hΔ δ (.tail _ hm)) hsf) with
          | PSum.inr ⟨⟨st₂, w₀⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ =>
              have hqa : st₁.queried.length = st.queried.length + 1 := act.2.2.2
              dsimp only at hR₂ hq₂
              exact ⟨(st₂, w₀), AdvState.le_trans act.2.1 hle₂,
                by dsimp only; rw [hRowEq, hR₂, hz1']; omega,
                by dsimp only; rw [hRowEq, hDtEq]; omega,
                .tail _ hm₂, hS₂, hl₂⟩
          | PSum.inl hΔ₁ =>
              have hzP' : maxBitLen (consEnv zNew ρ) ≤ P'.eval W.m := by
                rw [maxBitLen_consEnv]
                have hzLe : zNew ≤ evalRelTerm (refOracle W.dec (witnessEnv st₁.queried)) ρ t := by
                  rw [hteq]; simp only [evalRelTerm, hx]
                  change st₁.T_rows ≤ 2 ^ W.m - 1; omega
                exact Nat.max_le.mpr
                  ⟨Nat.le_trans (Nat.le_trans (bitLen_mono hzLe) (relTerm_bitLen_le_poly _ ρ P hρ t))
                    (PolyBound.le_eval_max_right _ _ W.m),
                   Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
              have hΓ₁ : ∀ γ ∈ .le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ),
                  IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ (consEnv zNew ρ) γ := by
                intro γ hm
                rcases List.mem_cons.mp hm with rfl | hm1
                · refine ⟨isRelSigmaKb_of_isRelSigma0b (d + 1) rfl, fun y _ => ?_⟩
                  rw [hteq]
                  simp only [RelSat, evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ, hx]
                  change st₁.T_rows ≤ 2 ^ W.m - 1; omega
                rcases List.mem_map.mp hm1 with ⟨γ₀, hγ₀, rfl⟩
                exact ⟨by rw [isRelSigmaKb_rename]; exact (hΓ γ₀ hγ₀).1,
                  fun y hy => by
                    simp only [relSat_rename, consEnv_succ]
                    exact (hΓ γ₀ hγ₀).2 y (envMatch_of_advLe act.2.1 hy)⟩
              have hΔ_sub : ∀ δ ∈ φ :: Δ.map (·.rename Fin.succ),
                  DeltaFormulaOK (d := d) W.dec st₁ (consEnv zNew ρ) δ := by
                intro δ hm
                rcases List.mem_cons.mp hm with rfl | hm1
                · rw [hφeq]
                  refine .shape4 (by simpa [consEnv_succ] using hx)
                    ⟨uv, zNew, by omega,
                      by change 1 ≤ st₁.T_rows; omega, Nat.le_refl _,
                      by change uv < st₁.T_rows; omega, ?_, ?_⟩
                  · intro y hy
                    have h0 := huLock y (envMatch_of_advLe act.2.1 hy)
                    simp only [RelSat, evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ] at h0 ⊢
                    exact h0
                  · intro y _
                    simp only [RelSat, evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ]
                · rcases List.mem_map.mp hm1 with ⟨δ₀, hδ₀, rfl⟩
                  exact deltaFormulaOK_rename_succ (hΔ₁ δ₀ hδ₀)
              have hRow₁ : st₁.T_rows + (rowsBound P' sub).eval W.m < 2 ^ W.m - 1 := by
                rw [hz1']; omega
              have hQ₁ : st₁.queried.length + (dtCallsBound P' sub).eval W.m * W.Hmax +
                  (rowsBound P' sub).eval W.m < W.B := by
                have hqa : st₁.queried.length = st.queried.length + 1 := act.2.2.2
                omega
              let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ :=
                walkDeriv W sub P' st₁ (consEnv zNew ρ) hzP' hTasksSub hRow₁ hQ₁ hΓ₁ hΔ_sub
              dsimp only at hR hq
              exact memConsCase hm
                (fun heq => False.elim (by
                  rw [heq, hφeq, isRelSigmaKb_shape4_false] at hS; cases hS))
                (fun hm1 => by
                  let ⟨w₀, hw₀_mem, hw₀_eq⟩ := mapMemUnpack hm1
                  have hqa : st₁.queried.length = st.queried.length + 1 := act.2.2.2
                  exact ⟨(st', w₀), AdvState.le_trans act.2.1 hle,
                    by dsimp only; rw [hRowEq]; rw [hz1'] at hR; omega,
                    by dsimp only; rw [hRowEq, hDtEq]; omega,
                    .tail _ hw₀_mem, by rw [← isRelSigmaKb_rename (d + 1) Fin.succ w₀, hw₀_eq]; exact hS,
                    fun y hy => by
                      have h := hl y hy
                      rw [← hw₀_eq, relSat_rename] at h
                      simpa only [consEnv_succ] using h⟩)
      | .isShape6 x z hx hteq hφeq hZex => by
          obtain ⟨zv, hz1, hzT, hzLock⟩ := Classical.indefiniteDescription _ hZex
          have hRowAdd := pb_add_const (rowsBound P' sub) 1 W.m
          have hDtAdd := pb_add_const_mul (dtCallsBound P' sub) 3 W.m W.Hmax
          have hz_lt : zv < 2 ^ W.m := by
            have hT_lt : st.T_rows < 2 ^ W.m - 1 := by omega
            omega
          obtain ⟨_, hExC⟩ := Classical.indefiniteDescription _
            (shape6Body_lockedFalse_of_active W.hm W.dec W.survEmbed W.hSurvInj W.hSipserBridge
              st ρ x z hx hz1 hzT hz_lt hzLock)
          obtain ⟨cVal, hcLe, hcFalse⟩ := Classical.indefiniteDescription _ hExC
          have hcP' : maxBitLen (consEnv cVal ρ) ≤ P'.eval W.m := by
            rw [maxBitLen_consEnv]
            have htEval : evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t =
                2 ^ (4 * W.m) - 1 := by
              rw [hteq]
              have hid := evalRelTerm_iterDblTerm (refOracle W.dec (witnessEnv st.queried)) ρ
                (.var x) (m := W.m) (by have := W.hm; omega) (by simp [evalRelTerm, hx]) 2
              simpa [show (2 ^ 2 * W.m) = 4 * W.m by omega] using hid
            have hcBL : bitLen cVal ≤ ((relLenPoly t.toFunc).comp P).eval W.m := by
              have h1 := bitLen_mono hcLe; rw [← htEval] at h1
              exact Nat.le_trans h1 (relTerm_bitLen_le_poly _ ρ P hρ t)
            exact Nat.max_le.mpr ⟨Nat.le_trans hcBL (PolyBound.le_eval_max_right _ _ W.m),
              Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
          have hΓ₁ : ∀ γ ∈ .le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ),
              IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st (consEnv cVal ρ) γ := by
            intro γ hm
            rcases List.mem_cons.mp hm with rfl | hm1
            · refine ⟨isRelSigmaKb_of_isRelSigma0b (d + 1) rfl, fun y _ => ?_⟩
              rw [hteq]
              have hid := evalRelTerm_iterDblTerm (refOracle W.dec y) (consEnv cVal ρ)
                (.var x.succ) (m := W.m) (by have := W.hm; omega)
                (by simp [evalRelTerm, consEnv_succ, hx]) 2
              simp only [RelSat, evalRelTerm, iterDblTerm_rename, consEnv_zero]
              change cVal ≤ evalRelTerm (refOracle W.dec y) (consEnv cVal ρ) (iterDblTerm 2 (.var x.succ))
              rw [hid]; simpa [show (2 ^ 2 * W.m) = 4 * W.m by omega] using hcLe
            rcases List.mem_map.mp hm1 with ⟨γ₀, hγ₀, rfl⟩
            exact ⟨by rw [isRelSigmaKb_rename]; exact (hΓ γ₀ hγ₀).1,
              fun y hy => by
                simp only [relSat_rename, consEnv_succ]
                exact (hΓ γ₀ hγ₀).2 y hy⟩
          have hΔ₁ : ∀ δ ∈ φ :: Δ.map (·.rename Fin.succ),
              DeltaFormulaOK (d := d) W.dec st (consEnv cVal ρ) δ := fun δ hm =>
            (List.mem_cons.mp hm).elim
              (fun heq => by
                rw [heq, hφeq]
                exact .isSigma (isRelSigmaKb_shape6Body _ _ _)
                  (hcFalse (witnessEnv st.queried) (envMatch_witnessEnv st.queried)))
              (fun hm1 => by
                rcases List.mem_map.mp hm1 with ⟨δ₀, hδ₀, rfl⟩
                exact deltaFormulaOK_rename_succ (hΔ δ₀ (.tail _ hδ₀)))
          have hRow₁ : st.T_rows + (rowsBound P' sub).eval W.m < 2 ^ W.m - 1 := by omega
          have hQ₁ : st.queried.length + (dtCallsBound P' sub).eval W.m * W.Hmax +
              (rowsBound P' sub).eval W.m < W.B := by omega
          let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ :=
            walkDeriv W sub P' st (consEnv cVal ρ) hcP' hTasksSub hRow₁ hQ₁ hΓ₁ hΔ₁
          dsimp only at hR hq
          exact memConsCase hm
            (fun heq => False.elim (by
              have hTrue := lockedTrue_eval hl; rw [heq, hφeq] at hTrue
              exact hcFalse (witnessEnv st'.queried) (envMatch_witness_of_advLe hle) hTrue))
            (fun hm1 => by
              let ⟨w₀, hw₀_mem, hw₀_eq⟩ := mapMemUnpack hm1
              exact ⟨(st', w₀), hle,
                by dsimp only; rw [hRowEq]; omega,
                by dsimp only; rw [hRowEq, hDtEq]; omega,
                .tail _ hw₀_mem, by rw [← isRelSigmaKb_rename (d + 1) Fin.succ w₀, hw₀_eq]; exact hS,
                fun y hy => by
                  have h := hl y hy
                  rw [← hw₀_eq, relSat_rename] at h
                  simpa only [consEnv_succ] using h⟩)
  | _, _, _, _, .exSharpL (Γ := Γ) (Δ := Δ) (t := t) (φ := φ) sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ => by
      let P' := P.max ((relLenPoly t.toFunc).comp P)
      have hRowEq : (rowsBound P (.exSharpL sub)).eval W.m = (rowsBound P' sub).eval W.m := rfl
      have hDtEq : (dtCallsBound P (.exSharpL sub)).eval W.m =
          ((dtCallsBound P' sub).add (PolyBound.const 2)).eval W.m := rfl
      rw [hRowEq] at hRow
      rw [hRowEq, hDtEq] at hQ
      let hEx := hΓ (.exSharp t φ) List.mem_cons_self
      have hφS : IsRelSigmaKb (d + 1) φ = true := by simpa [isRelSigmaKb_exSharp_eq] using hEx.1
      obtain ⟨v, hvLe, hvSat⟩ := Classical.indefiniteDescription _ (lockedTrue_eval hEx.2)
      have hvP' : maxBitLen (consEnv v ρ) ≤ P'.eval W.m := by
        rw [maxBitLen_consEnv]
        have hvBL : bitLen v ≤ ((relLenPoly t.toFunc).comp P).eval W.m :=
          Nat.le_trans (bitLen_mono (Nat.le_trans hvLe (bitLen_le_self_sep _)))
            (relTerm_bitLen_le_poly _ ρ P hρ t)
        exact Nat.max_le.mpr ⟨Nat.le_trans hvBL (PolyBound.le_eval_max_right _ _ W.m),
          Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
      have hMemLe : checkTask d (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      have hMemPhi : checkTask d φ P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ List.mem_cons_self)))
      have hLeSat : RelSat (refOracle W.dec (witnessEnv st.queried)) (consEnv v ρ)
          (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) := by
        simp only [RelSat, evalRelTerm, evalRelTerm_bitLen, evalRelTerm_rename,
          consEnv_zero, consEnv_succ]; exact hvLe
      let lkLe := lockSigmaFormula W st (consEnv v ρ) P' hvP'
        (.le (.var 0) (relBitLenTerm (t.rename Fin.succ)))
        (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hMemLe hLeSat
      let st₁ := lkLe.1
      have hvSat₁ : RelSat (refOracle W.dec (witnessEnv st₁.queried)) (consEnv v ρ) φ := by
        rw [lkLe.2.2.2.1]; exact hvSat
      let lkPhi := lockSigmaFormula W st₁ (consEnv v ρ) P' hvP' φ hφS hMemPhi hvSat₁
      let st₂ := lkPhi.1
      have hle02 : st.le st₂ := AdvState.le_trans lkLe.2.1 lkPhi.2.1
      have hw02 : witnessEnv st₂.queried = witnessEnv st.queried :=
        lkPhi.2.2.2.1.trans lkLe.2.2.2.1
      have hΓ₂ : ∀ γ ∈ .le (.var 0) (relBitLenTerm (t.rename Fin.succ)) :: φ ::
          Γ.map (·.rename Fin.succ),
          IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₂ (consEnv v ρ) γ := fun γ hm =>
        (List.mem_cons.mp hm).elim
          (fun heq => by
            rw [heq]; exact ⟨isRelSigmaKb_of_isRelSigma0b (d + 1) rfl,
              lockedTrue_mono lkPhi.2.1 lkLe.2.2.2.2.2⟩)
          (fun hm1 => (List.mem_cons.mp hm1).elim
            (fun heq => by rw [heq]; exact ⟨hφS, lkPhi.2.2.2.2.2⟩)
            (fun hm2 => by
              rcases List.mem_map.mp hm2 with ⟨γ₀, hγ₀, rfl⟩
              exact ⟨by rw [isRelSigmaKb_rename]; exact (hΓ γ₀ (.tail _ hγ₀)).1,
                fun y hy => by
                  simp only [relSat_rename, consEnv_succ]
                  exact (hΓ γ₀ (.tail _ hγ₀)).2 y (envMatch_of_advLe hle02 hy)⟩))
      have hΔ₂ : ∀ δ ∈ Δ.map (·.rename Fin.succ),
          DeltaFormulaOK (d := d) W.dec st₂ (consEnv v ρ) δ := fun δ hm => by
        rcases List.mem_map.mp hm with ⟨δ₀, hδ₀, rfl⟩
        exact deltaFormulaOK_rename_succ (deltaFormulaOK_of_const_witnessEnv hle02 hw02 (hΔ δ₀ hδ₀))
      have hRow₂ : st₂.T_rows + (rowsBound P' sub).eval W.m < 2 ^ W.m - 1 := by
        rw [lkPhi.2.2.1, lkLe.2.2.1]; omega
      have hDtAdd := pb_add_const_mul (dtCallsBound P' sub) 2 W.m W.Hmax
      have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lkLe.2.2.2.2.1
      have h2 : st₂.queried.length ≤ st₁.queried.length + W.Hmax := lkPhi.2.2.2.2.1
      have hQ₂ : st₂.queried.length + (dtCallsBound P' sub).eval W.m * W.Hmax +
          (rowsBound P' sub).eval W.m < W.B := by
        omega
      let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W sub P' st₂ (consEnv v ρ) hvP'
        (fun t ht => hTasks t (List.mem_append_right _ ht)) hRow₂ hQ₂ hΓ₂ hΔ₂
      dsimp only at hR hq
      let ⟨w₀, hw₀_mem, hw₀_eq⟩ := mapMemUnpack hm
      exact ⟨(st', w₀), AdvState.le_trans hle02 hle,
        by dsimp only; rw [hRowEq, lkPhi.2.2.1, lkLe.2.2.1] at *; exact hR,
        by dsimp only; rw [hRowEq, hDtEq]; omega,
        hw₀_mem, by rw [← isRelSigmaKb_rename (d + 1) Fin.succ w₀, hw₀_eq]; exact hS,
        fun y hy => by
          have h := hl y hy
          rw [← hw₀_eq, relSat_rename] at h
          simpa only [consEnv_succ] using h⟩
  | _, _, Γ, _, .exSharpR (Δ := Δ) (t := t) (φ := φ) u d₁ d₂, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ =>
      let hEx := deltaFormulaOK_exSharp (hΔ (.exSharp t φ) List.mem_cons_self)
      have hφS : IsRelSigmaKb (d + 1) φ = true := by simpa [isRelSigmaKb_exSharp_eq] using hEx.1
      have hφuS : IsRelSigmaKb (d + 1) (φ.subst (relSubstOne u)) = true := by
        rw [isRelSigmaKb_subst]; exact hφS
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (mem_collectFormTasks (.tail _ hm) hS)))))
      have hMemLe : checkTask d (.le u (relBitLenTerm t)) P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self)))
      have hMemPhiU : checkTask d (φ.subst (relSubstOne u)) P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ List.mem_cons_self))))
      have hTasks₁ : ∀ task ∈ collectProofOPVs d P d₁, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_left _ (List.mem_append_right _ ht))
      have hTasks₂ : ∀ task ∈ collectProofOPVs d P d₂, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      have hΔTail : ∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm => hΔ δ (.tail _ hm)
      have hRowAdd := PolyBound.le_eval_add (rowsBound P d₁) (rowsBound P d₂) W.m
      have hDtAdd := pb_add2_const_mul (dtCallsBound P d₁) (dtCallsBound P d₂) 3 W.m W.Hmax
      if hleSat : evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ u ≤
          bitLen (evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t) then
        let lkLe := lockSigmaFormula W st ρ P hρ (.le u (relBitLenTerm t))
          (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hMemLe
          (by simpa [RelSat, evalRelTerm_bitLen] using hleSat)
        let st₁ := lkLe.1
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lkLe.2.2.2.2.1
        if hφuSat : RelSat (refOracle W.dec (witnessEnv st₁.queried)) ρ
            (φ.subst (relSubstOne u)) then
          let lkφ := lockSigmaFormula W st₁ ρ P hρ (φ.subst (relSubstOne u))
            hφuS hMemPhiU hφuSat
          have h2 : lkφ.1.queried.length ≤ st₁.queried.length + W.Hmax := lkφ.2.2.2.2.1
          ⟨(lkφ.1, .exSharp t φ), AdvState.le_trans lkLe.2.1 lkφ.2.1,
            by dsimp only; rw [lkφ.2.2.1, lkLe.2.2.1]; exact Nat.le_add_right _ _,
            by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
            List.mem_cons_self, hEx.1,
            fun y hy => by
              have hleY := lkLe.2.2.2.2.2 y (envMatch_of_advLe lkφ.2.1 hy)
              have hφY := lkφ.2.2.2.2.2 y hy; rw [relSat_substOne] at hφY
              exact ⟨_, by simpa [RelSat, evalRelTerm_bitLen] using hleY, hφY⟩⟩
        else
          have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
            rw [lkLe.2.2.1]; dsimp only [rowsBound] at hRow; omega
          have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
              (rowsBound P d₂).eval W.m < W.B := by
            dsimp only [dtCallsBound, rowsBound] at hQ; omega
          have hΓ₁ : ∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
            fun γ hm => ⟨(hΓ γ hm).1, lockedTrue_mono lkLe.2.1 (hΓ γ hm).2⟩
          have hΔ₁ : ∀ δ ∈ φ.subst (relSubstOne u) :: Δ,
              DeltaFormulaOK (d := d) W.dec st₁ ρ δ := fun δ hm =>
            (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hφuS hφuSat)
              (fun hm' => deltaFormulaOK_of_const_witnessEnv lkLe.2.1 lkLe.2.2.2.1 (hΔTail δ hm'))
          let ⟨⟨st₂, w₂⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
            walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₁ hΔ₁
          have hR₂' : st₂.T_rows ≤ st₁.T_rows + (rowsBound P d₂).eval W.m := hR₂
          have hq₂' : st₂.queried.length ≤ st₁.queried.length +
              ((dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m) := hq₂
          memConsCase hm₂
            (fun heq => ⟨(st₂, .exSharp t φ), AdvState.le_trans lkLe.2.1 hle₂,
              by dsimp only; rw [lkLe.2.2.1] at hR₂'; dsimp only [rowsBound]; omega,
              by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
              List.mem_cons_self, hEx.1,
              fun y hy => by
                have hleY := lkLe.2.2.2.2.2 y (envMatch_of_advLe hle₂ hy)
                have hφY := hl₂ y hy; rw [heq, relSat_substOne] at hφY
                exact ⟨_, by simpa [RelSat, evalRelTerm_bitLen] using hleY, hφY⟩⟩)
            (fun hm' => ⟨(st₂, w₂), AdvState.le_trans lkLe.2.1 hle₂,
              by dsimp only; rw [lkLe.2.2.1] at hR₂'; dsimp only [rowsBound]; omega,
              by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
              .tail _ hm', hS₂, hl₂⟩)
      else
        have hRow₁ : st.T_rows + (rowsBound P d₁).eval W.m < 2 ^ W.m - 1 := by
          dsimp only [rowsBound] at hRow; omega
        have hQ₁ : st.queried.length + (dtCallsBound P d₁).eval W.m * W.Hmax +
            (rowsBound P d₁).eval W.m < W.B := by
          dsimp only [dtCallsBound, rowsBound] at hQ; omega
        have hΔ₀ : ∀ δ ∈ .le u (relBitLenTerm t) :: Δ,
            DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
          (List.mem_cons.mp hm).elim
            (fun heq => by
              rw [heq]; exact .isSigma (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl)
                (by simpa [RelSat, evalRelTerm_bitLen] using hleSat))
            (fun hm' => hΔTail δ hm')
        finishAfterPrincipal W P ρ hρ st
          (rB₂ := (rowsBound P d₂).eval W.m)
          (qB₂ := (dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m)
          (.le u (relBitLenTerm t)) Δ (.exSharp t φ :: Δ)
          hMemDelta hΔTail (fun _ hw => .tail _ hw)
          (by dsimp only [dtCallsBound, rowsBound]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
          (walkDeriv W d₁ P st ρ hρ hTasks₁ hRow₁ hQ₁ hΓ hΔ₀)
          fun st₁ hle₁ hR₁ hq₁ hlLe hΔ₁ => by
            if hφuSat : RelSat (refOracle W.dec (witnessEnv st₁.queried)) ρ
                (φ.subst (relSubstOne u)) then
              let lkφ := lockSigmaFormula W st₁ ρ P hρ (φ.subst (relSubstOne u))
                hφuS hMemPhiU hφuSat
              have h1 : lkφ.1.queried.length ≤ st₁.queried.length + W.Hmax := lkφ.2.2.2.2.1
              have hWLe : W.Hmax ≤ (dtCallsBound P d₂).eval W.m * W.Hmax :=
                Nat.le_mul_of_pos_left W.Hmax ((dtCallsBound P d₂).eval_pos W.m)
              exact ⟨(lkφ.1, .exSharp t φ), lkφ.2.1,
                by dsimp only; rw [lkφ.2.2.1]; exact Nat.le_add_right _ _,
                by dsimp only; omega, List.mem_cons_self, hEx.1,
                fun y hy => by
                  have hleY := hlLe y (envMatch_of_advLe lkφ.2.1 hy)
                  have hφY := lkφ.2.2.2.2.2 y hy; rw [relSat_substOne] at hφY
                  exact ⟨_, by simpa [RelSat, evalRelTerm_bitLen] using hleY, hφY⟩⟩
            else
              have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
                dsimp only [rowsBound] at hRow; omega
              have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                  (rowsBound P d₂).eval W.m < W.B := by
                dsimp only [dtCallsBound, rowsBound] at hQ; omega
              have hΓ₁ : ∀ γ ∈ Γ, IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ :=
                fun γ hm => ⟨(hΓ γ hm).1, lockedTrue_mono hle₁ (hΓ γ hm).2⟩
              have hΔ₂ : ∀ δ ∈ φ.subst (relSubstOne u) :: Δ,
                  DeltaFormulaOK (d := d) W.dec st₁ ρ δ := fun δ hm =>
                (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hφuS hφuSat)
                  (fun hm' => hΔ₁ δ hm')
              let ⟨⟨st₂, w₂⟩, hle₂, hR₂, hq₂, hm₂, hS₂, hl₂⟩ :=
                walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₁ hΔ₂
              dsimp only at hR₂ hq₂
              exact memConsCase hm₂
                (fun heq => ⟨(st₂, .exSharp t φ), hle₂, by dsimp only; omega, by dsimp only; omega,
                  List.mem_cons_self, hEx.1, fun y hy => by
                    have hleY := hlLe y (envMatch_of_advLe hle₂ hy)
                    have hφY := hl₂ y hy; rw [heq, relSat_substOne] at hφY
                    exact ⟨_, by simpa [RelSat, evalRelTerm_bitLen] using hleY, hφY⟩⟩)
                (fun hm' => ⟨(st₂, w₂), hle₂, by dsimp only; omega, by dsimp only; omega,
                  .tail _ hm', hS₂, hl₂⟩)
  | _, _, _, _, .allSharpL (Γ := Γ) (Δ := Δ) (t := t) (φ := φ) u d₁ d₂, P, st, ρ, hρ, hTasks, hRow, hQ,
      hΓ, hΔ =>
      let hAll := hΓ (.allSharp t φ) List.mem_cons_self
      have hφS : IsRelSigmaKb (d + 1) φ = true := by simpa [isRelSigmaKb_allSharp_eq] using hAll.1
      have hφuS : IsRelSigmaKb (d + 1) (φ.subst (relSubstOne u)) = true := by
        rw [isRelSigmaKb_subst]; exact hφS
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (mem_collectFormTasks hm hS)))))
      have hMemLe : checkTask d (.le u (relBitLenTerm t)) P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self)))
      have hTasks₁ : ∀ task ∈ collectProofOPVs d P d₁, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_left _ (List.mem_append_right _ ht))
      have hTasks₂ : ∀ task ∈ collectProofOPVs d P d₂, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      have hRowAdd := PolyBound.le_eval_add (rowsBound P d₁) (rowsBound P d₂) W.m
      have hDtAdd := pb_add2_const_mul (dtCallsBound P d₁) (dtCallsBound P d₂) 2 W.m W.Hmax
      if hleSat : evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ u ≤
          bitLen (evalRelTerm (refOracle W.dec (witnessEnv st.queried)) ρ t) then
        let lk := lockSigmaFormula W st ρ P hρ (.le u (relBitLenTerm t))
          (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl) hMemLe
          (by simpa [RelSat, evalRelTerm_bitLen] using hleSat)
        let st₁ := lk.1
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk.2.2.2.2.1
        have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
          rw [lk.2.2.1]; dsimp only [rowsBound] at hRow; omega
        have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
            (rowsBound P d₂).eval W.m < W.B := by
          dsimp only [dtCallsBound, rowsBound] at hQ; omega
        have hΓ₂ : ∀ γ ∈ φ.subst (relSubstOne u) :: Γ,
            IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ := fun γ hm =>
          (List.mem_cons.mp hm).elim
            (fun heq => by
              rw [heq]; exact ⟨hφuS, fun y hy => by
                rw [relSat_substOne]
                have hleY := lk.2.2.2.2.2 y hy
                simp only [RelSat, evalRelTerm_bitLen] at hleY
                exact hAll.2 y (envMatch_of_advLe lk.2.1 hy) _ hleY⟩)
            (fun hm' => ⟨(hΓ γ (.tail _ hm')).1, lockedTrue_mono lk.2.1 (hΓ γ (.tail _ hm')).2⟩)
        let ⟨⟨st', w⟩, hle, hR, hq, hm, hS, hl⟩ := walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂
          hΓ₂ (deltaListOK_of_const_witnessEnv lk.2.1 lk.2.2.2.1 hΔ)
        have hR' : st'.T_rows ≤ st₁.T_rows + (rowsBound P d₂).eval W.m := hR
        have hq' : st'.queried.length ≤ st₁.queried.length +
            ((dtCallsBound P d₂).eval W.m * W.Hmax + (rowsBound P d₂).eval W.m) := hq
        ⟨(st', w), AdvState.le_trans lk.2.1 hle,
          by dsimp only; rw [lk.2.2.1] at hR'; dsimp only [rowsBound]; omega,
          by dsimp only; dsimp only [dtCallsBound, rowsBound]; omega,
          hm, hS, hl⟩
      else
        have hRow₁ : st.T_rows + (rowsBound P d₁).eval W.m < 2 ^ W.m - 1 := by
          dsimp only [rowsBound] at hRow; omega
        have hQ₁ : st.queried.length + (dtCallsBound P d₁).eval W.m * W.Hmax +
            (rowsBound P d₁).eval W.m < W.B := by
          dsimp only [dtCallsBound, rowsBound] at hQ; omega
        have hΔ₀ : ∀ δ ∈ .le u (relBitLenTerm t) :: Δ,
            DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
          (List.mem_cons.mp hm).elim
            (fun heq => by
              rw [heq]; exact .isSigma (isRelSigmaKb_of_isRelSigma0b (d + 1) rfl)
                (by simpa [RelSat, evalRelTerm_bitLen] using hleSat))
            (fun hm' => hΔ δ hm')
        finishAfterPrincipal W P ρ hρ st (.le u (relBitLenTerm t)) Δ Δ hMemDelta hΔ (fun _ hw => hw)
          (by dsimp only [dtCallsBound, rowsBound]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
          (walkDeriv W d₁ P st ρ hρ hTasks₁ hRow₁ hQ₁ (fun γ hm => hΓ γ (.tail _ hm)) hΔ₀)
          fun st₁ hle₁ _ _ hlLe hΔ₁ =>
            have hRow₂ : st₁.T_rows + (rowsBound P d₂).eval W.m < 2 ^ W.m - 1 := by
              dsimp only [rowsBound] at hRow; omega
            have hQ₂ : st₁.queried.length + (dtCallsBound P d₂).eval W.m * W.Hmax +
                (rowsBound P d₂).eval W.m < W.B := by
              dsimp only [dtCallsBound, rowsBound] at hQ; omega
            have hΓ₂ : ∀ γ ∈ φ.subst (relSubstOne u) :: Γ,
                IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st₁ ρ γ := fun γ hm =>
              (List.mem_cons.mp hm).elim
                (fun heq => by
                  rw [heq]; exact ⟨hφuS, fun y hy => by
                    rw [relSat_substOne]
                    have hleY := hlLe y hy
                    simp only [RelSat, evalRelTerm_bitLen] at hleY
                    exact hAll.2 y (envMatch_of_advLe hle₁ hy) _ hleY⟩)
                (fun hm' => ⟨(hΓ γ (.tail _ hm')).1, lockedTrue_mono hle₁ (hΓ γ (.tail _ hm')).2⟩)
            walkDeriv W d₂ P st₁ ρ hρ hTasks₂ hRow₂ hQ₂ hΓ₂ hΔ₁
  | _, _, Γ, _, .allSharpR (Δ := Δ) (t := t) (φ := φ) sub, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ => by
      let L := (relLenPoly t.toFunc).comp P
      let P' := P.max L
      have hRowEq : (rowsBound P (.allSharpR sub)).eval W.m =
          ((L.add (PolyBound.const 1)).mul (rowsBound P' sub)).eval W.m := rfl
      have hDtEq : (dtCallsBound P (.allSharpR sub)).eval W.m =
          ((PolyBound.const 1).add
            ((L.add (PolyBound.const 1)).mul ((dtCallsBound P' sub).add (PolyBound.const 3)))).eval W.m := rfl
      rw [hRowEq] at hRow
      rw [hRowEq, hDtEq] at hQ
      let hAll := deltaFormulaOK_allSharp (hΔ (.allSharp t φ) List.mem_cons_self)
      have hφS : IsRelSigmaKb (d + 1) φ = true := by simpa [isRelSigmaKb_allSharp_eq] using hAll.1
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (mem_collectFormTasks (.tail _ hm) hS))))
      have hMemTEq : checkTask d (.eq (.var 0) (t.rename Fin.succ)) P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      have hMemLe : checkTask d (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _ (.tail _ List.mem_cons_self)))
      have hMemPhi : checkTask d φ P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ (.tail _ List.mem_cons_self))))
      have hTasksSub : ∀ task ∈ collectProofOPVs d P' sub, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      let lt := lockTermValue W st ρ P P' hρ t rfl hMemTEq
      let tVal := lt.1.1; let st₁ := lt.1.2; let bound := bitLen tVal
      have hboundLe : bound ≤ L.eval W.m := by
        dsimp only [bound]; change bitLen lt.1.1 ≤ L.eval W.m
        rw [lt.2.1]; exact relTerm_bitLen_le_poly _ ρ P hρ t
      let walkSub :
          ∀ (st0 : AdvState W.m W.B), st₁.le st0 → (v : Nat) → v ≤ bound →
            st0.T_rows + (rowsBound P' sub).eval W.m < 2 ^ W.m - 1 →
            st0.queried.length + (dtCallsBound P' sub).eval W.m * W.Hmax +
              (rowsBound P' sub).eval W.m < W.B →
            LockedTrue W.dec st0 (consEnv v ρ) (.le (.var 0) (relBitLenTerm (t.rename Fin.succ))) →
            ¬ RelSat (refOracle W.dec (witnessEnv st0.queried)) (consEnv v ρ) φ →
            (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st0 ρ δ) →
            WalkOut W st0 ((rowsBound P' sub).eval W.m)
              ((dtCallsBound P' sub).eval W.m * W.Hmax + (rowsBound P' sub).eval W.m)
              (consEnv v ρ) (φ :: Δ.map (·.rename Fin.succ)) :=
        fun st0 hBase v hv hR0 hQ0 hlLe hvNot hΔ0 => by
          have hvP' : maxBitLen (consEnv v ρ) ≤ P'.eval W.m := by
            rw [maxBitLen_consEnv]
            exact Nat.max_le.mpr
              ⟨Nat.le_trans (Nat.le_trans (bitLen_mono (Nat.le_trans hv (bitLen_le_self_sep _))) hboundLe)
                (PolyBound.le_eval_max_right _ _ W.m),
               Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
          have hle0 : st.le st0 := AdvState.le_trans lt.2.2.1 hBase
          have hΓ0 : ∀ γ ∈ .le (.var 0) (relBitLenTerm (t.rename Fin.succ)) ::
              Γ.map (·.rename Fin.succ),
              IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st0 (consEnv v ρ) γ := by
            intro γ hm
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact ⟨isRelSigmaKb_of_isRelSigma0b (d + 1) rfl, hlLe⟩
            rcases List.mem_map.mp hm1 with ⟨γ₀, hγ₀, rfl⟩
            exact ⟨by rw [isRelSigmaKb_rename]; exact (hΓ γ₀ hγ₀).1,
              fun y hy => by
                simp only [relSat_rename, consEnv_succ]
                exact (hΓ γ₀ hγ₀).2 y (envMatch_of_advLe hle0 hy)⟩
          have hΔ0' : ∀ δ ∈ φ :: Δ.map (·.rename Fin.succ),
              DeltaFormulaOK (d := d) W.dec st0 (consEnv v ρ) δ := fun δ hm =>
            (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hφS hvNot)
              (fun hm1 => by
                rcases List.mem_map.mp hm1 with ⟨δ₀, hδ₀, rfl⟩
                exact deltaFormulaOK_rename_succ (hΔ0 δ₀ hδ₀))
          exact walkDeriv W sub P' st0 (consEnv v ρ) hvP' hTasksSub hR0 hQ0 hΓ0 hΔ0'
      have hRowAll := pb_allSharpR_rows L (rowsBound P' sub) W.m
      have hDtAll := pb_allSharpR_dt_mul L (dtCallsBound P' sub) W.m W.Hmax
      rw [Nat.add_mul, Nat.one_mul] at hDtAll
      have hRowL : st₁.T_rows + (bound + 1) * (rowsBound P' sub).eval W.m < 2 ^ W.m - 1 := by
        rw [lt.2.2.2.1]
        have hm1 : (bound + 1) * (rowsBound P' sub).eval W.m ≤
            (L.eval W.m + 1) * (rowsBound P' sub).eval W.m :=
          Nat.mul_le_mul_right _ (Nat.succ_le_succ hboundLe)
        omega
      have hQL : st₁.queried.length +
          ((bound + 1) * ((dtCallsBound P' sub).eval W.m + 2) + (bound + 1)) * W.Hmax +
          (bound + 1) * (rowsBound P' sub).eval W.m < W.B := by
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lt.2.2.2.2.2.1
        have hm1 : (bound + 1) * (rowsBound P' sub).eval W.m ≤
            (L.eval W.m + 1) * (rowsBound P' sub).eval W.m :=
          Nat.mul_le_mul_right _ (Nat.succ_le_succ hboundLe)
        have hq1 : (bound + 1) * ((dtCallsBound P' sub).eval W.m + 2) + (bound + 1) ≤
            (L.eval W.m + 1) * ((dtCallsBound P' sub).eval W.m + 3) := by
          calc (bound + 1) * ((dtCallsBound P' sub).eval W.m + 2) + (bound + 1)
              = (bound + 1) * ((dtCallsBound P' sub).eval W.m + 3) := by ring
            _ ≤ (L.eval W.m + 1) * ((dtCallsBound P' sub).eval W.m + 3) :=
                Nat.mul_le_mul_right _ (Nat.succ_le_succ hboundLe)
        have hq2 := Nat.mul_le_mul_right W.Hmax hq1
        omega
      have outLoop := walkAllSharpLoop W ρ P P' t φ Δ st₁ tVal bound rfl rfl hρ hφS
        hMemLe hMemPhi hMemDelta ((rowsBound P' sub).eval W.m) ((dtCallsBound P' sub).eval W.m)
        walkSub (bound + 1) st₁ (AdvState.le_refl st₁) [] lt.2.2.2.2.2.2 List.nodup_nil
        (fun _ h => by cases h) (by simp) hRowL hQL
        (deltaListOK_of_const_witnessEnv lt.2.2.1 lt.2.2.2.2.1 fun δ hm => hΔ δ (.tail _ hm))
      have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lt.2.2.2.2.2.1
      have hm1 : (bound + 1) * (rowsBound P' sub).eval W.m ≤
          (L.eval W.m + 1) * (rowsBound P' sub).eval W.m :=
        Nat.mul_le_mul_right _ (Nat.succ_le_succ hboundLe)
      have hq1 : (bound + 1) * ((dtCallsBound P' sub).eval W.m + 2) + (bound + 1) ≤
          (L.eval W.m + 1) * ((dtCallsBound P' sub).eval W.m + 3) := by
        calc (bound + 1) * ((dtCallsBound P' sub).eval W.m + 2) + (bound + 1)
            = (bound + 1) * ((dtCallsBound P' sub).eval W.m + 3) := by ring
          _ ≤ (L.eval W.m + 1) * ((dtCallsBound P' sub).eval W.m + 3) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_succ hboundLe)
      have hq2 := Nat.mul_le_mul_right W.Hmax hq1
      rcases outLoop with ⟨⟨stOut, wOut⟩, hle, hR, hq, hm, hS, hl⟩
      dsimp only at hR hq
      exact ⟨(stOut, wOut), AdvState.le_trans lt.2.2.1 hle,
        by dsimp only; rw [hRowEq]; rw [lt.2.2.2.1] at hR; omega,
        by dsimp only; rw [hRowEq, hDtEq]; omega,
        hm, hS, hl⟩
  | _, _, Γ, _, .pind (Δ := Δ) φ t htr hφS d₀ ds, P, st, ρ, hρ, hTasks, hRow, hQ, hΓ, hΔ => by
      let L := (relLenPoly t.toFunc).comp P
      let P' := P.max L
      have hRowEq : (rowsBound P (.pind φ t htr hφS d₀ ds)).eval W.m =
          ((rowsBound P d₀).add (L.mul (rowsBound P' ds))).eval W.m := rfl
      have hDtEq : (dtCallsBound P (.pind φ t htr hφS d₀ ds)).eval W.m =
          ((dtCallsBound P d₀).add
            ((L.mul ((dtCallsBound P' ds).add (PolyBound.const 2))).add (PolyBound.const 4))).eval W.m := rfl
      rw [hRowEq] at hRow
      rw [hRowEq, hDtEq] at hQ
      have hMemDelta : ∀ δ ∈ Δ, IsRelSigmaKb (d + 1) δ = true → checkTask d δ P ∈ topOPVs :=
        fun δ hm hS => hTasks _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ (mem_collectFormTasks (.tail _ hm) hS)))))
      have hMemTEq : checkTask d (.eq (.var 0) (t.rename Fin.succ)) P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self)))
      have hMemPhiT : checkTask d (φ.subst (relSubstOne t)) P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ List.mem_cons_self))))
      have hMemPhi0 : checkTask d (φ.subst (relSubstOne relZeroTerm)) P ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ (.tail _ List.mem_cons_self)))))
      have hMemPhi : checkTask d φ P' ∈ topOPVs :=
        hTasks _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))
      have hTasks₀ : ∀ task ∈ collectProofOPVs d P d₀, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_left _ (List.mem_append_right _ ht))
      have hTasksS : ∀ task ∈ collectProofOPVs d P' ds, task ∈ topOPVs :=
        fun t ht => hTasks t (List.mem_append_right _ ht)
      have hΔTail : ∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm => hΔ δ (.tail _ hm)
      have hφ0S : IsRelSigmaKb (d + 1) (φ.subst (relSubstOne relZeroTerm)) = true := by
        rw [isRelSigmaKb_subst]; exact hφS
      have hRowPind := pb_pind_rows (rowsBound P d₀) L (rowsBound P' ds) W.m
      have hDtPind := pb_pind_dt_mul (dtCallsBound P d₀) L (dtCallsBound P' ds) W.m W.Hmax
      rw [Nat.add_mul] at hDtPind
      let runLoop :
          ∀ (st₁ : AdvState W.m W.B), st.le st₁ →
            st₁.T_rows ≤ st.T_rows + (rowsBound P d₀).eval W.m →
            st₁.queried.length ≤ st.queried.length +
              ((dtCallsBound P d₀).eval W.m + 2) * W.Hmax + (rowsBound P d₀).eval W.m →
            LockedTrue W.dec st₁ ρ (φ.subst (relSubstOne relZeroTerm)) →
            (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st₁ ρ δ) →
            WalkOut W st₁ (L.eval W.m * (rowsBound P' ds).eval W.m)
              ((L.eval W.m * ((dtCallsBound P' ds).eval W.m + 2) + 2) * W.Hmax +
                L.eval W.m * (rowsBound P' ds).eval W.m) ρ
              (φ.subst (relSubstOne t) :: Δ) :=
        fun st₁ hle₁ hR₁ hq₁ hl0 hΔ₁ => by
          let lt := lockTermValue W st₁ ρ P P' hρ t rfl hMemTEq
          let tVal := lt.1.1; let st₂ := lt.1.2; let bound := bitLen tVal
          have hboundLe : bound ≤ L.eval W.m := by
            dsimp only [bound]; change bitLen lt.1.1 ≤ L.eval W.m
            rw [lt.2.1]; exact relTerm_bitLen_le_poly _ ρ P hρ t
          have hs0 : LockedTrue W.dec st₂ (consEnv (tVal / 2 ^ bound) ρ) φ := by
            have hlt : tVal < 2 ^ bound := lt_two_pow_bitLen tVal
            rw [Nat.div_eq_of_lt hlt]
            intro y hy
            have h0 := hl0 y (envMatch_of_advLe lt.2.2.1 hy)
            rwa [relSat_substOne, evalRelTerm_zero] at h0
          let walkStep :
              ∀ (st0 : AdvState W.m W.B), st₂.le st0 → (sNext : Nat) → sNext ≤ tVal →
                st0.T_rows + (rowsBound P' ds).eval W.m < 2 ^ W.m - 1 →
                st0.queried.length + (dtCallsBound P' ds).eval W.m * W.Hmax +
                  (rowsBound P' ds).eval W.m < W.B →
                LockedTrue W.dec st0 (consEnv sNext ρ)
                  (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))) →
                ¬ RelSat (refOracle W.dec (witnessEnv st0.queried)) (consEnv sNext ρ) φ →
                (∀ δ ∈ Δ, DeltaFormulaOK (d := d) W.dec st0 ρ δ) →
                WalkOut W st0 ((rowsBound P' ds).eval W.m)
                  ((dtCallsBound P' ds).eval W.m * W.Hmax + (rowsBound P' ds).eval W.m)
                  (consEnv sNext ρ) (φ :: Δ.map (·.rename Fin.succ)) :=
            fun st0 hBase0 sNext hsNext hR0 hQ0 hlHalf hnotS hΔ0 => by
              have hsP' : maxBitLen (consEnv sNext ρ) ≤ P'.eval W.m := by
                rw [maxBitLen_consEnv]
                have htEval : evalRelTerm (refOracle W.dec (witnessEnv st₂.queried)) ρ t = tVal :=
                  lockedEq_eval lt.2.2.2.2.2.2 (envMatch_witnessEnv st₂.queried)
                have hsBL : bitLen sNext ≤ ((relLenPoly t.toFunc).comp P).eval W.m :=
                  Nat.le_trans (bitLen_mono hsNext)
                    (by rw [← htEval]; exact relTerm_bitLen_le_poly _ ρ P hρ t)
                exact Nat.max_le.mpr ⟨Nat.le_trans hsBL (PolyBound.le_eval_max_right _ _ W.m),
                  Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ W.m)⟩
              have hle0 : st.le st0 := AdvState.le_trans hle₁ (AdvState.le_trans lt.2.2.1 hBase0)
              have hΓ0 : ∀ γ ∈ φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0))) ::
                  Γ.map (·.rename Fin.succ),
                  IsRelSigmaKb (d + 1) γ = true ∧ LockedTrue W.dec st0 (consEnv sNext ρ) γ := by
                intro γ hm
                rcases List.mem_cons.mp hm with rfl | hm1
                · exact ⟨by rw [isRelSigmaKb_subst]; exact hφS, hlHalf⟩
                rcases List.mem_map.mp hm1 with ⟨γ₀, hγ₀, rfl⟩
                exact ⟨by rw [isRelSigmaKb_rename]; exact (hΓ γ₀ hγ₀).1,
                  fun y hy => by
                    simp only [relSat_rename, consEnv_succ]
                    exact (hΓ γ₀ hγ₀).2 y (envMatch_of_advLe hle0 hy)⟩
              have hΔ0' : ∀ δ ∈ φ :: Δ.map (·.rename Fin.succ),
                  DeltaFormulaOK (d := d) W.dec st0 (consEnv sNext ρ) δ := fun δ hm =>
                (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hφS hnotS)
                  (fun hm1 => by
                    rcases List.mem_map.mp hm1 with ⟨δ₀, hδ₀, rfl⟩
                    exact deltaFormulaOK_rename_succ (hΔ0 δ₀ hδ₀))
              exact walkDeriv W ds P' st0 (consEnv sNext ρ) hsP' hTasksS hR0 hQ0 hΓ0 hΔ0'
          have h1 : st₂.queried.length ≤ st₁.queried.length + W.Hmax := lt.2.2.2.2.2.1
          have hm1 : bound * (rowsBound P' ds).eval W.m ≤
              L.eval W.m * (rowsBound P' ds).eval W.m := Nat.mul_le_mul_right _ hboundLe
          have hq1 : bound * ((dtCallsBound P' ds).eval W.m + 2) + 1 ≤
              L.eval W.m * ((dtCallsBound P' ds).eval W.m + 2) + 1 :=
            Nat.succ_le_succ (Nat.mul_le_mul_right _ hboundLe)
          have hq2 := Nat.mul_le_mul_right W.Hmax hq1
          simp only [Nat.add_mul, Nat.one_mul] at hq₁ hq2
          have hRowL : st₂.T_rows + bound * (rowsBound P' ds).eval W.m < 2 ^ W.m - 1 := by
            rw [lt.2.2.2.1]; omega
          have hQL : st₂.queried.length +
              (bound * ((dtCallsBound P' ds).eval W.m + 2) + 1) * W.Hmax +
              bound * (rowsBound P' ds).eval W.m < W.B := by
            simp only [Nat.add_mul, Nat.one_mul] at hDtPind ⊢
            omega
          have outLoop := walkPindLoop W ρ P P' t φ Δ st₂ tVal bound rfl rfl hρ hφS hMemPhi
            hMemPhiT hMemDelta ((rowsBound P' ds).eval W.m) ((dtCallsBound P' ds).eval W.m)
            walkStep bound (Nat.le_refl bound) st₂ (AdvState.le_refl st₂) lt.2.2.2.2.2.2 hs0
            hRowL hQL (deltaListOK_of_const_witnessEnv lt.2.2.1 lt.2.2.2.2.1 hΔ₁)
          rcases outLoop with ⟨⟨stOut, wOut⟩, hle, hR, hq, hm, hS, hl⟩
          dsimp only at hR hq
          have hR' : stOut.T_rows ≤ st₁.T_rows + L.eval W.m * (rowsBound P' ds).eval W.m := by
            rw [lt.2.2.2.1] at hR; omega
          have hq' : stOut.queried.length ≤ st₁.queried.length +
              ((L.eval W.m * ((dtCallsBound P' ds).eval W.m + 2) + 2) * W.Hmax +
                L.eval W.m * (rowsBound P' ds).eval W.m) := by
            simp only [Nat.add_mul, Nat.one_mul] at hq ⊢; omega
          exact ⟨(stOut, wOut), AdvState.le_trans lt.2.2.1 hle, hR', hq', hm, hS, hl⟩
      if hsat0 : RelSat (refOracle W.dec (witnessEnv st.queried)) ρ
          (φ.subst (relSubstOne relZeroTerm)) then
        let lk0 := lockSigmaFormula W st ρ P hρ (φ.subst (relSubstOne relZeroTerm))
          hφ0S hMemPhi0 hsat0
        let st₁ := lk0.1
        have h1 : st₁.queried.length ≤ st.queried.length + W.Hmax := lk0.2.2.2.2.1
        have h1Le : W.Hmax ≤ ((dtCallsBound P d₀).eval W.m + 2) * W.Hmax :=
          Nat.le_mul_of_pos_left W.Hmax (by omega)
        have outL := runLoop st₁ lk0.2.1 (by rw [lk0.2.2.1]; exact Nat.le_add_right _ _)
          (by omega) lk0.2.2.2.2.2
          (deltaListOK_of_const_witnessEnv lk0.2.1 lk0.2.2.2.1 hΔTail)
        rcases outL with ⟨⟨stOut, wOut⟩, hle, hR, hq, hm, hS, hl⟩
        dsimp only at hR hq
        have hR' : stOut.T_rows ≤
            st.T_rows + (rowsBound P (.pind φ t htr hφS d₀ ds)).eval W.m := by
          rw [hRowEq, lk0.2.2.1] at *; omega
        have hq' : stOut.queried.length ≤ st.queried.length +
            ((dtCallsBound P (.pind φ t htr hφS d₀ ds)).eval W.m * W.Hmax +
              (rowsBound P (.pind φ t htr hφS d₀ ds)).eval W.m) := by
          rw [hRowEq, hDtEq]
          simp only [Nat.add_mul] at hq hDtPind ⊢
          omega
        exact ⟨(stOut, wOut), AdvState.le_trans lk0.2.1 hle, hR', hq', hm, hS, hl⟩
      else
        have hRow₀ : st.T_rows + (rowsBound P d₀).eval W.m < 2 ^ W.m - 1 := by omega
        have hQ₀ : st.queried.length + (dtCallsBound P d₀).eval W.m * W.Hmax +
            (rowsBound P d₀).eval W.m < W.B := by
          omega
        have hΔ₀ : ∀ δ ∈ φ.subst (relSubstOne relZeroTerm) :: Δ,
            DeltaFormulaOK (d := d) W.dec st ρ δ := fun δ hm =>
          (List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact .isSigma hφ0S hsat0)
            (fun hm' => hΔTail δ hm')
        exact finishAfterPrincipal W P ρ hρ st
          (rB₂ := L.eval W.m * (rowsBound P' ds).eval W.m)
          (qB₂ := (L.eval W.m * ((dtCallsBound P' ds).eval W.m + 2) + 2) * W.Hmax +
            L.eval W.m * (rowsBound P' ds).eval W.m)
          (φ.subst (relSubstOne relZeroTerm)) Δ
          (φ.subst (relSubstOne t) :: Δ) hMemDelta hΔTail (fun _ hw => .tail _ hw)
          (by
            rw [hRowEq, hDtEq]
            simp only [Nat.add_mul, Nat.one_mul] at hDtPind ⊢
            exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
          (walkDeriv W d₀ P st ρ hρ hTasks₀ hRow₀ hQ₀ hΓ hΔ₀)
          fun st₁ hle₁ hR₁ hq₁ hl0 hΔ₁ =>
            runLoop st₁ hle₁ hR₁ (by rw [Nat.add_mul]; omega) hl0 hΔ₁
  | _, _, _, _, .ind _ _ h _ _ _, _, _, _, _, _, _, _, _, _ => absurd h (by decide)

/-! ## Section 3: Main Refutation `S^i_2(α) ⊬ maxSipserForm i` & Strict Separation `S^i_2(α) ⊊ T^i_2(α)` -/

/-- Identity renaming leaves every `RelPV1Term` unchanged. -/
theorem relPV1Term_rename_id_sep {ctx : Nat} : ∀ t : RelPV1Term ctx, t.rename id = t
  | .var _ => rfl
  | .app _ args => congrArg (RelPV1Term.app _) (funext fun i => relPV1Term_rename_id_sep (args i))

/-- Identity renaming leaves every `RelBussForm` unchanged. -/
theorem relBussForm_rename_id_sep {ctx : Nat} : ∀ φ : RelBussForm ctx, φ.rename id = φ
  | .bot => rfl
  | .top => rfl
  | .eq a b => congrArg₂ RelBussForm.eq (relPV1Term_rename_id_sep a) (relPV1Term_rename_id_sep b)
  | .le a b => congrArg₂ RelBussForm.le (relPV1Term_rename_id_sep a) (relPV1Term_rename_id_sep b)
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_id_sep φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_rename_id_sep φ) (relBussForm_rename_id_sep ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_rename_id_sep φ) (relBussForm_rename_id_sep ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_rename_id_sep φ) (relBussForm_rename_id_sep ψ)
  | .exB b φ =>
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.exB (relPV1Term_rename_id_sep b) (by rw [hl]; exact relBussForm_rename_id_sep φ)
  | .allB b φ =>
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.allB (relPV1Term_rename_id_sep b) (by rw [hl]; exact relBussForm_rename_id_sep φ)
  | .exSharp b φ =>
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.exSharp (relPV1Term_rename_id_sep b) (by rw [hl]; exact relBussForm_rename_id_sep φ)
  | .allSharp b φ =>
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by funext j; cases j using Fin.cases <;> rfl
      congrArg₂ RelBussForm.allSharp (relPV1Term_rename_id_sep b) (by rw [hl]; exact relBussForm_rename_id_sep φ)

private theorem dblTerm_subst_sep {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) (t : RelPV1Term c₁) :
    (dblTerm t).subst σ = dblTerm (t.subst σ) := by
  simp only [dblTerm, relPredTerm, relSmashTerm, relS0Term, relOneTerm, relZeroTerm,
    RelPV1Term.subst, relVec2]
  congr 1; funext _; congr 1; funext j; fin_cases j
  · rfl
  · simp [RelPV1Term.subst]; funext _; congr 1; funext _; congr 1
    funext z; exact Fin.elim0 z

private theorem iterDblTerm_subst_sep : ∀ (k : Nat) {c₁ c₂ : Nat}
    (σ : Fin c₁ → RelPV1Term c₂) (t : RelPV1Term c₁),
    (iterDblTerm k t).subst σ = iterDblTerm k (t.subst σ)
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, σ, t => by
      simp only [iterDblTerm, dblTerm_subst_sep, iterDblTerm_subst_sep k σ t]

/-- `maxSipserForm (d + 1)` is never syntactically in `Σ^b_{d+1}(α)`. -/
theorem isRelSigmaKb_maxSipserForm_false (d : Nat) :
    IsRelSigmaKb (d + 1) (maxSipserForm (d + 1)) = false := by
  by_contra h
  have ht : IsRelSigmaKb (d + 1) (maxSipserForm (d + 1)) = true := by
    cases hs : IsRelSigmaKb (d + 1) (maxSipserForm (d + 1)) <;> simp_all
  dsimp only [maxSipserForm, relMaxWitnessForm_i] at ht
  have hbody := isRelSigmaKb_of_exB ht
  rw [← isRelSigmaKb_subst (d + 1) (relSubstOne (.var (0 : Fin 1)))] at hbody
  have hSubEq :
      (RelBussForm.conj (maxSipserGuard (d + 1))
        (.allB ((RelPV1Term.var (ctx := 1) 0).rename Fin.succ)
          (.impl (.le (relSuccTerm (.var 1)) (.var 0))
            (relDualNegK ((maxSipserGuard (d + 1)).rename relShift1Ren))))).subst
        (relSubstOne (.var (0 : Fin 1))) =
      shape2Form (d + 1) 1 (0 : Fin 1) (.var 0) := by
    have hL : (maxSipserGuard (d + 1)).subst (relSubstOne (.var (0 : Fin 1))) =
        (maxSipserGuard (d + 1)).subst (Fin.cases (.var 0) (fun _ => .var (0 : Fin 1))) := by
      congr 1; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => rw [Fin.eq_zero k]; rfl
    have hSub : ((relDualNegK ((maxSipserGuard (d + 1)).rename relShift1Ren)).subst
          (liftRelSubst (relSubstOne (.var (0 : Fin 1))))) =
        .conj (.neg (.eq (.var 0) relZeroTerm))
          (.allB (iterDblTerm 2 (.var 1)) (shape6Body (d + 1) 3 (2 : Fin 3) (.var 1) (.var 0))) := by
      rw [relDualNegK_subst, relBussForm_subst_rename]
      have hs : (maxSipserGuard (d + 1)).subst (fun j =>
          liftRelSubst (relSubstOne (.var (0 : Fin 1))) (relShift1Ren j)) =
          (maxSipserGuard (d + 1)).subst (Fin.cases (.var 0) (fun _ => .var (1 : Fin 2))) := by
        congr 1; funext j; cases j using Fin.cases with
        | zero => rfl
        | succ k => rw [Fin.eq_zero k]; rfl
      rw [hs]
      simp only [maxSipserGuard, sipserSigmaForm, RelBussForm.subst, relDualNegK,
        relZeroTerm_subst, iterDblTerm_subst_sep, RelPV1Term.subst, Fin.cases_succ,
        relDualNegK_subst]
      congr 2
      change relDualNegK ((sipserSubGate 0 ((d + 1) - 1) true
          (RelPV1Term.var (ctx := 3) 2) (relVec2 (.var 1) (.var 0))).subst _) =
        shape6Body (d + 1) 3 (2 : Fin 3) (.var 1) (.var 0)
      dsimp only [shape6Body]
      congr 2; funext j; cases j using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases with
        | zero => rfl
        | succ z => rw [Fin.eq_zero z]; rfl
    have hR : (RelBussForm.allB ((RelPV1Term.var (ctx := 1) 0).rename Fin.succ)
          (.impl (.le (relSuccTerm (.var 1)) (.var 0))
            (relDualNegK ((maxSipserGuard (d + 1)).rename relShift1Ren)))).subst
          (relSubstOne (.var (0 : Fin 1))) =
        shape3Form (d + 1) 1 (0 : Fin 1) (.var 0) := by
      simp only [RelBussForm.subst, RelPV1Term.rename, RelPV1Term.subst, liftRelSubst, relSubstOne,
        Fin.cases_succ, BussHierarchyArbitraryLevel.relSuccTerm_subst, Fin.cases_zero]
      rw [hSub]
      rfl
    change RelBussForm.conj ((maxSipserGuard (d + 1)).subst (relSubstOne (.var (0 : Fin 1))))
        ((RelBussForm.allB ((RelPV1Term.var (ctx := 1) 0).rename Fin.succ)
          (.impl (.le (relSuccTerm (.var 1)) (.var 0))
            (relDualNegK ((maxSipserGuard (d + 1)).rename relShift1Ren)))).subst
          (relSubstOne (.var (0 : Fin 1)))) =
      shape2Form (d + 1) 1 (0 : Fin 1) (.var 0)
    rw [hL, hR]; rfl
  rw [hSubEq, isRelSigmaKb_shape2_false] at hbody
  cases hbody

/-- **Lower bound (`S^i_2(α) ⊬ maxSipserForm i` for every `i ≥ 1`):**
No unrestricted `FullS2iProof i [] [maxSipserForm i]` exists (`∀ i ≥ 1`). -/
theorem fullS2i_refutes_maxSipserForm {i : Nat} (hi : 1 ≤ i) :
    ¬ Nonempty (FullS2iProof i [] [maxSipserForm i]) := by
  rintro ⟨π⟩
  cases i with
  | zero => omega
  | succ d =>
      let ⟨_, πFree⟩ := fullRelLKB_elim_bounded (anchorLvl := d + 1) (Nat.le_refl (d + 1)) π
      let P0 : PolyBound := { coeff := 1, deg := 1 }
      let topOPVs := collectProofOPVs d P0 πFree
      let extraPoly := (rowsBound P0 πFree).add (dtCallsBound P0 πFree)
      obtain ⟨W⟩ := sipser_kpt_collapse d topOPVs (fun m => 2 ^ m)
        (fun m => ⟨Nat.two_pow_pos m, Nat.le_refl _⟩) extraPoly
      have hm6 : 6 ≤ W.m := W.hm
      have hExLt : extraPoly.eval W.m < 2 ^ (W.m / 2) := W.hExtra
      have hRowsLt : (rowsBound P0 πFree).eval W.m < 2 ^ (W.m / 2) := by
        have h1 := PolyBound.le_eval_add (rowsBound P0 πFree) (dtCallsBound P0 πFree) W.m
        exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) h1) hExLt
      have hDtLt : (dtCallsBound P0 πFree).eval W.m < 2 ^ (W.m / 2) := by
        have h1 := PolyBound.le_eval_add (rowsBound P0 πFree) (dtCallsBound P0 πFree) W.m
        exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) h1) hExLt
      have hPowHalf : 2 ^ (W.m / 2) * 2 ≤ 2 ^ W.m := by
        have : 2 ^ (W.m / 2) * 2 = 2 ^ (W.m / 2 + 1) := by rw [Nat.pow_succ]
        rw [this]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hPowSq : 2 ^ (W.m / 2) * 2 ^ (W.m / 2) ≤ 2 ^ W.m := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hRowCap : (emptyAdvState W.m W.B).T_rows + (rowsBound P0 πFree).eval W.m <
          2 ^ W.m - 1 := by
        have hposHalf : 1 ≤ 2 ^ (W.m / 2) := Nat.two_pow_pos _
        dsimp only [emptyAdvState]
        omega
      have hQCap : (emptyAdvState W.m W.B).queried.length +
          (dtCallsBound P0 πFree).eval W.m * W.Hmax + (rowsBound P0 πFree).eval W.m < W.B := by
        have hMul : (dtCallsBound P0 πFree).eval W.m * W.Hmax ≤ 2 ^ W.m :=
          Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hDtLt) (Nat.le_of_lt W.hHmax)) hPowSq
        have hRow2 : (rowsBound P0 πFree).eval W.m < 2 ^ W.m := by omega
        have h3m : 2 * 2 ^ W.m ≤ W.B := by
          have hpow : 2 ^ (W.m + 1) ≤ 2 ^ (3 * W.m) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.pow_succ'] at hpow
          exact Nat.le_trans hpow W.hBsurplus
        simp only [emptyAdvState, List.length_nil]
        omega
      let ρ0 : Fin 1 → Nat := fun _ => 2 ^ W.m - 1
      have hρ0 : maxBitLen ρ0 ≤ P0.eval W.m := by
        have hmEq : maxBitLen ρ0 = W.m := by
          simp only [ρ0, maxBitLen, bitLen_pow2_sub_one_loc W.m]
          exact Nat.max_zero W.m
        rw [hmEq]
        simp only [P0, PolyBound.eval, Nat.one_mul, Nat.pow_one]
        omega
      have hΔ0 : ∀ δ ∈ [maxSipserForm (d + 1)],
          DeltaFormulaOK (d := d) W.dec (emptyAdvState W.m W.B) ρ0 δ := fun δ hm => by
        rcases List.mem_cons.mp hm with rfl | hnil
        · have hid : shape1Form (d + 1) 1 (0 : Fin 1) = maxSipserForm (d + 1) := by
            have hidF : (fun _ : Fin 1 => (0 : Fin 1)) = id := by
              funext j; exact (Fin.eq_zero j).symm
            simp [shape1Form, hidF]
            exact relBussForm_rename_id_sep _
          rw [← hid]
          exact .shape1 (x := 0) rfl
        · cases hnil
      let out := walkDeriv W πFree P0 (emptyAdvState W.m W.B) ρ0 hρ0 (fun _ hm => hm)
        hRowCap hQCap (fun _ hm => by cases hm) hΔ0
      rcases out with ⟨⟨_, w⟩, _, _, _, hm, hS, _⟩
      rcases List.mem_cons.mp hm with rfl | hnil
      · rw [isRelSigmaKb_maxSipserForm_false] at hS; cases hS
      · cases hnil

/-- **Unconditional Relativized Infinite Strict Separation `S^i_2(α) ⊊ T^i_2(α)` (`∀ i ≥ 1`):**
For every hierarchy level `i ≥ 1`, `S^i_2(α)` embeds into `T^i_2(α)`, `T^i_2(α)` proves the
relativized maximal-Sipser witness principle `maxSipserForm i`, and `S^i_2(α)` refutes it. -/
theorem s2i_strictly_below_t2i_alpha {i : Nat} (hi : 1 ≤ i) :
    (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      Nonempty (FullS2iProof i Γ Δ) → Nonempty (FullT2iProof i Γ Δ)) ∧
    Nonempty (FullT2iProof i [] [maxSipserForm i]) ∧
    ¬ Nonempty (FullS2iProof i [] [maxSipserForm i]) :=
  ⟨fun ⟨π⟩ => ⟨fullS2i_le_fullT2i π⟩,
   ⟨fullT2i_proves_maxSipserForm hi⟩,
   fullS2i_refutes_maxSipserForm hi⟩

end PNP.RelativizedBussSi2VsTi2Separation
