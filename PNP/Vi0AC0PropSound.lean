/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Vi0AC0Witnessing

/-!
# Propositional, Bounded-Quantifier & Cut Soundness Helpers for `vi0_extract`

Provides modular soundness theorems for all propositional connectives (`andL`, `andR`, `orL`,
`orR`, `impL`, `impR`), positive/negative instantiation rules (`bAllL`, `bExR`), and `Σ^B_1 ∪ Π^B_1`
cuts (`cut`), keeping each module compact and fast for incremental elaboration.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith

private theorem mem_zip_append_iff {α β : Type _} {a b : List α} {x y : List β}
    (h1 : x.length = a.length) (_h2 : y.length = b.length) (p : α × β) :
    p ∈ (a ++ b).zip (x ++ y) ↔ p ∈ a.zip x ∨ p ∈ b.zip y := by
  induction a generalizing x with
  | nil =>
      cases x with
      | nil => simp
      | cons _ _ => simp at h1
  | cons u us ih =>
      cases x with
      | nil => simp at h1
      | cons v vs =>
          simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
          rw [ih (Nat.succ.inj h1), or_assoc]

/-- Replace slot `t` with `t'` in `a ++ t :: b` while keeping the same witness list when `checkH0`
    for `t` implies `checkH0` for `t'`. -/
theorem existsCheckH0_replaceSlot_id {ρ : Nat → Nat} {σ : Nat → Word}
    {a b : List (Bool × SOFormula)} {t t' : Bool × SOFormula} {ws : List HVal0}
    (hlen : ws.length = (a ++ t :: b).length)
    (hEx : ExistsCheckH0 ρ σ (a ++ t :: b) ws)
    (htrans : ∀ w, evalSymBool0 ρ σ (checkH0 t.1 t.2 w) = true →
      evalSymBool0 ρ σ (checkH0 t'.1 t'.2 w) = true) :
    ExistsCheckH0 ρ σ (a ++ t' :: b) ws := by
  obtain ⟨ws₁, w, ws₂, rfl, hlen₁, hlen₂⟩ := list_split_cons a t b ws hlen
  rcases hEx with ⟨p, hpm, hpe⟩
  rw [mem_zip_append_iff hlen₁ (by simp [hlen₂]), List.zip_cons_cons, List.mem_cons] at hpm
  rcases hpm with hm | rfl | hm
  · exact ⟨p, (mem_zip_append_iff hlen₁ (by simp [hlen₂]) p).mpr (Or.inl hm), hpe⟩
  · exact ⟨(t', w), (mem_zip_append_iff hlen₁ (by simp [hlen₂]) _).mpr (Or.inr (by simp)), htrans w hpe⟩
  · exact ⟨p, (mem_zip_append_iff hlen₁ (by simp [hlen₂]) p).mpr (Or.inr (List.mem_cons_of_mem _ hm)), hpe⟩

/-- Membership in `ts.zip (List.replicate ts.length x)` for every `t ∈ ts`. -/
theorem mem_zip_replicate {α β : Type _} {t : α} {ts : List α} {x : β}
    (ht : t ∈ ts) : (t, x) ∈ ts.zip (List.replicate ts.length x) := by
  induction ts with
  | nil => cases ht
  | cons a as ih =>
      simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.mem_cons]
      rcases List.mem_cons.mp ht with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (ih htl)

/-- Any `S0Lift` target formula is string-quantifier-free (`hasNoStrQuant ψ = true`). -/
theorem s0Lift_hasNoStrQuant {φ : SigmaB0Form} {ψ : SOFormula} (hl : S0Lift φ ψ) :
    hasNoStrQuant ψ = true := by
  cases hl <;> rfl

/-- `hasNoStrQuant` is preserved by `substStr`. -/
@[simp] theorem hasNoStrQuant_substStr (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    hasNoStrQuant (φ.substStr Y F) = hasNoStrQuant φ :=
  isSigmaB_substStr 0 Y F φ

/-- `hasNoStrQuant` is preserved by `renameStr`. -/
@[simp] theorem hasNoStrQuant_renameStr (Y Z : Nat) (φ : SOFormula) :
    hasNoStrQuant (φ.renameStr Y Z) = hasNoStrQuant φ :=
  isSigmaB_renameStr 0 Y Z φ

/-- A rank-1 formula that is neither strict `Σ^B_1` nor strict `Π^B_1` has no string quantifiers. -/
theorem hasNoStrQuant_of_not_strict {φ : SOFormula}
    (h : IsSigmaOrPiB 1 φ = true) (hs : isStrictSigmaB1 φ = false)
    (hp : isStrictPiB1 φ = false) : hasNoStrQuant φ = true := by
  cases hns : hasNoStrQuant φ
  · exfalso
    simp only [IsSigmaOrPiB, Bool.or_eq_true] at h
    rcases h with hsig | hpi
    · simp [isStrictSigmaB1, hsig, hns] at hs
    · simp [isStrictPiB1, hpi, hns] at hp
  · rfl

/-- Pure `Σ^B_0` input slots vanish: `inSlots (Γ.map .s0) (Δ.map .s0) = []`. -/
theorem inSlots_map_s0 (Γ Δ : List SigmaB0Form) :
    inSlots (Γ.map .s0) (Δ.map .s0) = [] := by
  have hl : ∀ xs : List SigmaB0Form, (xs.map SOFormula.s0).filterMap inLeftSlot = [] := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp [inLeftSlot, isStrictSigmaB1, hasNoStrQuant, ih]
  have hr : ∀ ys : List SigmaB0Form, (ys.map SOFormula.s0).filterMap inRightSlot = [] := by
    intro ys; induction ys with
    | nil => rfl
    | cons _ _ ih => simp [inRightSlot, isStrictPiB1, hasNoStrQuant, ih]
  simp [inSlots, hl, hr]

/-- Soundness of replicated `.unit` output lists on pure `Σ^B_0` sequents `Γ.map .s0 ⊢ Δ.map .s0`. -/
theorem existsCheckH0_replicate_s0 {Γ Δ : List SigmaB0Form} {ρ : Nat → Nat} {σ : Nat → Word}
    (h : (∀ γ ∈ Γ, satSigmaB0 ρ σ γ) → ∃ δ ∈ Δ, satSigmaB0 ρ σ δ) :
    ExistsCheckH0 ρ σ (outSlots (Γ.map .s0) (Δ.map .s0))
      (List.replicate (outSlots (Γ.map .s0) (Δ.map .s0)).length .unit) := by
  by_cases hΓ : ∀ γ ∈ Γ, satSigmaB0 ρ σ γ
  · obtain ⟨δ, hδ, hsat⟩ := h hΓ
    have hmem : (true, SOFormula.s0 δ) ∈ outSlots (Γ.map .s0) (Δ.map .s0) := by
      simp only [outSlots, List.mem_append, List.mem_filterMap]
      left
      refine ⟨.s0 δ, List.mem_map_of_mem hδ, ?_⟩
      simp [outRightSlot, isStrictPiB1, hasNoStrQuant]
    refine ⟨((true, .s0 δ), .unit), mem_zip_replicate hmem, ?_⟩
    rw [checkH0_hasNoStrQuant_iff rfl .unit ρ σ]
    exact hsat
  · simp only [not_forall] at hΓ
    obtain ⟨γ, hγ, hnot⟩ := hΓ
    have hmem : (false, SOFormula.s0 γ) ∈ outSlots (Γ.map .s0) (Δ.map .s0) := by
      simp only [outSlots, List.mem_append, List.mem_filterMap]
      right
      refine ⟨.s0 γ, List.mem_map_of_mem hγ, ?_⟩
      simp [outLeftSlot, isStrictSigmaB1, hasNoStrQuant]
    refine ⟨((false, .s0 γ), .unit), mem_zip_replicate hmem, ?_⟩
    rw [checkH0_hasNoStrQuant_iff rfl .unit ρ σ]
    exact hnot

/-- Rank-1 inversion for `.and`. -/
theorem isSigmaOrPiB_1_and_sub {φ ψ : SOFormula} (h : IsSigmaOrPiB 1 (.and φ ψ) = true) :
    IsSigmaOrPiB 1 φ = true ∧ IsSigmaOrPiB 1 ψ = true := by
  simp only [IsSigmaOrPiB, Bool.or_eq_true] at h ⊢
  rcases h with hs | hp
  · simp only [isSigmaB_succ_and, Bool.and_eq_true] at hs
    exact ⟨Or.inl hs.1, Or.inl hs.2⟩
  · simp only [isPiB_succ_and, Bool.and_eq_true] at hp
    exact ⟨Or.inr hp.1, Or.inr hp.2⟩

/-- Rank-1 inversion for `.or`. -/
theorem isSigmaOrPiB_1_or_sub {φ ψ : SOFormula} (h : IsSigmaOrPiB 1 (.or φ ψ) = true) :
    IsSigmaOrPiB 1 φ = true ∧ IsSigmaOrPiB 1 ψ = true := by
  simp only [IsSigmaOrPiB, Bool.or_eq_true] at h ⊢
  rcases h with hs | hp
  · simp only [isSigmaB_succ_or, Bool.and_eq_true] at hs
    exact ⟨Or.inl hs.1, Or.inl hs.2⟩
  · simp only [isPiB_succ_or, Bool.and_eq_true] at hp
    exact ⟨Or.inr hp.1, Or.inr hp.2⟩

/-- Rank-1 inversion for `.imp`. -/
theorem isSigmaOrPiB_1_imp_sub {φ ψ : SOFormula} (h : IsSigmaOrPiB 1 (.imp φ ψ) = true) :
    IsSigmaOrPiB 1 φ = true ∧ IsSigmaOrPiB 1 ψ = true := by
  simp only [IsSigmaOrPiB, Bool.or_eq_true] at h ⊢
  rcases h with hs | hp
  · simp only [isSigmaB_succ_imp, Bool.and_eq_true] at hs
    exact ⟨Or.inr hs.1, Or.inl hs.2⟩
  · simp only [isPiB_succ_imp, Bool.and_eq_true] at hp
    exact ⟨Or.inl hp.1, Or.inr hp.2⟩

/-- Soundness helper for `ViProof.andL` at level `0`. -/
theorem vi0_extract_sound_andL {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ ψ : SOFormula} (d : ViProof 0 L (φ :: ψ :: Γ) Δ)
    (hand : IsSigmaOrPiB 1 (.and φ ψ) = true)
    (hlen : ∀ hs, (vi0_extract d hs).length = (outSlots (φ :: ψ :: Γ) Δ).length)
    (ih : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots (φ :: ψ :: Γ) Δ) hs →
      ExistsCheckH0 ρ σ (outSlots (φ :: ψ :: Γ) Δ) (vi0_extract d hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots (.and φ ψ :: Γ) Δ) hsIn) :
    ExistsCheckH0 ρ σ (outSlots (.and φ ψ :: Γ) Δ)
      (vi0_extract (ViProof.andL φ ψ d) hsIn) := by
  dsimp only [vi0_extract]
  by_cases hs : isStrictSigmaB1 (.and φ ψ) = true
  · have hs' : IsSigmaB 1 (.and φ ψ) = true ∧ hasNoStrQuant (.and φ ψ) = false := by
      simpa [isStrictSigmaB1, Bool.and_eq_true, Bool.not_eq_true'] using hs
    have hsig : IsSigmaB 1 (.and φ ψ) = true := hs'.1
    have hns_and : hasNoStrQuant (.and φ ψ) = false := hs'.2
    have hsig_sub : IsSigmaB 1 φ = true ∧ IsSigmaB 1 ψ = true := by
      simpa [isSigmaB_succ_and] using hsig
    have hsigφ : IsSigmaB 1 φ = true := hsig_sub.1
    have hsigψ : IsSigmaB 1 ψ = true := hsig_sub.2
    simp only [inSlots_cons_left, hs, ↓reduceIte, List.singleton_append] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_cons_split hIn
    simp only [hs, ↓reduceIte, outSlots_cons_left, List.nil_append, List.append_nil]
    refine checkH0_liftHVal0Wrappers_sequent L true (.and φ ψ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
      (hsIn.headD .unit) (hsIn.drop 1) _ hns_and
      (fun t ht => slots_maxNumVar_le (Or.inr ht)) (fun t ht => slots_strCap_le (Or.inr ht))
      (fun h' => by
        set hs₁ := if isStrictSigmaB1 ψ then (elimPair0 h').2 :: hsIn.drop 1 else hsIn.drop 1
        set hs₂ := if isStrictSigmaB1 φ then (elimPair0 h').1 :: hs₁ else hs₁
        set ws := vi0_extract d hs₂
        have hwl : ws.length = (outSlots (φ :: ψ :: Γ) Δ).length := hlen hs₂
        by_cases hφ : isStrictSigmaB1 φ = true <;> by_cases hψ : isStrictSigmaB1 ψ = true <;>
          simp only [hφ, hψ, Bool.false_eq_true, ↓reduceIte]
        · rw [hwl]; simp [outSlots, hφ, hψ]
        · rw [removeAt_length _ _ (by rw [hwl]; simp [outSlots, hφ, hψ]), hwl]
          simp [outSlots, hφ, hψ]
        · rw [removeAt_length _ _ (by rw [hwl]; simp [outSlots, hφ, hψ]), hwl]
          simp [outSlots, hφ, hψ]
        · have h1 : (removeAt (Δ.filterMap outRightSlot).length ws).length =
              (Δ.filterMap outRightSlot ++ (false, ψ) :: Γ.filterMap outLeftSlot).length := by
            rw [removeAt_length _ _ (by rw [hwl]; simp [outSlots, hφ, hψ]), hwl]
            simp [outSlots, hφ, hψ, List.append_assoc]
          rw [removeAt_length _ _ (by rw [h1]; simp), h1]
          simp [outSlots])
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hc => by
        have ⟨hφ_ok, hψ_ok⟩ := checkH0_elimPair0_and_true hns_and hn1 hn2 hn3 hn4 hc
        set hs₁ := if isStrictSigmaB1 ψ then (elimPair0 h').2 :: hsIn.drop 1 else hsIn.drop 1
        have hIn₁ : AllCheckH0 ρ' σ' (inSlots (ψ :: Γ) Δ) hs₁ := by
          dsimp only [hs₁]
          by_cases hψ : isStrictSigmaB1 ψ = true
          · simp only [hψ, ↓reduceIte, inSlots_cons_left, List.singleton_append]
            exact allCheckH0_cons_mk hψ_ok hSide'
          · have hψf : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simpa [hψf, inSlots_cons_left] using hSide'
        set hs₂ := if isStrictSigmaB1 φ then (elimPair0 h').1 :: hs₁ else hs₁
        have hIn₂ : AllCheckH0 ρ' σ' (inSlots (φ :: ψ :: Γ) Δ) hs₂ := by
          dsimp only [hs₂]
          rw [inSlots_cons_left φ (ψ :: Γ) Δ]
          by_cases hφ : isStrictSigmaB1 φ = true
          · simp only [hφ, ↓reduceIte, List.singleton_append]
            exact allCheckH0_cons_mk hφ_ok hIn₁
          · have hφf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            exact hIn₁
        have hprem := ih ρ' σ' hL' hIn₂
        have hlen_ws : (vi0_extract d hs₂).length = (outSlots (φ :: ψ :: Γ) Δ).length := hlen hs₂
        have hprem₁ : ExistsCheckH0 ρ' σ' (outSlots (ψ :: Γ) Δ)
            (if isStrictSigmaB1 φ then vi0_extract d hs₂
             else removeAt (Δ.filterMap outRightSlot).length (vi0_extract d hs₂)) := by
          rw [outSlots_cons_left φ (ψ :: Γ) Δ] at hprem hlen_ws
          by_cases hφ : isStrictSigmaB1 φ = true
          · simp only [hφ, ↓reduceIte, List.append_nil] at hprem ⊢
            dsimp only [outSlots]; exact hprem
          · have hφf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hφ
            have hnsφ : hasNoStrQuant φ = true :=
              hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hsigφ])
                hφf (isStrictPiB1_false_of_isSigmaB1 hsigφ)
            have hsatφ : satSO ρ' σ' φ := (checkH0_hasNoStrQuant_iff hnsφ _ ρ' σ').mp hφ_ok
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
              List.singleton_append] at hprem hlen_ws ⊢
            rcases existsCheckH0_mid_or_removeAt hlen_ws hprem with hbad | hrest
            · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := false) hnsφ _ hsatφ hbad)
            · exact hrest
        have hlen₁ : (if isStrictSigmaB1 φ then vi0_extract d hs₂
             else removeAt (Δ.filterMap outRightSlot).length (vi0_extract d hs₂)).length =
            (outSlots (ψ :: Γ) Δ).length := by
          rw [outSlots_cons_left φ (ψ :: Γ) Δ] at hlen_ws
          by_cases hφ : isStrictSigmaB1 φ = true
          · simp only [hφ, ↓reduceIte, List.append_nil] at hlen_ws ⊢
            dsimp only [outSlots]; exact hlen_ws
          · have hφf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen_ws]; simp [outSlots, hφf]), hlen_ws]
            simp [outSlots, hφf]
        by_cases hψ : isStrictSigmaB1 ψ = true
        · rw [outSlots_cons_left ψ Γ Δ] at hprem₁
          simp only [hψ, ↓reduceIte, List.append_nil] at hprem₁ ⊢
          dsimp only [outSlots]; exact hprem₁
        · have hψf : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr hψ
          have hnsψ : hasNoStrQuant ψ = true :=
            hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hsigψ])
              hψf (isStrictPiB1_false_of_isSigmaB1 hsigψ)
          have hsatψ : satSO ρ' σ' ψ := (checkH0_hasNoStrQuant_iff hnsψ _ ρ' σ').mp hψ_ok
          simp only [hψf, Bool.false_eq_true, ↓reduceIte]
          rw [outSlots_cons_left ψ Γ Δ] at hprem₁ hlen₁
          simp only [hψf, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
            List.singleton_append] at hprem₁ hlen₁
          rcases existsCheckH0_mid_or_removeAt hlen₁ hprem₁ with hbad | hrest
          · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := false) hnsψ _ hsatψ hbad)
          · exact hrest)
      ρ σ hL hSide hchk
  · have hsf : isStrictSigmaB1 (.and φ ψ) = false := Bool.eq_false_iff.mpr hs
    have hsub : isStrictSigmaB1 φ = false ∧ isStrictSigmaB1 ψ = false := by
      cases hns : hasNoStrQuant (.and φ ψ)
      · have hpi : IsPiB 1 (.and φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hand
          rcases hand with hs1 | hp1
          · exact False.elim (Bool.false_ne_true (hsf.symm.trans (by simp [isStrictSigmaB1, hs1, hns])))
          · exact hp1
        have hpi_sub : IsPiB 1 φ = true ∧ IsPiB 1 ψ = true := by
          simpa [isPiB_succ_and] using hpi
        exact ⟨isStrictSigmaB1_false_of_isPiB1 hpi_sub.1, isStrictSigmaB1_false_of_isPiB1 hpi_sub.2⟩
      · simp only [hasNoStrQuant, Bool.and_eq_true] at hns
        exact ⟨by simp [isStrictSigmaB1, hns.1], by simp [isStrictSigmaB1, hns.2]⟩
    have hIn' : AllCheckH0 ρ σ (inSlots (φ :: ψ :: Γ) Δ) hsIn := by
      simpa [inSlots_cons_left, hsf, hsub.1, hsub.2] using hIn
    have hprem := ih ρ σ hL hIn'
    have hlen' := hlen hsIn
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_left, List.append_assoc,
      List.singleton_append]
    simp only [outSlots_cons_left, filterMap_outLeftSlot_cons, hsub.1, hsub.2, Bool.false_eq_true,
      ↓reduceIte, List.append_assoc, List.singleton_append] at hprem hlen'
    refine existsCheckH0_replaceTwoAt hlen' hprem (fun hor => ?_)
    by_cases hns : hasNoStrQuant (.and φ ψ) = true
    · simp only [hns, ↓reduceIte]
      simp only [hasNoStrQuant, Bool.and_eq_true] at hns
      rw [checkH0_hasNoStrQuant_iff hns.1 _ ρ σ, checkH0_hasNoStrQuant_iff hns.2 _ ρ σ] at hor
      rw [checkH0_hasNoStrQuant_iff (by simp [hasNoStrQuant, hns]) _ ρ σ]
      simp only [Bool.false_eq_true, ↓reduceIte, satSO] at hor ⊢
      tauto
    · have hnsf : hasNoStrQuant (.and φ ψ) = false := Bool.eq_false_iff.mpr hns
      simp only [hnsf, Bool.false_eq_true, ↓reduceIte]
      rw [checkH0.eq_def]
      simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.or_eq_true]
      exact hor

/-- Soundness helper for `ViProof.andR` at level `0`. -/
theorem vi0_extract_sound_andR {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ ψ : SOFormula} (d1 : ViProof 0 L Γ (φ :: Δ)) (d2 : ViProof 0 L Γ (ψ :: Δ))
    (hand : IsSigmaOrPiB 1 (.and φ ψ) = true)
    (hlen1 : ∀ hs, (vi0_extract d1 hs).length = (outSlots Γ (φ :: Δ)).length)
    (hlen2 : ∀ hs, (vi0_extract d2 hs).length = (outSlots Γ (ψ :: Δ)).length)
    (ih1 : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots Γ (φ :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots Γ (φ :: Δ)) (vi0_extract d1 hs))
    (ih2 : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots Γ (ψ :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots Γ (ψ :: Δ)) (vi0_extract d2 hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots Γ (.and φ ψ :: Δ)) hsIn) :
    ExistsCheckH0 ρ σ (outSlots Γ (.and φ ψ :: Δ))
      (vi0_extract (ViProof.andR φ ψ d1 d2) hsIn) := by
  dsimp only [vi0_extract]
  by_cases hp : isStrictPiB1 (.and φ ψ) = true
  · have hp' : IsPiB 1 (.and φ ψ) = true ∧ hasNoStrQuant (.and φ ψ) = false := by
      simpa [isStrictPiB1, Bool.and_eq_true, Bool.not_eq_true'] using hp
    have hpi : IsPiB 1 (.and φ ψ) = true := hp'.1
    have hns_and : hasNoStrQuant (.and φ ψ) = false := hp'.2
    have hpi_sub : IsPiB 1 φ = true ∧ IsPiB 1 ψ = true := by
      simpa [isPiB_succ_and] using hpi
    have hpiφ : IsPiB 1 φ = true := hpi_sub.1
    have hpiψ : IsPiB 1 ψ = true := hpi_sub.2
    simp only [inSlots_cons_right, hp, ↓reduceIte, List.append_assoc, List.singleton_append] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_split_mid hIn
    simp only [hp, ↓reduceIte, outSlots_cons_right, List.nil_append]
    refine checkH0_liftHVal0Wrappers_sequent L false (.and φ ψ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
      (hsIn.getD (Γ.filterMap inLeftSlot).length .unit)
      (removeAt (Γ.filterMap inLeftSlot).length hsIn) _ hns_and
      (fun t ht => slots_maxNumVar_le (Or.inr ht)) (fun t ht => slots_strCap_le (Or.inr ht))
      (fun h' => by
        set inLLen := (Γ.filterMap inLeftSlot).length
        set hsSide := removeAt inLLen hsIn
        set ws₁ :=
          let ws := vi0_extract d1 (if isStrictPiB1 φ then insertAt inLLen (elimPair0 h').1 hsSide else hsSide)
          if isStrictPiB1 φ then ws else ws.drop 1
        set ws₂ :=
          let ws := vi0_extract d2 (if isStrictPiB1 ψ then insertAt inLLen (elimPair0 h').2 hsSide else hsSide)
          if isStrictPiB1 ψ then ws else ws.drop 1
        have hw1 : ws₁.length = (outSlots Γ Δ).length := by
          dsimp only [ws₁]
          by_cases hφ : isStrictPiB1 φ = true
          · simpa [hφ, outSlots_cons_right, outSlots] using hlen1 (insertAt inLLen (elimPair0 h').1 hsSide)
          · have hφf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.length_drop, hlen1 hsSide,
              outSlots_cons_right, List.singleton_append, List.length_cons, Nat.add_sub_cancel]
        have hw2 : ws₂.length = (outSlots Γ Δ).length := by
          dsimp only [ws₂]
          by_cases hψ : isStrictPiB1 ψ = true
          · simpa [hψ, outSlots_cons_right, outSlots] using hlen2 (insertAt inLLen (elimPair0 h').2 hsSide)
          · have hψf : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simp only [hψf, Bool.false_eq_true, ↓reduceIte, List.length_drop, hlen2 hsSide,
              outSlots_cons_right, List.singleton_append, List.length_cons, Nat.add_sub_cancel]
        exact combineTwoBranches_length (outSlots Γ Δ) ws₁ ws₂ hw1 hw2)
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hc => by
        have hor := checkH0_elimPair0_and_false hns_and hn1 hn2 hn3 hn4 hc
        set inLLen := (Γ.filterMap inLeftSlot).length
        set hsSide := removeAt inLLen hsIn
        set ws₁ :=
          let ws := vi0_extract d1 (if isStrictPiB1 φ then insertAt inLLen (elimPair0 h').1 hsSide else hsSide)
          if isStrictPiB1 φ then ws else ws.drop 1
        set ws₂ :=
          let ws := vi0_extract d2 (if isStrictPiB1 ψ then insertAt inLLen (elimPair0 h').2 hsSide else hsSide)
          if isStrictPiB1 ψ then ws else ws.drop 1
        have hw1 : ws₁.length = (outSlots Γ Δ).length := by
          dsimp only [ws₁]
          by_cases hφ : isStrictPiB1 φ = true
          · simpa [hφ, outSlots_cons_right, outSlots] using hlen1 (insertAt inLLen (elimPair0 h').1 hsSide)
          · have hφf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.length_drop, hlen1 hsSide,
              outSlots_cons_right, List.singleton_append, List.length_cons, Nat.add_sub_cancel]
        have hw2 : ws₂.length = (outSlots Γ Δ).length := by
          dsimp only [ws₂]
          by_cases hψ : isStrictPiB1 ψ = true
          · simpa [hψ, outSlots_cons_right, outSlots] using hlen2 (insertAt inLLen (elimPair0 h').2 hsSide)
          · have hψf : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simp only [hψf, Bool.false_eq_true, ↓reduceIte, List.length_drop, hlen2 hsSide,
              outSlots_cons_right, List.singleton_append, List.length_cons, Nat.add_sub_cancel]
        refine combineTwoBranches_sound ρ' σ' (outSlots Γ Δ) ws₁ ws₂ hw1 hw2 ?_
        rcases hor with hφ_ok | hψ_ok
        · left
          dsimp only [ws₁]
          by_cases hφ : isStrictPiB1 φ = true
          · have hIn1 : AllCheckH0 ρ' σ' (inSlots Γ (φ :: Δ))
                (insertAt inLLen (elimPair0 h').1 hsSide) := by
              simpa [inSlots_cons_right, hφ, inSlots, inLLen, List.append_assoc, List.singleton_append] using
                allCheckH0_insertAt hSide' hφ_ok
            simp only [hφ, ↓reduceIte]
            have hp1 := ih1 ρ' σ' hL' hIn1
            simp only [outSlots_cons_right, hφ, ↓reduceIte, List.nil_append] at hp1
            exact hp1
          · have hφf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hφ
            have hnsφ : hasNoStrQuant φ = true :=
              hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hpiφ])
                (isStrictSigmaB1_false_of_isPiB1 hpiφ) hφf
            have hsatφ : ¬ satSO ρ' σ' φ := (checkH0_hasNoStrQuant_iff hnsφ _ ρ' σ').mp hφ_ok
            have hIn1 : AllCheckH0 ρ' σ' (inSlots Γ (φ :: Δ)) hsSide := by
              simpa [inSlots_cons_right, hφf, inSlots] using hSide'
            have hprem1 := ih1 ρ' σ' hL' hIn1
            have hlen1' : (vi0_extract d1 hsSide).length = ((true, φ) :: outSlots Γ Δ).length := by
              simpa [outSlots_cons_right, hφf] using hlen1 hsSide
            simp only [hφf, Bool.false_eq_true, ↓reduceIte]
            simp only [outSlots_cons_right, hφf, Bool.false_eq_true, ↓reduceIte,
              List.singleton_append] at hprem1
            rcases existsCheckH0_head_or_drop hlen1' hprem1 with hbad | hrest
            · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := true) hnsφ _ hsatφ hbad)
            · exact hrest
        · right
          dsimp only [ws₂]
          by_cases hψ : isStrictPiB1 ψ = true
          · have hIn2 : AllCheckH0 ρ' σ' (inSlots Γ (ψ :: Δ))
                (insertAt inLLen (elimPair0 h').2 hsSide) := by
              simpa [inSlots_cons_right, hψ, inSlots, inLLen, List.append_assoc, List.singleton_append] using
                allCheckH0_insertAt hSide' hψ_ok
            simp only [hψ, ↓reduceIte]
            have hp2 := ih2 ρ' σ' hL' hIn2
            simp only [outSlots_cons_right, hψ, ↓reduceIte, List.nil_append] at hp2
            exact hp2
          · have hψf : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr hψ
            have hnsψ : hasNoStrQuant ψ = true :=
              hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hpiψ])
                (isStrictSigmaB1_false_of_isPiB1 hpiψ) hψf
            have hsatψ : ¬ satSO ρ' σ' ψ := (checkH0_hasNoStrQuant_iff hnsψ _ ρ' σ').mp hψ_ok
            have hIn2 : AllCheckH0 ρ' σ' (inSlots Γ (ψ :: Δ)) hsSide := by
              simpa [inSlots_cons_right, hψf, inSlots] using hSide'
            have hprem2 := ih2 ρ' σ' hL' hIn2
            have hlen2' : (vi0_extract d2 hsSide).length = ((true, ψ) :: outSlots Γ Δ).length := by
              simpa [outSlots_cons_right, hψf] using hlen2 hsSide
            simp only [hψf, Bool.false_eq_true, ↓reduceIte]
            simp only [outSlots_cons_right, hψf, Bool.false_eq_true, ↓reduceIte,
              List.singleton_append] at hprem2
            rcases existsCheckH0_head_or_drop hlen2' hprem2 with hbad | hrest
            · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := true) hnsψ _ hsatψ hbad)
            · exact hrest)
      ρ σ hL hSide hchk
  · have hpf : isStrictPiB1 (.and φ ψ) = false := Bool.eq_false_iff.mpr hp
    have hsub : isStrictPiB1 φ = false ∧ isStrictPiB1 ψ = false := by
      cases hns : hasNoStrQuant (.and φ ψ)
      · have hsig : IsSigmaB 1 (.and φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hand
          rcases hand with hs1 | hp1
          · exact hs1
          · exact False.elim (Bool.false_ne_true (hpf.symm.trans (by simp [isStrictPiB1, hp1, hns])))
        have hsig_sub : IsSigmaB 1 φ = true ∧ IsSigmaB 1 ψ = true := by
          simpa [isSigmaB_succ_and] using hsig
        exact ⟨isStrictPiB1_false_of_isSigmaB1 hsig_sub.1, isStrictPiB1_false_of_isSigmaB1 hsig_sub.2⟩
      · simp only [hasNoStrQuant, Bool.and_eq_true] at hns
        exact ⟨by simp [isStrictPiB1, hns.1], by simp [isStrictPiB1, hns.2]⟩
    have hIn1 : AllCheckH0 ρ σ (inSlots Γ (φ :: Δ)) hsIn := by
      simpa [inSlots_cons_right, hpf, hsub.1, inSlots] using hIn
    have hIn2 : AllCheckH0 ρ σ (inSlots Γ (ψ :: Δ)) hsIn := by
      simpa [inSlots_cons_right, hpf, hsub.2, inSlots] using hIn
    have hp1 := ih1 ρ σ hL hIn1
    have hp2 := ih2 ρ σ hL hIn2
    have h1 := hlen1 hsIn
    have h2 := hlen2 hsIn
    simp only [outSlots_cons_right, hsub.1, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hp1 h1
    simp only [outSlots_cons_right, hsub.2, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hp2 h2
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_right, List.singleton_append]
    have hdrop1 : ((vi0_extract d1 hsIn).drop 1).length = (outSlots Γ Δ).length := by
      rw [List.length_drop, h1]; simp
    have hdrop2 : ((vi0_extract d2 hsIn).drop 1).length = (outSlots Γ Δ).length := by
      rw [List.length_drop, h2]; simp
    rcases existsCheckH0_head_or_drop h1 hp1 with hφ_ok | htail1
    · rcases existsCheckH0_head_or_drop h2 hp2 with hψ_ok | htail2
      · refine existsCheckH0_cons_of_head ?_
        by_cases hns : hasNoStrQuant (.and φ ψ) = true
        · simp only [hns, ↓reduceIte]
          simp only [hasNoStrQuant, Bool.and_eq_true] at hns
          rw [checkH0_hasNoStrQuant_iff hns.1 _ ρ σ] at hφ_ok
          rw [checkH0_hasNoStrQuant_iff hns.2 _ ρ σ] at hψ_ok
          rw [checkH0_hasNoStrQuant_iff (by simp [hasNoStrQuant, hns]) _ ρ σ]
          exact ⟨hφ_ok, hψ_ok⟩
        · have hnsf : hasNoStrQuant (.and φ ψ) = false := Bool.eq_false_iff.mpr hns
          simp only [hnsf, Bool.false_eq_true, ↓reduceIte]
          rw [checkH0.eq_def]
          simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.and_eq_true]
          exact ⟨hφ_ok, hψ_ok⟩
      · exact existsCheckH0_cons_of_tail (combineTwoBranches_sound ρ σ (outSlots Γ Δ)
          ((vi0_extract d1 hsIn).drop 1) ((vi0_extract d2 hsIn).drop 1) hdrop1 hdrop2 (Or.inr htail2))
    · exact existsCheckH0_cons_of_tail (combineTwoBranches_sound ρ σ (outSlots Γ Δ)
        ((vi0_extract d1 hsIn).drop 1) ((vi0_extract d2 hsIn).drop 1) hdrop1 hdrop2 (Or.inl htail1))

/-- Soundness helper for `ViProof.orL` at level `0`. -/
theorem vi0_extract_sound_orL {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ ψ : SOFormula} (d1 : ViProof 0 L (φ :: Γ) Δ) (d2 : ViProof 0 L (ψ :: Γ) Δ)
    (hor : IsSigmaOrPiB 1 (.or φ ψ) = true)
    (hlen1 : ∀ hs, (vi0_extract d1 hs).length = (outSlots (φ :: Γ) Δ).length)
    (hlen2 : ∀ hs, (vi0_extract d2 hs).length = (outSlots (ψ :: Γ) Δ).length)
    (ih1 : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots (φ :: Γ) Δ) hs →
      ExistsCheckH0 ρ σ (outSlots (φ :: Γ) Δ) (vi0_extract d1 hs))
    (ih2 : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots (ψ :: Γ) Δ) hs →
      ExistsCheckH0 ρ σ (outSlots (ψ :: Γ) Δ) (vi0_extract d2 hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots (.or φ ψ :: Γ) Δ) hsIn) :
    ExistsCheckH0 ρ σ (outSlots (.or φ ψ :: Γ) Δ)
      (vi0_extract (ViProof.orL φ ψ d1 d2) hsIn) := by
  dsimp only [vi0_extract]
  by_cases hs : isStrictSigmaB1 (.or φ ψ) = true
  · have hs' : IsSigmaB 1 (.or φ ψ) = true ∧ hasNoStrQuant (.or φ ψ) = false := by
      simpa [isStrictSigmaB1, Bool.and_eq_true, Bool.not_eq_true'] using hs
    have hsig : IsSigmaB 1 (.or φ ψ) = true := hs'.1
    have hns_or : hasNoStrQuant (.or φ ψ) = false := hs'.2
    have hsig_sub : IsSigmaB 1 φ = true ∧ IsSigmaB 1 ψ = true := by
      simpa [isSigmaB_succ_or] using hsig
    have hsigφ : IsSigmaB 1 φ = true := hsig_sub.1
    have hsigψ : IsSigmaB 1 ψ = true := hsig_sub.2
    simp only [inSlots_cons_left, hs, ↓reduceIte, List.singleton_append] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_cons_split hIn
    simp only [hs, ↓reduceIte, outSlots_cons_left, List.nil_append, List.append_nil]
    refine checkH0_liftHVal0Wrappers_sequent L true (.or φ ψ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
      (hsIn.headD .unit) (hsIn.drop 1) _ hns_or
      (fun t ht => slots_maxNumVar_le (Or.inr ht)) (fun t ht => slots_strCap_le (Or.inr ht))
      (fun h' => by
        set outΔLen := (Δ.filterMap outRightSlot).length
        set hsSide := hsIn.drop 1
        set ws₁ :=
          let ws := vi0_extract d1 (if isStrictSigmaB1 φ then (elimPair0 h').1 :: hsSide else hsSide)
          if isStrictSigmaB1 φ then ws else removeAt outΔLen ws
        set ws₂ :=
          let ws := vi0_extract d2 (if isStrictSigmaB1 ψ then (elimPair0 h').2 :: hsSide else hsSide)
          if isStrictSigmaB1 ψ then ws else removeAt outΔLen ws
        have hw1 : ws₁.length = (outSlots Γ Δ).length := by
          dsimp only [ws₁]
          by_cases hφ : isStrictSigmaB1 φ = true
          · simpa [hφ, outSlots_cons_left, outSlots] using hlen1 ((elimPair0 h').1 :: hsSide)
          · have hφf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen1 hsSide]; simp [outSlots, hφf, outΔLen]), hlen1 hsSide]
            simp [outSlots, hφf]
        have hw2 : ws₂.length = (outSlots Γ Δ).length := by
          dsimp only [ws₂]
          by_cases hψ : isStrictSigmaB1 ψ = true
          · simpa [hψ, outSlots_cons_left, outSlots] using hlen2 ((elimPair0 h').2 :: hsSide)
          · have hψf : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simp only [hψf, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen2 hsSide]; simp [outSlots, hψf, outΔLen]), hlen2 hsSide]
            simp [outSlots, hψf]
        exact combineTwoBranches_length (outSlots Γ Δ) ws₁ ws₂ hw1 hw2)
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hc => by
        have hor' := checkH0_elimPair0_or_true hns_or hn1 hn2 hn3 hn4 hc
        set outΔLen := (Δ.filterMap outRightSlot).length
        set hsSide := hsIn.drop 1
        set ws₁ :=
          let ws := vi0_extract d1 (if isStrictSigmaB1 φ then (elimPair0 h').1 :: hsSide else hsSide)
          if isStrictSigmaB1 φ then ws else removeAt outΔLen ws
        set ws₂ :=
          let ws := vi0_extract d2 (if isStrictSigmaB1 ψ then (elimPair0 h').2 :: hsSide else hsSide)
          if isStrictSigmaB1 ψ then ws else removeAt outΔLen ws
        have hw1 : ws₁.length = (outSlots Γ Δ).length := by
          dsimp only [ws₁]
          by_cases hφ : isStrictSigmaB1 φ = true
          · simpa [hφ, outSlots_cons_left, outSlots] using hlen1 ((elimPair0 h').1 :: hsSide)
          · have hφf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen1 hsSide]; simp [outSlots, hφf, outΔLen]), hlen1 hsSide]
            simp [outSlots, hφf]
        have hw2 : ws₂.length = (outSlots Γ Δ).length := by
          dsimp only [ws₂]
          by_cases hψ : isStrictSigmaB1 ψ = true
          · simpa [hψ, outSlots_cons_left, outSlots] using hlen2 ((elimPair0 h').2 :: hsSide)
          · have hψf : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simp only [hψf, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen2 hsSide]; simp [outSlots, hψf, outΔLen]), hlen2 hsSide]
            simp [outSlots, hψf]
        refine combineTwoBranches_sound ρ' σ' (outSlots Γ Δ) ws₁ ws₂ hw1 hw2 ?_
        rcases hor' with hφ_ok | hψ_ok
        · left
          dsimp only [ws₁]
          by_cases hφ : isStrictSigmaB1 φ = true
          · have hIn1 : AllCheckH0 ρ' σ' (inSlots (φ :: Γ) Δ) ((elimPair0 h').1 :: hsSide) := by
              simpa [inSlots_cons_left, hφ] using allCheckH0_cons_mk hφ_ok hSide'
            simp only [hφ, ↓reduceIte]
            have hp1 := ih1 ρ' σ' hL' hIn1
            simp only [outSlots_cons_left, hφ, ↓reduceIte, List.append_nil] at hp1
            exact hp1
          · have hφf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hφ
            have hnsφ : hasNoStrQuant φ = true :=
              hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hsigφ])
                hφf (isStrictPiB1_false_of_isSigmaB1 hsigφ)
            have hsatφ : satSO ρ' σ' φ := (checkH0_hasNoStrQuant_iff hnsφ _ ρ' σ').mp hφ_ok
            have hIn1 : AllCheckH0 ρ' σ' (inSlots (φ :: Γ) Δ) hsSide := by
              simpa [inSlots_cons_left, hφf] using hSide'
            have hprem1 := ih1 ρ' σ' hL' hIn1
            have hlen1' : (vi0_extract d1 hsSide).length =
                (Δ.filterMap outRightSlot ++ (false, φ) :: Γ.filterMap outLeftSlot).length := by
              rw [hlen1 hsSide]; simp [outSlots, hφf, List.append_assoc]
            simp only [hφf, Bool.false_eq_true, ↓reduceIte]
            simp only [outSlots_cons_left, hφf, Bool.false_eq_true, ↓reduceIte,
              List.append_assoc, List.singleton_append] at hprem1
            rcases existsCheckH0_mid_or_removeAt hlen1' hprem1 with hbad | hrest
            · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := false) hnsφ _ hsatφ hbad)
            · exact hrest
        · right
          dsimp only [ws₂]
          by_cases hψ : isStrictSigmaB1 ψ = true
          · have hIn2 : AllCheckH0 ρ' σ' (inSlots (ψ :: Γ) Δ) ((elimPair0 h').2 :: hsSide) := by
              simpa [inSlots_cons_left, hψ] using allCheckH0_cons_mk hψ_ok hSide'
            simp only [hψ, ↓reduceIte]
            have hp2 := ih2 ρ' σ' hL' hIn2
            simp only [outSlots_cons_left, hψ, ↓reduceIte, List.append_nil] at hp2
            exact hp2
          · have hψf : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr hψ
            have hnsψ : hasNoStrQuant ψ = true :=
              hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hsigψ])
                hψf (isStrictPiB1_false_of_isSigmaB1 hsigψ)
            have hsatψ : satSO ρ' σ' ψ := (checkH0_hasNoStrQuant_iff hnsψ _ ρ' σ').mp hψ_ok
            have hIn2 : AllCheckH0 ρ' σ' (inSlots (ψ :: Γ) Δ) hsSide := by
              simpa [inSlots_cons_left, hψf] using hSide'
            have hprem2 := ih2 ρ' σ' hL' hIn2
            have hlen2' : (vi0_extract d2 hsSide).length =
                (Δ.filterMap outRightSlot ++ (false, ψ) :: Γ.filterMap outLeftSlot).length := by
              rw [hlen2 hsSide]; simp [outSlots, hψf, List.append_assoc]
            simp only [hψf, Bool.false_eq_true, ↓reduceIte]
            simp only [outSlots_cons_left, hψf, Bool.false_eq_true, ↓reduceIte,
              List.append_assoc, List.singleton_append] at hprem2
            rcases existsCheckH0_mid_or_removeAt hlen2' hprem2 with hbad | hrest
            · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := false) hnsψ _ hsatψ hbad)
            · exact hrest)
      ρ σ hL hSide hchk
  · have hsf : isStrictSigmaB1 (.or φ ψ) = false := Bool.eq_false_iff.mpr hs
    have hsub : isStrictSigmaB1 φ = false ∧ isStrictSigmaB1 ψ = false := by
      cases hns : hasNoStrQuant (.or φ ψ)
      · have hpi : IsPiB 1 (.or φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hor
          rcases hor with hs1 | hp1
          · exact False.elim (Bool.false_ne_true (hsf.symm.trans (by simp [isStrictSigmaB1, hs1, hns])))
          · exact hp1
        have hpi_sub : IsPiB 1 φ = true ∧ IsPiB 1 ψ = true := by
          simpa [isPiB_succ_or] using hpi
        exact ⟨isStrictSigmaB1_false_of_isPiB1 hpi_sub.1, isStrictSigmaB1_false_of_isPiB1 hpi_sub.2⟩
      · simp only [hasNoStrQuant, Bool.and_eq_true] at hns
        exact ⟨by simp [isStrictSigmaB1, hns.1], by simp [isStrictSigmaB1, hns.2]⟩
    have hIn1 : AllCheckH0 ρ σ (inSlots (φ :: Γ) Δ) hsIn := by
      simpa [inSlots_cons_left, hsf, hsub.1] using hIn
    have hIn2 : AllCheckH0 ρ σ (inSlots (ψ :: Γ) Δ) hsIn := by
      simpa [inSlots_cons_left, hsf, hsub.2] using hIn
    have hp1 := ih1 ρ σ hL hIn1
    have hp2 := ih2 ρ σ hL hIn2
    have h1 := hlen1 hsIn
    have h2 := hlen2 hsIn
    simp only [outSlots_cons_left, hsub.1, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.singleton_append] at hp1 h1
    simp only [outSlots_cons_left, hsub.2, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.singleton_append] at hp2 h2
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_left, List.append_assoc,
      List.singleton_append]
    have hrm1 : (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d1 hsIn)).length =
        (outSlots Γ Δ).length := by
      rw [removeAt_length _ _ (by rw [h1]; simp), h1]; simp [outSlots]
    have hrm2 : (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d2 hsIn)).length =
        (outSlots Γ Δ).length := by
      rw [removeAt_length _ _ (by rw [h2]; simp), h2]; simp [outSlots]
    have hcomb_len : (combineTwoBranches (outSlots Γ Δ)
        (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d1 hsIn))
        (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d2 hsIn))).length =
        (Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot).length := by
      rw [combineTwoBranches_length _ _ _ hrm1 hrm2]; rfl
    rcases existsCheckH0_mid_or_removeAt h1 hp1 with hφ_ok | htail1
    · rcases existsCheckH0_mid_or_removeAt h2 hp2 with hψ_ok | htail2
      · refine existsCheckH0_insertAt (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
          hcomb_len (Or.inl ?_)
        by_cases hns : hasNoStrQuant (.or φ ψ) = true
        · simp only [hns, ↓reduceIte]
          simp only [hasNoStrQuant, Bool.and_eq_true] at hns
          rw [checkH0_hasNoStrQuant_iff hns.1 _ ρ σ] at hφ_ok
          rw [checkH0_hasNoStrQuant_iff hns.2 _ ρ σ] at hψ_ok
          rw [checkH0_hasNoStrQuant_iff (by simp [hasNoStrQuant, hns]) _ ρ σ]
          simp only [Bool.false_eq_true, ↓reduceIte, satSO] at hφ_ok hψ_ok ⊢
          tauto
        · have hnsf : hasNoStrQuant (.or φ ψ) = false := Bool.eq_false_iff.mpr hns
          simp only [hnsf, Bool.false_eq_true, ↓reduceIte]
          rw [checkH0.eq_def]
          simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.and_eq_true]
          exact ⟨hφ_ok, hψ_ok⟩
      · exact existsCheckH0_insertAt (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
          hcomb_len (Or.inr (combineTwoBranches_sound ρ σ (outSlots Γ Δ) _ _ hrm1 hrm2 (Or.inr htail2)))
    · exact existsCheckH0_insertAt (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
        hcomb_len (Or.inr (combineTwoBranches_sound ρ σ (outSlots Γ Δ) _ _ hrm1 hrm2 (Or.inl htail1)))

/-- Soundness helper for `ViProof.orR` at level `0`. -/
theorem vi0_extract_sound_orR {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ ψ : SOFormula} (d : ViProof 0 L Γ (φ :: ψ :: Δ))
    (hor : IsSigmaOrPiB 1 (.or φ ψ) = true)
    (hlen : ∀ hs, (vi0_extract d hs).length = (outSlots Γ (φ :: ψ :: Δ)).length)
    (ih : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots Γ (φ :: ψ :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots Γ (φ :: ψ :: Δ)) (vi0_extract d hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots Γ (.or φ ψ :: Δ)) hsIn) :
    ExistsCheckH0 ρ σ (outSlots Γ (.or φ ψ :: Δ))
      (vi0_extract (ViProof.orR φ ψ d) hsIn) := by
  dsimp only [vi0_extract]
  by_cases hp : isStrictPiB1 (.or φ ψ) = true
  · have hp' : IsPiB 1 (.or φ ψ) = true ∧ hasNoStrQuant (.or φ ψ) = false := by
      simpa [isStrictPiB1, Bool.and_eq_true, Bool.not_eq_true'] using hp
    have hpi : IsPiB 1 (.or φ ψ) = true := hp'.1
    have hns_or : hasNoStrQuant (.or φ ψ) = false := hp'.2
    have hpi_sub : IsPiB 1 φ = true ∧ IsPiB 1 ψ = true := by
      simpa [isPiB_succ_or] using hpi
    have hpiφ : IsPiB 1 φ = true := hpi_sub.1
    have hpiψ : IsPiB 1 ψ = true := hpi_sub.2
    simp only [inSlots_cons_right, hp, ↓reduceIte, List.append_assoc, List.singleton_append] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_split_mid hIn
    simp only [hp, ↓reduceIte, outSlots_cons_right, List.nil_append]
    refine checkH0_liftHVal0Wrappers_sequent L false (.or φ ψ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
      (hsIn.getD (Γ.filterMap inLeftSlot).length .unit)
      (removeAt (Γ.filterMap inLeftSlot).length hsIn) _ hns_or
      (fun t ht => slots_maxNumVar_le (Or.inr ht)) (fun t ht => slots_strCap_le (Or.inr ht))
      (fun h' => by
        set inLLen := (Γ.filterMap inLeftSlot).length
        set hsSide := removeAt inLLen hsIn
        set hs₁ := if isStrictPiB1 ψ then insertAt inLLen (elimPair0 h').2 hsSide else hsSide
        set hs₂ := if isStrictPiB1 φ then insertAt inLLen (elimPair0 h').1 hs₁ else hs₁
        set ws := vi0_extract d hs₂
        have hwl : ws.length = (outSlots Γ (φ :: ψ :: Δ)).length := hlen hs₂
        by_cases hφ : isStrictPiB1 φ = true <;> by_cases hψ : isStrictPiB1 ψ = true <;>
          simp only [hφ, hψ, Bool.false_eq_true, ↓reduceIte]
        · rw [hwl]; simp [outSlots, hφ, hψ]
        · rw [List.length_drop, hwl]; simp [outSlots, hφ, hψ]
        · rw [List.length_drop, hwl]; simp [outSlots, hφ, hψ]
        · rw [List.length_drop, List.length_drop, hwl]; simp [outSlots, hφ, hψ])
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hc => by
        have ⟨hφ_ok, hψ_ok⟩ := checkH0_elimPair0_or_false hns_or hn1 hn2 hn3 hn4 hc
        set inLLen := (Γ.filterMap inLeftSlot).length
        set hsSide := removeAt inLLen hsIn
        set hs₁ := if isStrictPiB1 ψ then insertAt inLLen (elimPair0 h').2 hsSide else hsSide
        have hIn₁ : AllCheckH0 ρ' σ' (inSlots Γ (ψ :: Δ)) hs₁ := by
          dsimp only [hs₁]
          rw [inSlots_cons_right ψ Γ Δ]
          by_cases hψ : isStrictPiB1 ψ = true
          · simp only [hψ, ↓reduceIte, List.append_assoc, List.singleton_append]
            exact allCheckH0_insertAt hSide' hψ_ok
          · have hψf : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simp only [hψf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            exact hSide'
        set hs₂ := if isStrictPiB1 φ then insertAt inLLen (elimPair0 h').1 hs₁ else hs₁
        have hIn₂ : AllCheckH0 ρ' σ' (inSlots Γ (φ :: ψ :: Δ)) hs₂ := by
          dsimp only [hs₂]
          rw [inSlots_cons_right φ Γ (ψ :: Δ)]
          by_cases hφ : isStrictPiB1 φ = true
          · simp only [hφ, ↓reduceIte, List.append_assoc, List.singleton_append]
            exact allCheckH0_insertAt (a := Γ.filterMap inLeftSlot)
              (b := (ψ :: Δ).filterMap inRightSlot) hIn₁ hφ_ok
          · have hφf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
            exact hIn₁
        have hprem := ih ρ' σ' hL' hIn₂
        have hlen_ws : (vi0_extract d hs₂).length = (outSlots Γ (φ :: ψ :: Δ)).length := hlen hs₂
        have hprem₁ : ExistsCheckH0 ρ' σ' (outSlots Γ (ψ :: Δ))
            (if isStrictPiB1 φ then vi0_extract d hs₂ else (vi0_extract d hs₂).drop 1) := by
          rw [outSlots_cons_right φ Γ (ψ :: Δ)] at hprem hlen_ws
          by_cases hφ : isStrictPiB1 φ = true
          · simp only [hφ, ↓reduceIte, List.nil_append] at hprem ⊢
            dsimp only [outSlots]; exact hprem
          · have hφf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hφ
            have hnsφ : hasNoStrQuant φ = true :=
              hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hpiφ])
                (isStrictSigmaB1_false_of_isPiB1 hpiφ) hφf
            have hsatφ : ¬ satSO ρ' σ' φ := (checkH0_hasNoStrQuant_iff hnsφ _ ρ' σ').mp hφ_ok
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hprem hlen_ws ⊢
            rcases existsCheckH0_head_or_drop hlen_ws hprem with hbad | hrest
            · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := true) hnsφ _ hsatφ hbad)
            · exact hrest
        have hlen₁ : (if isStrictPiB1 φ then vi0_extract d hs₂ else (vi0_extract d hs₂).drop 1).length =
            (outSlots Γ (ψ :: Δ)).length := by
          rw [outSlots_cons_right φ Γ (ψ :: Δ)] at hlen_ws
          by_cases hφ : isStrictPiB1 φ = true
          · simp only [hφ, ↓reduceIte, List.nil_append] at hlen_ws ⊢
            dsimp only [outSlots]; exact hlen_ws
          · have hφf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.length_drop, hlen_ws,
              List.singleton_append, List.length_cons, Nat.add_sub_cancel]
        by_cases hψ : isStrictPiB1 ψ = true
        · rw [outSlots_cons_right ψ Γ Δ] at hprem₁
          simp only [hψ, ↓reduceIte, List.nil_append] at hprem₁ ⊢
          dsimp only [outSlots]; exact hprem₁
        · have hψf : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr hψ
          have hnsψ : hasNoStrQuant ψ = true :=
            hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hpiψ])
              (isStrictSigmaB1_false_of_isPiB1 hpiψ) hψf
          have hsatψ : ¬ satSO ρ' σ' ψ := (checkH0_hasNoStrQuant_iff hnsψ _ ρ' σ').mp hψ_ok
          simp only [hψf, Bool.false_eq_true, ↓reduceIte]
          rw [outSlots_cons_right ψ Γ Δ] at hprem₁ hlen₁
          simp only [hψf, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hprem₁ hlen₁
          rcases existsCheckH0_head_or_drop hlen₁ hprem₁ with hbad | hrest
          · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := true) hnsψ _ hsatψ hbad)
          · exact hrest)
      ρ σ hL hSide hchk
  · have hpf : isStrictPiB1 (.or φ ψ) = false := Bool.eq_false_iff.mpr hp
    have hsub : isStrictPiB1 φ = false ∧ isStrictPiB1 ψ = false := by
      cases hns : hasNoStrQuant (.or φ ψ)
      · have hsig : IsSigmaB 1 (.or φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at hor
          rcases hor with hs1 | hp1
          · exact hs1
          · exact False.elim (Bool.false_ne_true (hpf.symm.trans (by simp [isStrictPiB1, hp1, hns])))
        have hsig_sub : IsSigmaB 1 φ = true ∧ IsSigmaB 1 ψ = true := by
          simpa [isSigmaB_succ_or] using hsig
        exact ⟨isStrictPiB1_false_of_isSigmaB1 hsig_sub.1, isStrictPiB1_false_of_isSigmaB1 hsig_sub.2⟩
      · simp only [hasNoStrQuant, Bool.and_eq_true] at hns
        exact ⟨by simp [isStrictPiB1, hns.1], by simp [isStrictPiB1, hns.2]⟩
    have hIn' : AllCheckH0 ρ σ (inSlots Γ (φ :: ψ :: Δ)) hsIn := by
      simpa [inSlots_cons_right, filterMap_inRightSlot_cons, hpf, hsub.1, hsub.2, inSlots] using hIn
    have hprem := ih ρ σ hL hIn'
    have hlen' := hlen hsIn
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_right, List.singleton_append]
    simp only [outSlots_cons_right, filterMap_outRightSlot_cons, hsub.1, hsub.2, Bool.false_eq_true,
      ↓reduceIte, List.singleton_append] at hprem hlen'
    refine existsCheckH0_replaceTwoAt (a := []) (b := outSlots Γ Δ) hlen' hprem (fun hor' => ?_)
    by_cases hns : hasNoStrQuant (.or φ ψ) = true
    · simp only [hns, ↓reduceIte]
      simp only [hasNoStrQuant, Bool.and_eq_true] at hns
      rw [checkH0_hasNoStrQuant_iff hns.1 _ ρ σ, checkH0_hasNoStrQuant_iff hns.2 _ ρ σ] at hor'
      rw [checkH0_hasNoStrQuant_iff (by simp [hasNoStrQuant, hns]) _ ρ σ]
      simp only [↓reduceIte, satSO] at hor' ⊢
      exact hor'
    · have hnsf : hasNoStrQuant (.or φ ψ) = false := Bool.eq_false_iff.mpr hns
      simp only [hnsf, Bool.false_eq_true, ↓reduceIte]
      rw [checkH0.eq_def]
      simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.or_eq_true]
      exact hor'

/-- Soundness helper for `ViProof.impL` at level `0`. -/
theorem vi0_extract_sound_impL {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ ψ : SOFormula} (d1 : ViProof 0 L Γ (φ :: Δ)) (d2 : ViProof 0 L (ψ :: Γ) Δ)
    (himp : IsSigmaOrPiB 1 (.imp φ ψ) = true)
    (hlen1 : ∀ hs, (vi0_extract d1 hs).length = (outSlots Γ (φ :: Δ)).length)
    (hlen2 : ∀ hs, (vi0_extract d2 hs).length = (outSlots (ψ :: Γ) Δ).length)
    (ih1 : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots Γ (φ :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots Γ (φ :: Δ)) (vi0_extract d1 hs))
    (ih2 : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots (ψ :: Γ) Δ) hs →
      ExistsCheckH0 ρ σ (outSlots (ψ :: Γ) Δ) (vi0_extract d2 hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots (.imp φ ψ :: Γ) Δ) hsIn) :
    ExistsCheckH0 ρ σ (outSlots (.imp φ ψ :: Γ) Δ)
      (vi0_extract (ViProof.impL φ ψ d1 d2) hsIn) := by
  dsimp only [vi0_extract]
  by_cases hs : isStrictSigmaB1 (.imp φ ψ) = true
  · have hs' : IsSigmaB 1 (.imp φ ψ) = true ∧ hasNoStrQuant (.imp φ ψ) = false := by
      simpa [isStrictSigmaB1, Bool.and_eq_true, Bool.not_eq_true'] using hs
    have hsig : IsSigmaB 1 (.imp φ ψ) = true := hs'.1
    have hns_imp : hasNoStrQuant (.imp φ ψ) = false := hs'.2
    have hsig_sub : IsPiB 1 φ = true ∧ IsSigmaB 1 ψ = true := by
      simpa [isSigmaB_succ_imp] using hsig
    have hpiφ : IsPiB 1 φ = true := hsig_sub.1
    have hsigψ : IsSigmaB 1 ψ = true := hsig_sub.2
    simp only [inSlots_cons_left, hs, ↓reduceIte, List.singleton_append] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_cons_split hIn
    simp only [hs, ↓reduceIte, outSlots_cons_left, List.nil_append, List.append_nil]
    refine checkH0_liftHVal0Wrappers_sequent L true (.imp φ ψ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
      (hsIn.headD .unit) (hsIn.drop 1) _ hns_imp
      (fun t ht => slots_maxNumVar_le (Or.inr ht)) (fun t ht => slots_strCap_le (Or.inr ht))
      (fun h' => by
        set hsSide := hsIn.drop 1
        set inLLen := (Γ.filterMap inLeftSlot).length
        set outΔLen := (Δ.filterMap outRightSlot).length
        set ws₁ :=
          let ws := vi0_extract d1 (if isStrictPiB1 φ then insertAt inLLen (elimPair0 h').1 hsSide else hsSide)
          if isStrictPiB1 φ then ws else ws.drop 1
        set ws₂ :=
          let ws := vi0_extract d2 (if isStrictSigmaB1 ψ then (elimPair0 h').2 :: hsSide else hsSide)
          if isStrictSigmaB1 ψ then ws else removeAt outΔLen ws
        have hw1 : ws₁.length = (outSlots Γ Δ).length := by
          dsimp only [ws₁]
          by_cases hφ : isStrictPiB1 φ = true
          · simpa [hφ, outSlots_cons_right, outSlots] using hlen1 (insertAt inLLen (elimPair0 h').1 hsSide)
          · have hφf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.length_drop, hlen1 hsSide,
              outSlots_cons_right, List.singleton_append, List.length_cons, Nat.add_sub_cancel]
        have hw2 : ws₂.length = (outSlots Γ Δ).length := by
          dsimp only [ws₂]
          by_cases hψ : isStrictSigmaB1 ψ = true
          · simpa [hψ, outSlots_cons_left, outSlots] using hlen2 ((elimPair0 h').2 :: hsSide)
          · have hψf : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simp only [hψf, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen2 hsSide]; simp [outSlots, hψf, outΔLen]), hlen2 hsSide]
            simp [outSlots, hψf]
        exact combineTwoBranches_length (outSlots Γ Δ) ws₁ ws₂ hw1 hw2)
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hc => by
        have hor := checkH0_elimPair0_imp_true hns_imp hn1 hn2 hn3 hn4 hc
        set hsSide := hsIn.drop 1
        set inLLen := (Γ.filterMap inLeftSlot).length
        set outΔLen := (Δ.filterMap outRightSlot).length
        set ws₁ :=
          let ws := vi0_extract d1 (if isStrictPiB1 φ then insertAt inLLen (elimPair0 h').1 hsSide else hsSide)
          if isStrictPiB1 φ then ws else ws.drop 1
        set ws₂ :=
          let ws := vi0_extract d2 (if isStrictSigmaB1 ψ then (elimPair0 h').2 :: hsSide else hsSide)
          if isStrictSigmaB1 ψ then ws else removeAt outΔLen ws
        have hw1 : ws₁.length = (outSlots Γ Δ).length := by
          dsimp only [ws₁]
          by_cases hφ : isStrictPiB1 φ = true
          · simpa [hφ, outSlots_cons_right, outSlots] using hlen1 (insertAt inLLen (elimPair0 h').1 hsSide)
          · have hφf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hφ
            simp only [hφf, Bool.false_eq_true, ↓reduceIte, List.length_drop, hlen1 hsSide,
              outSlots_cons_right, List.singleton_append, List.length_cons, Nat.add_sub_cancel]
        have hw2 : ws₂.length = (outSlots Γ Δ).length := by
          dsimp only [ws₂]
          by_cases hψ : isStrictSigmaB1 ψ = true
          · simpa [hψ, outSlots_cons_left, outSlots] using hlen2 ((elimPair0 h').2 :: hsSide)
          · have hψf : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simp only [hψf, Bool.false_eq_true, ↓reduceIte]
            rw [removeAt_length _ _ (by rw [hlen2 hsSide]; simp [outSlots, hψf, outΔLen]), hlen2 hsSide]
            simp [outSlots, hψf]
        refine combineTwoBranches_sound ρ' σ' (outSlots Γ Δ) ws₁ ws₂ hw1 hw2 ?_
        rcases hor with hφ_ok | hψ_ok
        · left
          dsimp only [ws₁]
          by_cases hφ : isStrictPiB1 φ = true
          · have hIn1 : AllCheckH0 ρ' σ' (inSlots Γ (φ :: Δ))
                (insertAt inLLen (elimPair0 h').1 hsSide) := by
              simpa [inSlots_cons_right, hφ, inSlots, inLLen, List.append_assoc,
                List.singleton_append] using allCheckH0_insertAt hSide' hφ_ok
            simp only [hφ, ↓reduceIte]
            have hp1 := ih1 ρ' σ' hL' hIn1
            simp only [outSlots_cons_right, hφ, ↓reduceIte, List.nil_append] at hp1
            exact hp1
          · have hφf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hφ
            have hnsφ : hasNoStrQuant φ = true :=
              hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hpiφ])
                (isStrictSigmaB1_false_of_isPiB1 hpiφ) hφf
            have hsatφ : ¬ satSO ρ' σ' φ := (checkH0_hasNoStrQuant_iff hnsφ _ ρ' σ').mp hφ_ok
            have hIn1 : AllCheckH0 ρ' σ' (inSlots Γ (φ :: Δ)) hsSide := by
              simpa [inSlots_cons_right, hφf, inSlots] using hSide'
            have hprem1 := ih1 ρ' σ' hL' hIn1
            have hlen1' : (vi0_extract d1 hsSide).length = ((true, φ) :: outSlots Γ Δ).length := by
              simpa [outSlots_cons_right, hφf] using hlen1 hsSide
            simp only [hφf, Bool.false_eq_true, ↓reduceIte]
            simp only [outSlots_cons_right, hφf, Bool.false_eq_true, ↓reduceIte,
              List.singleton_append] at hprem1
            rcases existsCheckH0_head_or_drop hlen1' hprem1 with hbad | hrest
            · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := true) hnsφ _ hsatφ hbad)
            · exact hrest
        · right
          dsimp only [ws₂]
          by_cases hψ : isStrictSigmaB1 ψ = true
          · have hIn2 : AllCheckH0 ρ' σ' (inSlots (ψ :: Γ) Δ) ((elimPair0 h').2 :: hsSide) := by
              simpa [inSlots_cons_left, hψ] using allCheckH0_cons_mk hψ_ok hSide'
            simp only [hψ, ↓reduceIte]
            have hp2 := ih2 ρ' σ' hL' hIn2
            simp only [outSlots_cons_left, hψ, ↓reduceIte, List.append_nil] at hp2
            exact hp2
          · have hψf : isStrictSigmaB1 ψ = false := Bool.eq_false_iff.mpr hψ
            have hnsψ : hasNoStrQuant ψ = true :=
              hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hsigψ])
                hψf (isStrictPiB1_false_of_isSigmaB1 hsigψ)
            have hsatψ : satSO ρ' σ' ψ := (checkH0_hasNoStrQuant_iff hnsψ _ ρ' σ').mp hψ_ok
            have hIn2 : AllCheckH0 ρ' σ' (inSlots (ψ :: Γ) Δ) hsSide := by
              simpa [inSlots_cons_left, hψf] using hSide'
            have hprem2 := ih2 ρ' σ' hL' hIn2
            have hlen2' : (vi0_extract d2 hsSide).length =
                (Δ.filterMap outRightSlot ++ (false, ψ) :: Γ.filterMap outLeftSlot).length := by
              rw [hlen2 hsSide]; simp [outSlots, hψf, List.append_assoc]
            simp only [hψf, Bool.false_eq_true, ↓reduceIte]
            simp only [outSlots_cons_left, hψf, Bool.false_eq_true, ↓reduceIte,
              List.append_assoc, List.singleton_append] at hprem2
            rcases existsCheckH0_mid_or_removeAt hlen2' hprem2 with hbad | hrest
            · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := false) hnsψ _ hsatψ hbad)
            · exact hrest)
      ρ σ hL hSide hchk
  · have hsf : isStrictSigmaB1 (.imp φ ψ) = false := Bool.eq_false_iff.mpr hs
    have hsub : isStrictPiB1 φ = false ∧ isStrictSigmaB1 ψ = false := by
      cases hns : hasNoStrQuant (.imp φ ψ)
      · have hpi : IsPiB 1 (.imp φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at himp
          rcases himp with hs1 | hp1
          · exact False.elim (Bool.false_ne_true (hsf.symm.trans (by simp [isStrictSigmaB1, hs1, hns])))
          · exact hp1
        have hpi_sub : IsSigmaB 1 φ = true ∧ IsPiB 1 ψ = true := by
          simpa [isPiB_succ_imp] using hpi
        exact ⟨isStrictPiB1_false_of_isSigmaB1 hpi_sub.1, isStrictSigmaB1_false_of_isPiB1 hpi_sub.2⟩
      · simp only [hasNoStrQuant, Bool.and_eq_true] at hns
        exact ⟨by simp [isStrictPiB1, hns.1], by simp [isStrictSigmaB1, hns.2]⟩
    have hIn1 : AllCheckH0 ρ σ (inSlots Γ (φ :: Δ)) hsIn := by
      simpa [inSlots_cons_left, inSlots_cons_right, hsf, hsub.1, inSlots] using hIn
    have hIn2 : AllCheckH0 ρ σ (inSlots (ψ :: Γ) Δ) hsIn := by
      simpa [inSlots_cons_left, hsf, hsub.2] using hIn
    have hp1 := ih1 ρ σ hL hIn1
    have hp2 := ih2 ρ σ hL hIn2
    have h1 := hlen1 hsIn
    have h2 := hlen2 hsIn
    simp only [outSlots_cons_right, hsub.1, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hp1 h1
    simp only [outSlots_cons_left, hsub.2, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.singleton_append] at hp2 h2
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_left, List.append_assoc,
      List.singleton_append]
    have hdrop1 : ((vi0_extract d1 hsIn).drop 1).length = (outSlots Γ Δ).length := by
      rw [List.length_drop, h1]; simp
    have hrm2 : (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d2 hsIn)).length =
        (outSlots Γ Δ).length := by
      rw [removeAt_length _ _ (by rw [h2]; simp), h2]; simp [outSlots]
    have hcomb_len : (combineTwoBranches (outSlots Γ Δ)
        ((vi0_extract d1 hsIn).drop 1)
        (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d2 hsIn))).length =
        (Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot).length := by
      rw [combineTwoBranches_length _ _ _ hdrop1 hrm2]; rfl
    rcases existsCheckH0_head_or_drop h1 hp1 with hφ_ok | htail1
    · rcases existsCheckH0_mid_or_removeAt h2 hp2 with hψ_ok | htail2
      · refine existsCheckH0_insertAt (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
          hcomb_len (Or.inl ?_)
        by_cases hns : hasNoStrQuant (.imp φ ψ) = true
        · simp only [hns, ↓reduceIte]
          simp only [hasNoStrQuant, Bool.and_eq_true] at hns
          rw [checkH0_hasNoStrQuant_iff hns.1 _ ρ σ] at hφ_ok
          rw [checkH0_hasNoStrQuant_iff hns.2 _ ρ σ] at hψ_ok
          rw [checkH0_hasNoStrQuant_iff (by simp [hasNoStrQuant, hns]) _ ρ σ]
          simp only [Bool.false_eq_true, ↓reduceIte, satSO] at hφ_ok hψ_ok ⊢
          exact fun himp' => hψ_ok (himp' hφ_ok)
        · have hnsf : hasNoStrQuant (.imp φ ψ) = false := Bool.eq_false_iff.mpr hns
          simp only [hnsf, Bool.false_eq_true, ↓reduceIte]
          rw [checkH0.eq_def]
          simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.and_eq_true]
          exact ⟨hφ_ok, hψ_ok⟩
      · exact existsCheckH0_insertAt (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
          hcomb_len (Or.inr (combineTwoBranches_sound ρ σ (outSlots Γ Δ) _ _ hdrop1 hrm2 (Or.inr htail2)))
    · exact existsCheckH0_insertAt (a := Δ.filterMap outRightSlot) (b := Γ.filterMap outLeftSlot)
        hcomb_len (Or.inr (combineTwoBranches_sound ρ σ (outSlots Γ Δ) _ _ hdrop1 hrm2 (Or.inl htail1)))

/-- Soundness helper for `ViProof.impR` at level `0`. -/
theorem vi0_extract_sound_impR {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ ψ : SOFormula} (d : ViProof 0 L (φ :: Γ) (ψ :: Δ))
    (himp : IsSigmaOrPiB 1 (.imp φ ψ) = true)
    (hlen : ∀ hs, (vi0_extract d hs).length = (outSlots (φ :: Γ) (ψ :: Δ)).length)
    (ih : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots (φ :: Γ) (ψ :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots (φ :: Γ) (ψ :: Δ)) (vi0_extract d hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots Γ (.imp φ ψ :: Δ)) hsIn) :
    ExistsCheckH0 ρ σ (outSlots Γ (.imp φ ψ :: Δ))
      (vi0_extract (ViProof.impR φ ψ d) hsIn) := by
  dsimp only [vi0_extract]
  by_cases hp : isStrictPiB1 (.imp φ ψ) = true
  · have hp' : IsPiB 1 (.imp φ ψ) = true ∧ hasNoStrQuant (.imp φ ψ) = false := by
      simpa [isStrictPiB1, Bool.and_eq_true, Bool.not_eq_true'] using hp
    have hpi : IsPiB 1 (.imp φ ψ) = true := hp'.1
    have hns_imp : hasNoStrQuant (.imp φ ψ) = false := hp'.2
    have hpi_sub : IsSigmaB 1 φ = true ∧ IsPiB 1 ψ = true := by
      simpa [isPiB_succ_imp] using hpi
    have hsigφ : IsSigmaB 1 φ = true := hpi_sub.1
    have hpiψ : IsPiB 1 ψ = true := hpi_sub.2
    simp only [inSlots_cons_right, hp, ↓reduceIte, List.append_assoc, List.singleton_append] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_split_mid hIn
    simp only [hp, ↓reduceIte, outSlots_cons_right, List.nil_append]
    refine checkH0_liftHVal0Wrappers_sequent L false (.imp φ ψ) Γ Δ (inSlots Γ Δ) (outSlots Γ Δ)
      (hsIn.getD (Γ.filterMap inLeftSlot).length .unit)
      (removeAt (Γ.filterMap inLeftSlot).length hsIn) _ hns_imp
      (fun t ht => slots_maxNumVar_le (Or.inr ht)) (fun t ht => slots_strCap_le (Or.inr ht))
      (fun h' => by
        set outΔLen := (Δ.filterMap outRightSlot).length
        set hsSide := removeAt (Γ.filterMap inLeftSlot).length hsIn
        set hs₁ := if isStrictSigmaB1 φ then (elimPair0 h').1 :: hsSide else hsSide
        set inPremL := ((φ :: Γ).filterMap inLeftSlot).length
        set hs₂ := if isStrictPiB1 ψ then insertAt inPremL (elimPair0 h').2 hs₁ else hs₁
        set ws := vi0_extract d hs₂
        have hwl : ws.length = (outSlots (φ :: Γ) (ψ :: Δ)).length := hlen hs₂
        by_cases hψ : isStrictPiB1 ψ = true <;> by_cases hφ : isStrictSigmaB1 φ = true <;>
          simp only [hψ, hφ, Bool.false_eq_true, ↓reduceIte]
        · rw [hwl]; simp [outSlots, hφ, hψ]
        · rw [removeAt_length _ _ (by rw [hwl]; simp [outSlots, hφ, hψ, outΔLen]), hwl]
          simp [outSlots, hφ, hψ]
        · rw [List.length_drop, hwl]; simp [outSlots, hφ, hψ]
        · have h1 : (ws.drop 1).length =
              (Δ.filterMap outRightSlot ++ (false, φ) :: Γ.filterMap outLeftSlot).length := by
            rw [List.length_drop, hwl]; simp [outSlots, hφ, hψ, List.append_assoc]
          rw [removeAt_length _ _ (by rw [h1]; simp [outΔLen]), h1]
          simp [outSlots])
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hc => by
        have ⟨hφ_ok, hψ_ok⟩ := checkH0_elimPair0_imp_false hns_imp hn1 hn2 hn3 hn4 hc
        set outΔLen := (Δ.filterMap outRightSlot).length
        set hsSide := removeAt (Γ.filterMap inLeftSlot).length hsIn
        set hs₁ := if isStrictSigmaB1 φ then (elimPair0 h').1 :: hsSide else hsSide
        have hIn₁ : AllCheckH0 ρ' σ' ((φ :: Γ).filterMap inLeftSlot ++ Δ.filterMap inRightSlot) hs₁ := by
          dsimp only [hs₁]
          by_cases hφ : isStrictSigmaB1 φ = true
          · simp only [hφ, ↓reduceIte, filterMap_inLeftSlot_cons, List.singleton_append,
              List.cons_append]
            exact allCheckH0_cons_mk hφ_ok hSide'
          · have hφf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hφ
            simpa [hφf, filterMap_inLeftSlot_cons, List.nil_append, inSlots] using hSide'
        set inPremL := ((φ :: Γ).filterMap inLeftSlot).length
        set hs₂ := if isStrictPiB1 ψ then insertAt inPremL (elimPair0 h').2 hs₁ else hs₁
        have hIn₂ : AllCheckH0 ρ' σ' (inSlots (φ :: Γ) (ψ :: Δ)) hs₂ := by
          dsimp only [hs₂]
          by_cases hψ : isStrictPiB1 ψ = true
          · simpa [hψ, inSlots_cons_right, inPremL, List.append_assoc, List.singleton_append] using
              allCheckH0_insertAt (a := (φ :: Γ).filterMap inLeftSlot)
                (b := Δ.filterMap inRightSlot) hIn₁ hψ_ok
          · have hψf : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simpa [hψf, inSlots_cons_right, List.append_nil, inSlots] using hIn₁
        have hprem := ih ρ' σ' hL' hIn₂
        have hlen_ws : (vi0_extract d hs₂).length = (outSlots (φ :: Γ) (ψ :: Δ)).length := hlen hs₂
        have hprem₁ : ExistsCheckH0 ρ' σ' (outSlots (φ :: Γ) Δ)
            (if isStrictPiB1 ψ then vi0_extract d hs₂ else (vi0_extract d hs₂).drop 1) := by
          by_cases hψ : isStrictPiB1 ψ = true
          · simp only [hψ, ↓reduceIte]
            simp only [outSlots_cons_right, hψ, ↓reduceIte, List.nil_append] at hprem
            exact hprem
          · have hψf : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr hψ
            have hnsψ : hasNoStrQuant ψ = true :=
              hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hpiψ])
                (isStrictSigmaB1_false_of_isPiB1 hpiψ) hψf
            have hsatψ : ¬ satSO ρ' σ' ψ := (checkH0_hasNoStrQuant_iff hnsψ _ ρ' σ').mp hψ_ok
            simp only [hψf, Bool.false_eq_true, ↓reduceIte]
            simp only [outSlots_cons_right, hψf, Bool.false_eq_true, ↓reduceIte,
              List.singleton_append] at hprem hlen_ws
            rcases existsCheckH0_head_or_drop hlen_ws hprem with hbad | hrest
            · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := true) hnsψ _ hsatψ hbad)
            · exact hrest
        have hlen₁ : (if isStrictPiB1 ψ then vi0_extract d hs₂ else (vi0_extract d hs₂).drop 1).length =
            (outSlots (φ :: Γ) Δ).length := by
          by_cases hψ : isStrictPiB1 ψ = true
          · simp only [hψ, ↓reduceIte, outSlots_cons_right, List.nil_append] at hlen_ws ⊢
            exact hlen_ws
          · have hψf : isStrictPiB1 ψ = false := Bool.eq_false_iff.mpr hψ
            simp only [hψf, Bool.false_eq_true, ↓reduceIte, List.length_drop, hlen_ws,
              outSlots_cons_right, List.singleton_append, List.length_cons, Nat.add_sub_cancel]
        by_cases hφ : isStrictSigmaB1 φ = true
        · simp only [hφ, ↓reduceIte]
          simp only [outSlots_cons_left, hφ, ↓reduceIte, List.append_nil] at hprem₁
          exact hprem₁
        · have hφf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hφ
          have hnsφ : hasNoStrQuant φ = true :=
            hasNoStrQuant_of_not_strict (by simp [IsSigmaOrPiB, hsigφ])
              hφf (isStrictPiB1_false_of_isSigmaB1 hsigφ)
          have hsatφ : satSO ρ' σ' φ := (checkH0_hasNoStrQuant_iff hnsφ _ ρ' σ').mp hφ_ok
          simp only [hφf, Bool.false_eq_true, ↓reduceIte]
          simp only [outSlots_cons_left, hφf, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
            List.singleton_append] at hprem₁ hlen₁
          rcases existsCheckH0_mid_or_removeAt hlen₁ hprem₁ with hbad | hrest
          · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := false) hnsφ _ hsatφ hbad)
          · exact hrest)
      ρ σ hL hSide hchk
  · have hpf : isStrictPiB1 (.imp φ ψ) = false := Bool.eq_false_iff.mpr hp
    have hsub : isStrictSigmaB1 φ = false ∧ isStrictPiB1 ψ = false := by
      cases hns : hasNoStrQuant (.imp φ ψ)
      · have hsig : IsSigmaB 1 (.imp φ ψ) = true := by
          simp only [IsSigmaOrPiB, Bool.or_eq_true] at himp
          rcases himp with hs1 | hp1
          · exact hs1
          · exact False.elim (Bool.false_ne_true (hpf.symm.trans (by simp [isStrictPiB1, hp1, hns])))
        have hsig_sub : IsPiB 1 φ = true ∧ IsSigmaB 1 ψ = true := by
          simpa [isSigmaB_succ_imp] using hsig
        exact ⟨isStrictSigmaB1_false_of_isPiB1 hsig_sub.1, isStrictPiB1_false_of_isSigmaB1 hsig_sub.2⟩
      · simp only [hasNoStrQuant, Bool.and_eq_true] at hns
        exact ⟨by simp [isStrictSigmaB1, hns.1], by simp [isStrictPiB1, hns.2]⟩
    have hIn' : AllCheckH0 ρ σ (inSlots (φ :: Γ) (ψ :: Δ)) hsIn := by
      simpa [inSlots_cons_right, filterMap_inLeftSlot_cons, hpf, hsub.1, hsub.2, List.nil_append, inSlots] using hIn
    have hprem := ih ρ σ hL hIn'
    have hlen' := hlen hsIn
    simp only [outSlots_cons_right, outSlots_cons_left, hsub.1, hsub.2, Bool.false_eq_true,
      ↓reduceIte, List.singleton_append, List.append_assoc] at hprem hlen'
    have hlen_drop : ((vi0_extract d hsIn).drop 1).length =
        (Δ.filterMap outRightSlot ++ (false, φ) :: Γ.filterMap outLeftSlot).length := by
      rw [List.length_drop, hlen']; simp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_right, List.singleton_append]
    rcases existsCheckH0_head_or_drop hlen' hprem with hψ_ok | hdrop
    · refine existsCheckH0_cons_of_head ?_
      have hw0 : (vi0_extract d hsIn).getD 0 .unit = (vi0_extract d hsIn).headD .unit := by
        cases vi0_extract d hsIn <;> rfl
      rw [hw0]
      by_cases hns : hasNoStrQuant (.imp φ ψ) = true
      · simp only [hns, ↓reduceIte]
        simp only [hasNoStrQuant, Bool.and_eq_true] at hns
        rw [checkH0_hasNoStrQuant_iff hns.2 _ ρ σ] at hψ_ok
        rw [checkH0_hasNoStrQuant_iff (by simp [hasNoStrQuant, hns]) _ ρ σ]
        exact fun _ => hψ_ok
      · have hnsf : hasNoStrQuant (.imp φ ψ) = false := Bool.eq_false_iff.mpr hns
        simp only [hnsf, Bool.false_eq_true, ↓reduceIte]
        rw [checkH0.eq_def]
        simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.or_eq_true]
        exact Or.inr hψ_ok
    · rcases existsCheckH0_mid_or_removeAt hlen_drop hdrop with hφ_ok | hrest
      · refine existsCheckH0_cons_of_head ?_
        have hget : ((vi0_extract d hsIn).drop 1).getD (Δ.filterMap outRightSlot).length .unit =
            (vi0_extract d hsIn).getD (1 + (Δ.filterMap outRightSlot).length) .unit := by
          cases hws : vi0_extract d hsIn with
          | nil => rw [hws] at hlen'; simp at hlen'
          | cons a as => simp [Nat.add_comm]
        rw [hget] at hφ_ok
        by_cases hns : hasNoStrQuant (.imp φ ψ) = true
        · simp only [hns, ↓reduceIte]
          simp only [hasNoStrQuant, Bool.and_eq_true] at hns
          rw [checkH0_hasNoStrQuant_iff hns.1 _ ρ σ] at hφ_ok
          rw [checkH0_hasNoStrQuant_iff (by simp [hasNoStrQuant, hns]) _ ρ σ]
          exact fun hsatφ => False.elim (hφ_ok hsatφ)
        · have hnsf : hasNoStrQuant (.imp φ ψ) = false := Bool.eq_false_iff.mpr hns
          simp only [hnsf, Bool.false_eq_true, ↓reduceIte]
          rw [checkH0.eq_def]
          simp only [hnsf, Bool.false_eq_true, ↓reduceIte, evalSymBool0, Bool.or_eq_true]
          exact Or.inl hφ_ok
      · exact existsCheckH0_cons_of_tail hrest

/-- Soundness helper for `ViProof.bAllL` at level `0`. -/
theorem vi0_extract_sound_bAllL {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {x : Nat} {b s : NumTerm} {φ : SOFormula} (d : ViProof 0 L (φ.substNum x s :: Γ) Δ)
    (_hbAll : IsSigmaOrPiB 1 (.bAll x b φ) = true)
    (hlen : ∀ hs, (vi0_extract d hs).length = (outSlots (φ.substNum x s :: Γ) Δ).length)
    (ih : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots (φ.substNum x s :: Γ) Δ) hs →
      ExistsCheckH0 ρ σ (outSlots (φ.substNum x s :: Γ) Δ) (vi0_extract d hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots (.s0 (.lt s b) :: .bAll x b φ :: Γ) Δ) hsIn) :
    ExistsCheckH0 ρ σ (outSlots (.s0 (.lt s b) :: .bAll x b φ :: Γ) Δ)
      (vi0_extract (ViProof.bAllL x b s φ d) hsIn) := by
  have hltf : isStrictSigmaB1 (.s0 (.lt s b)) = false := rfl
  dsimp only [vi0_extract]
  by_cases hs : isStrictSigmaB1 (.bAll x b φ) = true
  · have hns : hasNoStrQuant (.bAll x b φ) = false := by
      simp only [isStrictSigmaB1, Bool.and_eq_true, Bool.not_eq_true'] at hs
      exact hs.2
    have hs' : isStrictSigmaB1 (φ.substNum x s) = true := by
      simpa [isStrictSigmaB1, hasNoStrQuant, hasNoStrQuant_substNum] using hs
    simp only [inSlots_cons_left, hltf, Bool.false_eq_true, ↓reduceIte, List.nil_append, hs,
      List.singleton_append] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_cons_split hIn
    simp only [hs, ↓reduceIte, outSlots_cons_left, filterMap_outLeftSlot_cons, hltf,
      Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc, List.singleton_append]
    refine checkH0_liftHVal0Wrappers_sequent L true (.bAll x b φ) (.s0 (.lt s b) :: Γ) Δ (inSlots Γ Δ)
      (Δ.filterMap outRightSlot ++ (false, .s0 (.lt s b)) :: Γ.filterMap outLeftSlot)
      (hsIn.headD .unit) (hsIn.drop 1)
      (fun h₀ => insertAt (Δ.filterMap outRightSlot).length .unit
        (vi0_extract d (elimLamBAllSubst x s φ h₀ :: hsIn.drop 1)))
      hns
      (fun t ht => by
        simp only [List.mem_append, List.mem_cons] at ht
        rcases ht with hm | rfl | hm
        · exact Nat.le_trans (slots_maxNumVar_le (Or.inr (by simp [outSlots, hm])))
            (max_le_max_right _ (Nat.le_max_right _ _))
        · exact Nat.le_trans (maxNumVar_le_maxListNum
            (φ := .s0 (.lt s b)) (Γ := .s0 (.lt s b) :: Γ) List.mem_cons_self)
            (Nat.le_max_left _ _)
        · exact Nat.le_trans (slots_maxNumVar_le (Or.inr (by simp [outSlots, hm])))
            (max_le_max_right _ (Nat.le_max_right _ _)))
      (fun t ht => by
        simp only [List.mem_append, List.mem_cons] at ht
        rcases ht with hm | rfl | hm
        · exact Nat.le_trans (slots_strCap_le (Or.inr (by simp [outSlots, hm])))
            (max_le_max_right _ (Nat.le_max_right _ _))
        · exact Nat.le_trans (strCap_le_maxListStrCap
            (φ := .s0 (.lt s b)) (Γ := .s0 (.lt s b) :: Γ) List.mem_cons_self)
            (Nat.le_max_left _ _)
        · exact Nat.le_trans (slots_strCap_le (Or.inr (by simp [outSlots, hm])))
            (max_le_max_right _ (Nat.le_max_right _ _)))
      (fun h' => by
        rw [insertAt_length _ _ _ (by rw [hlen]; simp [outSlots, hs']), hlen]
        simp [outSlots, hs']
        omega)
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hc => by
        by_cases hlt : s.eval ρ' σ' < b.eval ρ' σ'
        · have hel := checkH0_elimLamBAllSubst true x b s φ h' ρ' σ' hns hn1 hn2 hn3 hn4 hlt hc
          have hIn' : AllCheckH0 ρ' σ' (inSlots (φ.substNum x s :: Γ) Δ)
              (elimLamBAllSubst x s φ h' :: hsIn.drop 1) := by
            simpa [inSlots_cons_left, hs'] using allCheckH0_cons_mk hel hSide'
          have hprem := ih ρ' σ' hL' hIn'
          have hlen' : (vi0_extract d (elimLamBAllSubst x s φ h' :: hsIn.drop 1)).length =
              (Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot).length := by
            rw [hlen]; simp [outSlots, hs']
          simp only [outSlots_cons_left, hs', ↓reduceIte, List.append_nil] at hprem
          exact existsCheckH0_insertAt hlen' (Or.inr hprem)
        · have hlen' : (vi0_extract d (elimLamBAllSubst x s φ h' :: hsIn.drop 1)).length =
              (Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot).length := by
            rw [hlen]; simp [outSlots, hs']
          refine existsCheckH0_insertAt hlen' (Or.inl ?_)
          rw [checkH0_hasNoStrQuant_iff rfl .unit ρ' σ']
          simpa [satSO, satSigmaB0] using hlt)
      ρ σ hL hSide hchk
  · have hsf : isStrictSigmaB1 (.bAll x b φ) = false := Bool.eq_false_iff.mpr hs
    have hsf' : isStrictSigmaB1 (φ.substNum x s) = false := by
      simpa [isStrictSigmaB1, hasNoStrQuant, hasNoStrQuant_substNum] using hsf
    have hIn' : AllCheckH0 ρ σ (inSlots (φ.substNum x s :: Γ) Δ) hsIn := by
      simpa [inSlots_cons_left, hltf, hsf, hsf'] using hIn
    have hprem := ih ρ σ hL hIn'
    have hlen' := hlen hsIn
    simp only [outSlots_cons_left, hsf', Bool.false_eq_true, ↓reduceIte, List.append_assoc,
      List.singleton_append] at hprem hlen'
    have hlen_rep : (replaceAt (Δ.filterMap outRightSlot).length
        (if hasNoStrQuant φ then HVal0.unit
         else wrapNumSubstTerm x s φ ((vi0_extract d hsIn).getD (Δ.filterMap outRightSlot).length .unit))
        (vi0_extract d hsIn)).length =
        (Δ.filterMap outRightSlot ++ (false, .bAll x b φ) :: Γ.filterMap outLeftSlot).length := by
      rw [replaceAt_length _ _ _ (by rw [hlen']; simp), hlen']
      simp
    simp only [hsf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_left,
      filterMap_outLeftSlot_cons, hltf, List.append_assoc, List.singleton_append]
    by_cases hlt : s.eval ρ σ < b.eval ρ σ
    · refine existsCheckH0_insertAt (a := Δ.filterMap outRightSlot)
        (b := (false, .bAll x b φ) :: Γ.filterMap outLeftSlot) hlen_rep (Or.inr ?_)
      refine existsCheckH0_replaceAt hlen' hprem (fun hchk => ?_)
      by_cases hnsφ : hasNoStrQuant φ = true
      · simp only [hnsφ, ↓reduceIte]
        rw [checkH0_hasNoStrQuant_iff (by simpa [hasNoStrQuant_substNum] using hnsφ) _ ρ σ] at hchk
        rw [checkH0_hasNoStrQuant_iff (by simpa [hasNoStrQuant] using hnsφ) _ ρ σ]
        simp only [Bool.false_eq_true, ↓reduceIte, satSO, satSO_substNum] at hchk ⊢
        exact fun hall => hchk (hall (s.eval ρ σ) hlt)
      · have hnsfφ : hasNoStrQuant φ = false := Bool.eq_false_iff.mpr hnsφ
        simp only [hnsfφ, Bool.false_eq_true, ↓reduceIte]
        exact checkH0_wrapNumSubstTerm false x b s φ _ ρ σ hnsfφ hlt hchk
    · refine existsCheckH0_insertAt (a := Δ.filterMap outRightSlot)
        (b := (false, .bAll x b φ) :: Γ.filterMap outLeftSlot) hlen_rep (Or.inl ?_)
      rw [checkH0_hasNoStrQuant_iff rfl .unit ρ σ]
      simpa [satSO, satSigmaB0] using hlt

/-- Soundness helper for `ViProof.bExR` at level `0`. -/
theorem vi0_extract_sound_bExR {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {x : Nat} {b s : NumTerm} {φ : SOFormula} (d : ViProof 0 L Γ (φ.substNum x s :: Δ))
    (_hbEx : IsSigmaOrPiB 1 (.bEx x b φ) = true)
    (hlen : ∀ hs, (vi0_extract d hs).length = (outSlots Γ (φ.substNum x s :: Δ)).length)
    (ih : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots Γ (φ.substNum x s :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots Γ (φ.substNum x s :: Δ)) (vi0_extract d hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots (.s0 (.lt s b) :: Γ) (.bEx x b φ :: Δ)) hsIn) :
    ExistsCheckH0 ρ σ (outSlots (.s0 (.lt s b) :: Γ) (.bEx x b φ :: Δ))
      (vi0_extract (ViProof.bExR x b s φ d) hsIn) := by
  have hltf : isStrictSigmaB1 (.s0 (.lt s b)) = false := rfl
  dsimp only [vi0_extract]
  by_cases hp : isStrictPiB1 (.bEx x b φ) = true
  · have hns : hasNoStrQuant (.bEx x b φ) = false := by
      simp only [isStrictPiB1, Bool.and_eq_true, Bool.not_eq_true'] at hp
      exact hp.2
    have hp' : isStrictPiB1 (φ.substNum x s) = true := by
      simpa [isStrictPiB1, hasNoStrQuant, hasNoStrQuant_substNum] using hp
    simp only [inSlots_cons_left, hltf, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      inSlots_cons_right, hp, List.append_assoc, List.singleton_append] at hIn
    obtain ⟨hchk, hSide⟩ := allCheckH0_split_mid hIn
    simp only [hp, ↓reduceIte, outSlots_cons_right, outSlots_cons_left, hltf, Bool.false_eq_true,
      List.nil_append, List.append_assoc, List.singleton_append]
    refine checkH0_liftHVal0Wrappers_sequent L false (.bEx x b φ) (.s0 (.lt s b) :: Γ) Δ (inSlots Γ Δ)
      (Δ.filterMap outRightSlot ++ (false, .s0 (.lt s b)) :: Γ.filterMap outLeftSlot)
      (hsIn.getD (Γ.filterMap inLeftSlot).length .unit)
      (removeAt (Γ.filterMap inLeftSlot).length hsIn) _ hns
      (fun t ht => by
        simp only [List.mem_append, List.mem_cons] at ht
        rcases ht with hm | rfl | hm
        · exact Nat.le_trans (slots_maxNumVar_le (Or.inr (by simp [outSlots, hm])))
            (max_le_max_right _ (Nat.le_max_right _ _))
        · exact Nat.le_trans (maxNumVar_le_maxListNum
            (φ := .s0 (.lt s b)) (Γ := .s0 (.lt s b) :: Γ) List.mem_cons_self)
            (Nat.le_max_left _ _)
        · exact Nat.le_trans (slots_maxNumVar_le (Or.inr (by simp [outSlots, hm])))
            (max_le_max_right _ (Nat.le_max_right _ _)))
      (fun t ht => by
        simp only [List.mem_append, List.mem_cons] at ht
        rcases ht with hm | rfl | hm
        · exact Nat.le_trans (slots_strCap_le (Or.inr (by simp [outSlots, hm])))
            (max_le_max_right _ (Nat.le_max_right _ _))
        · exact Nat.le_trans (strCap_le_maxListStrCap
            (φ := .s0 (.lt s b)) (Γ := .s0 (.lt s b) :: Γ) List.mem_cons_self)
            (Nat.le_max_left _ _)
        · exact Nat.le_trans (slots_strCap_le (Or.inr (by simp [outSlots, hm])))
            (max_le_max_right _ (Nat.le_max_right _ _)))
      (fun h' => by
        rw [insertAt_length _ _ _ (by rw [hlen]; simp [outSlots, hp']), hlen]
        simp [outSlots, hp']; omega)
      (fun ρ' σ' h' hL' hSide' hn1 hn2 hn3 hn4 hc => by
        by_cases hlt : s.eval ρ' σ' < b.eval ρ' σ'
        · have hel := checkH0_elimLamBAllSubst false x b s φ h' ρ' σ' hns hn1 hn2 hn3 hn4 hlt hc
          have hIn' : AllCheckH0 ρ' σ' (inSlots Γ (φ.substNum x s :: Δ))
              (insertAt (Γ.filterMap inLeftSlot).length (elimLamBAllSubst x s φ h')
                (removeAt (Γ.filterMap inLeftSlot).length hsIn)) := by
            simpa [inSlots_cons_right, hp', inSlots, List.append_assoc,
              List.singleton_append] using allCheckH0_insertAt hSide' hel
          have hprem := ih ρ' σ' hL' hIn'
          have hlen' : (vi0_extract d (insertAt (Γ.filterMap inLeftSlot).length
              (elimLamBAllSubst x s φ h') (removeAt (Γ.filterMap inLeftSlot).length hsIn))).length =
              (Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot).length := by
            rw [hlen]; simp [outSlots, hp']
          simp only [outSlots_cons_right, hp', ↓reduceIte, List.nil_append] at hprem
          exact existsCheckH0_insertAt hlen' (Or.inr hprem)
        · have hlen' : (vi0_extract d (insertAt (Γ.filterMap inLeftSlot).length
              (elimLamBAllSubst x s φ h') (removeAt (Γ.filterMap inLeftSlot).length hsIn))).length =
              (Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot).length := by
            rw [hlen]; simp [outSlots, hp']
          refine existsCheckH0_insertAt hlen' (Or.inl ?_)
          rw [checkH0_hasNoStrQuant_iff rfl .unit ρ' σ']
          simpa [satSO, satSigmaB0] using hlt)
      ρ σ hL hSide hchk
  · have hpf : isStrictPiB1 (.bEx x b φ) = false := Bool.eq_false_iff.mpr hp
    have hpf' : isStrictPiB1 (φ.substNum x s) = false := by
      simpa [isStrictPiB1, hasNoStrQuant, hasNoStrQuant_substNum] using hpf
    have hIn' : AllCheckH0 ρ σ (inSlots Γ (φ.substNum x s :: Δ)) hsIn := by
      simpa [inSlots_cons_left, hltf, inSlots_cons_right, hpf, hpf', inSlots] using hIn
    have hprem := ih ρ σ hL hIn'
    have hlen' := hlen hsIn
    simp only [outSlots_cons_right, hpf', Bool.false_eq_true, ↓reduceIte, List.singleton_append]
      at hprem hlen'
    have hcons_len :
        ((if hasNoStrQuant φ then HVal0.unit else wrapNumSubstTerm x s φ ((vi0_extract d hsIn).headD .unit)) ::
          (vi0_extract d hsIn).drop 1).length =
        ((true, .bEx x b φ) :: Δ.filterMap outRightSlot ++ Γ.filterMap outLeftSlot).length := by
      simp only [List.length_cons, List.length_drop, hlen', outSlots]
      simp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, outSlots_cons_right, outSlots_cons_left, hltf,
      List.append_assoc, List.singleton_append]
    rw [show (1 + (Δ.filterMap outRightSlot).length) =
        ((true, .bEx x b φ) :: Δ.filterMap outRightSlot).length by simp [Nat.add_comm]]
    rw [show ((true, .bEx x b φ) ::
          (Δ.filterMap outRightSlot ++ (false, .s0 (.lt s b)) :: Γ.filterMap outLeftSlot)) =
        ((true, .bEx x b φ) :: Δ.filterMap outRightSlot) ++
          (false, .s0 (.lt s b)) :: Γ.filterMap outLeftSlot by simp [List.append_assoc]]
    by_cases hlt : s.eval ρ σ < b.eval ρ σ
    · refine existsCheckH0_insertAt (a := (true, .bEx x b φ) :: Δ.filterMap outRightSlot)
        (b := Γ.filterMap outLeftSlot) (by simpa [List.append_assoc] using hcons_len) (Or.inr ?_)
      rw [List.cons_append]
      rcases existsCheckH0_head_or_drop hlen' hprem with hhead | htail
      · refine existsCheckH0_cons_of_head ?_
        by_cases hnsφ : hasNoStrQuant φ = true
        · simp only [hnsφ, ↓reduceIte]
          rw [checkH0_hasNoStrQuant_iff (by simpa [hasNoStrQuant_substNum] using hnsφ) _ ρ σ] at hhead
          rw [checkH0_hasNoStrQuant_iff (by simpa [hasNoStrQuant] using hnsφ) _ ρ σ]
          simp only [↓reduceIte, satSO, satSO_substNum] at hhead ⊢
          exact ⟨s.eval ρ σ, hlt, hhead⟩
        · have hnsfφ : hasNoStrQuant φ = false := Bool.eq_false_iff.mpr hnsφ
          simp only [hnsfφ, Bool.false_eq_true, ↓reduceIte]
          exact checkH0_wrapNumSubstTerm true x b s φ _ ρ σ hnsfφ hlt hhead
      · exact existsCheckH0_cons_of_tail htail
    · refine existsCheckH0_insertAt (a := (true, .bEx x b φ) :: Δ.filterMap outRightSlot)
        (b := Γ.filterMap outLeftSlot) (by simpa [List.append_assoc] using hcons_len) (Or.inl ?_)
      rw [checkH0_hasNoStrQuant_iff rfl .unit ρ σ]
      simpa [satSO, satSigmaB0] using hlt

/-- Soundness helper for `ViProof.cut` at level `0`. -/
theorem vi0_extract_sound_cut {L : List (Nat × NumTerm)} {Γ Δ : List SOFormula}
    {φ : SOFormula} (hcut : IsSigmaOrPiB 1 φ = true)
    (d1 : ViProof 0 L Γ (φ :: Δ)) (d2 : ViProof 0 L (φ :: Γ) Δ)
    (hlen1 : ∀ hs, (vi0_extract d1 hs).length = (outSlots Γ (φ :: Δ)).length)
    (hlen2 : ∀ hs, (vi0_extract d2 hs).length = (outSlots (φ :: Γ) Δ).length)
    (ih1 : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots Γ (φ :: Δ)) hs →
      ExistsCheckH0 ρ σ (outSlots Γ (φ :: Δ)) (vi0_extract d1 hs))
    (ih2 : ∀ {hs : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word),
      satSOLenCtx ρ σ L → AllCheckH0 ρ σ (inSlots (φ :: Γ) Δ) hs →
      ExistsCheckH0 ρ σ (outSlots (φ :: Γ) Δ) (vi0_extract d2 hs))
    {hsIn : List HVal0} (ρ : Nat → Nat) (σ : Nat → Word)
    (hL : satSOLenCtx ρ σ L) (hIn : AllCheckH0 ρ σ (inSlots Γ Δ) hsIn) :
    ExistsCheckH0 ρ σ (outSlots Γ Δ) (vi0_extract (ViProof.cut φ hcut d1 d2) hsIn) := by
  dsimp only [vi0_extract]
  by_cases hs : isStrictSigmaB1 φ = true
  · have hp : isStrictPiB1 φ = false := strictSigma_not_strictPi hs
    simp only [hs, ↓reduceIte]
    have hIn1 : AllCheckH0 ρ σ (inSlots Γ (φ :: Δ)) hsIn := by
      simpa [inSlots_cons_right, hp, inSlots] using hIn
    have hprem1 := ih1 ρ σ hL hIn1
    have hlen1' : (vi0_extract d1 hsIn).length = ((true, φ) :: outSlots Γ Δ).length := by
      simpa [outSlots_cons_right, hp] using hlen1 hsIn
    simp only [outSlots_cons_right, hp, Bool.false_eq_true, ↓reduceIte, List.singleton_append] at hprem1
    have hdrop1 : ((vi0_extract d1 hsIn).drop 1).length = (outSlots Γ Δ).length := by
      rw [List.length_drop, hlen1']; simp
    have hIn2 : AllCheckH0 ρ σ (inSlots (φ :: Γ) Δ) ((vi0_extract d1 hsIn).headD .unit :: hsIn) →
        ExistsCheckH0 ρ σ (outSlots Γ Δ)
          (vi0_extract d2 ((vi0_extract d1 hsIn).headD .unit :: hsIn)) := by
      intro h
      have hp2 := ih2 ρ σ hL h
      simp only [outSlots_cons_left, hs, ↓reduceIte, List.append_nil] at hp2
      exact hp2
    have hlen2' : (vi0_extract d2 ((vi0_extract d1 hsIn).headD .unit :: hsIn)).length =
        (outSlots Γ Δ).length := by
      rw [hlen2]; simp [outSlots, hs]
    refine combineTwoBranches_sound ρ σ (outSlots Γ Δ) _ _ hdrop1 hlen2' ?_
    rcases existsCheckH0_head_or_drop hlen1' hprem1 with hcut_ok | htail1
    · right
      exact hIn2 (by simpa [inSlots_cons_left, hs] using allCheckH0_cons_mk hcut_ok hIn)
    · exact Or.inl htail1
  · have hsf : isStrictSigmaB1 φ = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : isStrictPiB1 φ = true
    · simp only [hp, ↓reduceIte]
      have hIn2 : AllCheckH0 ρ σ (inSlots (φ :: Γ) Δ) hsIn := by
        simpa [inSlots_cons_left, hsf] using hIn
      have hprem2 := ih2 ρ σ hL hIn2
      have hlen2' : (vi0_extract d2 hsIn).length =
          (Δ.filterMap outRightSlot ++ (false, φ) :: Γ.filterMap outLeftSlot).length := by
        rw [hlen2]; simp [outSlots, hsf, List.append_assoc]
      simp only [outSlots_cons_left, hsf, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.singleton_append] at hprem2
      have hrm2 : (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d2 hsIn)).length =
          (outSlots Γ Δ).length := by
        rw [removeAt_length _ _ (by rw [hlen2']; simp), hlen2']; simp [outSlots]
      have hlen1' : (vi0_extract d1 (insertAt (Γ.filterMap inLeftSlot).length
          ((vi0_extract d2 hsIn).getD (Δ.filterMap outRightSlot).length .unit) hsIn)).length =
          (outSlots Γ Δ).length := by
        rw [hlen1]; simp [outSlots, hp]
      refine combineTwoBranches_sound ρ σ (outSlots Γ Δ) _ _ hrm2 hlen1' ?_
      rcases existsCheckH0_mid_or_removeAt hlen2' hprem2 with hcut_ok | hrest2
      · right
        have hIn1 : AllCheckH0 ρ σ (inSlots Γ (φ :: Δ))
            (insertAt (Γ.filterMap inLeftSlot).length
              ((vi0_extract d2 hsIn).getD (Δ.filterMap outRightSlot).length .unit) hsIn) := by
          simpa [inSlots_cons_right, hp, inSlots, List.append_assoc,
            List.singleton_append] using allCheckH0_insertAt hIn hcut_ok
        have hp1 := ih1 ρ σ hL hIn1
        simp only [outSlots_cons_right, hp, ↓reduceIte, List.nil_append] at hp1
        exact hp1
      · exact Or.inl hrest2
    · have hpf : isStrictPiB1 φ = false := Bool.eq_false_iff.mpr hp
      have hns : hasNoStrQuant φ = true := hasNoStrQuant_of_not_strict hcut hsf hpf
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      have hIn1 : AllCheckH0 ρ σ (inSlots Γ (φ :: Δ)) hsIn := by
        simpa [inSlots_cons_right, hpf, inSlots] using hIn
      have hIn2 : AllCheckH0 ρ σ (inSlots (φ :: Γ) Δ) hsIn := by
        simpa [inSlots_cons_left, hsf] using hIn
      have hprem1 := ih1 ρ σ hL hIn1
      have hprem2 := ih2 ρ σ hL hIn2
      have hlen1' : (vi0_extract d1 hsIn).length = ((true, φ) :: outSlots Γ Δ).length := by
        simpa [outSlots_cons_right, hpf] using hlen1 hsIn
      have hlen2' : (vi0_extract d2 hsIn).length =
          (Δ.filterMap outRightSlot ++ (false, φ) :: Γ.filterMap outLeftSlot).length := by
        rw [hlen2]; simp [outSlots, hsf, List.append_assoc]
      simp only [outSlots_cons_right, hpf, Bool.false_eq_true, ↓reduceIte,
        List.singleton_append] at hprem1
      simp only [outSlots_cons_left, hsf, Bool.false_eq_true, ↓reduceIte, List.append_assoc,
        List.singleton_append] at hprem2
      have hdrop1 : ((vi0_extract d1 hsIn).drop 1).length = (outSlots Γ Δ).length := by
        rw [List.length_drop, hlen1']; simp
      have hrm2 : (removeAt (Δ.filterMap outRightSlot).length (vi0_extract d2 hsIn)).length =
          (outSlots Γ Δ).length := by
        rw [removeAt_length _ _ (by rw [hlen2']; simp), hlen2']; simp [outSlots]
      refine combineTwoBranches_sound ρ σ (outSlots Γ Δ) _ _ hdrop1 hrm2 ?_
      rcases existsCheckH0_head_or_drop hlen1' hprem1 with h1 | htail1
      · have hsat : satSO ρ σ φ := (checkH0_hasNoStrQuant_iff hns _ ρ σ).mp h1
        rcases existsCheckH0_mid_or_removeAt hlen2' hprem2 with h2 | hrest2
        · exact False.elim (checkH0_false_of_hasNoStrQuant_eq (pol := false) hns _ hsat h2)
        · exact Or.inr hrest2
      · exact Or.inl htail1

end PNP.SecondOrderPHHierarchy
