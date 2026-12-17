/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore

/-!
# Zero Integrality Gap (`LP_relax(PN(T)) = PN(T) = QA(T) = C^P(T)`) & `Ueno10` Theorem

This module proves Kamiyama's zero integrality gap theorem (`arXiv:1012.5130`, Theorem 2 and
Corollary 9) constructively over lean core `Rat` without strong LP duality or external solvers:

1. **Integer Subadditive Rectangle Measures & Division-Free Dual Witnesses (`Section 1`):**
   - `IsSubadditiveIntMeasure T μ`: integer subadditive rectangle weights bounded by `1` on
     monochromatic rectangles.
   - `phiOfMeasure`, `lamOfMeasure`, `psiOfMeasure`: division-free `Int`-valued dual witness
     concentrated at `anchorCell T = (0, 0)`, avoiding rational division by `|C_T|` and proving
     `PNRelaxDualFeasible` / `QuasiAdditiveFeasible` directly from finite-sum partition additivity.
   - `exact_cert_of_subadditiveIntMeasure_and_tree`: `O(1)` simultaneous certification of exact
     `C^P`, `PN`, `LP_relax(PN)`, and `QA` from any valid partition tree and matching subadditive
     measure.
2. **Main Theorems (`Section 2`):**
   - `protoPartNumMeasure_isSubadditiveIntMeasure`: `protoPartNumRect T` is a valid integer
     subadditive measure.
   - **Theorem 2 (`qa_opt_eq_protoPartNum`):** `QA(T) = C^P(T)`.
   - **Corollary 9 (`pnRelax_eq_protoPartNum`, `zero_integrality_gap`):**
     `LP_relax(PN(T)) = PN(T) = QA(T) = C^P(T)`.
   - **End-to-End Formula Size Equivalence (`kw_formulaSize_eq_all_bounds`):**
     `L_{U_2}(f) = C^P(T_f) = PN(T_f) = LP_relax(PN(T_f)) = QA(T_f)` for every non-constant
     Boolean function `f : (Fin n → Bool) → Bool`.
-/

set_option autoImplicit false

namespace PNP.Kamiyama10ZeroIntegralityGapTheorem

open PNP.Kamiyama10ProtocolPartitionIPCore
open PNP.Kamiyama10QuasiAdditiveLPDualityCore

/-! ## Section 1: Integer Subadditive Measures & Explicit `Int`-Valued Dual Witnesses -/

/-- `List.countP` is additive across a pointwise disjoint Boolean decomposition `p = f || g`. -/
theorem countP_add_disj {α : Type} (l : List α) (p f g : α → Bool)
    (hcov : ∀ x, p x = (f x || g x)) (hdisj : ∀ x, !(f x && g x) = true) :
    l.countP p = l.countP f + l.countP g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.countP_cons, ih]; have hc := hcov a; have hd := hdisj a
      rw [hc]; cases hf : f a <;> cases hg : g a <;> simp [hf, hg] at hd ⊢ <;> omega

/-- `List.countP` never exceeds list length. -/
theorem countP_le_len {α : Type} (l : List α) (p : α → Bool) : l.countP p ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih => simp only [List.countP_cons, List.length_cons]; cases p a <;> simp <;> omega

/-- If `l.countP p = l.length`, every member of `l` satisfies `p`. -/
theorem forall_of_countP_eq {α : Type} {l : List α} {p : α → Bool}
    (h : l.countP p = l.length) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a l ih =>
      simp only [List.countP_cons, List.length_cons] at h; have hle := countP_le_len l p
      by_cases hpa : p a = true
      · simp only [hpa, ↓reduceIte, Nat.add_right_cancel_iff] at h
        intro x hx; exact (List.mem_cons.mp hx).elim (fun h => h ▸ hpa) (ih h x)
      · simp only [Bool.eq_false_iff.mpr hpa, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        omega

/-- A positive `List.countP` witnesses an element satisfying `p`. -/
theorem exists_of_countP_pos {α : Type} {l : List α} {p : α → Bool}
    (h : 0 < l.countP p) : ∃ x ∈ l, p x = true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
      by_cases hpa : p a = true
      · exact ⟨a, List.mem_cons_self, hpa⟩
      · simp only [List.countP_cons, Bool.eq_false_iff.mpr hpa, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero] at h
        rcases ih h with ⟨x, hxl, hx⟩; exact ⟨x, List.mem_cons_of_mem a hxl, hx⟩

/-- Over a `Nodup` list, `2 ≤ l.countP p` witnesses two distinct satisfying elements. -/
theorem exists_two_of_countP_ge_two {α : Type} {l : List α} (hnd : l.Nodup) {p : α → Bool}
    (h : 2 ≤ l.countP p) : ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ p x = true ∧ p y = true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
      rw [List.nodup_cons] at hnd
      by_cases hpa : p a = true
      · simp only [List.countP_cons, hpa, ↓reduceIte] at h
        rcases exists_of_countP_pos (by omega : 0 < l.countP p) with ⟨y, hyl, hy⟩
        exact ⟨a, List.mem_cons_self, y, List.mem_cons_of_mem a hyl,
          fun he => hnd.1 (he ▸ hyl), hpa, hy⟩
      · simp only [List.countP_cons, Bool.eq_false_iff.mpr hpa, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero] at h
        rcases ih hnd.2 h with ⟨x, hxl, y, hyl, hxy, hx, hy⟩
        exact ⟨x, List.mem_cons_of_mem a hxl, y, List.mem_cons_of_mem a hyl, hxy, hx, hy⟩

/-- An integer-valued subadditive rectangle measure bounded by `1` on monochromatic
rectangles `R ∈ M(T)`. -/
structure IsSubadditiveIntMeasure {nx ny nz : Nat} (T : CommRel nx ny nz)
    (μ : Rect nx ny → Int) : Prop where
  -- Every monochromatic rectangle has measure at most `1`.
  mono_le_one : ∀ R, T.IsMono R → μ R ≤ 1
  -- Subadditivity across every canonical bipartition `P ∈ P(R)`.
  subadd : ∀ R, ∀ P : RectPart R, μ R ≤ μ P.fst + μ P.snd

/-- Canonical anchor cell `(0, 0) ∈ C_T` (guaranteed present by `0 < nx` and `0 < ny`). -/
def anchorCell {nx ny nz : Nat} (T : CommRel nx ny nz) : Fin nx × Fin ny :=
  (⟨0, T.nx_pos⟩, ⟨0, T.ny_pos⟩)

/-- Pointwise concentrated integer dual vector `φ` placing weight `μ(C_T)` on `anchorCell T`
and `0` on all remaining cells of `C_T`. -/
def phiOfMeasure {nx ny nz : Nat} (T : CommRel nx ny nz) (μ : Rect nx ny → Int)
    (c : Fin nx × Fin ny) : Rat :=
  if c = anchorCell T then (μ (Rect.top nx ny T.nx_pos T.ny_pos) : Rat) else 0

/-- Dual vector `λ_R := μ(R) - ∑_{c ∈ R} φ_c` for `D(T)`. -/
def lamOfMeasure {nx ny nz : Nat} (T : CommRel nx ny nz) (μ : Rect nx ny → Int)
    (R : Rect nx ny) : Rat :=
  (μ R : Rat) - ratListSum (allCells nx ny) (fun c => if R.memCell c then phiOfMeasure T μ c else 0)

/-- Lifted `LP(T)` correction vector `ψ := psiOfLambda (lamOfMeasure T μ)`. -/
def psiOfMeasure {nx ny nz : Nat} (T : CommRel nx ny nz) (μ : Rect nx ny → Int) :
    Fin nx × Fin ny → Rect nx ny → Rat :=
  psiOfLambda (lamOfMeasure T μ)

/-- Objective value `qaObj T (phiOfMeasure T μ)` equals `(μ C_T : Rat)`. -/
theorem qaObj_phiOfMeasure {nx ny nz : Nat} (T : CommRel nx ny nz) (μ : Rect nx ny → Int) :
    qaObj T (phiOfMeasure T μ) = (μ (Rect.top nx ny T.nx_pos T.ny_pos) : Rat) := by
  unfold qaObj phiOfMeasure
  rw [ratListSum_eq_single (allCells_nodup nx ny) (mem_allCells (anchorCell T))]
  · simp
  · intro c _ hne; simp [hne]

private theorem ratListSum_rect_split {nx ny : Nat} (φ : Fin nx × Fin ny → Rat)
    {R : Rect nx ny} (P : RectPart R) :
    ratListSum (allCells nx ny) (fun c => if R.memCell c then φ c else 0) =
      ratListSum (allCells nx ny) (fun c => if P.fst.memCell c then φ c else 0) +
      ratListSum (allCells nx ny) (fun c => if P.snd.memCell c then φ c else 0) := by
  rw [← ratListSum_add]
  refine ratListSum_congr fun c _ => ?_
  have hiff := P.memCell_iff c
  have hdisj := P.disjoint_memCell c
  by_cases hr : R.memCell c = true
  · simp only [hr, ↓reduceIte]
    cases h1 : P.fst.memCell c <;> cases h2 : P.snd.memCell c <;> simp_all [Rat.add_zero, Rat.zero_add]
  · have hrf : R.memCell c = false := Bool.eq_false_iff.mpr hr
    simp only [hrf, Bool.false_eq_true, ↓reduceIte]
    cases h1 : P.fst.memCell c <;> cases h2 : P.snd.memCell c <;> simp_all [Rat.add_zero]

/-- Any `IsSubadditiveIntMeasure T μ` induces a feasible solution `(phiOfMeasure, lamOfMeasure)`
to `D(T)`. -/
theorem pnRelaxDual_of_subadditiveIntMeasure {nx ny nz : Nat} {T : CommRel nx ny nz}
    {μ : Rect nx ny → Int} (hμ : IsSubadditiveIntMeasure T μ) :
    PNRelaxDualFeasible T (phiOfMeasure T μ) (lamOfMeasure T μ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lamOfMeasure
    have hsum : ratListSum (allCells nx ny)
        (fun c => if (Rect.top nx ny T.nx_pos T.ny_pos).memCell c then
          phiOfMeasure T μ c else 0) =
        (μ (Rect.top nx ny T.nx_pos T.ny_pos) : Rat) := by
      have hcongr : ratListSum (allCells nx ny)
          (fun c => if (Rect.top nx ny T.nx_pos T.ny_pos).memCell c then
            phiOfMeasure T μ c else 0) =
          qaObj T (phiOfMeasure T μ) :=
        ratListSum_congr fun c _ => by simp [Rect.memCell_top T.nx_pos T.ny_pos c]
      rw [hcongr, qaObj_phiOfMeasure]
    rw [hsum, Rat.sub_eq_add_neg, Rat.add_neg_cancel]
  · intro R hm
    unfold lamOfMeasure
    rw [Rat.sub_eq_add_neg, Rat.add_comm (μ R : Rat) _, ← Rat.add_assoc,
      Rat.add_neg_cancel, Rat.zero_add]
    exact Rat.intCast_le_intCast.mpr (hμ.mono_le_one R hm)
  · intro R P
    unfold lamOfMeasure
    let s1 := ratListSum (allCells nx ny)
      (fun c => if P.fst.memCell c then phiOfMeasure T μ c else 0)
    let s2 := ratListSum (allCells nx ny)
      (fun c => if P.snd.memCell c then phiOfMeasure T μ c else 0)
    have hs : ratListSum (allCells nx ny)
        (fun c => if R.memCell c then phiOfMeasure T μ c else 0) = s1 + s2 :=
      ratListSum_rect_split (phiOfMeasure T μ) P
    rw [hs]
    have hle : (μ R : Rat) ≤ ((μ P.fst + μ P.snd : Int) : Rat) :=
      Rat.intCast_le_intCast.mpr (hμ.subadd R P)
    rw [Rat.intCast_add] at hle
    have hle_sub : (μ R : Rat) + -(s1 + s2) ≤ ((μ P.fst : Rat) + (μ P.snd : Rat)) + -(s1 + s2) :=
      Rat.add_le_add_right.mpr hle
    have hlhs : (μ R : Rat) - (s1 + s2) = (μ R : Rat) + -(s1 + s2) := Rat.sub_eq_add_neg _ _
    have hrhs : ((μ P.fst : Rat) - s1) + ((μ P.snd : Rat) - s2) =
        ((μ P.fst : Rat) + (μ P.snd : Rat)) + -(s1 + s2) := by
      simp only [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc]
      congr 1
      rw [← Rat.add_assoc, Rat.add_comm (-s1) (μ P.snd : Rat), Rat.add_assoc]
    change (μ R : Rat) - (s1 + s2) ≤ ((μ P.fst : Rat) - s1) + ((μ P.snd : Rat) - s2)
    rw [hlhs, hrhs]
    exact hle_sub

/-- Any `IsSubadditiveIntMeasure T μ` induces an explicit `LP(T)` feasible witness
`(phiOfMeasure T μ, psiOfMeasure T μ)` achieving objective `(μ C_T : Rat)`. -/
theorem qaFeasible_of_subadditiveIntMeasure {nx ny nz : Nat} {T : CommRel nx ny nz}
    {μ : Rect nx ny → Int} (hμ : IsSubadditiveIntMeasure T μ) :
    QuasiAdditiveFeasible T (phiOfMeasure T μ) (psiOfMeasure T μ) :=
  pnRelaxDual_to_qaFeasible (pnRelaxDual_of_subadditiveIntMeasure hμ)

/-- Weak duality lower bound from any `IsSubadditiveIntMeasure T μ`: every `PN_LP(T)` feasible
solution has objective at least `(μ C_T : Rat)`. -/
theorem qa_lower_bound_of_subadditiveIntMeasure {nx ny nz : Nat} {T : CommRel nx ny nz}
    {μ : Rect nx ny → Int} (hμ : IsSubadditiveIntMeasure T μ)
    {x : Rect nx ny → Rat} {y : (R : Rect nx ny) → RectPart R → Rat}
    (hp : PNRelaxFeasible T x y) :
    (μ (Rect.top nx ny T.nx_pos T.ny_pos) : Rat) ≤ pnRelaxObj T x := by
  rw [← qaObj_phiOfMeasure T μ]
  exact qa_obj_le_pnRelax_obj hp (qaFeasible_of_subadditiveIntMeasure hμ)

/-- Simultaneous `O(1)` certification of exact `C^P(T) = PN(T) = LP_relax(PN(T)) = QA(T) = k`
given any valid `ProtocolTree` with `k` leaves and any `IsSubadditiveIntMeasure` with top value `k`. -/
theorem exact_cert_of_subadditiveIntMeasure_and_tree {nx ny nz : Nat} {T : CommRel nx ny nz}
    {μ : Rect nx ny → Int} (hμ : IsSubadditiveIntMeasure T μ) {k : Nat}
    (htop : μ (Rect.top nx ny T.nx_pos T.ny_pos) = (k : Int))
    {t : ProtocolTree nx ny} (ht : t.IsValidFor T (Rect.top nx ny T.nx_pos T.ny_pos))
    (hcnt : t.leafCount = k) :
    protoPartNum T = k ∧
    IsMinProtoPart T (Rect.top nx ny T.nx_pos T.ny_pos) k ∧
    IsMinPNObj T k ∧
    IsMinPNRelaxObj T ((k : Nat) : Rat) ∧
    IsMaxQAObj T ((k : Nat) : Rat) := by
  have hqa_witness := qaFeasible_of_subadditiveIntMeasure hμ
  have hqa_obj : qaObj T (phiOfMeasure T μ) = ((k : Nat) : Rat) := by
    rw [qaObj_phiOfMeasure, htop]; rfl
  have hpn_tree := protocolTree_to_pnFeasible T t ht
  dsimp only at hpn_tree
  have hpn_relax := pnFeasible_to_pnRelaxFeasible hpn_tree.1
  dsimp only at hpn_relax
  have hrelax_eq : pnRelaxObj T (fun R => (((treeToPN t).1 R : Nat) : Rat)) = ((k : Nat) : Rat) := by
    rw [hpn_relax.2, hpn_tree.2, hcnt]
  have hmin_relax : IsMinPNRelaxObj T ((k : Nat) : Rat) := by
    refine ⟨⟨_, _, hpn_relax.1, by rw [hrelax_eq]; exact Rat.le_refl⟩, fun x y hp => ?_⟩
    have hlb := qa_lower_bound_of_subadditiveIntMeasure hμ hp
    rwa [htop] at hlb
  have hmax_qa : IsMaxQAObj T ((k : Nat) : Rat) := by
    refine ⟨⟨_, _, hqa_witness, by rw [hqa_obj]; exact Rat.le_refl⟩, fun φ ψ hq => ?_⟩
    have hub := qa_obj_le_pnRelax_obj hpn_relax.1 hq
    rwa [hrelax_eq] at hub
  have hmin_pn : IsMinPNObj T k := by
    refine ⟨⟨_, _, hpn_tree.1, by rw [hpn_tree.2, hcnt]; exact Nat.le_refl _⟩, fun x y hf => ?_⟩
    have hrf := pnFeasible_to_pnRelaxFeasible hf
    dsimp only at hrf
    have hle := hmin_relax.2 _ _ hrf.1
    rw [hrf.2] at hle
    exact Rat.natCast_le_natCast.mp hle
  have hmin_proto : IsMinProtoPart T (Rect.top nx ny T.nx_pos T.ny_pos) k := by
    refine ⟨⟨t, ht, by omega⟩, fun u hu => ?_⟩
    have hup := protocolTree_to_pnFeasible T u hu
    dsimp only at hup
    have hge := hmin_pn.2 _ _ hup.1
    omega
  have hproto_eq : protoPartNum T = k := by
    have hspec := protoPartNum_spec T
    exact Nat.le_antisymm (Nat.le_trans (hspec.2 t ht) (by omega))
      (Nat.le_trans (hmin_proto.2 _ hspec.1.choose_spec.1) hspec.1.choose_spec.2)
  exact ⟨hproto_eq, hmin_proto, hmin_pn, hmin_relax, hmax_qa⟩

/-! ## Section 2: `Theorem 2 [Ueno10]`, `Corollary 9`, & End-to-End Formula Size Chain -/

/-- The integer-valued rectangle measure `μ(R) := C^P(R)` induced by `protoPartNumRect T`. -/
def protoPartNumMeasure {nx ny nz : Nat} (T : CommRel nx ny nz) (R : Rect nx ny) : Int :=
  (protoPartNumRect T R : Int)

/-- `protoPartNumMeasure T` satisfies `IsSubadditiveIntMeasure T`. -/
theorem protoPartNumMeasure_isSubadditiveIntMeasure {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsSubadditiveIntMeasure T (protoPartNumMeasure T) := by
  refine ⟨fun R hm => ?_, fun R P => ?_⟩
  · have h1 := protoPartNumRect_of_isMono T hm
    unfold protoPartNumMeasure
    rw [h1]; exact Int.le_refl _
  · have hsub := protoPartNumRect_subadditive T P
    unfold protoPartNumMeasure
    exact Int.ofNat_le.mpr hsub

private theorem exact_bundle_at_protoPartNum {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsMinProtoPart T (Rect.top nx ny T.nx_pos T.ny_pos) (protoPartNum T) ∧
    IsMinPNObj T (protoPartNum T) ∧
    IsMinPNRelaxObj T ((protoPartNum T : Nat) : Rat) ∧
    IsMaxQAObj T ((protoPartNum T : Nat) : Rat) := by
  obtain ⟨hv, _⟩ := optProtocolTree_spec T (Rect.top nx ny T.nx_pos T.ny_pos)
  have hcert := exact_cert_of_subadditiveIntMeasure_and_tree
    (protoPartNumMeasure_isSubadditiveIntMeasure T)
    (k := protoPartNum T) rfl hv rfl
  exact hcert.2

/-- **Theorem 2 (Ueno 2010 / Kamiyama 2010):** For every total finite communication relation `T`,
the quasi-additive LP optimum equals the protocol partition number: `QA(T) = C^P(T)`. -/
theorem qa_opt_eq_protoPartNum {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsMaxQAObj T ((protoPartNum T : Nat) : Rat) :=
  (exact_bundle_at_protoPartNum T).2.2.2

/-- The LP relaxation optimum of `PN(T)` equals `C^P(T)`. -/
theorem pnRelax_eq_protoPartNum {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsMinPNRelaxObj T ((protoPartNum T : Nat) : Rat) :=
  (exact_bundle_at_protoPartNum T).2.2.1

/-- **Corollary 9 (Kamiyama 2010 — Zero Integrality Gap):** For every total communication
relation `T`, `PN(T)` and its LP relaxation share the exact optimal value `C^P(T)` (which also
equals `QA(T)`), and `IsMinPNObj T k ↔ IsMinPNRelaxObj T (k : Rat)` for all `k : Nat`. -/
theorem pnRelax_eq_pn_zero_integrality_gap {nx ny nz : Nat} (T : CommRel nx ny nz) :
    IsMinPNObj T (protoPartNum T) ∧
    IsMinPNRelaxObj T ((protoPartNum T : Nat) : Rat) ∧
    IsMaxQAObj T ((protoPartNum T : Nat) : Rat) ∧
    (∀ k : Nat, IsMinPNObj T k ↔ IsMinPNRelaxObj T ((k : Nat) : Rat)) := by
  have hb := exact_bundle_at_protoPartNum T
  refine ⟨hb.2.1, hb.2.2.1, hb.2.2.2, fun k => ?_⟩
  constructor
  · intro hk
    have hkeq : k = protoPartNum T := by
      have h1 := hk.2
      have h2 := hb.2.1.2
      obtain ⟨x₁, y₁, hf₁, hle₁⟩ := hk.1
      obtain ⟨x₂, y₂, hf₂, hle₂⟩ := hb.2.1.1
      exact Nat.le_antisymm (Nat.le_trans (h1 _ _ hf₂) hle₂) (Nat.le_trans (h2 _ _ hf₁) hle₁)
    subst hkeq; exact hb.2.2.1
  · intro hkr
    have hkeq : (k : Rat) = ((protoPartNum T : Nat) : Rat) := by
      obtain ⟨x₁, y₁, hp₁, hle₁⟩ := hkr.1
      obtain ⟨x₂, y₂, hp₂, hle₂⟩ := hb.2.2.1.1
      exact Rat.le_antisymm
        (Rat.le_trans (hkr.2 _ _ hp₂) hle₂) (Rat.le_trans (hb.2.2.1.2 _ _ hp₁) hle₁)
    have hk : k = protoPartNum T := Rat.natCast_inj.mp hkeq
    subst hk; exact hb.2.1

/-- **End-to-End Equivalence (`§4.3 / §4.1`):** For every non-constant Boolean function
`f : (Fin n → Bool) → Bool` with Karchmer–Wigderson relation `T_f := kwRel f h1 h0`,
`L_{U_2}(f) = C^P(T_f) = PN(T_f) = LP_relax(PN(T_f)) = QA(T_f)`. -/
theorem kw_formulaSize_eq_all_bounds {n : Nat} (f : (Fin n → Bool) → Bool)
    (h1 : ∃ x, f x = true) (h0 : ∃ y, f y = false) :
    let T := kwRel f h1 h0
    let k := protoPartNum T
    IsMinDMFormulaSize f k ∧
    IsMinProtoPart T (Rect.top _ _ T.nx_pos T.ny_pos) k ∧
    IsMinPNObj T k ∧
    IsMinPNRelaxObj T ((k : Nat) : Rat) ∧
    IsMaxQAObj T ((k : Nat) : Rat) := by
  intro T k
  have hkw := (protoPartNum_kw_eq_formulaSize f h1 h0).1
  have hb := exact_bundle_at_protoPartNum T
  exact ⟨hkw, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2⟩

end PNP.Kamiyama10ZeroIntegralityGapTheorem
