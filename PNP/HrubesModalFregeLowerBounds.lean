/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ModalMonotoneFeasibleInterpolation
import PNP.IntuitionisticVsClassicalFregeSeparation

/-!
# Exponential Lower Bounds for Modal Frege Calculi (`K`, `K4`, `GL`)

This module constructs Pavel Hrubeš's modalized Clique–Coloring tautologies (`modalCliqueColor`)
and proves unconditional `2^{Ω(n^{1/8})}` line-count lower bounds for `K-Frege`, `K4-Frege`, and
`GL-Frege` (Gödel–Löb provability logic), together with an explicit exponential speedup under
classical box erasure (`dropBox`).

## Main Results

1. **Modalized Clique–Coloring Tautologies (`modalCliqueColor n k`):**
   - `modalCliqueColor n k` instantiates `modalSplitGoal (ccPVar n) (ccP'Var n)` with
     `(alphaColoringImp n k).toModalForm` and `(betaCliqueImp n k).toModalForm`.
   - `modalCliqueColor_size_le`: `(modalCliqueColor n k).size ≤ 32 * (n + k + 2) ^ 4`.

2. **Constructive `K-Frege` Provability & Universal Kripke Validity (`1 ≤ k`):**
   - `modalCliqueColor_kFrege_provable`: `Nonempty (KFrege [] (modalCliqueColor n k))`.
   - `modalCliqueColor_valid_K`: valid in every `FinKripkeModel` and every general `KripkeModel`
     (hence valid in `K`, `K4`, `S4`, and `GL`).

3. **Unconditional Exponential Line-Count Lower Bounds (`2^t` for `n ≥ 256 * t^8`, `k = t^2 + 1`):**
   - `glFrege_exponential_line_lower_bound`: `2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4`.
   - `k4Frege_exponential_line_lower_bound`: `2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4`.
   - `kFrege_exponential_line_lower_bound`: `2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4`.
   - `no_polysize_kFrege_proofs`, `no_polysize_k4Frege_proofs`, `no_polysize_glFrege_proofs`:
     unconditional refutations of polynomial-size proof claims in `K`, `K4`, and `GL`.

4. **Classical Collapse Speedup (`dropBox`):**
   - `dropBox_modalCliqueColor_classicalFrege_poly_proof`: polynomial-size `ClassicalFrege`
     derivations of `(modalCliqueColor n k).dropBox`.
   - `modal_vs_classical_frege_separation`: contrast separating `K`/`K4`/`GL-Frege` from
     `ClassicalFrege` on the box-erased Clique–Coloring tautologies.

## Main References

* Pavel Hrubeš (2007), "Lower bounds for modal logics", *J. Symbolic Logic* 72(3):941–958,
  `doi:10.2178/jsl/1191333849`.
-/

namespace PNP.Modal

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.IntuitionisticFrege

/-! ## Section 1: Modalized Clique–Coloring Tautologies (`modalCliqueColor`) -/

/-- Modalized Clique–Coloring formula `□p⃗ ∨ □p⃗' → □α_{n, k}(p⃗, q⃗, v) ∨ □β_{n, k}(p⃗', r⃗, w)`. -/
def modalCliqueColor (n k : Nat) : ModalForm :=
  modalSplitGoal (ccPVar n) (ccP'Var n)
    (alphaColoringImp n k).toModalForm (betaCliqueImp n k).toModalForm

private theorem mem_vars_ipcForm_toModalForm (v : Nat) :
    ∀ φ : IPCForm, v ∈ φ.toModalForm.vars ↔ v ∈ φ.vars
  | .var _ => Iff.rfl
  | .bot => Iff.rfl
  | .imp α β => by
      simp only [IPCForm.toModalForm, ModalForm.vars, IPCForm.vars, List.mem_append,
        mem_vars_ipcForm_toModalForm v α, mem_vars_ipcForm_toModalForm v β]
  | .conj α β => by
      simp only [IPCForm.toModalForm, ModalForm.vars, IPCForm.vars, List.mem_append,
        mem_vars_ipcForm_toModalForm v α, mem_vars_ipcForm_toModalForm v β]
  | .disj α β => by
      simp only [IPCForm.toModalForm, ModalForm.vars, IPCForm.vars, List.mem_append,
        mem_vars_ipcForm_toModalForm v α, mem_vars_ipcForm_toModalForm v β]

private theorem mem_vars_impForm_toIPCForm (v : Nat) :
    ∀ φ : ImpForm, v ∈ φ.toIPCForm.vars ↔ v ∈ φ.vars
  | .var _ => Iff.rfl
  | .imp α β => by
      simp only [ImpForm.toIPCForm, IPCForm.vars, ImpForm.vars, List.mem_append,
        mem_vars_impForm_toIPCForm v α, mem_vars_impForm_toIPCForm v β]

private theorem mem_vars_impForm_toModalForm (v : Nat) (φ : ImpForm) :
    v ∈ φ.toModalForm.vars ↔ v ∈ φ.vars :=
  (mem_vars_ipcForm_toModalForm v φ.toIPCForm).trans (mem_vars_impForm_toIPCForm v φ)

/-- The embedded coloring refutation `(alphaColoringImp n k).toModalForm` is box-free. -/
theorem alphaColoringImp_toModalForm_isBoxFree (n k : Nat) :
    (alphaColoringImp n k).toModalForm.isBoxFree = true :=
  impForm_toModalForm_isBoxFree _

/-- The embedded clique refutation `(betaCliqueImp n k).toModalForm` is box-free. -/
theorem betaCliqueImp_toModalForm_isBoxFree (n k : Nat) :
    (betaCliqueImp n k).toModalForm.isBoxFree = true :=
  impForm_toModalForm_isBoxFree _

/-- Complementary edge variables `ccP'Var n e` never occur in `(alphaColoringImp n k).toModalForm`. -/
theorem alphaColoringImp_toModalForm_vars_disjoint (n k : Nat) (e : Fin (n * n)) :
    ccP'Var n e ∉ (alphaColoringImp n k).toModalForm.vars := by
  rw [mem_vars_impForm_toModalForm]
  exact (alphaColoringImp_vars_disjoint n k).2 e

/-- Primary edge variables `ccPVar n e` never occur in `(betaCliqueImp n k).toModalForm`. -/
theorem betaCliqueImp_toModalForm_vars_disjoint (n k : Nat) (e : Fin (n * n)) :
    ccPVar n e ∉ (betaCliqueImp n k).toModalForm.vars := by
  rw [mem_vars_impForm_toModalForm]
  exact (betaCliqueImp_vars_disjoint n k).2 e

private theorem list_sum_map_le_mul {α : Type} (xs : List α) (f : α → Nat) (L B : Nat)
    (hL : xs.length ≤ L) (hB : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ L * B := by
  calc
    (xs.map f).sum ≤ xs.length * B := by
        clear hL L
        induction xs with
        | nil => simp
        | cons x xs ih =>
            have hx := hB x List.mem_cons_self
            have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            omega
    _ ≤ L * B := Nat.mul_le_mul_right B hL

/-- Polynomial upper bound `(modalCliqueColor n k).size ≤ 32 * (n + k + 2) ^ 4`. -/
theorem modalCliqueColor_size_le (n k : Nat) :
    (modalCliqueColor n k).size ≤ 32 * (n + k + 2) ^ 4 := by
  dsimp only [modalCliqueColor, modalSplitGoal]
  rw [ModalForm.size_impChain]
  have hhyps : ((modalSplitHyps (ccPVar n) (ccP'Var n)).map (fun δ => 1 + δ.size)).sum ≤
      (n * n) * 6 := by
    refine list_sum_map_le_mul _ _ (n * n) 6 (by simp [modalSplitHyps]) (fun δ hδ => ?_)
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hδ
    simp [ModalForm.size]
  have hA : (alphaColoringImp n k).toModalForm.size ≤ 8 * n * n * k + 4 * n * k + 2 * n + 1 := by
    rw [size_impForm_toModalForm]
    exact alphaColoringImp_size_le n k
  have hB : (betaCliqueImp n k).toModalForm.size ≤
      8 * k * k * n * n + 6 * k * k * n + 4 * k * n + 2 * k + 1 := by
    rw [size_impForm_toModalForm]
    exact betaCliqueImp_size_le n k
  let M := n + k + 2
  have hnM : n ≤ M := by omega
  have hkM : k ≤ M := by omega
  have h2M : 2 ≤ M := by omega
  have hnn : n * n ≤ M ^ 2 := by
    calc n * n ≤ M * M := Nat.mul_le_mul hnM hnM
      _ = M ^ 2 := by ring
  have hkk : k * k ≤ M ^ 2 := by
    calc k * k ≤ M * M := Nat.mul_le_mul hkM hkM
      _ = M ^ 2 := by ring
  have hnk : n * k ≤ M ^ 2 := by
    calc n * k ≤ M * M := Nat.mul_le_mul hnM hkM
      _ = M ^ 2 := by ring
  have hkkn : k * k * n ≤ M ^ 3 := by
    calc k * k * n ≤ M ^ 2 * M := Nat.mul_le_mul hkk hnM
      _ = M ^ 3 := by ring
  have hnnk : n * n * k ≤ M ^ 3 := by
    calc n * n * k ≤ M ^ 2 * M := Nat.mul_le_mul hnn hkM
      _ = M ^ 3 := by ring
  have hkknn : k * k * n * n ≤ M ^ 4 := by
    calc k * k * n * n = (k * k) * (n * n) := by ring
      _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul hkk hnn
      _ = M ^ 4 := by ring
  have h4M2 : 4 ≤ M ^ 2 := by
    calc 4 = 2 * 2 := rfl
      _ ≤ M * M := Nat.mul_le_mul h2M h2M
      _ = M ^ 2 := by ring
  have h16M4 : 16 ≤ M ^ 4 := by
    calc 16 = 4 * 4 := rfl
      _ ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul h4M2 h4M2
      _ = M ^ 4 := by ring
  have h2M3_le : 2 * M ^ 3 ≤ M ^ 4 := by
    calc 2 * M ^ 3 ≤ M * M ^ 3 := Nat.mul_le_mul_right (M ^ 3) h2M
      _ = M ^ 4 := by ring
  have h4M2_le : 4 * M ^ 2 ≤ M ^ 4 := by
    calc 4 * M ^ 2 ≤ M ^ 2 * M ^ 2 := Nat.mul_le_mul_right (M ^ 2) h4M2
      _ = M ^ 4 := by ring
  have hM2_le : M ^ 2 ≤ M ^ 4 := by omega
  have hgoal_sz : (ModalForm.or (.box (alphaColoringImp n k).toModalForm)
      (.box (betaCliqueImp n k).toModalForm)).size =
      3 + (alphaColoringImp n k).toModalForm.size + (betaCliqueImp n k).toModalForm.size := by
    simp [ModalForm.size]; omega
  rw [hgoal_sz]
  have hsum_hyps : ((modalSplitHyps (ccPVar n) (ccP'Var n)).map (fun δ => 1 + δ.size)).sum ≤
      2 * M ^ 4 := by
    calc _ ≤ 6 * (n * n) := by omega
      _ ≤ 6 * M ^ 2 := Nat.mul_le_mul_left 6 hnn
      _ ≤ 2 * (4 * M ^ 2) := by omega
      _ ≤ 2 * M ^ 4 := Nat.mul_le_mul_left 2 h4M2_le
  have hA' : (alphaColoringImp n k).toModalForm.size ≤ 6 * M ^ 4 := by
    have h8 : 8 * n * n * k ≤ 4 * M ^ 4 := by
      calc 8 * n * n * k = 4 * (2 * (n * n * k)) := by ring
        _ ≤ 4 * (2 * M ^ 3) := by gcongr
        _ ≤ 4 * M ^ 4 := Nat.mul_le_mul_left 4 h2M3_le
    have h4 : 4 * n * k ≤ M ^ 4 := by
      calc 4 * n * k = 4 * (n * k) := by ring
        _ ≤ 4 * M ^ 2 := Nat.mul_le_mul_left 4 hnk
        _ ≤ M ^ 4 := h4M2_le
    have h2 : 2 * n + 1 ≤ M ^ 4 := by
      have : 2 * n + 1 ≤ 2 * M + 1 := by omega
      have h2m : 2 * M + 1 ≤ M ^ 3 := by
        calc 2 * M + 1 ≤ 4 * M := by omega
          _ ≤ M ^ 2 * M := Nat.mul_le_mul_right M h4M2
          _ = M ^ 3 := by ring
      have h34 : M ^ 3 ≤ M ^ 4 := by
        calc M ^ 3 = M ^ 3 * 1 := by ring
          _ ≤ M ^ 3 * M := Nat.mul_le_mul_left (M ^ 3) (by omega)
          _ = M ^ 4 := by ring
      omega
    omega
  have hB' : (betaCliqueImp n k).toModalForm.size ≤ 13 * M ^ 4 := by
    have h8 : 8 * k * k * n * n ≤ 8 * M ^ 4 := by
      calc 8 * k * k * n * n = 8 * (k * k * n * n) := by ring
        _ ≤ 8 * M ^ 4 := Nat.mul_le_mul_left 8 hkknn
    have h6 : 6 * k * k * n ≤ 3 * M ^ 4 := by
      calc 6 * k * k * n = 3 * (2 * (k * k * n)) := by ring
        _ ≤ 3 * (2 * M ^ 3) := by gcongr
        _ ≤ 3 * M ^ 4 := Nat.mul_le_mul_left 3 h2M3_le
    have h4 : 4 * k * n ≤ M ^ 4 := by
      calc 4 * k * n = 4 * (n * k) := by ring
        _ ≤ 4 * M ^ 2 := Nat.mul_le_mul_left 4 hnk
        _ ≤ M ^ 4 := h4M2_le
    have h2 : 2 * k + 1 ≤ M ^ 4 := by
      have : 2 * k + 1 ≤ 2 * M + 1 := by omega
      have h2m : 2 * M + 1 ≤ M ^ 3 := by
        calc 2 * M + 1 ≤ 4 * M := by omega
          _ ≤ M ^ 2 * M := Nat.mul_le_mul_right M h4M2
          _ = M ^ 3 := by ring
      have : M ^ 3 ≤ M ^ 4 := by omega
      omega
    omega
  change ((modalSplitHyps (ccPVar n) (ccP'Var n)).map (fun δ => 1 + δ.size)).sum +
      (3 + (alphaColoringImp n k).toModalForm.size + (betaCliqueImp n k).toModalForm.size) ≤
      32 * M ^ 4
  omega

/-! ## Section 2: Constructive `K-Frege` Provability & Kripke Validity (`1 ≤ k`) -/

private theorem kFrege_box_impChain_imp_aux (Δ : List ModalForm) (γ : ModalForm) :
    Nonempty (KFrege [] (.imp (.box (ModalForm.impChain Δ γ))
      (ModalForm.impChain (Δ.map ModalForm.box) (.box γ)))) := by
  induction Δ with
  | nil =>
      refine ⟨mfPropTaut .K [] ?_⟩
      rw [ModalForm.isPropTaut_iff]
      intro ρ
      simp only [ModalForm.impChain_nil, List.map_nil, ModalForm.evalWithAtomVal]
      cases ρ (.box γ) <;> rfl
  | cons δ Δ ih =>
      obtain ⟨p_ih⟩ := ih
      let p_k := mfAx .K [] (.k δ (ModalForm.impChain Δ γ)) rfl
      have ht : ((ModalForm.imp (.box (.imp δ (ModalForm.impChain Δ γ)))
          (.imp (.box δ) (.box (ModalForm.impChain Δ γ)))).imp
          ((ModalForm.imp (.box (ModalForm.impChain Δ γ))
            (ModalForm.impChain (Δ.map ModalForm.box) (.box γ))).imp
          (ModalForm.imp (.box (ModalForm.impChain (δ :: Δ) γ))
            (ModalForm.impChain ((δ :: Δ).map ModalForm.box) (.box γ))))).isPropTaut = true := by
        rw [ModalForm.isPropTaut_iff]
        intro ρ
        simp only [ModalForm.impChain_cons, List.map_cons, ModalForm.evalWithAtomVal,
          Bool.or_eq_true, Bool.not_eq_true']
        cases ρ (.box (.imp δ (ModalForm.impChain Δ γ))) <;>
          cases ρ (.box δ) <;>
          cases ρ (.box (ModalForm.impChain Δ γ)) <;>
          cases (ModalForm.impChain (Δ.map ModalForm.box) (.box γ)).evalWithAtomVal ρ <;>
          simp
      exact ⟨mfMP (mfMP (mfPropTaut .K [] ht) p_k) p_ih⟩

private theorem kFrege_box_impChain {Δ : List ModalForm} {γ : ModalForm}
    (p : KFrege [] (ModalForm.impChain Δ γ)) :
    Nonempty (KFrege [] (ModalForm.impChain (Δ.map ModalForm.box) (.box γ))) := by
  obtain ⟨p_imp⟩ := kFrege_box_impChain_imp_aux Δ γ
  exact ⟨mfMP p_imp (mfNec p)⟩

private def kFrege_impChain_or_intro (L₁ L₂ : List ModalForm) (a b G : ModalForm)
    (p₁ : KFrege [] (ModalForm.impChain (L₁ ++ a :: L₂) G))
    (p₂ : KFrege [] (ModalForm.impChain (L₁ ++ b :: L₂) G)) :
    KFrege [] (ModalForm.impChain (L₁ ++ (.or a b :: L₂)) G) :=
  have ht : ((ModalForm.impChain (L₁ ++ a :: L₂) G).imp
      ((ModalForm.impChain (L₁ ++ b :: L₂) G).imp
      (ModalForm.impChain (L₁ ++ (.or a b :: L₂)) G))).isPropTaut = true := by
    rw [ModalForm.isPropTaut_iff]
    intro ρ
    clear p₁ p₂
    induction L₁ with
    | nil =>
        simp only [List.nil_append, ModalForm.impChain_cons, ModalForm.evalWithAtomVal,
          Bool.or_eq_true, Bool.not_eq_true']
        cases a.evalWithAtomVal ρ <;> cases b.evalWithAtomVal ρ <;>
          cases (ModalForm.impChain L₂ G).evalWithAtomVal ρ <;> simp
    | cons x xs ih =>
        simp only [List.cons_append, ModalForm.impChain_cons, ModalForm.evalWithAtomVal,
          Bool.or_eq_true, Bool.not_eq_true'] at ih ⊢
        cases hx : x.evalWithAtomVal ρ
        · simp
        · simp; exact ih
  mfMP (mfMP (mfPropTaut .K [] ht) p₁) p₂

private def kFrege_impChain_weaken_to_disj {sub sup : List ModalForm} {X A B : ModalForm}
    (hsub : ∀ φ ∈ sub, φ ∈ sup)
    (hor : X = .box A ∨ X = .box B)
    (p : KFrege [] (ModalForm.impChain sub X)) :
    KFrege [] (ModalForm.impChain sup (.or (.box A) (.box B))) :=
  have ht : ((ModalForm.impChain sub X).imp
      (ModalForm.impChain sup (.or (.box A) (.box B)))).isPropTaut = true := by
    rw [ModalForm.isPropTaut_iff]
    intro ρ
    simp only [ModalForm.evalWithAtomVal, Bool.or_eq_true, Bool.not_eq_true']
    by_cases h1 : (ModalForm.impChain sub X).evalWithAtomVal ρ = true
    · right
      rw [ModalForm.evalWithAtomVal_impChain]
      intro hsup
      have hsub_t : ∀ δ ∈ sub, δ.evalWithAtomVal ρ = true := fun δ hδ => hsup δ (hsub δ hδ)
      have hX : X.evalWithAtomVal ρ = true :=
        (ModalForm.evalWithAtomVal_impChain ρ sub X).mp h1 hsub_t
      simp only [ModalForm.evalWithAtomVal, Bool.or_eq_true]
      rcases hor with rfl | rfl
      · exact Or.inl hX
      · exact Or.inr hX
    · left
      cases h2 : (ModalForm.impChain sub X).evalWithAtomVal ρ <;> simp_all
  mfMP (mfPropTaut .K [] ht) p

private theorem eval_impForm_impChain_false_inv {ρ : Nat → Bool} {γ : ImpForm} :
    ∀ {Δ : List ImpForm}, (_root_.PNP.IntuitionisticFrege.impChain Δ γ).eval ρ = false →
      (∀ δ ∈ Δ, δ.eval ρ = true) ∧ γ.eval ρ = false
  | [], h => ⟨fun _ hm => False.elim (List.not_mem_nil hm), h⟩
  | d :: Δ, h => by
      simp only [impChain_cons, ImpForm.eval, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      have ih := eval_impForm_impChain_false_inv h.2
      refine ⟨fun θ hθ => ?_, ih.2⟩
      rcases List.mem_cons.mp hθ with rfl | hrest
      · exact h.1
      · exact ih.1 θ hrest

private def modalLeafHyps (n : Nat) (esDone : List (Fin (n * n) × Bool)) : List ModalForm :=
  esDone.map (fun p =>
    if p.2 then .box (.var (ccPVar n p.1)) else .box (.var (ccP'Var n p.1)))

private def modalRemHyps (n : Nat) (esRem : List (Fin (n * n))) : List ModalForm :=
  esRem.map (fun e => .or (.box (.var (ccPVar n e))) (.box (.var (ccP'Var n e))))

private def leafEdgeGraph (n : Nat) (esDone : List (Fin (n * n) × Bool))
    (e : Fin (n * n)) : Bool :=
  esDone.any (fun p => decide (p = (e, true)))

private theorem leafEdgeGraph_true_mem {n : Nat} {esDone : List (Fin (n * n) × Bool)}
    {e : Fin (n * n)} (ht : leafEdgeGraph n esDone e = true) :
    ModalForm.box (.var (ccPVar n e)) ∈ modalLeafHyps n esDone := by
  dsimp only [leafEdgeGraph] at ht
  rw [List.any_eq_true] at ht
  obtain ⟨p, hp_mem, hp_eq⟩ := ht
  have heq : p = (e, true) := of_decide_eq_true hp_eq
  subst heq
  exact List.mem_map.mpr ⟨(e, true), hp_mem, rfl⟩

private theorem leafEdgeGraph_false_mem {n : Nat} {esDone : List (Fin (n * n) × Bool)}
    (hcov : ∀ e' : Fin (n * n), ∃ b : Bool, (e', b) ∈ esDone)
    {e : Fin (n * n)} (hf : leafEdgeGraph n esDone e = false) :
    ModalForm.box (.var (ccP'Var n e)) ∈ modalLeafHyps n esDone := by
  obtain ⟨b, hb⟩ := hcov e
  cases b with
  | true =>
      exfalso
      have ht : leafEdgeGraph n esDone e = true := by
        dsimp only [leafEdgeGraph]
        exact List.any_eq_true.mpr ⟨(e, true), hb, by simp⟩
      rw [hf] at ht
      cases ht
  | false =>
      exact List.mem_map.mpr ⟨(e, false), hb, rfl⟩

private theorem leaf_propTaut_of_colorable (n k : Nat) (hk : 1 ≤ k)
    (g : Fin (n * n) → Bool)
    (col : Fin n → Fin (k - 1))
    (hcol : ∀ e : Fin (n * n), g e = true → edgeSrc e ≠ edgeDst e → col (edgeSrc e) ≠ col (edgeDst e)) :
    let hyps : List ModalForm :=
      ((List.finRange (n * n)).filter (fun e => !g e)).map (fun e => .var (ccP'Var n e))
    (ModalForm.impChain hyps (betaCliqueImp n k).toModalForm).isPropTaut = true := by
  intro hyps
  rw [ModalForm.isPropTaut_iff]
  intro ρ
  by_contra hf
  have hfalse : (ModalForm.impChain hyps (betaCliqueImp n k).toModalForm).evalWithAtomVal ρ = false := by
    cases h : (ModalForm.impChain hyps (betaCliqueImp n k).toModalForm).evalWithAtomVal ρ with
    | true => exact absurd h hf
    | false => rfl
  have hchain : (∀ δ ∈ hyps, δ.evalWithAtomVal ρ = true) ∧
      (betaCliqueImp n k).toModalForm.evalWithAtomVal ρ = false := by
    by_contra hneg
    apply hf
    rw [ModalForm.evalWithAtomVal_impChain]
    intro hhyps
    by_contra hBf
    apply hneg
    refine ⟨hhyps, ?_⟩
    cases h : (betaCliqueImp n k).toModalForm.evalWithAtomVal ρ with
    | true => exact absurd h hBf
    | false => rfl
  let val : Nat → Bool := fun v => ρ (.var v)
  have hbeta_f : (betaCliqueImp n k).eval val = false := by
    have h1 := hchain.2
    rw [ModalForm.evalWithAtomVal_of_isBoxFree (betaCliqueImp_toModalForm_isBoxFree n k) ρ,
      classicalEval_impForm_toModalForm] at h1
    exact h1
  rw [betaCliqueImp] at hbeta_f
  obtain ⟨hhyps_B, hw⟩ := eval_impForm_impChain_false_inv hbeta_f
  have hw' : val ccWVar = false := hw
  have hex_vtx : ∀ a : Fin k, ∃ i : Fin n, val (ccRVar n k a i) = true := by
    intro a
    have htot := hhyps_B _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨a, rfl⟩)))
    by_contra hnone
    have hall_f : ∀ δ ∈ List.ofFn (fun i : Fin n =>
        (ImpForm.var (ccRVar n k a i)).imp (.var ccWVar)), δ.eval val = true := by
      intro δ hδ
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hδ
      have hi : val (ccRVar n k a i) = false := by
        cases hri : val (ccRVar n k a i) with
        | false => rfl
        | true => exact False.elim (hnone ⟨i, hri⟩)
      simp [ImpForm.eval, hi]
    have hm : (impChain (List.ofFn (fun i : Fin n =>
        (ImpForm.var (ccRVar n k a i)).imp (.var ccWVar))) (.var ccWVar)).eval val = false := by
      clear htot
      generalize List.ofFn (fun i : Fin n =>
        (ImpForm.var (ccRVar n k a i)).imp (.var ccWVar)) = xs at hall_f ⊢
      induction xs with
      | nil => exact hw'
      | cons x xs ih =>
          simp only [impChain_cons, ImpForm.eval, hall_f x List.mem_cons_self,
            ih (fun y hy => hall_f y (List.mem_cons_of_mem _ hy))]
          rfl
    rw [htot] at hm
    cases hm
  choose f hf_true using hex_vtx
  have hf_inj : Function.Injective f := by
    intro a b hab_eq
    by_contra hne
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hlt
    · have hmem : (ImpForm.var (ccRVar n k a (f a))).imp
          ((ImpForm.var (ccRVar n k b (f a))).imp (.var ccWVar)) ∈ cliqueInjHyps n k := by
        rw [cliqueInjHyps, List.mem_flatMap]
        refine ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩⟩
        simp only [hlt, ↓reduceIte, List.mem_map]
        exact ⟨f a, List.mem_finRange (f a), rfl⟩
      have hev := hhyps_B _ (List.mem_append_left _ (List.mem_append_right _ hmem))
      have ha1 := hf_true a
      have hb1 := hf_true b
      rw [← hab_eq] at hb1
      simp only [ImpForm.eval, ha1, hb1, hw', Bool.not_true, Bool.false_or] at hev
      cases hev
    · have hmem : (ImpForm.var (ccRVar n k b (f b))).imp
          ((ImpForm.var (ccRVar n k a (f b))).imp (.var ccWVar)) ∈ cliqueInjHyps n k := by
        rw [cliqueInjHyps, List.mem_flatMap]
        refine ⟨b, List.mem_finRange b, List.mem_flatMap.mpr ⟨a, List.mem_finRange a, ?_⟩⟩
        simp only [hlt, ↓reduceIte, List.mem_map]
        exact ⟨f b, List.mem_finRange (f b), rfl⟩
      have hev := hhyps_B _ (List.mem_append_left _ (List.mem_append_right _ hmem))
      have ha1 := hf_true a
      have hb1 := hf_true b
      rw [hab_eq] at ha1
      simp only [ImpForm.eval, ha1, hb1, hw', Bool.not_true, Bool.false_or] at hev
      cases hev
  have hf_edge : ∀ a b : Fin k, a ≠ b → g (edgeVar n (f a) (f b)) = true := by
    intro a b hab
    let e := edgeVar n (f a) (f b)
    have hmem : (ImpForm.var (ccRVar n k a (edgeSrc e))).imp
        ((ImpForm.var (ccRVar n k b (edgeDst e))).imp
          ((ImpForm.var (ccP'Var n e)).imp (.var ccWVar))) ∈ cliqueEdgeHyps n k := by
      rw [cliqueEdgeHyps, List.mem_flatMap]
      refine ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩⟩
      simp only [hab, ne_eq, not_false_eq_true, ↓reduceIte, List.mem_map]
      exact ⟨e, List.mem_finRange e, rfl⟩
    have hev := hhyps_B _ (List.mem_append_right _ hmem)
    have ha1 : val (ccRVar n k a (edgeSrc e)) = true := by
      dsimp only [e]; rw [edgeSrc_edgeVar]; exact hf_true a
    have hb1 : val (ccRVar n k b (edgeDst e)) = true := by
      dsimp only [e]; rw [edgeDst_edgeVar]; exact hf_true b
    have hp'_f : val (ccP'Var n e) = false := by
      cases hp' : val (ccP'Var n e) with
      | false => rfl
      | true =>
          simp only [ImpForm.eval, ha1, hb1, hp', hw'] at hev
          cases hev
    by_contra hg_nt
    have hg_f : g e = false := by
      cases hge : g e with
      | false => rfl
      | true => exact absurd hge hg_nt
    have hmem_p' : ModalForm.var (ccP'Var n e) ∈ hyps :=
      List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, by simp [hg_f]⟩, rfl⟩
    have htrue := hchain.1 _ hmem_p'
    dsimp only [ModalForm.evalWithAtomVal] at htrue
    change val (ccP'Var n e) = true at htrue
    rw [hp'_f] at htrue
    cases htrue
  have hnot_inj : ¬ Function.Injective (fun a : Fin k => col (f a)) := by
    intro hinj
    have hcard_eq : (Finset.image (fun a : Fin k => col (f a)) Finset.univ).card =
        (Finset.univ : Finset (Fin k)).card :=
      Finset.card_image_of_injective Finset.univ hinj
    have hle : (Finset.image (fun a : Fin k => col (f a)) Finset.univ).card ≤ k - 1 := by
      calc (Finset.image (fun a : Fin k => col (f a)) Finset.univ).card
          ≤ (Finset.univ : Finset (Fin (k - 1))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = k - 1 := Finset.card_fin (k - 1)
    rw [Finset.card_fin] at hcard_eq
    omega
  have hex_pair : ∃ a b : Fin k, a ≠ b ∧ col (f a) = col (f b) := by
    by_contra hneg
    apply hnot_inj
    intro a b heq
    by_contra hne
    exact hneg ⟨a, b, hne, heq⟩
  obtain ⟨a, b, hab, hcol_eq⟩ := hex_pair
  have hf_ne : f a ≠ f b := fun h => hab (hf_inj h)
  have hedge := hf_edge a b hab
  have hne_sd : edgeSrc (edgeVar n (f a) (f b)) ≠ edgeDst (edgeVar n (f a) (f b)) := by
    rw [edgeSrc_edgeVar, edgeDst_edgeVar]; exact hf_ne
  have hcol_ne := hcol (edgeVar n (f a) (f b)) hedge hne_sd
  rw [edgeSrc_edgeVar, edgeDst_edgeVar] at hcol_ne
  exact hcol_ne hcol_eq

private theorem leaf_propTaut_of_not_colorable (n k : Nat)
    (g : Fin (n * n) → Bool)
    (hnocol : ¬ ∃ col : Fin n → Fin (k - 1),
      ∀ e : Fin (n * n), g e = true → edgeSrc e ≠ edgeDst e → col (edgeSrc e) ≠ col (edgeDst e)) :
    let hyps : List ModalForm :=
      ((List.finRange (n * n)).filter (fun e => g e)).map (fun e => .var (ccPVar n e))
    (ModalForm.impChain hyps (alphaColoringImp n k).toModalForm).isPropTaut = true := by
  intro hyps
  rw [ModalForm.isPropTaut_iff]
  intro ρ
  by_contra hf
  have hchain : (∀ δ ∈ hyps, δ.evalWithAtomVal ρ = true) ∧
      (alphaColoringImp n k).toModalForm.evalWithAtomVal ρ = false := by
    by_contra hneg
    apply hf
    rw [ModalForm.evalWithAtomVal_impChain]
    intro hhyps
    by_contra hAf
    apply hneg
    refine ⟨hhyps, ?_⟩
    cases h : (alphaColoringImp n k).toModalForm.evalWithAtomVal ρ with
    | true => exact absurd h hAf
    | false => rfl
  let val : Nat → Bool := fun v => ρ (.var v)
  have halpha_f : (alphaColoringImp n k).eval val = false := by
    have h1 := hchain.2
    rw [ModalForm.evalWithAtomVal_of_isBoxFree (alphaColoringImp_toModalForm_isBoxFree n k) ρ,
      classicalEval_impForm_toModalForm] at h1
    exact h1
  rw [alphaColoringImp] at halpha_f
  obtain ⟨hhyps_A, hv⟩ := eval_impForm_impChain_false_inv halpha_f
  have hv' : val ccVVar = false := hv
  have hex_col : ∀ i : Fin n, ∃ l : Fin (k - 1), val (ccQVar n k i l) = true := by
    intro i
    have htot := hhyps_A _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    by_contra hnone
    have hall_f : ∀ δ ∈ List.ofFn (fun l : Fin (k - 1) =>
        (ImpForm.var (ccQVar n k i l)).imp (.var ccVVar)), δ.eval val = true := by
      intro δ hδ
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hδ
      have hl : val (ccQVar n k i l) = false := by
        cases hqi : val (ccQVar n k i l) with
        | false => rfl
        | true => exact False.elim (hnone ⟨l, hqi⟩)
      simp [ImpForm.eval, hl]
    have hm : (impChain (List.ofFn (fun l : Fin (k - 1) =>
        (ImpForm.var (ccQVar n k i l)).imp (.var ccVVar))) (.var ccVVar)).eval val = false := by
      clear htot
      generalize List.ofFn (fun l : Fin (k - 1) =>
        (ImpForm.var (ccQVar n k i l)).imp (.var ccVVar)) = xs at hall_f ⊢
      induction xs with
      | nil => exact hv'
      | cons x xs ih =>
          simp only [impChain_cons, ImpForm.eval, hall_f x List.mem_cons_self,
            ih (fun y hy => hall_f y (List.mem_cons_of_mem _ hy))]
          rfl
    rw [htot] at hm
    cases hm
  choose col hcol_true using hex_col
  apply hnocol
  refine ⟨col, fun e hge hne => ?_⟩
  intro hcol_eq
  have hmem : (ImpForm.var (ccQVar n k (edgeSrc e) (col (edgeSrc e)))).imp
      ((ImpForm.var (ccQVar n k (edgeDst e) (col (edgeSrc e)))).imp
        ((ImpForm.var (ccPVar n e)).imp (.var ccVVar))) ∈ colorEdgeHyps n k := by
    rw [colorEdgeHyps, List.mem_flatMap]
    refine ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, decide_eq_true hne⟩, List.mem_map.mpr ?_⟩
    exact ⟨col (edgeSrc e), List.mem_finRange _, rfl⟩
  have hev := hhyps_A _ (List.mem_append_right _ hmem)
  have hq1 := hcol_true (edgeSrc e)
  have hq2 := hcol_true (edgeDst e)
  rw [← hcol_eq] at hq2
  have hp_mem : ModalForm.var (ccPVar n e) ∈ hyps :=
    List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_finRange e, hge⟩, rfl⟩
  have hp_t : val (ccPVar n e) = true := hchain.1 _ hp_mem
  simp only [ImpForm.eval, hq1, hq2, hp_t, hv'] at hev
  cases hev

private theorem modalCliqueColor_branch_provable (n k : Nat) (hk : 1 ≤ k) :
    ∀ (esRem : List (Fin (n * n))) (esDone : List (Fin (n * n) × Bool)),
      (∀ e : Fin (n * n), e ∈ esRem ∨ ∃ b : Bool, (e, b) ∈ esDone) →
      Nonempty (KFrege [] (ModalForm.impChain (modalLeafHyps n esDone ++ modalRemHyps n esRem)
        (.or (.box (alphaColoringImp n k).toModalForm)
          (.box (betaCliqueImp n k).toModalForm))))
  | [], esDone, hcov => by
      have hcov' : ∀ e : Fin (n * n), ∃ b : Bool, (e, b) ∈ esDone := fun e => by
        rcases hcov e with hm | hb
        · cases hm
        · exact hb
      let g := leafEdgeGraph n esDone
      by_cases hcol : ∃ col : Fin n → Fin (k - 1),
          ∀ e : Fin (n * n), g e = true → edgeSrc e ≠ edgeDst e →
            col (edgeSrc e) ≠ col (edgeDst e)
      · obtain ⟨col, hcol_ok⟩ := hcol
        let hyps : List ModalForm :=
          ((List.finRange (n * n)).filter (fun e => !g e)).map (fun e => .var (ccP'Var n e))
        let p_base : KFrege [] (ModalForm.impChain hyps (betaCliqueImp n k).toModalForm) :=
          mfPropTaut .K [] (leaf_propTaut_of_colorable n k hk g col hcol_ok)
        obtain ⟨p_box⟩ := kFrege_box_impChain p_base
        have hsub : ∀ φ ∈ hyps.map ModalForm.box,
            φ ∈ modalLeafHyps n esDone ++ modalRemHyps n [] := by
          intro φ hφ
          apply List.mem_append_left
          rw [List.mem_map] at hφ
          obtain ⟨ψ, hψ, rfl⟩ := hφ
          rw [List.mem_map] at hψ
          obtain ⟨e, he, rfl⟩ := hψ
          have hgf : g e = false := by
            have hf := (List.mem_filter.mp he).2
            cases hge : g e with
            | false => rfl
            | true => simp [hge] at hf
          exact leafEdgeGraph_false_mem hcov' hgf
        exact ⟨kFrege_impChain_weaken_to_disj hsub (Or.inr rfl) p_box⟩
      · let hyps : List ModalForm :=
          ((List.finRange (n * n)).filter (fun e => g e)).map (fun e => .var (ccPVar n e))
        let p_base : KFrege [] (ModalForm.impChain hyps (alphaColoringImp n k).toModalForm) :=
          mfPropTaut .K [] (leaf_propTaut_of_not_colorable n k g hcol)
        obtain ⟨p_box⟩ := kFrege_box_impChain p_base
        have hsub : ∀ φ ∈ hyps.map ModalForm.box,
            φ ∈ modalLeafHyps n esDone ++ modalRemHyps n [] := by
          intro φ hφ
          apply List.mem_append_left
          rw [List.mem_map] at hφ
          obtain ⟨ψ, hψ, rfl⟩ := hφ
          rw [List.mem_map] at hψ
          obtain ⟨e, he, rfl⟩ := hψ
          exact leafEdgeGraph_true_mem (List.mem_filter.mp he).2
        exact ⟨kFrege_impChain_weaken_to_disj hsub (Or.inl rfl) p_box⟩
  | e :: esRest, esDone, hcov => by
      have hcovT : ∀ x : Fin (n * n), x ∈ esRest ∨ ∃ b : Bool, (x, b) ∈ esDone ++ [(e, true)] := by
        intro x
        rcases hcov x with hx | ⟨b, hb⟩
        · rcases List.mem_cons.mp hx with rfl | hrest
          · exact Or.inr ⟨true, List.mem_append_right _ List.mem_cons_self⟩
          · exact Or.inl hrest
        · exact Or.inr ⟨b, List.mem_append_left _ hb⟩
      have hcovF : ∀ x : Fin (n * n), x ∈ esRest ∨ ∃ b : Bool, (x, b) ∈ esDone ++ [(e, false)] := by
        intro x
        rcases hcov x with hx | ⟨b, hb⟩
        · rcases List.mem_cons.mp hx with rfl | hrest
          · exact Or.inr ⟨false, List.mem_append_right _ List.mem_cons_self⟩
          · exact Or.inl hrest
        · exact Or.inr ⟨b, List.mem_append_left _ hb⟩
      obtain ⟨pT⟩ := modalCliqueColor_branch_provable n k hk esRest (esDone ++ [(e, true)]) hcovT
      obtain ⟨pF⟩ := modalCliqueColor_branch_provable n k hk esRest (esDone ++ [(e, false)]) hcovF
      have heqT : modalLeafHyps n (esDone ++ [(e, true)]) ++ modalRemHyps n esRest =
          modalLeafHyps n esDone ++ ModalForm.box (.var (ccPVar n e)) :: modalRemHyps n esRest := by
        simp [modalLeafHyps, List.append_assoc]
      have heqF : modalLeafHyps n (esDone ++ [(e, false)]) ++ modalRemHyps n esRest =
          modalLeafHyps n esDone ++ ModalForm.box (.var (ccP'Var n e)) :: modalRemHyps n esRest := by
        simp [modalLeafHyps, List.append_assoc]
      have heqM : modalLeafHyps n esDone ++ modalRemHyps n (e :: esRest) =
          modalLeafHyps n esDone ++
            (.or (.box (.var (ccPVar n e))) (.box (.var (ccP'Var n e))) :: modalRemHyps n esRest) := by
        simp [modalRemHyps]
      rw [heqM]
      exact ⟨kFrege_impChain_or_intro (modalLeafHyps n esDone) (modalRemHyps n esRest)
        (.box (.var (ccPVar n e))) (.box (.var (ccP'Var n e))) _
        (heqT ▸ pT) (heqF ▸ pF)⟩

/-- **Constructive `K-Frege` Provability of `modalCliqueColor n k`:**
for every `n` and `1 ≤ k`, `modalCliqueColor n k` admits a `K-Frege` derivation from `[]`. -/
theorem modalCliqueColor_kFrege_provable (n k : Nat) (hk : 1 ≤ k) :
    Nonempty (KFrege [] (modalCliqueColor n k)) := by
  obtain ⟨π⟩ := modalCliqueColor_branch_provable n k hk (List.finRange (n * n)) []
    (fun e => Or.inl (List.mem_finRange e))
  have heq : ModalForm.impChain (modalLeafHyps n [] ++ modalRemHyps n (List.finRange (n * n)))
      (.or (.box (alphaColoringImp n k).toModalForm) (.box (betaCliqueImp n k).toModalForm)) =
      modalCliqueColor n k := by
    dsimp only [modalCliqueColor, modalSplitGoal, modalSplitHyps, modalLeafHyps, modalRemHyps]
    rw [List.map_nil, List.nil_append, List.ofFn_eq_map]
  exact ⟨heq ▸ π⟩

/-- **Universal `K` Kripke Validity of `modalCliqueColor n k`:**
valid in every `FinKripkeModel` and every general `KripkeModel` (hence valid in `K`, `K4`, `S4`,
and `GL`). -/
theorem modalCliqueColor_valid_K (n k : Nat) (hk : 1 ≤ k) :
    (∀ (M : FinKripkeModel) (w : Fin M.frame.numWorlds),
      evalModalBool M w (modalCliqueColor n k) = true) ∧
    (∀ (M : KripkeModel) (w : M.frame.World), forces M w (modalCliqueColor n k)) := by
  obtain ⟨π⟩ := modalCliqueColor_kFrege_provable n k hk
  exact
    ⟨fun M w => kFrege_fin_sound π M w (fun _ h => False.elim (List.not_mem_nil h)),
     fun M w => kFrege_sound π M w (fun _ h => False.elim (List.not_mem_nil h))⟩

/-! ## Section 3: Unconditional `2^{Ω(n^{1/8})}` Lower Bounds (`K`, `K4`, `GL`) -/

private theorem modalCliqueColor_separates {n k : Nat} (hk : 1 ≤ k)
    (C : MonotoneCircuit (n * n))
    (h0 : ∀ (a : Assignment (n * n)) (v : Nat → Bool),
      (∀ e : Fin (n * n), v (ccPVar n e) = a e) →
      (alphaColoringImp n k).toModalForm.classicalEval v = false → C.eval a = false)
    (h1 : ∀ (a : Assignment (n * n)) (v : Nat → Bool),
      (∀ e : Fin (n * n), v (ccP'Var n e) = !(a e)) →
      (betaCliqueImp n k).toModalForm.classicalEval v = false → C.eval a = true) :
    SeparatesCliqueColoring n k C := by
  refine separatesCliqueColoring_of_interpolator hk C (fun a v hv hAv => ?_) (fun a v hv hBv => ?_)
  · apply h0 a v hv
    rw [classicalEval_impForm_toModalForm]
    exact hAv
  · apply h1 a v hv
    rw [classicalEval_impForm_toModalForm]
    exact hBv

/-- **Exponential Line Lower Bound for `GL-Frege`:**
for `t ≥ 2`, `n ≥ 256 * t^8`, and `k = t^2 + 1`, every `GL-Frege` proof of `modalCliqueColor n k`
satisfies `2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4`. -/
theorem glFrege_exponential_line_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : GLFrege [] (modalCliqueColor n (t ^ 2 + 1))) :
    2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4 := by
  have hk : 1 ≤ t ^ 2 + 1 := by omega
  obtain ⟨C, _, hsz, h0, h1⟩ := glFrege_monotone_interpolation (ccPVar n) (ccP'Var n)
    (ccPVar_injective n) (ccPVar_ne_ccP'Var n)
    (alphaColoringImp n (t ^ 2 + 1)).toModalForm
    (betaCliqueImp n (t ^ 2 + 1)).toModalForm
    (alphaColoringImp_toModalForm_isBoxFree n (t ^ 2 + 1))
    (betaCliqueImp_toModalForm_isBoxFree n (t ^ 2 + 1))
    (alphaColoringImp_toModalForm_vars_disjoint n (t ^ 2 + 1))
    (betaCliqueImp_toModalForm_vars_disjoint n (t ^ 2 + 1)) π
  exact Nat.le_trans
    (razborov_alon_boppana_exp_bound ht hn (modalCliqueColor_separates hk C h0 h1)) hsz

/-- **Exponential Line Lower Bound for `K4-Frege`:**
for `t ≥ 2`, `n ≥ 256 * t^8`, and `k = t^2 + 1`, every `K4-Frege` proof of `modalCliqueColor n k`
satisfies `2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4`. -/
theorem k4Frege_exponential_line_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : K4Frege [] (modalCliqueColor n (t ^ 2 + 1))) :
    2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4 :=
  glFrege_exponential_line_lower_bound ht hn (k4Frege_to_glFrege π)

/-- **Exponential Line Lower Bound for `K-Frege`:**
for `t ≥ 2`, `n ≥ 256 * t^8`, and `k = t^2 + 1`, every `K-Frege` proof of `modalCliqueColor n k`
satisfies `2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4`. -/
theorem kFrege_exponential_line_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : KFrege [] (modalCliqueColor n (t ^ 2 + 1))) :
    2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4 :=
  glFrege_exponential_line_lower_bound ht hn (kFrege_to_glFrege π)

private theorem no_polysize_modal_core (L : ModalLogic)
    (hLB : ∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ π : ModalFrege L [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4) :
    ¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : ModalFrege L [] φ, π.lines ≤ C * φ.size ^ d := by
  rintro ⟨C, d, hpoly⟩
  let A := 32 * (C * (32 * (260 ^ 4)) ^ d + 1) ^ 3 + 4
  let E := 3 * (32 * d)
  obtain ⟨t, ht, hgap⟩ := exists_pow2_gt_mul_pow A E
  let n := 256 * t ^ 8
  let k := t ^ 2 + 1
  have hk : 1 ≤ k := by omega
  have hval := (modalCliqueColor_valid_K n k hk).2
  obtain ⟨π, hlines⟩ := hpoly (modalCliqueColor n k) hval
  have hlb := hLB ht (Nat.le_refl n) π
  have ht1 : 1 ≤ t := by omega
  have ht2_8 : t ^ 2 + 1 ≤ t ^ 8 := by
    have h2 : 2 ≤ t ^ 2 := by nlinarith
    have h4 : t ^ 2 * t ^ 2 ≤ t ^ 8 := by
      have hp : t ^ 4 ≤ t ^ 8 := Nat.pow_le_pow_right ht1 (by omega)
      calc t ^ 2 * t ^ 2 = t ^ 4 := by ring
        _ ≤ t ^ 8 := hp
    nlinarith
  have hm_le : n + k + 2 ≤ 260 * t ^ 8 := by
    dsimp only [n, k]
    have h1t8 : 1 ≤ t ^ 8 := Nat.one_le_pow 8 t ht1
    omega
  have hphi_le : (modalCliqueColor n k).size ≤ 32 * (260 ^ 4) * t ^ 32 := by
    calc (modalCliqueColor n k).size
        ≤ 32 * (n + k + 2) ^ 4 := modalCliqueColor_size_le n k
      _ ≤ 32 * (260 * t ^ 8) ^ 4 := by gcongr
      _ = 32 * (260 ^ 4) * t ^ 32 := by ring
  have hpowd : (modalCliqueColor n k).size ^ d ≤ (32 * (260 ^ 4)) ^ d * t ^ (32 * d) := by
    calc (modalCliqueColor n k).size ^ d
        ≤ (32 * (260 ^ 4) * t ^ 32) ^ d := Nat.pow_le_pow_left hphi_le d
      _ = (32 * (260 ^ 4)) ^ d * t ^ (32 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  have hbase_le : π.lines + 1 ≤ (C * (32 * (260 ^ 4)) ^ d + 1) * t ^ (32 * d) := by
    have h1t : 1 ≤ t ^ (32 * d) := Nat.one_le_pow _ _ ht1
    calc π.lines + 1
        ≤ C * (modalCliqueColor n k).size ^ d + 1 := Nat.add_le_add_right hlines 1
      _ ≤ C * ((32 * (260 ^ 4)) ^ d * t ^ (32 * d)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left C hpowd) 1
      _ ≤ C * ((32 * (260 ^ 4)) ^ d * t ^ (32 * d)) + t ^ (32 * d) :=
          Nat.add_le_add_left h1t _
      _ = (C * (32 * (260 ^ 4)) ^ d + 1) * t ^ (32 * d) := by ring
  have hcube : 32 * (π.lines + 1) ^ 3 + 4 ≤ A * t ^ E := by
    have h1E : 1 ≤ t ^ E := Nat.one_le_pow _ _ ht1
    have h4le : 4 ≤ 4 * t ^ E := by omega
    have hmul3 : ((C * (32 * (260 ^ 4)) ^ d + 1) * t ^ (32 * d)) ^ 3 =
        (C * (32 * (260 ^ 4)) ^ d + 1) ^ 3 * t ^ E := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      dsimp only [E]
      rw [Nat.mul_comm (32 * d) 3]
    calc 32 * (π.lines + 1) ^ 3 + 4
        ≤ 32 * ((C * (32 * (260 ^ 4)) ^ d + 1) ^ 3 * t ^ E) + 4 := by
          rw [← hmul3]; gcongr
      _ ≤ 32 * (C * (32 * (260 ^ 4)) ^ d + 1) ^ 3 * t ^ E + 4 * t ^ E := by
          calc 32 * ((C * (32 * (260 ^ 4)) ^ d + 1) ^ 3 * t ^ E) + 4
              = 32 * (C * (32 * (260 ^ 4)) ^ d + 1) ^ 3 * t ^ E + 4 := by ring
            _ ≤ 32 * (C * (32 * (260 ^ 4)) ^ d + 1) ^ 3 * t ^ E + 4 * t ^ E :=
                Nat.add_le_add_left h4le _
      _ = A * t ^ E := by dsimp only [A]; ring
  omega

/-- **Refutation of Polynomial-Size `GL-Frege`:**
no constants `C d` bound the line count of `GL-Frege` proofs of all `K`-valid modal formulas. -/
theorem no_polysize_glFrege_proofs :
    ¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : GLFrege [] φ, π.lines ≤ C * φ.size ^ d :=
  no_polysize_modal_core .GL (fun ht hn π => glFrege_exponential_line_lower_bound ht hn π)

/-- **Refutation of Polynomial-Size `K4-Frege`:**
no constants `C d` bound the line count of `K4-Frege` proofs of all `K`-valid modal formulas. -/
theorem no_polysize_k4Frege_proofs :
    ¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : K4Frege [] φ, π.lines ≤ C * φ.size ^ d :=
  no_polysize_modal_core .K4 (fun ht hn π => k4Frege_exponential_line_lower_bound ht hn π)

/-- **Refutation of Polynomial-Size `K-Frege`:**
no constants `C d` bound the line count of `K-Frege` proofs of all `K`-valid modal formulas. -/
theorem no_polysize_kFrege_proofs :
    ¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : KFrege [] φ, π.lines ≤ C * φ.size ^ d :=
  no_polysize_modal_core .K (fun ht hn π => kFrege_exponential_line_lower_bound ht hn π)

/-! ## Section 4: Classical Collapse Speedup via Box Erasure (`dropBox`) -/

private def classicalAxiomSubst (σ : Nat → IPCForm) : ClassicalAxiom → ClassicalAxiom
  | .ipc a => .ipc (a.subst σ)
  | .lem φ => .lem (φ.subst σ)

private theorem classicalAxiomSubst_formula (σ : Nat → IPCForm) (a : ClassicalAxiom) :
    (classicalAxiomSubst σ a).formula = a.formula.subst σ := by
  cases a with
  | ipc a => exact IPCAxiom.formula_subst σ a
  | lem φ => rfl

private def cfStepSubst (σ : Nat → IPCForm) : ClassicalFregeStep → ClassicalFregeStep
  | .ax a => .ax (classicalAxiomSubst σ a)
  | .hyp α => .hyp (α.subst σ)
  | .mp i j => .mp i j

private theorem cfRunSubst_inv (σ : Nat → IPCForm) (Γ : List IPCForm)
    (ss : List ClassicalFregeStep) :
    ∀ (prev : List IPCForm),
      cfStepsValid Γ prev ss = true →
      cfStepsValid (Γ.map (IPCForm.subst σ)) (prev.map (IPCForm.subst σ))
        (ss.map (cfStepSubst σ)) = true ∧
      cfRun (prev.map (IPCForm.subst σ)) (ss.map (cfStepSubst σ)) =
        (cfRun prev ss).map (IPCForm.subst σ) := by
  induction ss with
  | nil => intro prev _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro prev hv
      rw [cfStepsValid, Bool.and_eq_true] at hv
      have hs_pair : (cfStepSubst σ s).isValid (Γ.map (IPCForm.subst σ))
          (prev.map (IPCForm.subst σ)) = true ∧
          (cfStepSubst σ s).formula (prev.map (IPCForm.subst σ)) =
            (s.formula prev).subst σ := by
        cases s with
        | ax a =>
            refine ⟨rfl, ?_⟩
            dsimp only [cfStepSubst, ClassicalFregeStep.formula]
            exact classicalAxiomSubst_formula σ a
        | hyp α =>
            simp only [ClassicalFregeStep.isValid, decide_eq_true_eq] at hv
            refine ⟨?_, rfl⟩
            simp only [cfStepSubst, ClassicalFregeStep.isValid, decide_eq_true_eq]
            exact List.mem_map.mpr ⟨α, hv.1, rfl⟩
        | mp i j =>
            have hs := hv.1
            simp only [ClassicalFregeStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
            rcases hs with ⟨⟨hi, hj⟩, hm⟩
            cases hpi : prev.getD i .bot with
            | var _ => rw [hpi] at hm; cases hm
            | bot => rw [hpi] at hm; cases hm
            | conj _ _ => rw [hpi] at hm; cases hm
            | disj _ _ => rw [hpi] at hm; cases hm
            | imp α β =>
                have hpi' : prev[i]'hi = .imp α β := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hpi
                rw [hpi] at hm
                have hpj' : prev[j]'hj = α := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
                    of_decide_eq_true hm
                have hm_i : (prev.map (IPCForm.subst σ)).getD i .bot =
                    .imp (α.subst σ) (β.subst σ) := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, hpi']
                  rfl
                have hm_j : (prev.map (IPCForm.subst σ)).getD j .bot = α.subst σ := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, hpj']
                refine ⟨?_, ?_⟩
                · simp only [cfStepSubst, ClassicalFregeStep.isValid, List.length_map,
                    Bool.and_eq_true, decide_eq_true_eq]
                  refine ⟨⟨hi, hj⟩, ?_⟩
                  rw [hm_i, hm_j]
                  simp
                · dsimp only [cfStepSubst, ClassicalFregeStep.formula]
                  rw [hm_i, hpi]
      have hnext : (prev.map (IPCForm.subst σ)) ++
          [(cfStepSubst σ s).formula (prev.map (IPCForm.subst σ))] =
          (prev ++ [s.formula prev]).map (IPCForm.subst σ) := by
        rw [List.map_append, List.map_singleton, hs_pair.2]
      obtain ⟨hrest_v, hrest_r⟩ := ih (prev ++ [s.formula prev]) hv.2
      rw [List.map_cons, cfStepsValid, Bool.and_eq_true, cfRun, cfRun, hnext]
      exact ⟨⟨hs_pair.1, hrest_v⟩, hrest_r⟩

private def cfSubst {Γ : List IPCForm} {goal : IPCForm} (σ : Nat → IPCForm)
    (π : ClassicalFrege Γ goal) :
    ClassicalFrege (Γ.map (IPCForm.subst σ)) (goal.subst σ) :=
  have hinv := cfRunSubst_inv σ Γ π.steps [] π.valid
  { steps := π.steps.map (cfStepSubst σ)
    valid := hinv.1
    nonempty := by intro h; apply π.nonempty; cases hsteps : π.steps <;> simp_all
    last_form := by
      have hlen : (π.steps.map (cfStepSubst σ)).length = π.steps.length := by simp
      have hrun' := hinv.2
      simp only [List.map_nil] at hrun'
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (cfRun [] π.steps).length := by
        rw [cfRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hlast := π.last_form
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlast
      rw [hlen, hrun', List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, hlast] }

private theorem cfSubst_lines {Γ : List IPCForm} {goal : IPCForm} (σ : Nat → IPCForm)
    (π : ClassicalFrege Γ goal) : (cfSubst σ π).lines = π.lines := by
  simp [cfSubst, ClassicalFrege.lines]

private theorem ipcForm_size_subst_le (σ : Nat → IPCForm) (B : Nat)
    (hB1 : 1 ≤ B) (hB : ∀ v, (σ v).size ≤ B) :
    ∀ φ : IPCForm, (φ.subst σ).size ≤ B * φ.size
  | .var v => by
      have h := hB v
      simp only [IPCForm.subst, IPCForm.size, Nat.mul_one]
      exact h
  | .bot => by
      simp only [IPCForm.subst, IPCForm.size, Nat.mul_one]
      exact hB1
  | .imp α β => by
      have ha := ipcForm_size_subst_le σ B hB1 hB α
      have hb := ipcForm_size_subst_le σ B hB1 hB β
      simp only [IPCForm.subst, IPCForm.size]
      nlinarith
  | .conj α β => by
      have ha := ipcForm_size_subst_le σ B hB1 hB α
      have hb := ipcForm_size_subst_le σ B hB1 hB β
      simp only [IPCForm.subst, IPCForm.size]
      nlinarith
  | .disj α β => by
      have ha := ipcForm_size_subst_le σ B hB1 hB α
      have hb := ipcForm_size_subst_le σ B hB1 hB β
      simp only [IPCForm.subst, IPCForm.size]
      nlinarith

private theorem cfSubst_maxSize {Γ : List IPCForm} {goal : IPCForm} (σ : Nat → IPCForm)
    (B M : Nat) (hB1 : 1 ≤ B) (hB : ∀ v, (σ v).size ≤ B)
    (π : ClassicalFrege Γ goal) (hM : cfMaxSizeBound π M) :
    cfMaxSizeBound (cfSubst σ π) (B * M) := by
  intro φ hφ
  dsimp only [cfSubst] at hφ
  have hinv := (cfRunSubst_inv σ Γ π.steps [] π.valid).2
  simp only [List.map_nil] at hinv
  rw [hinv, List.mem_map] at hφ
  obtain ⟨ψ, hψ, rfl⟩ := hφ
  exact Nat.le_trans (ipcForm_size_subst_le σ B hB1 hB ψ) (Nat.mul_le_mul_left B (hM ψ hψ))

private theorem cfMaxSizeBound_of_symbolSize {Γ : List IPCForm} {goal : IPCForm}
    (π : ClassicalFrege Γ goal) : cfMaxSizeBound π π.symbolSize := by
  intro φ hφ
  dsimp only [ClassicalFrege.symbolSize]
  generalize cfRun [] π.steps = xs at hφ
  induction xs with
  | nil => cases hφ
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hφ with rfl | hrest
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih hrest) (Nat.le_add_left _ _)

private theorem cfCast_lines {Γ : List IPCForm} {g₁ g₂ : IPCForm} (h : g₁ = g₂)
    (q : ClassicalFrege Γ g₁) : (h ▸ q).lines = q.lines := by
  subst h; rfl

private theorem cfCast_maxSize {Γ : List IPCForm} {g₁ g₂ : IPCForm} (h : g₁ = g₂)
    (q : ClassicalFrege Γ g₁) {M : Nat} (hq : cfMaxSizeBound q M) :
    cfMaxSizeBound (h ▸ q) M := by
  subst h; exact hq

private theorem cfWeaken_lines {Γ Γ' : List IPCForm} (hsub : ∀ α ∈ Γ, α ∈ Γ')
    {goal : IPCForm} (q : ClassicalFrege Γ goal) : (q.weaken hsub).lines = q.lines := rfl

private def cfPrecompImp (X Y Z : IPCForm) (p : ClassicalFrege [] (.imp Y X)) :
    ClassicalFrege [] (.imp (.imp X Z) (.imp Y Z)) :=
  let h0 : ClassicalFrege [.imp X Z] (.imp X Z) := cfHyp List.mem_cons_self
  let pw : ClassicalFrege [.imp X Z] (.imp Y X) :=
    ClassicalFrege.weaken (fun _ h => False.elim (List.not_mem_nil h)) p
  ClassicalFrege.weaken (fun _ h => False.elim (List.not_mem_nil h))
    (cfDeduction (cfSyll pw h0))

private theorem cfPrecompImp_lines (X Y Z : IPCForm) (p : ClassicalFrege [] (.imp Y X)) :
    (cfPrecompImp X Y Z p).lines ≤ 5 * p.lines + 30 := by
  dsimp only [cfPrecompImp]
  rw [cfWeaken_lines]
  let inner := cfSyll
    (ClassicalFrege.weaken (fun _ h => False.elim (List.not_mem_nil h)) p)
    (cfHyp (List.mem_cons_self : IPCForm.imp X Z ∈ [IPCForm.imp X Z]))
  have h1 : inner.lines = p.lines + 6 := by
    dsimp only [inner]
    rw [cfSyll_lines, cfWeaken_lines]
    simp [cfHyp, ClassicalFrege.lines]
  have d := cfDeduction_lines_le inner
  change (cfDeduction inner).lines ≤ 5 * p.lines + 30
  omega

private theorem cfPrecompImp_maxSize (X Y Z : IPCForm)
    (p : ClassicalFrege [] (.imp Y X)) {M : Nat} (hp : cfMaxSizeBound p M) :
    cfMaxSizeBound (cfPrecompImp X Y Z p) (20 * (X.size + Y.size + Z.size + M + 8)) := by
  dsimp only [cfPrecompImp]
  have hs : cfMaxSizeBound (cfSyll
      (ClassicalFrege.weaken (fun _ h => False.elim (List.not_mem_nil h)) p)
      (cfHyp (List.mem_cons_self : IPCForm.imp X Z ∈ [IPCForm.imp X Z])))
      (3 * Y.size + 2 * X.size + 2 * Z.size + M + 8) := by
    refine cfSyll_maxSize (cfWeaken_maxSize _ (cfMaxSizeBound.mono (by omega) hp))
      (cfHyp_maxSize _ (by simp [IPCForm.size]; omega)) (by omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le hs ?_)
  simp [IPCForm.size]
  omega

private def cfLiftImpList (αs : List IPCForm) {β γ : IPCForm}
    (p : ClassicalFrege [] (.imp β γ)) :
    ClassicalFrege [] (.imp (αs.foldr IPCForm.imp β) (αs.foldr IPCForm.imp γ)) :=
  match αs with
  | [] => p
  | α :: rest => cfLiftImpL α (cfLiftImpList rest p)

private theorem cfLiftImpList_lines :
    ∀ (αs : List IPCForm) {β γ : IPCForm} (p : ClassicalFrege [] (.imp β γ)),
      (cfLiftImpList αs p).lines = p.lines + 4 * αs.length
  | [], _, _, p => by simp [cfLiftImpList]
  | α :: rest, β, γ, p =>
      (cfLiftImpL_lines α (cfLiftImpList rest p)).trans (by
        rw [cfLiftImpList_lines rest p, List.length_cons, Nat.mul_succ]; omega)

private theorem ipcForm_size_foldr_imp_le :
    ∀ (αs : List IPCForm) (δ : IPCForm),
      (αs.foldr IPCForm.imp δ).size ≤ (αs.map (fun x => x.size + 1)).sum + δ.size
  | [], _ => by simp
  | α :: rest, δ => by
      have ih := ipcForm_size_foldr_imp_le rest δ
      simp only [List.foldr_cons, IPCForm.size, List.map_cons, List.sum_cons]
      omega

private theorem cfLiftImpList_maxSize :
    ∀ (αs : List IPCForm) {β γ : IPCForm} (p : ClassicalFrege [] (.imp β γ)) {M : Nat},
      cfMaxSizeBound p M →
      cfMaxSizeBound (cfLiftImpList αs p)
        (M + 4 * (αs.map (fun x => x.size + 1)).sum + 2 * β.size + 2 * γ.size + 7)
  | [], _, _, _, _, hp => cfMaxSizeBound.mono (by omega) hp
  | α :: rest, β, γ, p, M, hp => by
      have ih := cfLiftImpList_maxSize rest p hp
      have ih' : cfMaxSizeBound (cfLiftImpList rest p)
          (M + 4 * ((α :: rest).map (fun x => x.size + 1)).sum + 2 * β.size + 2 * γ.size + 7) :=
        cfMaxSizeBound.mono (by simp only [List.map_cons, List.sum_cons]; omega) ih
      refine cfLiftImpL_maxSize α ih' ?_
      have hb := ipcForm_size_foldr_imp_le rest β
      have hg := ipcForm_size_foldr_imp_le rest γ
      simp only [List.map_cons, List.sum_cons]
      omega

private def cfSwapChainHyp (pref : List IPCForm) (X Y : IPCForm) (suff : List IPCForm)
    (Z : IPCForm) (himp : ClassicalFrege [] (.imp Y X))
    (p : ClassicalFrege [] ((pref ++ X :: suff).foldr IPCForm.imp Z)) :
    ClassicalFrege [] ((pref ++ Y :: suff).foldr IPCForm.imp Z) :=
  let lift1 := cfPrecompImp X Y (suff.foldr IPCForm.imp Z) himp
  let lift2 := cfLiftImpList pref lift1
  have heq1 : pref.foldr IPCForm.imp (.imp X (suff.foldr IPCForm.imp Z)) =
      (pref ++ X :: suff).foldr IPCForm.imp Z := by
    simp [List.foldr_append]
  have heq2 : pref.foldr IPCForm.imp (.imp Y (suff.foldr IPCForm.imp Z)) =
      (pref ++ Y :: suff).foldr IPCForm.imp Z := by
    simp [List.foldr_append]
  heq2 ▸ cfMP lift2 (heq1 ▸ p)

private theorem cfSwapChainHyp_lines (pref : List IPCForm) (X Y : IPCForm)
    (suff : List IPCForm) (Z : IPCForm) (himp : ClassicalFrege [] (.imp Y X))
    (p : ClassicalFrege [] ((pref ++ X :: suff).foldr IPCForm.imp Z)) :
    (cfSwapChainHyp pref X Y suff Z himp p).lines ≤
      p.lines + 5 * himp.lines + 4 * pref.length + 31 := by
  dsimp only [cfSwapChainHyp]
  rw [cfCast_lines, cfMP_lines, cfLiftImpList_lines, cfCast_lines]
  have hp := cfPrecompImp_lines X Y (suff.foldr IPCForm.imp Z) himp
  omega

private theorem cfSwapChainHyp_maxSize (pref : List IPCForm) (X Y : IPCForm)
    (suff : List IPCForm) (Z : IPCForm) (himp : ClassicalFrege [] (.imp Y X))
    (p : ClassicalFrege [] ((pref ++ X :: suff).foldr IPCForm.imp Z))
    {Mp Mh : Nat} (hp : cfMaxSizeBound p Mp) (hh : cfMaxSizeBound himp Mh)
    (hle : 25 * (X.size + Y.size + Z.size + Mh +
      (pref.map (fun x => x.size + 1)).sum + (suff.map (fun x => x.size + 1)).sum + 8) ≤ Mp) :
    cfMaxSizeBound (cfSwapChainHyp pref X Y suff Z himp p) Mp := by
  dsimp only [cfSwapChainHyp]
  have hsuff := ipcForm_size_foldr_imp_le suff Z
  have hpre := cfPrecompImp_maxSize X Y (suff.foldr IPCForm.imp Z) himp hh
  have hlift := cfLiftImpList_maxSize pref (cfPrecompImp X Y (suff.foldr IPCForm.imp Z) himp) hpre
  have heq1 : pref.foldr IPCForm.imp (.imp X (suff.foldr IPCForm.imp Z)) =
      (pref ++ X :: suff).foldr IPCForm.imp Z := by simp [List.foldr_append]
  have heq2 : pref.foldr IPCForm.imp (.imp Y (suff.foldr IPCForm.imp Z)) =
      (pref ++ Y :: suff).foldr IPCForm.imp Z := by simp [List.foldr_append]
  refine cfCast_maxSize heq2 _ (cfMP_maxSize (cfMaxSizeBound.mono ?_ hlift) (cfCast_maxSize heq1.symm p hp))
  have h1 : (IPCForm.imp X (suff.foldr IPCForm.imp Z)).size ≤
      X.size + (suff.map (fun x => x.size + 1)).sum + Z.size + 1 := by
    simp only [IPCForm.size]; omega
  have h2 : (IPCForm.imp Y (suff.foldr IPCForm.imp Z)).size ≤
      Y.size + (suff.map (fun x => x.size + 1)).sum + Z.size + 1 := by
    simp only [IPCForm.size]; omega
  omega

private def cfDisjToCPS (a b U : IPCForm) :
    ClassicalFrege [] (.imp (.disj a b) (.imp (.imp a U) (.imp (.imp b U) U))) :=
  let d : IPCForm := .disj a b
  let f : IPCForm := .imp a U
  let g : IPCForm := .imp b U
  let dE : ClassicalFrege [g, f, d] (.imp f (.imp g (.imp d U))) :=
    cfAxiom [g, f, d] (.ipc (.disjE a b U))
  let inner : ClassicalFrege [g, f, d] U :=
    cfMP (cfMP (cfMP dE (cfHyp (List.mem_cons_of_mem _ List.mem_cons_self)))
      (cfHyp List.mem_cons_self)) (cfHyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  ClassicalFrege.weaken (fun _ h => False.elim (List.not_mem_nil h))
    (cfDeduction (cfDeduction (cfDeduction inner)))

private theorem cfDisjToCPS_lines (a b U : IPCForm) :
    (cfDisjToCPS a b U).lines ≤ 875 := by
  dsimp only [cfDisjToCPS]
  rw [cfWeaken_lines]
  let d : IPCForm := .disj a b
  let f : IPCForm := .imp a U
  let g : IPCForm := .imp b U
  let dE : ClassicalFrege [g, f, d] (.imp f (.imp g (.imp d U))) :=
    cfAxiom [g, f, d] (.ipc (.disjE a b U))
  let inner : ClassicalFrege [g, f, d] U :=
    cfMP (cfMP (cfMP dE (cfHyp (List.mem_cons_of_mem _ List.mem_cons_self)))
      (cfHyp List.mem_cons_self)) (cfHyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hin : inner.lines = 7 := by
    dsimp only [inner, dE, cfHyp, cfAxiom]
    simp [cfMP, ClassicalFrege.lines]
  have d1 := cfDeduction_lines_le inner
  have d2 := cfDeduction_lines_le (cfDeduction inner)
  have d3 := cfDeduction_lines_le (cfDeduction (cfDeduction inner))
  change (cfDeduction (cfDeduction (cfDeduction inner))).lines ≤ 875
  omega

private theorem cfDisjToCPS_maxSize (a b U : IPCForm) :
    cfMaxSizeBound (cfDisjToCPS a b U) (1200 * (a.size + b.size + U.size + 4)) := by
  dsimp only [cfDisjToCPS]
  let d : IPCForm := .disj a b
  let f : IPCForm := .imp a U
  let g : IPCForm := .imp b U
  let M₀ := 4 * (a.size + b.size + U.size + 4)
  have hin : cfMaxSizeBound
      (cfMP (cfMP (cfMP
          (cfAxiom [g, f, d] (.ipc (.disjE a b U)) :
            ClassicalFrege [g, f, d] (.imp f (.imp g (.imp d U))))
          (cfHyp (List.mem_cons_of_mem _ List.mem_cons_self)))
        (cfHyp List.mem_cons_self))
        (cfHyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) M₀ := by
    refine cfMP_maxSize (cfMP_maxSize (cfMP_maxSize (cfAxiom_maxSize _ _ ?_)
      (cfHyp_maxSize _ ?_)) (cfHyp_maxSize _ ?_)) (cfHyp_maxSize _ ?_)
    · simp [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size, M₀]; omega
    · simp [IPCForm.size, M₀]; omega
    · simp [IPCForm.size, M₀]; omega
    · simp [IPCForm.size, M₀]; omega
  have d1 := cfDeduction_maxSize_le hin (N := 5 * (g.size + M₀ + 4)) (by omega)
  have d2 := cfDeduction_maxSize_le d1 (N := 5 * (f.size + 5 * (g.size + M₀ + 4) + 4)) (by omega)
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le d2 ?_)
  simp only [f, g, IPCForm.size, M₀]
  omega

private def cfCPSContElim (A B : IPCForm) :
    ClassicalFrege [] (.imp (.imp (.imp A (.disj A B)) (.imp (.imp B (.disj A B)) (.disj A B)))
      (.disj A B)) :=
  let U := IPCForm.disj A B
  let h : IPCForm := .imp (.imp A U) (.imp (.imp B U) U)
  let iL : ClassicalFrege [h] (.imp A U) := cfAxiom [h] (.ipc (.disjIL A B))
  let iR : ClassicalFrege [h] (.imp B U) := cfAxiom [h] (.ipc (.disjIR A B))
  ClassicalFrege.weaken (fun _ hc => False.elim (List.not_mem_nil hc))
    (cfDeduction (cfMP (cfMP (cfHyp List.mem_cons_self) iL) iR))

private theorem cfCPSContElim_lines (A B : IPCForm) :
    (cfCPSContElim A B).lines ≤ 25 := by
  dsimp only [cfCPSContElim]
  rw [cfWeaken_lines]
  let U := IPCForm.disj A B
  let h : IPCForm := .imp (.imp A U) (.imp (.imp B U) U)
  let inner := cfMP (cfMP (cfHyp (List.mem_cons_self : h ∈ [h]))
    (cfAxiom [h] (.ipc (.disjIL A B)) : ClassicalFrege [h] (.imp A U)))
    (cfAxiom [h] (.ipc (.disjIR A B)) : ClassicalFrege [h] (.imp B U))
  have hin : inner.lines = 5 := by
    dsimp only [inner, cfHyp, cfAxiom]
    simp [cfMP, ClassicalFrege.lines]
  have d := cfDeduction_lines_le inner
  change (cfDeduction inner).lines ≤ 25
  omega

private theorem cfCPSContElim_maxSize (A B : IPCForm) :
    cfMaxSizeBound (cfCPSContElim A B) (60 * (A.size + B.size + 4)) := by
  dsimp only [cfCPSContElim]
  let U := IPCForm.disj A B
  let h : IPCForm := .imp (.imp A U) (.imp (.imp B U) U)
  let M₀ := 5 * (A.size + B.size + 4)
  have hin : cfMaxSizeBound
      (cfMP (cfMP (cfHyp (List.mem_cons_self : h ∈ [h]))
        (cfAxiom [h] (.ipc (.disjIL A B)) : ClassicalFrege [h] (.imp A U)))
        (cfAxiom [h] (.ipc (.disjIR A B)) : ClassicalFrege [h] (.imp B U))) M₀ := by
    refine cfMP_maxSize (cfMP_maxSize (cfHyp_maxSize _ ?_) (cfAxiom_maxSize _ _ ?_))
      (cfAxiom_maxSize _ _ ?_)
    · simp only [U, IPCForm.size, M₀]; omega
    · simp only [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size, M₀]; omega
    · simp only [ClassicalAxiom.formula, IPCAxiom.formula, IPCForm.size, M₀]; omega
  refine cfWeaken_maxSize _ (cfDeduction_maxSize_le hin ?_)
  simp only [IPCForm.size, M₀]
  omega

private theorem impForm_toIPCForm_subst (σ : Nat → IPCForm) :
    ∀ (φ : ImpForm), (∀ v ∈ φ.vars, σ v = .var v) → φ.toIPCForm.subst σ = φ.toIPCForm
  | .var v, h => h v List.mem_cons_self
  | .imp α β, h => by
      simp only [ImpForm.toIPCForm, IPCForm.subst]
      rw [impForm_toIPCForm_subst σ α (fun v hv => h v (List.mem_append_left _ hv)),
        impForm_toIPCForm_subst σ β (fun v hv => h v (List.mem_append_right _ hv))]

private theorem impForm_toIPCForm_foldr (Δ : List ImpForm) (γ : ImpForm) :
    (Δ.foldr ImpForm.imp γ).toIPCForm = (Δ.map ImpForm.toIPCForm).foldr IPCForm.imp γ.toIPCForm := by
  induction Δ with
  | nil => rfl
  | cons d ds ih => simp [ImpForm.toIPCForm, ih]

private theorem list_sum_map_le_const {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hB : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B :=
  list_sum_map_le_mul xs f xs.length B (Nat.le_refl _) hB

private def cfSwapHypList (U : IPCForm) :
    ∀ (prefPairs : List (Nat × Nat)) (remPairs : List (Nat × Nat)),
      ClassicalFrege []
        ((prefPairs.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)) ++
          remPairs.map (fun pr : Nat × Nat =>
            IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).foldr
          IPCForm.imp U) →
      ClassicalFrege []
        (((prefPairs ++ remPairs).map
          (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))).foldr IPCForm.imp U)
  | pref, [], π =>
      ClassicalFrege.castGoal (by simp) π
  | pref, (a, b) :: rest, π =>
      let heq0 : (pref.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)) ++
          ((a, b) :: rest).map (fun pr : Nat × Nat =>
            IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).foldr
          IPCForm.imp U =
          (pref.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)) ++
          IPCForm.imp (.imp (.var a) U) (.imp (.imp (.var b) U) U) ::
          rest.map (fun pr : Nat × Nat =>
            IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).foldr
          IPCForm.imp U := rfl
      let swapped := cfSwapChainHyp
        (pref.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)))
        (IPCForm.imp (.imp (.var a) U) (.imp (.imp (.var b) U) U))
        (IPCForm.disj (.var a) (.var b))
        (rest.map (fun pr : Nat × Nat =>
          IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U)))
        U (cfDisjToCPS (.var a) (.var b) U)
        (ClassicalFrege.castGoal heq0 π)
      have heq1 : (pref.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)) ++
          IPCForm.disj (.var a) (.var b) ::
          rest.map (fun pr : Nat × Nat =>
            IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).foldr
          IPCForm.imp U =
          ((pref ++ [(a, b)]).map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)) ++
          rest.map (fun pr : Nat × Nat =>
            IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).foldr
          IPCForm.imp U := by
        simp [List.map_append, List.append_assoc]
      have heq2 : (((pref ++ [(a, b)]) ++ rest).map
          (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))).foldr IPCForm.imp U =
          ((pref ++ (a, b) :: rest).map
            (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))).foldr IPCForm.imp U := by
        simp [List.append_assoc]
      ClassicalFrege.castGoal heq2
        (cfSwapHypList U (pref ++ [(a, b)]) rest (ClassicalFrege.castGoal heq1 swapped))

private theorem cfSwapHypList_lines (U : IPCForm) :
    ∀ (prefPairs : List (Nat × Nat)) (remPairs : List (Nat × Nat))
      (π : ClassicalFrege []
        ((prefPairs.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)) ++
          remPairs.map (fun pr : Nat × Nat =>
            IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).foldr
          IPCForm.imp U)),
      (cfSwapHypList U prefPairs remPairs π).lines ≤
        π.lines + remPairs.length * (4500 + 4 * (prefPairs.length + remPairs.length))
  | pref, [], π => by
      dsimp only [cfSwapHypList]
      rw [ClassicalFrege.lines_castGoal]
      omega
  | pref, (a, b) :: rest, π => by
      let prefF := pref.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))
      let restF := rest.map (fun pr : Nat × Nat =>
        IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))
      let heq0 : (prefF ++ ((a, b) :: rest).map (fun pr : Nat × Nat =>
          IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).foldr
          IPCForm.imp U =
          (prefF ++ IPCForm.imp (.imp (.var a) U) (.imp (.imp (.var b) U) U) :: restF).foldr
          IPCForm.imp U := rfl
      let swapped := cfSwapChainHyp prefF
        (IPCForm.imp (.imp (.var a) U) (.imp (.imp (.var b) U) U))
        (IPCForm.disj (.var a) (.var b)) restF U
        (cfDisjToCPS (.var a) (.var b) U) (ClassicalFrege.castGoal heq0 π)
      have heq1 : (prefF ++ IPCForm.disj (.var a) (.var b) :: restF).foldr IPCForm.imp U =
          ((pref ++ [(a, b)]).map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)) ++
          restF).foldr IPCForm.imp U := by
        simp [prefF, List.map_append, List.append_assoc]
      dsimp only [cfSwapHypList]
      rw [ClassicalFrege.lines_castGoal]
      have ih := cfSwapHypList_lines U (pref ++ [(a, b)]) rest (ClassicalFrege.castGoal heq1 swapped)
      have hcast1 : (ClassicalFrege.castGoal heq1 swapped).lines = swapped.lines :=
        ClassicalFrege.lines_castGoal heq1 swapped
      rw [hcast1] at ih
      have hs := cfSwapChainHyp_lines prefF
        (IPCForm.imp (.imp (.var a) U) (.imp (.imp (.var b) U) U))
        (IPCForm.disj (.var a) (.var b)) restF U
        (cfDisjToCPS (.var a) (.var b) U) (ClassicalFrege.castGoal heq0 π)
      have hd := cfDisjToCPS_lines (.var a) (.var b) U
      have hlen : prefF.length = pref.length := by simp [prefF]
      have hcast0 : (ClassicalFrege.castGoal heq0 π).lines = π.lines := rfl
      have hs' : swapped.lines ≤ π.lines + (4500 + 4 * (pref.length + ((a, b) :: rest).length)) := by
        change (cfSwapChainHyp prefF _ _ restF U _ _).lines ≤ _
        rw [hlen, hcast0] at hs
        have : ((a, b) :: rest).length = rest.length + 1 := rfl
        omega
      have htail : (pref ++ [(a, b)]).length + rest.length =
          pref.length + ((a, b) :: rest).length := by
        simp; omega
      have hsucc : ((a, b) :: rest).length * (4500 + 4 * (pref.length + ((a, b) :: rest).length)) =
          rest.length * (4500 + 4 * (pref.length + ((a, b) :: rest).length)) +
          (4500 + 4 * (pref.length + ((a, b) :: rest).length)) := by
        rw [List.length_cons, Nat.succ_mul]
      rw [htail] at ih
      refine Nat.le_trans ?_ (by
        calc swapped.lines + rest.length * (4500 + 4 * (pref.length + ((a, b) :: rest).length))
            ≤ (π.lines + (4500 + 4 * (pref.length + ((a, b) :: rest).length))) +
                rest.length * (4500 + 4 * (pref.length + ((a, b) :: rest).length)) :=
              Nat.add_le_add_right hs' _
          _ = π.lines + ((a, b) :: rest).length *
                (4500 + 4 * (pref.length + ((a, b) :: rest).length)) := by
              rw [hsucc]; omega)
      exact ih

private theorem cfSwapHypList_maxSize (U : IPCForm) (M : Nat) :
    ∀ (prefPairs : List (Nat × Nat)) (remPairs : List (Nat × Nat))
      (π : ClassicalFrege []
        ((prefPairs.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)) ++
          remPairs.map (fun pr : Nat × Nat =>
            IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).foldr
          IPCForm.imp U)),
      cfMaxSizeBound π M →
      50000 * ((prefPairs.length + remPairs.length + 1) * (U.size + 4)) ≤ M →
      cfMaxSizeBound (cfSwapHypList U prefPairs remPairs π) M
  | pref, [], π, hp, _ => by
      dsimp only [cfSwapHypList]
      exact cfCast_maxSize _ π hp
  | pref, (a, b) :: rest, π, hp, hM => by
      dsimp only [cfSwapHypList]
      refine cfCast_maxSize _ _ (cfSwapHypList_maxSize U M (pref ++ [(a, b)]) rest _ ?_ (by
        have hlen_eq : (pref ++ [(a, b)]).length + rest.length + 1 =
            pref.length + ((a, b) :: rest).length + 1 := by simp; omega
        rw [hlen_eq]
        exact hM))
      refine cfCast_maxSize _ _ (cfSwapChainHyp_maxSize
        (pref.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2)))
        (IPCForm.imp (.imp (.var a) U) (.imp (.imp (.var b) U) U))
        (IPCForm.disj (.var a) (.var b))
        (rest.map (fun pr : Nat × Nat =>
          IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U)))
        U (cfDisjToCPS (.var a) (.var b) U) (ClassicalFrege.castGoal rfl π)
        hp (cfDisjToCPS_maxSize (.var a) (.var b) U) ?_)
      have hsz_cps : (IPCForm.imp (.imp (.var a) U) (.imp (.imp (.var b) U) U)).size =
          3 * U.size + 6 := by simp [IPCForm.size]; omega
      have hsz_disj : (IPCForm.disj (.var a) (.var b)).size = 3 := rfl
      have hpref_sum : ((pref.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))).map
          (fun x => x.size + 1)).sum ≤ pref.length * 4 := by
        rw [List.map_map]
        refine list_sum_map_le_mul pref _ pref.length 4 (le_rfl) (fun pr _ => ?_)
        simp [IPCForm.size]
      have hrest_sum : ((rest.map (fun pr : Nat × Nat =>
          IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).map
          (fun x => x.size + 1)).sum ≤ rest.length * (3 * U.size + 7) := by
        rw [List.map_map]
        refine list_sum_map_le_mul rest _ rest.length (3 * U.size + 7) (le_rfl) (fun pr _ => ?_)
        simp [IPCForm.size]; omega
      have h1 : pref.length * 4 + rest.length * (3 * U.size + 7) ≤
          (pref.length + rest.length) * (3 * U.size + 7) := by
        have : pref.length * 4 ≤ pref.length * (3 * U.size + 7) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      have hmul : (pref.length + ((a, b) :: rest).length + 1) =
          pref.length + rest.length + 2 := by simp; omega
      have hsz_sum : (IPCForm.imp (.imp (.var a) U) (.imp (.imp (.var b) U) U)).size +
          (IPCForm.disj (.var a) (.var b)).size + U.size + 1200 * (1 + 1 + U.size + 4) +
          ((pref.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))).map
            (fun x => x.size + 1)).sum +
          ((rest.map (fun pr : Nat × Nat =>
            IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).map
            (fun x => x.size + 1)).sum + 8 ≤
          (1204 * U.size + 7217) + (pref.length + rest.length) * (3 * U.size + 7) := by
        omega
      have h_core : 25 * ((1204 * U.size + 7217) +
          (pref.length + rest.length) * (3 * U.size + 7)) ≤
          50000 * ((pref.length + ((a, b) :: rest).length + 1) * (U.size + 4)) := by
        rw [hmul]
        nlinarith
      exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left 25 (by
        simp only [IPCForm.size] at hsz_sum ⊢; exact hsz_sum)) h_core) hM

private theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem pow2_mul_pow2_eq (a b c : Nat) (h : a + b = c) : 2 ^ a * 2 ^ b = 2 ^ c := by
  subst h; rw [← Nat.pow_add]

private theorem pow2_mul_pow2_le (a b c : Nat) (h : a + b ≤ c) : 2 ^ a * 2 ^ b ≤ 2 ^ c := by
  rw [← Nat.pow_add]
  exact pow2_le_pow2 h

private theorem mul_mul_mul_swap (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  ac_rfl

private theorem elimLift_arith_helper (A_sz B_sz U_sz nn sum_cps ab_sz : Nat)
    (hsum : sum_cps ≤ nn * (3 * U_sz + 7))
    (hA : A_sz ≤ U_sz) (hB : B_sz ≤ U_sz) (hab : ab_sz ≤ 4 * U_sz + 5) :
    60 * (A_sz + B_sz + 4) + 4 * sum_cps + 2 * ab_sz + 2 * U_sz + 7 ≤
      300 * ((nn + 1) * (U_sz + 4)) := by
  nlinarith

private theorem dropBox_lines_arith (K nn prf1l prf2l prf3l prfl : Nat)
    (h1K : 1 ≤ K) (hnn : nn ≤ K ^ 2) (h1 : prf1l ≤ 2 ^ 260 * K ^ 80)
    (h2 : prf2l ≤ prf1l + 4 * nn + 26) (h3 : prf3l ≤ prf2l + nn * (4500 + 4 * nn))
    (hc : prfl = prf3l) :
    prfl ≤ 2 ^ 265 * K ^ 85 := by
  have hK_pow : ∀ a b : Nat, a ≤ b → K ^ a ≤ K ^ b := fun a b hab => Nat.pow_le_pow_right h1K hab
  have hpow2 : nn ≤ K ^ 85 := Nat.le_trans hnn (hK_pow 2 85 (by omega))
  have hpow4 : nn * nn ≤ K ^ 85 := by
    calc nn * nn ≤ K ^ 2 * K ^ 2 := Nat.mul_le_mul hnn hnn
      _ = K ^ 4 := by rw [← Nat.pow_add]
      _ ≤ K ^ 85 := hK_pow 4 85 (by omega)
  have hpow80 : K ^ 80 ≤ K ^ 85 := hK_pow 80 85 (by omega)
  have hmul_eq : nn * (4500 + 4 * nn) = 4500 * nn + 4 * (nn * nn) := by ring
  have hbig : prfl ≤ prf1l + (4504 * nn + 4 * (nn * nn) + 26) := by omega
  have h1K85 : 1 ≤ K ^ 85 := Nat.one_le_pow 85 K h1K
  have h26 : 26 ≤ 26 * K ^ 85 := by
    calc 26 = 26 * 1 := by ring
      _ ≤ 26 * K ^ 85 := Nat.mul_le_mul_left 26 h1K85
  have h2' : 4504 * nn + 4 * (nn * nn) + 26 ≤ 2 ^ 13 * K ^ 85 := by
    have h4534 : 4534 ≤ 2 ^ 13 := by decide
    calc 4504 * nn + 4 * (nn * nn) + 26
        ≤ 4504 * K ^ 85 + 4 * K ^ 85 + 26 * K ^ 85 := by
          exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4504 hpow2)
            (Nat.mul_le_mul_left 4 hpow4)) h26
      _ = 4534 * K ^ 85 := by ring
      _ ≤ 2 ^ 13 * K ^ 85 := Nat.mul_le_mul_right _ h4534
  have h1' : prf1l ≤ 2 ^ 260 * K ^ 85 := Nat.le_trans h1 (Nat.mul_le_mul_left _ hpow80)
  have hpow260 : 2 ^ 13 * K ^ 85 ≤ 2 ^ 260 * K ^ 85 :=
    Nat.mul_le_mul_right _ (pow2_le_pow2 (by decide : 13 ≤ 260))
  have hpow265 : 2 ^ 5 * 2 ^ 260 = 2 ^ 265 := pow2_mul_pow2_eq 5 260 265 (by decide)
  calc prfl ≤ prf1l + (4504 * nn + 4 * (nn * nn) + 26) := hbig
    _ ≤ 2 ^ 260 * K ^ 85 + 2 ^ 13 * K ^ 85 := Nat.add_le_add h1' h2'
    _ ≤ 2 ^ 260 * K ^ 85 + 2 ^ 260 * K ^ 85 := Nat.add_le_add_left hpow260 _
    _ = 2 * (2 ^ 260 * K ^ 85) := by rw [Nat.two_mul]
    _ ≤ 2 ^ 5 * (2 ^ 260 * K ^ 85) := Nat.mul_le_mul_right _ (by decide)
    _ = (2 ^ 5 * 2 ^ 260) * K ^ 85 := by rw [Nat.mul_assoc]
    _ = 2 ^ 265 * K ^ 85 := by rw [hpow265]

private theorem dropBox_K6_arith (K nn U_sz : Nat) (h1K : 1 ≤ K) (hnn : nn ≤ K ^ 2)
    (hU : U_sz ≤ 32 * K ^ 4) : (nn + 1) * (U_sz + 4) ≤ 72 * K ^ 6 := by
  have h1 : (nn + 1) * (U_sz + 4) ≤ (K ^ 2 + 1) * (32 * K ^ 4 + 4) :=
    Nat.mul_le_mul (Nat.add_le_add_right hnn 1) (Nat.add_le_add_right hU 4)
  have hK4_6 : K ^ 4 ≤ K ^ 6 := Nat.pow_le_pow_right h1K (by omega)
  have hK2_6 : K ^ 2 ≤ K ^ 6 := Nat.pow_le_pow_right h1K (by omega)
  have h1_K6 : 1 ≤ K ^ 6 := Nat.one_le_pow 6 K h1K
  calc (nn + 1) * (U_sz + 4)
      ≤ (K ^ 2 + 1) * (32 * K ^ 4 + 4) := h1
    _ = 32 * K ^ 6 + 4 * K ^ 2 + 32 * K ^ 4 + 4 := by ring
    _ ≤ 32 * K ^ 6 + 4 * K ^ 6 + 32 * K ^ 6 + 4 * K ^ 6 := by omega
    _ = 72 * K ^ 6 := by ring

/-- **Polynomial-Size `Classical-Frege` Proofs of Box-Erased `modalCliqueColor n k`:**
dropping all `□` operators from `modalCliqueColor n k` yields a classical propositional tautology
admitting a `ClassicalFrege` derivation of polynomial line count and polynomial symbol size. -/
theorem dropBox_modalCliqueColor_classicalFrege_poly_proof (n k : Nat) (hk : 1 ≤ k) :
    ∃ π : ClassicalFrege [] (modalCliqueColor n k).dropBox,
      π.lines ≤ 2 ^ 265 * (n + k + 2) ^ 85 ∧
      π.symbolSize ≤ 2 ^ 535 * (n + k + 2) ^ 172 := by
  obtain ⟨prf0, hlines0, hsym0⟩ := cliqueColorImp_classicalFrege_poly_proof n k hk
  let A : IPCForm := (alphaColoringImp n k).toIPCForm
  let B : IPCForm := (betaCliqueImp n k).toIPCForm
  let U : IPCForm := .disj A B
  let σ : Nat → IPCForm := fun v => if v = ccUVar then U else .var v
  let prf1 : ClassicalFrege ([] : List IPCForm) ((cliqueColorImp n k).toIPCForm.subst σ) :=
    cfSubst σ prf0
  have hU_sz : U.size ≤ 32 * (n + k + 2) ^ 4 := by
    have hm1 : (alphaColoringImp n k).toModalForm.size = A.size := by
      simp [ImpForm.toModalForm, A]
    have hm2 : (betaCliqueImp n k).toModalForm.size = B.size := by
      simp [ImpForm.toModalForm, B]
    have hsz_mc := modalCliqueColor_size_le n k
    have hU : U.size = 1 + A.size + B.size := rfl
    have hmc : (modalCliqueColor n k).size ≥ 3 + A.size + B.size := by
      dsimp only [modalCliqueColor, modalSplitGoal]
      rw [ModalForm.size_impChain]
      have hgsz : (ModalForm.or (.box (alphaColoringImp n k).toModalForm)
          (.box (betaCliqueImp n k).toModalForm)).size = 3 + A.size + B.size := by
        simp only [ModalForm.size, hm1, hm2]; omega
      omega
    omega
  have hK4_pos : 1 ≤ 32 * (n + k + 2) ^ 4 := by
    have h1 : 1 ≤ (n + k + 2) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    omega
  have hσ_B : ∀ v, (σ v).size ≤ 32 * (n + k + 2) ^ 4 := by
    intro v
    dsimp only [σ]
    split_ifs
    · exact hU_sz
    · simp only [IPCForm.size]; exact hK4_pos
  have hmax1 : cfMaxSizeBound prf1 (32 * (n + k + 2) ^ 4 * prf0.symbolSize) :=
    cfSubst_maxSize σ _ _ hK4_pos hσ_B prf0 (cfMaxSizeBound_of_symbolSize prf0)
  have hlines1 : prf1.lines ≤ 2 ^ 260 * (n + k + 2) ^ 80 := by
    dsimp only [prf1]; rw [cfSubst_lines]; exact hlines0
  let pairs : List (Nat × Nat) :=
    (List.finRange (n * n)).map (fun e => (ccPVar n e, ccP'Var n e))
  let cpsHyps : List IPCForm :=
    pairs.map (fun pr : Nat × Nat =>
      IPCForm.imp (IPCForm.imp (.var pr.1) U) (IPCForm.imp (IPCForm.imp (.var pr.2) U) U))
  let disjHyps : List IPCForm :=
    pairs.map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))
  have hsubst_goal : ((cliqueColorImp n k).toIPCForm).subst σ =
      cpsHyps.foldr IPCForm.imp (.imp (.imp A U) (.imp (.imp B U) U)) := by
    dsimp only [cliqueColorImp, impSplitGoal]
    rw [impForm_toIPCForm_foldr]
    have h1 : (List.map ImpForm.toIPCForm
        (List.ofFn (fun i : Fin (n * n) =>
          (ImpForm.var (ccPVar n i) |>.imp (.var ccUVar)).imp
            ((ImpForm.var (ccP'Var n i) |>.imp (.var ccUVar)).imp (.var ccUVar))))).foldr
        IPCForm.imp
        ((ImpForm.imp (alphaColoringImp n k) (.var ccUVar)).imp
          ((ImpForm.imp (betaCliqueImp n k) (.var ccUVar)).imp (.var ccUVar))).toIPCForm =
        (pairs.map (fun pr =>
          ((IPCForm.var pr.1).imp (.var ccUVar)).imp
            (((IPCForm.var pr.2).imp (.var ccUVar)).imp (.var ccUVar)))).foldr
        IPCForm.imp (.imp (.imp A (.var ccUVar)) (.imp (.imp B (.var ccUVar)) (.var ccUVar))) := by
      simp [pairs, List.ofFn_eq_map, List.map_map, ImpForm.toIPCForm, Function.comp_def, A, B]
    have hfold_subst : ∀ (xs : List IPCForm) (g : IPCForm),
        (xs.foldr IPCForm.imp g).subst σ = (xs.map (IPCForm.subst σ)).foldr IPCForm.imp (g.subst σ) := by
      intro xs g
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [IPCForm.subst, ih]
    rw [h1, hfold_subst]
    have hA_fix : A.subst σ = A := impForm_toIPCForm_subst σ _ (fun v hv => by
      dsimp only [σ]
      have hne : v ≠ ccUVar := fun h => (alphaColoringImp_vars_disjoint n k).1 (h ▸ hv)
      simp [hne])
    have hB_fix : B.subst σ = B := impForm_toIPCForm_subst σ _ (fun v hv => by
      dsimp only [σ]
      have hne : v ≠ ccUVar := fun h => (betaCliqueImp_vars_disjoint n k).1 (h ▸ hv)
      simp [hne])
    have hg_eq : (IPCForm.imp (.imp A (.var ccUVar))
        (.imp (.imp B (.var ccUVar)) (.var ccUVar))).subst σ =
        .imp (.imp A U) (.imp (.imp B U) U) := by
      simp only [IPCForm.subst, hA_fix, hB_fix]
      rfl
    have hm_eq : (pairs.map (fun pr =>
        ((IPCForm.var pr.1).imp (.var ccUVar)).imp
          (((IPCForm.var pr.2).imp (.var ccUVar)).imp (.var ccUVar)))).map
        (IPCForm.subst σ) = cpsHyps := by
      rw [List.map_map]
      refine List.map_congr_left (fun pr hpr => ?_)
      rw [List.mem_map] at hpr
      obtain ⟨e, _, rfl⟩ := hpr
      have hp1 : ccPVar n e ≠ ccUVar := by dsimp [ccPVar, ccUVar]; omega
      have hp2 : ccP'Var n e ≠ ccUVar := by dsimp [ccP'Var, ccUVar]; omega
      simp [σ, IPCForm.subst, hp1, hp2]
    rw [hg_eq, hm_eq]
  let prf1' : ClassicalFrege [] (cpsHyps.foldr IPCForm.imp (.imp (.imp A U) (.imp (.imp B U) U))) :=
    ClassicalFrege.castGoal hsubst_goal prf1
  let elimLift := cfLiftImpList cpsHyps (cfCPSContElim A B)
  let prf2 : ClassicalFrege [] (cpsHyps.foldr IPCForm.imp U) := cfMP elimLift prf1'
  have hcps_eq : cpsHyps.foldr IPCForm.imp U =
      ((([] : List (Nat × Nat)).map (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))) ++
        pairs.map (fun pr : Nat × Nat =>
          IPCForm.imp (.imp (.var pr.1) U) (.imp (.imp (.var pr.2) U) U))).foldr IPCForm.imp U :=
    rfl
  let prf3 : ClassicalFrege [] ((([] ++ pairs).map
      (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))).foldr IPCForm.imp U) :=
    cfSwapHypList U [] pairs (ClassicalFrege.castGoal hcps_eq prf2)
  have hgoal_eq : ((([] ++ pairs).map
      (fun pr : Nat × Nat => IPCForm.disj (.var pr.1) (.var pr.2))).foldr IPCForm.imp U) =
      (modalCliqueColor n k).dropBox := by
    have hdrop_chain : ∀ (xs : List ModalForm) (γ : ModalForm),
        (ModalForm.impChain xs γ).dropBox = (xs.map ModalForm.dropBox).foldr IPCForm.imp γ.dropBox := by
      intro xs γ
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ModalForm.impChain_cons, ModalForm.dropBox, ih]
    dsimp only [modalCliqueColor, modalSplitGoal, modalSplitHyps]
    rw [hdrop_chain]
    simp [pairs, List.ofFn_eq_map, List.map_map, ModalForm.dropBox, Function.comp_def,
      U, A, B, ImpForm.toModalForm, dropBox_ipcForm_toModalForm]
  let prf := ClassicalFrege.castGoal hgoal_eq prf3
  let K : Nat := n + k + 2
  have hK : 2 ≤ K := by omega
  have hnn_K : n * n ≤ K ^ 2 := by
    calc n * n ≤ K * K := Nat.mul_le_mul (by omega) (by omega)
      _ = K ^ 2 := by ring
  have h1K : 1 ≤ K := by omega
  have hK_pow : ∀ a b : Nat, a ≤ b → K ^ a ≤ K ^ b := fun a b hab => Nat.pow_le_pow_right h1K hab
  have hpairs_len : pairs.length = n * n := by simp [pairs]
  have h2_lines : prf2.lines ≤ prf1.lines + 4 * (n * n) + 26 := by
    dsimp only [prf2]
    rw [cfMP_lines]
    have helim_lines : elimLift.lines ≤ 25 + 4 * (n * n) := by
      dsimp only [elimLift]
      rw [cfLiftImpList_lines]
      have h1 := cfCPSContElim_lines A B
      have hlen : cpsHyps.length = n * n := by simp [cpsHyps, pairs]
      omega
    have hcast : prf1'.lines = prf1.lines := ClassicalFrege.lines_castGoal hsubst_goal prf1
    omega
  have h3_lines : prf3.lines ≤ prf2.lines + (n * n) * (4500 + 4 * (n * n)) := by
    have hsw := cfSwapHypList_lines U [] pairs (ClassicalFrege.castGoal hcps_eq prf2)
    have hlen : pairs.length = n * n := hpairs_len
    rw [List.length_nil, Nat.zero_add, hlen] at hsw
    exact hsw
  have hprf_lines : prf.lines ≤ 2 ^ 265 * K ^ 85 :=
    dropBox_lines_arith K (n * n) prf1.lines prf2.lines prf3.lines prf.lines h1K hnn_K
      hlines1 h2_lines h3_lines (ClassicalFrege.lines_castGoal hgoal_eq prf3)
  let Mbound : Nat := 2 ^ 267 * K ^ 85
  have h1_K85 : 1 ≤ K ^ 85 := Nat.one_le_pow 85 K h1K
  have hmax1_M : cfMaxSizeBound prf1 Mbound := by
    refine cfMaxSizeBound.mono ?_ hmax1
    have hmul32 : 32 * K ^ 4 * prf0.symbolSize ≤ 32 * K ^ 4 * (2 ^ 260 * K ^ 80) :=
      Nat.mul_le_mul_left _ hsym0
    have h32_eq : 32 * K ^ 4 * (2 ^ 260 * K ^ 80) = (2 ^ 5 * 2 ^ 260) * (K ^ 4 * K ^ 80) := by
      have : (32 : Nat) = 2 ^ 5 := rfl
      rw [this]; exact mul_mul_mul_swap (2 ^ 5) (K ^ 4) (2 ^ 260) (K ^ 80)
    have hpow265 : 2 ^ 5 * 2 ^ 260 ≤ 2 ^ 267 := pow2_mul_pow2_le 5 260 267 (by decide)
    have hpowK85 : K ^ 4 * K ^ 80 ≤ K ^ 85 := by
      rw [← Nat.pow_add]
      exact hK_pow 84 85 (by omega)
    exact Nat.le_trans hmul32 (by rw [h32_eq]; exact Nat.mul_le_mul hpow265 hpowK85)
  have hK6 : (n * n + 1) * (U.size + 4) ≤ 72 * K ^ 6 :=
    dropBox_K6_arith K (n * n) U.size h1K hnn_K hU_sz
  have helim_M : cfMaxSizeBound elimLift Mbound := by
    have hbase := cfCPSContElim_maxSize A B
    have hsum_cps : (cpsHyps.map (fun x => x.size + 1)).sum ≤ (n * n) * (3 * U.size + 7) := by
      refine list_sum_map_le_mul cpsHyps (fun x => x.size + 1) (n * n) (3 * U.size + 7)
        (by simp [cpsHyps, pairs]) (fun x hx => ?_)
      rw [List.mem_map] at hx
      obtain ⟨pr, _, rfl⟩ := hx
      simp [IPCForm.size]; omega
    have hlift := cfLiftImpList_maxSize cpsHyps (cfCPSContElim A B) hbase
    refine cfMaxSizeBound.mono ?_ hlift
    have hA_sz : A.size ≤ U.size := by simp [U, IPCForm.size]; omega
    have hB_sz : B.size ≤ U.size := by simp [U, IPCForm.size]
    have h_ab : (IPCForm.imp (.imp A U) (.imp (.imp B U) U)).size ≤ 4 * U.size + 5 := by
      simp [U, IPCForm.size]; omega
    have hK6_85 : K ^ 6 ≤ K ^ 85 := hK_pow 6 85 (by omega)
    have h2_267 : 2 ^ 15 ≤ 2 ^ 267 := pow2_le_pow2 (by decide : 15 ≤ 267)
    have h_small := elimLift_arith_helper A.size B.size U.size (n * n)
      (cpsHyps.map (fun x => x.size + 1)).sum
      (IPCForm.imp (.imp A U) (.imp (.imp B U) U)).size
      hsum_cps hA_sz hB_sz h_ab
    have h21600 : 21600 ≤ 2 ^ 15 := by decide
    have hprod_mul : 300 * (72 * K ^ 6) = 21600 * K ^ 6 := by
      rw [← Nat.mul_assoc]
    calc _ ≤ 300 * ((n * n + 1) * (U.size + 4)) := h_small
      _ ≤ 300 * (72 * K ^ 6) := Nat.mul_le_mul_left 300 hK6
      _ = 21600 * K ^ 6 := hprod_mul
      _ ≤ 2 ^ 15 * K ^ 85 := Nat.mul_le_mul h21600 hK6_85
      _ ≤ 2 ^ 267 * K ^ 85 := Nat.mul_le_mul_right _ h2_267
  have hmax2_M : cfMaxSizeBound prf2 Mbound :=
    cfMP_maxSize helim_M (cfCast_maxSize hsubst_goal prf1 hmax1_M)
  have hmax3_M : cfMaxSizeBound prf3 Mbound := by
    refine cfSwapHypList_maxSize U Mbound [] pairs (ClassicalFrege.castGoal hcps_eq prf2)
      (cfCast_maxSize hcps_eq prf2 hmax2_M) ?_
    rw [List.length_nil, Nat.zero_add, hpairs_len]
    have hK6_85 : K ^ 6 ≤ K ^ 85 := hK_pow 6 85 (by omega)
    have hbig1 : 50000 * 72 ≤ 2 ^ 22 := by decide
    have hbig : 50000 * 72 ≤ 2 ^ 267 :=
      Nat.le_trans hbig1 (pow2_le_pow2 (by decide : 22 ≤ 267))
    have hassoc : 50000 * (72 * K ^ 6) = (50000 * 72) * K ^ 6 := by rw [Nat.mul_assoc]
    calc 50000 * ((n * n + 1) * (U.size + 4))
        ≤ 50000 * (72 * K ^ 6) := Nat.mul_le_mul_left 50000 hK6
      _ = (50000 * 72) * K ^ 6 := hassoc
      _ ≤ 2 ^ 267 * K ^ 85 := Nat.mul_le_mul hbig hK6_85
  have hmax_prf : cfMaxSizeBound prf Mbound := cfCast_maxSize hgoal_eq prf3 hmax3_M
  have hsym_prf : prf.symbolSize ≤ 2 ^ 535 * K ^ 172 := by
    have hmul := ClassicalFrege.symbolSize_le_mul prf Mbound hmax_prf
    have hprod_mul : (2 ^ 265 * K ^ 85) * (2 ^ 267 * K ^ 85) =
        (2 ^ 265 * 2 ^ 267) * (K ^ 85 * K ^ 85) :=
      mul_mul_mul_swap (2 ^ 265) (K ^ 85) (2 ^ 267) (K ^ 85)
    have hpow2 : 2 ^ 265 * 2 ^ 267 ≤ 2 ^ 535 := pow2_mul_pow2_le 265 267 535 (by decide)
    have hpowK : K ^ 85 * K ^ 85 ≤ K ^ 172 := by
      rw [← Nat.pow_add]
      exact hK_pow 170 172 (by omega)
    calc prf.symbolSize
        ≤ prf.lines * Mbound := hmul
      _ ≤ (2 ^ 265 * K ^ 85) * (2 ^ 267 * K ^ 85) := Nat.mul_le_mul_right Mbound hprf_lines
      _ = (2 ^ 265 * 2 ^ 267) * (K ^ 85 * K ^ 85) := hprod_mul
      _ ≤ 2 ^ 535 * K ^ 172 := Nat.mul_le_mul hpow2 hpowK
  exact ⟨prf, hprf_lines, hsym_prf⟩

/-- **Modal vs. Classical Frege Exponential Speedup (`modalCliqueColor` vs. `dropBox`):**
1. Every `modalCliqueColor n k` (`1 ≤ k`) is provable in `K-Frege`, valid across all `K`/`K4`/`S4`/`GL`
   Kripke models, and has size `≤ 32 * (n + k + 2) ^ 4`.
2. Any `K-Frege`, `K4-Frege`, or `GL-Frege` proof of `modalCliqueColor n (t^2 + 1)` (`t ≥ 2`,
   `n ≥ 256 * t^8`) requires `≥ 2^t` lines modulo `32 * (· + 1)^3 + 4`, refuting polynomial-size
   proofs in `K`, `K4`, and `GL`.
3. Under box erasure (`dropBox`), `ClassicalFrege` proves `(modalCliqueColor n k).dropBox` in
   polynomial line count and polynomial symbol size (`≤ 2^535 * (n + k + 2)^172`). -/
theorem modal_vs_classical_frege_separation :
    (∀ n k : Nat, 1 ≤ k →
      Nonempty (KFrege [] (modalCliqueColor n k)) ∧
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w (modalCliqueColor n k)) ∧
      (modalCliqueColor n k).size ≤ 32 * (n + k + 2) ^ 4) ∧
    (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
      (∀ π : KFrege [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4) ∧
      (∀ π : K4Frege [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4) ∧
      (∀ π : GLFrege [] (modalCliqueColor n (t ^ 2 + 1)),
        2 ^ t ≤ 32 * (π.lines + 1) ^ 3 + 4)) ∧
    (∀ n k : Nat, 1 ≤ k →
      ∃ π : ClassicalFrege [] (modalCliqueColor n k).dropBox,
        π.lines ≤ 2 ^ 265 * (n + k + 2) ^ 85 ∧
        π.symbolSize ≤ 2 ^ 535 * (n + k + 2) ^ 172) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : KFrege [] φ, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : K4Frege [] φ, π.lines ≤ C * φ.size ^ d) ∧
    (¬ ∃ (C d : Nat), ∀ φ : ModalForm,
      (∀ (M : KripkeModel) (w : M.frame.World), forces M w φ) →
      ∃ π : GLFrege [] φ, π.lines ≤ C * φ.size ^ d) :=
  ⟨fun n k hk =>
      ⟨modalCliqueColor_kFrege_provable n k hk,
       (modalCliqueColor_valid_K n k hk).2,
       modalCliqueColor_size_le n k⟩,
   fun ht hn =>
      ⟨kFrege_exponential_line_lower_bound ht hn,
       k4Frege_exponential_line_lower_bound ht hn,
       glFrege_exponential_line_lower_bound ht hn⟩,
   dropBox_modalCliqueColor_classicalFrege_poly_proof,
   no_polysize_kFrege_proofs,
   no_polysize_k4Frege_proofs,
   no_polysize_glFrege_proofs⟩

end PNP.Modal
