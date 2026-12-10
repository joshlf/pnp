/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CGT20NonlinearSketchAndSumCheckCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CGT '20 Nonlinear Sketches for Triangle Counting, `InducedEdgeCount`, & `CrossEdgeCount`

This module formalizes Sections 2–3 of Amit Chakrabarti, Prantar Ghosh, and Justin Thaler
(*"Streaming Verification for Graph Problems: Optimal Tradeoffs and Nonlinear Sketches"*,
*APPROX/RANDOM 2020*, LIPIcs Vol. 176, pp. 22:1–22:23,
`doi:10.4230/LIPIcs.APPROX/RANDOM.2020.22`):

1. **Loopless Turnstile Incremental Triangle Identity (Section 1, CGT '20 Eq. 3):**
   - Formalizes exact unordered multigraph triangle counts `triCount` and proves the incremental
     turnstile identity `turnstile_triangle_identity`:
     `T(A_L) = ∑_{j} Δ_j ∑_{w ∈ V} A_{j-1}(u_j, w) · A_{j-1}(v_j, w)` for every loopless turnstile
     stream `σ` (`u_j ≠ v_j`).
   - Proves the necessity of both looplessness (`self_loop_breaks_triangle_identity`) and the
     characteristic guard `char(F) > T_max` (`triCount_nat_recovery`).
2. **`Theorem 5` — Optimal Laconic `[t, ns]`-Scheme for `TriangleCount` (Section 2, Eqs. 4–5):**
   - Reshapes `v₃ ∈ Fin t × Fin s` (`t * s = n`), constructs the degree-`≤ 2(t - 1)` univariate
     polynomial `laconicTriPoly` and the explicit nonlinear streaming verifier
     `laconicTriangleScheme` (`hcost = 2(t - 1) + 1`, `vcost = n * s + 1`), and proves perfect
     completeness (`ε_c = 0`) and soundness error `≤ 2(t - 1) / |F|`.
3. **`Theorem 4` — Frugal `[nt², s]`-Scheme for `TriangleCount` (Section 3, Eqs. 6–7):**
   - Reshapes `v₁, v₂ ∈ Fin t × Fin s`, constructs the trivariate nonlinear accumulator polynomial
     `frugalTriPoly` with coordinate degrees `≤ (2(t - 1), 2(t - 1), 2(n - 1))` and at most
     `(2t - 1)²(2n - 1)` monomials (`frugalTriPoly_support_card_le`), and proves perfect
     completeness and multivariate Schwartz–Zippel soundness (`cgt20_theorem4_frugal_triangle_scheme`)
     with `vcost = 2 * s + 1`.
4. **`Lemma 6` (`InducedEdgeCount`) & `Lemma 7` (`CrossEdgeCount`) (Section 4, Eqs. 8–12):**
   - Formalizes general asymmetric vertex-space reshaping (`t₁ * s₁ = t₂ * s₂ = n`), yielding BOTH
     symmetric `[t², s²]`-schemes (`h * v = n²`) and asymmetric `[nt, s]`-schemes (`t₁ = t, s₁ = s,
     t₂ = n, s₂ = 1`, `t * s = n`) for `InducedEdgeCount` (`cgt20_lemma6_inducedEdgeCount_scheme`)
     and `CrossEdgeCount` (`cgt20_lemma7_crossEdgeCount_scheme`).
   - Supports interleaved edge/subset arrivals (directly powering `Theorem 11` `TriangleCount-Adj`)
     and incremental prefix updates (directly powering `Theorem 13` `TopoSort`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CGT20TriangleAndInducedEdgeSchemesCore

open Finset
open scoped BigOperators Polynomial
open PNP.CGT20NonlinearSketchAndSumCheckCore

/-! ## Section 1: Loopless Turnstile Graph Streams & Exact Incremental Triangle Identity -/

section TriangleIdentity

/-- A turnstile matrix stream is loopless if every update `(u, v, Δ)` has `u ≠ v`. -/
def IsLooplessMatrixStream {n : ℕ} (σ : TurnstileMatrix n) : Prop :=
  ∀ e ∈ σ, e.1 ≠ e.2.1

/-- Prefix symmetric adjacency matrix `A_j` after processing the first `j` updates of `σ`. -/
def symMatrixAt {n : ℕ} (σ : TurnstileMatrix n) (j : ℕ) (u v : Fin n) : ℤ :=
  symMatrixOfStream (σ.take j) u v

/-- Exact multigraph triangle count `T(A) = ∑_{a < b < c} A(a, b) · A(b, c) · A(a, c)`. -/
def triCount {n : ℕ} (A : Fin n → Fin n → ℤ) : ℤ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    if a < b ∧ b < c then A a b * A b c * A a c else 0

/-- Empty stream has zero symmetric adjacency matrix. -/
@[simp] theorem symMatrixOfStream_nil {n : ℕ} (u v : Fin n) :
    symMatrixOfStream ([] : TurnstileMatrix n) u v = 0 := rfl

/-- Append law for `symMatrixOfStream`. -/
theorem symMatrixOfStream_append {n : ℕ} (σ₁ σ₂ : TurnstileMatrix n) (u v : Fin n) :
    symMatrixOfStream (σ₁ ++ σ₂) u v =
      symMatrixOfStream σ₁ u v + symMatrixOfStream σ₂ u v := by
  simp [symMatrixOfStream, List.map_append, List.sum_append]

/-- Single-update symmetric adjacency matrix step (`σ ++ [(a, b, Δ)]`). -/
theorem symMatrixOfStream_snoc {n : ℕ} (σ : TurnstileMatrix n) (a b : Fin n) (Δ : ℤ)
    (u v : Fin n) :
    symMatrixOfStream (σ ++ [(a, b, Δ)]) u v =
      symMatrixOfStream σ u v +
        (if a = u ∧ b = v then Δ else 0) +
        (if a = v ∧ b = u then Δ else 0) := by
  rw [symMatrixOfStream_append]
  simp only [symMatrixOfStream, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  ring

/-- A loopless turnstile stream has zero diagonal entries `A(u, u) = 0`. -/
theorem symMatrixOfStream_diag_zero {n : ℕ} {σ : TurnstileMatrix n}
    (hloop : IsLooplessMatrixStream σ) (u : Fin n) :
    symMatrixOfStream σ u u = 0 := by
  induction σ with
  | nil => rfl
  | cons e es ih =>
      have he : e.1 ≠ e.2.1 := hloop e List.mem_cons_self
      have hes : IsLooplessMatrixStream es := fun x hx => hloop x (List.mem_cons_of_mem e hx)
      simp only [symMatrixOfStream, List.map_cons, List.sum_cons] at ih ⊢
      have h1 : ¬(e.1 = u ∧ e.2.1 = u) := fun h => he (h.1.trans h.2.symm)
      simp [h1, ih hes]

/-- `triCount` of the zero matrix is `0`. -/
@[simp] theorem triCount_zero {n : ℕ} : triCount (fun (_ _ : Fin n) => (0 : ℤ)) = 0 := by
  simp [triCount]

-- Helper: single-edge symmetric update formula for `u < v`.
private theorem triCount_step_lt {n : ℕ} (A : Fin n → Fin n → ℤ)
    (hsym : ∀ x y, A x y = A y x) (hdiag : ∀ x, A x x = 0)
    {u v : Fin n} (huv : u < v) (Δ : ℤ) :
    let A' : Fin n → Fin n → ℤ := fun x y =>
      A x y + (if u = x ∧ v = y then Δ else 0) + (if u = y ∧ v = x then Δ else 0)
    triCount A' - triCount A = Δ * ∑ w : Fin n, A u w * A v w := by
  intro A'
  unfold triCount
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ a b c : Fin n,
      (if a < b ∧ b < c then A' a b * A' b c * A' a c else 0) -
      (if a < b ∧ b < c then A a b * A b c * A a c else 0) =
      (if a = u ∧ b = v ∧ v < c then Δ * (A u c * A v c) else 0) +
      (if a < u ∧ b = u ∧ c = v then Δ * (A u a * A v a) else 0) +
      (if a = u ∧ u < b ∧ b < v ∧ c = v then Δ * (A u b * A v b) else 0) := by
    intro a b c
    by_cases hord : a < b ∧ b < c
    · rcases hord with ⟨hab, hbc⟩
      have hac : a < c := lt_trans hab hbc
      have hne_ab : ¬(u = b ∧ v = a) := fun h => not_lt.mpr (le_of_lt hab) (h.1 ▸ h.2 ▸ huv)
      have hne_bc : ¬(u = c ∧ v = b) := fun h => not_lt.mpr (le_of_lt hbc) (h.1 ▸ h.2 ▸ huv)
      have hne_ac : ¬(u = c ∧ v = a) := fun h => not_lt.mpr (le_of_lt hac) (h.1 ▸ h.2 ▸ huv)
      simp only [hab, hbc, and_self, ↓reduceIte, A', hne_ab, hne_bc, hne_ac, add_zero]
      by_cases h1 : a = u ∧ b = v
      · rcases h1 with ⟨ha, hb⟩
        simp only [ha, hb] at hab hbc hac hne_ab hne_bc hne_ac ⊢
        simp [ne_of_lt huv, ne_of_lt hbc, lt_irrefl u, lt_irrefl v, hbc]
        ring
      · by_cases h2 : b = u ∧ c = v
        · rcases h2 with ⟨hb, hc⟩
          simp only [hb, hc] at hab hbc hac hne_ab hne_bc hne_ac ⊢
          simp [(ne_of_lt hab).symm, ne_of_lt huv, lt_irrefl u, lt_irrefl v, hab]
          rw [hsym a u, hsym a v]
          ring
        · by_cases h3 : a = u ∧ c = v
          · rcases h3 with ⟨ha, hc⟩
            simp only [ha, hc] at hab hbc hac hne_ab hne_bc hne_ac ⊢
            simp [(ne_of_lt hbc).symm, ne_of_lt hab, ne_of_lt huv, lt_irrefl u, lt_irrefl v, hab, hbc]
            rw [hsym b v]
            ring
          · have h1' : ¬(u = a ∧ v = b) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
            have h2' : ¬(u = b ∧ v = c) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
            have h3' : ¬(u = a ∧ v = c) := fun h => h3 ⟨h.1.symm, h.2.symm⟩
            have h4' : ¬(a = u ∧ b = v ∧ v < c) := fun h => h1 ⟨h.1, h.2.1⟩
            have h5' : ¬(a < u ∧ b = u ∧ c = v) := fun h => h2 ⟨h.2.1, h.2.2⟩
            have h6' : ¬(a = u ∧ u < b ∧ b < v ∧ c = v) := fun h => h3 ⟨h.1, h.2.2.2⟩
            simp only [h1', h2', h3', h4', h5', h6', ↓reduceIte, add_zero, sub_self]
    · have h4' : ¬(a = u ∧ b = v ∧ v < c) := fun h => hord ⟨h.1 ▸ h.2.1 ▸ huv, h.2.1 ▸ h.2.2⟩
      have h5' : ¬(a < u ∧ b = u ∧ c = v) := fun h => hord ⟨h.2.1 ▸ h.1, h.2.1 ▸ h.2.2 ▸ huv⟩
      have h6' : ¬(a = u ∧ u < b ∧ b < v ∧ c = v) :=
        fun h => hord ⟨h.1 ▸ h.2.1, h.2.2.2 ▸ h.2.2.1⟩
      simp [hord, h4', h5', h6']
  have hsum_eq :
      ∑ a : Fin n, ((∑ b : Fin n, ∑ c : Fin n, if a < b ∧ b < c then A' a b * A' b c * A' a c else 0) -
        (∑ b : Fin n, ∑ c : Fin n, if a < b ∧ b < c then A a b * A b c * A a c else 0)) =
      (∑ c : Fin n, if v < c then Δ * (A u c * A v c) else 0) +
      (∑ a : Fin n, if a < u then Δ * (A u a * A v a) else 0) +
      (∑ b : Fin n, if u < b ∧ b < v then Δ * (A u b * A v b) else 0) := by
    have hsplit : ∀ a : Fin n,
        (∑ b : Fin n, ∑ c : Fin n, if a < b ∧ b < c then A' a b * A' b c * A' a c else 0) -
        (∑ b : Fin n, ∑ c : Fin n, if a < b ∧ b < c then A a b * A b c * A a c else 0) =
        (∑ b : Fin n, ∑ c : Fin n, if a = u ∧ b = v ∧ v < c then Δ * (A u c * A v c) else 0) +
        (∑ b : Fin n, ∑ c : Fin n, if a < u ∧ b = u ∧ c = v then Δ * (A u a * A v a) else 0) +
        (∑ b : Fin n, ∑ c : Fin n, if a = u ∧ u < b ∧ b < v ∧ c = v then Δ * (A u b * A v b) else 0) := by
      intro a
      rw [← Finset.sum_sub_distrib]
      have hinner : ∀ b : Fin n,
          (∑ c : Fin n, if a < b ∧ b < c then A' a b * A' b c * A' a c else 0) -
          (∑ c : Fin n, if a < b ∧ b < c then A a b * A b c * A a c else 0) =
          (∑ c : Fin n, if a = u ∧ b = v ∧ v < c then Δ * (A u c * A v c) else 0) +
          (∑ c : Fin n, if a < u ∧ b = u ∧ c = v then Δ * (A u a * A v a) else 0) +
          (∑ c : Fin n, if a = u ∧ u < b ∧ b < v ∧ c = v then Δ * (A u b * A v b) else 0) := by
        intro b
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => hterm a b c
      simp only [hinner, Finset.sum_add_distrib]
    simp only [hsplit, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro b _ hb; simp [hb]
          · intro hv; exact absurd (Finset.mem_univ v) hv
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
          simp [ha]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single v]
          · simp
          · intro c _ hc; simp [hc]
          · intro hv; exact absurd (Finset.mem_univ v) hv
        · intro b _ hb
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [hb]
        · intro hu; exact absurd (Finset.mem_univ u) hu
    · rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single v]
        · simp
        · intro c _ hc; simp [hc]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
        simp [ha]
      · intro hu; exact absurd (Finset.mem_univ u) hu
  rw [hsum_eq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases lt_trichotomy w u with hwu | rfl | huw
  · have hnv : ¬(v < w) := not_lt.mpr (le_of_lt (lt_trans hwu huv))
    have hnb : ¬(u < w ∧ w < v) := fun h => not_lt.mpr (le_of_lt hwu) h.1
    simp [hwu, hnv, hnb]
  · have hnv : ¬(v < w) := not_lt.mpr (le_of_lt huv)
    have hnu : ¬(w < w) := lt_irrefl w
    simp [hnu, hnv, hdiag w]
  · rcases lt_trichotomy w v with hwv | rfl | hvw
    · have hnu : ¬(w < u) := not_lt.mpr (le_of_lt huw)
      have hnv : ¬(v < w) := not_lt.mpr (le_of_lt hwv)
      simp [huw, hwv, hnu, hnv]
    · have hnu : ¬(w < u) := not_lt.mpr (le_of_lt huw)
      have hnv : ¬(w < w) := lt_irrefl w
      simp [hnu, hnv, hdiag w]
    · have hnu : ¬(w < u) := not_lt.mpr (le_of_lt huw)
      have hnb : ¬(u < w ∧ w < v) := fun h => not_lt.mpr (le_of_lt hvw) h.2
      simp [hvw, hnu, hnb]

/-- **Single-Update Symmetric Triangle Increment Lemma (`triCount_step`):**
Adding `Δ` to edge `{u, v}` (`u ≠ v`) in any symmetric loopless matrix `A` changes `triCount A` by
exactly `Δ * ∑ w, A u w * A v w`. -/
theorem triCount_step {n : ℕ} (A : Fin n → Fin n → ℤ)
    (hsym : ∀ x y, A x y = A y x) (hdiag : ∀ x, A x x = 0)
    {u v : Fin n} (hne : u ≠ v) (Δ : ℤ) :
    let A' : Fin n → Fin n → ℤ := fun x y =>
      A x y + (if u = x ∧ v = y then Δ else 0) + (if u = y ∧ v = x then Δ else 0)
    triCount A' - triCount A = Δ * ∑ w : Fin n, A u w * A v w := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact triCount_step_lt A hsym hdiag huv Δ
  · have h := triCount_step_lt A hsym hdiag hvu Δ
    have hA' : (fun x y => A x y + (if u = x ∧ v = y then Δ else 0) +
        (if u = y ∧ v = x then Δ else 0)) =
        (fun x y => A x y + (if v = x ∧ u = y then Δ else 0) +
        (if v = y ∧ u = x then Δ else 0)) := by
      funext x y
      have h1 : (u = x ∧ v = y) ↔ (v = y ∧ u = x) := and_comm
      have h2 : (u = y ∧ v = x) ↔ (v = x ∧ u = y) := and_comm
      simp only [h1, h2]
      ring
    have hsum : ∑ w : Fin n, A u w * A v w = ∑ w : Fin n, A v w * A u w :=
      Finset.sum_congr rfl fun w _ => mul_comm _ _
    dsimp only
    rw [hA', hsum]
    exact h

-- Helper: split a `Fin (l ++ [x]).length` sum into the `l` prefix and the final entry `x`.
private theorem sum_fin_append_singleton {α β : Type*} [AddCommMonoid β]
    (l : List α) (x : α) (f : ℕ → α → β) :
    (∑ j : Fin (l ++ [x]).length, f j.val (GetElem.getElem (l ++ [x]) j.val j.isLt)) =
      (∑ j : Fin l.length, f j.val (GetElem.getElem l j.val j.isLt)) + f l.length x := by
  have hlen : (l ++ [x]).length = l.length + 1 := by simp
  let eqv : Fin (l ++ [x]).length ≃ Fin (l.length + 1) := finCongr hlen
  rw [← Equiv.sum_comp eqv.symm, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hval : (eqv.symm j.castSucc).val = j.val := by simp [eqv]
    have hget : GetElem.getElem (l ++ [x]) (eqv.symm j.castSucc).val (eqv.symm j.castSucc).isLt =
        GetElem.getElem l j.val j.isLt := by
      simp only [hval]
      exact List.getElem_append_left j.isLt
    rw [hget, hval]
  · have hval : (eqv.symm (Fin.last l.length)).val = l.length := by simp [eqv]
    have hget : GetElem.getElem (l ++ [x]) (eqv.symm (Fin.last l.length)).val
        (eqv.symm (Fin.last l.length)).isLt = x := by
      simp only [hval]
      simp
    rw [hget, hval]

/-- **Exact Incremental Turnstile Triangle Identity (CGT '20 Eq. 3):**
For every loopless turnstile edge stream `σ`, the final multigraph triangle count equals
`∑_{j ∈ Fin σ.length} Δ_j · ∑_{w ∈ Fin n} A_{j-1}(u_j, w) · A_{j-1}(v_j, w)`. -/
theorem turnstile_triangle_identity {n : ℕ} {σ : TurnstileMatrix n}
    (hloop : IsLooplessMatrixStream σ) :
    triCount (symMatrixOfStream σ) =
      ∑ j : Fin σ.length,
        (σ[j]).2.2 * ∑ w : Fin n, symMatrixAt σ j.val (σ[j]).1 w * symMatrixAt σ j.val (σ[j]).2.1 w := by
  induction σ using List.reverseRecOn with
  | nil =>
      have hnil : symMatrixOfStream ([] : TurnstileMatrix n) = fun _ _ => 0 := rfl
      rw [hnil, triCount_zero]
      simp
  | append_singleton σ e ih =>
      have hloop_pre : IsLooplessMatrixStream σ :=
        fun x hx => hloop x (List.mem_append_left _ hx)
      have he_ne : e.1 ≠ e.2.1 := hloop e (List.mem_append_right _ List.mem_cons_self)
      have hih := ih hloop_pre
      have hstep := triCount_step (symMatrixOfStream σ) (symMatrixOfStream_symm σ)
        (symMatrixOfStream_diag_zero hloop_pre) he_ne e.2.2
      have hsnoc : symMatrixOfStream (σ ++ [e]) =
          fun x y => symMatrixOfStream σ x y +
            (if e.1 = x ∧ e.2.1 = y then e.2.2 else 0) +
            (if e.1 = y ∧ e.2.1 = x then e.2.2 else 0) := by
        funext x y
        exact symMatrixOfStream_snoc σ e.1 e.2.1 e.2.2 x y
      have htri : triCount (symMatrixOfStream (σ ++ [e])) =
          triCount (symMatrixOfStream σ) +
            e.2.2 * ∑ w : Fin n, symMatrixOfStream σ e.1 w * symMatrixOfStream σ e.2.1 w := by
        rw [hsnoc]
        linarith [hstep]
      rw [htri, hih]
      symm
      simp only [Fin.getElem_fin]
      rw [sum_fin_append_singleton σ e (fun k x =>
        x.2.2 * ∑ w : Fin n, symMatrixAt (σ ++ [e]) k x.1 w * symMatrixAt (σ ++ [e]) k x.2.1 w)]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have htake : (σ ++ [e]).take j.val = σ.take j.val :=
          List.take_append_of_le_length (le_of_lt j.isLt)
        simp only [symMatrixAt, htake]
      · have htake : (σ ++ [e]).take σ.length = σ := by simp
        simp only [symMatrixAt, htake]

/-- **Necessity of Looplessness Witness (`self_loop_breaks_triangle_identity`):**
Adding a single self-loop `(0, 0, 1)` after `(0, 1, 1)` on `Fin 2` yields `triCount = 0`, whereas
the CGT '20 Eq. (3) sum evaluates to `1 ≠ 0`. -/
theorem self_loop_breaks_triangle_identity :
    let σ : TurnstileMatrix 2 := [(0, 1, 1), (0, 0, 1)]
    triCount (symMatrixOfStream σ) = 0 ∧
    (∑ j : Fin σ.length,
      (σ[j]).2.2 * ∑ w : Fin 2, symMatrixAt σ j.val (σ[j]).1 w * symMatrixAt σ j.val (σ[j]).2.1 w) = 1 := by
  decide

/-- **Characteristic Guard Recovery (`triCount_nat_recovery`):**
If `0 ≤ triCount A` and `(triCount A).toNat < ringChar F`, then any `T : ℕ` with `T < ringChar F`
and `(T : F) = (triCount A : F)` satisfies `T = (triCount A).toNat`. -/
theorem triCount_nat_recovery {F : Type} [Field F] {n : ℕ} (A : Fin n → Fin n → ℤ)
    (hnn : 0 ≤ triCount A) (hchar : (triCount A).toNat < ringChar F)
    {T : ℕ} (hT : T < ringChar F) (heq : (T : F) = (triCount A : F)) :
    T = (triCount A).toNat := by
  have hcast : ((triCount A).toNat : F) = (triCount A : F) := by
    have h := Int.toNat_of_nonneg hnn
    conv_rhs => rw [← h]
    rw [Int.cast_natCast]
  rw [← hcast] at heq
  exact natCast_inj_of_lt_ringChar hT hchar heq

end TriangleIdentity

/-! ## Section 2: `Theorem 5` — Optimal Laconic `[t, ns]`-Scheme for `TriangleCount` -/

section Theorem5Laconic

/-- Exact univariate polynomial `p(X₃)` for the laconic `[t, ns]` triangle-counting scheme
(CGT '20 Eq. 5, `t * s = n`). -/
noncomputable def laconicTriPoly (F : Type) [Field F] [DecidableEq F]
    (t s : ℕ) (σ : TurnstileMatrix (t * s)) : Polynomial F :=
  ∑ j : Fin σ.length,
    Polynomial.C ((σ[j]).2.2 : F) *
      ∑ y₃ : Fin s,
        lde1D (finCast F t) (fun x₃ => (symMatrixAt σ j.val (σ[j]).1 (reshape x₃ y₃) : F)) *
        lde1D (finCast F t) (fun x₃ => (symMatrixAt σ j.val (σ[j]).2.1 (reshape x₃ y₃) : F))

/-- Degree bound `(laconicTriPoly F t s σ).natDegree ≤ 2 * (t - 1)`. -/
theorem laconicTriPoly_natDegree_le (F : Type) [Field F] [DecidableEq F]
    (t s : ℕ) (σ : TurnstileMatrix (t * s)) :
    (laconicTriPoly F t s σ).natDegree ≤ 2 * (t - 1) := by
  unfold laconicTriPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun y₃ _ => ?_
  refine le_trans Polynomial.natDegree_mul_le ?_
  have h1 := lde1D_natDegree_le (finCast F t)
    (fun x₃ => (symMatrixAt σ j.val (σ[j]).1 (reshape x₃ y₃) : F))
  have h2 := lde1D_natDegree_le (finCast F t)
    (fun x₃ => (symMatrixAt σ j.val (σ[j]).2.1 (reshape x₃ y₃) : F))
  omega

/-- Exact sum-check identity for `Theorem 5` (CGT '20 Eq. 4):
for any loopless stream `σ` with `t ≤ ringChar F` and `0 < s`,
`∑_{x₃ ∈ Fin t} p(x₃) = (triCount (symMatrixOfStream σ) : F)`. -/
theorem laconicTriPoly_sum_eq_triCount (F : Type) [Field F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (ht : t ≤ ringChar F)
    {σ : TurnstileMatrix (t * s)} (hloop : IsLooplessMatrixStream σ) :
    ∑ x₃ : Fin t, (laconicTriPoly F t s σ).eval (finCast F t x₃) =
      (triCount (symMatrixOfStream σ) : F) := by
  rw [turnstile_triangle_identity hloop]
  unfold laconicTriPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    lde1D_eval_fin (finCast_injective ht)]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (reshapeEquiv hs), Fintype.sum_prod_type]
  rfl

/-- Verifier state for `Theorem 5` (`n * s + 1` field elements): maintains the `(t*s) × s` array
`arr v y = ã_{j-1}(v, r₃, y)` and the nonlinear accumulator `acc = p(r₃)`. -/
structure LaconicTriState (F : Type) (t s : ℕ) where
  -- Running 2D array `ã(v, r₃, y)` of size `(t * s) * s`.
  arr : Fin (t * s) → Fin s → F
  -- Nonlinear scalar accumulator tracking `p(r₃)`.
  acc : F

/-- Single-update streaming transition for `Theorem 5` (`laconicTriStep`). -/
noncomputable def laconicTriStep {F : Type} [Field F] [DecidableEq F] {t s : ℕ} (hs : 0 < s)
    (r₃ : F) (st : LaconicTriState F t s) (e : Fin (t * s) × Fin (t * s) × ℤ) :
    LaconicTriState F t s :=
  let u := e.1
  let v := e.2.1
  let Δ := (e.2.2 : F)
  let inc := Δ * ∑ y₃ : Fin s, st.arr u y₃ * st.arr v y₃
  let δu := (lagrangeBasis (finCast F t) (unshapeX hs u)).eval r₃
  let δv := (lagrangeBasis (finCast F t) (unshapeX hs v)).eval r₃
  let yu := unshapeY hs u
  let yv := unshapeY hs v
  { arr := fun w y =>
      st.arr w y +
        (if w = u ∧ y = yv then Δ * δv else 0) +
        (if w = v ∧ y = yu then Δ * δu else 0)
    acc := st.acc + inc }

/-- Exact streaming invariant for `Theorem 5`: after processing any turnstile stream `σ`,
`st.arr v y = ã_L(v, r₃, y)` and `st.acc = (laconicTriPoly F t s σ).eval r₃`. -/
theorem laconicTri_stream_invariant {F : Type} [Field F] [DecidableEq F] {t s : ℕ} (hs : 0 < s)
    (r₃ : F) (σ : TurnstileMatrix (t * s)) :
    let st := σ.foldl (laconicTriStep hs r₃) ⟨fun _ _ => 0, 0⟩
    (∀ (w : Fin (t * s)) (y : Fin s),
      st.arr w y =
        (lde1D (finCast F t) (fun x => (symMatrixOfStream σ w (reshape x y) : F))).eval r₃) ∧
    st.acc = (laconicTriPoly F t s σ).eval r₃ := by
  induction σ using List.reverseRecOn with
  | nil =>
      constructor
      · intro w y; simp [symMatrixOfStream_nil, lde1D_zero]
      · simp [laconicTriPoly]
  | append_singleton σ e ih =>
      rcases ih with ⟨ihArr, ihAcc⟩
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      let st0 := σ.foldl (laconicTriStep hs r₃) ⟨fun _ _ => 0, 0⟩
      constructor
      · intro w y
        dsimp only [laconicTriStep]
        rw [ihArr w y]
        have hstep : (fun x : Fin t => (symMatrixOfStream (σ ++ [e]) w (reshape x y) : F)) =
            fun x : Fin t =>
              (symMatrixOfStream σ w (reshape x y) : F) +
                ((if e.1 = w ∧ e.2.1 = reshape x y then (e.2.2 : F) else 0) +
                 (if e.1 = reshape x y ∧ e.2.1 = w then (e.2.2 : F) else 0)) := by
          funext x
          rw [symMatrixOfStream_snoc]
          simp only [Int.cast_add]
          have h1 : ((if e.1 = w ∧ e.2.1 = reshape x y then e.2.2 else 0 : ℤ) : F) =
              if e.1 = w ∧ e.2.1 = reshape x y then (e.2.2 : F) else 0 := by split_ifs <;> simp
          have h2 : ((if e.1 = reshape x y ∧ e.2.1 = w then e.2.2 else 0 : ℤ) : F) =
              if e.1 = reshape x y ∧ e.2.1 = w then (e.2.2 : F) else 0 := by split_ifs <;> simp
          rw [h1, h2, add_assoc]
        rw [hstep, lde1D_add, lde1D_add, Polynomial.eval_add, Polynomial.eval_add]
        have hterm1 : (lde1D (finCast F t) (fun x : Fin t =>
            if e.1 = w ∧ e.2.1 = reshape x y then (e.2.2 : F) else 0)).eval r₃ =
            if w = e.1 ∧ y = unshapeY hs e.2.1 then
              (e.2.2 : F) * (lagrangeBasis (finCast F t) (unshapeX hs e.2.1)).eval r₃ else 0 := by
          unfold lde1D
          rw [Polynomial.eval_finsetSum]
          by_cases hw : w = e.1
          · subst hw
            by_cases hy : y = unshapeY hs e.2.1
            · subst hy
              simp only [and_self, ↓reduceIte]
              rw [Finset.sum_eq_single (unshapeX hs e.2.1)]
              · simp [Polynomial.eval_mul, Polynomial.eval_C, reshape_unshape]
              · intro x _ hx
                have hne : e.2.1 ≠ reshape x (unshapeY hs e.2.1) := by
                  intro h; apply hx
                  have := congrArg (unshapeX hs) h
                  rw [unshapeX_reshape] at this
                  exact this.symm
                simp [hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · simp only [hy, and_false, ↓reduceIte]
              refine Finset.sum_eq_zero fun x _ => ?_
              have hne : e.2.1 ≠ reshape x y := by
                intro h; apply hy
                have := congrArg (unshapeY hs) h
                rw [unshapeY_reshape] at this
                exact this.symm
              simp [hne]
          · simp only [hw, false_and, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [Ne.symm hw]
        have hterm2 : (lde1D (finCast F t) (fun x : Fin t =>
            if e.1 = reshape x y ∧ e.2.1 = w then (e.2.2 : F) else 0)).eval r₃ =
            if w = e.2.1 ∧ y = unshapeY hs e.1 then
              (e.2.2 : F) * (lagrangeBasis (finCast F t) (unshapeX hs e.1)).eval r₃ else 0 := by
          unfold lde1D
          rw [Polynomial.eval_finsetSum]
          by_cases hw : w = e.2.1
          · subst hw
            by_cases hy : y = unshapeY hs e.1
            · subst hy
              simp only [and_self, ↓reduceIte]
              rw [Finset.sum_eq_single (unshapeX hs e.1)]
              · simp [Polynomial.eval_mul, Polynomial.eval_C, reshape_unshape]
              · intro x _ hx
                have hne : e.1 ≠ reshape x (unshapeY hs e.1) := by
                  intro h; apply hx
                  have := congrArg (unshapeX hs) h
                  rw [unshapeX_reshape] at this
                  exact this.symm
                simp [hne]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · simp only [hy, and_false, ↓reduceIte]
              refine Finset.sum_eq_zero fun x _ => ?_
              have hne : e.1 ≠ reshape x y := by
                intro h; apply hy
                have := congrArg (unshapeY hs) h
                rw [unshapeY_reshape] at this
                exact this.symm
              simp [hne]
          · simp only [hw, false_and, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [Ne.symm hw]
        rw [hterm1, hterm2]
        ring
      · dsimp only [laconicTriStep]
        rw [ihAcc]
        unfold laconicTriPoly
        symm
        simp only [Fin.getElem_fin]
        rw [sum_fin_append_singleton σ e (fun k x =>
          Polynomial.C (x.2.2 : F) * ∑ y₃ : Fin s,
            lde1D (finCast F t) (fun x₃ => (symMatrixAt (σ ++ [e]) k x.1 (reshape x₃ y₃) : F)) *
            lde1D (finCast F t) (fun x₃ => (symMatrixAt (σ ++ [e]) k x.2.1 (reshape x₃ y₃) : F))),
          Polynomial.eval_add]
        congr 1
        · rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have htake : (σ ++ [e]).take j.val = σ.take j.val :=
            List.take_append_of_le_length (le_of_lt j.isLt)
          simp only [symMatrixAt, htake]
        · have htake : (σ ++ [e]).take σ.length = σ := by simp
          simp only [symMatrixAt, htake, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_finsetSum]
          congr 1
          refine Finset.sum_congr rfl fun y₃ _ => ?_
          rw [ihArr e.1 y₃, ihArr e.2.1 y₃]

/-- **`Theorem 5` Laconic `[t, ns]`-Scheme for `TriangleCount` (`laconicTriangleScheme`):**
Verifier uses `vcost = n * s + 1` field elements (`arr` + `acc`), Prover sends `p̂` of degree
`≤ 2(t - 1)` (`hcost = 2(t - 1) + 1`). -/
noncomputable def laconicTriangleScheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (t s : ℕ) (hs : 0 < s) :
    AnnotatedScheme (Fin (t * s) × Fin (t * s) × ℤ) (LaconicTriState F t s)
      (Polynomial F) F F where
  hcost := 2 * (t - 1) + 1
  vcost := (t * s) * s + 1
  init _ := ⟨fun _ _ => 0, 0⟩
  step r₃ st e := laconicTriStep hs r₃ st e
  verify r₃ st phat :=
    if phat.natDegree ≤ 2 * (t - 1) ∧ phat.eval r₃ = st.acc then
      some (∑ x₃ : Fin t, phat.eval (finCast F t x₃))
    else none

/-- Unfolded evaluation of `laconicTriangleScheme`. -/
theorem laconicTriangleScheme_eval (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (r₃ : F) (σ : TurnstileMatrix (t * s)) (phat : Polynomial F) :
    (laconicTriangleScheme F t s hs).eval r₃ σ phat =
      if phat.natDegree ≤ 2 * (t - 1) ∧ phat.eval r₃ = (laconicTriPoly F t s σ).eval r₃ then
        some (∑ x₃ : Fin t, phat.eval (finCast F t x₃))
      else none := by
  have hinv := (laconicTri_stream_invariant (F := F) hs r₃ σ).2
  change (if phat.natDegree ≤ 2 * (t - 1) ∧
      phat.eval r₃ = (σ.foldl (laconicTriStep hs r₃) ⟨fun _ _ => 0, 0⟩).acc then
      some (∑ x₃ : Fin t, phat.eval (finCast F t x₃)) else none) = _
  rw [hinv]

/-- **`Theorem 5` (CGT '20 Optimal Laconic `[t, ns]`-Scheme for `TriangleCount`):**
For any `t, s` with `0 < s` and `t ≤ ringChar F`, `laconicTriangleScheme F t s hs` computes
`triCount` over loopless turnstile streams with perfect completeness (`ε_c = 0`), soundness error
at most `2 * (t - 1) / |F|`, `hcost = 2 * (t - 1) + 1 = O(t)`, and `vcost = n * s + 1 = O(ns)`. -/
theorem cgt20_theorem5_laconic_triangle_scheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (ht : t ≤ ringChar F) :
    (laconicTriangleScheme F t s hs).SolvesOn IsLooplessMatrixStream
      (fun σ => (triCount (symMatrixOfStream σ) : F))
      (laconicTriPoly F t s) (2 * (t - 1)) ∧
    (laconicTriangleScheme F t s hs).hcost = 2 * (t - 1) + 1 ∧
    (laconicTriangleScheme F t s hs).vcost = (t * s) * s + 1 := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · intro σ hloop r₃
    rw [laconicTriangleScheme_eval]
    simp only [laconicTriPoly_natDegree_le, and_self, ↓reduceIte,
      laconicTriPoly_sum_eq_triCount F hs ht hloop]
  · intro σ hloop phat
    by_cases hdeg : phat.natDegree ≤ 2 * (t - 1)
    · by_cases heq : phat = laconicTriPoly F t s σ
      · subst heq
        have hempty : (laconicTriangleScheme F t s hs).badCoins
            (fun σ => (triCount (symMatrixOfStream σ) : F)) σ (laconicTriPoly F t s σ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r₃ hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            laconicTriangleScheme_eval, laconicTriPoly_natDegree_le, and_self, ↓reduceIte,
            laconicTriPoly_sum_eq_triCount F hs ht hloop] at hr
          exact hr.2 rfl
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · have hsub : (laconicTriangleScheme F t s hs).badCoins
            (fun σ => (triCount (symMatrixOfStream σ) : F)) σ phat ⊆
            Finset.univ.filter fun r₃ : F => phat.eval r₃ = (laconicTriPoly F t s σ).eval r₃ := by
          intro r₃ hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            laconicTriangleScheme_eval] at hr ⊢
          split_ifs at hr with hc
          · exact hc.2
          · exact absurd rfl hr.1
        exact le_trans (Finset.card_le_card hsub)
          (univariate_agree_count_le heq hdeg (laconicTriPoly_natDegree_le F t s σ))
    · have hempty : (laconicTriangleScheme F t s hs).badCoins
          (fun σ => (triCount (symMatrixOfStream σ) : F)) σ phat = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r₃ hr
        simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
          laconicTriangleScheme_eval, hdeg, false_and, ↓reduceIte] at hr
        exact hr.1 rfl
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

end Theorem5Laconic

/-! ## Section 3: `Theorem 4` — Frugal `[nt², s]`-Scheme for `TriangleCount` -/

section Theorem4Frugal

/-- Bivariate slice `b̃(W_idx, y, V₃)` of a shaped adjacency matrix embedded into `MvPolynomial (Fin 3) F`
with `W_idx` in coordinate `idx` (`0` or `1`) and `V₃` in coordinate `2`. -/
noncomputable def frugalBSlice (F : Type) [Field F] [DecidableEq F] {t s : ℕ}
    (idx : Fin 3) (A : Fin (t * s) → Fin (t * s) → ℤ) (y : Fin s) :
    MvPolynomial (Fin 3) F :=
  ∑ x : Fin t, ∑ v₃ : Fin (t * s),
    MvPolynomial.C (A (reshape x y) v₃ : F) *
      polyInVar idx (lagrangeBasis (finCast F t) x) *
      polyInVar 2 (lagrangeBasis (finCast F (t * s)) v₃)

/-- Evaluation of `frugalBSlice` at `r : Fin 3 → F`. -/
theorem frugalBSlice_eval (F : Type) [Field F] [DecidableEq F] {t s : ℕ}
    (idx : Fin 3) (A : Fin (t * s) → Fin (t * s) → ℤ) (y : Fin s) (r : Fin 3 → F) :
    MvPolynomial.eval r (frugalBSlice F idx A y) =
      ∑ x : Fin t, ∑ v₃ : Fin (t * s),
        (A (reshape x y) v₃ : F) *
          (lagrangeBasis (finCast F t) x).eval (r idx) *
          (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) := by
  unfold frugalBSlice
  simp [map_sum, map_mul, MvPolynomial.eval_C, eval_polyInVar]

/-- Grid evaluation of `frugalBSlice` at `![w₁, w₂, v₃]`. -/
theorem frugalBSlice_eval_grid (F : Type) [Field F] [DecidableEq F] {t s : ℕ}
    (ht : t ≤ ringChar F) (hn : t * s ≤ ringChar F)
    (A : Fin (t * s) → Fin (t * s) → ℤ) (y : Fin s)
    (w₁ w₂ : Fin t) (v₃ : Fin (t * s)) :
    MvPolynomial.eval ![finCast F t w₁, finCast F t w₂, finCast F (t * s) v₃]
      (frugalBSlice F 0 A y) = (A (reshape w₁ y) v₃ : F) ∧
    MvPolynomial.eval ![finCast F t w₁, finCast F t w₂, finCast F (t * s) v₃]
      (frugalBSlice F 1 A y) = (A (reshape w₂ y) v₃ : F) := by
  constructor <;>
  · rw [frugalBSlice_eval]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, lagrangeBasis_eval_fin (finCast_injective ht),
      lagrangeBasis_eval_fin (finCast_injective hn), mul_ite, mul_one, mul_zero]
    simp

/-- Coordinate degree bounds of `frugalBSlice`: `deg_idx ≤ t - 1`, `deg_2 ≤ n - 1`, and `0` in the
unused coordinate (`idx ∈ {0, 1}`). -/
theorem frugalBSlice_degreeOf_le (F : Type) [Field F] [DecidableEq F] {t s : ℕ}
    (A : Fin (t * s) → Fin (t * s) → ℤ) (y : Fin s) :
    ((frugalBSlice F 0 A y).degreeOf 0 ≤ t - 1 ∧
     (frugalBSlice F 0 A y).degreeOf 1 ≤ 0 ∧
     (frugalBSlice F 0 A y).degreeOf 2 ≤ t * s - 1) ∧
    ((frugalBSlice F 1 A y).degreeOf 0 ≤ 0 ∧
     (frugalBSlice F 1 A y).degreeOf 1 ≤ t - 1 ∧
     (frugalBSlice F 1 A y).degreeOf 2 ≤ t * s - 1) := by
  have hgen : ∀ (idx j : Fin 3), idx ≠ 2 →
      (frugalBSlice F idx A y).degreeOf j ≤
        (if j = idx then t - 1 else 0) + (if j = 2 then t * s - 1 else 0) := by
    intro idx j _
    unfold frugalBSlice
    refine degreeOf_sum_le j _ _ _ fun x _ => degreeOf_sum_le j _ _ _ fun v₃ _ => ?_
    refine le_trans (MvPolynomial.degreeOf_mul_le j _ _) ?_
    refine le_trans (Nat.add_le_add (MvPolynomial.degreeOf_mul_le j _ _)
      (degreeOf_polyInVar_le (2 : Fin 3) j _)) ?_
    refine le_trans (Nat.add_le_add (Nat.add_le_add (le_of_eq (MvPolynomial.degreeOf_C _ _))
      (degreeOf_polyInVar_le idx j _)) (le_refl _)) ?_
    rw [zero_add]
    have h1 := lagrangeBasis_natDegree_le (finCast F t) x
    have h2 := lagrangeBasis_natDegree_le (finCast F (t * s)) v₃
    apply Nat.add_le_add
    · split_ifs <;> omega
    · split_ifs <;> omega
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simpa using hgen 0 0 (by decide)
  · simpa using hgen 0 1 (by decide)
  · simpa using hgen 0 2 (by decide)
  · simpa using hgen 1 0 (by decide)
  · simpa using hgen 1 1 (by decide)
  · simpa using hgen 1 2 (by decide)

/-- Exact trivariate polynomial `q(W₁, W₂, V₃)` for the frugal `[nt², s]` triangle-counting scheme
(CGT '20 Eq. 7, `t * s = n`). -/
noncomputable def frugalTriPoly (F : Type) [Field F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (σ : TurnstileMatrix (t * s)) : MvPolynomial (Fin 3) F :=
  ∑ j : Fin σ.length,
    MvPolynomial.C ((σ[j]).2.2 : F) *
      frugalBSlice F 0 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).1) *
      frugalBSlice F 1 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).2.1) *
      polyInVar 0 (lagrangeBasis (finCast F t) (unshapeX hs (σ[j]).1)) *
      polyInVar 1 (lagrangeBasis (finCast F t) (unshapeX hs (σ[j]).2.1))

/-- Coordinate degree bounds of `frugalTriPoly`: `deg₀ ≤ 2(t - 1)`, `deg₁ ≤ 2(t - 1)`, and
`deg₂ ≤ 2(n - 1)`. -/
theorem frugalTriPoly_degreeOf_le (F : Type) [Field F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (σ : TurnstileMatrix (t * s)) :
    (frugalTriPoly F hs σ).degreeOf 0 ≤ 2 * (t - 1) ∧
    (frugalTriPoly F hs σ).degreeOf 1 ≤ 2 * (t - 1) ∧
    (frugalTriPoly F hs σ).degreeOf 2 ≤ 2 * (t * s - 1) := by
  have hterm : ∀ (j : Fin σ.length) (c : Fin 3),
      (MvPolynomial.C ((σ[j]).2.2 : F) *
        frugalBSlice F 0 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).1) *
        frugalBSlice F 1 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).2.1) *
        polyInVar 0 (lagrangeBasis (finCast F t) (unshapeX hs (σ[j]).1)) *
        polyInVar 1 (lagrangeBasis (finCast F t) (unshapeX hs (σ[j]).2.1))).degreeOf c ≤
      if c = 2 then 2 * (t * s - 1) else 2 * (t - 1) := by
    intro j c
    have hb0 := (frugalBSlice_degreeOf_le F (symMatrixAt σ j.val) (unshapeY hs (σ[j]).1)).1
    have hb1 := (frugalBSlice_degreeOf_le F (symMatrixAt σ j.val) (unshapeY hs (σ[j]).2.1)).2
    have h4 := MvPolynomial.degreeOf_mul_le c
      (MvPolynomial.C ((σ[j]).2.2 : F) *
        frugalBSlice F 0 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).1) *
        frugalBSlice F 1 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).2.1) *
        polyInVar 0 (lagrangeBasis (finCast F t) (unshapeX hs (σ[j]).1)))
      (polyInVar 1 (lagrangeBasis (finCast F t) (unshapeX hs (σ[j]).2.1)))
    have h3 := MvPolynomial.degreeOf_mul_le c
      (MvPolynomial.C ((σ[j]).2.2 : F) *
        frugalBSlice F 0 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).1) *
        frugalBSlice F 1 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).2.1))
      (polyInVar 0 (lagrangeBasis (finCast F t) (unshapeX hs (σ[j]).1)))
    have h2 := MvPolynomial.degreeOf_mul_le c
      (MvPolynomial.C ((σ[j]).2.2 : F) *
        frugalBSlice F 0 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).1))
      (frugalBSlice F 1 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).2.1))
    have h1 := MvPolynomial.degreeOf_mul_le c
      (MvPolynomial.C ((σ[j]).2.2 : F))
      (frugalBSlice F 0 (symMatrixAt σ j.val) (unshapeY hs (σ[j]).1))
    have hC : (MvPolynomial.C ((σ[j]).2.2 : F) : MvPolynomial (Fin 3) F).degreeOf c = 0 :=
      MvPolynomial.degreeOf_C _ _
    have hp0 := degreeOf_polyInVar_le (0 : Fin 3) c
      (lagrangeBasis (finCast F t) (unshapeX hs (σ[j]).1))
    have hp1 := degreeOf_polyInVar_le (1 : Fin 3) c
      (lagrangeBasis (finCast F t) (unshapeX hs (σ[j]).2.1))
    have htot := le_trans h4 (Nat.add_le_add
      (le_trans h3 (Nat.add_le_add
        (le_trans h2 (Nat.add_le_add (le_trans h1 (by rw [hC, zero_add])) (le_refl _)))
        (le_refl _)))
      (le_refl _))
    have hd0 := lagrangeBasis_natDegree_le (finCast F t) (unshapeX hs (σ[j]).1)
    have hd1 := lagrangeBasis_natDegree_le (finCast F t) (unshapeX hs (σ[j]).2.1)
    fin_cases c
    · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte] at htot hp0 hp1 ⊢
      omega
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte] at htot hp0 hp1 ⊢
      omega
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] at htot hp0 hp1 ⊢
      omega
  refine ⟨?_, ?_, ?_⟩
  · exact degreeOf_sum_le 0 _ _ _ fun j _ => by simpa using hterm j 0
  · exact degreeOf_sum_le 1 _ _ _ fun j _ => by simpa using hterm j 1
  · exact degreeOf_sum_le 2 _ _ _ fun j _ => by simpa using hterm j 2

/-- Total degree bound `(frugalTriPoly F hs σ).totalDegree ≤ 4 * (t - 1) + 2 * (t * s - 1)`. -/
theorem frugalTriPoly_totalDegree_le (F : Type) [Field F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (σ : TurnstileMatrix (t * s)) :
    (frugalTriPoly F hs σ).totalDegree ≤ 4 * (t - 1) + 2 * (t * s - 1) := by
  have hd := frugalTriPoly_degreeOf_le F hs σ
  have htot := totalDegree_le_sum_degreeOf (frugalTriPoly F hs σ)
  rw [Fin.sum_univ_three] at htot
  omega

/-- Exact monomial-count bound for `Theorem 4`: `frugalTriPoly` has at most
`(2t - 1)² * (2n - 1) = O(n t²)` nonzero monomials. -/
theorem frugalTriPoly_support_card_le (F : Type) [Field F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (σ : TurnstileMatrix (t * s)) :
    (frugalTriPoly F hs σ).support.card ≤
      (2 * (t - 1) + 1) * (2 * (t - 1) + 1) * (2 * (t * s - 1) + 1) := by
  have hd := frugalTriPoly_degreeOf_le F hs σ
  exact trivar_support_card_le (frugalTriPoly F hs σ) hd.1 hd.2.1 hd.2.2

/-- Exact sum-check identity for `Theorem 4` (CGT '20 Eq. 6):
`∑_{w₁, w₂ ∈ Fin t} ∑_{v₃ ∈ Fin n} q(w₁, w₂, v₃) = (triCount (symMatrixOfStream σ) : F)`. -/
theorem frugalTriPoly_sum_eq_triCount (F : Type) [Field F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F)
    {σ : TurnstileMatrix (t * s)} (hloop : IsLooplessMatrixStream σ) :
    ∑ w₁ : Fin t, ∑ w₂ : Fin t, ∑ v₃ : Fin (t * s),
      MvPolynomial.eval ![finCast F t w₁, finCast F t w₂, finCast F (t * s) v₃]
        (frugalTriPoly F hs σ) =
      (triCount (symMatrixOfStream σ) : F) := by
  have ht : t ≤ ringChar F := le_trans (Nat.le_mul_of_pos_right t hs) hn
  rw [turnstile_triangle_identity hloop]
  unfold frugalTriPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C,
    (frugalBSlice_eval_grid F ht hn _ _ _ _ _).1,
    (frugalBSlice_eval_grid F ht hn _ _ _ _ _).2,
    eval_polyInVar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    lagrangeBasis_eval_fin (finCast_injective ht)]
  push_cast
  trans (∑ j : Fin σ.length, ∑ v₃ : Fin (t * s), ∑ w₁ : Fin t, ∑ w₂ : Fin t,
      ((σ[j]).2.2 : F) *
        (symMatrixAt σ j.val (reshape w₁ (unshapeY hs (σ[j]).1)) v₃ : F) *
        (symMatrixAt σ j.val (reshape w₂ (unshapeY hs (σ[j]).2.1)) v₃ : F) *
        (if w₁ = unshapeX hs (σ[j]).1 then 1 else 0) *
        (if w₂ = unshapeX hs (σ[j]).2.1 then 1 else 0))
  · let g : Fin t → Fin t → Fin (t * s) → Fin σ.length → F := fun w₁ w₂ v₃ j =>
      ((σ[j]).2.2 : F) *
        (symMatrixAt σ j.val (reshape w₁ (unshapeY hs (σ[j]).1)) v₃ : F) *
        (symMatrixAt σ j.val (reshape w₂ (unshapeY hs (σ[j]).2.1)) v₃ : F) *
        (if w₁ = unshapeX hs (σ[j]).1 then 1 else 0) *
        (if w₂ = unshapeX hs (σ[j]).2.1 then 1 else 0)
    change (∑ w₁, ∑ w₂, ∑ v₃, ∑ j, g w₁ w₂ v₃ j) = (∑ j, ∑ v₃, ∑ w₁, ∑ w₂, g w₁ w₂ v₃ j)
    calc (∑ w₁, ∑ w₂, ∑ v₃, ∑ j, g w₁ w₂ v₃ j)
        = ∑ w₁, ∑ w₂, ∑ j, ∑ v₃, g w₁ w₂ v₃ j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ w₁, ∑ j, ∑ w₂, ∑ v₃, g w₁ w₂ v₃ j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ w₁, ∑ w₂, ∑ v₃, g w₁ w₂ v₃ j := Finset.sum_comm
      _ = ∑ j, ∑ w₁, ∑ v₃, ∑ w₂, g w₁ w₂ v₃ j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j, ∑ v₃, ∑ w₁, ∑ w₂, g w₁ w₂ v₃ j :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₃ _ => ?_
    rw [Finset.sum_eq_single (unshapeX hs (σ[j]).1)]
    · rw [Finset.sum_eq_single (unshapeX hs (σ[j]).2.1)]
      · simp [reshape_unshape, mul_assoc]
      · intro w₂ _ hw₂
        simp only [Fin.getElem_fin] at hw₂
        simp [hw₂]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro w₁ _ hw₁
      refine Finset.sum_eq_zero fun w₂ _ => ?_
      simp only [Fin.getElem_fin] at hw₁
      simp [hw₁]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Verifier state for `Theorem 4` (`2 * s + 1` field elements): two `s`-length arrays
`b1 y = b̃(r₁, y, r₃)` and `b2 y = b̃(r₂, y, r₃)` plus the nonlinear accumulator `acc = q(r₁, r₂, r₃)`. -/
structure FrugalTriState (F : Type) (s : ℕ) where
  -- Running 1D array `b̃(r₁, y, r₃)` of length `s`.
  b1 : Fin s → F
  -- Running 1D array `b̃(r₂, y, r₃)` of length `s`.
  b2 : Fin s → F
  -- Nonlinear scalar accumulator tracking `q(r₁, r₂, r₃)`.
  acc : F

/-- Single-update streaming transition for `Theorem 4` (`frugalTriStep`). -/
noncomputable def frugalTriStep {F : Type} [Field F] [DecidableEq F] {t s : ℕ} (hs : 0 < s)
    (r : Fin 3 → F) (st : FrugalTriState F s) (e : Fin (t * s) × Fin (t * s) × ℤ) :
    FrugalTriState F s :=
  let u := e.1
  let v := e.2.1
  let Δ := (e.2.2 : F)
  let xu := unshapeX hs u
  let yu := unshapeY hs u
  let xv := unshapeX hs v
  let yv := unshapeY hs v
  let δxu0 := (lagrangeBasis (finCast F t) xu).eval (r 0)
  let δxu1 := (lagrangeBasis (finCast F t) xu).eval (r 1)
  let δxv0 := (lagrangeBasis (finCast F t) xv).eval (r 0)
  let δxv1 := (lagrangeBasis (finCast F t) xv).eval (r 1)
  let δu2 := (lagrangeBasis (finCast F (t * s)) u).eval (r 2)
  let δv2 := (lagrangeBasis (finCast F (t * s)) v).eval (r 2)
  { b1 := fun y =>
      st.b1 y +
        (if y = yu then Δ * δxu0 * δv2 else 0) +
        (if y = yv then Δ * δxv0 * δu2 else 0)
    b2 := fun y =>
      st.b2 y +
        (if y = yu then Δ * δxu1 * δv2 else 0) +
        (if y = yv then Δ * δxv1 * δu2 else 0)
    acc := st.acc + Δ * st.b1 yu * st.b2 yv * δxu0 * δxv1 }

-- Helper: single-edge snoc update formula for `frugalBSlice`.
private theorem frugalBSlice_snoc {F : Type} [Field F] [DecidableEq F] {t s : ℕ} (hs : 0 < s)
    (r : Fin 3 → F) (idx : Fin 3) (τ : TurnstileMatrix (t * s))
    (e : Fin (t * s) × Fin (t * s) × ℤ) (y : Fin s) :
    MvPolynomial.eval r (frugalBSlice F idx (symMatrixOfStream (τ ++ [e])) y) =
      MvPolynomial.eval r (frugalBSlice F idx (symMatrixOfStream τ) y) +
        (if y = unshapeY hs e.1 then
          (e.2.2 : F) * (lagrangeBasis (finCast F t) (unshapeX hs e.1)).eval (r idx) *
            (lagrangeBasis (finCast F (t * s)) e.2.1).eval (r 2) else 0) +
        (if y = unshapeY hs e.2.1 then
          (e.2.2 : F) * (lagrangeBasis (finCast F t) (unshapeX hs e.2.1)).eval (r idx) *
            (lagrangeBasis (finCast F (t * s)) e.1).eval (r 2) else 0) := by
  rw [frugalBSlice_eval, frugalBSlice_eval]
  have hpt : ∀ (x : Fin t) (v₃ : Fin (t * s)),
      (symMatrixOfStream (τ ++ [e]) (reshape x y) v₃ : F) *
        (lagrangeBasis (finCast F t) x).eval (r idx) *
        (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) =
      (symMatrixOfStream τ (reshape x y) v₃ : F) *
        (lagrangeBasis (finCast F t) x).eval (r idx) *
        (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) +
      (if e.1 = reshape x y ∧ e.2.1 = v₃ then
        (e.2.2 : F) * (lagrangeBasis (finCast F t) x).eval (r idx) *
          (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) else 0) +
      (if e.1 = v₃ ∧ e.2.1 = reshape x y then
        (e.2.2 : F) * (lagrangeBasis (finCast F t) x).eval (r idx) *
          (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) else 0) := by
    intro x v₃
    rw [symMatrixOfStream_snoc]
    simp only [Int.cast_add]
    have ha1 : ((if e.1 = reshape x y ∧ e.2.1 = v₃ then e.2.2 else 0 : ℤ) : F) *
        (lagrangeBasis (finCast F t) x).eval (r idx) *
        (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) =
        if e.1 = reshape x y ∧ e.2.1 = v₃ then
          (e.2.2 : F) * (lagrangeBasis (finCast F t) x).eval (r idx) *
            (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) else 0 := by
      split_ifs <;> simp
    have ha2 : ((if e.1 = v₃ ∧ e.2.1 = reshape x y then e.2.2 else 0 : ℤ) : F) *
        (lagrangeBasis (finCast F t) x).eval (r idx) *
        (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) =
        if e.1 = v₃ ∧ e.2.1 = reshape x y then
          (e.2.2 : F) * (lagrangeBasis (finCast F t) x).eval (r idx) *
            (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) else 0 := by
      split_ifs <;> simp
    rw [← ha1, ← ha2]
    ring
  simp only [hpt, Finset.sum_add_distrib]
  have hsum1 : ∀ (a b : Fin (t * s)),
      (∑ x : Fin t, ∑ v₃ : Fin (t * s),
        if a = reshape x y ∧ b = v₃ then
          (e.2.2 : F) * (lagrangeBasis (finCast F t) x).eval (r idx) *
            (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) else 0) =
      if y = unshapeY hs a then
        (e.2.2 : F) * (lagrangeBasis (finCast F t) (unshapeX hs a)).eval (r idx) *
          (lagrangeBasis (finCast F (t * s)) b).eval (r 2) else 0 := by
    intro a b
    by_cases hy : y = unshapeY hs a
    · subst hy
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (unshapeX hs a)]
      · rw [Finset.sum_eq_single b]
        · simp [reshape_unshape]
        · intro v₃ _ hv₃; simp [Ne.symm hv₃]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx
        refine Finset.sum_eq_zero fun v₃ _ => ?_
        have hne : a ≠ reshape x (unshapeY hs a) := by
          intro h; apply hx
          have := congrArg (unshapeX hs) h
          rw [unshapeX_reshape] at this
          exact this.symm
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun v₃ _ => ?_
      have hne : a ≠ reshape x y := by
        intro h; apply hy
        have := congrArg (unshapeY hs) h
        rw [unshapeY_reshape] at this
        exact this.symm
      simp [hne]
  have h1 := hsum1 e.1 e.2.1
  have h2 : (∑ x : Fin t, ∑ v₃ : Fin (t * s),
      if e.1 = v₃ ∧ e.2.1 = reshape x y then
        (e.2.2 : F) * (lagrangeBasis (finCast F t) x).eval (r idx) *
          (lagrangeBasis (finCast F (t * s)) v₃).eval (r 2) else 0) =
      if y = unshapeY hs e.2.1 then
        (e.2.2 : F) * (lagrangeBasis (finCast F t) (unshapeX hs e.2.1)).eval (r idx) *
          (lagrangeBasis (finCast F (t * s)) e.1).eval (r 2) else 0 := by
    have hcomm : ∀ x v₃, (e.1 = v₃ ∧ e.2.1 = reshape x y) ↔ (e.2.1 = reshape x y ∧ e.1 = v₃) :=
      fun _ _ => and_comm
    simp only [hcomm]
    exact hsum1 e.2.1 e.1
  rw [h1, h2]

-- Helper: snoc recurrence for `frugalTriPoly` without unfolding `frugalBSlice`.
private theorem frugalTriPoly_snoc {F : Type} [Field F] [DecidableEq F] {t s : ℕ} (hs : 0 < s)
    (σ : TurnstileMatrix (t * s)) (e : Fin (t * s) × Fin (t * s) × ℤ) :
    frugalTriPoly F hs (σ ++ [e]) =
      frugalTriPoly F hs σ +
        MvPolynomial.C (e.2.2 : F) *
          frugalBSlice F 0 (symMatrixOfStream σ) (unshapeY hs e.1) *
          frugalBSlice F 1 (symMatrixOfStream σ) (unshapeY hs e.2.1) *
          polyInVar 0 (lagrangeBasis (finCast F t) (unshapeX hs e.1)) *
          polyInVar 1 (lagrangeBasis (finCast F t) (unshapeX hs e.2.1)) := by
  let term : ℕ → Fin (t * s) × Fin (t * s) × ℤ → MvPolynomial (Fin 3) F := fun k x =>
    MvPolynomial.C (x.2.2 : F) *
      frugalBSlice F 0 (symMatrixAt (σ ++ [e]) k) (unshapeY hs x.1) *
      frugalBSlice F 1 (symMatrixAt (σ ++ [e]) k) (unshapeY hs x.2.1) *
      polyInVar 0 (lagrangeBasis (finCast F t) (unshapeX hs x.1)) *
      polyInVar 1 (lagrangeBasis (finCast F t) (unshapeX hs x.2.1))
  have h1 : frugalTriPoly F hs (σ ++ [e]) =
      (∑ j : Fin σ.length, term j.val (GetElem.getElem σ j.val j.isLt)) + term σ.length e := by
    unfold frugalTriPoly
    simp only [Fin.getElem_fin]
    exact sum_fin_append_singleton σ e term
  rw [h1]
  have hleft : (∑ j : Fin σ.length, term j.val (GetElem.getElem σ j.val j.isLt)) =
      frugalTriPoly F hs σ := by
    unfold frugalTriPoly
    refine Finset.sum_congr rfl fun j _ => ?_
    have htake : symMatrixAt (σ ++ [e]) j.val = symMatrixAt σ j.val := by
      funext u v
      simp [symMatrixAt, List.take_append_of_le_length (le_of_lt j.isLt)]
    simp only [term, htake, Fin.getElem_fin]
  have hright : term σ.length e =
      MvPolynomial.C (e.2.2 : F) *
        frugalBSlice F 0 (symMatrixOfStream σ) (unshapeY hs e.1) *
        frugalBSlice F 1 (symMatrixOfStream σ) (unshapeY hs e.2.1) *
        polyInVar 0 (lagrangeBasis (finCast F t) (unshapeX hs e.1)) *
        polyInVar 1 (lagrangeBasis (finCast F t) (unshapeX hs e.2.1)) := by
    have htake : symMatrixAt (σ ++ [e]) σ.length = symMatrixOfStream σ := by
      funext u v
      simp [symMatrixAt]
    simp only [term, htake]
  rw [hleft, hright]

/-- Exact streaming invariant for `Theorem 4`: after processing any turnstile stream `σ`,
`b1 y = b̃(r₁, y, r₃)`, `b2 y = b̃(r₂, y, r₃)`, and `acc = q(r₁, r₂, r₃)`. -/
theorem frugalTri_stream_invariant {F : Type} [Field F] [DecidableEq F] {t s : ℕ} (hs : 0 < s)
    (r : Fin 3 → F) (σ : TurnstileMatrix (t * s)) :
    let st := σ.foldl (frugalTriStep hs r) ⟨fun _ => 0, fun _ => 0, 0⟩
    (∀ y : Fin s, st.b1 y = MvPolynomial.eval r (frugalBSlice F 0 (symMatrixOfStream σ) y)) ∧
    (∀ y : Fin s, st.b2 y = MvPolynomial.eval r (frugalBSlice F 1 (symMatrixOfStream σ) y)) ∧
    st.acc = MvPolynomial.eval r (frugalTriPoly F hs σ) := by
  induction σ using List.reverseRecOn with
  | nil =>
      refine ⟨fun y => by simp [frugalBSlice_eval, symMatrixOfStream_nil],
        fun y => by simp [frugalBSlice_eval, symMatrixOfStream_nil],
        by simp [frugalTriPoly]⟩
  | append_singleton σ e ih =>
      rcases ih with ⟨ih1, ih2, ihAcc⟩
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨?_, ?_, ?_⟩
      · intro y
        dsimp only [frugalTriStep]
        rw [ih1 y, frugalBSlice_snoc hs r 0 σ e y]
      · intro y
        dsimp only [frugalTriStep]
        rw [ih2 y, frugalBSlice_snoc hs r 1 σ e y]
      · dsimp only [frugalTriStep]
        rw [ihAcc, ih1 (unshapeY hs e.1), ih2 (unshapeY hs e.2.1),
          frugalTriPoly_snoc hs σ e, map_add]
        simp only [map_mul, MvPolynomial.eval_C, eval_polyInVar]

/-- **`Theorem 4` Frugal `[nt², s]`-Scheme for `TriangleCount` (`frugalTriangleScheme`):**
Verifier uses `vcost = 2 * s + 1` field elements (`b1`, `b2`, `acc`), Prover streams trivariate
`q̂` with coordinate degrees `≤ (2(t - 1), 2(t - 1), 2(n - 1))`
(`hcost = (2(t - 1) + 1)² * (2(n - 1) + 1) = O(n t²)` monomials). -/
noncomputable def frugalTriangleScheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (t s : ℕ) (hs : 0 < s) :
    AnnotatedScheme (Fin (t * s) × Fin (t * s) × ℤ) (FrugalTriState F s)
      (MvPolynomial (Fin 3) F) F (Fin 3 → F) where
  hcost := (2 * (t - 1) + 1) * (2 * (t - 1) + 1) * (2 * (t * s - 1) + 1)
  vcost := 2 * s + 1
  init _ := ⟨fun _ => 0, fun _ => 0, 0⟩
  step r st e := frugalTriStep hs r st e
  verify r st qhat :=
    if qhat.degreeOf 0 ≤ 2 * (t - 1) ∧ qhat.degreeOf 1 ≤ 2 * (t - 1) ∧
        qhat.degreeOf 2 ≤ 2 * (t * s - 1) ∧ MvPolynomial.eval r qhat = st.acc then
      some (∑ w₁ : Fin t, ∑ w₂ : Fin t, ∑ v₃ : Fin (t * s),
        MvPolynomial.eval ![finCast F t w₁, finCast F t w₂, finCast F (t * s) v₃] qhat)
    else none

/-- Unfolded evaluation of `frugalTriangleScheme`. -/
theorem frugalTriangleScheme_eval (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (r : Fin 3 → F) (σ : TurnstileMatrix (t * s))
    (qhat : MvPolynomial (Fin 3) F) :
    (frugalTriangleScheme F t s hs).eval r σ qhat =
      if qhat.degreeOf 0 ≤ 2 * (t - 1) ∧ qhat.degreeOf 1 ≤ 2 * (t - 1) ∧
          qhat.degreeOf 2 ≤ 2 * (t * s - 1) ∧
          MvPolynomial.eval r qhat = MvPolynomial.eval r (frugalTriPoly F hs σ) then
        some (∑ w₁ : Fin t, ∑ w₂ : Fin t, ∑ v₃ : Fin (t * s),
          MvPolynomial.eval ![finCast F t w₁, finCast F t w₂, finCast F (t * s) v₃] qhat)
      else none := by
  have hinv := (frugalTri_stream_invariant (F := F) hs r σ).2.2
  change (if qhat.degreeOf 0 ≤ 2 * (t - 1) ∧ qhat.degreeOf 1 ≤ 2 * (t - 1) ∧
      qhat.degreeOf 2 ≤ 2 * (t * s - 1) ∧
      MvPolynomial.eval r qhat = (σ.foldl (frugalTriStep hs r) ⟨fun _ => 0, fun _ => 0, 0⟩).acc then
      some (∑ w₁ : Fin t, ∑ w₂ : Fin t, ∑ v₃ : Fin (t * s),
        MvPolynomial.eval ![finCast F t w₁, finCast F t w₂, finCast F (t * s) v₃] qhat)
      else none) = _
  rw [hinv]

/-- **`Theorem 4` (CGT '20 Frugal `[nt², s]`-Scheme for `TriangleCount`):**
For any `t, s` with `0 < s` and `t * s ≤ ringChar F`, `frugalTriangleScheme F t s hs` computes
`triCount` over loopless turnstile streams with perfect completeness (`ε_c = 0`), multivariate
Schwartz–Zippel soundness error at most `(4(t - 1) + 2(n - 1)) / |F|`,
`hcost = (2(t - 1) + 1)² * (2(n - 1) + 1) = O(nt²)`, and `vcost = 2 * s + 1 = O(s)`. -/
theorem cgt20_theorem4_frugal_triangle_scheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F) :
    (frugalTriangleScheme F t s hs).SolvesOn IsLooplessMatrixStream
      (fun σ => (triCount (symMatrixOfStream σ) : F))
      (frugalTriPoly F hs) ((4 * (t - 1) + 2 * (t * s - 1)) * (Fintype.card F) ^ 2) ∧
    (frugalTriangleScheme F t s hs).hcost =
      (2 * (t - 1) + 1) * (2 * (t - 1) + 1) * (2 * (t * s - 1) + 1) ∧
    (frugalTriangleScheme F t s hs).vcost = 2 * s + 1 := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · intro σ hloop r
    rw [frugalTriangleScheme_eval]
    have hd := frugalTriPoly_degreeOf_le F hs σ
    simp only [hd.1, hd.2.1, hd.2.2, and_self, ↓reduceIte,
      frugalTriPoly_sum_eq_triCount F hs hn hloop]
  · intro σ hloop qhat
    by_cases hdeg : qhat.degreeOf 0 ≤ 2 * (t - 1) ∧ qhat.degreeOf 1 ≤ 2 * (t - 1) ∧
        qhat.degreeOf 2 ≤ 2 * (t * s - 1)
    · by_cases heq : qhat = frugalTriPoly F hs σ
      · subst heq
        have hempty : (frugalTriangleScheme F t s hs).badCoins
            (fun σ => (triCount (symMatrixOfStream σ) : F)) σ (frugalTriPoly F hs σ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            frugalTriangleScheme_eval, hdeg.1, hdeg.2.1, hdeg.2.2, and_self, ↓reduceIte,
            frugalTriPoly_sum_eq_triCount F hs hn hloop] at hr
          exact hr.2 rfl
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · have hqtot : qhat.totalDegree ≤ 4 * (t - 1) + 2 * (t * s - 1) := by
          have ht := totalDegree_le_sum_degreeOf qhat
          rw [Fin.sum_univ_three] at ht
          omega
        have hsub : (frugalTriangleScheme F t s hs).badCoins
            (fun σ => (triCount (symMatrixOfStream σ) : F)) σ qhat ⊆
            Finset.univ.filter fun r : Fin 3 → F =>
              MvPolynomial.eval r qhat = MvPolynomial.eval r (frugalTriPoly F hs σ) := by
          intro r hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            frugalTriangleScheme_eval] at hr ⊢
          split_ifs at hr with hc
          · exact hc.2.2.2
          · exact absurd rfl hr.1
        exact le_trans (Finset.card_le_card hsub)
          (trivar_agree_count_le heq hqtot (frugalTriPoly_totalDegree_le F hs σ))
    · have hempty : (frugalTriangleScheme F t s hs).badCoins
          (fun σ => (triCount (symMatrixOfStream σ) : F)) σ qhat = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
          frugalTriangleScheme_eval] at hr
        have hneg : ¬(qhat.degreeOf 0 ≤ 2 * (t - 1) ∧ qhat.degreeOf 1 ≤ 2 * (t - 1) ∧
            qhat.degreeOf 2 ≤ 2 * (t * s - 1) ∧
            MvPolynomial.eval r qhat = MvPolynomial.eval r (frugalTriPoly F hs σ)) :=
          fun hc => hdeg ⟨hc.1, hc.2.1, hc.2.2.1⟩
        simp only [hneg, ↓reduceIte] at hr
        exact hr.1 rfl
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

end Theorem4Frugal

/-! ## Section 4: `Lemma 6` (`InducedEdgeCount`) & `Lemma 7` (`CrossEdgeCount`) -/

section InducedAndCrossEdgeCount

/-- Stream tokens for unified `InducedEdgeCount` / `CrossEdgeCount` (including interleaved
adjacency-list arrivals for `Theorem 11` and incremental prefix updates for `Theorem 13`). -/
inductive EdgeSubsetItem (n : ℕ) where
  -- Edge update `(u, v, Δ)`: adds `Δ` to `A(u, v)` (and also `A(v, u)` in undirected mode).
  | edge (u v : Fin n) (Δ : ℤ)
  -- Left-subset vertex update `(v, Δ)`: adds `Δ` to `B(v)` (and `C(v)` in induced mode).
  | vertA (v : Fin n) (Δ : ℤ)
  -- Right-subset vertex update `(v, Δ)`: adds `Δ` to `C(v)` (used in `CrossEdgeCount`).
  | vertB (v : Fin n) (Δ : ℤ)
  -- Delimiter: accumulates `∑_{v₁, v₂} B(v₁) C(v₂) A(v₁, v₂)` and clears both `B` and `C`.
  | delim
  -- Prefix delimiter: accumulates `∑_{v₁, v₂} B(v₁) C(v₂) A(v₁, v₂)`, keeps `B`, clears `C`
  -- (used in `Theorem 13` `TopoSort` where `U_{i+1} = U_i ∪ {v_{i+1}}`).
  | delimKeepA
  deriving DecidableEq

/-- Exact semantic snapshot state of an `EdgeSubsetItem n` stream (tracking current matrix `A`,
active subset vectors `B, C`, and accumulated sum `total`). -/
structure EdgeSubsetSpecState (n : ℕ) where
  -- Current adjacency matrix `A(v₁, v₂)`.
  mat : Fin n → Fin n → ℤ
  -- Current left subset vector `B(v₁)`.
  vecB : Fin n → ℤ
  -- Current right subset vector `C(v₂)`.
  vecC : Fin n → ℤ
  -- Running bilinear sum `∑_i ∑_{v₁, v₂} B_i(v₁) C_i(v₂) A_i(v₁, v₂)`.
  total : ℤ

/-- Single-token semantic transition of `EdgeSubsetSpecState`. When `symEdge = true`, edge updates
are symmetric (`A(u, v)` and `A(v, u)`) and `.vertA` updates both `vecB` and `vecC` (induced mode);
when `symEdge = false`, edge updates are directed (`A(u, v)`) and `.vertA`/`.vertB` update `vecB`
and `vecC` independently (`CrossEdgeCount` mode). -/
def edgeSubsetSpecStep {n : ℕ} (symEdge : Bool) (st : EdgeSubsetSpecState n) :
    EdgeSubsetItem n → EdgeSubsetSpecState n
  | .edge u v Δ =>
      { st with
        mat := fun x y =>
          st.mat x y +
            (if u = x ∧ v = y then Δ else 0) +
            (if symEdge ∧ u = y ∧ v = x then Δ else 0) }
  | .vertA v Δ =>
      { st with
        vecB := fun x => st.vecB x + if x = v then Δ else 0
        vecC := if symEdge then (fun x => st.vecC x + if x = v then Δ else 0) else st.vecC }
  | .vertB v Δ =>
      { st with vecC := fun x => st.vecC x + if x = v then Δ else 0 }
  | .delim =>
      { st with
        vecB := fun _ => 0
        vecC := fun _ => 0
        total := st.total + ∑ v₁ : Fin n, ∑ v₂ : Fin n, st.vecB v₁ * st.vecC v₂ * st.mat v₁ v₂ }
  | .delimKeepA =>
      { st with
        vecC := fun _ => 0
        total := st.total + ∑ v₁ : Fin n, ∑ v₂ : Fin n, st.vecB v₁ * st.vecC v₂ * st.mat v₁ v₂ }

/-- Semantic execution of an `EdgeSubsetItem n` stream from the all-zero state. -/
def runEdgeSubsetSpec {n : ℕ} (symEdge : Bool) (σ : List (EdgeSubsetItem n)) :
    EdgeSubsetSpecState n :=
  σ.foldl (edgeSubsetSpecStep symEdge) ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩

/-- Exact target value `total` computed by an `EdgeSubsetItem n` stream. -/
def edgeSubsetTarget {n : ℕ} (symEdge : Bool) (σ : List (EdgeSubsetItem n)) : ℤ :=
  (runEdgeSubsetSpec symEdge σ).total

/-- Asymmetric vertex reshaping `Fin t₁ × Fin s₁ ≃ Fin n ≃ Fin t₂ × Fin s₂` with `n = t₁ * s₁`
and `hdim : t₁ * s₁ = t₂ * s₂`. -/
def unshapeX₂ {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₂ : 0 < s₂)
    (v : Fin (t₁ * s₁)) : Fin t₂ :=
  unshapeX hs₂ (Fin.cast hdim v)

/-- Second coordinate of the right-hand reshaping `Fin (t₁ * s₁) → Fin s₂`. -/
def unshapeY₂ {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₂ : 0 < s₂)
    (v : Fin (t₁ * s₁)) : Fin s₂ :=
  unshapeY hs₂ (Fin.cast hdim v)

/-- Inverse of right-hand reshaping `(x₂, y₂) ↦ Fin (t₁ * s₁)`. -/
def reshape₂ {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂)
    (x₂ : Fin t₂) (y₂ : Fin s₂) : Fin (t₁ * s₁) :=
  Fin.cast hdim.symm (reshape x₂ y₂)

/-- Round-trip `reshape₂ hdim (unshapeX₂ hdim hs₂ v) (unshapeY₂ hdim hs₂ v) = v`. -/
@[simp] theorem reshape₂_unshape₂ {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₂ : 0 < s₂)
    (v : Fin (t₁ * s₁)) :
    reshape₂ hdim (unshapeX₂ hdim hs₂ v) (unshapeY₂ hdim hs₂ v) = v := by
  simp [reshape₂, unshapeX₂, unshapeY₂]

/-- Round-trip `unshapeX₂ hdim hs₂ (reshape₂ hdim x₂ y₂) = x₂`. -/
@[simp] theorem unshapeX₂_reshape₂ {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₂ : 0 < s₂)
    (x₂ : Fin t₂) (y₂ : Fin s₂) :
    unshapeX₂ hdim hs₂ (reshape₂ hdim x₂ y₂) = x₂ := by
  simp [reshape₂, unshapeX₂]

/-- Round-trip `unshapeY₂ hdim hs₂ (reshape₂ hdim x₂ y₂) = y₂`. -/
@[simp] theorem unshapeY₂_reshape₂ {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₂ : 0 < s₂)
    (x₂ : Fin t₂) (y₂ : Fin s₂) :
    unshapeY₂ hdim hs₂ (reshape₂ hdim x₂ y₂) = y₂ := by
  simp [reshape₂, unshapeY₂]

/-- Explicit equivalence `Fin t₂ × Fin s₂ ≃ Fin (t₁ * s₁)` along `hdim : t₁ * s₁ = t₂ * s₂`. -/
def reshapeEquiv₂ {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₂ : 0 < s₂) :
    Fin t₂ × Fin s₂ ≃ Fin (t₁ * s₁) where
  toFun p := reshape₂ hdim p.1 p.2
  invFun v := (unshapeX₂ hdim hs₂ v, unshapeY₂ hdim hs₂ v)
  left_inv p := Prod.ext (unshapeX₂_reshape₂ hdim hs₂ p.1 p.2) (unshapeY₂_reshape₂ hdim hs₂ p.1 p.2)
  right_inv v := reshape₂_unshape₂ hdim hs₂ v

/-- Single-delimiter bivariate polynomial contribution (CGT '20 Eq. 10) for snapshot `(A, B, C)`:
`∑_{y₁, y₂} b̃(X₁, y₁) · c̃(X₂, y₂) · ã(X₁, y₁, X₂, y₂)`. -/
noncomputable def delimPoly (F : Type) [Field F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂)
    (st : EdgeSubsetSpecState (t₁ * s₁)) : MvPolynomial (Fin 2) F :=
  ∑ y₁ : Fin s₁, ∑ y₂ : Fin s₂,
    polyInVar 0 (lde1D (finCast F t₁) (fun x₁ => (st.vecB (reshape x₁ y₁) : F))) *
    polyInVar 1 (lde1D (finCast F t₂) (fun x₂ => (st.vecC (reshape₂ hdim x₂ y₂) : F))) *
    bivarLde (finCast F t₁) (finCast F t₂)
      (fun x₁ x₂ => (st.mat (reshape x₁ y₁) (reshape₂ hdim x₂ y₂) : F))

/-- Coordinate degree bounds of `delimPoly`: `deg₀ ≤ 2(t₁ - 1)` and `deg₁ ≤ 2(t₂ - 1)`. -/
theorem delimPoly_degreeOf_le (F : Type) [Field F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂)
    (st : EdgeSubsetSpecState (t₁ * s₁)) :
    (delimPoly F hdim st).degreeOf 0 ≤ 2 * (t₁ - 1) ∧
    (delimPoly F hdim st).degreeOf 1 ≤ 2 * (t₂ - 1) := by
  constructor
  · unfold delimPoly
    refine degreeOf_sum_le 0 _ _ _ fun y₁ _ => degreeOf_sum_le 0 _ _ _ fun y₂ _ => ?_
    have h1 := MvPolynomial.degreeOf_mul_le (0 : Fin 2)
      (polyInVar 0 (lde1D (finCast F t₁) (fun x₁ => (st.vecB (reshape x₁ y₁) : F))) *
       polyInVar 1 (lde1D (finCast F t₂) (fun x₂ => (st.vecC (reshape₂ hdim x₂ y₂) : F))))
      (bivarLde (finCast F t₁) (finCast F t₂)
        (fun x₁ x₂ => (st.mat (reshape x₁ y₁) (reshape₂ hdim x₂ y₂) : F)))
    have h2 := MvPolynomial.degreeOf_mul_le (0 : Fin 2)
      (polyInVar 0 (lde1D (finCast F t₁) (fun x₁ => (st.vecB (reshape x₁ y₁) : F))))
      (polyInVar 1 (lde1D (finCast F t₂) (fun x₂ => (st.vecC (reshape₂ hdim x₂ y₂) : F))))
    have hp0 := degreeOf_polyInVar_le (0 : Fin 2) (0 : Fin 2)
      (lde1D (finCast F t₁) (fun x₁ => (st.vecB (reshape x₁ y₁) : F)))
    have hp1 := degreeOf_polyInVar_le (1 : Fin 2) (0 : Fin 2)
      (lde1D (finCast F t₂) (fun x₂ => (st.vecC (reshape₂ hdim x₂ y₂) : F)))
    have hl0 := lde1D_natDegree_le (finCast F t₁) (fun x₁ => (st.vecB (reshape x₁ y₁) : F))
    have hb := (bivarLde_degreeOf_le (finCast F t₁) (finCast F t₂)
      (fun x₁ x₂ => (st.mat (reshape x₁ y₁) (reshape₂ hdim x₂ y₂) : F))).1
    simp at hp0 hp1
    omega
  · unfold delimPoly
    refine degreeOf_sum_le 1 _ _ _ fun y₁ _ => degreeOf_sum_le 1 _ _ _ fun y₂ _ => ?_
    have h1 := MvPolynomial.degreeOf_mul_le (1 : Fin 2)
      (polyInVar 0 (lde1D (finCast F t₁) (fun x₁ => (st.vecB (reshape x₁ y₁) : F))) *
       polyInVar 1 (lde1D (finCast F t₂) (fun x₂ => (st.vecC (reshape₂ hdim x₂ y₂) : F))))
      (bivarLde (finCast F t₁) (finCast F t₂)
        (fun x₁ x₂ => (st.mat (reshape x₁ y₁) (reshape₂ hdim x₂ y₂) : F)))
    have h2 := MvPolynomial.degreeOf_mul_le (1 : Fin 2)
      (polyInVar 0 (lde1D (finCast F t₁) (fun x₁ => (st.vecB (reshape x₁ y₁) : F))))
      (polyInVar 1 (lde1D (finCast F t₂) (fun x₂ => (st.vecC (reshape₂ hdim x₂ y₂) : F))))
    have hp0 := degreeOf_polyInVar_le (0 : Fin 2) (1 : Fin 2)
      (lde1D (finCast F t₁) (fun x₁ => (st.vecB (reshape x₁ y₁) : F)))
    have hp1 := degreeOf_polyInVar_le (1 : Fin 2) (1 : Fin 2)
      (lde1D (finCast F t₂) (fun x₂ => (st.vecC (reshape₂ hdim x₂ y₂) : F)))
    have hl1 := lde1D_natDegree_le (finCast F t₂) (fun x₂ => (st.vecC (reshape₂ hdim x₂ y₂) : F))
    have hb := (bivarLde_degreeOf_le (finCast F t₁) (finCast F t₂)
      (fun x₁ x₂ => (st.mat (reshape x₁ y₁) (reshape₂ hdim x₂ y₂) : F))).2
    simp at hp0 hp1
    omega

/-- Exact grid sum of `delimPoly` equals the bilinear form
`∑_{v₁, v₂} B(v₁) · C(v₂) · A(v₁, v₂)` in `F`. -/
theorem delimPoly_sum_eq (F : Type) [Field F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (ht₁ : t₁ ≤ ringChar F) (ht₂ : t₂ ≤ ringChar F)
    (st : EdgeSubsetSpecState (t₁ * s₁)) :
    ∑ x₁ : Fin t₁, ∑ x₂ : Fin t₂,
      MvPolynomial.eval ![finCast F t₁ x₁, finCast F t₂ x₂] (delimPoly F hdim st) =
    ((∑ v₁ : Fin (t₁ * s₁), ∑ v₂ : Fin (t₁ * s₁),
        st.vecB v₁ * st.vecC v₂ * st.mat v₁ v₂ : ℤ) : F) := by
  unfold delimPoly
  simp only [map_sum, map_mul, eval_polyInVar, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, lde1D_eval_fin (finCast_injective ht₁),
    lde1D_eval_fin (finCast_injective ht₂),
    bivarLde_eval_grid (finCast_injective ht₁) (finCast_injective ht₂)]
  push_cast
  rw [← Equiv.sum_comp (reshapeEquiv hs₁), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [← Equiv.sum_comp (reshapeEquiv₂ hdim hs₂), Fintype.sum_prod_type]
  rfl

/-- Exact bivariate polynomial `p(X₁, X₂)` accumulated across all delimiters of an
`EdgeSubsetItem` stream (CGT '20 Eq. 10). -/
noncomputable def edgeSubsetPoly (F : Type) [Field F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (symEdge : Bool) :
    List (EdgeSubsetItem (t₁ * s₁)) → MvPolynomial (Fin 2) F :=
  fun σ =>
    (σ.foldl (fun (acc : EdgeSubsetSpecState (t₁ * s₁) × MvPolynomial (Fin 2) F) it =>
      let st' := edgeSubsetSpecStep symEdge acc.1 it
      match it with
      | .delim | .delimKeepA => (st', acc.2 + delimPoly F hdim acc.1)
      | _ => (st', acc.2))
      (⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩, 0)).2

-- First coordinate of the fold equals `runEdgeSubsetSpec`.
private theorem edgeSubsetPoly_fst_eq (F : Type) [Field F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (symEdge : Bool)
    (σ : List (EdgeSubsetItem (t₁ * s₁))) :
    (σ.foldl (fun (acc : EdgeSubsetSpecState (t₁ * s₁) × MvPolynomial (Fin 2) F) it =>
      let st' := edgeSubsetSpecStep symEdge acc.1 it
      match it with
      | .delim | .delimKeepA => (st', acc.2 + delimPoly F hdim acc.1)
      | _ => (st', acc.2))
      (⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩, 0)).1 = runEdgeSubsetSpec symEdge σ := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton σ it ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, runEdgeSubsetSpec] at ih ⊢
      cases it <;> simp [ih]

/-- Coordinate degree bounds of `edgeSubsetPoly`: `deg₀ ≤ 2(t₁ - 1)`, `deg₁ ≤ 2(t₂ - 1)`,
`totalDegree ≤ 2(t₁ - 1) + 2(t₂ - 1)`, and monomial support `≤ (2t₁ - 1)(2t₂ - 1)`. -/
theorem edgeSubsetPoly_degree_bounds (F : Type) [Field F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (symEdge : Bool)
    (σ : List (EdgeSubsetItem (t₁ * s₁))) :
    (edgeSubsetPoly F hdim symEdge σ).degreeOf 0 ≤ 2 * (t₁ - 1) ∧
    (edgeSubsetPoly F hdim symEdge σ).degreeOf 1 ≤ 2 * (t₂ - 1) ∧
    (edgeSubsetPoly F hdim symEdge σ).totalDegree ≤ 2 * (t₁ - 1) + 2 * (t₂ - 1) ∧
    (edgeSubsetPoly F hdim symEdge σ).support.card ≤
      (2 * (t₁ - 1) + 1) * (2 * (t₂ - 1) + 1) := by
  have hdeg : (edgeSubsetPoly F hdim symEdge σ).degreeOf 0 ≤ 2 * (t₁ - 1) ∧
      (edgeSubsetPoly F hdim symEdge σ).degreeOf 1 ≤ 2 * (t₂ - 1) := by
    induction σ using List.reverseRecOn with
    | nil => simp [edgeSubsetPoly]
    | append_singleton σ it ih =>
        unfold edgeSubsetPoly at ih ⊢
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases it with
        | edge u v Δ => exact ih
        | vertA v Δ => exact ih
        | vertB v Δ => exact ih
        | delim =>
            have hd := delimPoly_degreeOf_le F hdim
              (σ.foldl (fun (acc : EdgeSubsetSpecState (t₁ * s₁) × MvPolynomial (Fin 2) F) it =>
                let st' := edgeSubsetSpecStep symEdge acc.1 it
                match it with
                | .delim | .delimKeepA => (st', acc.2 + delimPoly F hdim acc.1)
                | _ => (st', acc.2))
                (⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩, 0)).1
            exact ⟨le_trans (MvPolynomial.degreeOf_add_le 0 _ _) (max_le ih.1 hd.1),
              le_trans (MvPolynomial.degreeOf_add_le 1 _ _) (max_le ih.2 hd.2)⟩
        | delimKeepA =>
            have hd := delimPoly_degreeOf_le F hdim
              (σ.foldl (fun (acc : EdgeSubsetSpecState (t₁ * s₁) × MvPolynomial (Fin 2) F) it =>
                let st' := edgeSubsetSpecStep symEdge acc.1 it
                match it with
                | .delim | .delimKeepA => (st', acc.2 + delimPoly F hdim acc.1)
                | _ => (st', acc.2))
                (⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩, 0)).1
            exact ⟨le_trans (MvPolynomial.degreeOf_add_le 0 _ _) (max_le ih.1 hd.1),
              le_trans (MvPolynomial.degreeOf_add_le 1 _ _) (max_le ih.2 hd.2)⟩
  have htot : (edgeSubsetPoly F hdim symEdge σ).totalDegree ≤ 2 * (t₁ - 1) + 2 * (t₂ - 1) := by
    have ht := totalDegree_le_sum_degreeOf (edgeSubsetPoly F hdim symEdge σ)
    rw [Fin.sum_univ_two] at ht
    omega
  exact ⟨hdeg.1, hdeg.2, htot, bivar_support_card_le _ hdeg.1 hdeg.2⟩

/-- Exact grid-sum identity for `edgeSubsetPoly` (CGT '20 Eq. 9 & Eq. 12):
`∑_{x₁, x₂} p(x₁, x₂) = (edgeSubsetTarget symEdge σ : F)`. -/
theorem edgeSubsetPoly_sum_eq_target (F : Type) [Field F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (ht₁ : t₁ ≤ ringChar F) (ht₂ : t₂ ≤ ringChar F) (symEdge : Bool)
    (σ : List (EdgeSubsetItem (t₁ * s₁))) :
    ∑ x₁ : Fin t₁, ∑ x₂ : Fin t₂,
      MvPolynomial.eval ![finCast F t₁ x₁, finCast F t₂ x₂]
        (edgeSubsetPoly F hdim symEdge σ) =
      (edgeSubsetTarget symEdge σ : F) := by
  induction σ using List.reverseRecOn with
  | nil => simp [edgeSubsetPoly, edgeSubsetTarget, runEdgeSubsetSpec]
  | append_singleton σ it ih =>
      have hfst := edgeSubsetPoly_fst_eq F hdim symEdge σ
      have hpair : (σ.foldl (fun (acc : EdgeSubsetSpecState (t₁ * s₁) × MvPolynomial (Fin 2) F) it =>
          let st' := edgeSubsetSpecStep symEdge acc.1 it
          match it with
          | .delim | .delimKeepA => (st', acc.2 + delimPoly F hdim acc.1)
          | _ => (st', acc.2))
          (⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩, 0)) =
          (runEdgeSubsetSpec symEdge σ, edgeSubsetPoly F hdim symEdge σ) :=
        Prod.ext hfst rfl
      cases it with
      | edge u v Δ =>
          have hp : edgeSubsetPoly F hdim symEdge (σ ++ [EdgeSubsetItem.edge u v Δ]) =
              edgeSubsetPoly F hdim symEdge σ := by
            unfold edgeSubsetPoly; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hpair]
          have ht : edgeSubsetTarget symEdge (σ ++ [EdgeSubsetItem.edge u v Δ]) =
              edgeSubsetTarget symEdge σ := by
            unfold edgeSubsetTarget runEdgeSubsetSpec
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
          rw [hp, ht, ih]
      | vertA v Δ =>
          have hp : edgeSubsetPoly F hdim symEdge (σ ++ [EdgeSubsetItem.vertA v Δ]) =
              edgeSubsetPoly F hdim symEdge σ := by
            unfold edgeSubsetPoly; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hpair]
          have ht : edgeSubsetTarget symEdge (σ ++ [EdgeSubsetItem.vertA v Δ]) =
              edgeSubsetTarget symEdge σ := by
            unfold edgeSubsetTarget runEdgeSubsetSpec
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
          rw [hp, ht, ih]
      | vertB v Δ =>
          have hp : edgeSubsetPoly F hdim symEdge (σ ++ [EdgeSubsetItem.vertB v Δ]) =
              edgeSubsetPoly F hdim symEdge σ := by
            unfold edgeSubsetPoly; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hpair]
          have ht : edgeSubsetTarget symEdge (σ ++ [EdgeSubsetItem.vertB v Δ]) =
              edgeSubsetTarget symEdge σ := by
            unfold edgeSubsetTarget runEdgeSubsetSpec
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
          rw [hp, ht, ih]
      | delim =>
          have hp : edgeSubsetPoly F hdim symEdge (σ ++ [EdgeSubsetItem.delim]) =
              edgeSubsetPoly F hdim symEdge σ + delimPoly F hdim (runEdgeSubsetSpec symEdge σ) := by
            unfold edgeSubsetPoly; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hpair]
          have ht : edgeSubsetTarget symEdge (σ ++ [EdgeSubsetItem.delim]) =
              edgeSubsetTarget symEdge σ +
                ∑ v₁ : Fin (t₁ * s₁), ∑ v₂ : Fin (t₁ * s₁),
                  (runEdgeSubsetSpec symEdge σ).vecB v₁ *
                  (runEdgeSubsetSpec symEdge σ).vecC v₂ *
                  (runEdgeSubsetSpec symEdge σ).mat v₁ v₂ := by
            unfold edgeSubsetTarget runEdgeSubsetSpec
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
          rw [hp, ht, Int.cast_add]
          simp only [map_add, Finset.sum_add_distrib]
          rw [ih, delimPoly_sum_eq F hdim hs₁ hs₂ ht₁ ht₂]
      | delimKeepA =>
          have hp : edgeSubsetPoly F hdim symEdge (σ ++ [EdgeSubsetItem.delimKeepA]) =
              edgeSubsetPoly F hdim symEdge σ + delimPoly F hdim (runEdgeSubsetSpec symEdge σ) := by
            unfold edgeSubsetPoly; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hpair]
          have ht : edgeSubsetTarget symEdge (σ ++ [EdgeSubsetItem.delimKeepA]) =
              edgeSubsetTarget symEdge σ +
                ∑ v₁ : Fin (t₁ * s₁), ∑ v₂ : Fin (t₁ * s₁),
                  (runEdgeSubsetSpec symEdge σ).vecB v₁ *
                  (runEdgeSubsetSpec symEdge σ).vecC v₂ *
                  (runEdgeSubsetSpec symEdge σ).mat v₁ v₂ := by
            unfold edgeSubsetTarget runEdgeSubsetSpec
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
          rw [hp, ht, Int.cast_add]
          simp only [map_add, Finset.sum_add_distrib]
          rw [ih, delimPoly_sum_eq F hdim hs₁ hs₂ ht₁ ht₂]

/-- Verifier state for `Lemma 6` / `Lemma 7` (`s₁ * s₂ + s₁ + s₂ + 1` field elements):
maintains `ã(r₁, y₁, r₂, y₂)` (`s₁ × s₂`), `b̃(r₁, y₁)` (`s₁`), `c̃(r₂, y₂)` (`s₂`), and
nonlinear accumulator `acc = p(r₁, r₂)`. -/
structure EdgeSubsetState (F : Type) (s₁ s₂ : ℕ) where
  -- Running 2D array `ã(r₁, y₁, r₂, y₂)` of size `s₁ * s₂`.
  arrA : Fin s₁ → Fin s₂ → F
  -- Running 1D array `b̃(r₁, y₁)` of length `s₁`.
  arrB : Fin s₁ → F
  -- Running 1D array `c̃(r₂, y₂)` of length `s₂`.
  arrC : Fin s₂ → F
  -- Nonlinear scalar accumulator tracking `p(r₁, r₂)` via CGT '20 Eq. (11).
  acc : F

/-- Single-token streaming verifier transition for `Lemma 6` / `Lemma 7` (CGT '20 Eq. 11). -/
noncomputable def edgeSubsetStep {F : Type} [Field F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (symEdge : Bool) (r : Fin 2 → F) (st : EdgeSubsetState F s₁ s₂) :
    EdgeSubsetItem (t₁ * s₁) → EdgeSubsetState F s₁ s₂
  | .edge u v Δ =>
      let δu0 := (lagrangeBasis (finCast F t₁) (unshapeX hs₁ u)).eval (r 0)
      let δv1 := (lagrangeBasis (finCast F t₂) (unshapeX₂ hdim hs₂ v)).eval (r 1)
      let δv0 := (lagrangeBasis (finCast F t₁) (unshapeX hs₁ v)).eval (r 0)
      let δu1 := (lagrangeBasis (finCast F t₂) (unshapeX₂ hdim hs₂ u)).eval (r 1)
      let yu1 := unshapeY hs₁ u
      let yv2 := unshapeY₂ hdim hs₂ v
      let yv1 := unshapeY hs₁ v
      let yu2 := unshapeY₂ hdim hs₂ u
      { st with
        arrA := fun y₁ y₂ =>
          st.arrA y₁ y₂ +
            (if y₁ = yu1 ∧ y₂ = yv2 then (Δ : F) * δu0 * δv1 else 0) +
            (if symEdge ∧ y₁ = yv1 ∧ y₂ = yu2 then (Δ : F) * δv0 * δu1 else 0) }
  | .vertA v Δ =>
      let δ0 := (lagrangeBasis (finCast F t₁) (unshapeX hs₁ v)).eval (r 0)
      let δ1 := (lagrangeBasis (finCast F t₂) (unshapeX₂ hdim hs₂ v)).eval (r 1)
      let y1 := unshapeY hs₁ v
      let y2 := unshapeY₂ hdim hs₂ v
      { st with
        arrB := fun y => st.arrB y + if y = y1 then (Δ : F) * δ0 else 0
        arrC := if symEdge then
          (fun y => st.arrC y + if y = y2 then (Δ : F) * δ1 else 0) else st.arrC }
  | .vertB v Δ =>
      let δ1 := (lagrangeBasis (finCast F t₂) (unshapeX₂ hdim hs₂ v)).eval (r 1)
      let y2 := unshapeY₂ hdim hs₂ v
      { st with arrC := fun y => st.arrC y + if y = y2 then (Δ : F) * δ1 else 0 }
  | .delim =>
      { st with
        arrB := fun _ => 0
        arrC := fun _ => 0
        acc := st.acc + ∑ y₁ : Fin s₁, ∑ y₂ : Fin s₂, st.arrB y₁ * st.arrC y₂ * st.arrA y₁ y₂ }
  | .delimKeepA =>
      { st with
        arrC := fun _ => 0
        acc := st.acc + ∑ y₁ : Fin s₁, ∑ y₂ : Fin s₂, st.arrB y₁ * st.arrC y₂ * st.arrA y₁ y₂ }

/-- Exact streaming invariant for `edgeSubsetStep`: after any stream `σ`, `arrA`, `arrB`, `arrC`
match the exact LDE evaluations of `runEdgeSubsetSpec`, and `acc = eval r (edgeSubsetPoly ...)`. -/
theorem edgeSubset_stream_invariant {F : Type} [Field F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (symEdge : Bool) (r : Fin 2 → F) (σ : List (EdgeSubsetItem (t₁ * s₁))) :
    let st := σ.foldl (edgeSubsetStep hdim hs₁ hs₂ symEdge r)
      ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩
    let sp := runEdgeSubsetSpec symEdge σ
    (∀ y₁ y₂, st.arrA y₁ y₂ = MvPolynomial.eval r
      (bivarLde (finCast F t₁) (finCast F t₂)
        (fun x₁ x₂ => (sp.mat (reshape x₁ y₁) (reshape₂ hdim x₂ y₂) : F)))) ∧
    (∀ y₁, st.arrB y₁ =
      (lde1D (finCast F t₁) (fun x₁ => (sp.vecB (reshape x₁ y₁) : F))).eval (r 0)) ∧
    (∀ y₂, st.arrC y₂ =
      (lde1D (finCast F t₂) (fun x₂ => (sp.vecC (reshape₂ hdim x₂ y₂) : F))).eval (r 1)) ∧
    st.acc = MvPolynomial.eval r (edgeSubsetPoly F hdim symEdge σ) := by
  have hlde1_step : ∀ (f : Fin (t₁ * s₁) → ℤ) (v : Fin (t₁ * s₁)) (Δ : ℤ) (y₁ : Fin s₁),
      (lde1D (finCast F t₁) (fun x₁ => ((f (reshape x₁ y₁) + if reshape x₁ y₁ = v then Δ else 0 : ℤ) : F))).eval (r 0) =
        (lde1D (finCast F t₁) (fun x₁ => (f (reshape x₁ y₁) : F))).eval (r 0) +
          if y₁ = unshapeY hs₁ v then (Δ : F) * (lagrangeBasis (finCast F t₁) (unshapeX hs₁ v)).eval (r 0) else 0 := by
    intro f v Δ y₁
    have hfn : (fun x₁ : Fin t₁ => ((f (reshape x₁ y₁) + if reshape x₁ y₁ = v then Δ else 0 : ℤ) : F)) =
        fun x₁ => (f (reshape x₁ y₁) : F) + (if reshape x₁ y₁ = v then (Δ : F) else 0) := by
      funext x₁; simp only [Int.cast_add]; split_ifs <;> simp
    rw [hfn, lde1D_add, Polynomial.eval_add]
    congr 1
    unfold lde1D
    rw [Polynomial.eval_finsetSum]
    by_cases hy : y₁ = unshapeY hs₁ v
    · subst hy
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (unshapeX hs₁ v)]
      · simp [Polynomial.eval_mul, Polynomial.eval_C, reshape_unshape]
      · intro x₁ _ hx₁
        have hne : reshape x₁ (unshapeY hs₁ v) ≠ v := by
          intro h; apply hx₁
          have := congrArg (unshapeX hs₁) h
          rw [unshapeX_reshape] at this
          exact this
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x₁ _ => ?_
      have hne : reshape x₁ y₁ ≠ v := by
        intro h; apply hy
        have := congrArg (unshapeY hs₁) h
        rw [unshapeY_reshape] at this
        exact this
      simp [hne]
  have hlde2_step : ∀ (f : Fin (t₁ * s₁) → ℤ) (v : Fin (t₁ * s₁)) (Δ : ℤ) (y₂ : Fin s₂),
      (lde1D (finCast F t₂) (fun x₂ =>
          ((f (reshape₂ hdim x₂ y₂) + if reshape₂ hdim x₂ y₂ = v then Δ else 0 : ℤ) : F))).eval (r 1) =
        (lde1D (finCast F t₂) (fun x₂ => (f (reshape₂ hdim x₂ y₂) : F))).eval (r 1) +
          if y₂ = unshapeY₂ hdim hs₂ v then
            (Δ : F) * (lagrangeBasis (finCast F t₂) (unshapeX₂ hdim hs₂ v)).eval (r 1) else 0 := by
    intro f v Δ y₂
    have hfn : (fun x₂ : Fin t₂ => ((f (reshape₂ hdim x₂ y₂) + if reshape₂ hdim x₂ y₂ = v then Δ else 0 : ℤ) : F)) =
        fun x₂ => (f (reshape₂ hdim x₂ y₂) : F) + (if reshape₂ hdim x₂ y₂ = v then (Δ : F) else 0) := by
      funext x₂; simp only [Int.cast_add]; split_ifs <;> simp
    rw [hfn, lde1D_add, Polynomial.eval_add]
    congr 1
    unfold lde1D
    rw [Polynomial.eval_finsetSum]
    by_cases hy : y₂ = unshapeY₂ hdim hs₂ v
    · subst hy
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (unshapeX₂ hdim hs₂ v)]
      · simp [Polynomial.eval_mul, Polynomial.eval_C, reshape₂_unshape₂]
      · intro x₂ _ hx₂
        have hne : reshape₂ hdim x₂ (unshapeY₂ hdim hs₂ v) ≠ v := by
          intro h; apply hx₂
          have := congrArg (unshapeX₂ hdim hs₂) h
          rw [unshapeX₂_reshape₂] at this
          exact this
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x₂ _ => ?_
      have hne : reshape₂ hdim x₂ y₂ ≠ v := by
        intro h; apply hy
        have := congrArg (unshapeY₂ hdim hs₂) h
        rw [unshapeY₂_reshape₂] at this
        exact this
      simp [hne]
  have hbivar_point : ∀ (a b : Fin (t₁ * s₁)) (Δ : ℤ) (y₁ : Fin s₁) (y₂ : Fin s₂),
      (∑ x₁ : Fin t₁, ∑ x₂ : Fin t₂,
        (if a = reshape x₁ y₁ ∧ b = reshape₂ hdim x₂ y₂ then
          (Δ : F) * (lagrangeBasis (finCast F t₁) x₁).eval (r 0) *
            (lagrangeBasis (finCast F t₂) x₂).eval (r 1) else 0)) =
      if y₁ = unshapeY hs₁ a ∧ y₂ = unshapeY₂ hdim hs₂ b then
        (Δ : F) * (lagrangeBasis (finCast F t₁) (unshapeX hs₁ a)).eval (r 0) *
          (lagrangeBasis (finCast F t₂) (unshapeX₂ hdim hs₂ b)).eval (r 1) else 0 := by
    intro a b Δ y₁ y₂
    by_cases hy : y₁ = unshapeY hs₁ a ∧ y₂ = unshapeY₂ hdim hs₂ b
    · rcases hy with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (unshapeX hs₁ a)]
      · rw [Finset.sum_eq_single (unshapeX₂ hdim hs₂ b)]
        · simp [reshape_unshape, reshape₂_unshape₂]
        · intro x₂ _ hx₂
          have hne : b ≠ reshape₂ hdim x₂ (unshapeY₂ hdim hs₂ b) := by
            intro h; apply hx₂
            have := congrArg (unshapeX₂ hdim hs₂) h
            rw [unshapeX₂_reshape₂] at this
            exact this.symm
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x₁ _ hx₁
        refine Finset.sum_eq_zero fun x₂ _ => ?_
        have hne : a ≠ reshape x₁ (unshapeY hs₁ a) := by
          intro h; apply hx₁
          have := congrArg (unshapeX hs₁) h
          rw [unshapeX_reshape] at this
          exact this.symm
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
      have hne : ¬(a = reshape x₁ y₁ ∧ b = reshape₂ hdim x₂ y₂) := by
        rintro ⟨ha, hb⟩
        apply hy
        have h1 := congrArg (unshapeY hs₁) ha
        have h2 := congrArg (unshapeY₂ hdim hs₂) hb
        rw [unshapeY_reshape] at h1
        rw [unshapeY₂_reshape₂] at h2
        exact ⟨h1.symm, h2.symm⟩
      simp [hne]
  induction σ using List.reverseRecOn with
  | nil =>
      refine ⟨fun y₁ y₂ => by simp [bivarLde_eval, runEdgeSubsetSpec],
        fun y₁ => by simp [runEdgeSubsetSpec, lde1D_zero],
        fun y₂ => by simp [runEdgeSubsetSpec, lde1D_zero],
        by simp [edgeSubsetPoly]⟩
  | append_singleton σ it ih =>
      rcases ih with ⟨ihA, ihB, ihC, ihAcc⟩
      have hfst := edgeSubsetPoly_fst_eq F hdim symEdge σ
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, runEdgeSubsetSpec] at ihA ihB ihC ihAcc ⊢
      cases it with
      | edge u v Δ =>
          refine ⟨?_, ihB, ihC, ?_⟩
          · intro y₁ y₂
            dsimp only [edgeSubsetStep, edgeSubsetSpecStep]
            rw [ihA y₁ y₂, bivarLde_eval, bivarLde_eval]
            have hpt : ∀ (x₁ : Fin t₁) (x₂ : Fin t₂),
                (((σ.foldl (edgeSubsetSpecStep symEdge)
                    ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩).mat (reshape x₁ y₁) (reshape₂ hdim x₂ y₂) +
                    (if u = reshape x₁ y₁ ∧ v = reshape₂ hdim x₂ y₂ then Δ else 0) +
                    (if symEdge = true ∧ u = reshape₂ hdim x₂ y₂ ∧ v = reshape x₁ y₁ then Δ else 0) : ℤ) : F) *
                  (lagrangeBasis (finCast F t₁) x₁).eval (r 0) *
                  (lagrangeBasis (finCast F t₂) x₂).eval (r 1) =
                ((σ.foldl (edgeSubsetSpecStep symEdge)
                    ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩).mat (reshape x₁ y₁) (reshape₂ hdim x₂ y₂) : F) *
                  (lagrangeBasis (finCast F t₁) x₁).eval (r 0) *
                  (lagrangeBasis (finCast F t₂) x₂).eval (r 1) +
                (if u = reshape x₁ y₁ ∧ v = reshape₂ hdim x₂ y₂ then
                  (Δ : F) * (lagrangeBasis (finCast F t₁) x₁).eval (r 0) *
                    (lagrangeBasis (finCast F t₂) x₂).eval (r 1) else 0) +
                (if symEdge = true then
                  (if v = reshape x₁ y₁ ∧ u = reshape₂ hdim x₂ y₂ then
                    (Δ : F) * (lagrangeBasis (finCast F t₁) x₁).eval (r 0) *
                      (lagrangeBasis (finCast F t₂) x₂).eval (r 1) else 0) else 0) := by
              intro x₁ x₂
              have hcomm : (u = reshape₂ hdim x₂ y₂ ∧ v = reshape x₁ y₁) ↔
                  (v = reshape x₁ y₁ ∧ u = reshape₂ hdim x₂ y₂) := and_comm
              have ha1 : ((if u = reshape x₁ y₁ ∧ v = reshape₂ hdim x₂ y₂ then Δ else 0 : ℤ) : F) *
                  (lagrangeBasis (finCast F t₁) x₁).eval (r 0) *
                  (lagrangeBasis (finCast F t₂) x₂).eval (r 1) =
                  if u = reshape x₁ y₁ ∧ v = reshape₂ hdim x₂ y₂ then
                    (Δ : F) * (lagrangeBasis (finCast F t₁) x₁).eval (r 0) *
                      (lagrangeBasis (finCast F t₂) x₂).eval (r 1) else 0 := by
                split_ifs <;> simp
              have ha2 : ((if symEdge = true ∧ u = reshape₂ hdim x₂ y₂ ∧ v = reshape x₁ y₁ then Δ else 0 : ℤ) : F) *
                  (lagrangeBasis (finCast F t₁) x₁).eval (r 0) *
                  (lagrangeBasis (finCast F t₂) x₂).eval (r 1) =
                  if symEdge = true then
                    (if v = reshape x₁ y₁ ∧ u = reshape₂ hdim x₂ y₂ then
                      (Δ : F) * (lagrangeBasis (finCast F t₁) x₁).eval (r 0) *
                        (lagrangeBasis (finCast F t₂) x₂).eval (r 1) else 0) else 0 := by
                cases symEdge
                · simp
                · simp only [hcomm, true_and, ↓reduceIte]
                  split_ifs <;> simp
              simp only [Int.cast_add]
              rw [← ha1, ← ha2]
              ring
            simp only [hpt, Finset.sum_add_distrib]
            rw [hbivar_point u v Δ y₁ y₂]
            cases symEdge
            · simp
            · simp only [true_and, ↓reduceIte]
              rw [hbivar_point v u Δ y₁ y₂]
          · dsimp only [edgeSubsetStep]
            unfold edgeSubsetPoly at ihAcc ⊢
            simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using ihAcc
      | vertA v Δ =>
          refine ⟨ihA, ?_, ?_, ?_⟩
          · intro y₁
            dsimp only [edgeSubsetStep, edgeSubsetSpecStep]
            rw [ihB y₁, ← hlde1_step]
          · intro y₂
            dsimp only [edgeSubsetStep, edgeSubsetSpecStep]
            cases symEdge
            · simpa using ihC y₂
            · simp only [↓reduceIte]
              rw [ihC y₂, ← hlde2_step]
          · dsimp only [edgeSubsetStep]
            unfold edgeSubsetPoly at ihAcc ⊢
            simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using ihAcc
      | vertB v Δ =>
          refine ⟨ihA, ihB, ?_, ?_⟩
          · intro y₂
            dsimp only [edgeSubsetStep, edgeSubsetSpecStep]
            rw [ihC y₂, ← hlde2_step]
          · dsimp only [edgeSubsetStep]
            unfold edgeSubsetPoly at ihAcc ⊢
            simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using ihAcc
      | delim =>
          refine ⟨ihA, fun y₁ => by simp [edgeSubsetStep, edgeSubsetSpecStep, lde1D_zero],
            fun y₂ => by simp [edgeSubsetStep, edgeSubsetSpecStep, lde1D_zero], ?_⟩
          dsimp only [edgeSubsetStep]
          unfold edgeSubsetPoly at ihAcc ⊢
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, map_add]
          rw [ihAcc, hfst]
          congr 1
          unfold delimPoly
          simp only [map_sum, map_mul, eval_polyInVar]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          rw [ihB y₁, ihC y₂, ihA y₁ y₂]
          rfl
      | delimKeepA =>
          refine ⟨ihA, ihB,
            fun y₂ => by simp [edgeSubsetStep, edgeSubsetSpecStep, lde1D_zero], ?_⟩
          dsimp only [edgeSubsetStep]
          unfold edgeSubsetPoly at ihAcc ⊢
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, map_add]
          rw [ihAcc, hfst]
          congr 1
          unfold delimPoly
          simp only [map_sum, map_mul, eval_polyInVar]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          rw [ihB y₁, ihC y₂, ihA y₁ y₂]
          rfl

/-- Unified annotated streaming scheme for `InducedEdgeCount` (`symEdge = true`, `Lemma 6`) and
`CrossEdgeCount` (`symEdge = false`, `Lemma 7`) under general asymmetric reshaping
`t₁ * s₁ = t₂ * s₂ = n` (`hcost = (2t₁ - 1)(2t₂ - 1)`, `vcost = s₁ * s₂ + s₁ + s₂ + 1`). -/
noncomputable def edgeSubsetScheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (symEdge : Bool) :
    AnnotatedScheme (EdgeSubsetItem (t₁ * s₁)) (EdgeSubsetState F s₁ s₂)
      (MvPolynomial (Fin 2) F) F (Fin 2 → F) where
  hcost := (2 * (t₁ - 1) + 1) * (2 * (t₂ - 1) + 1)
  vcost := s₁ * s₂ + s₁ + s₂ + 1
  init _ := ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩
  step r st it := edgeSubsetStep hdim hs₁ hs₂ symEdge r st it
  verify r st phat :=
    if phat.degreeOf 0 ≤ 2 * (t₁ - 1) ∧ phat.degreeOf 1 ≤ 2 * (t₂ - 1) ∧
        MvPolynomial.eval r phat = st.acc then
      some (∑ x₁ : Fin t₁, ∑ x₂ : Fin t₂,
        MvPolynomial.eval ![finCast F t₁ x₁, finCast F t₂ x₂] phat)
    else none

/-- Unfolded evaluation of `edgeSubsetScheme`. -/
theorem edgeSubsetScheme_eval (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (symEdge : Bool) (r : Fin 2 → F) (σ : List (EdgeSubsetItem (t₁ * s₁)))
    (phat : MvPolynomial (Fin 2) F) :
    (edgeSubsetScheme F hdim hs₁ hs₂ symEdge).eval r σ phat =
      if phat.degreeOf 0 ≤ 2 * (t₁ - 1) ∧ phat.degreeOf 1 ≤ 2 * (t₂ - 1) ∧
          MvPolynomial.eval r phat = MvPolynomial.eval r (edgeSubsetPoly F hdim symEdge σ) then
        some (∑ x₁ : Fin t₁, ∑ x₂ : Fin t₂,
          MvPolynomial.eval ![finCast F t₁ x₁, finCast F t₂ x₂] phat)
      else none := by
  have hinv := (edgeSubset_stream_invariant (F := F) hdim hs₁ hs₂ symEdge r σ).2.2.2
  change (if phat.degreeOf 0 ≤ 2 * (t₁ - 1) ∧ phat.degreeOf 1 ≤ 2 * (t₂ - 1) ∧
      MvPolynomial.eval r phat = (σ.foldl (edgeSubsetStep hdim hs₁ hs₂ symEdge r)
        ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩).acc then
      some (∑ x₁ : Fin t₁, ∑ x₂ : Fin t₂,
        MvPolynomial.eval ![finCast F t₁ x₁, finCast F t₂ x₂] phat) else none) = _
  rw [hinv]

/-- **Master Unified Proof of `Lemma 6` & `Lemma 7` (`edgeSubsetScheme_solves`):**
For any `t₁ * s₁ = t₂ * s₂ = n` (`0 < s₁`, `0 < s₂`, `t₁, t₂ ≤ ringChar F`), `edgeSubsetScheme`
computes `edgeSubsetTarget symEdge σ` with perfect completeness (`ε_c = 0`), bivariate
Schwartz–Zippel soundness error at most `(2(t₁ - 1) + 2(t₂ - 1)) / |F|`,
`hcost = (2(t₁ - 1) + 1) * (2(t₂ - 1) + 1)`, and `vcost = s₁ * s₂ + s₁ + s₂ + 1`. -/
theorem edgeSubsetScheme_solves (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t₁ s₁ t₂ s₂ : ℕ} (hdim : t₁ * s₁ = t₂ * s₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (ht₁ : t₁ ≤ ringChar F) (ht₂ : t₂ ≤ ringChar F) (symEdge : Bool) :
    (edgeSubsetScheme F hdim hs₁ hs₂ symEdge).SolvesOn (fun _ => True)
      (fun σ => (edgeSubsetTarget symEdge σ : F))
      (edgeSubsetPoly F hdim symEdge)
      ((2 * (t₁ - 1) + 2 * (t₂ - 1)) * Fintype.card F) ∧
    (edgeSubsetScheme F hdim hs₁ hs₂ symEdge).hcost =
      (2 * (t₁ - 1) + 1) * (2 * (t₂ - 1) + 1) ∧
    (edgeSubsetScheme F hdim hs₁ hs₂ symEdge).vcost = s₁ * s₂ + s₁ + s₂ + 1 := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · intro σ _ r
    rw [edgeSubsetScheme_eval]
    have hd := edgeSubsetPoly_degree_bounds F hdim symEdge σ
    simp only [hd.1, hd.2.1, and_self, ↓reduceIte,
      edgeSubsetPoly_sum_eq_target F hdim hs₁ hs₂ ht₁ ht₂ symEdge σ]
  · intro σ _ phat
    by_cases hdeg : phat.degreeOf 0 ≤ 2 * (t₁ - 1) ∧ phat.degreeOf 1 ≤ 2 * (t₂ - 1)
    · by_cases heq : phat = edgeSubsetPoly F hdim symEdge σ
      · subst heq
        have hempty : (edgeSubsetScheme F hdim hs₁ hs₂ symEdge).badCoins
            (fun σ => (edgeSubsetTarget symEdge σ : F)) σ (edgeSubsetPoly F hdim symEdge σ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            edgeSubsetScheme_eval, hdeg.1, hdeg.2, and_self, ↓reduceIte,
            edgeSubsetPoly_sum_eq_target F hdim hs₁ hs₂ ht₁ ht₂ symEdge σ] at hr
          exact hr.2 rfl
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · have hptot : phat.totalDegree ≤ 2 * (t₁ - 1) + 2 * (t₂ - 1) := by
          have ht := totalDegree_le_sum_degreeOf phat
          rw [Fin.sum_univ_two] at ht
          omega
        have hsub : (edgeSubsetScheme F hdim hs₁ hs₂ symEdge).badCoins
            (fun σ => (edgeSubsetTarget symEdge σ : F)) σ phat ⊆
            Finset.univ.filter fun r : Fin 2 → F =>
              MvPolynomial.eval r phat = MvPolynomial.eval r (edgeSubsetPoly F hdim symEdge σ) := by
          intro r hr
          simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
            edgeSubsetScheme_eval] at hr ⊢
          split_ifs at hr with hc
          · exact hc.2.2
          · exact absurd rfl hr.1
        exact le_trans (Finset.card_le_card hsub)
          (bivar_agree_count_le heq hptot (edgeSubsetPoly_degree_bounds F hdim symEdge σ).2.2.1)
    · have hempty : (edgeSubsetScheme F hdim hs₁ hs₂ symEdge).badCoins
          (fun σ => (edgeSubsetTarget symEdge σ : F)) σ phat = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        simp only [AnnotatedScheme.badCoins, Finset.mem_filter, Finset.mem_univ, true_and,
          edgeSubsetScheme_eval] at hr
        have hneg : ¬(phat.degreeOf 0 ≤ 2 * (t₁ - 1) ∧ phat.degreeOf 1 ≤ 2 * (t₂ - 1) ∧
            MvPolynomial.eval r phat = MvPolynomial.eval r (edgeSubsetPoly F hdim symEdge σ)) :=
          fun hc => hdeg ⟨hc.1, hc.2.1⟩
        simp only [hneg, ↓reduceIte] at hr
        exact hr.1 rfl
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

/-- **`Lemma 6` (CGT '20 Optimal `[t², s²]` / `[h, v]`-Scheme for `InducedEdgeCount`, `hv = n²`):**
Symmetric specialization (`t₁ = t₂ = t`, `s₁ = s₂ = s`) with `hcost = (2(t - 1) + 1)² = O(t²)` and
`vcost = s² + 2s + 1 = O(s²)`, computing `2 * ∑_i |E(G[U_i])|` with soundness error
`≤ 4(t - 1) / |F|`. -/
theorem cgt20_lemma6_inducedEdgeCount_scheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (ht : t ≤ ringChar F) :
    (edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).SolvesOn (fun _ => True)
      (fun σ => (edgeSubsetTarget true σ : F))
      (edgeSubsetPoly F (rfl : t * s = t * s) true)
      (4 * (t - 1) * Fintype.card F) ∧
    (edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).hcost = (2 * (t - 1) + 1) ^ 2 ∧
    (edgeSubsetScheme F (rfl : t * s = t * s) hs hs true).vcost = s * s + 2 * s + 1 := by
  have h := edgeSubsetScheme_solves F (rfl : t * s = t * s) hs hs ht ht true
  refine ⟨?_, ?_, ?_⟩
  · simpa [show 2 * (t - 1) + 2 * (t - 1) = 4 * (t - 1) by omega] using h.1
  · rw [h.2.1]; ring
  · rw [h.2.2]; ring

/-- **Asymmetric Frugal `[nt, s]`-Specialization of `Lemma 6` (`InducedEdgeCount`, `t * s = n`):**
Sets `t₁ = t, s₁ = s, t₂ = t * s, s₂ = 1`, achieving `hcost = (2t - 1)(2n - 1) = O(nt)` and
`vcost = 2s + 2 = O(s)` directly for every `t * s = n` without requiring `s` to be a square. -/
theorem cgt20_lemma6_inducedEdgeCount_frugal_nts (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F) :
    have hdim : t * s = (t * s) * 1 := (Nat.mul_one (t * s)).symm
    (edgeSubsetScheme F hdim hs Nat.one_pos true).SolvesOn (fun _ => True)
      (fun σ => (edgeSubsetTarget true σ : F))
      (edgeSubsetPoly F hdim true)
      ((2 * (t - 1) + 2 * (t * s - 1)) * Fintype.card F) ∧
    (edgeSubsetScheme F hdim hs Nat.one_pos true).hcost =
      (2 * (t - 1) + 1) * (2 * (t * s - 1) + 1) ∧
    (edgeSubsetScheme F hdim hs Nat.one_pos true).vcost = 2 * s + 2 := by
  have ht : t ≤ ringChar F := le_trans (Nat.le_mul_of_pos_right t hs) hn
  have h := edgeSubsetScheme_solves F (Nat.mul_one (t * s)).symm hs Nat.one_pos ht hn true
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  omega

/-- **`Lemma 7` (CGT '20 Optimal `[t², s²]` / `[h, v]`-Scheme for `CrossEdgeCount`, `hv = n²`):**
Symmetric specialization (`symEdge = false`) with `hcost = (2(t - 1) + 1)² = O(t²)` and
`vcost = s² + 2s + 1 = O(s²)`, computing `∑_i |E(G[U_i, W_i])|` with soundness error
`≤ 4(t - 1) / |F|`. -/
theorem cgt20_lemma7_crossEdgeCount_scheme (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (ht : t ≤ ringChar F) :
    (edgeSubsetScheme F (rfl : t * s = t * s) hs hs false).SolvesOn (fun _ => True)
      (fun σ => (edgeSubsetTarget false σ : F))
      (edgeSubsetPoly F (rfl : t * s = t * s) false)
      (4 * (t - 1) * Fintype.card F) ∧
    (edgeSubsetScheme F (rfl : t * s = t * s) hs hs false).hcost = (2 * (t - 1) + 1) ^ 2 ∧
    (edgeSubsetScheme F (rfl : t * s = t * s) hs hs false).vcost = s * s + 2 * s + 1 := by
  have h := edgeSubsetScheme_solves F (rfl : t * s = t * s) hs hs ht ht false
  refine ⟨?_, ?_, ?_⟩
  · simpa [show 2 * (t - 1) + 2 * (t - 1) = 4 * (t - 1) by omega] using h.1
  · rw [h.2.1]; ring
  · rw [h.2.2]; ring

/-- **Asymmetric Frugal `[nt, s]`-Specialization of `Lemma 7` (`CrossEdgeCount`, `t * s = n`):**
Sets `t₁ = t, s₁ = s, t₂ = t * s, s₂ = 1`, achieving `hcost = (2t - 1)(2n - 1) = O(nt)` and
`vcost = 2s + 2 = O(s)` (powering `Theorem 13` `TopoSort` & `Corollary 14` `Acyclicity`). -/
theorem cgt20_lemma7_crossEdgeCount_frugal_nts (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {t s : ℕ} (hs : 0 < s) (hn : t * s ≤ ringChar F) :
    have hdim : t * s = (t * s) * 1 := (Nat.mul_one (t * s)).symm
    (edgeSubsetScheme F hdim hs Nat.one_pos false).SolvesOn (fun _ => True)
      (fun σ => (edgeSubsetTarget false σ : F))
      (edgeSubsetPoly F hdim false)
      ((2 * (t - 1) + 2 * (t * s - 1)) * Fintype.card F) ∧
    (edgeSubsetScheme F hdim hs Nat.one_pos false).hcost =
      (2 * (t - 1) + 1) * (2 * (t * s - 1) + 1) ∧
    (edgeSubsetScheme F hdim hs Nat.one_pos false).vcost = 2 * s + 2 := by
  have ht : t ≤ ringChar F := le_trans (Nat.le_mul_of_pos_right t hs) hn
  have h := edgeSubsetScheme_solves F (Nat.mul_one (t * s)).symm hs Nat.one_pos ht hn false
  refine ⟨h.1, h.2.1, ?_⟩
  rw [h.2.2]
  omega

/-- Canonical stream builder encoding a sequence of undirected edges followed by vertex subsets
`Us : List (Finset (Fin n))` for `Lemma 6` (`InducedEdgeCount`). -/
noncomputable def buildInducedEdgeStream {n : ℕ} (edges : List (Fin n × Fin n))
    (Us : List (Finset (Fin n))) : List (EdgeSubsetItem n) :=
  (edges.map fun e => EdgeSubsetItem.edge e.1 e.2 1) ++
    Us.flatMap fun U => (U.toList.map fun v => EdgeSubsetItem.vertA v 1) ++ [EdgeSubsetItem.delim]

/-- Canonical stream builder encoding a sequence of directed edges followed by subset pairs
`Ps : List (Finset (Fin n) × Finset (Fin n))` for `Lemma 7` (`CrossEdgeCount`). -/
noncomputable def buildCrossEdgeStream {n : ℕ} (edges : List (Fin n × Fin n))
    (Ps : List (Finset (Fin n) × Finset (Fin n))) : List (EdgeSubsetItem n) :=
  (edges.map fun e => EdgeSubsetItem.edge e.1 e.2 1) ++
    Ps.flatMap fun P =>
      (P.1.toList.map fun v => EdgeSubsetItem.vertA v 1) ++
      (P.2.toList.map fun v => EdgeSubsetItem.vertB v 1) ++
      [EdgeSubsetItem.delim]

/-- Exact bilinear sum produced by `buildInducedEdgeStream`: for any edge list `edges` and
subsets `Us`, `edgeSubsetTarget true (buildInducedEdgeStream edges Us)` equals
`∑ U ∈ Us, ∑ v₁ ∈ U, ∑ v₂ ∈ U, A(v₁, v₂)` where `A` is the symmetric adjacency matrix of `edges`. -/
theorem edgeSubsetTarget_buildInducedEdgeStream {n : ℕ}
    (edges : List (Fin n × Fin n)) (Us : List (Finset (Fin n))) :
    let A : Fin n → Fin n → ℤ :=
      symMatrixOfStream (edges.map fun e => (e.1, e.2, (1 : ℤ)))
    edgeSubsetTarget true (buildInducedEdgeStream edges Us) =
      (Us.map fun U => ∑ v₁ ∈ U, ∑ v₂ ∈ U, A v₁ v₂).sum := by
  intro A
  have hedge_phase :
      runEdgeSubsetSpec true (edges.map fun e => EdgeSubsetItem.edge e.1 e.2 1) =
        ⟨A, fun _ => 0, fun _ => 0, 0⟩ := by
    dsimp only [A]
    induction edges using List.reverseRecOn with
    | nil => rfl
    | append_singleton es e ih =>
        unfold runEdgeSubsetSpec at ih ⊢
        simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil] at ih ⊢
        rw [ih]
        dsimp only [edgeSubsetSpecStep]
        congr 1
        funext x y
        rw [symMatrixOfStream_snoc]
        simp
  have hvert_phase : ∀ (l : List (Fin n)) (hl : l.Nodup) (M : Fin n → Fin n → ℤ)
      (b c : Fin n → ℤ) (tot : ℤ),
      (l.map fun v => EdgeSubsetItem.vertA v 1).foldl (edgeSubsetSpecStep true) ⟨M, b, c, tot⟩ =
        ⟨M, fun x => b x + if x ∈ l then 1 else 0,
            fun x => c x + if x ∈ l then 1 else 0, tot⟩ := by
    intro l
    induction l with
    | nil =>
        intro _ M b c tot
        simp
    | cons v vs ih =>
        intro hl M b c tot
        rcases List.nodup_cons.mp hl with ⟨hv, hvs⟩
        simp only [List.map_cons, List.foldl_cons, edgeSubsetSpecStep, ↓reduceIte]
        rw [ih hvs]
        congr 1
        · funext x
          by_cases hxv : x = v
          · subst hxv; simp [hv]
          · simp [hxv]
        · funext x
          by_cases hxv : x = v
          · subst hxv; simp [hv]
          · simp [hxv]
  have hsub_phase : ∀ (ls : List (Finset (Fin n))) (tot : ℤ),
      (ls.flatMap fun U => (U.toList.map fun v => EdgeSubsetItem.vertA v 1) ++ [EdgeSubsetItem.delim]).foldl
        (edgeSubsetSpecStep true) ⟨A, fun _ => 0, fun _ => 0, tot⟩ =
      ⟨A, fun _ => 0, fun _ => 0, tot + (ls.map fun U => ∑ v₁ ∈ U, ∑ v₂ ∈ U, A v₁ v₂).sum⟩ := by
    intro ls
    induction ls with
    | nil => intro tot; simp
    | cons U Us ih =>
        intro tot
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_cons, List.sum_cons]
        rw [hvert_phase U.toList (Finset.nodup_toList U)]
        dsimp only [edgeSubsetSpecStep]
        have hsumU : (∑ v₁ : Fin n, ∑ v₂ : Fin n,
            ((0 : ℤ) + if v₁ ∈ U.toList then 1 else 0) *
            ((0 : ℤ) + if v₂ ∈ U.toList then 1 else 0) * A v₁ v₂) =
            ∑ v₁ ∈ U, ∑ v₂ ∈ U, A v₁ v₂ := by
          simp only [zero_add, Finset.mem_toList]
          rw [← Finset.sum_subset (Finset.subset_univ U)]
          · refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ U)]
            · refine Finset.sum_congr rfl fun v₂ hv₂ => ?_
              simp [hv₁, hv₂]
            · intro v₂ _ hv₂; simp [hv₂]
          · intro v₁ _ hv₁
            refine Finset.sum_eq_zero fun v₂ _ => ?_
            simp [hv₁]
        rw [hsumU, ih]
        congr 1
        ring
  unfold edgeSubsetTarget runEdgeSubsetSpec buildInducedEdgeStream
  rw [List.foldl_append]
  have h0 : (edges.map fun e => EdgeSubsetItem.edge e.1 e.2 1).foldl (edgeSubsetSpecStep true)
      ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩ = ⟨A, fun _ => 0, fun _ => 0, 0⟩ := hedge_phase
  rw [h0, hsub_phase Us 0, zero_add]

/-- Exact bilinear sum produced by `buildCrossEdgeStream`: for any directed edge list `edges` and
subset pairs `Ps`, `edgeSubsetTarget false (buildCrossEdgeStream edges Ps)` equals
`∑ (U, W) ∈ Ps, ∑ v₁ ∈ U, ∑ v₂ ∈ W, A(v₁, v₂)` where `A` is the directed adjacency matrix. -/
theorem edgeSubsetTarget_buildCrossEdgeStream {n : ℕ}
    (edges : List (Fin n × Fin n)) (Ps : List (Finset (Fin n) × Finset (Fin n))) :
    let A : Fin n → Fin n → ℤ :=
      dirMatrixOfStream (edges.map fun e => (e.1, e.2, (1 : ℤ)))
    edgeSubsetTarget false (buildCrossEdgeStream edges Ps) =
      (Ps.map fun P => ∑ v₁ ∈ P.1, ∑ v₂ ∈ P.2, A v₁ v₂).sum := by
  intro A
  have hedge_phase :
      runEdgeSubsetSpec false (edges.map fun e => EdgeSubsetItem.edge e.1 e.2 1) =
        ⟨A, fun _ => 0, fun _ => 0, 0⟩ := by
    dsimp only [A]
    induction edges using List.reverseRecOn with
    | nil => rfl
    | append_singleton es e ih =>
        unfold runEdgeSubsetSpec at ih ⊢
        simp only [List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil] at ih ⊢
        rw [ih]
        dsimp only [edgeSubsetSpecStep]
        congr 1
        funext x y
        simp only [dirMatrixOfStream, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, Bool.false_eq_true, false_and, ↓reduceIte,
          add_zero]
  have hvertA_phase : ∀ (l : List (Fin n)) (hl : l.Nodup) (M : Fin n → Fin n → ℤ)
      (b c : Fin n → ℤ) (tot : ℤ),
      (l.map fun v => EdgeSubsetItem.vertA v 1).foldl (edgeSubsetSpecStep false) ⟨M, b, c, tot⟩ =
        ⟨M, fun x => b x + if x ∈ l then 1 else 0, c, tot⟩ := by
    intro l
    induction l with
    | nil => intro _ M b c tot; simp
    | cons v vs ih =>
        intro hl M b c tot
        rcases List.nodup_cons.mp hl with ⟨hv, hvs⟩
        simp only [List.map_cons, List.foldl_cons, edgeSubsetSpecStep, Bool.false_eq_true,
          ↓reduceIte]
        rw [ih hvs]
        congr 1
        funext x
        by_cases hxv : x = v
        · subst hxv; simp [hv]
        · simp [hxv]
  have hvertB_phase : ∀ (l : List (Fin n)) (hl : l.Nodup) (M : Fin n → Fin n → ℤ)
      (b c : Fin n → ℤ) (tot : ℤ),
      (l.map fun v => EdgeSubsetItem.vertB v 1).foldl (edgeSubsetSpecStep false) ⟨M, b, c, tot⟩ =
        ⟨M, b, fun x => c x + if x ∈ l then 1 else 0, tot⟩ := by
    intro l
    induction l with
    | nil => intro _ M b c tot; simp
    | cons v vs ih =>
        intro hl M b c tot
        rcases List.nodup_cons.mp hl with ⟨hv, hvs⟩
        simp only [List.map_cons, List.foldl_cons, edgeSubsetSpecStep]
        rw [ih hvs]
        congr 1
        funext x
        by_cases hxv : x = v
        · subst hxv; simp [hv]
        · simp [hxv]
  have hsub_phase : ∀ (ls : List (Finset (Fin n) × Finset (Fin n))) (tot : ℤ),
      (ls.flatMap fun P =>
        (P.1.toList.map fun v => EdgeSubsetItem.vertA v 1) ++
        (P.2.toList.map fun v => EdgeSubsetItem.vertB v 1) ++
        [EdgeSubsetItem.delim]).foldl (edgeSubsetSpecStep false) ⟨A, fun _ => 0, fun _ => 0, tot⟩ =
      ⟨A, fun _ => 0, fun _ => 0, tot + (ls.map fun P => ∑ v₁ ∈ P.1, ∑ v₂ ∈ P.2, A v₁ v₂).sum⟩ := by
    intro ls
    induction ls with
    | nil => intro tot; simp
    | cons P Ps ih =>
        intro tot
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_cons, List.sum_cons]
        rw [hvertA_phase P.1.toList (Finset.nodup_toList P.1),
          hvertB_phase P.2.toList (Finset.nodup_toList P.2)]
        dsimp only [edgeSubsetSpecStep]
        have hsumP : (∑ v₁ : Fin n, ∑ v₂ : Fin n,
            ((0 : ℤ) + if v₁ ∈ P.1.toList then 1 else 0) *
            ((0 : ℤ) + if v₂ ∈ P.2.toList then 1 else 0) * A v₁ v₂) =
            ∑ v₁ ∈ P.1, ∑ v₂ ∈ P.2, A v₁ v₂ := by
          simp only [zero_add, Finset.mem_toList]
          rw [← Finset.sum_subset (Finset.subset_univ P.1)]
          · refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
            rw [← Finset.sum_subset (Finset.subset_univ P.2)]
            · refine Finset.sum_congr rfl fun v₂ hv₂ => ?_
              simp [hv₁, hv₂]
            · intro v₂ _ hv₂; simp [hv₂]
          · intro v₁ _ hv₁
            refine Finset.sum_eq_zero fun v₂ _ => ?_
            simp [hv₁]
        rw [hsumP, ih]
        congr 1
        ring
  unfold edgeSubsetTarget runEdgeSubsetSpec buildCrossEdgeStream
  rw [List.foldl_append]
  have h0 : (edges.map fun e => EdgeSubsetItem.edge e.1 e.2 1).foldl (edgeSubsetSpecStep false)
      ⟨fun _ _ => 0, fun _ => 0, fun _ => 0, 0⟩ = ⟨A, fun _ => 0, fun _ => 0, 0⟩ := hedge_phase
  rw [h0, hsub_phase Ps 0, zero_add]

end InducedAndCrossEdgeCount

end PNP.CGT20TriangleAndInducedEdgeSchemesCore
