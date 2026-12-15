/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KutribMW24UnaryXNFACore
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Unary XNFA Chrobak Normal Form, Landau Bounds, and Determinization (KutribMW24 §§3–4)

This module completes the Chrobak normal form constructions for unary XNFAs and unary NFAs
(Repaired Lemma 2, `[KMW24-E1]`), establishes pure-`ℕ` superpolynomial lower bounds on
`landauG` and subexponential upper bounds on `landauF` (`[KMW24-E4]`), and proves the exact
determinization, NFA conversion, and lower-bound results from Sections 3–4 of:
- Martin Kutrib, Andreas Malcher, and Matthias Wendlandt,
  *Complexity of Unary Exclusive Nondeterministic Finite Automata*,
  NCMA 2024, EPTCS 407, pp. 136–149 (`doi:10.4204/EPTCS.407.10`, `arXiv:2409.06967`).

## Main Contents

1. **SCC Dichotomy (`Section 1`):**
   Classifies non-trivial SCCs into branching SCCs (which force `≥ 2` walks for long inputs)
   and deterministic single-cycle SCCs (`sccGCD S = S.card` and walk uniqueness).
2. **Repaired Chrobak Normal Form (`Section 2`, Lemma 2):**
   - `unaryXNFA_to_chrobakNormalForm`: builds a `{0, 1, ≥2}`-multiplicity-preserving Chrobak XNFA
     of `≤ n^3 + 2n + 2` states (tail `n^3 + 1`, active cycle-length sum `≤ 2n`, parts sum `≤ n`).
   - `unaryNFA_to_chrobakNormalForm`: builds an NFA-equivalent Chrobak normal form of
     `≤ 2k^2 + k + 1` states (tail `2k^2`, cycle sum `≤ k`).
3. **Landau's Functions `F(n)` and `G(n)` (`Section 3`, `[KMW24-E4]`):**
   Defines computable `landauF`, `finset_lcm_le_landauF`, `landauF_attained_coprime`, and
   primorial `landauG` (`landauG ≤ landauF`; asymptotic bounds and Theorem 4/6 lower bounds
   live in `PNP.KutribMW24NFAtoXNFAHankelTheorem`).
4. **Determinization & Conversion Upper Bounds (`Section 4`):**
   Defines `determinizeChrobak` and proves Theorem 3 (`≤ n^3 + 2 + F(n)`), Proposition 5
   (`≤ n^3 + 2 + F(n)`), and Proposition 7 (`≤ 2n^2 + 1 + F(n)`).
-/

namespace PNP.KutribMW24UnaryXNFADeterminizationCore

open PNP.KutribMW24UnaryXNFACore
open UnaryXNFA

/-! ## Section 1: SCC Branching vs. Deterministic Single-Cycle Dichotomy -/

/-- An SCC `S` has internal branching iff some vertex `x₀ ∈ S` has two distinct successors
`y₁ ≠ y₂` in `S`. -/
def HasBranchingInSCC {Q : Type} (M : UnaryXNFA Q) (S : Finset Q) : Prop :=
  ∃ x₀ ∈ S, ∃ y₁ y₂ : Q, y₁ ∈ S ∧ y₂ ∈ S ∧ y₁ ≠ y₂ ∧
    M.step x₀ y₁ = true ∧ M.step x₀ y₂ = true

/-- Helper: repeats a closed walk `c` at `x₀` `k ≥ 1` times using `joinWalk`. -/
private def repeatClosedWalk {Q : Type} (c : List Q) : ℕ → List Q
  | 0 => c
  | 1 => c
  | k + 1 => joinWalk c (repeatClosedWalk c k)

private theorem repeatClosedWalk_spec {Q : Type} (M : UnaryXNFA Q) {S : Finset Q}
    {c : List Q} {x₀ y : Q}
    (hc : M.IsWalkList c) (hclen : 2 ≤ c.length)
    (hch : c.head? = some x₀) (hcl : c.getLast? = some x₀)
    (hc1 : c[1]? = some y) (hcmem : ∀ x ∈ c, x ∈ S) :
    ∀ k : ℕ, 1 ≤ k →
      let w := repeatClosedWalk c k
      M.IsWalkList w ∧ w.head? = some x₀ ∧ w.getLast? = some x₀ ∧
        w[1]? = some y ∧ (∀ x ∈ w, x ∈ S) ∧ edgeLen w = k * edgeLen c := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          rw [show repeatClosedWalk c 1 = c from rfl]
          exact ⟨hc, hch, hcl, hc1, hcmem, by simp⟩
      | succ k' =>
          have hih := ih (by omega)
          change M.IsWalkList (joinWalk c (repeatClosedWalk c (k' + 1))) ∧ _
          obtain ⟨hw_j, hh_j, hl_j, hedge_j, hsub_j⟩ :=
            joinWalk_spec hc hih.1 (hcl.trans hih.2.1.symm)
          have hne_c : c ≠ [] := List.ne_nil_of_length_pos hc.length_pos
          have hget1 : (joinWalk c (repeatClosedWalk c (k' + 1)))[1]? = some y := by
            rcases List.exists_cons_of_ne_nil hne_c with ⟨a, rest, hc_eq⟩
            cases rest with
            | nil => simp [hc_eq] at hclen
            | cons b rest' =>
                cases rest' with
                | nil =>
                    have hy_eq : b = y := by simpa [hc_eq] using hc1
                    have hb_eq : b = x₀ := by
                      have hlast : (a :: [b]).getLast? = some b := rfl
                      exact Option.some.inj (hlast.symm.trans (hc_eq ▸ hcl))
                    have hne_rcw : repeatClosedWalk c (k' + 1) ≠ [] :=
                      List.ne_nil_of_length_pos hih.1.length_pos
                    rcases List.exists_cons_of_ne_nil hne_rcw with ⟨r0, rrest, hrcw_eq⟩
                    have hr0 : r0 = x₀ := by
                      have hhd : (r0 :: rrest).head? = some r0 := rfl
                      exact Option.some.inj (hhd.symm.trans (hrcw_eq ▸ hih.2.1))
                    have hstep1 : joinWalk c (repeatClosedWalk c (k' + 1)) =
                        a :: r0 :: rrest := by
                      change c.dropLast ++ repeatClosedWalk c (k' + 1) = _
                      rw [hrcw_eq, hc_eq]
                      simp
                    rw [hstep1]
                    simp [hr0, ← hb_eq, hy_eq]
                | cons d ds =>
                    have hc_dl : c.dropLast = a :: b :: (d :: ds).dropLast := by
                      rw [hc_eq, List.dropLast_cons_of_ne_nil (by simp),
                        List.dropLast_cons_of_ne_nil (by simp)]
                    have h1 : (joinWalk c (repeatClosedWalk c (k' + 1)))[1]? =
                        (c.dropLast ++ repeatClosedWalk c (k' + 1))[1]? := rfl
                    rw [h1, hc_dl]
                    simpa [hc_eq] using hc1
          refine ⟨hw_j, hh_j.trans hch, hl_j.trans hih.2.2.1, hget1, fun x hx => ?_, ?_⟩
          · rcases hsub_j x hx with hx | hx
            · exact hcmem x hx
            · exact hih.2.2.2.2.1 x hx
          · change edgeLen (joinWalk c (repeatClosedWalk c (k' + 1))) = _
            rw [hedge_j, hih.2.2.2.2.2]
            ring

/-- When an SCC `S` has branching at `x₀`, there exist two closed walks `w₁, w₂` at `x₀` inside
`S` of identical edge length `l₁ * (l₂ / M.sccGCD S) ≤ S.card^2` that differ at index `1`. -/
theorem exists_branching_cycle_pair {Q : Type} [Fintype Q] (M : UnaryXNFA Q) {q : Q}
    (hb : HasBranchingInSCC M (M.sccFinset q)) :
    ∃ x₀ ∈ M.sccFinset q, ∃ y₁ y₂ : Q, ∃ w₁ w₂ : List Q,
      y₁ ≠ y₂ ∧ M.IsWalkList w₁ ∧ M.IsWalkList w₂ ∧
      w₁.head? = some x₀ ∧ w₁.getLast? = some x₀ ∧
      w₂.head? = some x₀ ∧ w₂.getLast? = some x₀ ∧
      w₁[1]? = some y₁ ∧ w₂[1]? = some y₂ ∧
      (∀ x ∈ w₁, x ∈ M.sccFinset q) ∧ (∀ x ∈ w₂, x ∈ M.sccFinset q) ∧
      edgeLen w₁ = edgeLen w₂ ∧
      M.sccGCD (M.sccFinset q) ∣ edgeLen w₁ ∧
      1 ≤ edgeLen w₁ ∧
      edgeLen w₁ * M.sccGCD (M.sccFinset q) ≤ (M.sccFinset q).card ^ 2 ∧
      ((M.sccFinset q).card = 2 → edgeLen w₁ ≤ 2) := by
  classical
  set S := M.sccFinset q
  rcases hb with ⟨x₀, hx₀, y₁, y₂, hy₁, hy₂, hy_ne, hst₁, hst₂⟩
  have build_cycle : ∀ y ∈ S, M.step x₀ y = true →
      ∃ c : List Q, M.IsSimpleCycleIn S c ∧ c.head? = some x₀ ∧ c.getLast? = some x₀ ∧
        c[1]? = some y ∧ (y = x₀ → edgeLen c = 1) := by
    intro y hy hst
    have hreach : M.Reach y x₀ :=
      M.reach_trans ((M.mem_sccFinset q y).mp hy).2 ((M.mem_sccFinset q x₀).mp hx₀).1
    obtain ⟨q₁, hq₁_hw, hq₁_hh, hq₁_hl, hq₁_nd, _⟩ := M.exists_nodup_walk_of_reach hreach
    have hq₁_mem : ∀ x ∈ q₁, x ∈ S := M.mem_scc_of_walk_endpoints hq₁_hw hq₁_hh hq₁_hl hy hx₀
    have hq₁_ne : q₁ ≠ [] := List.ne_nil_of_length_pos hq₁_hw.length_pos
    rcases List.exists_cons_of_ne_nil hq₁_ne with ⟨qh, qt, hq₁_eq⟩
    have hqh : qh = y := by
      have hh : (qh :: qt).head? = some qh := rfl
      exact Option.some.inj (hh.symm.trans (hq₁_eq ▸ hq₁_hh))
    subst hq₁_eq
    subst hqh
    let c := x₀ :: qh :: qt
    have hc_hw : M.IsWalkList c := ⟨hst, hq₁_hw⟩
    have hc_hh : c.head? = some x₀ := rfl
    have hc_hl : c.getLast? = some x₀ := by
      have : c = [x₀] ++ qh :: qt := rfl
      rw [this, List.getLast?_append_of_ne_nil _ hq₁_ne]
      exact hq₁_hl
    have hc_len : 2 ≤ c.length := by
      simp [c]
    have hc_1 : c[1]? = some qh := rfl
    have hc_mem : ∀ x ∈ c, x ∈ S := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hx₀
      · exact hq₁_mem x hx
    have hself : qh = x₀ → edgeLen c = 1 := by
      intro hqx
      subst hqx
      have hqt : qt = [] := by
        cases qt with
        | nil => rfl
        | cons z zs =>
            exfalso
            have hlast : (qh :: z :: zs).getLast? = some ((z :: zs).getLast (by simp)) := by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]
            have hqeq : qh = (z :: zs).getLast (by simp) :=
              Option.some.inj (hq₁_hl.symm.trans hlast)
            exact (List.nodup_cons.mp hq₁_nd).1 (hqeq ▸ List.getLast_mem _)
      simp [c, hqt, edgeLen]
    exact ⟨c, ⟨⟨hc_hw, hc_len, hc_hh.trans hc_hl.symm, hq₁_nd⟩, hc_mem⟩, hc_hh, hc_hl, hc_1, hself⟩
  obtain ⟨c₁, hc₁, hc₁_hh, hc₁_hl, hc₁_1, hc₁_self⟩ := build_cycle y₁ hy₁ hst₁
  obtain ⟨c₂, hc₂, hc₂_hh, hc₂_hl, hc₂_1, hc₂_self⟩ := build_cycle y₂ hy₂ hst₂
  have hb₁ := IsSimpleCycle.edgeLen_bounds hc₁
  have hb₂ := IsSimpleCycle.edgeLen_bounds hc₂
  set d := M.sccGCD S
  have hdvd₁ : d ∣ edgeLen c₁ :=
    Finset.gcd_dvd ((M.mem_sccCycleLengths S (edgeLen c₁)).mpr ⟨c₁, hc₁, rfl⟩)
  have hdvd₂ : d ∣ edgeLen c₂ :=
    Finset.gcd_dvd ((M.mem_sccCycleLengths S (edgeLen c₂)).mpr ⟨c₂, hc₂, rfl⟩)
  have hd_pos : 1 ≤ d :=
    (M.sccGCD_bounds ⟨edgeLen c₁, (M.mem_sccCycleLengths S (edgeLen c₁)).mpr ⟨c₁, hc₁, rfl⟩⟩).1
  set q₁ := edgeLen c₁ / d
  set q₂ := edgeLen c₂ / d
  have hq₁_eq : edgeLen c₁ = d * q₁ := (Nat.mul_div_cancel' hdvd₁).symm
  have hq₂_eq : edgeLen c₂ = d * q₂ := (Nat.mul_div_cancel' hdvd₂).symm
  have hq₁_pos : 1 ≤ q₁ := Nat.div_pos (Nat.le_of_dvd hb₁.1 hdvd₁) hd_pos
  have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd hb₂.1 hdvd₂) hd_pos
  obtain ⟨hw₁, hw₁_hh, hw₁_hl, hw₁_1, hw₁_mem, hw₁_edge⟩ :=
    repeatClosedWalk_spec M hc₁.1.1 hc₁.1.2.1 hc₁_hh hc₁_hl hc₁_1 hc₁.2 q₂ hq₂_pos
  obtain ⟨hw₂, hw₂_hh, hw₂_hl, hw₂_1, hw₂_mem, hw₂_edge⟩ :=
    repeatClosedWalk_spec M hc₂.1.1 hc₂.1.2.1 hc₂_hh hc₂_hl hc₂_1 hc₂.2 q₁ hq₁_pos
  have heq_len : edgeLen (repeatClosedWalk c₁ q₂) = edgeLen (repeatClosedWalk c₂ q₁) := by
    rw [hw₁_edge, hw₂_edge, hq₁_eq, hq₂_eq]
    ring
  have hdvd_w₁ : d ∣ edgeLen (repeatClosedWalk c₁ q₂) := by
    rw [hw₁_edge, hq₁_eq]
    exact ⟨q₂ * q₁, by ring⟩
  have hpos_w₁ : 1 ≤ edgeLen (repeatClosedWalk c₁ q₂) := by
    rw [hw₁_edge]
    exact Nat.mul_pos hq₂_pos hb₁.1
  have hsq_w₁ : edgeLen (repeatClosedWalk c₁ q₂) * d ≤ S.card ^ 2 := by
    rw [hw₁_edge]
    calc
      q₂ * edgeLen c₁ * d = (d * q₂) * edgeLen c₁ := by ring
      _ = edgeLen c₂ * edgeLen c₁ := by rw [← hq₂_eq]
      _ ≤ S.card * S.card := Nat.mul_le_mul hb₂.2.1 hb₁.2.1
      _ = S.card ^ 2 := (sq S.card).symm
  have hcard2_le : S.card = 2 → edgeLen (repeatClosedWalk c₁ q₂) ≤ 2 := by
    intro hS2
    have hor : y₁ = x₀ ∨ y₂ = x₀ := by
      by_contra hnone
      push Not at hnone
      have h3 : ({x₀, y₁, y₂} : Finset Q).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hnone.1.symm, hnone.2.symm]),
          Finset.card_pair hy_ne]
      have hsub3 : ({x₀, y₁, y₂} : Finset Q) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub3
      omega
    rcases hor with hy1 | hy2
    · have hc1_1 : edgeLen c₁ = 1 := hc₁_self hy1
      have hd1 : d = 1 := by
        have := Nat.le_of_dvd (by omega : 0 < 1) (hc1_1 ▸ hdvd₁)
        omega
      rw [heq_len, hw₂_edge]
      have hq1_1 : q₁ = 1 := by simp [q₁, hc1_1, hd1]
      rw [hq1_1, Nat.one_mul]
      exact hS2 ▸ hb₂.2.1
    · have hc2_1 : edgeLen c₂ = 1 := hc₂_self hy2
      have hd1 : d = 1 := by
        have := Nat.le_of_dvd (by omega : 0 < 1) (hc2_1 ▸ hdvd₂)
        omega
      rw [hw₁_edge]
      have hq2_1 : q₂ = 1 := by simp [q₂, hc2_1, hd1]
      rw [hq2_1, Nat.one_mul]
      exact hS2 ▸ hb₁.2.1
  exact ⟨x₀, hx₀, y₁, y₂, repeatClosedWalk c₁ q₂, repeatClosedWalk c₂ q₁,
    hy_ne, hw₁, hw₂, hw₁_hh, hw₁_hl, hw₂_hh, hw₂_hl, hw₁_1, hw₂_1,
    hw₁_mem, hw₂_mem, heq_len, hdvd_w₁, hpos_w₁, hsq_w₁, hcard2_le⟩

private theorem isWalkList_take {Q : Type} {M : UnaryXNFA Q} {l : List Q}
    (hw : M.IsWalkList l) {m : ℕ} (hm : 1 ≤ m) : M.IsWalkList (l.take m) := by
  induction m generalizing l with
  | zero => omega
  | succ m ihm =>
      cases l with
      | nil => exact False.elim hw
      | cons x xs =>
          cases m with
          | zero => simp [IsWalkList]
          | succ m' =>
              cases xs with
              | nil => simp [IsWalkList]
              | cons y ys => exact ⟨hw.1, ihm hw.2 (by omega)⟩

/-- In a non-trivial SCC without internal branching, every vertex has a unique successor in `S`,
any two walks inside `S` of equal head and length are identical, and `M.sccGCD S = S.card`. -/
theorem scc_det_cycle_of_no_branch {Q : Type} [Fintype Q] (M : UnaryXNFA Q) {q : Q}
    (hnt : (M.sccCycleLengths (M.sccFinset q)).Nonempty)
    (hnb : ¬ HasBranchingInSCC M (M.sccFinset q)) :
    (∀ u ∈ M.sccFinset q, ∀ w₁ w₂ : List Q,
      M.IsWalkList w₁ → M.IsWalkList w₂ →
      w₁.head? = some u → w₂.head? = some u →
      (∀ x ∈ w₁, x ∈ M.sccFinset q) → (∀ x ∈ w₂, x ∈ M.sccFinset q) →
      w₁.length = w₂.length → w₁ = w₂) ∧
    (M.sccGCD (M.sccFinset q) = (M.sccFinset q).card) ∧
    (∀ u ∈ M.sccFinset q, ∃ c : List Q,
      M.IsSimpleCycleIn (M.sccFinset q) c ∧ c.head? = some u ∧ c.getLast? = some u ∧
        edgeLen c = (M.sccFinset q).card) := by
  classical
  set S := M.sccFinset q
  have hstep_uniq : ∀ x ∈ S, ∀ y₁ ∈ S, ∀ y₂ ∈ S,
      M.step x y₁ = true → M.step x y₂ = true → y₁ = y₂ := by
    intro x hx y₁ hy₁ y₂ hy₂ h1 h2
    by_contra hne
    exact hnb ⟨x, hx, y₁, y₂, hy₁, hy₂, hne, h1, h2⟩
  have hwalk_uniq : ∀ (len : ℕ) (u : Q), u ∈ S → ∀ w₁ w₂ : List Q,
      w₁.length = len → w₂.length = len →
      M.IsWalkList w₁ → M.IsWalkList w₂ →
      w₁.head? = some u → w₂.head? = some u →
      (∀ x ∈ w₁, x ∈ S) → (∀ x ∈ w₂, x ∈ S) → w₁ = w₂ := by
    intro len
    induction len with
    | zero =>
        intro u _ w₁ w₂ hl1 _ hw1
        have := hw1.length_pos
        omega
    | succ len ih =>
        intro u hu w₁ w₂ hl1 hl2 hw1 hw2 hh1 hh2 hm1 hm2
        cases len with
        | zero =>
            rcases List.length_eq_one_iff.mp hl1 with ⟨a, rfl⟩
            rcases List.length_eq_one_iff.mp hl2 with ⟨b, rfl⟩
            simp at hh1 hh2
            rw [hh1, hh2]
        | succ len' =>
            rcases w₁ with _ | ⟨a₁, _ | ⟨b₁, t₁⟩⟩
            · simp at hl1
            · simp at hl1
            · rcases w₂ with _ | ⟨a₂, _ | ⟨b₂, t₂⟩⟩
              · simp at hl2
              · simp at hl2
              · simp only [List.head?, Option.some.injEq] at hh1 hh2
                rw [hh1] at hw1
                rw [hh2] at hw2
                have hb₁S : b₁ ∈ S := hm1 b₁ (List.mem_cons_of_mem _ List.mem_cons_self)
                have hb₂S : b₂ ∈ S := hm2 b₂ (List.mem_cons_of_mem _ List.mem_cons_self)
                have hbeq : b₁ = b₂ := hstep_uniq u hu b₁ hb₁S b₂ hb₂S hw1.1 hw2.1
                subst hbeq
                have ht := ih b₁ hb₁S (b₁ :: t₁) (b₁ :: t₂)
                  (by simpa using hl1) (by simpa using hl2)
                  hw1.2 hw2.2 rfl rfl
                  (fun x hx => hm1 x (List.mem_cons_of_mem _ hx))
                  (fun x hx => hm2 x (List.mem_cons_of_mem _ hx))
                rw [hh1, hh2, ht]
  have huniq : ∀ u ∈ S, ∀ w₁ w₂ : List Q,
      M.IsWalkList w₁ → M.IsWalkList w₂ →
      w₁.head? = some u → w₂.head? = some u →
      (∀ x ∈ w₁, x ∈ S) → (∀ x ∈ w₂, x ∈ S) →
      w₁.length = w₂.length → w₁ = w₂ := fun u hu w₁ w₂ hw1 hw2 hh1 hh2 hm1 hm2 hl =>
    hwalk_uniq w₁.length u hu w₁ w₂ rfl hl.symm hw1 hw2 hh1 hh2 hm1 hm2
  -- Every simple cycle `c` in `S` visits every vertex of `S`.
  have h_all_mem_c : ∀ c : List Q, M.IsSimpleCycleIn S c → ∀ v ∈ S, v ∈ c := by
    intro c hc v hv
    have hL := IsSimpleCycle.edgeLen_bounds hc
    have hc_ne : c ≠ [] := List.ne_nil_of_length_pos hc.1.1.length_pos
    let u₀ := blockHead M.start c
    have hc_hh : c.head? = some u₀ := blockHead_eq_head? M.start hc_ne
    have hc_hl : c.getLast? = some u₀ := hc.1.2.2.1.symm.trans hc_hh
    have hu₀S : u₀ ∈ S := hc.2 u₀ (by
      have hm := List.head_mem hc_ne
      rw [List.head?_eq_some_head hc_ne] at hc_hh
      exact (Option.some.inj hc_hh) ▸ hm)
    obtain ⟨b₁, hb₁_eq⟩ : ∃ b₁ : Q, c[1]? = some b₁ := by
      rcases c with _ | ⟨a, _ | ⟨b, t⟩⟩
      · have := hc.1.2.1; simp at this
      · have := hc.1.2.1; simp at this
      · exact ⟨b, rfl⟩
    have hmem_rep : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ repeatClosedWalk c k, x ∈ c := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ihk =>
          cases k with
          | zero => intro _ hx; exact hx
          | succ k' =>
              intro x hx
              change x ∈ joinWalk c (repeatClosedWalk c (k' + 1)) at hx
              rw [joinWalk, List.mem_append] at hx
              rcases hx with hx | hx
              · exact List.dropLast_subset _ hx
              · exact ihk (by omega) x hx
    have hreach : M.Reach u₀ v :=
      M.reach_trans ((M.mem_sccFinset q u₀).mp hu₀S).2 ((M.mem_sccFinset q v).mp hv).1
    obtain ⟨p, hp_hw, hp_hh, hp_hl, _, _⟩ := M.exists_nodup_walk_of_reach hreach
    have hp_mem : ∀ x ∈ p, x ∈ S := M.mem_scc_of_walk_endpoints hp_hw hp_hh hp_hl hu₀S hv
    set R := repeatClosedWalk c (p.length + 1)
    obtain ⟨hR_hw, hR_hh, _, _, hR_mem, hR_edge⟩ :=
      repeatClosedWalk_spec M hc.1.1 hc.1.2.1 hc_hh hc_hl hb₁_eq hc.2 (p.length + 1) (by omega)
    have hp_le_R : p.length ≤ R.length := by
      have hce : 1 ≤ edgeLen c := hL.1
      have h1 : edgeLen R = R.length - 1 := rfl
      change edgeLen R = (p.length + 1) * edgeLen c at hR_edge
      have h2 := hR_hw.length_pos
      have hlen_R : R.length = (p.length + 1) * edgeLen c + 1 := by
        rw [h1] at hR_edge
        have hlen_add : R.length - 1 + 1 = R.length := Nat.sub_add_cancel h2
        rw [← hlen_add, hR_edge]
      nlinarith
    have hRp_hw : M.IsWalkList (R.take p.length) :=
      isWalkList_take hR_hw hp_hw.length_pos
    have hRp_len : (R.take p.length).length = p.length := by
      rw [List.length_take, Nat.min_eq_left hp_le_R]
    have hRp_hh : (R.take p.length).head? = some u₀ := by
      have hp_pos := hp_hw.length_pos
      have htake_len : 0 < (R.take p.length).length := by rw [hRp_len]; exact hp_pos
      have h0 : (R.take p.length)[0]'htake_len = R[0]'(by omega) := by
        simp [List.getElem_take]
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem htake_len, h0]
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < R.length)] at hR_hh
      exact congrArg some (Option.some.inj hR_hh)
    have hp_eq : p = R.take p.length :=
      huniq u₀ hu₀S p (R.take p.length) hp_hw hRp_hw hp_hh hRp_hh hp_mem
        (fun x hx => hR_mem x (List.mem_of_mem_take hx)) hRp_len.symm
    have hv_p : v ∈ p := by
      have hp_ne : p ≠ [] := List.ne_nil_of_length_pos hp_hw.length_pos
      have hm := List.getLast_mem hp_ne
      rw [List.getLast?_eq_some_getLast hp_ne] at hp_hl
      exact (Option.some.inj hp_hl) ▸ hm
    exact hmem_rep (p.length + 1) (by omega) v (List.mem_of_mem_take (hp_eq ▸ hv_p))
  have hcyc_full : ∀ c : List Q, M.IsSimpleCycleIn S c → edgeLen c = S.card := by
    intro c hc
    have hL := IsSimpleCycle.edgeLen_bounds hc
    have hc_ne : c ≠ [] := List.ne_nil_of_length_pos hc.1.1.length_pos
    let u₀ := blockHead M.start c
    have hc_hh : c.head? = some u₀ := blockHead_eq_head? M.start hc_ne
    have hc_hl : c.getLast? = some u₀ := hc.1.2.2.1.symm.trans hc_hh
    have hc_eq_tail : c = u₀ :: c.tail := by
      rcases List.exists_cons_of_ne_nil hc_ne with ⟨a, t, rfl⟩
      have ha : a = u₀ := Option.some.inj hc_hh
      rw [ha]
      rfl
    have hu₀_in_tail : u₀ ∈ c.tail := by
      have hc_tail_ne : c.tail ≠ [] := by
        have := hc.1.2.1
        rcases c with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at this ⊢
      have hm := List.getLast_mem hc_tail_ne
      have hlt : c.tail.getLast? = some u₀ := by
        rw [hc_eq_tail] at hc_hl
        rcases List.exists_cons_of_ne_nil hc_tail_ne with ⟨th, tt, htt⟩
        rw [htt] at hc_hl ⊢
        simpa using hc_hl
      rw [List.getLast?_eq_some_getLast hc_tail_ne] at hlt
      exact (Option.some.inj hlt) ▸ hm
    have hS_sub_c : S ⊆ c.tail.toFinset := by
      intro v hv
      rw [List.mem_toFinset]
      have hv_c := h_all_mem_c c hc v hv
      rw [hc_eq_tail, List.mem_cons] at hv_c
      rcases hv_c with rfl | hv_t
      · exact hu₀_in_tail
      · exact hv_t
    have hcard_ge : S.card ≤ edgeLen c := by
      calc
        S.card ≤ c.tail.toFinset.card := Finset.card_le_card hS_sub_c
        _ = c.tail.length := List.toFinset_card_of_nodup hc.1.2.2.2
        _ = edgeLen c := by simp [edgeLen, List.length_tail]
    exact le_antisymm hL.2.1 hcard_ge
  have hgcd_eq : M.sccGCD S = S.card := by
    obtain ⟨l₀, hl₀⟩ := hnt
    obtain ⟨c₀, hc₀, rfl⟩ := (M.mem_sccCycleLengths S l₀).mp hl₀
    have hlen₀ := hcyc_full c₀ hc₀
    have hset_eq : ∀ l ∈ M.sccCycleLengths S, S.card = l := by
      intro l hl
      obtain ⟨c, hc, rfl⟩ := (M.mem_sccCycleLengths S l).mp hl
      exact (hcyc_full c hc).symm
    have hdvd1 : M.sccGCD S ∣ S.card := by
      rw [← hlen₀]
      exact Finset.gcd_dvd hl₀
    have hdvd2 : S.card ∣ M.sccGCD S := by
      change S.card ∣ (M.sccCycleLengths S).gcd id
      apply Finset.dvd_gcd
      intro l hl
      have := hset_eq l hl
      simpa using dvd_of_eq this
    exact Nat.dvd_antisymm hdvd1 hdvd2
  refine ⟨huniq, hgcd_eq, fun u hu => ?_⟩
  obtain ⟨l₀, hl₀⟩ := hnt
  obtain ⟨c, hc, rfl⟩ := (M.mem_sccCycleLengths S l₀).mp hl₀
  have hlen_c := hcyc_full c hc
  have hu_c : u ∈ c := h_all_mem_c c hc u hu
  -- Rotate `c` at `u` so it starts and ends at `u`.
  rcases List.append_of_mem hu_c with ⟨c₁, c₂, rfl⟩
  cases c₁ with
  | nil =>
      have hc_hh : (u :: c₂).head? = some u := rfl
      exact ⟨u :: c₂, hc, hc_hh, hc.1.2.2.1.symm.trans hc_hh, hlen_c⟩
  | cons a c₁' =>
      let w₁ := u :: c₂
      let w₂ := (a :: c₁') ++ [u]
      have hc_eq : (a :: c₁') ++ u :: c₂ = w₁.dropLast.dropLast ++ [] ++ (a :: c₁' ++ u :: c₂) ∨ True := Or.inr trivial
      have hsp := IsWalkList.split_mid hc.1.1
      have hw₁_hw : M.IsWalkList w₁ := hsp.2
      have hw₂_hw : M.IsWalkList w₂ := hsp.1
      have hc_hh_a : ((a :: c₁') ++ u :: c₂).head? = some a := rfl
      have hw₁_hl : w₁.getLast? = some a := by
        have hw₁_ne : w₁ ≠ [] := List.cons_ne_nil u c₂
        have hfull_last : ((a :: c₁') ++ u :: c₂).getLast? = w₁.getLast? :=
          List.getLast?_append_of_ne_nil (a :: c₁') hw₁_ne
        exact hfull_last.symm.trans (hc.1.2.2.1.symm.trans hc_hh_a)
      have hw₂_hh : w₂.head? = some a := rfl
      let c' := joinWalk w₁ w₂
      obtain ⟨hc'_hw, hc'_hh, hc'_hl, hc'_edge, hc'_sub⟩ :=
        joinWalk_spec hw₁_hw hw₂_hw (hw₁_hl.trans hw₂_hh.symm)
      have hc'_len : c'.length = ((a :: c₁') ++ u :: c₂).length := by
        have hw₁_len : 1 ≤ w₁.length := by simp [w₁]
        have hw₂_len : 1 ≤ w₂.length := by simp [w₂]
        have hc'_pos := hc'_hw.length_pos
        change edgeLen c' = edgeLen w₁ + edgeLen w₂ at hc'_edge
        unfold edgeLen at hc'_edge
        simp only [w₁, w₂, List.length_cons, List.length_append, List.length_nil] at hc'_edge ⊢
        omega
      have hc'_edge_eq : edgeLen c' = S.card := by
        rw [← hlen_c]
        unfold edgeLen
        rw [hc'_len]
      have hc'_mem : ∀ x ∈ c', x ∈ S := fun x hx => by
        rcases hc'_sub x hx with hx | hx
        · exact hc.2 x (List.mem_append_right _ hx)
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hc.2 x (List.mem_append_left _ hx)
          · exact hu
      have hc'_tail_nd : c'.tail.Nodup := by
        -- `c'.tail.length = S.card` and `c'.tail` is a subset of `c.tail`? Actually even simpler:
        -- `((a :: c₁') ++ u :: c₂).tail = c₁' ++ u :: c₂`, and `c'.tail = c₂ ++ (a :: c₁') ++ [u]?` Wait:
        -- `w₁.dropLast ++ w₂`!
        have hw₂_eq : w₂ = (a :: c₁') ++ [u] := rfl
        have hw₁_last : w₁ = w₁.dropLast ++ [a] := by
          have hw₁_ne : w₁ ≠ [] := List.cons_ne_nil u c₂
          conv_lhs => rw [← List.dropLast_append_getLast hw₁_ne]
          rw [List.getLast?_eq_some_getLast hw₁_ne] at hw₁_hl
          rw [Option.some.inj hw₁_hl]
        have hc_tail_eq : ((a :: c₁') ++ u :: c₂).tail = c₁' ++ u :: c₂ := rfl
        have hc'_tail_sub : c'.tail.Perm (((a :: c₁') ++ u :: c₂).tail) := by
          -- Wait: `w₁.dropLast = u :: c₂.dropLast`, wait `w₁.head = u`! Wait: `w₁.dropLast` has `a` removed at the end!
          -- Better: `c'.length = S.card + 1`, so `c'.tail.length = S.card`!
          -- Wait: in `(u :: c₂).dropLast ++ ((a :: c₁') ++ [u])`:
          -- If `c₂ = []`, `u :: []` has `dropLast = []`, `w₁ = [u]`, `a = u`,
          -- `c' = a :: c₁' ++ [u]` (`tail = c₁' ++ [u]`, perm of `c₁' ++ [u]`)!
          -- If `c₂ ≠ []`, `c₂ = c₂.dropLast ++ [a]`, so
          -- `c'.tail = c₂.dropLast ++ (a :: c₁') ++ [u] = c₂ ++ c₁' ++ [u]`, perm of `c₁' ++ u :: c₂`!
          cases c₂ with
          | nil =>
              have hau : a = u := by
                have : ([u] : List Q).getLast? = some u := rfl
                exact (Option.some.inj (this.symm.trans hw₁_hl)).symm
              subst hau
              have hc'_eq : c' = a :: (c₁' ++ [a]) := rfl
              rw [hc'_eq, List.tail_cons, hc_tail_eq]
          | cons d ds =>
              have hc2_dl : (u :: d :: ds).dropLast = u :: (d :: ds).dropLast :=
                List.dropLast_cons_of_ne_nil (by simp)
              have hc2_last : (d :: ds).getLast (by simp) = a := by
                have h1 : (u :: d :: ds).getLast? = some ((d :: ds).getLast (by simp)) := by
                  rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]
                exact Option.some.inj (h1.symm.trans hw₁_hl)
              have hc2_eq : d :: ds = (d :: ds).dropLast ++ [a] := by
                conv_lhs => rw [← List.dropLast_append_getLast (by simp : d :: ds ≠ []), hc2_last]
              have hc'_eq : c'.tail = (d :: ds).dropLast ++ a :: (c₁' ++ [u]) := by
                change (joinWalk (u :: d :: ds) w₂).tail = _
                simp only [joinWalk, hc2_dl, List.cons_append, List.tail_cons, w₂]
              rw [hc'_eq, hc_tail_eq]
              have hm1 : ((d :: ds).dropLast ++ a :: (c₁' ++ [u])).Perm
                  (a :: ((d :: ds).dropLast ++ (c₁' ++ [u]))) := List.perm_middle
              have hm2 : (a :: ((d :: ds).dropLast ++ (c₁' ++ [u]))).Perm
                  ((d :: ds) ++ (c₁' ++ [u])) := by
                rw [← List.cons_append]
                conv_rhs => rw [hc2_eq]
                exact List.Perm.append_right (c₁' ++ [u])
                  (List.perm_append_singleton a (d :: ds).dropLast).symm
              have hm3 : ((d :: ds) ++ (c₁' ++ [u])).Perm (c₁' ++ u :: d :: ds) := by
                have p1 : ((d :: ds) ++ (c₁' ++ [u])).Perm (((d :: ds) ++ c₁') ++ [u]) := by
                  rw [List.append_assoc]
                have p2 : (((d :: ds) ++ c₁') ++ [u]).Perm (u :: ((d :: ds) ++ c₁')) :=
                  List.perm_append_singleton u ((d :: ds) ++ c₁')
                have p3 : (u :: ((d :: ds) ++ c₁')).Perm (u :: (c₁' ++ d :: ds)) :=
                  List.Perm.cons u List.perm_append_comm
                have p4 : (u :: (c₁' ++ d :: ds)).Perm (c₁' ++ u :: d :: ds) :=
                  List.perm_middle.symm
                exact ((p1.trans p2).trans p3).trans p4
              exact (hm1.trans hm2).trans hm3
        exact hc'_tail_sub.symm.nodup hc.1.2.2.2
      have hc'_hl_u : c'.getLast? = some u := by
        refine hc'_hl.trans ?_
        change ((a :: c₁') ++ [u]).getLast? = some u
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        rfl
      exact ⟨c', ⟨⟨hc'_hw, by rw [hc'_len]; exact hc.1.2.1, hc'_hh.trans hc'_hl_u.symm, hc'_tail_nd⟩,
        hc'_mem⟩, hc'_hh, hc'_hl_u, hc'_edge_eq⟩

/-- Every valid block chain `B` is recovered by `M.sccBlocks B.flatten`. -/
theorem IsBlockChain.sccBlocks_flatten {Q : Type} [Fintype Q] {M : UnaryXNFA Q} {B : List (List Q)}
    (hB : M.IsBlockChain B) :
    M.sccBlocks B.flatten = B := by
  classical
  have hgen : ∀ l : List (List Q), l ≠ [] →
      (∀ b ∈ l, b ≠ [] ∧ M.IsWalkList b ∧
        ∀ x ∈ b, M.sccFinset x = M.sccFinset (blockHead M.start b)) →
      (l.map (fun b => M.sccFinset (blockHead M.start b))).Nodup →
      M.sccBlocks l.flatten = l := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons b bs ih =>
        intro _ hbv hnd
        have hb_spec := hbv b List.mem_cons_self
        have hblk : ∀ b0 : List Q, b0 ≠ [] →
            (∀ x ∈ b0, M.sccFinset x = M.sccFinset (blockHead M.start b0)) →
            ∀ tl : List Q, (tl = [] ∨ ∃ th tr, tl = th :: tr ∧ M.sccFinset th ≠ M.sccFinset (blockHead M.start b0)) →
            (tl ≠ [] → M.sccBlocks tl = bs) →
            M.sccBlocks (b0 ++ tl) = b0 :: (if tl = [] then [] else bs) := by
          intro b0 hb0 hmem0 tl htl hrec_tl
          induction b0 with
          | nil => exact absurd rfl hb0
          | cons u us ihu =>
              cases us with
              | nil =>
                  cases tl with
                  | nil =>
                      simp [sccBlocks]
                  | cons th tr =>
                      have hne_scc : M.sccFinset u ≠ M.sccFinset th := by
                        rcases htl with h0 | ⟨th', tr', heq, hne_s⟩
                        · simp at h0
                        · cases heq
                          exact Ne.symm (by simpa [blockHead] using hne_s)
                      simp only [List.singleton_append, sccBlocks, hne_scc, ↓reduceIte,
                        hrec_tl (by simp)]
                      simp
              | cons v vs =>
                  have hsame_uv : M.sccFinset u = M.sccFinset v := by
                    have h1 := hmem0 u List.mem_cons_self
                    have h2 := hmem0 v (List.mem_cons_of_mem u List.mem_cons_self)
                    exact h1.trans h2.symm
                  have hih_u := ihu (by simp) (fun x hx => by
                    have := hmem0 x (List.mem_cons_of_mem u hx)
                    exact this.trans (hmem0 v (List.mem_cons_of_mem u List.mem_cons_self)).symm)
                    (by
                      rcases htl with rfl | ⟨th, tr, heq, hne⟩
                      · exact Or.inl rfl
                      · refine Or.inr ⟨th, tr, heq, ?_⟩
                        simpa [blockHead, hsame_uv] using hne)
                  simp only [List.cons_append, sccBlocks, hsame_uv, ↓reduceIte]
                  change (match M.sccBlocks ((v :: vs) ++ tl) with
                    | [] => [[u]]
                    | hd :: tl' => (u :: hd) :: tl') = _
                  rw [hih_u]
        cases bs with
        | nil =>
            simpa using hblk b hb_spec.1 hb_spec.2.2 [] (Or.inl rfl) (fun h => absurd rfl h)
        | cons b2 bs2 =>
            have hih := ih (by simp) (fun x hx => hbv x (List.mem_cons_of_mem b hx))
              (List.nodup_cons.mp hnd).2
            have hb2_spec := hbv b2 (List.mem_cons_of_mem b List.mem_cons_self)
            have hne_f : (b2 :: bs2).flatten ≠ [] := by
              cases b2 with
              | nil => exact absurd rfl hb2_spec.1
              | cons z zs => simp
            rcases List.exists_cons_of_ne_nil hne_f with ⟨th, tr, hfl_eq⟩
            have hth_eq : th = blockHead M.start b2 := by
              rcases List.exists_cons_of_ne_nil hb2_spec.1 with ⟨z, zs, hb2e⟩
              rw [List.flatten_cons, hb2e, List.cons_append] at hfl_eq
              cases hfl_eq
              rw [hb2e]
              rfl
            have hne_scc : M.sccFinset th ≠ M.sccFinset (blockHead M.start b) := by
              rw [hth_eq]
              intro heq
              exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨b2, List.mem_cons_self, heq⟩)
            have hres := hblk b hb_spec.1 hb_spec.2.2 (b2 :: bs2).flatten
              (Or.inr ⟨th, tr, hfl_eq, hne_scc⟩) (fun _ => hih)
            rw [List.flatten_cons, hres]
            simp only [eq_false hne_f, ite_false]
  exact hgen B hB.nonempty hB.blocks_valid hB.sccs_nodup

/-! ## Section 2: Repaired Chrobak Normal Form (Lemma 2 & Unary NFA Normal Form) -/

-- Disjointness sum of SCC cardinalities across blocks of a valid block chain.
private theorem blockChain_scc_card_sum_le {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B) :
    (∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card) ≤ Fintype.card Q ∧
      B.length ≤ Fintype.card Q := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin B.length)) : Set (Fin B.length))
      (fun i => M.sccFinset (blockHead M.start B[i])) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hsi : M.sccFinset x = M.sccFinset (blockHead M.start B[i]) :=
      (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp hxi))
    have hsj : M.sccFinset x = M.sccFinset (blockHead M.start B[j]) :=
      (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp hxj))
    have heq_scc : M.sccFinset (blockHead M.start B[i]) = M.sccFinset (blockHead M.start B[j]) :=
      hsi.symm.trans hsj
    have hget_nd := List.nodup_iff_injective_getElem.mp hB.sccs_nodup
    have hij' : (⟨i.val, by simp [i.isLt]⟩ : Fin (B.map _).length) =
        ⟨j.val, by simp [j.isLt]⟩ := hget_nd (by simpa using heq_scc)
    exact hij (Fin.ext (Fin.mk.inj hij'))
  have hsum : ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card ≤ Fintype.card Q := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_univ _
  have hlen : B.length ≤ ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card := by
    calc
      B.length = ∑ _i : Fin B.length, 1 := by simp
      _ ≤ ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card := by
          refine Finset.sum_le_sum fun i _ =>
            Finset.card_pos.mpr ⟨_, M.self_mem_sccFinset _⟩
  exact ⟨hsum, le_trans hlen hsum⟩

-- Helper: sum of `Fin` list map.
private theorem sum_map_getElem {α : Type*} (B : List α) (f : α → ℕ) :
    (B.map f).sum = ∑ i : Fin B.length, f B[i] := by
  induction B with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have huniv : (Finset.univ : Finset (Fin (t.length + 1))) =
          insert 0 (Finset.univ.image Fin.succ) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
      have h0 : (0 : Fin (t.length + 1)) ∉ Finset.univ.image Fin.succ := by
        simp
      rw [huniv, Finset.sum_insert h0, Finset.sum_image (fun x _ y _ h => Fin.succ_injective _ h)]
      rw [ih]
      simp [Fin.getElem_fin]

-- Helper: any walk longer than `n^3 + 1` has at least one heavy non-trivial block.
private theorem weighted_pigeonhole_block {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B)
    (hz : Fintype.card Q ^ 3 + 1 < edgeLen B.flatten) :
    ∃ m : Fin B.length,
      (M.sccFinset (blockHead M.start B[m])).card * (Fintype.card Q ^ 2 - 1) + 1 ≤
        edgeLen B[m] ∧
      (M.sccCycleLengths (M.sccFinset (blockHead M.start B[m]))).Nonempty := by
  classical
  set n := Fintype.card Q
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  obtain ⟨hsum_cards, hB_len_le⟩ := blockChain_scc_card_sum_le M B hB
  have htot : n ^ 3 + 1 < (B.length - 1) + ∑ i : Fin B.length, edgeLen B[i] := by
    rw [← sum_map_getElem B edgeLen, ← hB.edgeLen_flatten]
    exact hz
  have hm : ∃ m : Fin B.length,
      (M.sccFinset (blockHead M.start B[m])).card * (n ^ 2 - 1) + 1 ≤ edgeLen B[m] := by
    by_contra hall
    push Not at hall
    have hle_sum : ∑ i : Fin B.length, edgeLen B[i] ≤
        ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card * (n ^ 2 - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := hall i
      omega
    have hmul_sum : ∑ i : Fin B.length, (M.sccFinset (blockHead M.start B[i])).card * (n ^ 2 - 1) ≤
        n * (n ^ 2 - 1) := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ hsum_cards
    have hcube : n * (n ^ 2 - 1) + (n - 1) = n ^ 3 - 1 := by
      have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn_pos
      have hn3 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn_pos
      zify [hn_pos, hn2, hn3]
      ring
    omega
  obtain ⟨m, hm_le⟩ := hm
  refine ⟨m, hm_le, ?_⟩
  by_contra htriv
  have hm_spec := hB.blocks_valid B[m] (List.getElem_mem m.isLt)
  have hm_mem : ∀ x ∈ B[m], x ∈ M.sccFinset (blockHead M.start B[m]) := fun x hx => by
    have := M.self_mem_sccFinset x
    rwa [hm_spec.2.2 x hx] at this
  obtain ⟨hm_eq, _⟩ := M.walk_in_trivial_scc_eq htriv hm_spec.2.1
    (blockHead_eq_head? M.start hm_spec.1) hm_mem
  have hedge0 : edgeLen B[m] = 0 := by rw [hm_eq]; simp [edgeLen]
  omega

-- Helper: edge length of replacing block `idx` in `B` by `b'`.
private theorem edgeLen_replaceBlock {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B) (idx : Fin B.length) (b' : List Q)
    (hB' : M.IsBlockChain (B.set idx.val b')) :
    edgeLen (B.set idx.val b').flatten + edgeLen B[idx] = edgeLen B.flatten + edgeLen b' := by
  have hset_sum : ∀ (l : List (List Q)) (j : ℕ) (hj : j < l.length) (v : List Q),
      ((l.set j v).map edgeLen).sum + edgeLen (l[j]'hj) = (l.map edgeLen).sum + edgeLen v := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons a t ihl =>
        intro j hj v
        cases j with
        | zero => simp [List.set_cons_zero]; ring
        | succ j' =>
            simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
            have := ihl j' (by simpa using hj) v
            omega
  rw [hB'.edgeLen_flatten, hB.edgeLen_flatten, List.length_set]
  have hs := hset_sum B idx.val idx.isLt b'
  have hidx_eq : B[idx] = B[idx.val] := rfl
  rw [hidx_eq]
  omega

-- Splices `w₁, w₂` (`x₀ → x₀`, equal length `≥ 1`, differing at `[1]?`) into `W` at `x₀`.
private theorem splice_pair_diff_at {Q : Type} (M : UnaryXNFA Q) {S : Finset Q}
    {W w₁ w₂ : List Q} {u₀ v₀ x₀ y₁ y₂ : Q}
    (hW : M.IsWalkList W) (hWh : W.head? = some u₀) (hWl : W.getLast? = some v₀)
    (hWmem : ∀ x ∈ W, x ∈ S) (hxW : x₀ ∈ W)
    (hw₁ : M.IsWalkList w₁) (hw₁h : w₁.head? = some x₀) (hw₁l : w₁.getLast? = some x₀)
    (hw₁_1 : w₁[1]? = some y₁) (hw₁mem : ∀ x ∈ w₁, x ∈ S)
    (hw₂ : M.IsWalkList w₂) (hw₂h : w₂.head? = some x₀) (hw₂l : w₂.getLast? = some x₀)
    (hw₂_1 : w₂[1]? = some y₂) (hw₂mem : ∀ x ∈ w₂, x ∈ S)
    (hw_pos : 1 ≤ edgeLen w₁) (hne_y : y₁ ≠ y₂) (heq_len : edgeLen w₁ = edgeLen w₂) :
    ∃ W₁ W₂ : List Q, ∃ idx : ℕ,
      M.IsWalkList W₁ ∧ M.IsWalkList W₂ ∧
      W₁.head? = some u₀ ∧ W₁.getLast? = some v₀ ∧
      W₂.head? = some u₀ ∧ W₂.getLast? = some v₀ ∧
      (∀ x ∈ W₁, x ∈ S) ∧ (∀ x ∈ W₂, x ∈ S) ∧
      edgeLen W₁ = edgeLen W + edgeLen w₁ ∧ edgeLen W₂ = edgeLen W + edgeLen w₁ ∧
      idx + 1 < W₁.length ∧ idx + 1 < W₂.length ∧
      W₁[idx]? = some y₁ ∧ W₂[idx]? = some y₂ ∧ W₁ ≠ W₂ := by
  obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hxW
  have hw_ge2 : 2 ≤ edgeLen w₁ := by
    by_contra hlt
    have hw_eq1 : edgeLen w₁ = 1 := by omega
    have hw₂_eq1 : edgeLen w₂ = 1 := by omega
    have hlen1 : w₁.length = 2 := by unfold edgeLen at hw_eq1; have := hw₁.length_pos; omega
    have hlen2 : w₂.length = 2 := by unfold edgeLen at hw₂_eq1; have := hw₂.length_pos; omega
    have hy1_eq : w₁.getLast? = some y₁ := by
      rw [List.getLast?_eq_getElem?, hlen1]
      simpa using hw₁_1
    have hy2_eq : w₂.getLast? = some y₂ := by
      rw [List.getLast?_eq_getElem?, hlen2]
      simpa using hw₂_1
    have h1 : x₀ = y₁ := Option.some.inj (hw₁l.symm.trans hy1_eq)
    have h2 : x₀ = y₂ := Option.some.inj (hw₂l.symm.trans hy2_eq)
    exact hne_y (h1.symm.trans h2)
  let W_pre := W.take (k + 1)
  let W_suf := W.drop k
  have hW_ne : W ≠ [] := List.ne_nil_of_length_pos hW.length_pos
  have hWp_ne : W_pre ≠ [] := by simp [W_pre, hW_ne]
  have hWp_dl : W_pre.dropLast = W.take k := by
    apply List.ext_getElem
    · simp [W_pre, List.length_dropLast, List.length_take, Nat.min_eq_left (by omega : k + 1 ≤ W.length),
        Nat.min_eq_left (by omega : k ≤ W.length)]
    · intro i _ _
      simp [W_pre, List.getElem_dropLast, List.getElem_take]
  have hWp_hw : M.IsWalkList W_pre := isWalkList_take hW (Nat.succ_pos _)
  have hWs_hw : M.IsWalkList W_suf := by
    have hW_eq : W = W.take k ++ W[k] :: W.drop (k + 1) := by
      have := (List.take_append_drop k W).symm
      rwa [List.drop_eq_getElem_cons hk] at this
    rw [show W_suf = W[k] :: W.drop (k + 1) from List.drop_eq_getElem_cons hk]
    exact (IsWalkList.split_mid (hW_eq ▸ hW)).2
  have hWp_hh : W_pre.head? = some u₀ := by
    have hlen1 : 0 < W_pre.length := by simp [W_pre]; omega
    have h0 : W_pre[0]'hlen1 = W[0]'(by omega) := by simp [W_pre, List.getElem_take]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen1, h0]
    rwa [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hWh
  have hWp_hl : W_pre.getLast? = some x₀ := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp [W_pre]; omega)]
    simp [W_pre, List.getElem_take, Nat.min_eq_left (by omega : k + 1 ≤ W.length), hgetk]
  have hWs_hh : W_suf.head? = some x₀ := by
    rw [show W_suf = W[k] :: W.drop (k + 1) from List.drop_eq_getElem_cons hk]
    simp [hgetk]
  have hWs_hl : W_suf.getLast? = some v₀ := by
    have hne_d : W.drop k ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_drop]
      omega
    have h1 : W.getLast? = (W.drop k).getLast? := by
      conv_lhs => rw [← List.take_append_drop k W]
      exact List.getLast?_append_of_ne_nil _ hne_d
    exact h1.symm.trans hWl
  have build_one : ∀ w : List Q, M.IsWalkList w → w.head? = some x₀ → w.getLast? = some x₀ →
      2 ≤ edgeLen w → ∀ y : Q, w[1]? = some y → (∀ x ∈ w, x ∈ S) →
      ∃ W' : List Q, M.IsWalkList W' ∧ W'.head? = some u₀ ∧ W'.getLast? = some v₀ ∧
        (∀ x ∈ W', x ∈ S) ∧ edgeLen W' = edgeLen W + edgeLen w ∧
        (k + 1) + 1 < W'.length ∧ W'[k + 1]? = some y := by
    intro w hw hwh hwl hw2 y hw1 hwmem
    let Wp_w := joinWalk W_pre w
    obtain ⟨h1_hw, h1_hh, h1_hl, h1_edge, h1_sub⟩ :=
      joinWalk_spec hWp_hw hw (hWp_hl.trans hwh.symm)
    let W' := joinWalk Wp_w W_suf
    obtain ⟨h2_hw, h2_hh, h2_hl, h2_edge, h2_sub⟩ :=
      joinWalk_spec h1_hw hWs_hw ((h1_hl.trans hwl).trans hWs_hh.symm)
    have hW12 : edgeLen W = edgeLen W_pre + edgeLen W_suf := by
      have hlen1 : W_pre.length = k + 1 := List.length_take_of_le (by omega)
      have hlen2 : W_suf.length = W.length - k := List.length_drop
      unfold edgeLen
      omega
    have hedge_W' : edgeLen W' = edgeLen W + edgeLen w := by
      rw [h2_edge, h1_edge, hW12]; ring
    have hlen_gt : (k + 1) + 1 < W'.length := by
      have hW_len : edgeLen W = W.length - 1 := rfl
      have hw_len : edgeLen w = w.length - 1 := rfl
      have hW'_len : edgeLen W' = W'.length - 1 := rfl
      have := hW.length_pos
      omega
    have hWp_w_dl : Wp_w.dropLast = W_pre.dropLast ++ w.dropLast :=
      List.dropLast_append_of_ne_nil (List.ne_nil_of_length_pos hw.length_pos)
    have hW'_eq : W' = W.take k ++ w.dropLast ++ W_suf := by
      change joinWalk Wp_w W_suf = _
      simp only [joinWalk, hWp_w_dl, hWp_dl]
    have hget_k1 : W'[k + 1]? = some y := by
      have htk_len : (W.take k).length = k := List.length_take_of_le (by omega)
      rw [hW'_eq, List.append_assoc, List.getElem?_append_right (by omega)]
      rw [htk_len, Nat.add_sub_cancel_left]
      rcases w with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp at hw1
      · simp at hw1
      · cases rest with
        | nil =>
            have : edgeLen [a, b] = 1 := rfl
            omega
        | cons c cs =>
            have hy : b = y := Option.some.inj hw1
            have hw_dl : (a :: b :: c :: cs).dropLast = a :: b :: (c :: cs).dropLast := by
              rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (by simp)]
            rw [hw_dl]
            simp [hy]
    refine ⟨W', h2_hw, h2_hh.trans (h1_hh.trans hWp_hh), h2_hl.trans hWs_hl, fun x hx => ?_,
      hedge_W', hlen_gt, hget_k1⟩
    rcases h2_sub x hx with hx | hx
    · rcases h1_sub x hx with hx | hx
      · exact hWmem x (List.mem_of_mem_take hx)
      · exact hwmem x hx
    · exact hWmem x (List.mem_of_mem_drop hx)
  obtain ⟨W₁, hW₁_hw, hW₁_hh, hW₁_hl, hW₁_mem, hW₁_edge, hW₁_lt, hW₁_k1⟩ :=
    build_one w₁ hw₁ hw₁h hw₁l hw_ge2 y₁ hw₁_1 hw₁mem
  obtain ⟨W₂, hW₂_hw, hW₂_hh, hW₂_hl, hW₂_mem, hW₂_edge, hW₂_lt, hW₂_k1⟩ :=
    build_one w₂ hw₂ hw₂h hw₂l (heq_len ▸ hw_ge2) y₂ hw₂_1 hw₂mem
  refine ⟨W₁, W₂, k + 1, hW₁_hw, hW₂_hw, hW₁_hh, hW₁_hl, hW₂_hh, hW₂_hl, hW₁_mem, hW₂_mem,
    hW₁_edge, hW₂_edge.trans (congrArg (edgeLen W + ·) heq_len.symm), hW₁_lt, hW₂_lt,
    hW₁_k1, hW₂_k1, fun heq => ?_⟩
  rw [heq, hW₂_k1] at hW₁_k1
  exact hne_y (Option.some.inj hW₁_k1).symm

-- Helper: `joinWalk` preserves a differing index strictly inside `p₁.dropLast`.
private theorem joinWalk_getElem?_of_lt_pred {Q : Type} {p₁ p₂ : List Q} {idx : ℕ}
    (hidx : idx + 1 < p₁.length) :
    (joinWalk p₁ p₂)[idx]? = p₁[idx]? := by
  have hdl_len : p₁.dropLast.length = p₁.length - 1 := List.length_dropLast
  have hlt : idx < p₁.dropLast.length := by rw [hdl_len]; omega
  rw [joinWalk, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt,
    List.getElem?_eq_getElem (by omega), List.getElem_dropLast]

-- Helper: pure-`ℕ` arithmetic slack for distinct `S_m ≠ S_j` in `two_walks_of_branching_block`.
private theorem two_walks_branching_alg_m_ne_j {a b n : ℕ}
    (ha : 1 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ n) :
    (a ^ 2 - 1) + a * (b ^ 2 + 2 * b - 2) + (a - 1) * a < a * (n ^ 2 - 1) + 1 := by
  have h1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha
  have h2 : 2 ≤ b ^ 2 + 2 * b := by nlinarith
  set t := b ^ 2 + 2 * b - 2
  have ht : t + 2 = b ^ 2 + 2 * b := Nat.sub_add_cancel h2
  have hsq : (a + b) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hab 2
  have h2a : 2 * a ≤ a ^ 2 + 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha2
    · simp
    · have : 2 * a ≤ a * a := Nat.mul_le_mul_right a (by omega)
      nlinarith
  have h2b : 2 * b ≤ 2 * a * b := by
    have : 2 * b ≤ (2 * a) * b := Nat.mul_le_mul_right b (by omega)
    simpa [Nat.mul_assoc] using this
  have h_mid : t + 2 * a ≤ n ^ 2 := by
    have hexp : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
    omega
  have h_mul : a * t + 2 * a ^ 2 ≤ a * n ^ 2 := by
    calc
      a * t + 2 * a ^ 2 = a * (t + 2 * a) := by ring
      _ ≤ a * n ^ 2 := Nat.mul_le_mul_left a h_mid
  have h_am1 : (a - 1) * a + a = a ^ 2 := by
    calc
      (a - 1) * a + a = ((a - 1) + 1) * a := by ring
      _ = a * a := by rw [Nat.sub_add_cancel ha]
      _ = a ^ 2 := by ring
  have h_n1 : a * (n ^ 2 - 1) + a = a * n ^ 2 := by
    have h3 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
    calc
      a * (n ^ 2 - 1) + a = a * ((n ^ 2 - 1) + 1) := by ring
      _ = a * n ^ 2 := by rw [Nat.sub_add_cancel h3]
  have ha1 : (a ^ 2 - 1) + 1 = a ^ 2 := Nat.sub_add_cancel h1
  omega

-- Helper: pure-`ℕ` arithmetic slack when `S_m.card = n ≥ 3` in `two_walks_of_branching_block`.
private theorem two_walks_branching_alg_full {n : ℕ} (hn : 3 ≤ n) :
    (n ^ 2 - 1) + n ^ 2 + (n - 1) * n < n ^ 3 + 1 := by
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
  have h_nm1 : (n - 1) * n + n = n ^ 2 := by
    calc
      (n - 1) * n + n = ((n - 1) + 1) * n := by ring
      _ = n * n := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = n ^ 2 := by ring
  have h_3n : 3 * n ^ 2 ≤ n ^ 3 := by
    calc
      3 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn
      _ = n ^ 3 := by ring
  have hn1 : (n ^ 2 - 1) + 1 = n ^ 2 := Nat.sub_add_cancel h1
  omega

-- Helper: pure-`ℕ` arithmetic slack when `2 ≤ S_m.card < n` in `two_walks_of_branching_block`.
private theorem two_walks_branching_alg_m_eq_j {a n : ℕ} (ha : 2 ≤ a) (han : a < n) :
    (a ^ 2 - 1) + a ^ 2 + (a - 1) * a < a * (n ^ 2 - 1) + 1 := by
  have h1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a (by omega)
  have h_am1 : (a - 1) * a + a = a ^ 2 := by
    calc
      (a - 1) * a + a = ((a - 1) + 1) * a := by ring
      _ = a * a := by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
      _ = a ^ 2 := by ring
  have hsq : (a + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left han 2
  have h_3a : 3 * a ≤ n ^ 2 - 1 := by
    have h_a_le : a ≤ a ^ 2 := by
      calc
        a = 1 * a := (Nat.one_mul a).symm
        _ ≤ a * a := Nat.mul_le_mul_right a (by omega)
        _ = a ^ 2 := by ring
    have hexp : (a + 1) ^ 2 = a ^ 2 + 2 * a + 1 := by ring
    omega
  have h_mul : 3 * a ^ 2 ≤ a * (n ^ 2 - 1) := by
    calc
      3 * a ^ 2 = a * (3 * a) := by ring
      _ ≤ a * (n ^ 2 - 1) := Nat.mul_le_mul_left a h_3a
  have ha1 : (a ^ 2 - 1) + 1 = a ^ 2 := Nat.sub_add_cancel h1
  omega

-- Helper: shared `dvd_sub` arithmetic on plain naturals for walk splicing.
private theorem dvd_sub_walk_diff {d cs H D B b_base σ Z : ℕ}
    (h1 : d ∣ cs) (h2 : d ∣ H) (h3 : d ∣ D)
    (hm : B = σ + cs) (hb : b_base = H + σ) (ht : B = b_base + D + Z) :
    d ∣ Z := by
  have hZ : Z = cs - (H + D) := by omega
  rw [hZ]
  exact Nat.dvd_sub h1 (dvd_add h2 h3)

-- Helper: rebuilds block `m` inside non-trivial SCC `S_m` using a Hamiltonian tour so that
-- `∀ x ∈ S_m, x ∈ b'_m` and `edgeLen b'_m + D = edgeLen B[m]`, provided `d_m ∣ D` and enough
-- slack remains above `(S_m.card - 1) * S_m.card`.
private theorem extend_block_with_sub_gcd {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B) (m : Fin B.length)
    (hm_nt : (M.sccCycleLengths (M.sccFinset (blockHead M.start B[m]))).Nonempty)
    (D : ℕ) (hd_D : M.sccGCD (M.sccFinset (blockHead M.start B[m])) ∣ D)
    (hroom : (M.sccFinset (blockHead M.start B[m])).card ^ 2 - 1 + D +
      ((M.sccFinset (blockHead M.start B[m])).card - 1) *
        (M.sccFinset (blockHead M.start B[m])).card < edgeLen B[m]) :
    let S_m := M.sccFinset (blockHead M.start B[m])
    ∃ b'_m : List Q, b'_m ≠ [] ∧ M.IsWalkList b'_m ∧
      b'_m.head? = some (blockHead M.start B[m]) ∧
      b'_m.getLast? = some (blockLast M.start B[m]) ∧
      (∀ x ∈ b'_m, x ∈ S_m) ∧ (∀ x ∈ S_m, x ∈ b'_m) ∧
      edgeLen b'_m + D = edgeLen B[m] := by
  classical
  intro S_m
  set d_m := M.sccGCD S_m
  have hd_m_bounds := M.sccGCD_bounds hm_nt
  have hm_spec := hB.blocks_valid B[m] (List.getElem_mem m.isLt)
  have hm_memS : ∀ x ∈ B[m], x ∈ S_m := fun x hx => by
    have := M.self_mem_sccFinset x
    rwa [hm_spec.2.2 x hx] at this
  obtain ⟨σ, cs, hσ_hw, hσ_nd, hσ_hh, hσ_hl, hσ_mem, hcs, heq_len_m⟩ :=
    M.peel_walk_in_scc S_m B[m].length B[m] rfl hm_spec.2.1 hm_memS
  have hσ_ne : σ ≠ [] := List.ne_nil_of_length_pos hσ_hw.length_pos
  have hσ_len_le : σ.length ≤ S_m.card := by
    rw [← List.toFinset_card_of_nodup hσ_nd]
    exact Finset.card_le_card fun x hx => hσ_mem x (List.mem_toFinset.mp hx)
  have hσ_edge_le : edgeLen σ ≤ S_m.card - 1 := by unfold edgeLen; omega
  have hd_cs : d_m ∣ (cs.map edgeLen).sum := by
    clear hσ_hw hσ_nd hσ_hh hσ_hl hσ_mem hσ_ne hσ_len_le hσ_edge_le heq_len_m
    induction cs with
    | nil => simp
    | cons c cs' ih =>
        simp only [List.map_cons, List.sum_cons]
        refine dvd_add ?_ (ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)))
        exact Finset.gcd_dvd ((M.mem_sccCycleLengths S_m (edgeLen c)).mpr
          ⟨c, hcs c List.mem_cons_self, rfl⟩)
  set u_m := blockHead M.start B[m]
  set v_m := blockLast M.start B[m]
  have hu_mS : u_m ∈ S_m := M.self_mem_sccFinset u_m
  have hS_m_pos : 1 ≤ S_m.card := Finset.card_pos.mpr ⟨u_m, hu_mS⟩
  have hS_m_bounds : ∀ l ∈ M.sccCycleLengths S_m, 1 ≤ l ∧ l ≤ S_m.card := by
    intro l hl
    obtain ⟨c, hc, rfl⟩ := (M.mem_sccCycleLengths S_m l).mp hl
    have hb := IsSimpleCycle.edgeLen_bounds hc
    exact ⟨hb.1, hb.2.1⟩
  obtain ⟨H, hH, hHh, hHl, hHmem, hHvis, hHprod, _, hHdvd⟩ :=
    M.exists_hamiltonian_closed_walk hu_mS
  let b_base := joinWalk H σ
  have hHσ_join : H.getLast? = σ.head? :=
    hHl.trans (hσ_hh.trans (blockHead_eq_head? M.start hm_spec.1)).symm
  obtain ⟨hb_hw, hb_hh, hb_hl, hb_edge, hb_sub⟩ := joinWalk_spec hH hσ_hw hHσ_join
  have hb_memS : ∀ x ∈ b_base, x ∈ S_m := fun x hx => by
    rcases hb_sub x hx with hx | hx
    · exact hHmem x hx
    · exact hσ_mem x hx
  have hb_vis : ∀ x ∈ S_m, x ∈ b_base := fun x hx => by
    have hH_ne : H ≠ [] := List.ne_nil_of_length_pos hH.length_pos
    have hH_sp : H = H.dropLast ++ [u_m] := by
      conv_lhs => rw [← List.dropLast_append_getLast hH_ne]
      rw [List.getLast?_eq_some_getLast hH_ne] at hHl
      rw [Option.some.inj hHl]
    have hxH := hHvis x hx
    rw [hH_sp, List.mem_append, List.mem_singleton] at hxH
    change x ∈ H.dropLast ++ σ
    rw [List.mem_append]
    rcases hxH with hxH | rfl
    · exact Or.inl hxH
    · right
      have h1 : σ.head hσ_ne = blockHead M.start B[m] := by
        apply Option.some.inj
        rw [← List.head?_eq_some_head hσ_ne, hσ_hh, blockHead_eq_head? M.start hm_spec.1]
      change blockHead M.start B[m] ∈ σ
      rw [← h1]
      exact List.head_mem hσ_ne
  have hb_le_sq : edgeLen b_base ≤ S_m.card ^ 2 - 1 := by
    rw [hb_edge]
    have hsq : 1 ≤ S_m.card ^ 2 := Nat.one_le_pow 2 S_m.card hS_m_pos
    calc
      edgeLen H + edgeLen σ ≤ S_m.card * (S_m.card - 1) + (S_m.card - 1) :=
        Nat.add_le_add hHprod hσ_edge_le
      _ = S_m.card ^ 2 - 1 := by
          zify [hS_m_pos, hsq]
          ring
  have h_u_m : b_base.head? = some u_m := hb_hh.trans hHh
  have h_v_m : b_base.getLast? = some v_m :=
    hb_hl.trans (hσ_hl.trans (blockLast_eq_getLast? M.start hm_spec.1))
  have hroom_base : edgeLen b_base + D + (S_m.card - 1) * S_m.card < edgeLen B[m] :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hb_le_sq _) _) hroom
  set Z := edgeLen B[m] - (edgeLen b_base + D)
  have hZ_gt : (S_m.card - 1) * S_m.card < Z := by
    rw [Nat.lt_sub_iff_add_lt, Nat.add_comm]
    exact hroom_base
  have hle_Z : edgeLen b_base + D ≤ edgeLen B[m] :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hroom_base)
  have hZ_dvd : d_m ∣ Z := by
    have htot_eq : edgeLen B[m] = edgeLen (joinWalk H σ) + D + Z :=
      (Nat.add_sub_of_le hle_Z).symm
    exact dvd_sub_walk_diff hd_cs hHdvd hd_D heq_len_m hb_edge htot_eq
  have hZ_comb : IsNatLinearCombo (M.sccCycleLengths S_m) Z :=
    (kutribMW24_lemma1 hm_nt (fun l hl => (hS_m_bounds l hl).1)
      (fun l hl => (hS_m_bounds l hl).2) hZ_gt).mpr hZ_dvd
  obtain ⟨b'_m, hbm_hw, hbm_hh, hbm_hl, hbm_mem, hbm_vis, hbm_edge⟩ :=
    M.walk_of_add_cycles_in_scc hb_hw h_u_m h_v_m hb_memS hb_vis hZ_comb
  refine ⟨b'_m, List.ne_nil_of_length_pos hbm_hw.length_pos, hbm_hw, hbm_hh, hbm_hl, hbm_mem,
    fun x hx => hbm_vis x (hb_vis x hx), ?_⟩
  rw [hbm_edge, Nat.add_right_comm]
  dsimp only [Z]
  exact Nat.add_sub_of_le hle_Z

-- Helper: replaces a single block `m` by two distinct equal-length walks `b₁ ≠ b₂`.
private theorem two_walks_replace_one {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B) (m : Fin B.length)
    {b₁ b₂ : List Q}
    (hb₁_hw : M.IsWalkList b₁) (hb₂_hw : M.IsWalkList b₂)
    (hb₁_hh : b₁.head? = some (blockHead M.start B[m]))
    (hb₁_hl : b₁.getLast? = some (blockLast M.start B[m]))
    (hb₂_hh : b₂.head? = some (blockHead M.start B[m]))
    (hb₂_hl : b₂.getLast? = some (blockLast M.start B[m]))
    (hb₁_mem : ∀ x ∈ b₁, x ∈ M.sccFinset (blockHead M.start B[m]))
    (hb₂_mem : ∀ x ∈ b₂, x ∈ M.sccFinset (blockHead M.start B[m]))
    (hb₁_edge : edgeLen b₁ = edgeLen B[m])
    (hb₂_edge : edgeLen b₂ = edgeLen B[m])
    (hb_ne : b₁ ≠ b₂) :
    ∃ B₁ B₂ : List (List Q), M.IsBlockChain B₁ ∧ M.IsBlockChain B₂ ∧
      M.blockSignature B₁ = M.blockSignature B ∧
      M.blockSignature B₂ = M.blockSignature B ∧
      edgeLen B₁.flatten = edgeLen B.flatten ∧
      edgeLen B₂.flatten = edgeLen B.flatten ∧
      B₁.flatten ≠ B₂.flatten := by
  classical
  have hb₁_ne : b₁ ≠ [] := List.ne_nil_of_length_pos hb₁_hw.length_pos
  have hb₂_ne : b₂ ≠ [] := List.ne_nil_of_length_pos hb₂_hw.length_pos
  have mk_meta : ∀ b : List Q, b ≠ [] → b.head? = some (blockHead M.start B[m]) →
      b.getLast? = some (blockLast M.start B[m]) →
      (∀ x ∈ b, x ∈ M.sccFinset (blockHead M.start B[m])) →
      blockHead M.start b = blockHead M.start B[m] ∧
      blockLast M.start b = blockLast M.start B[m] ∧
      (∀ x ∈ b, M.sccFinset x = M.sccFinset (blockHead M.start B[m])) := by
    intro b hne hhd hlt hmem
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · have h1 := blockHead_eq_head? M.start hne; rw [hhd] at h1; exact (Option.some.inj h1).symm
    · have h1 := blockLast_eq_getLast? M.start hne; rw [hlt] at h1; exact (Option.some.inj h1).symm
    · exact (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp (hmem x hx)))
  obtain ⟨hb₁_hd, hb₁_lt, hb₁_scc⟩ := mk_meta b₁ hb₁_ne hb₁_hh hb₁_hl hb₁_mem
  obtain ⟨hb₂_hd, hb₂_lt, hb₂_scc⟩ := mk_meta b₂ hb₂_ne hb₂_hh hb₂_hl hb₂_mem
  have ⟨hB₁, hB₁_sig⟩ := hB.replaceBlock m b₁ hb₁_ne hb₁_hw hb₁_hd hb₁_lt hb₁_scc
  have ⟨hB₂, hB₂_sig⟩ := hB.replaceBlock m b₂ hb₂_ne hb₂_hw hb₂_hd hb₂_lt hb₂_scc
  have hflat1 : edgeLen (B.set m.val b₁).flatten = edgeLen B.flatten := by
    have h1 := edgeLen_replaceBlock M B hB m b₁ hB₁
    rw [hb₁_edge] at h1
    exact Nat.add_right_cancel h1
  have hflat2 : edgeLen (B.set m.val b₂).flatten = edgeLen B.flatten := by
    have h1 := edgeLen_replaceBlock M B hB m b₂ hB₂
    rw [hb₂_edge] at h1
    exact Nat.add_right_cancel h1
  have hdiff : (B.set m.val b₁).flatten ≠ (B.set m.val b₂).flatten := by
    intro heq
    have hsc := congrArg M.sccBlocks heq
    rw [IsBlockChain.sccBlocks_flatten hB₁, IsBlockChain.sccBlocks_flatten hB₂] at hsc
    have hget := congrArg (fun xs => xs[m.val]?) hsc
    simp only [List.getElem?_set_self m.isLt, Option.some.injEq] at hget
    exact hb_ne hget
  exact ⟨B.set m.val b₁, B.set m.val b₂, hB₁, hB₂, hB₁_sig, hB₂_sig, hflat1, hflat2, hdiff⟩

-- Helper: replaces block `m` by `b'_m` (shrunk by `D`) and distinct block `j` by `b_j1 ≠ b_j2`
-- (grown by `D`).
private theorem two_walks_replace_two {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B) (m j : Fin B.length) (hmj : m ≠ j) (D : ℕ)
    {b'_m b_j1 b_j2 : List Q}
    (hbm_hw : M.IsWalkList b'_m) (hbj1_hw : M.IsWalkList b_j1) (hbj2_hw : M.IsWalkList b_j2)
    (hbm_hh : b'_m.head? = some (blockHead M.start B[m]))
    (hbm_hl : b'_m.getLast? = some (blockLast M.start B[m]))
    (hbj1_hh : b_j1.head? = some (blockHead M.start B[j]))
    (hbj1_hl : b_j1.getLast? = some (blockLast M.start B[j]))
    (hbj2_hh : b_j2.head? = some (blockHead M.start B[j]))
    (hbj2_hl : b_j2.getLast? = some (blockLast M.start B[j]))
    (hbm_mem : ∀ x ∈ b'_m, x ∈ M.sccFinset (blockHead M.start B[m]))
    (hbj1_mem : ∀ x ∈ b_j1, x ∈ M.sccFinset (blockHead M.start B[j]))
    (hbj2_mem : ∀ x ∈ b_j2, x ∈ M.sccFinset (blockHead M.start B[j]))
    (hbm_edge : edgeLen b'_m + D = edgeLen B[m])
    (hbj1_edge : edgeLen b_j1 = D + edgeLen B[j])
    (hbj2_edge : edgeLen b_j2 = D + edgeLen B[j])
    (hbj12_ne : b_j1 ≠ b_j2) :
    ∃ B₁ B₂ : List (List Q), M.IsBlockChain B₁ ∧ M.IsBlockChain B₂ ∧
      M.blockSignature B₁ = M.blockSignature B ∧
      M.blockSignature B₂ = M.blockSignature B ∧
      edgeLen B₁.flatten = edgeLen B.flatten ∧
      edgeLen B₂.flatten = edgeLen B.flatten ∧
      B₁.flatten ≠ B₂.flatten := by
  classical
  have mk_meta : ∀ (idx : Fin B.length) (b : List Q), b ≠ [] →
      b.head? = some (blockHead M.start B[idx]) →
      b.getLast? = some (blockLast M.start B[idx]) →
      (∀ x ∈ b, x ∈ M.sccFinset (blockHead M.start B[idx])) →
      blockHead M.start b = blockHead M.start B[idx] ∧
      blockLast M.start b = blockLast M.start B[idx] ∧
      (∀ x ∈ b, M.sccFinset x = M.sccFinset (blockHead M.start B[idx])) := by
    intro idx b hne hhd hlt hmem
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · have h1 := blockHead_eq_head? M.start hne; rw [hhd] at h1; exact (Option.some.inj h1).symm
    · have h1 := blockLast_eq_getLast? M.start hne; rw [hlt] at h1; exact (Option.some.inj h1).symm
    · exact (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp (hmem x hx)))
  have hbm_ne : b'_m ≠ [] := List.ne_nil_of_length_pos hbm_hw.length_pos
  have hbj1_ne : b_j1 ≠ [] := List.ne_nil_of_length_pos hbj1_hw.length_pos
  have hbj2_ne : b_j2 ≠ [] := List.ne_nil_of_length_pos hbj2_hw.length_pos
  obtain ⟨hbm_hd, hbm_lt, hbm_scc⟩ := mk_meta m b'_m hbm_ne hbm_hh hbm_hl hbm_mem
  obtain ⟨hbj1_hd, hbj1_lt, hbj1_scc⟩ := mk_meta j b_j1 hbj1_ne hbj1_hh hbj1_hl hbj1_mem
  obtain ⟨hbj2_hd, hbj2_lt, hbj2_scc⟩ := mk_meta j b_j2 hbj2_ne hbj2_hh hbj2_hl hbj2_mem
  let B' := B.set m.val b'_m
  have ⟨hB', hB'_sig⟩ := hB.replaceBlock m b'_m hbm_ne hbm_hw hbm_hd hbm_lt hbm_scc
  have hm_ne_val : m.val ≠ j.val := fun h => hmj (Fin.ext h)
  have hB'len : B'.length = B.length := List.length_set
  let j' : Fin B'.length := ⟨j.val, by rw [hB'len]; exact j.isLt⟩
  have hB'_j : B'[j'] = B[j] := by
    simp only [B', j', Fin.getElem_fin]
    rw [List.getElem_set_of_ne hm_ne_val]
  have hbj1_hd' : blockHead M.start b_j1 = blockHead M.start B'[j'] := by rw [hB'_j]; exact hbj1_hd
  have hbj1_lt' : blockLast M.start b_j1 = blockLast M.start B'[j'] := by rw [hB'_j]; exact hbj1_lt
  have hbj1_scc' : ∀ x ∈ b_j1, M.sccFinset x = M.sccFinset (blockHead M.start B'[j']) := by
    rw [hB'_j]; exact hbj1_scc
  have hbj2_hd' : blockHead M.start b_j2 = blockHead M.start B'[j'] := by rw [hB'_j]; exact hbj2_hd
  have hbj2_lt' : blockLast M.start b_j2 = blockLast M.start B'[j'] := by rw [hB'_j]; exact hbj2_lt
  have hbj2_scc' : ∀ x ∈ b_j2, M.sccFinset x = M.sccFinset (blockHead M.start B'[j']) := by
    rw [hB'_j]; exact hbj2_scc
  have ⟨hB₁, hB₁_sig⟩ := hB'.replaceBlock j' b_j1 hbj1_ne hbj1_hw hbj1_hd' hbj1_lt' hbj1_scc'
  have ⟨hB₂, hB₂_sig⟩ := hB'.replaceBlock j' b_j2 hbj2_ne hbj2_hw hbj2_hd' hbj2_lt' hbj2_scc'
  have hedge_B' : edgeLen B'.flatten + D = edgeLen B.flatten := by
    have h1 := edgeLen_replaceBlock M B hB m b'_m hB'
    have h2 : (edgeLen B'.flatten + D) + edgeLen b'_m = edgeLen B.flatten + edgeLen b'_m := by
      calc
        (edgeLen B'.flatten + D) + edgeLen b'_m
            = edgeLen B'.flatten + (edgeLen b'_m + D) := by ring
        _ = edgeLen B'.flatten + edgeLen B[m] := by rw [hbm_edge]
        _ = edgeLen B.flatten + edgeLen b'_m := h1
    exact Nat.add_right_cancel h2
  have hflat1 : edgeLen (B'.set j'.val b_j1).flatten = edgeLen B.flatten := by
    have h1 := edgeLen_replaceBlock M B' hB' j' b_j1 hB₁
    rw [hB'_j, hbj1_edge, ← Nat.add_assoc, hedge_B'] at h1
    exact Nat.add_right_cancel h1
  have hflat2 : edgeLen (B'.set j'.val b_j2).flatten = edgeLen B.flatten := by
    have h1 := edgeLen_replaceBlock M B' hB' j' b_j2 hB₂
    rw [hB'_j, hbj2_edge, ← Nat.add_assoc, hedge_B'] at h1
    exact Nat.add_right_cancel h1
  have hdiff : (B'.set j'.val b_j1).flatten ≠ (B'.set j'.val b_j2).flatten := by
    intro heq
    have hsc := congrArg M.sccBlocks heq
    rw [IsBlockChain.sccBlocks_flatten hB₁, IsBlockChain.sccBlocks_flatten hB₂] at hsc
    have hget := congrArg (fun xs => xs[j'.val]?) hsc
    have hj'_lt : j'.val < B'.length := j'.isLt
    rw [List.getElem?_set_self hj'_lt, List.getElem?_set_self hj'_lt] at hget
    exact hbj12_ne (Option.some.inj hget)
  exact ⟨B'.set j'.val b_j1, B'.set j'.val b_j2, hB₁, hB₂,
    hB₁_sig.trans hB'_sig, hB₂_sig.trans hB'_sig, hflat1, hflat2, hdiff⟩

-- Branching in any visited SCC on a walk longer than `n^3 + 1` forces `≥ 2` walks of equal
-- length, signature, and endpoints.
private theorem two_walks_of_branching_block {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B)
    (hz : Fintype.card Q ^ 3 + 1 < edgeLen B.flatten)
    (j : Fin B.length)
    (hbr : HasBranchingInSCC M (M.sccFinset (blockHead M.start B[j]))) :
    ∃ B₁ B₂ : List (List Q), M.IsBlockChain B₁ ∧ M.IsBlockChain B₂ ∧
      M.blockSignature B₁ = M.blockSignature B ∧
      M.blockSignature B₂ = M.blockSignature B ∧
      edgeLen B₁.flatten = edgeLen B.flatten ∧
      edgeLen B₂.flatten = edgeLen B.flatten ∧
      B₁.flatten ≠ B₂.flatten := by
  classical
  set n := Fintype.card Q
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  obtain ⟨m, hm_le, hm_nt⟩ := weighted_pigeonhole_block M B hB hz
  set S_m := M.sccFinset (blockHead M.start B[m])
  set S_j := M.sccFinset (blockHead M.start B[j])
  set d_m := M.sccGCD S_m
  have hd_m_bounds := M.sccGCD_bounds hm_nt
  have hm_spec := hB.blocks_valid B[m] (List.getElem_mem m.isLt)
  have hj_spec := hB.blocks_valid B[j] (List.getElem_mem j.isLt)
  have hm_memS : ∀ x ∈ B[m], x ∈ S_m := fun x hx => by
    have := M.self_mem_sccFinset x
    rwa [hm_spec.2.2 x hx] at this
  have hj_memS : ∀ x ∈ B[j], x ∈ S_j := fun x hx => by
    have := M.self_mem_sccFinset x
    rwa [hj_spec.2.2 x hx] at this
  obtain ⟨x₀, hx₀, y₁, y₂, w₁, w₂, hy_ne, hw₁, hw₂, hw₁_hh, hw₁_hl, hw₂_hh, hw₂_hl,
    hw₁_1, hw₂_1, hw₁_mem, hw₂_mem, hw_eq_len, hw_dvd_j, hw_pos, hw_sq, h_card2⟩ :=
    exists_branching_cycle_pair M hbr
  have hSj_ge2 : 2 ≤ S_j.card := by
    have hsub : ({y₁, y₂} : Finset Q) ⊆ S_j := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hw₁_mem _ (List.mem_of_getElem? hw₁_1)
      · exact hw₂_mem _ (List.mem_of_getElem? hw₂_1)
    exact (Finset.card_pair hy_ne) ▸ Finset.card_le_card hsub
  have hu_mS : blockHead M.start B[m] ∈ S_m := M.self_mem_sccFinset _
  have hS_m_pos : 1 ≤ S_m.card := Finset.card_pos.mpr ⟨_, hu_mS⟩
  by_cases hmj : m = j
  · subst hmj
    have hSj_ge2' : 2 ≤ S_m.card := hSj_ge2
    have hw₁_mem' : ∀ x ∈ w₁, x ∈ S_m := hw₁_mem
    have hw₂_mem' : ∀ x ∈ w₂, x ∈ S_m := hw₂_mem
    have hw_dvd_j' : d_m ∣ edgeLen w₁ := hw_dvd_j
    have hw_sq' : edgeLen w₁ * d_m ≤ S_m.card ^ 2 := hw_sq
    have h_card2' : S_m.card = 2 → edgeLen w₁ ≤ 2 := h_card2
    have hx₀' : x₀ ∈ S_m := hx₀
    have hLw_le : edgeLen w₁ ≤ S_m.card ^ 2 :=
      le_trans (Nat.le_mul_of_pos_right _ hd_m_bounds.1) hw_sq'
    have hroom : (S_m.card ^ 2 - 1) + edgeLen w₁ + (S_m.card - 1) * S_m.card < edgeLen B[m] := by
      by_cases hfull : S_m.card = n
      · have hB_len1 : B.length = 1 := by
          obtain ⟨hsum_c, _⟩ := blockChain_scc_card_sum_le M B hB
          have h1 : S_m.card + (B.length - 1) ≤ ∑ i : Fin B.length,
              (M.sccFinset (blockHead M.start B[i])).card := by
            change (M.sccFinset (blockHead M.start B[m])).card + (B.length - 1) ≤ _
            rw [← Finset.add_sum_erase Finset.univ
              (fun i : Fin B.length => (M.sccFinset (blockHead M.start B[i])).card)
              (Finset.mem_univ m)]
            have hrest : B.length - 1 ≤ ∑ i ∈ Finset.univ.erase m,
                (M.sccFinset (blockHead M.start B[i])).card := by
              have hcard_e : B.length - 1 = ∑ _i ∈ Finset.univ.erase m, 1 := by
                simp [Finset.card_erase_of_mem (Finset.mem_univ m)]
              rw [hcard_e]
              exact Finset.sum_le_sum fun i _ => Finset.card_pos.mpr ⟨_, M.self_mem_sccFinset _⟩
            exact Nat.add_le_add_left hrest _
          have := List.length_pos_of_ne_nil hB.nonempty
          omega
        have hm_eq_tot : edgeLen B[m] = edgeLen B.flatten := by
          rcases List.length_eq_one_iff.mp hB_len1 with ⟨b0, hb0⟩
          have hm0 : m.val = 0 := by omega
          have hBm_eq : B[m] = b0 := by simp [Fin.getElem_fin, hb0, hm0]
          rw [hBm_eq, hB.edgeLen_flatten, hb0]
          simp
        have hBm_gt : n ^ 3 + 1 < edgeLen B[m] := hm_eq_tot ▸ hz
        have hSm_card : n = S_m.card := hfull.symm
        by_cases hn2 : n = 2
        · have hLw_2 : edgeLen w₁ ≤ 2 := h_card2' (hfull.trans hn2)
          have h_2 : (S_m.card - 1) * S_m.card = 2 := by rw [← hSm_card, hn2]
          have h_s3 : S_m.card ^ 2 - 1 = 3 := by rw [← hSm_card, hn2]; decide
          rw [h_2, h_s3]
          rw [hn2] at hBm_gt
          omega
        · have hn3 : 3 ≤ n := by omega
          have hLw' : edgeLen w₁ ≤ n ^ 2 := by rw [hSm_card]; exact hLw_le
          have hfr' : (S_m.card - 1) * S_m.card = (n - 1) * n := by rw [← hSm_card]
          have hsq' : S_m.card ^ 2 - 1 = n ^ 2 - 1 := by rw [← hSm_card]
          have halg := two_walks_branching_alg_full hn3
          have h_lt : (S_m.card ^ 2 - 1) + edgeLen w₁ + (S_m.card - 1) * S_m.card < n ^ 3 + 1 := by
            rw [hfr', hsq']
            exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hLw' _) _) halg
          exact lt_trans h_lt hBm_gt
      · have hSm_lt : S_m.card < n := by
          have := Finset.card_le_univ S_m
          omega
        have halg := two_walks_branching_alg_m_eq_j hSj_ge2' hSm_lt
        have h1 : (S_m.card ^ 2 - 1) + edgeLen w₁ + (S_m.card - 1) * S_m.card ≤
            (S_m.card ^ 2 - 1) + S_m.card ^ 2 + (S_m.card - 1) * S_m.card :=
          Nat.add_le_add_right (Nat.add_le_add_left hLw_le _) _
        have h2 : S_m.card * (n ^ 2 - 1) + 1 ≤ edgeLen B[m] := hm_le
        exact lt_of_lt_of_le (lt_of_le_of_lt h1 halg) h2
    obtain ⟨W_ext, _, hW_hw, hW_hh, hW_hl, hW_mem, hW_vis, hW_edge⟩ :=
      extend_block_with_sub_gcd M B hB m hm_nt (edgeLen w₁) hw_dvd_j' hroom
    obtain ⟨b₁, b₂, _, hb₁_hw, hb₂_hw, hb₁_hh, hb₁_hl, hb₂_hh, hb₂_hl, hb₁_mem, hb₂_mem,
      hb₁_edge, hb₂_edge, _, _, _, _, hb_ne⟩ :=
      splice_pair_diff_at M hW_hw hW_hh hW_hl hW_mem (hW_vis x₀ hx₀')
        hw₁ hw₁_hh hw₁_hl hw₁_1 hw₁_mem'
        hw₂ hw₂_hh hw₂_hl hw₂_1 hw₂_mem' hw_pos hy_ne hw_eq_len
    exact two_walks_replace_one M B hB m hb₁_hw hb₂_hw hb₁_hh hb₁_hl hb₂_hh hb₂_hl
      hb₁_mem hb₂_mem (hb₁_edge.trans hW_edge) (hb₂_edge.trans hW_edge) hb_ne
  · -- Case `m ≠ j`: `S_m` and `S_j` are disjoint (`S_m.card + S_j.card ≤ n`).
    have hSj_disj : Disjoint S_m S_j := by
      rw [Finset.disjoint_left]
      intro x hxm hxj
      have hs1 : M.sccFinset x = S_m :=
        (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp hxm))
      have hs2 : M.sccFinset x = S_j :=
        (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp hxj))
      have hget_nd := List.nodup_iff_injective_getElem.mp hB.sccs_nodup
      have hij' : (⟨m.val, by simp [m.isLt]⟩ : Fin (B.map _).length) =
          ⟨j.val, by simp [j.isLt]⟩ := hget_nd (by simpa [S_m, S_j] using hs1.symm.trans hs2)
      exact hmj (Fin.ext (Fin.mk.inj hij'))
    have hSm_Sj_le : S_m.card + S_j.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hSj_disj]
      exact Finset.card_le_univ _
    have hj_nt : (M.sccCycleLengths S_j).Nonempty :=
      M.nonempty_sccCycleLengths_of_two_le_card hSj_ge2
    have hdj_bounds := M.sccGCD_bounds hj_nt
    have hLw_le : edgeLen w₁ ≤ S_j.card ^ 2 :=
      le_trans (Nat.le_mul_of_pos_right _ hdj_bounds.1) hw_sq
    set u_j := blockHead M.start B[j]
    set v_j := blockLast M.start B[j]
    have hu_jS : u_j ∈ S_j := M.self_mem_sccFinset u_j
    have hj_same : M.SameSCC u_j x₀ := (M.mem_sccFinset u_j x₀).mp hx₀
    obtain ⟨p_ux, hp_ux_hw, hp_ux_hh, hp_ux_hl, hp_ux_nd, _⟩ :=
      M.exists_nodup_walk_of_reach hj_same.1
    obtain ⟨p_xu, hp_xu_hw, hp_xu_hh, hp_xu_hl, hp_xu_nd, _⟩ :=
      M.exists_nodup_walk_of_reach hj_same.2
    have hp_ux_mem : ∀ x ∈ p_ux, x ∈ S_j :=
      M.mem_scc_of_walk_endpoints hp_ux_hw hp_ux_hh hp_ux_hl hu_jS hx₀
    have hp_xu_mem : ∀ x ∈ p_xu, x ∈ S_j :=
      M.mem_scc_of_walk_endpoints hp_xu_hw hp_xu_hh hp_xu_hl hx₀ hu_jS
    have hp_ux_edge : edgeLen p_ux ≤ S_j.card - 1 := by
      have hlen : p_ux.length ≤ S_j.card := by
        rw [← List.toFinset_card_of_nodup hp_ux_nd]
        exact Finset.card_le_card fun x hx => hp_ux_mem x (List.mem_toFinset.mp hx)
      unfold edgeLen; omega
    have hp_xu_edge : edgeLen p_xu ≤ S_j.card - 1 := by
      have hlen : p_xu.length ≤ S_j.card := by
        rw [← List.toFinset_card_of_nodup hp_xu_nd]
        exact Finset.card_le_card fun x hx => hp_xu_mem x (List.mem_toFinset.mp hx)
      unfold edgeLen; omega
    let w_loop := joinWalk p_ux p_xu
    obtain ⟨hwl_hw, hwl_hh, hwl_hl, hwl_edge, hwl_sub⟩ :=
      joinWalk_spec hp_ux_hw hp_xu_hw (hp_ux_hl.trans hp_xu_hh.symm)
    have hwl_hh' : w_loop.head? = some u_j := hwl_hh.trans hp_ux_hh
    have hwl_hl' : w_loop.getLast? = some u_j := hwl_hl.trans hp_xu_hl
    have hwl_mem : ∀ x ∈ w_loop, x ∈ S_j := fun x hx => by
      rcases hwl_sub x hx with hx | hx
      · exact hp_ux_mem x hx
      · exact hp_xu_mem x hx
    have hx₀_loop : x₀ ∈ w_loop := by
      have hp_xu_ne : p_xu ≠ [] := List.ne_nil_of_length_pos hp_xu_hw.length_pos
      have hx_in : x₀ ∈ p_xu := by
        rw [List.head?_eq_some_head hp_xu_ne] at hp_xu_hh
        exact (Option.some.inj hp_xu_hh) ▸ List.head_mem hp_xu_ne
      exact List.mem_append_right _ hx_in
    obtain ⟨wl₁, wl₂, idx, hwl₁_hw, hwl₂_hw, hwl₁_hh, hwl₁_hl, hwl₂_hh, hwl₂_hl,
      hwl₁_mem, hwl₂_mem, hwl₁_edge, hwl₂_edge, hwl₁_lt, hwl₂_lt, hwl₁_k, hwl₂_k, _⟩ :=
      splice_pair_diff_at M hwl_hw hwl_hh' hwl_hl' hwl_mem hx₀_loop
        hw₁ hw₁_hh hw₁_hl hw₁_1 hw₁_mem
        hw₂ hw₂_hh hw₂_hl hw₂_1 hw₂_mem hw_pos hy_ne hw_eq_len
    set L := edgeLen w_loop + edgeLen w₁
    have hL_le : L ≤ S_j.card ^ 2 + 2 * S_j.card - 2 := by
      have hL_eq : L = edgeLen p_ux + edgeLen p_xu + edgeLen w₁ := hwl_edge ▸ rfl
      omega
    have ⟨ext₁, ext₂, hext₁_hw, hext₂_hw, hext₁_hh, hext₁_hl, hext₂_hh, hext₂_hl,
        hext₁_mem, hext₂_mem, hext₁_edge', hext₂_edge', hext₁_lt, hext₂_lt, hext₁_idx, hext₂_idx⟩ :
        ∃ ext₁ ext₂ : List Q, M.IsWalkList ext₁ ∧ M.IsWalkList ext₂ ∧
          ext₁.head? = some u_j ∧ ext₁.getLast? = some u_j ∧
          ext₂.head? = some u_j ∧ ext₂.getLast? = some u_j ∧
          (∀ x ∈ ext₁, x ∈ S_j) ∧ (∀ x ∈ ext₂, x ∈ S_j) ∧
          edgeLen ext₁ = d_m * L ∧ edgeLen ext₂ = d_m * L ∧
          idx + 1 < ext₁.length ∧ idx + 1 < ext₂.length ∧
          ext₁[idx]? = some y₁ ∧ ext₂[idx]? = some y₂ := by
      by_cases hd1 : d_m = 1
      · refine ⟨wl₁, wl₂, hwl₁_hw, hwl₂_hw, hwl₁_hh, hwl₁_hl, hwl₂_hh, hwl₂_hl,
          hwl₁_mem, hwl₂_mem, ?_, ?_, hwl₁_lt, hwl₂_lt, hwl₁_k, hwl₂_k⟩
        · rw [hd1, Nat.one_mul, hwl₁_edge]
        · rw [hd1, Nat.one_mul, hwl₂_edge]
      · have hdm_ge2 : 2 ≤ d_m := by have := hd_m_bounds.1; omega
        have hlen_wl1 : 2 ≤ wl₁.length := by omega
        have hwl1_1 : wl₁[1]? = some (wl₁[1]'(by omega)) := List.getElem?_eq_getElem (by omega)
        let rep_tail := repeatClosedWalk wl₁ (d_m - 1)
        obtain ⟨hrep_hw, hrep_hh, hrep_hl, _, hrep_mem, hrep_edge⟩ :=
          repeatClosedWalk_spec M hwl₁_hw hlen_wl1 hwl₁_hh hwl₁_hl hwl1_1 hwl₁_mem (d_m - 1) (by omega)
        let e₁ := joinWalk wl₁ rep_tail
        let e₂ := joinWalk wl₂ rep_tail
        obtain ⟨he₁_hw, he₁_hh, he₁_hl, he₁_edge, he₁_sub⟩ :=
          joinWalk_spec hwl₁_hw hrep_hw (hwl₁_hl.trans hrep_hh.symm)
        obtain ⟨he₂_hw, he₂_hh, he₂_hl, he₂_edge, he₂_sub⟩ :=
          joinWalk_spec hwl₂_hw hrep_hw (hwl₂_hl.trans hrep_hh.symm)
        have he₁_e : edgeLen e₁ = d_m * L := by
          rw [he₁_edge, hrep_edge, hwl₁_edge]
          calc
            L + (d_m - 1) * L = (1 + (d_m - 1)) * L := by ring
            _ = d_m * L := by rw [Nat.add_sub_of_le hd_m_bounds.1]
        have he₂_e : edgeLen e₂ = d_m * L := by
          rw [he₂_edge, hrep_edge, hwl₂_edge, hwl₁_edge]
          calc
            L + (d_m - 1) * L = (1 + (d_m - 1)) * L := by ring
            _ = d_m * L := by rw [Nat.add_sub_of_le hd_m_bounds.1]
        have he₁_lt : idx + 1 < e₁.length := by
          have hlen1 : e₁.length = wl₁.length - 1 + rep_tail.length := by
            change (wl₁.dropLast ++ rep_tail).length = _
            rw [List.length_append, List.length_dropLast]
          have hrep_pos : 1 ≤ rep_tail.length := hrep_hw.length_pos
          calc
            idx + 1 < wl₁.length := hwl₁_lt
            _ = wl₁.length - 1 + 1 := (Nat.sub_add_cancel hwl₁_hw.length_pos).symm
            _ ≤ wl₁.length - 1 + rep_tail.length := Nat.add_le_add_left hrep_pos _
            _ = e₁.length := hlen1.symm
        have he₂_lt : idx + 1 < e₂.length := by
          have hlen2 : e₂.length = wl₂.length - 1 + rep_tail.length := by
            change (wl₂.dropLast ++ rep_tail).length = _
            rw [List.length_append, List.length_dropLast]
          have hrep_pos : 1 ≤ rep_tail.length := hrep_hw.length_pos
          calc
            idx + 1 < wl₂.length := hwl₂_lt
            _ = wl₂.length - 1 + 1 := (Nat.sub_add_cancel hwl₂_hw.length_pos).symm
            _ ≤ wl₂.length - 1 + rep_tail.length := Nat.add_le_add_left hrep_pos _
            _ = e₂.length := hlen2.symm
        refine ⟨e₁, e₂, he₁_hw, he₂_hw, he₁_hh.trans hwl₁_hh, he₁_hl.trans hrep_hl,
          he₂_hh.trans hwl₂_hh, he₂_hl.trans hrep_hl, ?_, ?_, he₁_e, he₂_e,
          he₁_lt, he₂_lt, (joinWalk_getElem?_of_lt_pred hwl₁_lt).trans hwl₁_k,
          (joinWalk_getElem?_of_lt_pred hwl₂_lt).trans hwl₂_k⟩
        · intro x hx; rcases he₁_sub x hx with hx | hx; exact hwl₁_mem x hx; exact hrep_mem x hx
        · intro x hx; rcases he₂_sub x hx with hx | hx; exact hwl₂_mem x hx; exact hrep_mem x hx
    let b_j1 := joinWalk ext₁ B[j]
    let b_j2 := joinWalk ext₂ B[j]
    have hBj_hh : B[j].head? = some u_j := blockHead_eq_head? M.start hj_spec.1
    have hBj_hl : B[j].getLast? = some v_j := blockLast_eq_getLast? M.start hj_spec.1
    obtain ⟨hbj1_hw, hbj1_hh, hbj1_hl, hbj1_edge, hbj1_sub⟩ :=
      joinWalk_spec hext₁_hw hj_spec.2.1 (hext₁_hl.trans hBj_hh.symm)
    obtain ⟨hbj2_hw, hbj2_hh, hbj2_hl, hbj2_edge, hbj2_sub⟩ :=
      joinWalk_spec hext₂_hw hj_spec.2.1 (hext₂_hl.trans hBj_hh.symm)
    have hbj1_mem : ∀ x ∈ b_j1, x ∈ S_j := fun x hx => by
      rcases hbj1_sub x hx with hx | hx
      · exact hext₁_mem x hx
      · exact hj_memS x hx
    have hbj2_mem : ∀ x ∈ b_j2, x ∈ S_j := fun x hx => by
      rcases hbj2_sub x hx with hx | hx
      · exact hext₂_mem x hx
      · exact hj_memS x hx
    have hbj12_ne : b_j1 ≠ b_j2 := by
      intro heq
      have h1 : b_j1[idx]? = some y₁ := (joinWalk_getElem?_of_lt_pred hext₁_lt).trans hext₁_idx
      have h2 : b_j2[idx]? = some y₂ := (joinWalk_getElem?_of_lt_pred hext₂_lt).trans hext₂_idx
      rw [heq, h2] at h1
      exact hy_ne (Option.some.inj h1).symm
    have hroom : (S_m.card ^ 2 - 1) + d_m * L + (S_m.card - 1) * S_m.card < edgeLen B[m] := by
      have hdmL : d_m * L ≤ S_m.card * (S_j.card ^ 2 + 2 * S_j.card - 2) :=
        Nat.mul_le_mul hd_m_bounds.2 hL_le
      have halg := two_walks_branching_alg_m_ne_j hS_m_pos hSj_ge2 hSm_Sj_le
      have h1 : (S_m.card ^ 2 - 1) + d_m * L + (S_m.card - 1) * S_m.card ≤
          (S_m.card ^ 2 - 1) + S_m.card * (S_j.card ^ 2 + 2 * S_j.card - 2) +
            (S_m.card - 1) * S_m.card :=
        Nat.add_le_add_right (Nat.add_le_add_left hdmL _) _
      have h2 : S_m.card * (n ^ 2 - 1) + 1 ≤ edgeLen B[m] := hm_le
      exact lt_of_lt_of_le (lt_of_le_of_lt h1 halg) h2
    obtain ⟨b'_m, _, hbm_hw, hbm_hh, hbm_hl, hbm_mem, _, hbm_edge⟩ :=
      extend_block_with_sub_gcd M B hB m hm_nt (d_m * L) (dvd_mul_right d_m L) hroom
    exact two_walks_replace_two M B hB m j hmj (d_m * L) hbm_hw hbj1_hw hbj2_hw
      hbm_hh hbm_hl (hbj1_hh.trans hext₁_hh) (hbj1_hl.trans hBj_hl)
      (hbj2_hh.trans hext₂_hh) (hbj2_hl.trans hBj_hl)
      hbm_mem hbj1_mem hbj2_mem hbm_edge
      (hbj1_edge.trans (by rw [hext₁_edge'])) (hbj2_edge.trans (by rw [hext₂_edge'])) hbj12_ne

-- Helper: pure-`ℕ` arithmetic slack for distinct non-trivial SCCs `S_m ≠ S_j`.
private theorem two_walks_two_nontriv_alg {a b n : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n) :
    (a ^ 2 - 1) + a * (3 * b - 2) + (a - 1) * a < a * (n ^ 2 - 1) + 1 := by
  have h1 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha
  have h2 : 2 ≤ 3 * b := by omega
  set t := 3 * b - 2
  have ht : t + 2 = 3 * b := Nat.sub_add_cancel h2
  have hsq : (a + b) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hab 2
  have h2a : 2 * a ≤ a ^ 2 + 2 := by
    rcases eq_or_lt_of_le ha with rfl | ha2
    · simp
    · have : 2 * a ≤ a * a := Nat.mul_le_mul_right a (by omega)
      nlinarith
  have h2b : 2 * b ≤ 2 * a * b := by
    have : 2 * b ≤ (2 * a) * b := Nat.mul_le_mul_right b (by omega)
    simpa [Nat.mul_assoc] using this
  have hbb : b ≤ b ^ 2 := by
    calc
      b = 1 * b := (Nat.one_mul b).symm
      _ ≤ b * b := Nat.mul_le_mul_right b hb
      _ = b ^ 2 := by ring
  have h_mid : t + 2 * a ≤ n ^ 2 := by
    have hexp : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
    omega
  have h_mul : a * t + 2 * a ^ 2 ≤ a * n ^ 2 := by
    calc
      a * t + 2 * a ^ 2 = a * (t + 2 * a) := by ring
      _ ≤ a * n ^ 2 := Nat.mul_le_mul_left a h_mid
  have h_am1 : (a - 1) * a + a = a ^ 2 := by
    calc
      (a - 1) * a + a = ((a - 1) + 1) * a := by ring
      _ = a * a := by rw [Nat.sub_add_cancel ha]
      _ = a ^ 2 := by ring
  have h_n1 : a * (n ^ 2 - 1) + a = a * n ^ 2 := by
    have h3 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
    calc
      a * (n ^ 2 - 1) + a = a * ((n ^ 2 - 1) + 1) := by ring
      _ = a * n ^ 2 := by rw [Nat.sub_add_cancel h3]
  have ha1 : (a ^ 2 - 1) + 1 = a ^ 2 := Nat.sub_add_cancel h1
  omega

-- Helper: shrinks block `m` by `D` and grows distinct block `j` by `D` (`1 ≤ D`).
private theorem two_walks_shrink_grow {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B) (m j : Fin B.length) (hmj : m ≠ j) (D : ℕ)
    {b'_m b'_j : List Q}
    (hbm_hw : M.IsWalkList b'_m) (hbj_hw : M.IsWalkList b'_j)
    (hbm_hh : b'_m.head? = some (blockHead M.start B[m]))
    (hbm_hl : b'_m.getLast? = some (blockLast M.start B[m]))
    (hbj_hh : b'_j.head? = some (blockHead M.start B[j]))
    (hbj_hl : b'_j.getLast? = some (blockLast M.start B[j]))
    (hbm_mem : ∀ x ∈ b'_m, x ∈ M.sccFinset (blockHead M.start B[m]))
    (hbj_mem : ∀ x ∈ b'_j, x ∈ M.sccFinset (blockHead M.start B[j]))
    (hbm_edge : edgeLen b'_m + D = edgeLen B[m])
    (hbj_edge : edgeLen b'_j = D + edgeLen B[j])
    (hbj_gt : edgeLen B[j] < edgeLen b'_j) :
    ∃ B₁ B₂ : List (List Q), M.IsBlockChain B₁ ∧ M.IsBlockChain B₂ ∧
      M.blockSignature B₁ = M.blockSignature B ∧
      M.blockSignature B₂ = M.blockSignature B ∧
      edgeLen B₁.flatten = edgeLen B.flatten ∧
      edgeLen B₂.flatten = edgeLen B.flatten ∧
      B₁.flatten ≠ B₂.flatten := by
  classical
  have mk_meta : ∀ (idx : Fin B.length) (b : List Q), b ≠ [] →
      b.head? = some (blockHead M.start B[idx]) →
      b.getLast? = some (blockLast M.start B[idx]) →
      (∀ x ∈ b, x ∈ M.sccFinset (blockHead M.start B[idx])) →
      blockHead M.start b = blockHead M.start B[idx] ∧
      blockLast M.start b = blockLast M.start B[idx] ∧
      (∀ x ∈ b, M.sccFinset x = M.sccFinset (blockHead M.start B[idx])) := by
    intro idx b hne hhd hlt hmem
    refine ⟨?_, ?_, fun x hx => ?_⟩
    · have h1 := blockHead_eq_head? M.start hne; rw [hhd] at h1; exact (Option.some.inj h1).symm
    · have h1 := blockLast_eq_getLast? M.start hne; rw [hlt] at h1; exact (Option.some.inj h1).symm
    · exact (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp (hmem x hx)))
  have hbm_ne : b'_m ≠ [] := List.ne_nil_of_length_pos hbm_hw.length_pos
  have hbj_ne : b'_j ≠ [] := List.ne_nil_of_length_pos hbj_hw.length_pos
  obtain ⟨hbm_hd, hbm_lt, hbm_scc⟩ := mk_meta m b'_m hbm_ne hbm_hh hbm_hl hbm_mem
  obtain ⟨hbj_hd, hbj_lt, hbj_scc⟩ := mk_meta j b'_j hbj_ne hbj_hh hbj_hl hbj_mem
  let B' := B.set m.val b'_m
  have ⟨hB', hB'_sig⟩ := hB.replaceBlock m b'_m hbm_ne hbm_hw hbm_hd hbm_lt hbm_scc
  have hm_ne_val : m.val ≠ j.val := fun h => hmj (Fin.ext h)
  have hB'len : B'.length = B.length := List.length_set
  let j' : Fin B'.length := ⟨j.val, by rw [hB'len]; exact j.isLt⟩
  have hB'_j : B'[j'] = B[j] := by
    simp only [B', j', Fin.getElem_fin]
    rw [List.getElem_set_of_ne hm_ne_val]
  have hbj_hd' : blockHead M.start b'_j = blockHead M.start B'[j'] := by rw [hB'_j]; exact hbj_hd
  have hbj_lt' : blockLast M.start b'_j = blockLast M.start B'[j'] := by rw [hB'_j]; exact hbj_lt
  have hbj_scc' : ∀ x ∈ b'_j, M.sccFinset x = M.sccFinset (blockHead M.start B'[j']) := by
    rw [hB'_j]; exact hbj_scc
  have ⟨hB₂, hB₂_sig⟩ := hB'.replaceBlock j' b'_j hbj_ne hbj_hw hbj_hd' hbj_lt' hbj_scc'
  have hedge_B' : edgeLen B'.flatten + D = edgeLen B.flatten := by
    have h1 := edgeLen_replaceBlock M B hB m b'_m hB'
    have h2 : (edgeLen B'.flatten + D) + edgeLen b'_m = edgeLen B.flatten + edgeLen b'_m := by
      calc
        (edgeLen B'.flatten + D) + edgeLen b'_m
            = edgeLen B'.flatten + (edgeLen b'_m + D) := by ring
        _ = edgeLen B'.flatten + edgeLen B[m] := by rw [hbm_edge]
        _ = edgeLen B.flatten + edgeLen b'_m := h1
    exact Nat.add_right_cancel h2
  have hflat2 : edgeLen (B'.set j'.val b'_j).flatten = edgeLen B.flatten := by
    have h1 := edgeLen_replaceBlock M B' hB' j' b'_j hB₂
    rw [hB'_j, hbj_edge, ← Nat.add_assoc, hedge_B'] at h1
    exact Nat.add_right_cancel h1
  have hdiff : B.flatten ≠ (B'.set j'.val b'_j).flatten := by
    intro heq
    have hsc := congrArg M.sccBlocks heq
    rw [IsBlockChain.sccBlocks_flatten hB, IsBlockChain.sccBlocks_flatten hB₂] at hsc
    have hget := congrArg (fun xs => xs[j'.val]?) hsc
    have hj'_lt : j'.val < B'.length := j'.isLt
    rw [List.getElem?_eq_getElem j.isLt, List.getElem?_set_self hj'_lt] at hget
    have hlen_eq : edgeLen B[j] = edgeLen b'_j := congrArg edgeLen (Option.some.inj hget)
    omega
  exact ⟨B, B'.set j'.val b'_j, hB, hB₂, rfl, hB₂_sig.trans hB'_sig, rfl, hflat2, hdiff⟩

-- Two distinct non-trivial SCCs on a walk longer than `n^3 + 1` force `≥ 2` walks of equal
-- length and signature.
private theorem two_walks_of_two_nontrivial {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B)
    (hz : Fintype.card Q ^ 3 + 1 < edgeLen B.flatten)
    (i₁ i₂ : Fin B.length) (hne : i₁ ≠ i₂)
    (hnt₁ : (M.sccCycleLengths (M.sccFinset (blockHead M.start B[i₁]))).Nonempty)
    (hnt₂ : (M.sccCycleLengths (M.sccFinset (blockHead M.start B[i₂]))).Nonempty) :
    ∃ B₁ B₂ : List (List Q), M.IsBlockChain B₁ ∧ M.IsBlockChain B₂ ∧
      M.blockSignature B₁ = M.blockSignature B ∧
      M.blockSignature B₂ = M.blockSignature B ∧
      edgeLen B₁.flatten = edgeLen B.flatten ∧
      edgeLen B₂.flatten = edgeLen B.flatten ∧
      B₁.flatten ≠ B₂.flatten := by
  classical
  set n := Fintype.card Q
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  obtain ⟨m, hm_le, hm_nt⟩ := weighted_pigeonhole_block M B hB hz
  have ⟨j, hmj, hj_nt⟩ : ∃ j : Fin B.length, m ≠ j ∧
      (M.sccCycleLengths (M.sccFinset (blockHead M.start B[j]))).Nonempty := by
    by_cases hm1 : m = i₁
    · exact ⟨i₂, fun heq => hne (hm1.symm.trans heq), hnt₂⟩
    · exact ⟨i₁, hm1, hnt₁⟩
  set S_m := M.sccFinset (blockHead M.start B[m])
  set S_j := M.sccFinset (blockHead M.start B[j])
  set d_m := M.sccGCD S_m
  have hd_m_bounds := M.sccGCD_bounds hm_nt
  have hm_spec := hB.blocks_valid B[m] (List.getElem_mem m.isLt)
  have hj_spec := hB.blocks_valid B[j] (List.getElem_mem j.isLt)
  have hm_memS : ∀ x ∈ B[m], x ∈ S_m := fun x hx => by
    have := M.self_mem_sccFinset x
    rwa [hm_spec.2.2 x hx] at this
  have hj_memS : ∀ x ∈ B[j], x ∈ S_j := fun x hx => by
    have := M.self_mem_sccFinset x
    rwa [hj_spec.2.2 x hx] at this
  have hSj_disj : Disjoint S_m S_j := by
    rw [Finset.disjoint_left]
    intro x hxm hxj
    have hs1 : M.sccFinset x = S_m :=
      (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp hxm))
    have hs2 : M.sccFinset x = S_j :=
      (M.sccFinset_eq_iff x _).mpr (M.sameSCC_symm ((M.mem_sccFinset _ x).mp hxj))
    have hget_nd := List.nodup_iff_injective_getElem.mp hB.sccs_nodup
    have hij' : (⟨m.val, by simp [m.isLt]⟩ : Fin (B.map _).length) =
        ⟨j.val, by simp [j.isLt]⟩ := hget_nd (by simpa [S_m, S_j] using hs1.symm.trans hs2)
    exact hmj (Fin.ext (Fin.mk.inj hij'))
  have hSm_Sj_le : S_m.card + S_j.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hSj_disj]
    exact Finset.card_le_univ _
  obtain ⟨l_c, hl_c⟩ := hj_nt
  obtain ⟨c, hc, _⟩ := (M.mem_sccCycleLengths S_j l_c).mp hl_c
  have hc_bounds := IsSimpleCycle.edgeLen_bounds hc
  have hc_ne : c ≠ [] := List.ne_nil_of_length_pos hc.1.1.length_pos
  set x₀ := c.head hc_ne
  have hx₀ : x₀ ∈ S_j := hc.2 x₀ (List.head_mem hc_ne)
  have hc_hh : c.head? = some x₀ := List.head?_eq_some_head hc_ne
  have hc_hl : c.getLast? = some x₀ := hc.1.2.2.1.symm.trans hc_hh
  set u_j := blockHead M.start B[j]
  set v_j := blockLast M.start B[j]
  have hu_jS : u_j ∈ S_j := M.self_mem_sccFinset u_j
  have hS_j_pos : 1 ≤ S_j.card := Finset.card_pos.mpr ⟨u_j, hu_jS⟩
  have hj_same : M.SameSCC u_j x₀ := (M.mem_sccFinset u_j x₀).mp hx₀
  obtain ⟨p_ux, hp_ux_hw, hp_ux_hh, hp_ux_hl, hp_ux_nd, _⟩ :=
    M.exists_nodup_walk_of_reach hj_same.1
  obtain ⟨p_xu, hp_xu_hw, hp_xu_hh, hp_xu_hl, hp_xu_nd, _⟩ :=
    M.exists_nodup_walk_of_reach hj_same.2
  have hp_ux_mem : ∀ x ∈ p_ux, x ∈ S_j :=
    M.mem_scc_of_walk_endpoints hp_ux_hw hp_ux_hh hp_ux_hl hu_jS hx₀
  have hp_xu_mem : ∀ x ∈ p_xu, x ∈ S_j :=
    M.mem_scc_of_walk_endpoints hp_xu_hw hp_xu_hh hp_xu_hl hx₀ hu_jS
  have hp_ux_edge : edgeLen p_ux ≤ S_j.card - 1 := by
    have hlen : p_ux.length ≤ S_j.card := by
      rw [← List.toFinset_card_of_nodup hp_ux_nd]
      exact Finset.card_le_card fun x hx => hp_ux_mem x (List.mem_toFinset.mp hx)
    unfold edgeLen; omega
  have hp_xu_edge : edgeLen p_xu ≤ S_j.card - 1 := by
    have hlen : p_xu.length ≤ S_j.card := by
      rw [← List.toFinset_card_of_nodup hp_xu_nd]
      exact Finset.card_le_card fun x hx => hp_xu_mem x (List.mem_toFinset.mp hx)
    unfold edgeLen; omega
  let mid := joinWalk c p_xu
  obtain ⟨hmid_hw, hmid_hh, hmid_hl, hmid_edge, hmid_sub⟩ :=
    joinWalk_spec hc.1.1 hp_xu_hw (hc_hl.trans hp_xu_hh.symm)
  let w_loop := joinWalk p_ux mid
  obtain ⟨hwl_hw, hwl_hh, hwl_hl, hwl_edge, hwl_sub⟩ :=
    joinWalk_spec hp_ux_hw hmid_hw (hp_ux_hl.trans (hmid_hh.trans hc_hh).symm)
  have hwl_hh' : w_loop.head? = some u_j := hwl_hh.trans hp_ux_hh
  have hwl_hl' : w_loop.getLast? = some u_j := hwl_hl.trans (hmid_hl.trans hp_xu_hl)
  have hwl_mem : ∀ x ∈ w_loop, x ∈ S_j := fun x hx => by
    rcases hwl_sub x hx with hx | hx
    · exact hp_ux_mem x hx
    · rcases hmid_sub x hx with hx | hx
      · exact hc.2 x hx
      · exact hp_xu_mem x hx
  have hL_pos : 1 ≤ edgeLen w_loop := by
    rw [hwl_edge, hmid_edge]
    have := hc_bounds.1
    omega
  have hL_le : edgeLen w_loop ≤ 3 * S_j.card - 2 := by
    rw [hwl_edge, hmid_edge]
    have := hc_bounds.2.1
    omega
  have hwl_len2 : 2 ≤ w_loop.length := by
    have : edgeLen w_loop = w_loop.length - 1 := rfl
    omega
  have hwl_1 : w_loop[1]? = some (w_loop[1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  let rep := repeatClosedWalk w_loop d_m
  obtain ⟨hrep_hw, hrep_hh, hrep_hl, _, hrep_mem, hrep_edge⟩ :=
    repeatClosedWalk_spec M hwl_hw hwl_len2 hwl_hh' hwl_hl' hwl_1 hwl_mem d_m hd_m_bounds.1
  let b'_j := joinWalk rep B[j]
  have hBj_hh : B[j].head? = some u_j := blockHead_eq_head? M.start hj_spec.1
  have hBj_hl : B[j].getLast? = some v_j := blockLast_eq_getLast? M.start hj_spec.1
  obtain ⟨hbj_hw, hbj_hh, hbj_hl, hbj_edge, hbj_sub⟩ :=
    joinWalk_spec hrep_hw hj_spec.2.1 (hrep_hl.trans hBj_hh.symm)
  have hbj_mem : ∀ x ∈ b'_j, x ∈ S_j := fun x hx => by
    rcases hbj_sub x hx with hx | hx
    · exact hrep_mem x hx
    · exact hj_memS x hx
  have hbj_hh' : b'_j.head? = some u_j := hbj_hh.trans hrep_hh
  have hbj_hl' : b'_j.getLast? = some v_j := hbj_hl.trans hBj_hl
  have hbj_gt : edgeLen B[j] < edgeLen b'_j := by
    rw [hbj_edge, hrep_edge]
    exact Nat.lt_add_of_pos_left (Nat.mul_pos hd_m_bounds.1 hL_pos)
  have hS_m_pos : 1 ≤ S_m.card := Finset.card_pos.mpr ⟨_, M.self_mem_sccFinset _⟩
  have hroom : (S_m.card ^ 2 - 1) + d_m * edgeLen w_loop + (S_m.card - 1) * S_m.card < edgeLen B[m] := by
    have hdmL : d_m * edgeLen w_loop ≤ S_m.card * (3 * S_j.card - 2) :=
      Nat.mul_le_mul hd_m_bounds.2 hL_le
    have halg := two_walks_two_nontriv_alg hS_m_pos hS_j_pos hSm_Sj_le
    have h1 : (S_m.card ^ 2 - 1) + d_m * edgeLen w_loop + (S_m.card - 1) * S_m.card ≤
        (S_m.card ^ 2 - 1) + S_m.card * (3 * S_j.card - 2) + (S_m.card - 1) * S_m.card :=
      Nat.add_le_add_right (Nat.add_le_add_left hdmL _) _
    have h2 : S_m.card * (n ^ 2 - 1) + 1 ≤ edgeLen B[m] := hm_le
    exact lt_of_lt_of_le (lt_of_le_of_lt h1 halg) h2
  obtain ⟨b'_m, _, hbm_hw, hbm_hh, hbm_hl, hbm_mem, _, hbm_edge⟩ :=
    extend_block_with_sub_gcd M B hB m hm_nt (d_m * edgeLen w_loop)
      (dvd_mul_right d_m (edgeLen w_loop)) hroom
  exact two_walks_shrink_grow M B hB m j hmj (d_m * edgeLen w_loop) hbm_hw hbj_hw
    hbm_hh hbm_hl hbj_hh' hbj_hl' hbm_mem hbj_mem hbm_edge (by rw [hbj_edge, hrep_edge]) hbj_gt

-- When at most one SCC of a block chain is non-trivial and every non-trivial SCC has no
-- branching, two block chains of equal signature and total edge length are identical.
private theorem walk_unique_of_single_det_scc {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B₁ B₂ : List (List Q)) (hB₁ : M.IsBlockChain B₁) (hB₂ : M.IsBlockChain B₂)
    (hsig : M.blockSignature B₁ = M.blockSignature B₂)
    (hlen : edgeLen B₁.flatten = edgeLen B₂.flatten)
    (hnobr : ∀ i : Fin B₁.length,
      (M.sccCycleLengths (M.sccFinset (blockHead M.start B₁[i]))).Nonempty →
      ¬ HasBranchingInSCC M (M.sccFinset (blockHead M.start B₁[i])))
    (hatmost : ∀ i₁ i₂ : Fin B₁.length, i₁ ≠ i₂ →
      (M.sccCycleLengths (M.sccFinset (blockHead M.start B₁[i₁]))).Nonempty →
      (M.sccCycleLengths (M.sccFinset (blockHead M.start B₁[i₂]))).Nonempty → False) :
    B₁.flatten = B₂.flatten := by
  classical
  have hB_len : B₁.length = B₂.length := by
    have := congrArg List.length hsig
    simpa [blockSignature] using this
  have h_meta : ∀ i : Fin B₁.length,
      M.sccFinset (blockHead M.start B₁[i.val]) =
        M.sccFinset (blockHead M.start (B₂[i.val]'(hB_len ▸ i.isLt))) ∧
      blockHead M.start B₁[i.val] = blockHead M.start (B₂[i.val]'(hB_len ▸ i.isLt)) ∧
      blockLast M.start B₁[i.val] = blockLast M.start (B₂[i.val]'(hB_len ▸ i.isLt)) := by
    intro i
    have hget := congrArg (fun xs => xs[i.val]?) hsig
    simp only [blockSignature, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (hB_len ▸ i.isLt : i.val < B₂.length), Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hget
    exact hget
  have h_triv_eq : ∀ i : Fin B₁.length,
      ¬ (M.sccCycleLengths (M.sccFinset (blockHead M.start B₁[i.val]))).Nonempty →
      B₁[i.val] = B₂[i.val]'(hB_len ▸ i.isLt) := by
    intro i htriv1
    obtain ⟨hscc, hhd, _⟩ := h_meta i
    have htriv2 :
        ¬ (M.sccCycleLengths (M.sccFinset (blockHead M.start (B₂[i.val]'(hB_len ▸ i.isLt))))).Nonempty := by
      rwa [← hscc]
    have h1 := hB₁.blocks_valid B₁[i.val] (List.getElem_mem i.isLt)
    have h2 := hB₂.blocks_valid (B₂[i.val]'(hB_len ▸ i.isLt))
      (List.getElem_mem (hB_len ▸ i.isLt))
    have hm1 : ∀ x ∈ B₁[i.val], x ∈ M.sccFinset (blockHead M.start B₁[i.val]) := fun x hx => by
      have := M.self_mem_sccFinset x; rwa [h1.2.2 x hx] at this
    have hm2 : ∀ x ∈ B₂[i.val]'(hB_len ▸ i.isLt),
        x ∈ M.sccFinset (blockHead M.start (B₂[i.val]'(hB_len ▸ i.isLt))) := fun x hx => by
      have := M.self_mem_sccFinset x; rwa [h2.2.2 x hx] at this
    obtain ⟨hb1, _⟩ := M.walk_in_trivial_scc_eq htriv1 h1.2.1
      (blockHead_eq_head? M.start h1.1) hm1
    obtain ⟨hb2, _⟩ := M.walk_in_trivial_scc_eq htriv2 h2.2.1
      (blockHead_eq_head? M.start h2.1) hm2
    rw [hb1, hb2, hhd]
  have h_all_eq : ∀ i : Fin B₁.length, B₁[i.val] = B₂[i.val]'(hB_len ▸ i.isLt) := by
    by_cases hex : ∃ i₀ : Fin B₁.length,
        (M.sccCycleLengths (M.sccFinset (blockHead M.start B₁[i₀.val]))).Nonempty
    · obtain ⟨i₀, hi₀_nt⟩ := hex
      have h_other : ∀ i : Fin B₁.length, i ≠ i₀ →
          B₁[i.val] = B₂[i.val]'(hB_len ▸ i.isLt) :=
        fun i hne => h_triv_eq i (fun hnt => hatmost i i₀ hne hnt hi₀_nt)
      have hsum_eq : ∑ i : Fin B₁.length, edgeLen B₁[i.val] =
          ∑ i : Fin B₁.length, edgeLen (B₂[i.val]'(hB_len ▸ i.isLt)) := by
        have h1 : edgeLen B₁.flatten = (B₁.length - 1) + (B₁.map edgeLen).sum :=
          hB₁.edgeLen_flatten
        have h2 : edgeLen B₂.flatten = (B₂.length - 1) + (B₂.map edgeLen).sum :=
          hB₂.edgeLen_flatten
        have h3 : (B₁.map edgeLen).sum = (B₂.map edgeLen).sum := by omega
        rw [sum_map_getElem, sum_map_getElem] at h3
        have h4 : ∑ j : Fin B₂.length, edgeLen B₂[j] =
            ∑ i : Fin B₁.length, edgeLen (B₂[i.val]'(hB_len ▸ i.isLt)) := by
          refine Fintype.sum_equiv
            { toFun := fun j => ⟨j.val, hB_len.symm ▸ j.isLt⟩
              invFun := fun i => ⟨i.val, hB_len ▸ i.isLt⟩
              left_inv := fun j => Fin.ext rfl
              right_inv := fun i => Fin.ext rfl }
            (fun j => edgeLen B₂[j]) (fun i => edgeLen (B₂[i.val]'(hB_len ▸ i.isLt)))
            (fun j => rfl)
        exact h3.trans h4
      have h_erase : ∑ i ∈ Finset.univ.erase i₀, edgeLen B₁[i.val] =
          ∑ i ∈ Finset.univ.erase i₀, edgeLen (B₂[i.val]'(hB_len ▸ i.isLt)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h_other i (Finset.ne_of_mem_erase hi)]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ
          (fun i => edgeLen (B₂[i.val]'(hB_len ▸ i.isLt))) (Finset.mem_univ i₀),
        h_erase] at hsum_eq
      have hedge_i₀ : edgeLen B₁[i₀.val] = edgeLen (B₂[i₀.val]'(hB_len ▸ i₀.isLt)) :=
        Nat.add_right_cancel hsum_eq
      have hlen_i₀ : B₁[i₀.val].length = (B₂[i₀.val]'(hB_len ▸ i₀.isLt)).length := by
        have h1 := (hB₁.blocks_valid B₁[i₀.val] (List.getElem_mem i₀.isLt)).2.1.length_pos
        have h2 := (hB₂.blocks_valid (B₂[i₀.val]'(hB_len ▸ i₀.isLt))
          (List.getElem_mem (hB_len ▸ i₀.isLt))).2.1.length_pos
        unfold edgeLen at hedge_i₀
        omega
      intro i
      by_cases hi : i = i₀
      · subst hi
        obtain ⟨huniq, _, _⟩ := scc_det_cycle_of_no_branch M hi₀_nt (hnobr i hi₀_nt)
        obtain ⟨hscc, hhd, _⟩ := h_meta i
        have h1 := hB₁.blocks_valid B₁[i.val] (List.getElem_mem i.isLt)
        have h2 := hB₂.blocks_valid (B₂[i.val]'(hB_len ▸ i.isLt))
          (List.getElem_mem (hB_len ▸ i.isLt))
        have hm1 : ∀ x ∈ B₁[i.val], x ∈ M.sccFinset (blockHead M.start B₁[i.val]) := fun x hx => by
          have := M.self_mem_sccFinset x; rwa [h1.2.2 x hx] at this
        have hm2 : ∀ x ∈ B₂[i.val]'(hB_len ▸ i.isLt),
            x ∈ M.sccFinset (blockHead M.start B₁[i.val]) := fun x hx => by
          have := M.self_mem_sccFinset x; rw [hscc]; rwa [h2.2.2 x hx] at this
        exact huniq (blockHead M.start B₁[i.val]) (M.self_mem_sccFinset _)
          B₁[i.val] (B₂[i.val]'(hB_len ▸ i.isLt))
          h1.2.1 h2.2.1 (blockHead_eq_head? M.start h1.1)
          (hhd ▸ blockHead_eq_head? M.start h2.1) hm1 hm2 hlen_i₀
      · exact h_other i hi
    · push Not at hex
      exact fun i => h_triv_eq i (Finset.not_nonempty_iff_eq_empty.mpr (hex i))
  have hB_eq : B₁ = B₂ := by
    apply List.ext_getElem hB_len
    intro k hk1 _
    exact h_all_eq ⟨k, hk1⟩
  rw [hB_eq]

/-! ## Section 2b: Repaired Chrobak Normal Form (`[KMW24-E1]`) for Unary XNFA and Unary NFA -/

-- Finite encoding of block signatures of length `1 ≤ len ≤ |Q|`.
private abbrev SigCode (Q : Type) [Fintype Q] :=
  Σ k : Fin (Fintype.card Q), Fin (k.val + 1) → Finset Q × Q × Q

private noncomputable def sigOfCode {Q : Type} [Fintype Q] (c : SigCode Q) :
    List (Finset Q × Q × Q) :=
  List.ofFn c.2

private theorem sigOfCode_inj {Q : Type} [Fintype Q] :
    Function.Injective (sigOfCode (Q := Q)) := by
  intro ⟨k₁, f₁⟩ ⟨k₂, f₂⟩ heq
  have hlen : k₁.val + 1 = k₂.val + 1 := by
    have := congrArg List.length heq
    simpa [sigOfCode] using this
  have hk : k₁ = k₂ := Fin.ext (by omega)
  subst hk
  congr 1
  funext i
  have hget := congrArg (fun l => l[i.val]?) heq
  simp only [sigOfCode, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

private theorem exists_sigCode_of_blockChain {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B) :
    ∃ c : SigCode Q, sigOfCode c = M.blockSignature B := by
  have hpos : 1 ≤ B.length := List.length_pos_of_ne_nil hB.nonempty
  have hle : B.length ≤ Fintype.card Q := (blockChain_scc_card_sum_le M B hB).2
  let k : Fin (Fintype.card Q) := ⟨B.length - 1, by omega⟩
  have hlen_sig : (M.blockSignature B).length = k.val + 1 := by
    simp [blockSignature, k]
    omega
  refine ⟨⟨k, fun i => (M.blockSignature B)[i.val]'(by rw [hlen_sig]; exact i.isLt)⟩, ?_⟩
  apply List.ext_getElem (by simp [sigOfCode, hlen_sig])
  intro j hj1 hj2
  simp only [sigOfCode, List.getElem_ofFn]

-- Helper: `blockSignature` determines whether `B.flatten` is an accepting walk.
private theorem blockSignature_eq_accepting {Q : Type} [Fintype Q] {M : UnaryXNFA Q}
    {B₁ B₂ : List (List Q)} (hB₁ : M.IsBlockChain B₁) (hB₂ : M.IsBlockChain B₂)
    (hsig : M.blockSignature B₁ = M.blockSignature B₂)
    (hacc₁ : M.IsAcceptingWalkList B₁.flatten) :
    M.IsAcceptingWalkList B₂.flatten := by
  have hlen : B₁.length = B₂.length := by
    have := congrArg List.length hsig
    simpa [blockSignature] using this
  have hpos₁ : 0 < B₁.length := List.length_pos_of_ne_nil hB₁.nonempty
  have hpos₂ : 0 < B₂.length := hlen ▸ hpos₁
  obtain ⟨_, hfl_hh₁, hfl_hl₁, _⟩ := hB₁.flatten_walk
  obtain ⟨hfl_hw₂, hfl_hh₂, hfl_hl₂, _⟩ := hB₂.flatten_walk
  have hhd_eq : blockHead M.start B₁[0] = blockHead M.start B₂[0] := by
    have hget := congrArg (fun xs => xs[0]?) hsig
    simp only [blockSignature, List.getElem?_map, List.getElem?_eq_getElem hpos₁,
      List.getElem?_eq_getElem hpos₂, Option.map_some, Option.some.injEq] at hget
    exact congrArg (Prod.fst ∘ Prod.snd) hget
  have hlt_idx₁ : B₁.length - 1 < B₁.length := by omega
  have hlt_idx₂ : B₁.length - 1 < B₂.length := by omega
  have hlt_eq : blockLast M.start (B₁[B₁.length - 1]'hlt_idx₁) =
      blockLast M.start (B₂[B₁.length - 1]'hlt_idx₂) := by
    have hget := congrArg (fun xs => xs[B₁.length - 1]?) hsig
    simp only [blockSignature, List.getElem?_map, List.getElem?_eq_getElem hlt_idx₁,
      List.getElem?_eq_getElem hlt_idx₂, Option.map_some, Option.some.injEq] at hget
    exact congrArg (Prod.snd ∘ Prod.snd) hget
  have hhead₂ : B₂.flatten.head? = some M.start := by
    have h1 : B₁.flatten.head? = some M.start := hacc₁.2.1
    rw [hfl_hh₁] at h1
    rw [hfl_hh₂]
    exact (congrArg some hhd_eq.symm).trans h1
  rcases hacc₁.2.2 with ⟨q_f, hq_last, hq_acc⟩
  have hlast₂ : B₂.flatten.getLast? = some q_f := by
    rw [hfl_hl₁] at hq_last
    rw [hfl_hl₂]
    have hlt_eq' : blockLast M.start B₁[B₁.length - 1] = blockLast M.start B₂[B₂.length - 1] := by
      convert hlt_eq using 2
      simp [hlen]
    exact (congrArg some hlt_eq'.symm).trans hq_last
  exact ⟨hfl_hw₂, hhead₂, q_f, hlast₂, hq_acc⟩

-- Non-trivial SCCs of `M`, pairwise disjoint (`∑ S ∈ sccUniverse M, S.card ≤ |Q|`).
private noncomputable def sccUniverse {Q : Type} [Fintype Q] (M : UnaryXNFA Q) :
    Finset (Finset Q) := by
  classical
  exact Finset.univ.filter fun S : Finset Q =>
    (∃ q : Q, S = M.sccFinset q) ∧ (M.sccCycleLengths S).Nonempty

private theorem sccUniverse_sum_le {Q : Type} [Fintype Q] (M : UnaryXNFA Q) :
    ∑ S ∈ sccUniverse M, S.card ≤ Fintype.card Q := by
  classical
  have hdisj : (sccUniverse M : Set (Finset Q)).Pairwise Disjoint := by
    intro S₁ hS₁ S₂ hS₂ hne
    simp only [Finset.mem_coe, sccUniverse, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    obtain ⟨q₁, rfl⟩ := hS₁.1
    obtain ⟨q₂, rfl⟩ := hS₂.1
    exact M.sccFinset_disjoint_of_ne hne
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_univ _

private theorem sccUniverse_gcd_sum_le {Q : Type} [Fintype Q] (M : UnaryXNFA Q) :
    ∑ S ∈ sccUniverse M, M.sccGCD S ≤ Fintype.card Q := by
  classical
  calc
    ∑ S ∈ sccUniverse M, M.sccGCD S ≤ ∑ S ∈ sccUniverse M, S.card := by
      refine Finset.sum_le_sum fun S hS => ?_
      simp only [sccUniverse, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact (M.sccGCD_bounds hS.2).2
    _ ≤ Fintype.card Q := sccUniverse_sum_le M

-- First non-trivial SCC appearing in a signature `c`, if any.
private noncomputable def sigFirstNonTriv {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (c : SigCode Q) : Option (Finset Q) :=
  ((sigOfCode c).find? (fun t => M.isNonTrivialSCC t.1)).map Prod.fst

private theorem isNonTrivialSCC_eq_true {Q : Type} [Fintype Q] (M : UnaryXNFA Q) (S : Finset Q) :
    M.isNonTrivialSCC S = true ↔ (M.sccCycleLengths S).Nonempty := by
  unfold UnaryXNFA.isNonTrivialSCC
  simp

private noncomputable def sigFilter {Q : Type} [Fintype Q] [DecidableEq Q] (M : UnaryXNFA Q)
    (z : ℕ) (c : SigCode Q) : Finset (List Q) := by
  classical
  exact (M.acceptingWalks z).filter (fun p => M.blockSignature (M.sccBlocks p) = sigOfCode c)

private theorem acceptPathCount_eq_sum_sigFilter {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) (z : ℕ) :
    M.acceptPathCount z = ∑ c : SigCode Q, (sigFilter M z c).card := by
  classical
  rw [M.acceptPathCount_eq_card]
  have hcover : M.acceptingWalks z = (Finset.univ : Finset (SigCode Q)).biUnion (sigFilter M z) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sigFilter, Finset.mem_filter]
    constructor
    · intro hp
      have hp_acc := ((M.mem_acceptingWalks_iff z p).mp hp).1
      obtain ⟨hB, _⟩ := M.sccBlocks_isBlockChain hp_acc.1
      obtain ⟨c, hc⟩ := exists_sigCode_of_blockChain M (M.sccBlocks p) hB
      exact ⟨c, hp, hc.symm⟩
    · rintro ⟨c, hp, _⟩
      exact hp
  have hdisj : ((Finset.univ : Finset (SigCode Q)) : Set (SigCode Q)).Pairwise (fun c₁ c₂ =>
      Disjoint (sigFilter M z c₁) (sigFilter M z c₂)) := by
    intro c₁ _ c₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [sigFilter, Finset.mem_filter] at hp₁ hp₂
    exact hne (sigOfCode_inj (hp₁.2.symm.trans hp₂.2))
  rw [hcover, Finset.card_biUnion (fun c₁ hc₁ c₂ hc₂ hne => hdisj hc₁ hc₂ hne)]

-- Helper: a finite sum of naturals equals `1` iff a unique element equals `1` and all others `0`.
private theorem finset_sum_nat_eq_one_iff {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i = 1 ↔ ∃ j ∈ s, f j = 1 ∧ ∀ i ∈ s, i ≠ j → f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      constructor
      · intro h
        have hcases : (f a = 0 ∧ ∑ i ∈ s, f i = 1) ∨ (f a = 1 ∧ ∑ i ∈ s, f i = 0) := by omega
        rcases hcases with ⟨ha0, hs1⟩ | ⟨ha1, hs0⟩
        · obtain ⟨j, hj_s, hj1, hj0⟩ := ih.mp hs1
          refine ⟨j, Finset.mem_insert_of_mem hj_s, hj1, fun i hi hne => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact ha0
          · exact hj0 i his hne
        · rw [Finset.sum_eq_zero_iff] at hs0
          refine ⟨a, Finset.mem_insert_self a s, ha1, fun i hi hne => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact absurd rfl hne
          · exact hs0 i his
      · rintro ⟨j, hj, hj1, hj0⟩
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · have hs0 : ∑ i ∈ s, f i = 0 :=
            Finset.sum_eq_zero_iff.mpr fun i his =>
              hj0 i (Finset.mem_insert_of_mem his) (fun h => ha (h ▸ his))
          omega
        · have ha0 : f a = 0 := hj0 a (Finset.mem_insert_self a s) (fun h => ha (h ▸ hjs))
          have hs1 : ∑ i ∈ s, f i = 1 :=
            ih.mpr ⟨j, hjs, hj1, fun i his hne => hj0 i (Finset.mem_insert_of_mem his) hne⟩
          omega

-- Helper: preserves `{0, 1, ≥ 2}` trichotomy under summation over any `Finset`.
private theorem sum_trichotomy_invariant {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hpt : ∀ i ∈ s, (f i = 0 ↔ g i = 0) ∧ (f i = 1 ↔ g i = 1)) :
    (∑ i ∈ s, f i = 0 ↔ ∑ i ∈ s, g i = 0) ∧
    (∑ i ∈ s, f i = 1 ↔ ∑ i ∈ s, g i = 1) ∧
    (2 ≤ ∑ i ∈ s, f i ↔ 2 ≤ ∑ i ∈ s, g i) := by
  classical
  have h0 : ∑ i ∈ s, f i = 0 ↔ ∑ i ∈ s, g i = 0 := by
    simp only [Finset.sum_eq_zero_iff]
    constructor
    · intro hf i hi; exact (hpt i hi).1.mp (hf i hi)
    · intro hg i hi; exact (hpt i hi).1.mpr (hg i hi)
  have h1 : ∑ i ∈ s, f i = 1 ↔ ∑ i ∈ s, g i = 1 := by
    rw [finset_sum_nat_eq_one_iff, finset_sum_nat_eq_one_iff]
    constructor
    · rintro ⟨j, hj, hj1, hj0⟩
      exact ⟨j, hj, (hpt j hj).2.mp hj1, fun i hi hne => (hpt i hi).1.mp (hj0 i hi hne)⟩
    · rintro ⟨j, hj, hj1, hj0⟩
      exact ⟨j, hj, (hpt j hj).2.mpr hj1, fun i hi hne => (hpt i hi).1.mpr (hj0 i hi hne)⟩
  refine ⟨h0, h1, ?_⟩
  omega

-- Helper: divisibility transfers modular equality (`d₁ ∣ d₂ → z₁ % d₂ = z₂ % d₂ → z₁ % d₁ = z₂ % d₁`).
private theorem mod_eq_of_dvd {d₁ d₂ z₁ z₂ : ℕ} (hd : d₁ ∣ d₂) (hm : z₁ % d₂ = z₂ % d₂) :
    z₁ % d₁ = z₂ % d₁ := by
  have h1 : z₁ % d₂ % d₁ = z₁ % d₁ := Nat.mod_mod_of_dvd z₁ hd
  have h2 : z₂ % d₂ % d₁ = z₂ % d₁ := Nat.mod_mod_of_dvd z₂ hd
  rw [← h1, hm, h2]

-- Bridge invariant: above `2 * n^2 - n`, nonemptiness of `sigFilter M z c` depends only on
-- `z % M.sccGCD S` for `sigFirstNonTriv M c = some S`.
private theorem sigFilter_nonempty_of_mod_eq {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) (c : SigCode Q) (S : Finset Q) (hfirst : sigFirstNonTriv M c = some S)
    {z₁ z₂ : ℕ} (hz₂ : 2 * Fintype.card Q ^ 2 < z₂ + Fintype.card Q + 1)
    (hmod : z₁ % M.sccGCD S = z₂ % M.sccGCD S)
    (hne₁ : (sigFilter M z₁ c).Nonempty) :
    (sigFilter M z₂ c).Nonempty := by
  classical
  obtain ⟨p₁, hp₁⟩ := hne₁
  simp only [sigFilter, Finset.mem_filter] at hp₁
  have hp₁_acc := ((M.mem_acceptingWalks_iff z₁ p₁).mp hp₁.1).1
  have hp₁_len : edgeLen p₁ = z₁ := by
    have := ((M.mem_acceptingWalks_iff z₁ p₁).mp hp₁.1).2
    unfold edgeLen; omega
  let B₁ := M.sccBlocks p₁
  obtain ⟨hB₁, hB₁_flat⟩ := M.sccBlocks_isBlockChain hp₁_acc.1
  have hB₁_sig : M.blockSignature B₁ = sigOfCode c := hp₁.2
  have hS_in_sig : ∃ t ∈ sigOfCode c, t.1 = S ∧ (M.sccCycleLengths S).Nonempty := by
    simp only [sigFirstNonTriv, Option.map_eq_some_iff] at hfirst
    rcases hfirst with ⟨t, ht_find, rfl⟩
    refine ⟨t, List.mem_of_find?_eq_some ht_find, rfl, ?_⟩
    have htr : M.isNonTrivialSCC t.1 = true :=
      @List.find?_some _ (fun x : Finset Q × Q × Q => M.isNonTrivialSCC x.1) _ _ ht_find
    exact (isNonTrivialSCC_eq_true M t.1).mp htr
  obtain ⟨t, ht_mem, rfl, hS_nt⟩ := hS_in_sig
  rw [← hB₁_sig] at ht_mem
  simp only [blockSignature, List.mem_map] at ht_mem
  obtain ⟨b_s, hb_s_mem, hb_s_eq⟩ := ht_mem
  obtain ⟨idx_s, hidx_s, rfl⟩ := List.mem_iff_getElem.mp hb_s_mem
  have hS_eq : M.sccFinset (blockHead M.start B₁[idx_s]) = t.1 := congrArg Prod.fst hb_s_eq
  let S_all := (Finset.univ : Finset (Fin B₁.length)).biUnion fun i =>
    M.sccCycleLengths (M.sccFinset (blockHead M.start B₁[i]))
  have hD_dvd : S_all.gcd id ∣ M.sccGCD t.1 := by
    refine Finset.gcd_mono ?_
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨⟨idx_s, hidx_s⟩, Finset.mem_univ _, by simpa [hS_eq] using hx⟩
  have hnt_B₁ : ∃ idx : Fin B₁.length,
      (M.sccCycleLengths (M.sccFinset (blockHead M.start B₁[idx]))).Nonempty :=
    ⟨⟨idx_s, hidx_s⟩, by simpa [hS_eq] using hS_nt⟩
  have hmod_D : edgeLen B₁.flatten % S_all.gcd id = z₂ % S_all.gcd id := by
    rw [hB₁_flat, hp₁_len]
    exact mod_eq_of_dvd hD_dvd hmod
  obtain ⟨B₂, hB₂, hB₂_sig, hB₂_edge⟩ :=
    M.exists_blockChain_of_mod_eq B₁ hB₁ hnt_B₁ z₂ hz₂ hmod_D
  have hacc₂ : M.IsAcceptingWalkList B₂.flatten :=
    blockSignature_eq_accepting hB₁ hB₂ hB₂_sig.symm (hB₁_flat.symm ▸ hp₁_acc)
  have hlen₂ : B₂.flatten.length = z₂ + 1 := by
    have := hacc₂.1.length_pos
    unfold edgeLen at hB₂_edge
    omega
  refine ⟨B₂.flatten, ?_⟩
  simp only [sigFilter, Finset.mem_filter]
  refine ⟨(M.mem_acceptingWalks_iff z₂ B₂.flatten).mpr ⟨hacc₂, hlen₂⟩, ?_⟩
  rw [IsBlockChain.sccBlocks_flatten hB₂]
  exact hB₂_sig.trans hB₁_sig

-- Every walk whose blocks are all trivial has edge length at most `|Q| - 1`.
private theorem edgeLen_le_of_all_trivial {Q : Type} [Fintype Q] (M : UnaryXNFA Q)
    (B : List (List Q)) (hB : M.IsBlockChain B)
    (htriv : ∀ i : Fin B.length,
      ¬ (M.sccCycleLengths (M.sccFinset (blockHead M.start B[i]))).Nonempty) :
    edgeLen B.flatten ≤ Fintype.card Q - 1 := by
  have hsum0 : (B.map edgeLen).sum = 0 := by
    rw [sum_map_getElem, Finset.sum_eq_zero_iff]
    intro i _
    have hspec := hB.blocks_valid B[i] (List.getElem_mem i.isLt)
    have hmem : ∀ x ∈ B[i], x ∈ M.sccFinset (blockHead M.start B[i]) := fun x hx => by
      have := M.self_mem_sccFinset x; rwa [hspec.2.2 x hx] at this
    obtain ⟨heq, _⟩ := M.walk_in_trivial_scc_eq (htriv i) hspec.2.1
      (blockHead_eq_head? M.start hspec.1) hmem
    rw [heq]
    simp [edgeLen]
  rw [hB.edgeLen_flatten, hsum0, Nat.add_zero]
  have := (blockChain_scc_card_sum_le M B hB).2
  omega

-- Helper: `sigFirstNonTriv M c = some S` implies `S ∈ sccUniverse M` whenever `sigFilter M z c`
-- is nonempty.
private theorem mem_sccUniverse_of_sigFirstNonTriv {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) {c : SigCode Q} {S : Finset Q} (hfirst : sigFirstNonTriv M c = some S)
    {z : ℕ} (hne : (sigFilter M z c).Nonempty) :
    S ∈ sccUniverse M := by
  classical
  obtain ⟨p, hp⟩ := hne
  simp only [sigFilter, Finset.mem_filter] at hp
  have hp_acc := ((M.mem_acceptingWalks_iff z p).mp hp.1).1
  obtain ⟨hB, _⟩ := M.sccBlocks_isBlockChain hp_acc.1
  simp only [sigFirstNonTriv, Option.map_eq_some_iff] at hfirst
  rcases hfirst with ⟨t, ht_find, rfl⟩
  have ht_mem : t ∈ M.blockSignature (M.sccBlocks p) := hp.2.symm ▸ List.mem_of_find?_eq_some ht_find
  simp only [blockSignature, List.mem_map] at ht_mem
  obtain ⟨b, _, hb_eq⟩ := ht_mem
  simp only [sccUniverse, Finset.mem_filter, Finset.mem_univ, true_and]
  have htr : M.isNonTrivialSCC t.1 = true :=
    @List.find?_some _ (fun x : Finset Q × Q × Q => M.isNonTrivialSCC x.1) _ _ ht_find
  exact ⟨⟨blockHead M.start b, (congrArg Prod.fst hb_eq).symm⟩,
    (isNonTrivialSCC_eq_true M _).mp htr⟩

-- Helper: any walk longer than `|Q| - 1` has `sigFirstNonTriv M c = some S` with `S ∈ sccUniverse`.
private theorem exists_sigFirstNonTriv_of_lt_edgeLen {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) {c : SigCode Q} {z : ℕ} (hz : Fintype.card Q - 1 < z)
    (hne : (sigFilter M z c).Nonempty) :
    ∃ S ∈ sccUniverse M, sigFirstNonTriv M c = some S := by
  classical
  obtain ⟨p, hp⟩ := hne
  simp only [sigFilter, Finset.mem_filter] at hp
  have hp_acc := ((M.mem_acceptingWalks_iff z p).mp hp.1).1
  have hp_len : edgeLen p = z := by
    have := ((M.mem_acceptingWalks_iff z p).mp hp.1).2
    unfold edgeLen; omega
  obtain ⟨hB, hflat⟩ := M.sccBlocks_isBlockChain hp_acc.1
  have hnt : ∃ i : Fin (M.sccBlocks p).length,
      (M.sccCycleLengths (M.sccFinset (blockHead M.start (M.sccBlocks p)[i]))).Nonempty := by
    by_contra htriv
    push Not at htriv
    have hle := edgeLen_le_of_all_trivial M (M.sccBlocks p) hB (fun i =>
      Finset.not_nonempty_iff_eq_empty.mpr (htriv i))
    rw [hflat, hp_len] at hle
    omega
  obtain ⟨i, hi⟩ := hnt
  have hmem_sig : (M.sccFinset (blockHead M.start (M.sccBlocks p)[i]),
      blockHead M.start (M.sccBlocks p)[i],
      blockLast M.start (M.sccBlocks p)[i]) ∈ sigOfCode c := by
    rw [← hp.2]
    exact List.mem_map.mpr ⟨_, List.getElem_mem i.isLt, rfl⟩
  have hsome : ((sigOfCode c).find? (fun t : Finset Q × Q × Q => M.isNonTrivialSCC t.1)).isSome = true :=
    List.find?_isSome.mpr ⟨_, hmem_sig, (isNonTrivialSCC_eq_true M _).mpr hi⟩
  rcases Option.isSome_iff_exists.mp hsome with ⟨t, ht⟩
  have : sigFirstNonTriv M c = some t.1 := by simp [sigFirstNonTriv, ht]
  exact ⟨t.1, mem_sccUniverse_of_sigFirstNonTriv M this ⟨p, by simpa [sigFilter] using hp⟩, this⟩

-- Helper: `Finset.toList` map sum equals `Finset.sum`.
private theorem finset_sum_toList_map {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

-- Shared decomposition of `M.acceptPathCount z` across `sccUniverse M` for `|Q| - 1 < z`.
private theorem acceptPathCount_eq_sum_sccUniverse {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) {z : ℕ} (hz : Fintype.card Q - 1 < z) :
    M.acceptPathCount z = ∑ S ∈ sccUniverse M,
      ∑ c ∈ Finset.univ.filter (fun c : SigCode Q => sigFirstNonTriv M c = some S),
        (sigFilter M z c).card := by
  classical
  let sigsOf : Finset Q → Finset (SigCode Q) := fun S =>
    Finset.univ.filter fun c => sigFirstNonTriv M c = some S
  rw [acceptPathCount_eq_sum_sigFilter]
  have hfilt_zero : ∀ c : SigCode Q,
      (∀ S ∈ sccUniverse M, c ∉ sigsOf S) → (sigFilter M z c).card = 0 := by
    intro c hnot
    rw [Finset.card_eq_zero]
    by_contra hne
    obtain ⟨S, hS_mem, hS_first⟩ := exists_sigFirstNonTriv_of_lt_edgeLen M hz
      (Finset.nonempty_iff_ne_empty.mpr hne)
    exact hnot S hS_mem (by simp [sigsOf, hS_first])
  have hdisj_S : (sccUniverse M : Set (Finset Q)).Pairwise
      (fun S₁ S₂ => Disjoint (sigsOf S₁) (sigsOf S₂)) := by
    intro S₁ _ S₂ _ hne
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [sigsOf, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Option.some.inj (h1.symm.trans h2))
  have hbi : ∑ S ∈ sccUniverse M, ∑ c ∈ sigsOf S, (sigFilter M z c).card =
      ∑ c ∈ (sccUniverse M).biUnion sigsOf, (sigFilter M z c).card :=
    (Finset.sum_biUnion (fun S₁ h₁ S₂ h₂ hne => hdisj_S h₁ h₂ hne)).symm
  rw [hbi]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc_not => ?_
  exact hfilt_zero c fun S hS hc_mem => hc_not (Finset.mem_biUnion.mpr ⟨S, hS, hc_mem⟩)

/-- **Repaired Lemma 2 (`[KMW24-E1]`, Kutrib–Malcher–Wendlandt 2024):**
Every `n`-state unary XNFA (`n ≥ 1`) admits an equivalent XNFA in Chrobak normal form with
`tailLen = n^3 + 1` (`n^3 + 2` tail states), cycle-length sum at most `2 * n`, and cycle lengths
consisting of per-SCC GCDs `M.sccGCD S` (`S ∈ sccUniverse M`, each appearing at most twice). -/
theorem unaryXNFA_to_chrobakNormalForm {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) :
    ∃ C : ChrobakNormalFormXNFA,
      C.tailLen = Fintype.card Q ^ 3 + 1 ∧
      (C.cycles.map ChrobakCycle.len).sum ≤ 2 * Fintype.card Q ∧
      (∀ c ∈ C.cycles, ∃ S ∈ sccUniverse M, c.len = M.sccGCD S) ∧
      (∀ z : ℕ, C.toUnaryXNFA.acceptPathCount z = 1 ↔ M.acceptPathCount z = 1) := by
  classical
  set n := Fintype.card Q
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨M.start⟩
  set tailLen := n ^ 3 + 1
  let sigsOf : Finset Q → Finset (SigCode Q) := fun S =>
    Finset.univ.filter fun c => sigFirstNonTriv M c = some S
  let N_S : Finset Q → ℕ → ℕ := fun S z =>
    ∑ c ∈ sigsOf S, (sigFilter M z c).card
  let sccList := (sccUniverse M).toList
  have hS_pos : ∀ S ∈ sccList, 1 ≤ M.sccGCD S := by
    intro S hS
    rw [Finset.mem_toList] at hS
    simp only [sccUniverse, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact (M.sccGCD_bounds hS.2).1
  let mkA : (S : Finset Q) → 1 ≤ M.sccGCD S → ChrobakCycle := fun S hpos =>
    { len := M.sccGCD S
      len_pos := hpos
      accept := fun r => decide (1 ≤ N_S S (tailLen + 1 + r.val)) }
  let mkR : (S : Finset Q) → 1 ≤ M.sccGCD S → ChrobakCycle := fun S hpos =>
    { len := M.sccGCD S
      len_pos := hpos
      accept := fun r => decide (2 ≤ N_S S (tailLen + 1 + r.val)) }
  let cyclesA := sccList.pmap mkA hS_pos
  let cyclesR := sccList.pmap mkR hS_pos
  let C : ChrobakNormalFormXNFA :=
    { tailLen := tailLen
      tailAccept := fun i => decide (M.acceptPathCount i.val = 1)
      cycles := cyclesA ++ cyclesR }
  have hlenA_sum : (cyclesA.map ChrobakCycle.len).sum = ∑ S ∈ sccUniverse M, M.sccGCD S := by
    have hmap : cyclesA.map ChrobakCycle.len = sccList.map M.sccGCD := by
      simp [cyclesA, List.map_pmap, mkA]
    rw [hmap]
    exact finset_sum_toList_map (sccUniverse M) M.sccGCD
  have hlenR_sum : (cyclesR.map ChrobakCycle.len).sum = ∑ S ∈ sccUniverse M, M.sccGCD S := by
    have hmap : cyclesR.map ChrobakCycle.len = sccList.map M.sccGCD := by
      simp [cyclesR, List.map_pmap, mkR]
    rw [hmap]
    exact finset_sum_toList_map (sccUniverse M) M.sccGCD
  have hcyc_sum_le : (C.cycles.map ChrobakCycle.len).sum ≤ 2 * n := by
    change ((cyclesA ++ cyclesR).map ChrobakCycle.len).sum ≤ 2 * n
    rw [List.map_append, List.sum_append, hlenA_sum, hlenR_sum]
    have := sccUniverse_gcd_sum_le M
    omega
  have hcyc_mem : ∀ c ∈ C.cycles, ∃ S ∈ sccUniverse M, c.len = M.sccGCD S := by
    intro c hc
    change c ∈ cyclesA ++ cyclesR at hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨S, hS, rfl⟩ := List.mem_pmap.mp hc
      exact ⟨S, (Finset.mem_toList).mp hS, rfl⟩
    · obtain ⟨S, hS, rfl⟩ := List.mem_pmap.mp hc
      exact ⟨S, (Finset.mem_toList).mp hS, rfl⟩
  refine ⟨C, rfl, hcyc_sum_le, hcyc_mem, fun z => ?_⟩
  by_cases hz : z ≤ tailLen
  · rw [C.acceptPathCount_tail hz]
    simp only [C, decide_eq_true_eq]
    split_ifs with hacc
    · exact ⟨fun _ => hacc, fun _ => rfl⟩
    · exact ⟨fun h => by simp at h, fun h => absurd h hacc⟩
  · have hz_gt : tailLen < z := by omega
    rw [C.acceptPathCount_cycle hz_gt]
    set off := z - (tailLen + 1)
    let cycleContrib : ChrobakCycle → ℕ := fun c =>
      if c.accept ⟨off % c.len, Nat.mod_lt _ c.len_pos⟩ then 1 else 0
    have hC_sum : (∑ idx : Fin C.cycles.length,
        if (C.cycles[idx]).accept ⟨off % (C.cycles[idx]).len, Nat.mod_lt _ (C.cycles[idx]).len_pos⟩
          then 1 else 0) =
        ∑ S ∈ sccUniverse M,
          ((if decide (1 ≤ N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0) +
           (if decide (2 ≤ N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0)) := by
      rw [← sum_map_getElem C.cycles cycleContrib]
      change ((cyclesA ++ cyclesR).map cycleContrib).sum = _
      rw [List.map_append, List.sum_append]
      have hA_map : cyclesA.map cycleContrib =
          sccList.map (fun S => if decide (1 ≤ N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0) := by
        simp [cyclesA, List.map_pmap, cycleContrib, mkA]
      have hR_map : cyclesR.map cycleContrib =
          sccList.map (fun S => if decide (2 ≤ N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0) := by
        simp [cyclesR, List.map_pmap, cycleContrib, mkR]
      rw [hA_map, hR_map, finset_sum_toList_map, finset_sum_toList_map, ← Finset.sum_add_distrib]
    have hM_sum : M.acceptPathCount z = ∑ S ∈ sccUniverse M, N_S S z := by
      have hn_lt : n - 1 < z := by
        have : n ≤ n ^ 3 := by
          calc
            n = n * 1 := (Nat.mul_one n).symm
            _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n (Nat.one_le_pow 2 n hn_pos)
            _ = n ^ 3 := by ring
        omega
      exact acceptPathCount_eq_sum_sccUniverse M hn_lt
    have hpt_S : ∀ S ∈ sccUniverse M,
        let f_val := N_S S z
        let g_val := (if decide (1 ≤ N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0) +
          (if decide (2 ≤ N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0)
        (f_val = 0 ↔ g_val = 0) ∧ (f_val = 1 ↔ g_val = 1) := by
      intro S hS
      set z₀ := tailLen + 1 + off % M.sccGCD S
      have hgcd_pos : 1 ≤ M.sccGCD S := by
        simp only [sccUniverse, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact (M.sccGCD_bounds hS.2).1
      have hz₀_gt : tailLen < z₀ := by omega
      have h2n_lt_tail : ∀ k : ℕ, tailLen < k → 2 * n ^ 2 < k + n + 1 := by
        intro k hk
        dsimp only [tailLen] at hk
        rcases eq_or_lt_of_le hn_pos with h1 | hn2
        · rw [← h1] at hk ⊢
          omega
        · have hn2_le_3 : 2 * n ^ 2 ≤ n ^ 3 := by
            calc
              2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn2
              _ = n ^ 3 := by ring
          omega
      have hmod_zz₀ : z % M.sccGCD S = z₀ % M.sccGCD S := by
        have hzeq : z = tailLen + 1 + off := by omega
        rw [hzeq, show z₀ = tailLen + 1 + off % M.sccGCD S from rfl]
        simp [Nat.add_mod]
      have htri_c : ∀ c ∈ sigsOf S,
          ((sigFilter M z c).card = 0 ↔ (sigFilter M z₀ c).card = 0) ∧
          ((sigFilter M z c).card = 1 ↔ (sigFilter M z₀ c).card = 1) := by
        intro c hc
        simp only [sigsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hne_iff : (sigFilter M z c).Nonempty ↔ (sigFilter M z₀ c).Nonempty :=
          ⟨sigFilter_nonempty_of_mod_eq M c S hc (h2n_lt_tail z₀ hz₀_gt) hmod_zz₀,
           sigFilter_nonempty_of_mod_eq M c S hc (h2n_lt_tail z hz_gt) hmod_zz₀.symm⟩
        have hzero : (sigFilter M z c).card = 0 ↔ (sigFilter M z₀ c).card = 0 := by
          rw [Finset.card_eq_zero, Finset.card_eq_zero,
            ← Finset.not_nonempty_iff_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
          exact not_congr hne_iff
        have hcard_dichot : ∀ k : ℕ, tailLen < k →
            (∀ p ∈ sigFilter M k c, (M.sccBlocks p).length = c.1.val + 1) →
            ((∃ i : Fin (c.1.val + 1), HasBranchingInSCC M (c.2 i).1) ∨
             (∃ i₁ i₂ : Fin (c.1.val + 1), i₁ ≠ i₂ ∧
                (M.sccCycleLengths (c.2 i₁).1).Nonempty ∧
                (M.sccCycleLengths (c.2 i₂).1).Nonempty)) →
            (sigFilter M k c).card = 0 ∨ 2 ≤ (sigFilter M k c).card := by
          intro k hk _ hbad
          by_cases he : (sigFilter M k c).Nonempty
          · right
            obtain ⟨p, hp⟩ := he
            simp only [sigFilter, Finset.mem_filter] at hp
            have hp_acc := ((M.mem_acceptingWalks_iff k p).mp hp.1).1
            have hp_len : edgeLen p = k := by
              have := ((M.mem_acceptingWalks_iff k p).mp hp.1).2; unfold edgeLen; omega
            obtain ⟨hB, hflat⟩ := M.sccBlocks_isBlockChain hp_acc.1
            have hB_len : (M.sccBlocks p).length = c.1.val + 1 := by
              have := congrArg List.length hp.2
              simpa [blockSignature, sigOfCode] using this
            have h_meta_eq : ∀ i : Fin (c.1.val + 1),
                M.sccFinset
                    (blockHead M.start ((M.sccBlocks p)[i.val]'(by rw [hB_len]; exact i.isLt))) =
                  (c.2 i).1 := by
              intro i
              have hget := congrArg (fun xs => xs[i.val]?) hp.2
              have hi_lt : i.val < (M.sccBlocks p).length := by rw [hB_len]; exact i.isLt
              simp only [blockSignature, sigOfCode, List.getElem?_map,
                List.getElem?_eq_getElem hi_lt,
                List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.map_some,
                Option.some.injEq] at hget
              exact congrArg Prod.fst hget
            have hpair : ∃ B₁ B₂ : List (List Q), M.IsBlockChain B₁ ∧ M.IsBlockChain B₂ ∧
                M.blockSignature B₁ = M.blockSignature (M.sccBlocks p) ∧
                M.blockSignature B₂ = M.blockSignature (M.sccBlocks p) ∧
                edgeLen B₁.flatten = edgeLen (M.sccBlocks p).flatten ∧
                edgeLen B₂.flatten = edgeLen (M.sccBlocks p).flatten ∧
                B₁.flatten ≠ B₂.flatten := by
              have hz_fl : Fintype.card Q ^ 3 + 1 < edgeLen (M.sccBlocks p).flatten := by
                rw [hflat, hp_len]
                exact hk
              rcases hbad with ⟨i, hi_br⟩ | ⟨i₁, i₂, hne_i, hnt₁, hnt₂⟩
              · exact two_walks_of_branching_block M (M.sccBlocks p) hB hz_fl
                  ⟨i.val, by rw [hB_len]; exact i.isLt⟩
                  (by simp only [Fin.getElem_fin]; rw [h_meta_eq i]; exact hi_br)
              · exact two_walks_of_two_nontrivial M (M.sccBlocks p) hB hz_fl
                  ⟨i₁.val, by rw [hB_len]; exact i₁.isLt⟩ ⟨i₂.val, by rw [hB_len]; exact i₂.isLt⟩
                  (fun h => hne_i (Fin.ext (Fin.mk.inj h)))
                  (by simp only [Fin.getElem_fin]; rw [h_meta_eq i₁]; exact hnt₁)
                  (by simp only [Fin.getElem_fin]; rw [h_meta_eq i₂]; exact hnt₂)
            obtain ⟨B₁, B₂, hB₁, hB₂, hB₁_sig, hB₂_sig, hfl1, hfl2, hdiff⟩ := hpair
            rw [hflat, hp_len] at hfl1 hfl2
            have hacc₁ := blockSignature_eq_accepting hB hB₁ hB₁_sig.symm (hflat.symm ▸ hp_acc)
            have hacc₂ := blockSignature_eq_accepting hB hB₂ hB₂_sig.symm (hflat.symm ▸ hp_acc)
            have hl1 : B₁.flatten.length = k + 1 := by
              have := hacc₁.1.length_pos; unfold edgeLen at hfl1; omega
            have hl2 : B₂.flatten.length = k + 1 := by
              have := hacc₂.1.length_pos; unfold edgeLen at hfl2; omega
            have hm₁ : B₁.flatten ∈ sigFilter M k c := by
              simp only [sigFilter, Finset.mem_filter]
              exact ⟨(M.mem_acceptingWalks_iff k B₁.flatten).mpr ⟨hacc₁, hl1⟩,
                by rw [IsBlockChain.sccBlocks_flatten hB₁, hB₁_sig, hp.2]⟩
            have hm₂ : B₂.flatten ∈ sigFilter M k c := by
              simp only [sigFilter, Finset.mem_filter]
              exact ⟨(M.mem_acceptingWalks_iff k B₂.flatten).mpr ⟨hacc₂, hl2⟩,
                by rw [IsBlockChain.sccBlocks_flatten hB₂, hB₂_sig, hp.2]⟩
            exact Finset.one_lt_card.mpr ⟨B₁.flatten, hm₁, B₂.flatten, hm₂, hdiff⟩
          · left
            exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
        have hlen_prop : ∀ k : ℕ, ∀ p ∈ sigFilter M k c, (M.sccBlocks p).length = c.1.val + 1 := by
          intro k p hp
          simp only [sigFilter, Finset.mem_filter] at hp
          have := congrArg List.length hp.2
          simpa [blockSignature, sigOfCode] using this
        by_cases hbad : (∃ i : Fin (c.1.val + 1), HasBranchingInSCC M (c.2 i).1) ∨
            (∃ i₁ i₂ : Fin (c.1.val + 1), i₁ ≠ i₂ ∧
              (M.sccCycleLengths (c.2 i₁).1).Nonempty ∧
              (M.sccCycleLengths (c.2 i₂).1).Nonempty)
        · have hz_d := hcard_dichot z hz_gt (hlen_prop z) hbad
          have hz0_d := hcard_dichot z₀ hz₀_gt (hlen_prop z₀) hbad
          refine ⟨hzero, ?_⟩
          omega
        · have h_le1 : ∀ k : ℕ, (sigFilter M k c).card ≤ 1 := by
            intro k
            rw [Finset.card_le_one]
            intro p₁ hp₁ p₂ hp₂
            simp only [sigFilter, Finset.mem_filter] at hp₁ hp₂
            have h1_acc := ((M.mem_acceptingWalks_iff k p₁).mp hp₁.1).1
            have h2_acc := ((M.mem_acceptingWalks_iff k p₂).mp hp₂.1).1
            have hl1 : edgeLen p₁ = k := by
              have := ((M.mem_acceptingWalks_iff k p₁).mp hp₁.1).2; unfold edgeLen; omega
            have hl2 : edgeLen p₂ = k := by
              have := ((M.mem_acceptingWalks_iff k p₂).mp hp₂.1).2; unfold edgeLen; omega
            obtain ⟨hB₁, hfl₁⟩ := M.sccBlocks_isBlockChain h1_acc.1
            obtain ⟨hB₂, hfl₂⟩ := M.sccBlocks_isBlockChain h2_acc.1
            have hB₁_len : (M.sccBlocks p₁).length = c.1.val + 1 := hlen_prop k p₁ (by
              simp only [sigFilter, Finset.mem_filter]; exact hp₁)
            have hmeta₁ : ∀ i : Fin (M.sccBlocks p₁).length,
                M.sccFinset (blockHead M.start (M.sccBlocks p₁)[i.val]) =
                  (c.2 ⟨i.val, by rw [← hB₁_len]; exact i.isLt⟩).1 := by
              intro i
              have hget := congrArg (fun xs => xs[i.val]?) hp₁.2
              simp only [blockSignature, sigOfCode, List.getElem?_map,
                List.getElem?_eq_getElem i.isLt,
                List.getElem?_ofFn, (by rw [← hB₁_len]; exact i.isLt : i.val < c.1.val + 1),
                ↓reduceDIte, Option.map_some, Option.some.injEq] at hget
              exact congrArg Prod.fst hget
            rw [← hfl₁, ← hfl₂]
            refine walk_unique_of_single_det_scc M (M.sccBlocks p₁) (M.sccBlocks p₂) hB₁ hB₂
              (hp₁.2.trans hp₂.2.symm) (by rw [hfl₁, hfl₂, hl1, hl2]) ?_ ?_
            · intro i hi_nt hbr_i
              apply hbad
              left
              refine ⟨⟨i.val, by rw [← hB₁_len]; exact i.isLt⟩, ?_⟩
              rwa [← hmeta₁ i]
            · intro i₁ i₂ hne₁₂ hi₁ hi₂
              apply hbad
              right
              refine ⟨⟨i₁.val, by rw [← hB₁_len]; exact i₁.isLt⟩,
                ⟨i₂.val, by rw [← hB₁_len]; exact i₂.isLt⟩,
                fun h => hne₁₂ (Fin.ext (Fin.mk.inj h)), ?_, ?_⟩
              · rwa [← hmeta₁ i₁]
              · rwa [← hmeta₁ i₂]
          have hc1 := h_le1 z
          have hc2 := h_le1 z₀
          refine ⟨hzero, ?_⟩
          omega
      have htri_N := sum_trichotomy_invariant (sigsOf S) (fun c => (sigFilter M z c).card)
        (fun c => (sigFilter M z₀ c).card) htri_c
      change (N_S S z = 0 ↔ _) ∧ (N_S S z = 1 ↔ _)
      dsimp only [N_S]
      have h01 : ∀ m : ℕ,
          ((if decide (1 ≤ m) then 1 else 0) + (if decide (2 ≤ m) then 1 else 0) = 0 ↔ m = 0) ∧
          ((if decide (1 ≤ m) then 1 else 0) + (if decide (2 ≤ m) then 1 else 0) = 1 ↔ m = 1) := by
        intro m
        by_cases h1 : 1 ≤ m <;> by_cases h2 : 2 ≤ m <;> simp [h1, h2] <;> omega
      rw [htri_N.1, htri_N.2.1]
      exact ⟨(h01 _).1.symm, (h01 _).2.symm⟩
    have htri_all := sum_trichotomy_invariant (sccUniverse M) (fun S => N_S S z)
      (fun S =>
        (if decide (1 ≤ N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0) +
        (if decide (2 ≤ N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0))
      hpt_S
    rw [hC_sum, hM_sum]
    exact htri_all.2.1.symm

/-- **Unary NFA to Chrobak Normal Form (`tailLen = 2 * k^2`, cycle-length sum `≤ k`):**
Every `k`-state unary NFA (`k ≥ 1`, represented as `M : UnaryXNFA Q` with NFA acceptance
`0 < M.acceptPathCount z`) admits a `ChrobakNormalFormXNFA` with `tailLen = 2 * k^2`,
cycle-length sum at most `k`, and cycle lengths given by `M.sccGCD S` (`S ∈ sccUniverse M`). -/
theorem unaryNFA_to_chrobakNormalForm {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) :
    ∃ C : ChrobakNormalFormXNFA,
      C.tailLen = 2 * Fintype.card Q ^ 2 ∧
      (C.cycles.map ChrobakCycle.len).sum ≤ Fintype.card Q ∧
      (∀ c ∈ C.cycles, ∃ S ∈ sccUniverse M, c.len = M.sccGCD S) ∧
      (∀ z : ℕ, 0 < C.toUnaryXNFA.acceptPathCount z ↔ 0 < M.acceptPathCount z) := by
  classical
  set k := Fintype.card Q
  have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨M.start⟩
  set tailLen := 2 * k ^ 2
  let sigsOf : Finset Q → Finset (SigCode Q) := fun S =>
    Finset.univ.filter fun c => sigFirstNonTriv M c = some S
  let N_S : Finset Q → ℕ → ℕ := fun S z =>
    ∑ c ∈ sigsOf S, (sigFilter M z c).card
  let sccList := (sccUniverse M).toList
  have hS_pos : ∀ S ∈ sccList, 1 ≤ M.sccGCD S := by
    intro S hS
    rw [Finset.mem_toList] at hS
    simp only [sccUniverse, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact (M.sccGCD_bounds hS.2).1
  let mkA : (S : Finset Q) → 1 ≤ M.sccGCD S → ChrobakCycle := fun S hpos =>
    { len := M.sccGCD S
      len_pos := hpos
      accept := fun r => decide (0 < N_S S (tailLen + 1 + r.val)) }
  let cyclesA := sccList.pmap mkA hS_pos
  let C : ChrobakNormalFormXNFA :=
    { tailLen := tailLen
      tailAccept := fun i => decide (0 < M.acceptPathCount i.val)
      cycles := cyclesA }
  have hcyc_sum : (C.cycles.map ChrobakCycle.len).sum ≤ k := by
    have hmap : cyclesA.map ChrobakCycle.len = sccList.map M.sccGCD := by
      simp [cyclesA, List.map_pmap, mkA]
    change (cyclesA.map ChrobakCycle.len).sum ≤ k
    rw [hmap, finset_sum_toList_map]
    exact sccUniverse_gcd_sum_le M
  have hcyc_mem : ∀ c ∈ C.cycles, ∃ S ∈ sccUniverse M, c.len = M.sccGCD S := by
    intro c hc
    obtain ⟨S, hS, rfl⟩ := List.mem_pmap.mp hc
    exact ⟨S, (Finset.mem_toList).mp hS, rfl⟩
  refine ⟨C, rfl, hcyc_sum, hcyc_mem, fun z => ?_⟩
  by_cases hz : z ≤ tailLen
  · rw [C.acceptPathCount_tail hz]
    simp only [C, decide_eq_true_eq]
    split_ifs with hacc
    · exact ⟨fun _ => hacc, fun _ => Nat.zero_lt_one⟩
    · exact ⟨fun h => by simp at h, fun h => absurd h hacc⟩
  · have hz_gt : tailLen < z := by omega
    rw [C.acceptPathCount_cycle hz_gt]
    set off := z - (tailLen + 1)
    let cycleContrib : ChrobakCycle → ℕ := fun c =>
      if c.accept ⟨off % c.len, Nat.mod_lt _ c.len_pos⟩ then 1 else 0
    have hC_sum : (∑ idx : Fin C.cycles.length,
        if (C.cycles[idx]).accept ⟨off % (C.cycles[idx]).len, Nat.mod_lt _ (C.cycles[idx]).len_pos⟩
          then 1 else 0) =
        ∑ S ∈ sccUniverse M,
          if decide (0 < N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0 := by
      rw [← sum_map_getElem C.cycles cycleContrib]
      change (cyclesA.map cycleContrib).sum = _
      have hA_map : cyclesA.map cycleContrib =
          sccList.map (fun S => if decide (0 < N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0) := by
        simp [cyclesA, List.map_pmap, cycleContrib, mkA]
      rw [hA_map, finset_sum_toList_map]
    have hM_sum : M.acceptPathCount z = ∑ S ∈ sccUniverse M, N_S S z := by
      have hk_lt : k - 1 < z := by
        have : k ≤ 2 * k ^ 2 := by nlinarith
        omega
      exact acceptPathCount_eq_sum_sccUniverse M hk_lt
    have hiff : ∀ S ∈ sccUniverse M,
        ((if decide (0 < N_S S (tailLen + 1 + off % M.sccGCD S)) then 1 else 0) = 0 ↔
         N_S S z = 0) := by
      intro S hS
      set z₀ := tailLen + 1 + off % M.sccGCD S
      have hgcd_pos : 1 ≤ M.sccGCD S := by
        simp only [sccUniverse, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact (M.sccGCD_bounds hS.2).1
      have hmod_zz₀ : z % M.sccGCD S = z₀ % M.sccGCD S := by
        have hzeq : z = tailLen + 1 + off := by omega
        rw [hzeq, show z₀ = tailLen + 1 + off % M.sccGCD S from rfl]
        simp [Nat.add_mod]
      have hz₀_gt : 2 * k ^ 2 < z₀ + k + 1 := by omega
      have hz_gt' : 2 * k ^ 2 < z + k + 1 := by omega
      have hN_iff : N_S S z₀ = 0 ↔ N_S S z = 0 := by
        dsimp only [N_S]
        rw [Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
        constructor
        · intro h0 c hc
          simp only [sigsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rw [Finset.card_eq_zero]
          by_contra hne
          have hne0 := sigFilter_nonempty_of_mod_eq M c S hc hz₀_gt hmod_zz₀
            (Finset.nonempty_iff_ne_empty.mpr hne)
          have hcz := h0 c (by simp [sigsOf, hc])
          rw [Finset.card_eq_zero] at hcz
          exact (Finset.nonempty_iff_ne_empty.mp hne0) hcz
        · intro h0 c hc
          simp only [sigsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rw [Finset.card_eq_zero]
          by_contra hne
          have hne_z := sigFilter_nonempty_of_mod_eq M c S hc hz_gt' hmod_zz₀.symm
            (Finset.nonempty_iff_ne_empty.mpr hne)
          have hcz := h0 c (by simp [sigsOf, hc])
          rw [Finset.card_eq_zero] at hcz
          exact (Finset.nonempty_iff_ne_empty.mp hne_z) hcz
      rw [← hN_iff]
      by_cases h0 : N_S S z₀ = 0 <;> simp [h0]
    rw [hC_sum, hM_sum, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, ← not_iff_not, not_not, not_not,
      Finset.sum_eq_zero_iff, Finset.sum_eq_zero_iff]
    exact ⟨fun h S hS => (hiff S hS).mp (h S hS), fun h S hS => (hiff S hS).mpr (h S hS)⟩

/-! ## Section 3: Landau's Functions `F(n)` and `G(n)` and Pure-`ℕ` Bounds -/

-- Helper: `a` coprime to every `g i` (`i ∈ s`) is coprime to `∏ i ∈ s, g i`.
private theorem coprime_prod_right {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ) (a : ℕ) (hcop : ∀ i ∈ s, Nat.Coprime a (g i)) :
    Nat.Coprime a (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Nat.coprime_mul_iff_right]
      exact ⟨hcop x (Finset.mem_insert_self x s),
        ih fun i hi => hcop i (Finset.mem_insert_of_mem hi)⟩

-- Helper: product of pairwise coprime divisors dividing `M` divides `M`.
private theorem nat_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ) (M : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j))
    (hdvd : ∀ i ∈ s, g i ∣ M) : (∏ i ∈ s, g i) ∣ M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_cop : Nat.Coprime (g a) (∏ i ∈ s, g i) := coprime_prod_right s g (g a)
        fun i hi => hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          fun heq => ha (heq ▸ hi)
      exact ha_cop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
        (ih (fun i hi j hj hij =>
          hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
          fun i hi => hdvd i (Finset.mem_insert_of_mem hi))

-- Helper: product over a nonempty `Finset` with entries `≥ 2` is `≥ 2`.
private theorem two_le_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ) (hne : s.Nonempty) (hg : ∀ x ∈ s, 2 ≤ g x) : 2 ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha2 : 2 ≤ g a := hg a (Finset.mem_insert_self a s)
      by_cases hs : s.Nonempty
      · have := ih hs fun x hx => hg x (Finset.mem_insert_of_mem hx)
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simpa using ha2

-- Helper: in any nonempty `Finset` with entries `≥ 2`, the sum is at most the product.
private theorem finset_sum_le_prod_of_two_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ) (hne : s.Nonempty) (hg : ∀ x ∈ s, 2 ≤ g x) :
    (∑ x ∈ s, g x) ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      by_cases hs : s.Nonempty
      · have ha2 : 2 ≤ g a := hg a (Finset.mem_insert_self a s)
        have hih := ih hs fun x hx => hg x (Finset.mem_insert_of_mem hx)
        have hp2 := two_le_finset_prod s g hs fun x hx => hg x (Finset.mem_insert_of_mem hx)
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simp

-- Helper: if prime `p ∣ s.lcm g` (`g x ≠ 0`), some `x ∈ s` satisfies `p ^ v_p(s.lcm g) ∣ g x`.
private theorem exists_pow_factorization_lcm_dvd {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℕ) (hg_ne : ∀ x ∈ s, g x ≠ 0) (p : ℕ) (hp : Nat.Prime p)
    (hpd : p ∣ s.lcm g) : ∃ x ∈ s, p ^ ((s.lcm g).factorization p) ∣ g x := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.lcm_empty] at hpd
      exact False.elim (hp.not_dvd_one hpd)
  | @insert a s ha ih =>
      have ha_ne : g a ≠ 0 := hg_ne a (Finset.mem_insert_self a s)
      have hs_ne : ∀ x ∈ s, g x ≠ 0 := fun x hx => hg_ne x (Finset.mem_insert_of_mem hx)
      have hslcm_ne : s.lcm g ≠ 0 := Finset.lcm_ne_zero_iff.mpr hs_ne
      have hlcm_eq : GCDMonoid.lcm (g a) (s.lcm g) = Nat.lcm (g a) (s.lcm g) := rfl
      rw [Finset.lcm_insert, hlcm_eq] at hpd ⊢
      rw [Nat.factorization_lcm ha_ne hslcm_ne, Finsupp.sup_apply]
      rcases le_total ((g a).factorization p) ((s.lcm g).factorization p) with hle | hlt
      · rw [sup_eq_right.mpr hle]
        have hpos : 1 ≤ (s.lcm g).factorization p := by
          have h0 := hp.factorization_pos_of_dvd (Nat.lcm_ne_zero ha_ne hslcm_ne) hpd
          rwa [Nat.factorization_lcm ha_ne hslcm_ne, Finsupp.sup_apply,
            sup_eq_right.mpr hle] at h0
        have hps : p ∣ s.lcm g := by
          simpa [pow_one] using (hp.pow_dvd_iff_le_factorization hslcm_ne).mpr hpos
        obtain ⟨x, hx, hxd⟩ := ih hs_ne hps
        exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩
      · rw [sup_eq_left.mpr hlt]
        exact ⟨a, Finset.mem_insert_self a s,
          (hp.pow_dvd_iff_le_factorization ha_ne).mpr le_rfl⟩

/-- The finite set of `n`-tuples `f : Fin n → Fin (n + 1)` with coordinate sum `≤ n`. -/
def landauTupleSet (n : ℕ) : Finset (Fin n → Fin (n + 1)) :=
  Finset.univ.filter fun f => (∑ i : Fin n, (f i).val) ≤ n

/-- Computable Landau function `F(n)`: maximum LCM of positive integers whose sum is `≤ n`. -/
def landauF (n : ℕ) : ℕ :=
  max 1 ((landauTupleSet n).sup fun f => Finset.univ.lcm fun i : Fin n => max 1 (f i).val)

/-- `1 ≤ landauF n` for all `n`. -/
theorem one_le_landauF (n : ℕ) : 1 ≤ landauF n := le_max_left _ _

/-- `0 < landauF n` for all `n`. -/
theorem landauF_pos (n : ℕ) : 0 < landauF n := one_le_landauF n

/-- Any finite collection of positive integers summing to at most `n` has LCM `≤ landauF n`. -/
theorem finset_lcm_le_landauF {ι : Type*} [DecidableEq ι] (n : ℕ) (s : Finset ι)
    (g : ι → ℕ) (hg_pos : ∀ x ∈ s, 1 ≤ g x) (hg_sum : (∑ x ∈ s, g x) ≤ n) :
    s.lcm g ≤ landauF n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hs_empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans hg_sum
      have := hg_pos x hx
      omega
    rw [hs_empty, Finset.lcm_empty]
    exact one_le_landauF 0
  · have hm : s.card ≤ n := calc
      s.card = ∑ _x ∈ s, 1 := by simp
      _ ≤ ∑ x ∈ s, g x := Finset.sum_le_sum hg_pos
      _ ≤ n := hg_sum
    have hg_le : ∀ x ∈ s, g x ≤ n := fun x hx =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx).trans hg_sum
    let e : { x // x ∈ s } ≃ Fin s.card := s.equivFin
    let f : Fin n → Fin (n + 1) := fun i =>
      if h : i.val < s.card then
        ⟨g (e.symm ⟨i.val, h⟩).1, Nat.lt_succ_of_le (hg_le _ (e.symm ⟨i.val, h⟩).2)⟩
      else ⟨0, Nat.succ_pos _⟩
    have hf_sum : (∑ i : Fin n, (f i).val) ≤ n := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < s.card)]
      have h0 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.val < s.card), (f i).val) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hnot : ¬i.val < s.card := (Finset.mem_filter.mp hi).2
          simp [f, hnot]
      rw [h0, Nat.add_zero]
      have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < s.card), (f i).val) =
          ∑ j : Fin s.card, g (e.symm j).1 :=
        Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun a : Fin s.card => a.val) h))
          (fun j _ => ⟨⟨j.val, j.isLt.trans_le hm⟩, by simp, rfl⟩)
          (fun i hi => by simp [f, (Finset.mem_filter.mp hi).2])
      rw [h1, Fintype.sum_equiv e.symm _ (fun x : { x // x ∈ s } => g x.1) (fun _ => rfl),
        Finset.sum_coe_sort]
      exact hg_sum
    have hf_mem : f ∈ landauTupleSet n := by simpa [landauTupleSet] using hf_sum
    let obj : (Fin n → Fin (n + 1)) → ℕ :=
      fun g => Finset.univ.lcm fun i : Fin n => max 1 (g i).val
    let M := obj f
    have hM_pos : 0 < M :=
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => by omega)
    have hdvd : s.lcm g ∣ M := by
      refine Finset.lcm_dvd fun x hx => ?_
      let j : Fin s.card := e ⟨x, hx⟩
      let i : Fin n := ⟨j.val, j.isLt.trans_le hm⟩
      have heq : (e.symm ⟨i.val, j.isLt⟩).1 = x := by
        have : (⟨i.val, j.isLt⟩ : Fin s.card) = j := by ext; rfl
        rw [this]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
      have hfi : max 1 (f i).val = g x := by
        have hval : (f i).val = g x := by
          dsimp [f]
          split_ifs with hilt
          · exact congrArg g heq
          · exact absurd j.isLt hilt
        rw [hval]
        exact Nat.max_eq_right (hg_pos x hx)
      rw [← hfi]
      exact Finset.dvd_lcm (Finset.mem_univ i)
    have hM_le : M ≤ landauF n :=
      le_trans (Finset.le_sup (f := obj) hf_mem) (le_max_right _ _)
    exact (Nat.le_of_dvd hM_pos hdvd).trans hM_le

-- Helper: any subset `Q` of prime factors of an LCM in `landauTupleSet n` satisfies
-- `∑ p ∈ Q, p ^ M.factorization p ≤ n`.
private theorem sum_prime_powers_le_of_lcm {n : ℕ} {f : Fin n → Fin (n + 1)}
    (hf : f ∈ landauTupleSet n) :
    let M := Finset.univ.lcm fun i : Fin n => max 1 (f i).val
    ∀ Q ⊆ M.primeFactors, (∑ p ∈ Q, p ^ M.factorization p) ≤ n := by
  intro M Q hQM
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hM1 : M = 1 := by simp [M]
    have hQ0 : Q = ∅ := by simpa [hM1] using hQM
    simp [hQ0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hg_ne : ∀ i : Fin n, max 1 (f i).val ≠ 0 := fun i => by omega
  have hM_ne : M ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ => hg_ne i
  have hpick : ∀ p : Q, ∃ i : Fin n, p.1 ^ M.factorization p.1 ∣ max 1 (f i).val := fun p => by
    have hm := Nat.mem_primeFactors.mp (hQM p.2)
    obtain ⟨i, _, hi⟩ := exists_pow_factorization_lcm_dvd Finset.univ (fun i => max 1 (f i).val)
      (fun i _ => hg_ne i) p.1 hm.1 hm.2.1
    exact ⟨i, hi⟩
  let pick : ℕ → Fin n := fun p =>
    if hp : p ∈ Q then Classical.choose (hpick ⟨p, hp⟩) else ⟨0, hn_pos⟩
  have hpick_dvd : ∀ p ∈ Q, p ^ M.factorization p ∣ max 1 (f (pick p)).val := fun p hp => by
    simp only [pick, hp, ↓reduceDIte]
    exact Classical.choose_spec (hpick ⟨p, hp⟩)
  have hfb : (∑ i : Fin n, ∑ p ∈ Q with pick p = i, p ^ M.factorization p) =
      ∑ p ∈ Q, p ^ M.factorization p :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)
      (fun p => p ^ M.factorization p)
  rw [← hfb]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (Finset.mem_filter.mp hf).2
  let Qi := Q.filter fun p => pick p = i
  by_cases hne : Qi.Nonempty
  · have hQi_pow2 : ∀ p ∈ Qi, 2 ≤ p ^ M.factorization p := fun p hp => by
      have hpm := Nat.mem_primeFactors.mp (hQM (Finset.mem_filter.mp hp).1)
      have hexp : 1 ≤ M.factorization p := hpm.1.factorization_pos_of_dvd hM_ne hpm.2.1
      exact hpm.1.two_le.trans (Nat.le_self_pow (by omega) p)
    have hQi_cop : ∀ p₁ ∈ Qi, ∀ p₂ ∈ Qi, p₁ ≠ p₂ →
        Nat.Coprime (p₁ ^ M.factorization p₁) (p₂ ^ M.factorization p₂) := by
      intro p₁ hp₁ p₂ hp₂ hne12
      exact Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors (hQM (Finset.mem_filter.mp hp₁).1))
        (Nat.prime_of_mem_primeFactors (hQM (Finset.mem_filter.mp hp₂).1)) hne12
    have hQi_dvd : (∏ p ∈ Qi, p ^ M.factorization p) ∣ max 1 (f i).val :=
      nat_prod_dvd_of_coprime Qi (fun p => p ^ M.factorization p) (max 1 (f i).val) hQi_cop
        fun p hp => by
          have := hpick_dvd p (Finset.mem_filter.mp hp).1
          rwa [(Finset.mem_filter.mp hp).2] at this
    have hfi_ge2 : 2 ≤ max 1 (f i).val := by
      obtain ⟨p₀, hp₀⟩ := hne
      have hd0 := hpick_dvd p₀ (Finset.mem_filter.mp hp₀).1
      rw [(Finset.mem_filter.mp hp₀).2] at hd0
      exact (hQi_pow2 p₀ hp₀).trans (Nat.le_of_dvd (by omega) hd0)
    have hfi_eq : max 1 (f i).val = (f i).val := by omega
    calc
      ∑ p ∈ Qi, p ^ M.factorization p ≤ ∏ p ∈ Qi, p ^ M.factorization p :=
        finset_sum_le_prod_of_two_le Qi _ hne hQi_pow2
      _ ≤ max 1 (f i).val := Nat.le_of_dvd (by omega) hQi_dvd
      _ = (f i).val := hfi_eq
  · have h_empty : Qi = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [Qi, h_empty]

/-- `landauF n` is attained as the product of pairwise coprime prime powers (`≥ 2`) summing
to at most `n` (empty set when `landauF n = 1`). -/
theorem landauF_attained_coprime (n : ℕ) :
    ∃ S : Finset ℕ, (∀ a ∈ S, 2 ≤ a) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime a b) ∧
      (∑ a ∈ S, a ≤ n) ∧ (∏ a ∈ S, a) = landauF n := by
  by_cases h1 : landauF n = 1
  · exact ⟨∅, by simp, by simp, by simp, by simp [h1]⟩
  · have hne : (landauTupleSet n).Nonempty := ⟨fun _ => 0, by simp [landauTupleSet]⟩
    let obj : (Fin n → Fin (n + 1)) → ℕ :=
      fun g => Finset.univ.lcm fun i : Fin n => max 1 (g i).val
    obtain ⟨f, hf, hsup⟩ := Finset.exists_mem_eq_sup (landauTupleSet n) hne obj
    let M := obj f
    have hM_eq : landauF n = M := by
      unfold landauF
      change max 1 ((landauTupleSet n).sup obj) = obj f
      rw [hsup]
      refine Nat.max_eq_right ?_
      by_contra hlt
      have h0 : obj f = 0 := by omega
      have h0' : landauF n = 1 := by
        unfold landauF
        change max 1 ((landauTupleSet n).sup obj) = 1
        rw [hsup, h0]
        rfl
      exact h1 h0'
    have hM_ne : M ≠ 0 := by rw [← hM_eq]; exact (landauF_pos n).ne'
    let S := M.primeFactors.image fun p => p ^ M.factorization p
    have hinj : ∀ p₁ ∈ M.primeFactors, ∀ p₂ ∈ M.primeFactors,
        p₁ ^ M.factorization p₁ = p₂ ^ M.factorization p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1' := Nat.mem_primeFactors.mp hp₁
      have h2' := Nat.mem_primeFactors.mp hp₂
      have he1 := (h1'.1.factorization_pos_of_dvd hM_ne h1'.2.1).ne'
      have hp1_dvd : p₁ ∣ p₂ ^ M.factorization p₂ := by rw [← heq]; exact dvd_pow_self p₁ he1
      exact Nat.prime_eq_prime_of_dvd_pow h1'.1 h2'.1 hp1_dvd
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      have hpm := Nat.mem_primeFactors.mp hp
      exact hpm.1.two_le.trans (Nat.le_self_pow (hpm.1.factorization_pos_of_dvd hM_ne hpm.2.1).ne' p)
    · intro a ha b hb hab
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hb
      exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp₁)
        (Nat.prime_of_mem_primeFactors hp₂) (fun h => hab (by subst h; rfl))
    · rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ => hinj p₁ hp₁ p₂ hp₂)]
      exact sum_prime_powers_le_of_lcm hf M.primeFactors Finset.Subset.rfl
    · rw [Finset.prod_image (fun p₁ hp₁ p₂ hp₂ => hinj p₁ hp₁ p₂ hp₂), ← Nat.support_factorization M]
      exact (Nat.prod_factorization_pow_eq_self hM_ne).trans hM_eq.symm

/-- The `i`-th prime number (`0`-indexed: `nthPrime 0 = 2`, `nthPrime 1 = 3`, ...). -/
noncomputable def nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- Every `nthPrime i` is prime. -/
theorem nthPrime_prime (i : ℕ) : (nthPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

/-- `nthPrime` is strictly increasing. -/
theorem nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Distinct prime indices yield coprime primes. -/
theorem nthPrime_coprime {i j : ℕ} (hij : i ≠ j) : Nat.Coprime (nthPrime i) (nthPrime j) :=
  (Nat.coprime_primes (nthPrime_prime i) (nthPrime_prime j)).mpr
    (nthPrime_strictMono.injective.ne hij)

/-- Length of the longest initial prime prefix whose sum is at most `n`. -/
noncomputable def landauGPrefixLen (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun r => (∑ i ∈ Finset.range r, nthPrime i) ≤ n).sup id

/-- Primorial lower bound `G(n) = ∏_{i < r} p_i` where `∑_{i < r} p_i ≤ n`. -/
noncomputable def landauG (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (landauGPrefixLen n), nthPrime i

/-- Properties of `landauGPrefixLen`: length `≤ n` and sum of primes `≤ n`. -/
theorem landauGPrefixLen_spec (n : ℕ) :
    landauGPrefixLen n ≤ n ∧ (∑ i ∈ Finset.range (landauGPrefixLen n), nthPrime i) ≤ n := by
  let S := (Finset.range (n + 1)).filter fun r => (∑ i ∈ Finset.range r, nthPrime i) ≤ n
  obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup S ⟨0, by simp [S]⟩ id
  have hr' := Finset.mem_filter.mp hr
  have heq : landauGPrefixLen n = r := by simpa [landauGPrefixLen, S] using hsup
  rw [heq]
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'.1), hr'.2⟩

/-- `0 < landauG n` for all `n`. -/
theorem landauG_pos (n : ℕ) : 0 < landauG n :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (nthPrime_prime i).ne_zero)

/-- For every `n`, `landauG n ≤ landauF n`. -/
theorem landauG_le_landauF (n : ℕ) : landauG n ≤ landauF n := by
  let r := landauGPrefixLen n
  let M := (Finset.range r).lcm nthPrime
  have hG_dvd_M : landauG n ∣ M :=
    nat_prod_dvd_of_coprime (Finset.range r) nthPrime M
      (fun i _ j _ hij => nthPrime_coprime hij) fun i hi => Finset.dvd_lcm hi
  have hM_pos : 0 < M :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (nthPrime_prime i).ne_zero)
  exact (Nat.le_of_dvd hM_pos hG_dvd_M).trans
    (finset_lcm_le_landauF n (Finset.range r) nthPrime (fun i _ => (nthPrime_prime i).one_le)
      (landauGPrefixLen_spec n).2)

/-! ## Section 4: Determinization, Conversion, and Lower Bounds (`Thm 3`, `Prop 5`, `Thm 4`, `Prop 7`) -/

/-- Determinizes a `ChrobakNormalFormXNFA` modulo a common multiple `L` of all cycle lengths,
producing a `UnaryDFA` on `C.tailLen + 1 + L` states. When `exactOne = true` it accepts the XNFA
language (`acceptPathCount = 1`); when `exactOne = false` it accepts the NFA language
(`0 < acceptPathCount`). -/
def determinizeChrobak (C : ChrobakNormalFormXNFA) (L : ℕ) (hL : 0 < L)
    (_hdvd : ∀ c ∈ C.cycles, c.len ∣ L) (exactOne : Bool) :
    UnaryDFA (Fin (C.tailLen + 1) ⊕ Fin L) where
  start := Sum.inl ⟨0, Nat.succ_pos _⟩
  step q :=
    match q with
    | Sum.inl i =>
        if h : i.val < C.tailLen then Sum.inl ⟨i.val + 1, by omega⟩
        else Sum.inr ⟨0, hL⟩
    | Sum.inr r => Sum.inr ⟨(r.val + 1) % L, Nat.mod_lt _ hL⟩
  accept q :=
    match q with
    | Sum.inl i => C.tailAccept i
    | Sum.inr r =>
        let cnt := (C.cycles.map fun c =>
          if c.accept ⟨r.val % c.len, Nat.mod_lt _ c.len_pos⟩ then 1 else 0).sum
        if exactOne then decide (cnt = 1) else decide (0 < cnt)

/-- Exact state count of `determinizeChrobak`. -/
theorem determinizeChrobak_card (C : ChrobakNormalFormXNFA) (L : ℕ) (_hL : 0 < L) :
    Fintype.card (Fin (C.tailLen + 1) ⊕ Fin L) = C.tailLen + 1 + L := by
  simp [Fintype.card_sum]

-- Helper: running `determinizeChrobak` along the tail for `k` steps (`a + k ≤ C.tailLen`).
private theorem determinizeChrobak_evalFrom_tail (C : ChrobakNormalFormXNFA) (L : ℕ)
    (hL : 0 < L) (hdvd : ∀ c ∈ C.cycles, c.len ∣ L) (exactOne : Bool)
    (a k : ℕ) (hk : a + k ≤ C.tailLen) :
    (determinizeChrobak C L hL hdvd exactOne).evalFrom
      (Sum.inl ⟨a, by omega⟩) k = Sum.inl ⟨a + k, by omega⟩ := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
      rw [UnaryDFA.evalFrom]
      have hlt : a < C.tailLen := by omega
      have hstep : (determinizeChrobak C L hL hdvd exactOne).step (Sum.inl ⟨a, by omega⟩) =
          Sum.inl ⟨a + 1, by omega⟩ := by
        simp [determinizeChrobak, hlt]
      rw [hstep]
      have hrec := ih (a + 1) (by omega)
      refine hrec.trans (congrArg Sum.inl (Fin.ext ?_))
      dsimp
      omega

-- Helper: running `determinizeChrobak` inside the `L`-cycle for `k` steps.
private theorem determinizeChrobak_evalFrom_cycle (C : ChrobakNormalFormXNFA) (L : ℕ)
    (hL : 0 < L) (hdvd : ∀ c ∈ C.cycles, c.len ∣ L) (exactOne : Bool)
    (r : Fin L) (k : ℕ) :
    (determinizeChrobak C L hL hdvd exactOne).evalFrom (Sum.inr r) k =
      Sum.inr ⟨(r.val + k) % L, Nat.mod_lt _ hL⟩ := by
  induction k generalizing r with
  | zero =>
      simp [UnaryDFA.evalFrom, Nat.mod_eq_of_lt r.isLt]
  | succ k ih =>
      rw [UnaryDFA.evalFrom]
      have hstep : (determinizeChrobak C L hL hdvd exactOne).step (Sum.inr r) =
          Sum.inr ⟨(r.val + 1) % L, Nat.mod_lt _ hL⟩ := rfl
      rw [hstep, ih]
      congr 1
      ext
      simp only [Nat.mod_add_mod]
      congr 1
      omega

/-- Exact acceptance equivalence for `determinizeChrobak`: matches XNFA acceptance when
`exactOne = true` and NFA acceptance when `exactOne = false`. -/
theorem determinizeChrobak_acceptsLen (C : ChrobakNormalFormXNFA) (L : ℕ)
    (hL : 0 < L) (hdvd : ∀ c ∈ C.cycles, c.len ∣ L) (exactOne : Bool) (z : ℕ) :
    (determinizeChrobak C L hL hdvd exactOne).acceptsLen z =
      if exactOne then C.toUnaryXNFA.acceptsLen z else C.toUnaryXNFA.nfaAcceptsLen z := by
  let D := determinizeChrobak C L hL hdvd exactOne
  unfold UnaryDFA.acceptsLen UnaryDFA.eval UnaryXNFA.acceptsLen UnaryXNFA.nfaAcceptsLen
  by_cases hz : z ≤ C.tailLen
  · have hev : D.evalFrom D.start z = Sum.inl ⟨z, Nat.lt_succ_of_le hz⟩ := by
      simpa [D, determinizeChrobak] using
        determinizeChrobak_evalFrom_tail C L hL hdvd exactOne 0 z (by omega)
    rw [hev, C.acceptPathCount_tail hz]
    change C.tailAccept ⟨z, Nat.lt_succ_of_le hz⟩ = _
    cases exactOne <;> cases C.tailAccept ⟨z, Nat.lt_succ_of_le hz⟩ <;> decide
  · have hz_gt : C.tailLen < z := by omega
    let off := z - (C.tailLen + 1)
    have hsplit : z = C.tailLen + (1 + off) := by omega
    have hev_tail : D.evalFrom D.start C.tailLen = Sum.inl ⟨C.tailLen, Nat.lt_succ_self _⟩ := by
      simpa [D, determinizeChrobak] using
        determinizeChrobak_evalFrom_tail C L hL hdvd exactOne 0 C.tailLen (by omega)
    have hev_enter : D.evalFrom (Sum.inl ⟨C.tailLen, Nat.lt_succ_self _⟩) 1 = Sum.inr ⟨0, hL⟩ := by
      change D.evalFrom (D.step (Sum.inl ⟨C.tailLen, Nat.lt_succ_self _⟩)) 0 = _
      simp [D, determinizeChrobak, UnaryDFA.evalFrom]
    have hev : D.evalFrom D.start z = Sum.inr ⟨off % L, Nat.mod_lt _ hL⟩ := by
      rw [hsplit, UnaryDFA.evalFrom_add, hev_tail, UnaryDFA.evalFrom_add, hev_enter,
        determinizeChrobak_evalFrom_cycle]
      simp
    rw [hev, C.acceptPathCount_cycle hz_gt]
    let fC : ChrobakCycle → ℕ := fun c =>
      if c.accept ⟨off % c.len, Nat.mod_lt _ c.len_pos⟩ then 1 else 0
    have hcnt : (C.cycles.map fun c =>
        if c.accept ⟨(off % L) % c.len, Nat.mod_lt _ c.len_pos⟩ then 1 else 0).sum =
        ∑ idx : Fin C.cycles.length,
          if (C.cycles[idx]).accept ⟨off % (C.cycles[idx]).len,
            Nat.mod_lt _ (C.cycles[idx]).len_pos⟩ then 1 else 0 := by
      have hmap : (C.cycles.map fun c =>
          if c.accept ⟨(off % L) % c.len, Nat.mod_lt _ c.len_pos⟩ then 1 else 0) =
          C.cycles.map fC := by
        refine List.map_congr_left fun c hc => ?_
        have hmod : (off % L) % c.len = off % c.len := Nat.mod_mod_of_dvd off (hdvd c hc)
        have hfin : (⟨(off % L) % c.len, Nat.mod_lt _ c.len_pos⟩ : Fin c.len) =
            ⟨off % c.len, Nat.mod_lt _ c.len_pos⟩ := Fin.ext hmod
        dsimp only [fC]
        rw [hfin]
      rw [hmap, ← sum_map_getElem C.cycles fC]
    change (if exactOne then decide (_ = 1) else decide (0 < _)) = _
    rw [hcnt]

-- Helper: common cycle LCM `L := (sccUniverse M).lcm M.sccGCD` has `0 < L`, divides every
-- cycle length in `C.cycles`, and satisfies `L ≤ landauF (Fintype.card Q)`.
private theorem sccUniverse_lcm_spec {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) (C : ChrobakNormalFormXNFA)
    (hmem : ∀ c ∈ C.cycles, ∃ S ∈ sccUniverse M, c.len = M.sccGCD S) :
    let L := (sccUniverse M).lcm M.sccGCD
    0 < L ∧ (∀ c ∈ C.cycles, c.len ∣ L) ∧ L ≤ landauF (Fintype.card Q) := by
  intro L
  have hpos : ∀ S ∈ sccUniverse M, 1 ≤ M.sccGCD S := fun S hS => by
    simp only [sccUniverse, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact (M.sccGCD_bounds hS.2).1
  refine ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun S hS => by
      have := hpos S hS; omega),
    fun c hc => ?_,
    finset_lcm_le_landauF (Fintype.card Q) (sccUniverse M) M.sccGCD hpos (sccUniverse_gcd_sum_le M)⟩
  obtain ⟨S, hS, hcl⟩ := hmem c hc
  rw [hcl]
  exact Finset.dvd_lcm hS

/-- **Theorem 3 (KutribMW24):** Every `n`-state unary XNFA (`n ≥ 1`) has an equivalent
unary DFA with at most `n^3 + 2 + landauF n` states. -/
theorem unaryXNFA_determinization_theorem3 {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) :
    ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (D : UnaryDFA Q'),
      Fintype.card Q' ≤ Fintype.card Q ^ 3 + 2 + landauF (Fintype.card Q) ∧
        ∀ z : ℕ, D.acceptsLen z = M.acceptsLen z := by
  obtain ⟨C, htail, _, hmem, heq⟩ := unaryXNFA_to_chrobakNormalForm M
  obtain ⟨hL_pos, hL_dvd, hL_le⟩ := sccUniverse_lcm_spec M C hmem
  let L := (sccUniverse M).lcm M.sccGCD
  refine ⟨Fin (C.tailLen + 1) ⊕ Fin L, inferInstance, inferInstance,
    determinizeChrobak C L hL_pos hL_dvd true, ?_, fun z => ?_⟩
  · rw [determinizeChrobak_card C L hL_pos, htail]
    omega
  · rw [determinizeChrobak_acceptsLen C L hL_pos hL_dvd true z]
    simp only [ite_true, UnaryXNFA.acceptsLen, decide_eq_decide]
    exact heq z

/-- **Proposition 5 (KutribMW24):** Every `n`-state unary XNFA has an equivalent unary NFA
with at most `n^3 + 2 + landauF n` states. -/
theorem unaryXNFA_to_nfa_prop5 {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) :
    ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (N : UnaryXNFA Q'),
      Fintype.card Q' ≤ Fintype.card Q ^ 3 + 2 + landauF (Fintype.card Q) ∧
        ∀ z : ℕ, N.nfaAcceptsLen z = M.acceptsLen z := by
  obtain ⟨Q', hF, hD, D, hcard, hacc⟩ := unaryXNFA_determinization_theorem3 M
  exact ⟨Q', hF, hD, D.toUnaryXNFA, hcard, fun z => (D.toUnaryXNFA_acceptsLen z).2.trans (hacc z)⟩

/-- **Proposition 7 (KutribMW24):** Every `n`-state unary NFA has an equivalent unary XNFA
with at most `2 * n^2 + 1 + landauF n` states. -/
theorem unaryNFA_to_xnfa_prop7 {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : UnaryXNFA Q) :
    ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (M' : UnaryXNFA Q'),
      Fintype.card Q' ≤ 2 * Fintype.card Q ^ 2 + 1 + landauF (Fintype.card Q) ∧
        ∀ z : ℕ, M'.acceptsLen z = M.nfaAcceptsLen z := by
  obtain ⟨C, htail, _, hmem, heq⟩ := unaryNFA_to_chrobakNormalForm M
  obtain ⟨hL_pos, hL_dvd, hL_le⟩ := sccUniverse_lcm_spec M C hmem
  let L := (sccUniverse M).lcm M.sccGCD
  let D := determinizeChrobak C L hL_pos hL_dvd false
  refine ⟨Fin (C.tailLen + 1) ⊕ Fin L, inferInstance, inferInstance, D.toUnaryXNFA, ?_, fun z => ?_⟩
  · rw [determinizeChrobak_card C L hL_pos, htail]
    omega
  · rw [(D.toUnaryXNFA_acceptsLen z).1, determinizeChrobak_acceptsLen C L hL_pos hL_dvd false z]
    simp only [Bool.false_eq_true, ↓reduceIte, UnaryXNFA.nfaAcceptsLen, decide_eq_decide]
    exact heq z

end PNP.KutribMW24UnaryXNFADeterminizationCore
