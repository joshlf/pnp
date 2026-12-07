/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Log
import PNP.CK96WordAndPHModelCore

/-!
# Chang–Kadin (1996) Core: Relativized Boolean Hierarchy, Nested Chains, and `⌈log₂(k + 1)⌉` Search

This module formalizes the relativized Boolean hierarchy `BH_k(C)` over any closed complexity
class `C`, proves equivalence with the decreasing nested chain normal form, establishes the
logarithmic bounded-query upper bound `BH_k(C) ⊆ P^{C[⌈log₂(k + 1)⌉]}` via an explicit
adaptive binary-search program, and constructs paddable `≤_m^p`-complete languages `canonSAT`,
`canonBL k`, and `canonCoBL k` for the formalization of Richard Chang and Jim Kadin,
*"The Boolean Hierarchy and the Polynomial Hierarchy: A Closer Connection"*, *SIAM Journal on
Computing* **25**(2):340–354 (1996), `doi:10.1137/s0097539790178069`.

## Contents

1. **Relativized Boolean Hierarchy `InBH C k` & Nested Chain Normal Form (Section 1):**
   Defines `InBH C k` (inductive alternating differences and unions), `InCoBH C k`,
   `chainCount`, and `InBHNested C k` (parity of a decreasing chain `C_0 ⊇ ... ⊇ C_{k-1}` in `C`),
   and proves their exact equivalence `inBH_iff_inBHNested` for every `ClosedBoolClass C`.
2. **Logarithmic Bounded-Query Binary Search (`ck96_bh_in_bounded_log_queries`, Section 2):**
   Constructs `taggedUnionOracle Cs ∈ C` and an explicit adaptive binary-search program
   `mkBinSearchProg`, proving `InBH C k ⊆ InPBoundedQuery C (Nat.clog 2 (k + 1))` for every
   `ClosedBoolClass C` and `k ≥ 1`. Specializes to `InNP` and `InSigmaP 2` and proves
   `InBH (InSigmaP 2) k ⊆ P^{Σ_2^P[⌈log₂(k + 1)⌉]} ⊆ Δ_3^P` and `InBH (InSigmaP 2) k ⊆ Σ_3^P ∩ Π_3^P`.
3. **Universal Paddable `NP`-Complete Language `canonSAT` and Complete `BH_k` Languages
   (Section 3):**
   Defines `canonSAT` via `runCodeVal` with polynomial-time length padding `padCanonSAT`,
   proves `canonSAT_inNP` and `canonSAT_hard_for_inNP`, and defines the canonical `≤_m^p`-complete
   languages `canonBL k` (for `InBH InNP k`) and `canonCoBL k` (for `InCoBH InNP k`).
-/

set_option autoImplicit false

namespace PNP.CK96

/-! ## Section 1: Relativized Boolean Hierarchy `InBH C k` and Nested Chain Normal Form -/

/-- The `k`-th level of the Boolean Hierarchy `BH_k(C)` over a base class `C`:
- `InBH C 0`: empty language only (`constFalseLang`),
- `InBH C 1`: `C`,
- `InBH C (2j)`: `{ A \ B | A ∈ InBH C (2j - 1), B ∈ C }`,
- `InBH C (2j + 1)`: `{ A ∪ B | A ∈ InBH C (2j), B ∈ C }`. -/
def InBH (C : CompClass) : Nat → CompClass
  | 0 => fun L => ∀ x, L x = false
  | 1 => C
  | k + 2 =>
      if (k + 2) % 2 = 0 then
        fun L => ∃ A B : Lang, InBH C (k + 1) A ∧ C B ∧ ∀ x, L x = diffLang A B x
      else
        fun L => ∃ A B : Lang, InBH C (k + 1) A ∧ C B ∧ ∀ x, L x = unionLang A B x

/-- Complement level `co-BH_k(C)`. -/
def InCoBH (C : CompClass) (k : Nat) : CompClass := CoClass (InBH C k)

/-- Count of indices `i : Fin k` where `Cs i x = true`. -/
def chainCount {k : Nat} (Cs : Fin k → Lang) (x : Word) : Nat :=
  (Finset.univ.filter fun i : Fin k => Cs i x = true).card

/-- Nested decreasing chain normal form for `BH_k(C)`: there exist `C_0 ⊇ C_1 ⊇ ... ⊇ C_{k-1}`
in `C` such that `L x = decide (chainCount Cs x % 2 = 1)`. -/
def InBHNested (C : CompClass) (k : Nat) (L : Lang) : Prop :=
  ∃ Cs : Fin k → Lang,
    (∀ i : Fin k, C (Cs i)) ∧
    (∀ i j : Fin k, i ≤ j → ∀ x : Word, Cs j x = true → Cs i x = true) ∧
    (∀ x : Word, L x = decide (chainCount Cs x % 2 = 1))

/-- Exact threshold characterization of a decreasing chain: `Cs i x = true ↔ i.1 < chainCount Cs x`. -/
theorem chainCount_iff_lt {k : Nat} {Cs : Fin k → Lang}
    (hmono : ∀ i j : Fin k, i ≤ j → ∀ x, Cs j x = true → Cs i x = true) (x : Word) (i : Fin k) :
    Cs i x = true ↔ i.1 < chainCount Cs x := by
  let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k => Cs j x = true
  have hS : ∀ j : Fin k, j ∈ S ↔ Cs j x = true := by intro j; simp [S]
  have hdown : ∀ a b : Fin k, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb =>
    (hS a).mpr (hmono a b hab x ((hS b).mp hb))
  have hEq : S = Finset.univ.filter fun j : Fin k => j.1 < S.card := by
    have hsub : ∀ j : Fin k, j ∉ S → S.card ≤ j.1 := by
      intro j hj
      have hs : S ⊆ Finset.univ.filter fun m : Fin k => m.1 < j.1 := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hj (hdown j m (Nat.le_of_not_lt hge) hm)
      calc S.card
          ≤ (Finset.univ.filter fun m : Fin k => m.1 < j.1).card := Finset.card_le_card hs
        _ = j.1 := by
            have hcard : (Finset.univ.filter fun m : Fin k => m.1 < j.1).card =
                (Finset.range j.1).card := by
              refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
              · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                exact Finset.mem_range.mpr hm
              · intro m₁ _ m₂ _ h; exact Fin.ext h
              · intro b hb; rw [Finset.mem_range] at hb
                refine ⟨⟨b, lt_trans hb j.2⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hb
            simpa using hcard
    have hsup : ∀ j : Fin k, j ∈ S → j.1 < S.card := by
      intro j hj
      have hs : (Finset.univ.filter fun m : Fin k => m.1 ≤ j.1) ⊆ S := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hdown m j hm hj
      have hcard : (Finset.univ.filter fun m : Fin k => m.1 ≤ j.1).card = j.1 + 1 := by
        have hc : (Finset.univ.filter fun m : Fin k => m.1 ≤ j.1).card =
            (Finset.range (j.1 + 1)).card := by
          refine Finset.card_bij (fun m _ => m.1) ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
          · intro m₁ _ m₂ _ h; exact Fin.ext h
          · intro b hb; rw [Finset.mem_range] at hb
            have hblt : b < k := by have := j.2; omega
            exact ⟨⟨b, hblt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
        simpa using hc
      have := Finset.card_le_card hs
      omega
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact hsup j
    · intro hlt; by_contra hj; have := hsub j hj; omega
  rw [← hS i, hEq]
  simp [chainCount, S]

/-- `chainCount` of `Fin (k + 1)` splits into the first `k` coordinates plus the last coordinate. -/
theorem chainCount_snoc {k : Nat} (Cs : Fin (k + 1) → Lang) (x : Word) :
    chainCount Cs x =
      chainCount (fun i : Fin k => Cs i.castSucc) x + if Cs (Fin.last k) x = true then 1 else 0 := by
  unfold chainCount
  let S := Finset.univ.filter fun i : Fin (k + 1) => Cs i x = true
  let S' := Finset.univ.filter fun i : Fin k => Cs i.castSucc x = true
  have hdisj : Fin.last k ∉ S'.image Fin.castSucc := by
    simp only [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have := congrArg Fin.val hi
    simp only [Fin.val_castSucc, Fin.val_last] at this; omega
  have hcard : S.card = (S'.image Fin.castSucc).card + if Cs (Fin.last k) x = true then 1 else 0 := by
    by_cases hlast : Cs (Fin.last k) x = true
    · have hEq : S = insert (Fin.last k) (S'.image Fin.castSucc) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_image, S, S', Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · intro hj
          by_cases hje : j = Fin.last k
          · exact Or.inl hje
          · refine Or.inr ⟨⟨j.1, by have := j.2; have : j.1 ≠ k := fun h => hje (Fin.ext h); omega⟩,
              by simpa using hj, Fin.ext rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact hlast
          · exact hi
      rw [hEq, Finset.card_insert_of_notMem hdisj]; simp [hlast]
    · have hEq : S = S'.image Fin.castSucc := by
        ext j
        simp only [Finset.mem_image, S, S', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          have hje : j ≠ Fin.last k := fun he => hlast (he ▸ hj)
          exact ⟨⟨j.1, by have := j.2; have : j.1 ≠ k := fun h => hje (Fin.ext h); omega⟩,
            by simpa using hj, Fin.ext rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact hi
      rw [hEq]; simp [hlast]
  rw [Finset.card_image_of_injective S' (Fin.castSucc_injective k)] at hcard
  exact hcard

/-- Every `InBHNested C k` language belongs to `InBH C k` (for `k ≥ 1`). -/
theorem inBHNested_imp_inBH {C : CompClass} :
    ∀ {k : Nat}, 1 ≤ k → ∀ {L : Lang}, InBHNested C k L → InBH C k L := by
  intro k
  induction k with
  | zero => intro h; cases h
  | succ k ih =>
      cases k with
      | zero =>
          intro _ L ⟨Cs, hCs, _, hspec⟩
          have hEq : L = Cs 0 := by
            funext x; rw [hspec x]
            have h0 := chainCount_snoc (k := 0) Cs x
            have hnil : chainCount (fun i : Fin 0 => Cs i.castSucc) x = 0 := by simp [chainCount]
            rw [h0, hnil]
            cases h : Cs 0 x <;> simp [h]
          simpa [InBH, hEq] using hCs 0
      | succ m =>
          intro _ L ⟨Cs, hCs, hmono, hspec⟩
          let Ds : Fin (m + 1) → Lang := fun i => Cs i.castSucc
          let A : Lang := fun x => decide (chainCount Ds x % 2 = 1)
          have hA : InBH C (m + 1) A := ih (Nat.succ_pos m)
            ⟨Ds, fun i => hCs i.castSucc, fun i j hij x h => hmono i.castSucc j.castSucc hij x h,
              fun _ => rfl⟩
          have hB : C (Cs (Fin.last (m + 1))) := hCs (Fin.last (m + 1))
          have hAllTrue : ∀ x, Cs (Fin.last (m + 1)) x = true → chainCount Ds x = m + 1 := by
            intro x hlast
            have hEq : (Finset.univ.filter fun i : Fin (m + 1) => Ds i x = true) = Finset.univ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Ds]
              exact hmono i.castSucc (Fin.last (m + 1)) (Nat.le_of_lt i.2) x hlast
            simp [chainCount, hEq]
          simp only [InBH]
          split_ifs with heven
          · refine ⟨A, Cs (Fin.last (m + 1)), hA, hB, fun x => ?_⟩
            rw [hspec x, chainCount_snoc Cs x]
            by_cases hlast : Cs (Fin.last (m + 1)) x = true
            · have hfull := hAllTrue x hlast
              simp only [diffLang, hlast, Bool.not_true, Bool.and_false, ↓reduceIte,
                show chainCount (fun i : Fin (m + 1) => Cs i.castSucc) x = m + 1 from hfull]
              simp [show (m + 1 + 1) % 2 ≠ 1 by omega]
            · have hlf : Cs (Fin.last (m + 1)) x = false := by
                cases h : Cs (Fin.last (m + 1)) x <;> simp_all
              simp [diffLang, hlf, A, Ds]
          · refine ⟨A, Cs (Fin.last (m + 1)), hA, hB, fun x => ?_⟩
            rw [hspec x, chainCount_snoc Cs x]
            by_cases hlast : Cs (Fin.last (m + 1)) x = true
            · have hfull := hAllTrue x hlast
              simp only [unionLang, hlast, Bool.or_true, ↓reduceIte,
                show chainCount (fun i : Fin (m + 1) => Cs i.castSucc) x = m + 1 from hfull]
              simp [show (m + 1 + 1) % 2 = 1 by omega]
            · have hlf : Cs (Fin.last (m + 1)) x = false := by
                cases h : Cs (Fin.last (m + 1)) x <;> simp_all
              simp [unionLang, hlf, A, Ds]

private theorem chainCount_even_of_paired :
    ∀ (r : Nat) (Cs : Fin (2 * r) → Lang) (x : Word),
      (∀ (i : Nat) (h1 : 2 * i + 1 < 2 * r),
        Cs ⟨2 * i, by omega⟩ x = Cs ⟨2 * i + 1, h1⟩ x) →
      chainCount Cs x % 2 = 0 := by
  intro r
  induction r with
  | zero => intro Cs x _; simp [chainCount]
  | succ r ih =>
      intro Cs x hpair
      let Cs' : Fin (2 * r) → Lang := fun i => Cs ⟨i.1, by omega⟩
      have hsub := ih Cs' x (fun i h1 => hpair i (by omega))
      have hlast2 : Cs ⟨2 * r, by omega⟩ x = Cs ⟨2 * r + 1, by omega⟩ x := hpair r (by omega)
      have h1 := chainCount_snoc (k := 2 * r + 1) Cs x
      have h2 := chainCount_snoc (k := 2 * r) (fun i : Fin (2 * r + 1) => Cs i.castSucc) x
      have hEqCs' : (fun i : Fin (2 * r) => Cs i.castSucc.castSucc) = Cs' := by funext i; rfl
      rw [h1, h2, hEqCs']
      have hb1 : Cs (Fin.last (2 * r)).castSucc x = Cs ⟨2 * r, by omega⟩ x := rfl
      have hb2 : Cs (Fin.last (2 * r + 1)) x = Cs ⟨2 * r + 1, by omega⟩ x := rfl
      rw [hb1, hb2, hlast2]
      cases Cs ⟨2 * r + 1, by omega⟩ x <;> simp <;> omega

private theorem chainCount_odd_of_head_and_paired :
    ∀ (r : Nat) (Cs : Fin (2 * r + 1) → Lang) (x : Word),
      Cs ⟨0, by omega⟩ x = true →
      (∀ (i : Nat) (h1 : 2 * i + 2 < 2 * r + 1),
        Cs ⟨2 * i + 1, by omega⟩ x = Cs ⟨2 * i + 2, h1⟩ x) →
      chainCount Cs x % 2 = 1 := by
  intro r
  induction r with
  | zero =>
      intro Cs x h0 _
      have h1 := chainCount_snoc (k := 0) Cs x
      have hnil : chainCount (fun i : Fin 0 => Cs i.castSucc) x = 0 := by simp [chainCount]
      have : Cs (Fin.last 0) x = true := h0
      rw [h1, hnil, this]; decide
  | succ r ih =>
      intro Cs x h0 hpair
      let Cs' : Fin (2 * r + 1) → Lang := fun i => Cs ⟨i.1, by omega⟩
      have hsub := ih Cs' x h0 (fun i h1 => hpair i (by omega))
      have hlast2 : Cs ⟨2 * r + 1, by omega⟩ x = Cs ⟨2 * r + 2, by omega⟩ x := hpair r (by omega)
      have h1 := chainCount_snoc (k := 2 * r + 2) Cs x
      have h2 := chainCount_snoc (k := 2 * r + 1) (fun i : Fin (2 * r + 2) => Cs i.castSucc) x
      have hEqCs' : (fun i : Fin (2 * r + 1) => Cs i.castSucc.castSucc) = Cs' := by funext i; rfl
      rw [h1, h2, hEqCs']
      have hb1 : Cs (Fin.last (2 * r + 1)).castSucc x = Cs ⟨2 * r + 1, by omega⟩ x := rfl
      have hb2 : Cs (Fin.last (2 * r + 2)) x = Cs ⟨2 * r + 2, by omega⟩ x := rfl
      rw [hb1, hb2, hlast2]
      cases Cs ⟨2 * r + 2, by omega⟩ x <;> simp <;> omega

/-- Every `InBH C k` language admits a nested decreasing chain normal form `InBHNested C k`
whenever `C` is a `ClosedBoolClass` and `k ≥ 1`. -/
theorem inBH_imp_inBHNested {C : CompClass} (hC : ClosedBoolClass C) :
    ∀ {k : Nat}, 1 ≤ k → ∀ {L : Lang}, InBH C k L → InBHNested C k L := by
  intro k
  induction k with
  | zero => intro h; cases h
  | succ k ih =>
      cases k with
      | zero =>
          intro _ L hL
          refine ⟨fun _ => L, fun _ => hL, fun _ _ _ _ hx => hx, fun x => ?_⟩
          have h1 := chainCount_snoc (k := 0) (fun _ => L) x
          have hnil : chainCount (fun _ : Fin 0 => L) x = 0 := by simp [chainCount]
          rw [h1, hnil]
          cases L x <;> simp
      | succ m =>
          intro _ L hL
          simp only [InBH] at hL
          split_ifs at hL with heven
          · rcases hL with ⟨A, B, hA, hB, hspec⟩
            obtain ⟨Ds, hDsC, hDsMono, hAspec⟩ := ih (Nat.succ_pos m) hA
            let Cs : Fin (m + 2) → Lang := fun i =>
              if hlast : i.1 = m + 1 then
                interLang (Ds ⟨m, by omega⟩) B
              else if i.1 % 2 = 0 then
                Ds ⟨i.1, by omega⟩
              else
                unionLang (Ds ⟨i.1, by omega⟩) (interLang (Ds ⟨i.1 - 1, by omega⟩) B)
            have hCsC : ∀ i : Fin (m + 2), C (Cs i) := by
              intro i; dsimp only [Cs]; split_ifs
              · exact hC.inter (hDsC _) hB
              · exact hDsC _
              · exact hC.union (hDsC _) (hC.inter (hDsC _) hB)
            have hStep : ∀ (i : Nat) (hi : i + 1 < m + 2) (x : Word),
                Cs ⟨i + 1, hi⟩ x = true → Cs ⟨i, by omega⟩ x = true := by
              intro i hi x h
              dsimp only [Cs] at h ⊢
              by_cases hlast : i + 1 = m + 1
              · have hi_eq : i = m := by omega
                have hi_ne : i ≠ m + 1 := by omega
                have hi_ev : i % 2 = 0 := by omega
                simp only [hlast, ↓reduceDIte, interLang, Bool.and_eq_true] at h
                simp only [hi_ne, ↓reduceDIte, hi_ev, ↓reduceIte]
                simpa [hi_eq] using h.1
              · have hi_ne : i ≠ m + 1 := by omega
                by_cases hodd : (i + 1) % 2 = 0
                · have hi_odd : i % 2 ≠ 0 := by omega
                  simp only [hlast, ↓reduceDIte, hodd, ↓reduceIte] at h
                  simp only [hi_ne, ↓reduceDIte, hi_odd, ↓reduceIte, unionLang, Bool.or_eq_true]
                  exact Or.inl (hDsMono ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp) x h)
                · have hi_ev : i % 2 = 0 := by omega
                  simp only [hlast, ↓reduceDIte, hodd, ↓reduceIte, unionLang, interLang,
                    Bool.or_eq_true, Bool.and_eq_true] at h
                  simp only [hi_ne, ↓reduceDIte, hi_ev, ↓reduceIte]
                  rcases h with h1 | ⟨h2, _⟩
                  · exact hDsMono ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp) x h1
                  · simpa [show i + 1 - 1 = i by omega] using h2
            have hCsMono : ∀ i j : Fin (m + 2), i ≤ j → ∀ x, Cs j x = true → Cs i x = true := by
              intro i j hij x
              have haux : ∀ d (a : Nat) (ha : a + d < m + 2),
                  Cs ⟨a + d, ha⟩ x = true → Cs ⟨a, by omega⟩ x = true := by
                intro d
                induction d with
                | zero => intro a _ h; simpa using h
                | succ d ihd =>
                    intro a ha h
                    exact ihd a (by omega)
                      (hStep (a + d) (by omega) x (by simpa [Nat.add_assoc] using h))
              have h := haux (j.1 - i.1) i.1 (by have := j.2; omega)
              have hEq : (⟨i.1 + (j.1 - i.1), by have := j.2; omega⟩ : Fin (m + 2)) = j := by
                apply Fin.ext; simp; omega
              rw [hEq] at h; exact h
            refine ⟨Cs, hCsC, hCsMono, fun x => ?_⟩
            rw [hspec x, diffLang]
            by_cases hBx : B x = true
            · simp only [hBx, Bool.not_true, Bool.and_false]
              let Cs' : Fin (2 * ((m + 2) / 2)) → Lang := fun i => Cs ⟨i.1, by omega⟩
              have hcntEq : chainCount Cs x = chainCount Cs' x := by
                unfold chainCount
                refine Finset.card_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
                · intro a _ b _ hab
                  exact Fin.ext (by simpa using congrArg Fin.val hab)
                · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact ⟨⟨j.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj,
                    Fin.ext rfl⟩
              have hpair : ∀ (t : Nat) (h1 : 2 * t + 1 < 2 * ((m + 2) / 2)),
                  Cs' ⟨2 * t, by omega⟩ x = Cs' ⟨2 * t + 1, h1⟩ x := by
                intro t h1
                dsimp only [Cs', Cs]
                have hne0 : 2 * t ≠ m + 1 := by omega
                have hev0 : (2 * t) % 2 = 0 := by omega
                simp only [hne0, ↓reduceDIte, hev0, ↓reduceIte]
                by_cases hlast : 2 * t + 1 = m + 1
                · have ht : 2 * t = m := by omega
                  simp only [hlast, ↓reduceDIte, interLang, hBx, Bool.and_true]
                  simp [ht]
                · have hodd1 : (2 * t + 1) % 2 ≠ 0 := by omega
                  simp only [hlast, ↓reduceDIte, hodd1, ↓reduceIte, unionLang, interLang, hBx,
                    Bool.and_true, show 2 * t + 1 - 1 = 2 * t by omega]
                  cases hd0 : Ds ⟨2 * t, by omega⟩ x with
                  | true => simp
                  | false =>
                      have hd1 : Ds ⟨2 * t + 1, by omega⟩ x = false := by
                        cases h : Ds ⟨2 * t + 1, by omega⟩ x with
                        | false => rfl
                        | true =>
                            have := hDsMono ⟨2 * t, by omega⟩ ⟨2 * t + 1, by omega⟩ (by simp) x h
                            rw [hd0] at this; cases this
                      simp [hd1]
              have hevCnt := chainCount_even_of_paired ((m + 2) / 2) Cs' x hpair
              rw [hcntEq]; simp [show chainCount Cs' x % 2 ≠ 1 by omega]
            · have hBf : B x = false := by cases hb : B x <;> simp_all
              simp only [hBf, Bool.not_false, Bool.and_true, hAspec x]
              have hsnoc := chainCount_snoc (k := m + 1) Cs x
              have hlastF : Cs (Fin.last (m + 1)) x = false := by simp [Cs, interLang, hBf]
              have hprefix : ∀ i : Fin (m + 1), Cs i.castSucc x = Ds i x := by
                intro i; dsimp only [Cs]
                have hne : i.castSucc.1 ≠ m + 1 := by simp; omega
                simp only [hne, ↓reduceDIte]
                split_ifs <;> simp [unionLang, interLang, hBf]
              have hcntEq : chainCount (fun i : Fin (m + 1) => Cs i.castSucc) x = chainCount Ds x := by
                unfold chainCount; congr 1; ext i; simp [hprefix i]
              rw [hsnoc, hcntEq, hlastF]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          · rcases hL with ⟨A, B, hA, hB, hspec⟩
            obtain ⟨Ds, hDsC, hDsMono, hAspec⟩ := ih (Nat.succ_pos m) hA
            let Cs : Fin (m + 2) → Lang := fun i =>
              if h0 : i.1 = 0 then
                unionLang (Ds ⟨0, by omega⟩) B
              else if hlast : i.1 = m + 1 then
                interLang (Ds ⟨m, by omega⟩) B
              else if i.1 % 2 = 1 then
                Ds ⟨i.1, by omega⟩
              else
                unionLang (Ds ⟨i.1, by omega⟩) (interLang (Ds ⟨i.1 - 1, by omega⟩) B)
            have hCsC : ∀ i : Fin (m + 2), C (Cs i) := by
              intro i; dsimp only [Cs]; split_ifs
              · exact hC.union (hDsC _) hB
              · exact hC.inter (hDsC _) hB
              · exact hDsC _
              · exact hC.union (hDsC _) (hC.inter (hDsC _) hB)
            have hStep : ∀ (i : Nat) (hi : i + 1 < m + 2) (x : Word),
                Cs ⟨i + 1, hi⟩ x = true → Cs ⟨i, by omega⟩ x = true := by
              intro i hi x h
              dsimp only [Cs] at h ⊢
              have hne0' : i + 1 ≠ 0 := by omega
              simp only [hne0', ↓reduceDIte] at h
              by_cases hi0 : i = 0
              · subst hi0
                have hneLast : 1 ≠ m + 1 := by omega
                simp only [hneLast, ↓reduceDIte, ↓reduceIte] at h
                simp only [↓reduceDIte, unionLang, Bool.or_eq_true]
                exact Or.inl (hDsMono ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) x h)
              · have hi_neLast : i ≠ m + 1 := by omega
                simp only [hi0, ↓reduceDIte, hi_neLast, ↓reduceDIte]
                by_cases hlast : i + 1 = m + 1
                · have hi_eq : i = m := by omega
                  have hi_odd : i % 2 = 1 := by omega
                  simp only [hlast, ↓reduceDIte, interLang, Bool.and_eq_true] at h
                  simp only [hi_odd, ↓reduceIte]; simpa [hi_eq] using h.1
                · simp only [hlast, ↓reduceDIte] at h
                  by_cases hodd' : (i + 1) % 2 = 1
                  · have hi_ev : i % 2 ≠ 1 := by omega
                    simp only [hodd', ↓reduceIte] at h
                    simp only [hi_ev, ↓reduceIte, unionLang, Bool.or_eq_true]
                    exact Or.inl (hDsMono ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp) x h)
                  · have hi_odd : i % 2 = 1 := by omega
                    simp only [hodd', ↓reduceIte, unionLang, interLang, Bool.or_eq_true,
                      Bool.and_eq_true] at h
                    simp only [hi_odd, ↓reduceIte]
                    rcases h with h1 | ⟨h2, _⟩
                    · exact hDsMono ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp) x h1
                    · simpa [show i + 1 - 1 = i by omega] using h2
            have hCsMono : ∀ i j : Fin (m + 2), i ≤ j → ∀ x, Cs j x = true → Cs i x = true := by
              intro i j hij x
              have haux : ∀ d (a : Nat) (ha : a + d < m + 2),
                  Cs ⟨a + d, ha⟩ x = true → Cs ⟨a, by omega⟩ x = true := by
                intro d
                induction d with
                | zero => intro a _ h; simpa using h
                | succ d ihd =>
                    intro a ha h
                    exact ihd a (by omega)
                      (hStep (a + d) (by omega) x (by simpa [Nat.add_assoc] using h))
              have h := haux (j.1 - i.1) i.1 (by have := j.2; omega)
              have hEq : (⟨i.1 + (j.1 - i.1), by have := j.2; omega⟩ : Fin (m + 2)) = j := by
                apply Fin.ext; simp; omega
              rw [hEq] at h; exact h
            refine ⟨Cs, hCsC, hCsMono, fun x => ?_⟩
            rw [hspec x, unionLang]
            by_cases hBx : B x = true
            · simp only [hBx, Bool.or_true]
              let Cs' : Fin (2 * ((m + 1) / 2) + 1) → Lang := fun i => Cs ⟨i.1, by omega⟩
              have hcntEq : chainCount Cs x = chainCount Cs' x := by
                unfold chainCount
                refine Finset.card_bij (fun i _ => ⟨i.1, by omega⟩) ?_ ?_ ?_
                · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
                · intro a _ b _ hab
                  exact Fin.ext (by simpa using congrArg Fin.val hab)
                · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact ⟨⟨j.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj,
                    Fin.ext rfl⟩
              have hhead : Cs' ⟨0, by omega⟩ x = true := by simp [Cs', Cs, unionLang, hBx]
              have hpair : ∀ (t : Nat) (h1 : 2 * t + 2 < 2 * ((m + 1) / 2) + 1),
                  Cs' ⟨2 * t + 1, by omega⟩ x = Cs' ⟨2 * t + 2, h1⟩ x := by
                intro t h1
                dsimp only [Cs', Cs]
                have hne0a : 2 * t + 1 ≠ 0 := by omega
                have hneLastA : 2 * t + 1 ≠ m + 1 := by omega
                have hoddA : (2 * t + 1) % 2 = 1 := by omega
                have hne0b : 2 * t + 2 ≠ 0 := by omega
                simp only [hne0a, ↓reduceDIte, hneLastA, ↓reduceDIte, hoddA, ↓reduceIte, hne0b]
                by_cases hlast : 2 * t + 2 = m + 1
                · have ht : 2 * t + 1 = m := by omega
                  simp only [hlast, ↓reduceDIte, interLang, hBx, Bool.and_true]
                  simp [ht]
                · have hevB : (2 * t + 2) % 2 ≠ 1 := by omega
                  simp only [hlast, ↓reduceDIte, hevB, ↓reduceIte, unionLang, interLang, hBx,
                    Bool.and_true, show 2 * t + 2 - 1 = 2 * t + 1 by omega]
                  cases hd1 : Ds ⟨2 * t + 1, by omega⟩ x with
                  | true => simp
                  | false =>
                      have hd2 : Ds ⟨2 * t + 2, by omega⟩ x = false := by
                        cases h : Ds ⟨2 * t + 2, by omega⟩ x with
                        | false => rfl
                        | true =>
                            have := hDsMono ⟨2 * t + 1, by omega⟩ ⟨2 * t + 2, by omega⟩ (by simp) x h
                            rw [hd1] at this; cases this
                      simp [hd2]
              have hoddCnt := chainCount_odd_of_head_and_paired ((m + 1) / 2) Cs' x hhead hpair
              rw [hcntEq, hoddCnt]; rfl
            · have hBf : B x = false := by cases hb : B x <;> simp_all
              simp only [hBf, Bool.or_false, hAspec x]
              have hsnoc := chainCount_snoc (k := m + 1) Cs x
              have hlastF : Cs (Fin.last (m + 1)) x = false := by simp [Cs, interLang, hBf]
              have hprefix : ∀ i : Fin (m + 1), Cs i.castSucc x = Ds i x := by
                intro i; dsimp only [Cs]
                have hne : i.castSucc.1 ≠ m + 1 := by simp; omega
                by_cases h0 : i.castSucc.1 = 0
                · have hi : i = ⟨0, Nat.succ_pos m⟩ := Fin.ext (by simpa using h0)
                  simp only [h0, ↓reduceDIte, unionLang, hBf, Bool.or_false]; rw [hi]
                · simp only [h0, ↓reduceDIte, hne, ↓reduceDIte]
                  split_ifs <;> simp [unionLang, interLang, hBf]
              have hcntEq : chainCount (fun i : Fin (m + 1) => Cs i.castSucc) x = chainCount Ds x := by
                unfold chainCount; congr 1; ext i; simp [hprefix i]
              rw [hsnoc, hcntEq, hlastF]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- **Nested Decreasing Chain Normal Form Equivalence:** For every `ClosedBoolClass C` and
every `k ≥ 1`, `InBH C k L` holds iff `L` is the parity of a decreasing chain `C_0 ⊇ ... ⊇ C_{k-1}`
in `C`. -/
theorem inBH_iff_inBHNested {C : CompClass} (hC : ClosedBoolClass C) {k : Nat} (hk : 1 ≤ k)
    (L : Lang) : InBH C k L ↔ InBHNested C k L :=
  ⟨inBH_imp_inBHNested hC hk, inBHNested_imp_inBH hk⟩

/-! ## Section 2: Logarithmic Bounded-Query Binary Search (`ck96_bh_in_bounded_log_queries`) -/

/-- Tagged disjoint union oracle `taggedUnionOracle Cs (pairWord (unary i) x) = Cs i x` combining
a finite chain `Cs : Fin k → Lang` into a single oracle in `C`. -/
def taggedUnionOracle {k : Nat} (Cs : Fin k → Lang) : Lang :=
  fun z => (List.finRange k).any fun i => (fstWord z == unary i.1) && Cs i (sndWord z)

/-- Evaluating `taggedUnionOracle Cs` on `pairWord (unary i.1) x` recovers `Cs i x`. -/
theorem taggedUnionOracle_spec {k : Nat} (Cs : Fin k → Lang) (i : Fin k) (x : Word) :
    taggedUnionOracle Cs (pairWord (unary i.1) x) = Cs i x := by
  unfold taggedUnionOracle
  simp only [fstWord_pairWord, sndWord_pairWord]
  have huniq : ∀ j : Fin k, (unary i.1 == unary j.1) = (i == j) := by
    intro j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : unary i.1 ≠ unary j.1 := by
        intro h; have hlen := congrArg List.length h; simp only [unary_length] at hlen
        exact hij (Fin.ext (by omega))
      simp [hij, beq_false_of_ne hne]
  cases hci : Cs i x with
  | true =>
      rw [List.any_eq_true]
      exact ⟨i, List.mem_finRange i, by simp [hci]⟩
  | false =>
      rw [Bool.eq_false_iff]; intro hany; rw [List.any_eq_true] at hany
      rcases hany with ⟨j, _, hj⟩
      simp only [Bool.and_eq_true, huniq, beq_iff_eq] at hj
      rcases hj with ⟨rfl, hcj⟩; rw [hci] at hcj; cases hcj

/-- `taggedUnionOracle Cs` belongs to `C` whenever `C` is a `ClosedBoolClass` and each `Cs i ∈ C`. -/
theorem taggedUnionOracle_mem {C : CompClass} (hC : ClosedBoolClass C) {k : Nat}
    (Cs : Fin k → Lang) (hCs : ∀ i, C (Cs i)) : C (taggedUnionOracle Cs) := by
  have haux : ∀ (ls : List (Fin k)),
      C (fun z => ls.any fun i => (fstWord z == unary i.1) && Cs i (sndWord z)) := by
    intro ls
    induction ls with
    | nil => exact hC.constFalse
    | cons i ls ih =>
        have htag : InP (fun z => fstWord z == unary i.1) :=
          polyFn_eq (polyFn_fst polyFn_id) (polyFn_const (unary i.1))
        have hci : C (fun z => Cs i (sndWord z)) :=
          hC.pullback ⟨sndWord, polyFn_snd polyFn_id, fun _ => rfl⟩ (hCs i)
        exact hC.union (hC.inter (hC.inPSubset htag) hci) ih
  exact haux (List.finRange k)

/-- Explicit `WordProg` performing binary search for the exact threshold `t ∈ [lo, hi]` of a
decreasing chain `Cs` queried through `taggedUnionOracle Cs`, using at most `depth` adaptive
oracle queries whenever `hi - lo + 1 ≤ 2 ^ depth`. -/
def mkBinSearchProg : Nat → Nat → Nat → WordProg
  | lo, _, 0 => .constW [decide (lo % 2 = 1)]
  | lo, hi, depth + 1 =>
      if hi ≤ lo then
        .constW [decide (lo % 2 = 1)]
      else
        let mid := lo + (hi - lo + 1) / 2
        .iteW
          (.oracleQuery (.binOp .pairW (.constW (unary (mid - 1))) (.var 0)))
          (mkBinSearchProg mid hi depth)
          (mkBinSearchProg lo (mid - 1) depth)

/-- Single-query evaluation helper for `mkBinSearchProg`. -/
private theorem evalWP_query_pair_unary {k : Nat} (Cs : Fin k → Lang) (idx : Fin k) (x : Word)
    (fuel : Nat) (hfuel : 3 * (idx.1 + 1) + x.length + 7 ≤ fuel) :
    evalWP (taggedUnionOracle Cs) fuel
      (.oracleQuery (.binOp .pairW (.constW (unary idx.1)) (.var 0))) [x] =
      some ([Cs idx x], fuel - (3 * (idx.1 + 1) + x.length + 6), 1) := by
  let m := idx.1 + 1
  have hlen_u : (unary idx.1).length = m := by simp [m]
  have hpair_len : (pairWord (unary idx.1) x).length = 2 * m + 1 + x.length := by
    simp [pairWord_length, hlen_u]
  obtain ⟨r, hr⟩ : ∃ r, fuel = r + (3 * m + x.length + 6) :=
    ⟨fuel - (3 * m + x.length + 6), by omega⟩
  rw [hr]
  have hs1 : r + (3 * m + x.length + 6) = (r + (3 * m + x.length + 5)) + 1 := by omega
  have hs2 : r + (3 * m + x.length + 5) = (r + (3 * m + x.length + 4)) + 1 := by omega
  have hs3 : r + (3 * m + x.length + 4) = (r + (3 * m + x.length + 3)) + 1 := by omega
  have h1 : m ≤ r + (3 * m + x.length + 3) := by omega
  have hsub1 : r + (3 * m + x.length + 3) - m = (r + (2 * m + x.length + 2)) + 1 := by omega
  have hd1 : (r + (2 * m + x.length + 2)) + 1 ≤ r + (3 * m + x.length + 3) + 1 := by omega
  have hcost : binOpExtraCost .pairW (unary idx.1) x ≤ r + (2 * m + x.length + 2) := by
    simp only [binOpExtraCost, hpair_len]; omega
  have hsub2 : r + (2 * m + x.length + 2) - binOpExtraCost .pairW (unary idx.1) x = r := by
    simp only [binOpExtraCost, hpair_len]; omega
  rw [hs1]; simp only [evalWP]
  rw [hs2]; simp only [evalWP]
  rw [hs3]; simp only [evalWP, hlen_u, h1, ↓reduceIte, hsub1, hd1, ↓reduceDIte,
    List.getD_cons_zero, hcost, evalBinOp, hsub2, add_zero]
  rw [taggedUnionOracle_spec Cs idx x]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
  omega

/-- Exact correctness, query-count bound (`≤ depth`), and linear step bound of `mkBinSearchProg`. -/
theorem evalWP_mkBinSearchProg {k : Nat} (Cs : Fin k → Lang)
    (hmono : ∀ i j : Fin k, i ≤ j → ∀ x, Cs j x = true → Cs i x = true) :
    ∀ (depth lo hi : Nat) (x : Word),
      hi ≤ k →
      hi - lo + 1 ≤ 2 ^ depth →
      lo ≤ chainCount Cs x →
      chainCount Cs x ≤ hi →
      ∃ rem qUsed : Nat, qUsed ≤ depth ∧
        evalWP (taggedUnionOracle Cs) ((depth + 1) * (4 * k + x.length + 12))
          (mkBinSearchProg lo hi depth) [x] =
          some ([decide (chainCount Cs x % 2 = 1)], rem, qUsed) := by
  intro depth
  induction depth with
  | zero =>
      intro lo hi x _ hspan hlo hhi
      have heq : chainCount Cs x = lo := by simp at hspan; omega
      rw [heq]
      refine ⟨(0 + 1) * (4 * k + x.length + 12) - 2, 0, le_refl 0, ?_⟩
      rw [show (0 + 1) * (4 * k + x.length + 12) = (4 * k + x.length + 11) + 1 by omega]
      simp only [mkBinSearchProg, evalWP, List.length_singleton,
        show 1 ≤ 4 * k + x.length + 11 by omega, ↓reduceIte, Option.some.injEq, Prod.mk.injEq,
        true_and, and_true]
      omega
  | succ depth ih =>
      intro lo hi x hhiK hspan hlo hhi
      simp only [mkBinSearchProg]
      split_ifs with hle
      · have heq : chainCount Cs x = lo := by omega
        rw [heq]
        have hF : 2 ≤ (depth + 1 + 1) * (4 * k + x.length + 12) := by nlinarith
        refine ⟨(depth + 1 + 1) * (4 * k + x.length + 12) - 2, 0, Nat.zero_le _, ?_⟩
        rw [show (depth + 1 + 1) * (4 * k + x.length + 12) =
            ((depth + 1 + 1) * (4 * k + x.length + 12) - 1) + 1 by omega]
        simp only [evalWP, List.length_singleton,
          show 1 ≤ (depth + 1 + 1) * (4 * k + x.length + 12) - 1 by omega, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq, true_and, and_true]
        omega
      · let mid := lo + (hi - lo + 1) / 2
        have hmid_gt : lo < mid := by simp only [mid]; omega
        have hmid_le : mid ≤ hi := by simp only [mid]; omega
        let idx : Fin k := ⟨mid - 1, by omega⟩
        let stepB := 4 * k + x.length + 12
        let subFuel := (depth + 1) * stepB
        let f0 := subFuel + stepB - 1
        have hmul : (depth + 1 + 1) * (4 * k + x.length + 12) = f0 + 1 := by
          have : 1 ≤ stepB := by simp only [stepB]; omega
          have : (depth + 1 + 1) * stepB = subFuel + stepB := by simp only [subFuel]; ring
          simpa [f0, stepB] using (by omega : (depth + 1 + 1) * stepB = (subFuel + stepB - 1) + 1)
        have hqneed : 3 * (idx.1 + 1) + x.length + 7 ≤ f0 := by
          simp only [idx, f0, stepB]; omega
        have hqEval := evalWP_query_pair_unary Cs idx x f0 hqneed
        let f_after := f0 - (3 * (idx.1 + 1) + x.length + 6)
        have hle_after : f_after ≤ f0 := Nat.sub_le _ _
        have hrem_ge : subFuel ≤ f_after := by simp only [f_after, f0, idx, stepB]; omega
        have hmid_iff : Cs idx x = true ↔ mid ≤ chainCount Cs x := by
          rw [chainCount_iff_lt hmono x idx]; simp only [idx]; omega
        by_cases hbranch : Cs idx x = true
        · have hlo' : mid ≤ chainCount Cs x := hmid_iff.mp hbranch
          have hspan' : hi - mid + 1 ≤ 2 ^ depth := by
            rw [Nat.pow_succ] at hspan; simp only [mid]; omega
          obtain ⟨remB, qB, hqB, hB⟩ := ih mid hi x hhiK hspan' hlo' hhi
          obtain ⟨remB', hB'⟩ := evalWP_fuel_mono hrem_ge hB
          refine ⟨remB', 1 + qB, by omega, ?_⟩
          rw [hmul]
          change evalWP (taggedUnionOracle Cs) (f0 + 1)
            (.iteW (.oracleQuery (.binOp .pairW (.constW (unary idx.1)) (.var 0)))
              (mkBinSearchProg mid hi depth) (mkBinSearchProg lo (mid - 1) depth)) [x] = _
          simp only [evalWP, hqEval]
          change (if h1 : f_after ≤ f0 then _ else none) = _
          simp only [hle_after, ↓reduceDIte, headBool_cons, hbranch, ↓reduceIte]
          change (match evalWP (taggedUnionOracle Cs) f_after (mkBinSearchProg mid hi depth) [x] with
            | none => none | some (v, f2, q2) => some (v, f2, 1 + q2)) = _
          rw [hB']
        · have hlf : Cs idx x = false := by cases h : Cs idx x <;> simp_all
          have hhi' : chainCount Cs x ≤ mid - 1 := by
            have hlt : ¬ (mid ≤ chainCount Cs x) := fun hm => hbranch (hmid_iff.mpr hm)
            omega
          have hspan' : (mid - 1) - lo + 1 ≤ 2 ^ depth := by
            rw [Nat.pow_succ] at hspan; simp only [mid]; omega
          obtain ⟨remB, qB, hqB, hB⟩ := ih lo (mid - 1) x (by omega) hspan' hlo hhi'
          obtain ⟨remB', hB'⟩ := evalWP_fuel_mono hrem_ge hB
          refine ⟨remB', 1 + qB, by omega, ?_⟩
          rw [hmul]
          change evalWP (taggedUnionOracle Cs) (f0 + 1)
            (.iteW (.oracleQuery (.binOp .pairW (.constW (unary idx.1)) (.var 0)))
              (mkBinSearchProg mid hi depth) (mkBinSearchProg lo (mid - 1) depth)) [x] = _
          simp only [evalWP, hqEval]
          change (if h1 : f_after ≤ f0 then _ else none) = _
          simp only [hle_after, ↓reduceDIte, headBool_cons, hlf, Bool.false_eq_true, ↓reduceIte]
          change (match evalWP (taggedUnionOracle Cs) f_after
              (mkBinSearchProg lo (mid - 1) depth) [x] with
            | none => none | some (v, f2, q2) => some (v, f2, 1 + q2)) = _
          rw [hB']

/-- **Key Theorem 1 — Logarithmic Bounded-Query Containment (`ck96_bh_in_bounded_log_queries`):**
For every `ClosedBoolClass C` and every `k ≥ 1`, every language in `InBH C k` is decided by a
polynomial-time oracle `WordProg` making at most `⌈log₂(k + 1)⌉` adaptive queries to a single
oracle in `C`. -/
theorem ck96_bh_in_bounded_log_queries {C : CompClass} (hC : ClosedBoolClass C) {k : Nat}
    (hk : 1 ≤ k) {L : Lang} (hL : InBH C k L) :
    InPBoundedQuery C (Nat.clog 2 (k + 1)) L := by
  obtain ⟨Cs, hCsC, hCsMono, hspec⟩ := inBH_imp_inBHNested hC hk hL
  let q := Nat.clog 2 (k + 1)
  have hpow : k + 1 ≤ 2 ^ q := Nat.le_pow_clog (by decide : 1 < 2) (k + 1)
  let t : PolyBound := ⟨(q + 1) * (4 * k + 12), 1⟩
  refine ⟨taggedUnionOracle Cs, taggedUnionOracle_mem hC Cs hCsC,
    mkBinSearchProg 0 k q, t, fun x => ?_⟩
  have hcnt_le : chainCount Cs x ≤ k := by
    unfold chainCount
    calc (Finset.univ.filter fun i : Fin k => Cs i x = true).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := by simp
  obtain ⟨rem, qUsed, hqLe, hev⟩ :=
    evalWP_mkBinSearchProg Cs hCsMono q 0 k x (le_refl k) (by simpa using hpow)
      (Nat.zero_le _) hcnt_le
  have htle : (q + 1) * (4 * k + x.length + 12) ≤ t.eval x.length := by
    simp only [t, PolyBound.eval, pow_one]
    have h1 : 4 * k + x.length + 12 ≤ (4 * k + 12) * (x.length + 1) := by nlinarith
    calc (q + 1) * (4 * k + x.length + 12)
        ≤ (q + 1) * ((4 * k + 12) * (x.length + 1)) := Nat.mul_le_mul_left (q + 1) h1
      _ = (q + 1) * (4 * k + 12) * (x.length + 1) := by ring
  obtain ⟨rem', hev'⟩ := evalWP_fuel_mono htle hev
  exact ⟨rem', qUsed, hqLe, by rwa [← hspec x] at hev'⟩

/-- Specialization of `ck96_bh_in_bounded_log_queries` to `InNP`. -/
theorem ck96_bh_np_in_bounded_log_queries {k : Nat} (hk : 1 ≤ k) {L : Lang} (hL : InBH InNP k L) :
    InPBoundedQuery InNP (Nat.clog 2 (k + 1)) L :=
  ck96_bh_in_bounded_log_queries closedBoolClass_inNP hk hL

/-- Specialization of `ck96_bh_in_bounded_log_queries` to `InSigmaP 2`. -/
theorem ck96_bh_sigma2_in_bounded_log_queries {k : Nat} (hk : 1 ≤ k) {L : Lang}
    (hL : InBH (InSigmaP 2) k L) :
    InPBoundedQuery (InSigmaP 2) (Nat.clog 2 (k + 1)) L :=
  ck96_bh_in_bounded_log_queries closedBoolClass_inSigma2 hk hL

/-- Every level of the Boolean hierarchy over `InSigmaP m` lies inside
`InSigmaP (m + 1) ∩ InPiP (m + 1)`. -/
theorem ck96_bh_sigmaP_subset_next_level (m : Nat) :
    ∀ {k : Nat} {L : Lang}, InBH (InSigmaP m) k L → InSigmaP (m + 1) L ∧ InPiP (m + 1) L := by
  intro k
  induction k with
  | zero =>
      intro L hL
      have hEq : L = constFalseLang := funext hL
      rw [hEq]
      exact ⟨(closedBoolClass_inSigmaP (m + 1)).constFalse,
        (closedBoolClass_inPiP (m + 1)).constFalse⟩
  | succ k ih =>
      cases k with
      | zero =>
          intro L hL
          exact ⟨inSigmaP_subset_inSigmaP_succ m hL, inSigmaP_subset_inPiP_succ m hL⟩
      | succ r =>
          intro L hL
          simp only [InBH] at hL
          split_ifs at hL with heven
          · rcases hL with ⟨A, B, hA, hB, hspec⟩
            obtain ⟨hAs, hAp⟩ := ih hA
            have hEq : L = interLang A (complLang B) := funext hspec
            have hBs : InSigmaP (m + 1) (complLang B) :=
              inPiP_subset_inSigmaP_succ m (by simpa [InPiP, CoClass, complLang_complLang] using hB)
            have hBp : InPiP (m + 1) (complLang B) :=
              inPiP_subset_inPiP_succ m (by simpa [InPiP, CoClass, complLang_complLang] using hB)
            rw [hEq]
            exact ⟨(closedBoolClass_inSigmaP (m + 1)).inter hAs hBs,
              (closedBoolClass_inPiP (m + 1)).inter hAp hBp⟩
          · rcases hL with ⟨A, B, hA, hB, hspec⟩
            obtain ⟨hAs, hAp⟩ := ih hA
            have hEq : L = unionLang A B := funext hspec
            rw [hEq]
            exact ⟨(closedBoolClass_inSigmaP (m + 1)).union hAs (inSigmaP_subset_inSigmaP_succ m hB),
              (closedBoolClass_inPiP (m + 1)).union hAp (inSigmaP_subset_inPiP_succ m hB)⟩

/-- Every `InBH (InSigmaP 2) k` language lies in `Σ_3^P ∩ Π_3^P`. -/
theorem ck96_bh_sigma2_subset_sigma3_inter_pi3 {k : Nat} {L : Lang}
    (hL : InBH (InSigmaP 2) k L) : InSigmaP 3 L ∧ InPiP 3 L :=
  ck96_bh_sigmaP_subset_next_level 2 hL

/-- Combined logarithmic query and `Σ_3^P ∩ Π_3^P` containment for `InBH (InSigmaP 2) k`. -/
theorem ck96_bh_sigma2_in_log_queries_and_sigma3_pi3 {k : Nat} (hk : 1 ≤ k) {L : Lang}
    (hL : InBH (InSigmaP 2) k L) :
    InPBoundedQuery (InSigmaP 2) (Nat.clog 2 (k + 1)) L ∧ InDeltaP 3 L ∧
      InSigmaP 3 L ∧ InPiP 3 L := by
  have hbq := ck96_bh_sigma2_in_bounded_log_queries hk hL
  obtain ⟨hs3, hp3⟩ := ck96_bh_sigma2_subset_sigma3_inter_pi3 hL
  exact ⟨hbq, inPBoundedQuery_subset_inPOracle hbq, hs3, hp3⟩

/-! ## Section 3: Universal Paddable `NP`-Complete Language `canonSAT` and Complete `BH_k` Languages -/

/-- Decidable verifier predicate underlying the universal paddable `NP`-complete language
`canonSAT`. Input `z` is parsed as `pairWord core extraPad` (ignoring `extraPad` so arbitrary
length padding preserves truth), where `core = pairWord (pairWord code x) (pairWord padW padT)`. -/
def canonSATVerifier (z w : Word) : Bool :=
  let core := fstWord z
  let hdr := fstWord core
  let pads := sndWord core
  decide (w.length ≤ (fstWord pads).length) &&
    runCodeVal (fstWord hdr) (pairWord (sndWord hdr) w) (sndWord pads)

/-- Universal paddable `NP`-complete language `canonSAT`: `z ∈ canonSAT` iff there exists a
witness `w` of length `≤ |z|` accepted by `canonSATVerifier z w`. -/
noncomputable def canonSAT : Lang :=
  fun z =>
    open Classical in
    decide (∃ w : Word, w.length ≤ z.length ∧ canonSATVerifier z w = true)

/-- `canonSATVerifier` as a paired language `fun p => canonSATVerifier (fstWord p) (sndWord p)`
lies in `InP` (constructed directly from `PolyFn` combinators including `polyFn_runCode`). -/
theorem canonSATVerifier_inP : InP (fun p => canonSATVerifier (fstWord p) (sndWord p)) := by
  let fz := polyFn_fst polyFn_id
  let fw := polyFn_snd polyFn_id
  let fcore := polyFn_fst fz
  let fhdr := polyFn_fst fcore
  let fpads := polyFn_snd fcore
  have hlen : InP (fun p => decide ((sndWord p).length ≤ (fstWord (sndWord (fstWord (fstWord p)))).length)) :=
    polyFn_lenLe fw (polyFn_fst fpads)
  have hsim : InP (fun p => runCodeVal (fstWord (fstWord (fstWord (fstWord p))))
      (pairWord (sndWord (fstWord (fstWord (fstWord p)))) (sndWord p))
      (sndWord (sndWord (fstWord (fstWord p))))) :=
    polyFn_runCode (polyFn_fst fhdr) (polyFn_pair (polyFn_snd fhdr) fw) (polyFn_snd fpads)
  exact (inP_inter hlen hsim).congr (fun p => by simp [interLang, canonSATVerifier])

/-- `canonSAT` belongs to `InNP`. -/
theorem canonSAT_inNP : InNP canonSAT := by
  rw [inNP_iff_exists_inP]
  refine ⟨PolyBound.linear, fun p => canonSATVerifier (fstWord p) (sndWord p),
    canonSATVerifier_inP, fun z => ?_⟩
  simp only [canonSAT, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord, PolyBound.eval_linear]
  constructor
  · rintro ⟨w, hw, hok⟩; exact ⟨w, by omega, hok⟩
  · rintro ⟨w, _, hok⟩
    have hleW : w.length ≤ (fstWord (sndWord (fstWord z))).length := by
      simp only [canonSATVerifier, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
    have hleZ : (fstWord (sndWord (fstWord z))).length ≤ z.length :=
      le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le z))
    exact ⟨w, le_trans hleW hleZ, hok⟩

/-- Constructive `≤_m^p`-hardness of `canonSAT` for `InNP`. -/
theorem canonSAT_hard_for_inNP {L : Lang} (hL : InNP L) : PolyManyOneRed L canonSAT := by
  obtain ⟨qw, V, ⟨pV, tV, hofV, hevV⟩, hspec⟩ := (inNP_iff_exists_inP L).mp hL
  let pairBound := (PolyBound.linear.scale 2).add (qw.add (PolyBound.const 1))
  let tBound := tV.comp pairBound
  let red : Word → Word := fun x =>
    pairWord
      (pairWord (pairWord (encodeWP pV) x)
        (pairWord (List.replicate (qw.eval x.length) false)
          (List.replicate (tBound.eval x.length) false)))
      []
  have hred : PolyFn red :=
    polyFn_pair
      (polyFn_pair (polyFn_pair (polyFn_const (encodeWP pV)) polyFn_id)
        (polyFn_pair (polyFn_polyUnary qw) (polyFn_polyUnary tBound)))
      (polyFn_const [])
  have hver : ∀ (x w : Word),
      canonSATVerifier (red x) w = true ↔
        w.length ≤ qw.eval x.length ∧
          match evalWP constFalseLang (tBound.eval x.length) pV [pairWord x w] with
          | some (v, _, _) => headBool v = true
          | none => false = true := by
    intro x w
    have hf1 : fstWord (red x) =
        pairWord (pairWord (encodeWP pV) x)
          (pairWord (List.replicate (qw.eval x.length) false)
            (List.replicate (tBound.eval x.length) false)) := by simp [red]
    have hf2 : fstWord (fstWord (red x)) = pairWord (encodeWP pV) x := by rw [hf1]; simp
    have hs2 : sndWord (fstWord (red x)) =
        pairWord (List.replicate (qw.eval x.length) false)
          (List.replicate (tBound.eval x.length) false) := by rw [hf1]; simp
    have hcode : fstWord (fstWord (fstWord (red x))) = encodeWP pV := by rw [hf2]; simp
    have hx : sndWord (fstWord (fstWord (red x))) = x := by rw [hf2]; simp
    have hpw : fstWord (sndWord (fstWord (red x))) = List.replicate (qw.eval x.length) false := by
      rw [hs2]; simp
    have hpt : sndWord (sndWord (fstWord (red x))) = List.replicate (tBound.eval x.length) false := by
      rw [hs2]; simp
    unfold canonSATVerifier runCodeVal
    dsimp only
    rw [hcode, hx, hpw, hpt, decodeWP_encodeWP]
    dsimp only
    rw [hofV, List.length_replicate, List.length_replicate]
    simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    cases evalWP constFalseLang (tBound.eval x.length) pV [pairWord x w] <;> simp
  refine ⟨red, hred, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hspec x]
  simp only [canonSAT, decide_eq_true_eq]
  have htle_of : ∀ w : Word, w.length ≤ qw.eval x.length →
      tV.eval (pairWord x w).length ≤ tBound.eval x.length := by
    intro w hw
    have hplen : (pairWord x w).length ≤ pairBound.eval x.length := by
      have hA := (PolyBound.linear.scale 2).eval_add_le (qw.add (PolyBound.const 1)) x.length
      have hB := qw.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hA hB
      simp only [pairWord_length, pairBound]; omega
    exact le_trans (tV.eval_mono hplen) (tV.eval_comp_le pairBound x.length)
  constructor
  · rintro ⟨w, hw, hVt⟩
    rcases hevV (pairWord x w) with ⟨rem, hev⟩
    obtain ⟨rem', hev'⟩ := evalWP_fuel_mono (htle_of w hw) hev
    have hw_le_red : w.length ≤ (red x).length := by
      have h1 : qw.eval x.length ≤
          (pairWord (List.replicate (qw.eval x.length) false)
            (List.replicate (tBound.eval x.length) false)).length := by
        rw [pairWord_length, List.length_replicate]; omega
      have h2 : (pairWord (List.replicate (qw.eval x.length) false)
            (List.replicate (tBound.eval x.length) false)).length ≤ (fstWord (red x)).length := by
        have h := sndWord_length_le (fstWord (red x))
        simp only [red, fstWord_pairWord, sndWord_pairWord] at h ⊢
        exact h
      exact le_trans hw (le_trans h1 (le_trans h2 (fstWord_length_le (red x))))
    refine ⟨w, hw_le_red, (hver x w).mpr ⟨hw, ?_⟩⟩
    rw [hev']; simpa [headBool_cons] using hVt
  · rintro ⟨w, _, hok⟩
    obtain ⟨hw, hrun⟩ := (hver x w).mp hok
    rcases hevV (pairWord x w) with ⟨rem, hev⟩
    obtain ⟨rem', hev'⟩ := evalWP_fuel_mono (htle_of w hw) hev
    rw [hev'] at hrun
    exact ⟨w, hw, by simpa [headBool_cons] using hrun⟩

/-- Exact length-padding map for `canonSAT`: replaces `extraPad` so that the output has exact
length `m` whenever `2 * (fstWord z).length + 1 ≤ m`, while preserving `canonSAT` membership. -/
def padCanonSAT (z : Word) (m : Nat) : Word :=
  pairWord (fstWord z) (List.replicate (m - (2 * (fstWord z).length + 1)) false)

/-- `padCanonSAT z m` has exact length `m` whenever `2 * (fstWord z).length + 1 ≤ m`. -/
theorem padCanonSAT_length {z : Word} {m : Nat} (h : 2 * (fstWord z).length + 1 ≤ m) :
    (padCanonSAT z m).length = m := by
  simp only [padCanonSAT, pairWord_length, List.length_replicate]; omega

/-- `padCanonSAT z m` preserves `canonSAT` membership whenever `2 * (fstWord z).length + 1 ≤ m`. -/
theorem canonSAT_padCanonSAT {z : Word} {m : Nat} (h : 2 * (fstWord z).length + 1 ≤ m) :
    canonSAT (padCanonSAT z m) = canonSAT z := by
  apply Bool.eq_iff_iff.mpr
  simp only [canonSAT, decide_eq_true_eq]
  have hVerEq : ∀ w, canonSATVerifier (padCanonSAT z m) w = canonSATVerifier z w := by
    intro w; simp [canonSATVerifier, padCanonSAT]
  constructor
  · rintro ⟨w, _, hok⟩
    rw [hVerEq] at hok
    have hleW : w.length ≤ (fstWord (sndWord (fstWord z))).length := by
      simp only [canonSATVerifier, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
    have hleZ : (fstWord (sndWord (fstWord z))).length ≤ z.length :=
      le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (fstWord_length_le z))
    exact ⟨w, le_trans hleW hleZ, hok⟩
  · rintro ⟨w, _, hok⟩
    have hleW : w.length ≤ (fstWord (sndWord (fstWord z))).length := by
      simp only [canonSATVerifier, Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.1
    have hleCore : (fstWord (sndWord (fstWord z))).length ≤ (fstWord z).length :=
      le_trans (fstWord_length_le _) (sndWord_length_le _)
    have hlePad : w.length ≤ (padCanonSAT z m).length := by
      rw [padCanonSAT_length h]; omega
    exact ⟨w, hlePad, by rw [hVerEq]; exact hok⟩

/-- Padding a `PolyFn` `f` to a polynomial target length `pm` is in `PolyFn`. -/
theorem polyFn_padCanonSAT {f : Word → Word} (hf : PolyFn f) (pm : PolyBound) :
    PolyFn (fun x => padCanonSAT (f x) (pm.eval x.length)) := by
  let coreFn : Word → Word := fun x => fstWord (f x)
  have hcore : PolyFn coreFn := polyFn_fst hf
  have hlen2 : PolyFn (fun x => false :: (coreFn x ++ coreFn x)) :=
    polyFn_consBit false (polyFn_append hcore hcore)
  have hdrop : PolyFn (fun x => (List.replicate (pm.eval x.length) false).drop
      (false :: (coreFn x ++ coreFn x)).length) :=
    polyFn_dropLen hlen2 (polyFn_polyUnary pm)
  exact (polyFn_pair hcore hdrop).congr (fun x => by
    simp only [padCanonSAT, coreFn, List.drop_replicate, List.length_cons, List.length_append]
    congr 2; omega)

/-- Recursive Boolean evaluation `evalBL k t` on a `k`-tuple of `canonSAT` instances. -/
noncomputable def evalBL : (k : Nat) → (Fin k → Word) → Bool
  | 0, _ => false
  | 1, t => canonSAT (t 0)
  | k + 2, t =>
      if (k + 2) % 2 = 0 then
        evalBL (k + 1) (fun i => t i.castSucc) && !canonSAT (t (Fin.last (k + 1)))
      else
        evalBL (k + 1) (fun i => t i.castSucc) || canonSAT (t (Fin.last (k + 1)))

/-- Dual recursive Boolean evaluation `evalCoBL k t` on a `k`-tuple of `canonSAT` instances. -/
noncomputable def evalCoBL : (k : Nat) → (Fin k → Word) → Bool
  | 0, _ => true
  | 1, t => !canonSAT (t 0)
  | k + 2, t =>
      if (k + 2) % 2 = 0 then
        evalCoBL (k + 1) (fun i => t i.castSucc) || canonSAT (t (Fin.last (k + 1)))
      else
        evalCoBL (k + 1) (fun i => t i.castSucc) && !canonSAT (t (Fin.last (k + 1)))

/-- Exact De Morgan duality: `evalCoBL k t = !evalBL k t` for every `k` and tuple `t`. -/
theorem evalCoBL_eq_not_evalBL : ∀ (k : Nat) (t : Fin k → Word), evalCoBL k t = !evalBL k t
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, t => by
      simp only [evalCoBL, evalBL]
      split_ifs
      · rw [evalCoBL_eq_not_evalBL (k + 1)]
        cases evalBL (k + 1) (fun i => t i.castSucc) <;> cases canonSAT (t (Fin.last (k + 1))) <;> rfl
      · rw [evalCoBL_eq_not_evalBL (k + 1)]
        cases evalBL (k + 1) (fun i => t i.castSucc) <;> cases canonSAT (t (Fin.last (k + 1))) <;> rfl

/-- Canonical `≤_m^p`-complete language for `InBH InNP k`. -/
noncomputable def canonBL (k : Nat) : Lang := fun w => evalBL k (decodeTuple k w)

/-- Canonical `≤_m^p`-complete language for `InCoBH InNP k`. -/
noncomputable def canonCoBL (k : Nat) : Lang := fun w => evalCoBL k (decodeTuple k w)

/-- Exact complement relation `canonCoBL k = complLang (canonBL k)`. -/
theorem canonCoBL_eq_compl_canonBL (k : Nat) : canonCoBL k = complLang (canonBL k) := by
  funext w; exact evalCoBL_eq_not_evalBL k (decodeTuple k w)

/-- `canonBL k` belongs to `InBH InNP k` for every `k`. -/
theorem canonBL_inBH : ∀ k : Nat, InBH InNP k (canonBL k)
  | 0 => fun _ => rfl
  | 1 =>
      closedBoolClass_inNP.pullback ⟨fun w => nthWordVal 0 w, polyFn_nthConst 0 polyFn_id,
        fun _ => rfl⟩ canonSAT_inNP
  | k + 2 => by
      have ih := canonBL_inBH (k + 1)
      have hlast : InNP (fun w => canonSAT (nthWordVal (k + 1) w)) :=
        closedBoolClass_inNP.pullback ⟨fun w => nthWordVal (k + 1) w,
          polyFn_nthConst (k + 1) polyFn_id, fun _ => rfl⟩ canonSAT_inNP
      simp only [InBH]
      split_ifs with heven
      · refine ⟨canonBL (k + 1), fun w => canonSAT (nthWordVal (k + 1) w), ih, hlast, fun w => ?_⟩
        simp only [canonBL, evalBL, heven, ↓reduceIte, diffLang]; rfl
      · refine ⟨canonBL (k + 1), fun w => canonSAT (nthWordVal (k + 1) w), ih, hlast, fun w => ?_⟩
        simp only [canonBL, evalBL, heven, ↓reduceIte, unionLang]; rfl

/-- `canonCoBL k` belongs to `InCoBH InNP k` for every `k`. -/
theorem canonCoBL_inCoBH (k : Nat) : InCoBH InNP k (canonCoBL k) := by
  rw [InCoBH, CoClass, canonCoBL_eq_compl_canonBL, complLang_complLang]
  exact canonBL_inBH k

/-- `canonBL k` is `≤_m^p`-hard for `InBH InNP k` for every `k ≥ 1`. -/
theorem canonBL_hard_for_inBH :
    ∀ {k : Nat}, 1 ≤ k → ∀ {L : Lang}, InBH InNP k L → PolyManyOneRed L (canonBL k) := by
  intro k
  induction k with
  | zero => intro h; cases h
  | succ k ih =>
      cases k with
      | zero =>
          intro _ L hL
          obtain ⟨f, hf, hspec⟩ := canonSAT_hard_for_inNP hL
          refine ⟨fun x => encodeTuple (fun _ : Fin 1 => f x),
            polyFn_encodeTuple (fun _ : Fin 1 => f) (fun _ => hf), fun x => ?_⟩
          simp only [canonBL, decodeTuple_encodeTuple, evalBL, hspec x]
      | succ r =>
          intro _ L hL
          simp only [InBH] at hL
          split_ifs at hL with heven
          · rcases hL with ⟨A, B, hA, hB, hspec⟩
            obtain ⟨fA, hfA, hredA⟩ := ih (Nat.succ_pos r) hA
            obtain ⟨fB, hfB, hredB⟩ := canonSAT_hard_for_inNP hB
            let fs : Fin (r + 2) → Word → Word := fun i x =>
              if hi : i.1 < r + 1 then decodeTuple (r + 1) (fA x) ⟨i.1, hi⟩ else fB x
            have hfs : ∀ i, PolyFn (fs i) := fun i => by
              dsimp only [fs]; split_ifs with hi
              · exact polyFn_nthConst i.1 hfA
              · exact hfB
            refine ⟨fun x => encodeTuple (fun i => fs i x), polyFn_encodeTuple fs hfs, fun x => ?_⟩
            simp only [canonBL, decodeTuple_encodeTuple, evalBL, heven, ↓reduceIte, hspec x,
              diffLang, hredA x, hredB x]
            have hinit : (fun i : Fin (r + 1) => fs i.castSucc x) = decodeTuple (r + 1) (fA x) := by
              funext i; simp [fs, i.2]
            have hlast : fs (Fin.last (r + 1)) x = fB x := by simp [fs]
            rw [hinit, hlast]
          · rcases hL with ⟨A, B, hA, hB, hspec⟩
            obtain ⟨fA, hfA, hredA⟩ := ih (Nat.succ_pos r) hA
            obtain ⟨fB, hfB, hredB⟩ := canonSAT_hard_for_inNP hB
            let fs : Fin (r + 2) → Word → Word := fun i x =>
              if hi : i.1 < r + 1 then decodeTuple (r + 1) (fA x) ⟨i.1, hi⟩ else fB x
            have hfs : ∀ i, PolyFn (fs i) := fun i => by
              dsimp only [fs]; split_ifs with hi
              · exact polyFn_nthConst i.1 hfA
              · exact hfB
            refine ⟨fun x => encodeTuple (fun i => fs i x), polyFn_encodeTuple fs hfs, fun x => ?_⟩
            simp only [canonBL, decodeTuple_encodeTuple, evalBL, heven, ↓reduceIte, hspec x,
              unionLang, hredA x, hredB x]
            have hinit : (fun i : Fin (r + 1) => fs i.castSucc x) = decodeTuple (r + 1) (fA x) := by
              funext i; simp [fs, i.2]
            have hlast : fs (Fin.last (r + 1)) x = fB x := by simp [fs]
            rw [hinit, hlast]

/-- `canonCoBL k` is `≤_m^p`-hard for `InCoBH InNP k` for every `k ≥ 1`. -/
theorem canonCoBL_hard_for_inCoBH {k : Nat} (hk : 1 ≤ k) {L : Lang} (hL : InCoBH InNP k L) :
    PolyManyOneRed L (canonCoBL k) := by
  have h := polyManyOneRed_compl (canonBL_hard_for_inBH hk hL)
  rw [complLang_complLang, ← canonCoBL_eq_compl_canonBL] at h
  exact h

end PNP.CK96
