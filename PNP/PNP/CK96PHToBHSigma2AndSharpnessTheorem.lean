/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.CK96HardEasySequenceCollapseCore

/-!
# Chang–Kadin (1996): Full PH Collapse to `BH(Σ_2^P)`, Collapse Algebra, and Query Sharpness

This module completes the core collapse theorems and sharpness lower bounds for the Chang–Kadin
(1996) theorem (*The Boolean Hierarchy and the Polynomial Hierarchy: A Closer Connection*,
SIAM J. Comput. 25(2):340–354, doi:10.1137/s0097539790178069).

## Contents

1. **Boolean Hierarchy Collapse Algebra & Polynomial Hierarchy Upward Collapse:**
   - Monotonicity `BH_{k₁}(C) ⊆ BH_{k₂}(C)` (`k₁ ≤ k₂`) and alternation inclusion
     `co-BH_k(C) ⊆ BH_{k+1}(C)` for every `ClosedBoolClass C`.
   - Equivalence of `co-BH_k(C) ⊆ BH_k(C)` and `BH_{k+1}(C) ⊆ BH_k(C)`, and full upward collapse
     of all higher Boolean hierarchy levels (`m ≥ k`) to `BH_k(C) = co-BH_k(C)`.
   - Upward collapse of the Polynomial Hierarchy: `Σ_m^P ⊆ Π_m^P` (`m ≥ 1`) collapses every level
     `Σ_n^P`, `Π_n^P` (`n ≥ m`) and all of `PH` to `Σ_m^P`.
2. **Full `PH` Collapse Flagship Theorems:**
   - Unconditional Chang–Kadin collapse from `co-BH_k(NP) ⊆ BH_k(NP)` (`k ≥ 1`):
     `co-NP ⊆ NP/poly`, `Σ_3^P = Π_3^P`, `PH = BH_{2k-1}(Σ_2^P) ⊆ P^{Σ_2^P[⌈log₂(2k)⌉]} ⊆ Δ_3^P`.
   - Sharper lifted collapse: when additionally `co-BH_k(Σ_2^P) ⊆ BH_k(Σ_2^P)`, all of `PH`
     collapses further to exact `BH_k(Σ_2^P) ⊆ P^{Σ_2^P[⌈log₂(k+1)⌉]} ⊆ Δ_3^P`.
   - Explicit `k = 1` (`NP = co-NP ⇒ PH = NP`) and `k = 2` (`DP = co-DP ⇒ PH = BH_3(Σ_2^P) ⊆
     P^{Σ_2^P[2]} ⊆ Δ_3^P`) specializations.
3. **Sharpness Lower Bounds & Executable `decide` Witnesses:**
   - Mind-change lower bound showing `k`-alternation parity on a monotone chain cannot be captured
     below level `k` (including the explicit `k = 2` XOR separation from level 1).
   - Exact adaptive query complexity `⌈log₂(k + 1)⌉` for deciding threshold parity in
     `ThresholdQueryTree k`, proving both the matching upper bound and the matching lower bound.
   - Finite executable `decide` witnesses for binary-search threshold trees (`k = 2, 3, 4`) and
     the `k = 3` maximal hard-tuple telescoping chain of length `2k - 1 = 5`.

## Relationship to Prior Work

The `k`-level Boolean hierarchy collapse mechanism originates with Kadin (1988) and is tightened
to `BH` over `Σ_2^P` by Chang & Kadin (1996); all theorems below are formalized within the
first-principles `WordProg` polynomial-time model developed in the companion CK96 core modules.
-/

namespace PNP.CK96

/-! ## Section 1: Boolean Hierarchy Collapse Algebra & Polynomial Hierarchy Upward Collapse -/

/-- Extensionality for `InBH C k`: if two languages agree on all words, membership in `InBH C k`
is preserved. -/
theorem inBH_congr {C : CompClass} (hC : ClosedBoolClass C) :
    ∀ (k : Nat) {L₁ L₂ : Lang}, (∀ x, L₁ x = L₂ x) → InBH C k L₁ → InBH C k L₂
  | 0, _, _, hEq, hL => fun x => by rw [← hEq x]; exact hL x
  | 1, _, _, hEq, hL => hC.pullback ⟨id, polyFn_id, fun x => hEq x |>.symm⟩ hL
  | k + 2, _, _, hEq, hL => by
      simp only [InBH] at hL ⊢
      split_ifs at hL ⊢
      · rcases hL with ⟨A, B, hA, hB, hspec⟩
        exact ⟨A, B, hA, hB, fun x => by rw [← hEq x, hspec x]⟩
      · rcases hL with ⟨A, B, hA, hB, hspec⟩
        exact ⟨A, B, hA, hB, fun x => by rw [← hEq x, hspec x]⟩

/-- Extensionality for `InCoBH C k`. -/
theorem inCoBH_congr {C : CompClass} (hC : ClosedBoolClass C) (k : Nat) {L₁ L₂ : Lang}
    (hEq : ∀ x, L₁ x = L₂ x) (hL : InCoBH C k L₁) : InCoBH C k L₂ :=
  inBH_congr hC k (fun x => by simp [complLang, hEq x]) hL

/-- Helper: appending a `constFalseLang` layer to a decreasing chain preserves `chainCount`. -/
private theorem chainCount_extend_false {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (Cs : Fin k₁ → Lang)
    (x : Word) :
    chainCount (fun i : Fin k₂ => if hi : i.1 < k₁ then Cs ⟨i.1, hi⟩ else constFalseLang) x =
      chainCount Cs x := by
  unfold chainCount
  refine Finset.card_bij (fun i hi =>
    ⟨i.1, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hge
      simp only [hge, ↓reduceDIte, constFalseLang] at hi
      cases hi⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hlt : i.1 < k₁
    · simpa [hlt] using hi
    · simp [hlt, constFalseLang] at hi
  · intro a _ b _ hab
    exact Fin.ext (Fin.mk.inj hab)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨⟨b.1, lt_of_lt_of_le b.2 hle⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, b.2, ↓reduceDIte]
    exact hb

/-- Monotonicity of the Boolean Hierarchy: `k₁ ≤ k₂ → BH_{k₁}(C) ⊆ BH_{k₂}(C)` for any
`ClosedBoolClass C`. -/
theorem inBH_mono {C : CompClass} (hC : ClosedBoolClass C) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    {L : Lang} (hL : InBH C k₁ L) : InBH C k₂ L := by
  cases k₁ with
  | zero =>
      cases k₂ with
      | zero => exact hL
      | succ k₂' =>
          have hNest : InBHNested C (k₂' + 1) L := by
            refine ⟨fun _ => constFalseLang, fun _ => hC.constFalse,
              fun _ _ _ _ h => by simp [constFalseLang] at h, fun x => ?_⟩
            have hzero : chainCount (fun _ : Fin (k₂' + 1) => constFalseLang) x = 0 := by
              unfold chainCount
              simp [constFalseLang]
            rw [hzero, hL x]; rfl
          exact inBHNested_imp_inBH (Nat.succ_pos k₂') hNest
  | succ k₁' =>
      have hk₁ : 1 ≤ k₁' + 1 := Nat.succ_pos k₁'
      have hk₂ : 1 ≤ k₂ := le_trans hk₁ hle
      obtain ⟨Cs, hCsC, hCsMono, hSpec⟩ := inBH_imp_inBHNested hC hk₁ hL
      let Cs' : Fin k₂ → Lang := fun i =>
        if hi : i.1 < k₁' + 1 then Cs ⟨i.1, hi⟩ else constFalseLang
      have hCs'C : ∀ i : Fin k₂, C (Cs' i) := by
        intro i; dsimp only [Cs']; split_ifs
        · exact hCsC _
        · exact hC.constFalse
      have hCs'Mono : ∀ i j : Fin k₂, i ≤ j → ∀ x, Cs' j x = true → Cs' i x = true := by
        intro i j hij x hj
        dsimp only [Cs'] at hj ⊢
        split_ifs at hj with hltj
        · have hlti : i.1 < k₁' + 1 := lt_of_le_of_lt hij hltj
          simp only [hlti, ↓reduceDIte]
          exact hCsMono ⟨i.1, hlti⟩ ⟨j.1, hltj⟩ hij x hj
        · simp [constFalseLang] at hj
      have hSpec' : ∀ x, L x = decide (chainCount Cs' x % 2 = 1) := by
        intro x
        rw [hSpec x, chainCount_extend_false hle Cs x]
      exact inBHNested_imp_inBH hk₂ ⟨Cs', hCs'C, hCs'Mono, hSpec'⟩

/-- Complement monotonicity of the Boolean Hierarchy: `k₁ ≤ k₂ → co-BH_{k₁}(C) ⊆ co-BH_{k₂}(C)`. -/
theorem inCoBH_mono {C : CompClass} (hC : ClosedBoolClass C) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    {L : Lang} (hL : InCoBH C k₁ L) : InCoBH C k₂ L :=
  inBH_mono hC hle hL

/-- Helper: prepending `constTrueLang` to a chain of length `k` increments `chainCount` by `1`. -/
private theorem chainCount_prepend_true {k : Nat} (Cs : Fin k → Lang) (x : Word) :
    chainCount (fun i : Fin (k + 1) =>
      if h0 : i.1 = 0 then constTrueLang else Cs ⟨i.1 - 1, by omega⟩) x =
    chainCount Cs x + 1 := by
  let B : Fin (k + 1) → Lang := fun i =>
    if h0 : i.1 = 0 then constTrueLang else Cs ⟨i.1 - 1, by omega⟩
  have hmem0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∈
      Finset.univ.filter (fun i : Fin (k + 1) => B i x = true) := by
    simp [B, constTrueLang]
  have hsplit : (Finset.univ.filter fun i : Fin (k + 1) => B i x = true) =
      insert ⟨0, Nat.succ_pos k⟩
        ((Finset.univ.filter fun j : Fin k => Cs j x = true).map
          ⟨Fin.succ, Fin.succ_injective k⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    cases i using Fin.cases with
    | zero => simp [B, constTrueLang]
    | succ j =>
        have hne : j.succ ≠ (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [hne, false_or, Fin.succ_inj, exists_eq_right, B,
          Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
  have hnotmem : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) ∉
      (Finset.univ.filter fun j : Fin k => Cs j x = true).map
        ⟨Fin.succ, Fin.succ_injective k⟩ := by
    simp
  unfold chainCount
  change (Finset.univ.filter fun i : Fin (k + 1) => B i x = true).card = _
  rw [hsplit, Finset.card_insert_of_notMem hnotmem, Finset.card_map]

/-- Alternation inclusion: `co-BH_k(C) ⊆ BH_{k+1}(C)` for every `ClosedBoolClass C` and `k`. -/
theorem inCoBH_subset_inBH_succ {C : CompClass} (hC : ClosedBoolClass C) (k : Nat)
    {L : Lang} (hL : InCoBH C k L) : InBH C (k + 1) L := by
  cases k with
  | zero =>
      have hEq : ∀ x, L x = constTrueLang x := fun x => by
        have hx := hL x
        simp only [complLang, Bool.not_eq_false'] at hx
        exact hx
      exact inBH_congr hC 1 (fun x => (hEq x).symm) hC.constTrue
  | succ k' =>
      obtain ⟨Cs, hCsC, hCsMono, hSpec⟩ := inBH_imp_inBHNested hC (Nat.succ_pos k') hL
      let B : Fin (k' + 2) → Lang := fun i =>
        if h0 : i.1 = 0 then constTrueLang else Cs ⟨i.1 - 1, by omega⟩
      have hBC : ∀ i : Fin (k' + 2), C (B i) := by
        intro i; dsimp only [B]; split_ifs
        · exact hC.constTrue
        · exact hCsC _
      have hBMono : ∀ i j : Fin (k' + 2), i ≤ j → ∀ x, B j x = true → B i x = true := by
        intro i j hij x hj
        dsimp only [B] at hj ⊢
        by_cases hi : i.1 = 0
        · simp [hi, constTrueLang]
        · by_cases hj0 : j.1 = 0
          · exfalso; have : i.1 ≤ j.1 := hij; omega
          · simp only [hi, hj0, ↓reduceDIte] at hj ⊢
            exact hCsMono ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
              (Nat.sub_le_sub_right hij 1) x hj
      have hSpecB : ∀ x, L x = decide (chainCount B x % 2 = 1) := by
        intro x
        have hc := hSpec x
        simp only [complLang] at hc
        have hcnt := chainCount_prepend_true Cs x
        change chainCount B x = chainCount Cs x + 1 at hcnt
        rw [hcnt]
        cases hLx : L x with
        | true =>
            rw [hLx] at hc
            have h0 : chainCount Cs x % 2 ≠ 1 := by simpa using hc
            have : (chainCount Cs x + 1) % 2 = 1 := by omega
            simp [this]
        | false =>
            rw [hLx] at hc
            have h1 : chainCount Cs x % 2 = 1 := by simpa using hc
            have : (chainCount Cs x + 1) % 2 ≠ 1 := by omega
            simp [this]
      exact inBHNested_imp_inBH (Nat.succ_pos _) ⟨B, hBC, hBMono, hSpecB⟩

/-- Dual alternation inclusion: `BH_k(C) ⊆ co-BH_{k+1}(C)` for every `ClosedBoolClass C` and `k`. -/
theorem inBH_subset_inCoBH_succ {C : CompClass} (hC : ClosedBoolClass C) (k : Nat)
    {L : Lang} (hL : InBH C k L) : InCoBH C (k + 1) L := by
  have hCo : InCoBH C k (complLang L) := by
    simpa [InCoBH, CoClass, complLang_complLang] using hL
  exact inCoBH_subset_inBH_succ hC k hCo

/-- Symmetry of Boolean Hierarchy level collapse: `co-BH_k(C) ⊆ BH_k(C)` implies
`BH_k(C) ⊆ co-BH_k(C)` (hence `BH_k(C) = co-BH_k(C)`). -/
theorem bh_eq_cobh_symm {C : CompClass} {k : Nat}
    (hCol : ∀ L : Lang, InCoBH C k L → InBH C k L) :
    ∀ L : Lang, InBH C k L → InCoBH C k L := by
  intro L hL
  have hCo : InCoBH C k (complLang L) := by
    simpa [InCoBH, CoClass, complLang_complLang] using hL
  exact hCol (complLang L) hCo

/-- One-step unfolding of `InBH C (m + 2) L` without unfolding the inner level `InBH C (m + 1)`. -/
private theorem inBH_add_two_iff {C : CompClass} (m : Nat) (L : Lang) :
    InBH C (m + 2) L ↔
      if (m + 2) % 2 = 0 then
        ∃ A B : Lang, InBH C (m + 1) A ∧ C B ∧ ∀ x, L x = diffLang A B x
      else
        ∃ A B : Lang, InBH C (m + 1) A ∧ C B ∧ ∀ x, L x = unionLang A B x := by
  conv_lhs => unfold InBH
  split_ifs <;> rfl

/-- Single-step upward Boolean Hierarchy collapse: if `1 ≤ k` and `co-BH_k(C) ⊆ BH_k(C)`, then
`BH_{k+1}(C) ⊆ BH_k(C)`. -/
theorem bh_eq_cobh_imp_bh_succ {C : CompClass} (hC : ClosedBoolClass C) {k : Nat} (hk : 1 ≤ k)
    (hCol : ∀ L : Lang, InCoBH C k L → InBH C k L) :
    ∀ L : Lang, InBH C (k + 1) L → InBH C k L := by
  have hSym := bh_eq_cobh_symm hCol
  intro L hL
  cases k with
  | zero => omega
  | succ k' =>
      cases k' with
      | zero =>
          -- `k = 1`: `L = A \ B` with `A, B ∈ C`; then `complLang L = complLang A ∪ B ∈ C`.
          have hL' := (inBH_add_two_iff 0 L).mp hL
          simp only [show (2 : Nat) % 2 = 0 from rfl, ↓reduceIte] at hL'
          rcases hL' with ⟨A, B, hA, hB, hspec⟩
          have hcA : C (complLang A) := hSym A hA
          have hUnion : C (unionLang (complLang A) B) := hC.union hcA hB
          have hCompEq : ∀ x, complLang L x = unionLang (complLang A) B x := by
            intro x; simp [complLang, diffLang, unionLang, hspec x]
          have hCoL : InCoBH C 1 L := inBH_congr hC 1 (fun x => (hCompEq x).symm) hUnion
          exact hCol L hCoL
      | succ k'' =>
          -- `k = k'' + 2 ≥ 2`.
          have hL' := (inBH_add_two_iff (k'' + 1) L).mp hL
          split_ifs at hL' with heven
          · -- `k + 1` is even, so `k` is odd (`k % 2 ≠ 0`): `L = A \ B` with `A ∈ BH_k`, `B ∈ C`.
            rcases hL' with ⟨A, B, hA, hB, hspec⟩
            have hcA : InBH C (k'' + 2) (complLang A) := hSym A hA
            have hkOdd : (k'' + 2) % 2 ≠ 0 := by omega
            have hcA' := (inBH_add_two_iff k'' (complLang A)).mp hcA
            simp only [hkOdd, ↓reduceIte] at hcA'
            rcases hcA' with ⟨A', B', hA', hB', hspecA⟩
            have hUnion : InBH C (k'' + 2) (unionLang A' (unionLang B' B)) :=
              (inBH_add_two_iff k'' _).mpr (by
                simp only [hkOdd, ↓reduceIte]
                exact ⟨A', unionLang B' B, hA', hC.union hB' hB, fun _ => rfl⟩)
            have hCompEq : ∀ x, complLang L x = unionLang A' (unionLang B' B) x := by
              intro x
              have h1 := hspec x
              have h2 := hspecA x
              simp only [complLang, diffLang, unionLang] at h1 h2 ⊢
              rw [h1, Bool.not_and, Bool.not_not, h2, Bool.or_assoc]
            have hCoL : InCoBH C (k'' + 2) L :=
              inBH_congr hC (k'' + 2) (fun x => (hCompEq x).symm) hUnion
            exact hCol L hCoL
          · -- `k + 1` is odd, so `k` is even (`k % 2 = 0`): `L = A ∪ B` with `A ∈ BH_k`, `B ∈ C`.
            rcases hL' with ⟨A, B, hA, hB, hspec⟩
            have hcA : InBH C (k'' + 2) (complLang A) := hSym A hA
            have hkEven : (k'' + 2) % 2 = 0 := by omega
            have hcA' := (inBH_add_two_iff k'' (complLang A)).mp hcA
            simp only [hkEven, ↓reduceIte] at hcA'
            rcases hcA' with ⟨A', B', hA', hB', hspecA⟩
            have hDiff : InBH C (k'' + 2) (diffLang A' (unionLang B' B)) :=
              (inBH_add_two_iff k'' _).mpr (by
                simp only [hkEven, ↓reduceIte]
                exact ⟨A', unionLang B' B, hA', hC.union hB' hB, fun _ => rfl⟩)
            have hCompEq : ∀ x, complLang L x = diffLang A' (unionLang B' B) x := by
              intro x
              have h1 := hspec x
              have h2 := hspecA x
              simp only [complLang, diffLang, unionLang] at h1 h2 ⊢
              rw [h1, Bool.not_or, h2, Bool.not_or, Bool.and_assoc]
            have hCoL : InCoBH C (k'' + 2) L :=
              inBH_congr hC (k'' + 2) (fun x => (hCompEq x).symm) hDiff
            exact hCol L hCoL

/-- Exact characterization of Boolean Hierarchy collapse at level `k ≥ 1`:
`co-BH_k(C) ⊆ BH_k(C)` holds if and only if `BH_{k+1}(C) ⊆ BH_k(C)`. -/
theorem bh_eq_cobh_iff_bh_succ_eq_bh {C : CompClass} (hC : ClosedBoolClass C) {k : Nat}
    (hk : 1 ≤ k) :
    (∀ L : Lang, InCoBH C k L → InBH C k L) ↔ (∀ L : Lang, InBH C (k + 1) L → InBH C k L) := by
  constructor
  · exact bh_eq_cobh_imp_bh_succ hC hk
  · intro hSucc L hL
    exact hSucc L (inCoBH_subset_inBH_succ hC k hL)

/-- **Full Upward Boolean Hierarchy Collapse (`bh_eq_cobh_collapses_all_higher_levels`):**
For any `ClosedBoolClass C` and `k ≥ 1`, if `co-BH_k(C) ⊆ BH_k(C)`, then every higher level
`m ≥ k` collapses to `BH_k(C) = co-BH_k(C)`. -/
theorem bh_eq_cobh_collapses_all_higher_levels {C : CompClass} (hC : ClosedBoolClass C) {k : Nat}
    (hk : 1 ≤ k) (hCol : ∀ L : Lang, InCoBH C k L → InBH C k L) :
    ∀ m : Nat, k ≤ m →
      ∀ L : Lang, (InBH C m L ↔ InBH C k L) ∧ (InCoBH C m L ↔ InBH C k L) := by
  have hSym := bh_eq_cobh_symm hCol
  have hStep : ∀ d : Nat, ∀ L : Lang, InBH C (k + d) L → InBH C k L := by
    intro d
    induction d with
    | zero => intro L hL; simpa using hL
    | succ d ih =>
        intro L hL
        have hColD : ∀ M : Lang, InCoBH C (k + d) M → InBH C (k + d) M := fun M hM =>
          inBH_mono hC (Nat.le_add_right k d)
            (hCol M (ih (complLang M) hM))
        exact ih L (bh_eq_cobh_imp_bh_succ hC (by omega) hColD L (by simpa [Nat.add_assoc] using hL))
  intro m hkm L
  have hDown : ∀ M : Lang, InBH C m M → InBH C k M := by
    intro M hM
    have hm : k + (m - k) = m := Nat.add_sub_of_le hkm
    rw [← hm] at hM
    exact hStep (m - k) M hM
  have hUp : ∀ M : Lang, InBH C k M → InBH C m M := fun _ hM => inBH_mono hC hkm hM
  constructor
  · exact ⟨hDown L, hUp L⟩
  · constructor
    · intro hCo
      exact hCol L (hDown (complLang L) hCo)
    · intro hLk
      exact hUp (complLang L) (hSym L hLk)

/-- **Polynomial Hierarchy Upward Collapse (`ph_upward_collapse`):**
If `Σ_m^P ⊆ Π_m^P` for some `m ≥ 1`, then every higher level `n ≥ m` collapses:
`Σ_n^P = Π_n^P = Σ_m^P`. -/
theorem ph_upward_collapse {m : Nat} (hm : 1 ≤ m)
    (hCol : ∀ L : Lang, InSigmaP m L → InPiP m L) :
    ∀ n : Nat, m ≤ n →
      ∀ L : Lang, (InSigmaP n L ↔ InSigmaP m L) ∧ (InPiP n L ↔ InSigmaP m L) := by
  have hPiToSigma : ∀ L : Lang, InPiP m L → InSigmaP m L := by
    intro L hL
    have h1 := hCol (complLang L) hL
    simpa [InPiP, CoClass, complLang_complLang] using h1
  have hStep : ∀ d : Nat, ∀ L : Lang, InSigmaP (m + d) L → InSigmaP m L := by
    intro d
    induction d with
    | zero => intro L hL; simpa using hL
    | succ d ih =>
        intro L hL
        have hPiD : ∀ M : Lang, InPiP (m + d) M → InSigmaP m M := fun M hM =>
          hPiToSigma M (ih (complLang M) hM)
        have hL' : ExistsOp (InPiP (m + d)) L := by
          rw [← Nat.add_assoc] at hL
          exact hL
        have hEx : ExistsOp (InSigmaP m) L := existsOp_mono hPiD hL'
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        exact existsOp_idempotent (closedBoolClass_inPiP m') hEx
  intro n hmn L
  have hSigmaDown : ∀ M : Lang, InSigmaP n M → InSigmaP m M := by
    intro M hM
    have hn : m + (n - m) = n := Nat.add_sub_of_le hmn
    rw [← hn] at hM
    exact hStep (n - m) M hM
  have hSigmaUp : InSigmaP m L → InSigmaP n L := inSigmaP_mono hmn
  constructor
  · exact ⟨hSigmaDown L, hSigmaUp⟩
  · constructor
    · intro hPi
      exact hPiToSigma L (hSigmaDown (complLang L) hPi)
    · intro hSm
      exact inPiP_mono hmn (hCol L hSm)

/-- Corollary: when `Σ_m^P ⊆ Π_m^P` (`m ≥ 1`), the entire Polynomial Hierarchy `InPH` coincides
with `InSigmaP m`. -/
theorem inPH_iff_inSigmaP_of_collapse {m : Nat} (hm : 1 ≤ m)
    (hCol : ∀ L : Lang, InSigmaP m L → InPiP m L) (L : Lang) :
    InPH L ↔ InSigmaP m L := by
  constructor
  · rintro ⟨n, hn⟩
    by_cases hmn : m ≤ n
    · exact ((ph_upward_collapse hm hCol n hmn L).1).mp hn
    · exact inSigmaP_mono (by omega) hn
  · intro hL
    exact ⟨m, hL⟩

/-! ## Section 2: Chang–Kadin Full `PH` Collapse Flagship Theorems -/

/-- From `co-BH_k(NP) ⊆ BH_k(NP)` (`k ≥ 1`), `Σ_3^P` coincides with `Π_3^P`. -/
theorem ck96_bh_collapse_sigma3_iff_pi3 {k : Nat} (hk : 1 ≤ k)
    (hCol : ∀ L : Lang, InCoBH InNP k L → InBH InNP k L) (L : Lang) :
    InSigmaP 3 L ↔ InPiP 3 L := by
  have hS3ToP3 : ∀ M : Lang, InSigmaP 3 M → InPiP 3 M := fun M hM =>
    (ck96_bh_collapse_sigma3_in_bh_sigma2 hk hCol M hM |> ck96_bh_sigma2_subset_sigma3_inter_pi3).2
  constructor
  · exact hS3ToP3 L
  · intro hPi
    have h1 := hS3ToP3 (complLang L) hPi
    simpa [InPiP, CoClass, complLang_complLang] using h1

/-- **Chang–Kadin (1996) Full Polynomial Hierarchy Collapse Flagship Theorem
(`ck96_bh_collapse_collapses_full_ph`):**
If `co-BH_k(NP) ⊆ BH_k(NP)` for any level `k ≥ 1`, then:
1. `co-NP ⊆ NP/poly` (Kadin's sparse-advice intermediate collapse);
2. `Σ_3^P = Π_3^P`;
3. Every level `Σ_m^P` and `Π_m^P` of the Polynomial Hierarchy lies inside `BH_{2k-1}(Σ_2^P)`;
4. `PH = BH_{2k-1}(Σ_2^P)` (exact class equality);
5. `PH ⊆ P^{Σ_2^P[⌈log₂(2k)⌉]}` (logarithmic bounded adaptive queries to a `Σ_2^P` oracle);
6. `PH ⊆ Δ_3^P` (`P^{Σ_2^P}`). -/
theorem ck96_bh_collapse_collapses_full_ph {k : Nat} (hk : 1 ≤ k)
    (hCol : ∀ L : Lang, InCoBH InNP k L → InBH InNP k L) :
    (∀ L : Lang, InCoNP L → InNPPoly L) ∧
    (∀ L : Lang, InSigmaP 3 L ↔ InPiP 3 L) ∧
    (∀ m : Nat, ∀ L : Lang,
      (InSigmaP m L → InBH (InSigmaP 2) (2 * k - 1) L) ∧
      (InPiP m L → InBH (InSigmaP 2) (2 * k - 1) L)) ∧
    (∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) (2 * k - 1) L) ∧
    (∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) (Nat.clog 2 (2 * k)) L) ∧
    (∀ L : Lang, InPH L → InDeltaP 3 L) := by
  have hAdv := ck96_bh_collapse_implies_conp_in_nppoly hk hCol
  have hS3P3 := ck96_bh_collapse_sigma3_iff_pi3 hk hCol
  have hPH_S3 : ∀ L : Lang, InPH L ↔ InSigmaP 3 L :=
    inPH_iff_inSigmaP_of_collapse (by omega) (fun L => (hS3P3 L).mp)
  have hS3_BH : ∀ L : Lang, InSigmaP 3 L → InBH (InSigmaP 2) (2 * k - 1) L :=
    ck96_bh_collapse_sigma3_in_bh_sigma2 hk hCol
  have hPH_BH : ∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) (2 * k - 1) L := by
    intro L
    constructor
    · intro hL; exact hS3_BH L ((hPH_S3 L).mp hL)
    · intro hBH
      exact ⟨3, (ck96_bh_sigma2_subset_sigma3_inter_pi3 hBH).1⟩
  have hLevels : ∀ m : Nat, ∀ L : Lang,
      (InSigmaP m L → InBH (InSigmaP 2) (2 * k - 1) L) ∧
      (InPiP m L → InBH (InSigmaP 2) (2 * k - 1) L) := by
    intro m L
    constructor
    · intro hSm; exact (hPH_BH L).mp ⟨m, hSm⟩
    · intro hPm; exact (hPH_BH L).mp ⟨m + 1, inPiP_subset_inSigmaP_succ m hPm⟩
  have hBQ : ∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) (Nat.clog 2 (2 * k)) L := by
    intro L hL
    have hBH := (hPH_BH L).mp hL
    have hq := ck96_bh_sigma2_in_bounded_log_queries (by omega : 1 ≤ 2 * k - 1) hBH
    have heq : 2 * k - 1 + 1 = 2 * k := by omega
    rwa [heq] at hq
  have hD3 : ∀ L : Lang, InPH L → InDeltaP 3 L := fun L hL =>
    inPBoundedQuery_subset_inPOracle (hBQ L hL)
  exact ⟨hAdv, hS3P3, hLevels, hPH_BH, hBQ, hD3⟩

/-- **Lifted Sharp `BH_k(Σ_2^P)` Collapse (`ck96_lifted_bh_k_sigma2_collapse`):**
Combining `ck96_bh_collapse_collapses_full_ph` with the Boolean Hierarchy collapse algebra: if
both `co-BH_k(NP) ⊆ BH_k(NP)` and the lifted hypothesis `co-BH_k(Σ_2^P) ⊆ BH_k(Σ_2^P)` hold for
`k ≥ 1`, then `BH_{2k-1}(Σ_2^P)` collapses further to exact `BH_k(Σ_2^P)`, giving:
1. `PH = BH_k(Σ_2^P)`,
2. `PH ⊆ P^{Σ_2^P[⌈log₂(k + 1)⌉]}`, and
3. `PH ⊆ Δ_3^P`. -/
theorem ck96_lifted_bh_k_sigma2_collapse {k : Nat} (hk : 1 ≤ k)
    (hColNP : ∀ L : Lang, InCoBH InNP k L → InBH InNP k L)
    (hColS2 : ∀ L : Lang, InCoBH (InSigmaP 2) k L → InBH (InSigmaP 2) k L) :
    (∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) k L) ∧
    (∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) (Nat.clog 2 (k + 1)) L) ∧
    (∀ L : Lang, InPH L → InDeltaP 3 L) := by
  have hFull := ck96_bh_collapse_collapses_full_ph hk hColNP
  have hAlg := bh_eq_cobh_collapses_all_higher_levels closedBoolClass_inSigma2 hk hColS2
    (2 * k - 1) (by omega)
  have hPH_BHk : ∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) k L := fun L =>
    (hFull.2.2.2.1 L).trans (hAlg L).1
  have hBQ : ∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) (Nat.clog 2 (k + 1)) L :=
    fun L hL => ck96_bh_sigma2_in_bounded_log_queries hk ((hPH_BHk L).mp hL)
  have hD3 : ∀ L : Lang, InPH L → InDeltaP 3 L := fun L hL =>
    inPBoundedQuery_subset_inPOracle (hBQ L hL)
  exact ⟨hPH_BHk, hBQ, hD3⟩

/-- **Base Specialization `k = 1` (`NP = co-NP ⇒ PH = NP`):**
At `k = 1`, `co-BH_1(NP) ⊆ BH_1(NP)` is `co-NP ⊆ NP`, which collapses the entire Polynomial
Hierarchy directly to `NP = Σ_1^P` (and in particular into `BH_1(Σ_2^P) = Σ_2^P`). -/
theorem ck96_k1_np_eq_conp_collapses_ph_to_np
    (hCol : ∀ L : Lang, InCoNP L → InNP L) :
    (∀ L : Lang, InPH L ↔ InNP L) ∧
    (∀ L : Lang, InPH L → InBH (InSigmaP 2) 1 L) := by
  have hS1ToP1 : ∀ L : Lang, InSigmaP 1 L → InPiP 1 L := fun L hL =>
    hCol (complLang L) (by simpa [InCoNP, InPiP, CoClass, complLang_complLang] using hL)
  have hPH_NP : ∀ L : Lang, InPH L ↔ InNP L :=
    inPH_iff_inSigmaP_of_collapse (by omega) hS1ToP1
  have hPH_S2 : ∀ L : Lang, InPH L → InBH (InSigmaP 2) 1 L := fun L hL =>
    inSigmaP_mono (by omega : 1 ≤ 2) ((hPH_NP L).mp hL)
  exact ⟨hPH_NP, hPH_S2⟩

/-- **Level `k = 2` Specialization (`DP = co-DP ⇒ PH = BH_3(Σ_2^P) ⊆ P^{Σ_2^P[2]} ⊆ Δ_3^P`):**
When the difference hierarchy collapses at `k = 2` (`co-DP ⊆ DP`), `PH` collapses to `BH_3(Σ_2^P)`,
decidable with at most `⌈log₂ 4⌉ = 2` adaptive queries to a `Σ_2^P` oracle. -/
theorem ck96_k2_dp_eq_codp_collapses_ph
    (hCol : ∀ L : Lang, InCoBH InNP 2 L → InBH InNP 2 L) :
    (∀ L : Lang, InPH L ↔ InBH (InSigmaP 2) 3 L) ∧
    (∀ L : Lang, InPH L → InPBoundedQuery (InSigmaP 2) 2 L) ∧
    (∀ L : Lang, InPH L → InDeltaP 3 L) := by
  have hFull := ck96_bh_collapse_collapses_full_ph (k := 2) (by omega) hCol
  have hclog4 : Nat.clog 2 (2 * 2) = 2 := by decide
  refine ⟨hFull.2.2.2.1, ?_, hFull.2.2.2.2.2⟩
  intro L hL
  have hq := hFull.2.2.2.2.1 L hL
  rwa [hclog4] at hq

/-! ## Section 3: Sharpness Lower Bounds & Executable `decide` Witnesses -/

/-- Count of active layers among `m` boolean predicates evaluated at an element `i`. -/
def monotoneChainCount {m k : Nat} (g : Fin m → Fin (k + 1) → Bool) (i : Fin (k + 1)) : Nat :=
  (Finset.univ.filter fun j : Fin m => g j i = true).card

/-- On any finite chain `0 < 1 < ... < k`, if `m` predicates `g : Fin m → Fin (k + 1) → Bool`
are each monotone non-decreasing along the chain and their count parity matches `i % 2 = 1` at
every point `i : Fin (k + 1)`, then necessarily `k ≤ m`. This formalizes the mind-change barrier
requiring at least `k` nested monotone layers to compute `k` alternations. -/
theorem monotoneChain_parity_lower_bound {m k : Nat} (g : Fin m → Fin (k + 1) → Bool)
    (hmono : ∀ j : Fin m, ∀ a b : Fin (k + 1), a ≤ b → g j a = true → g j b = true)
    (hpar : ∀ i : Fin (k + 1), decide (monotoneChainCount g i % 2 = 1) = decide (i.1 % 2 = 1)) :
    k ≤ m := by
  have hcntMono : ∀ a b : Fin (k + 1), a ≤ b →
      monotoneChainCount g a ≤ monotoneChainCount g b := by
    intro a b hab
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hmono j a b hab hj
  have hstrict : ∀ t : Nat, (ht : t < k) →
      monotoneChainCount g ⟨t, by omega⟩ < monotoneChainCount g ⟨t + 1, by omega⟩ := by
    intro t ht
    have hle := hcntMono ⟨t, by omega⟩ ⟨t + 1, by omega⟩ (Nat.le_succ t)
    have hne : monotoneChainCount g ⟨t, by omega⟩ ≠ monotoneChainCount g ⟨t + 1, by omega⟩ := by
      intro heq
      have h1 := hpar ⟨t, by omega⟩
      have h2 := hpar ⟨t + 1, by omega⟩
      rw [heq] at h1
      have h3 : decide (t % 2 = 1) = decide ((t + 1) % 2 = 1) := h1.symm.trans h2
      have hiff : (t % 2 = 1) ↔ ((t + 1) % 2 = 1) := by
        simpa [decide_eq_decide] using h3
      omega
    omega
  have hgrow : ∀ t : Nat, (ht : t ≤ k) → t ≤ monotoneChainCount g ⟨t, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hstrict t (by omega)
        omega
  have hkLe := hgrow k le_rfl
  have hcardLe : monotoneChainCount g ⟨k, Nat.lt_succ_self k⟩ ≤ m := by
    unfold monotoneChainCount
    calc
      (Finset.univ.filter fun j : Fin m => g j ⟨k, Nat.lt_succ_self k⟩ = true).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  exact le_trans hkLe hcardLe

/-- Concrete `k = 2` sharpness: the 2-alternation XOR-like chain `0 ↦ false, 1 ↦ true, 2 ↦ false`
cannot be represented by a single monotone predicate (`m = 1`), demonstrating the strict necessity
of level 2 over level 1 on monotone chains. -/
theorem xor2_not_single_monotone_layer :
    ¬ ∃ g : Fin 1 → Fin 3 → Bool,
        (∀ j a b, a ≤ b → g j a = true → g j b = true) ∧
        (∀ i : Fin 3, decide (monotoneChainCount g i % 2 = 1) = decide (i.1 % 2 = 1)) := by
  rintro ⟨g, hmono, hpar⟩
  have h21 : 2 ≤ 1 := monotoneChain_parity_lower_bound g hmono hpar
  omega

/-- Concrete `k = 2` witness: two nested monotone predicates (`g₀(i) = (1 ≤ i)`, `g₁(i) = (2 ≤ i)`)
exactly realize the 2-alternation parity predicate on `Fin 3`. -/
theorem xor2_in_two_nested_layers :
    ∃ g : Fin 2 → Fin 3 → Bool,
      (∀ j a b, a ≤ b → g j a = true → g j b = true) ∧
      (∀ i : Fin 3, decide (monotoneChainCount g i % 2 = 1) = decide (i.1 % 2 = 1)) := by
  refine ⟨fun j i => decide (j.1 + 1 ≤ i.1), ?_, ?_⟩
  · intro j a b hab ha
    simp only [decide_eq_true_eq] at ha ⊢
    exact le_trans ha hab
  · decide

/-- Adaptive decision tree querying thresholds `idx : Fin k` of a decreasing chain whose true
threshold is an unknown `t : Fin (k + 1)`. Querying `idx` branches on whether `idx.1 < t.1`
(`true` → `yes`, `false` → `no`). -/
inductive ThresholdQueryTree (k : Nat) where
  -- Leaf returning a boolean answer with zero further queries.
  | leaf (ans : Bool) : ThresholdQueryTree k
  -- Adaptive query to coordinate `idx : Fin k`, branching to `no` (`¬ idx < t`) or `yes`
  -- (`idx < t`).
  | query (idx : Fin k) (no yes : ThresholdQueryTree k) : ThresholdQueryTree k
  deriving DecidableEq, Repr

namespace ThresholdQueryTree

/-- Evaluate a `ThresholdQueryTree k` on threshold `t : Fin (k + 1)`. -/
def eval {k : Nat} (t : Fin (k + 1)) : ThresholdQueryTree k → Bool
  | leaf ans => ans
  | query idx no yes => if idx.1 < t.1 then eval t yes else eval t no

/-- Worst-case adaptive query depth of a `ThresholdQueryTree k`. -/
def depth {k : Nat} : ThresholdQueryTree k → Nat
  | leaf _ => 0
  | query _ no yes => Nat.max (depth no) (depth yes) + 1

/-- Number of leaves in a `ThresholdQueryTree k`. -/
def leafCount {k : Nat} : ThresholdQueryTree k → Nat
  | leaf _ => 1
  | query _ no yes => leafCount no + leafCount yes

/-- Every binary query tree satisfies `leafCount ≤ 2 ^ depth`. -/
theorem leafCount_le_two_pow_depth {k : Nat} (T : ThresholdQueryTree k) :
    T.leafCount ≤ 2 ^ T.depth := by
  induction T with
  | leaf _ => simp [leafCount, depth]
  | query _ no yes ihNo ihYes =>
      simp only [leafCount, depth]
      have h1 : 2 ^ no.depth ≤ 2 ^ Nat.max no.depth yes.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : 2 ^ yes.depth ≤ 2 ^ Nat.max no.depth yes.depth :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- **Interval-Splitting Leaf Lower Bound (`threshold_parity_interval_leaf_lb`):**
If a `ThresholdQueryTree k` correctly computes threshold parity `t % 2 = 1` on every threshold
`t` in the contiguous interval `[a, b)` (`a ≤ b ≤ k + 1`), then `b - a ≤ T.leafCount`. -/
theorem threshold_parity_interval_leaf_lb {k : Nat} (T : ThresholdQueryTree k) :
    ∀ (a b : Nat), a ≤ b → b ≤ k + 1 →
      (∀ t : Fin (k + 1), a ≤ t.1 → t.1 < b → T.eval t = decide (t.1 % 2 = 1)) →
      b - a ≤ T.leafCount := by
  induction T with
  | leaf ans =>
      intro a b hab hbk hcorr
      simp only [leafCount]
      by_contra hgt
      have hge2 : a + 1 < b := by omega
      have h1 := hcorr ⟨a, by omega⟩ le_rfl (by dsimp only; omega)
      have h2 := hcorr ⟨a + 1, by omega⟩ (Nat.le_succ a) hge2
      simp only [eval] at h1 h2
      have h3 : decide (a % 2 = 1) = decide ((a + 1) % 2 = 1) := h1.symm.trans h2
      have hiff : (a % 2 = 1) ↔ ((a + 1) % 2 = 1) := by
        simpa [decide_eq_decide] using h3
      omega
  | query idx no yes ihNo ihYes =>
      intro a b hab hbk hcorr
      simp only [leafCount]
      let m := idx.1 + 1
      have hNo : Nat.min b m - a ≤ no.leafCount := by
        by_cases hle : a ≤ Nat.min b m
        · apply ihNo a (Nat.min b m) hle (le_trans (Nat.min_le_left _ _) hbk)
          intro t hat htm
          have htlt : t.1 < b := lt_of_lt_of_le htm (Nat.min_le_left _ _)
          have hnot : ¬ (idx.1 < t.1) := by
            have := lt_of_lt_of_le htm (Nat.min_le_right _ _)
            simp only [m] at this; omega
          have hc := hcorr t hat htlt
          simpa [eval, hnot] using hc
        · omega
      have hYes : b - Nat.max a m ≤ yes.leafCount := by
        by_cases hle : Nat.max a m ≤ b
        · apply ihYes (Nat.max a m) b hle hbk
          intro t htm htb
          have hage : a ≤ t.1 := le_trans (Nat.le_max_left _ _) htm
          have hlt : idx.1 < t.1 := by
            have := le_trans (Nat.le_max_right _ _) htm
            simp only [m] at this; omega
          have hc := hcorr t hage htb
          simpa [eval, hlt] using hc
        · omega
      have hsum : b - a ≤ (Nat.min b m - a) + (b - Nat.max a m) := by
        simp only [Nat.min_def, Nat.max_def]; split_ifs <;> omega
      omega

/-- **Exact Adaptive Query Lower Bound (`threshold_parity_depth_lower_bound`):**
Every `ThresholdQueryTree k` deciding threshold parity `t % 2 = 1` on all `t : Fin (k + 1)`
requires worst-case depth at least `⌈log₂(k + 1)⌉` (`Nat.clog 2 (k + 1) ≤ T.depth`). -/
theorem threshold_parity_depth_lower_bound {k : Nat} (T : ThresholdQueryTree k)
    (hcorr : ∀ t : Fin (k + 1), T.eval t = decide (t.1 % 2 = 1)) :
    Nat.clog 2 (k + 1) ≤ T.depth := by
  have h1 : k + 1 ≤ T.leafCount := by
    have := threshold_parity_interval_leaf_lb T 0 (k + 1) (Nat.zero_le _) le_rfl
      (fun t _ _ => hcorr t)
    simpa using this
  have h2 : k + 1 ≤ 2 ^ T.depth := le_trans h1 (leafCount_le_two_pow_depth T)
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h2

/-- Balanced binary-search threshold query tree over the half-open interval `[lo, lo + len)`,
structurally recursive on `fuel` so finite instances reduce directly under kernel `decide`. -/
def buildThresholdTreeAux (k : Nat) : Nat → Nat → Nat → ThresholdQueryTree k
  | 0, lo, _ => leaf (decide (lo % 2 = 1))
  | _ + 1, lo, 0 => leaf (decide (lo % 2 = 1))
  | _ + 1, lo, 1 => leaf (decide (lo % 2 = 1))
  | fuel + 1, lo, len + 2 =>
      let half := (len + 2) / 2
      let mid := lo + half - 1
      if hmid : mid < k then
        query ⟨mid, hmid⟩
          (buildThresholdTreeAux k fuel lo half)
          (buildThresholdTreeAux k fuel (lo + half) (len + 2 - half))
      else
        leaf (decide (lo % 2 = 1))

/-- Canonical balanced binary-search tree for deciding threshold parity on `Fin (k + 1)`. -/
def buildThresholdTree (k : Nat) : ThresholdQueryTree k :=
  buildThresholdTreeAux k (k + 1) 0 (k + 1)

/-- Correctness of `buildThresholdTreeAux` on every `t` in `[lo, lo + len)` whenever
`1 ≤ len ≤ fuel` and `lo + len ≤ k + 1`. -/
theorem buildThresholdTreeAux_eval (k : Nat) :
    ∀ (fuel lo len : Nat), 1 ≤ len → len ≤ fuel → lo + len ≤ k + 1 →
      ∀ t : Fin (k + 1), lo ≤ t.1 → t.1 < lo + len →
        (buildThresholdTreeAux k fuel lo len).eval t = decide (t.1 % 2 = 1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h1 h2; omega
  | succ fuel ih =>
      intro lo len hlen hfuel hbound t hlo hhi
      match len with
      | 0 => omega
      | 1 =>
          have hEq : t.1 = lo := by omega
          simp [buildThresholdTreeAux, eval, hEq]
      | n + 2 =>
          simp only [buildThresholdTreeAux]
          have hhalf_ge : 1 ≤ (n + 2) / 2 := by omega
          have hhalf_le : (n + 2) / 2 ≤ fuel := by omega
          have hrem_ge : 1 ≤ n + 2 - (n + 2) / 2 := by omega
          have hrem_le : n + 2 - (n + 2) / 2 ≤ fuel := by omega
          have hmid_lt : lo + (n + 2) / 2 - 1 < k := by omega
          simp only [hmid_lt, ↓reduceDIte, eval]
          split_ifs with hlt
          · exact ih (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) hrem_ge hrem_le (by omega)
              t (by omega) (by omega)
          · exact ih lo ((n + 2) / 2) hhalf_ge hhalf_le (by omega) t hlo (by omega)

/-- Depth upper bound `depth (buildThresholdTreeAux k fuel lo len) ≤ Nat.clog 2 len` for
`1 ≤ len`. -/
theorem buildThresholdTreeAux_depth_le (k : Nat) :
    ∀ (fuel lo len : Nat), 1 ≤ len →
      (buildThresholdTreeAux k fuel lo len).depth ≤ Nat.clog 2 len := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; simp [buildThresholdTreeAux, depth]
  | succ fuel ih =>
      intro lo len hlen
      match len with
      | 0 => omega
      | 1 => simp [buildThresholdTreeAux, depth]
      | n + 2 =>
          simp only [buildThresholdTreeAux]
          split_ifs with hmid
          · simp only [depth]
            have hhalf_ge : 1 ≤ (n + 2) / 2 := by omega
            have hrem_ge : 1 ≤ n + 2 - (n + 2) / 2 := by omega
            have h1 := ih lo ((n + 2) / 2) hhalf_ge
            have h2 := ih (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) hrem_ge
            have hle1 : (n + 2) / 2 ≤ (n + 2 + 1) / 2 := by omega
            have hle2 : n + 2 - (n + 2) / 2 ≤ (n + 2 + 1) / 2 := by omega
            have hc1 : Nat.clog 2 ((n + 2) / 2) ≤ Nat.clog 2 ((n + 2 + 1) / 2) :=
              Nat.clog_mono_right 2 hle1
            have hc2 : Nat.clog 2 (n + 2 - (n + 2) / 2) ≤ Nat.clog 2 ((n + 2 + 1) / 2) :=
              Nat.clog_mono_right 2 hle2
            have hmax : Nat.max (buildThresholdTreeAux k fuel lo ((n + 2) / 2)).depth
                (buildThresholdTreeAux k fuel (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2)).depth ≤
                Nat.clog 2 ((n + 2 + 1) / 2) :=
              Nat.max_le.mpr ⟨le_trans h1 hc1, le_trans h2 hc2⟩
            have hclogStep : Nat.clog 2 (n + 2) = Nat.clog 2 ((n + 2 + 1) / 2) + 1 :=
              Nat.clog_of_one_lt (by omega : 1 < 2) (by omega : 1 < n + 2)
            rw [hclogStep]
            exact Nat.succ_le_succ hmax
          · simp [depth]

/-- Correctness of `buildThresholdTree k` on all `t : Fin (k + 1)`. -/
theorem buildThresholdTree_eval (k : Nat) (t : Fin (k + 1)) :
    (buildThresholdTree k).eval t = decide (t.1 % 2 = 1) :=
  buildThresholdTreeAux_eval k (k + 1) 0 (k + 1) (Nat.succ_pos k) le_rfl (by omega)
    t (Nat.zero_le _) (by omega)

/-- Depth upper bound of `buildThresholdTree k`: at most `⌈log₂(k + 1)⌉`. -/
theorem buildThresholdTree_depth_le (k : Nat) :
    (buildThresholdTree k).depth ≤ Nat.clog 2 (k + 1) :=
  buildThresholdTreeAux_depth_le k (k + 1) 0 (k + 1) (Nat.succ_pos k)

/-- **Exact Adaptive Query Tightness (`ck96_threshold_query_complexity_tight`):**
The optimal adaptive query depth for deciding `k`-layer nested-chain parity is **exactly**
`⌈log₂(k + 1)⌉`: `buildThresholdTree k` achieves `depth = Nat.clog 2 (k + 1)` and no valid
`ThresholdQueryTree k` can have smaller depth. -/
theorem ck96_threshold_query_complexity_tight (k : Nat) :
    ((buildThresholdTree k).depth = Nat.clog 2 (k + 1)) ∧
    (∀ t : Fin (k + 1), (buildThresholdTree k).eval t = decide (t.1 % 2 = 1)) ∧
    (∀ T : ThresholdQueryTree k,
      (∀ t : Fin (k + 1), T.eval t = decide (t.1 % 2 = 1)) →
      Nat.clog 2 (k + 1) ≤ T.depth) := by
  have hle := buildThresholdTree_depth_le k
  have hev := buildThresholdTree_eval k
  have hge := threshold_parity_depth_lower_bound (buildThresholdTree k) hev
  exact ⟨le_antisymm hle hge, hev, fun T hT => threshold_parity_depth_lower_bound T hT⟩

end ThresholdQueryTree

/-! ### Executable `decide` Witnesses -/

/-- Executable `decide` witness for `k = 2`: `buildThresholdTree 2` has exact depth `2 = ⌈log₂ 3⌉`
and matches threshold parity across all `t : Fin 3`. -/
theorem ck96_decide_binsearch_k2_trace :
    (ThresholdQueryTree.buildThresholdTree 2).depth = 2 ∧
    (∀ t : Fin 3, (ThresholdQueryTree.buildThresholdTree 2).eval t = decide (t.1 % 2 = 1)) := by
  decide

/-- Executable `decide` witness for `k = 3`: `buildThresholdTree 3` has exact depth `2 = ⌈log₂ 4⌉`
and matches threshold parity across all `t : Fin 4`. -/
theorem ck96_decide_binsearch_k3_trace :
    (ThresholdQueryTree.buildThresholdTree 3).depth = 2 ∧
    (∀ t : Fin 4, (ThresholdQueryTree.buildThresholdTree 3).eval t = decide (t.1 % 2 = 1)) := by
  decide

/-- Executable `decide` witness for `k = 4`: `buildThresholdTree 4` has exact depth `3 = ⌈log₂ 5⌉`
and matches threshold parity across all `t : Fin 5`. -/
theorem ck96_decide_binsearch_k4_trace :
    (ThresholdQueryTree.buildThresholdTree 4).depth = 3 ∧
    (∀ t : Fin 5, (ThresholdQueryTree.buildThresholdTree 4).eval t = decide (t.1 % 2 = 1)) := by
  decide

/-- Finite simulation of the Chang–Kadin `2k - 1`-layer nested chain `Cs` for level `k` given
maximal hard-tuple order `jStar : Fin k` and target language answer `ans : Bool`:
- `HardOf r = decide (r ≤ jStar.1)`
- `AcceptOf j = if j < jStar.1 then true else if j = jStar.1 then ans else false`
- Even layer `2j` is `AcceptOf j || HardOf (j + 1)`, odd layer `2j + 1` is `HardOf (j + 1)`. -/
def finiteCK96Chain (k : Nat) (jStar : Fin k) (ans : Bool) (i : Fin (2 * k - 1)) : Bool :=
  let j := i.1 / 2
  let hardNext := decide (j + 1 ≤ jStar.1)
  let accJ := if j < jStar.1 then true else if j = jStar.1 then ans else false
  if i.1 % 2 = 0 then accJ || hardNext else hardNext

/-- Executable `decide` witness at `k = 3` (`2k - 1 = 5` layers): for every maximal hard-tuple
order `jStar ∈ {0, 1, 2}` and every target answer `ans ∈ {false, true}`, the 5-layer chain
`finiteCK96Chain 3 jStar ans` is monotonically decreasing AND its active count equals
`2 * jStar + (if ans then 1 else 0)`, whose parity recovers `ans` exactly. -/
theorem ck96_decide_hard_sequence_telescope_k3 :
    ∀ (jStar : Fin 3) (ans : Bool),
      (∀ i j : Fin 5, i ≤ j →
        finiteCK96Chain 3 jStar ans j = true →
        finiteCK96Chain 3 jStar ans i = true) ∧
      ((Finset.univ.filter fun i : Fin 5 => finiteCK96Chain 3 jStar ans i = true).card =
        2 * jStar.1 + (if ans then 1 else 0)) ∧
      (decide ((Finset.univ.filter fun i : Fin 5 =>
        finiteCK96Chain 3 jStar ans i = true).card % 2 = 1) = ans) := by
  decide

end PNP.CK96
