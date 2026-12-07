/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.McN66DeterminizationCore
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# McNaughton's Equivalence, Acceptance Hierarchy, Decidable Emptiness, and Separations

This module establishes the flagship equivalence, hierarchy, decidability, and sharpness theorems
building on `PNP.McN66DeterministicMullerCore` and `PNP.McN66DeterminizationCore` for Robert
McNaughton's 1966 determinization landmark
(*Testing and generating infinite sequences by a finite automaton*, Information and Control
9(5):521–530, `doi:10.1016/s0019-9958(66)80013-x`).

## Main Theorems

1. **Flagship Theorem 1 (`mcn66_nbw_iff_dma`):**
   Exact equivalence `IsNBWRecognizable L ↔ IsDMARecognizable L`, yielding immediate deterministic
   complementation and Boolean algebra closure for `NBW` (`nbw_compl`, `nbw_union`, `nbw_inter`).
2. **Flagship Theorem 2 (`mcn66_acceptance_equivalence_and_dpa_dra`):**
   - Constructive Latest Appearance Record (`LAR`) compiler `dmaToDPA` transforming any finite-state
     `DMA` into an equivalent min-priority-even `DPA` (following Gurevich–Harrington and Mostowski).
   - Direct compilers `dpaToDRA` and `dpaToDSA` establishing the full five-way equivalence
     `DMA = DPA = DRA = DSA = NBW` (alongside `IsOmegaRegular`).
   - Computable SCC-based decision procedures `decideDMAEmpty` and `decideDMAEquiv` with full
     soundness and completeness, plus ultimately periodic witness extraction.
3. **Flagship Theorem 3 (`mcn66_dbw_dca_separation_and_witnesses`):**
   - Unconditional strict separations `DBW ⊊ DMA`, `DCA ⊊ DMA`, and `DBW ∪ DCA ⊊ DMA` over
     `Bool` using `evAlwaysLang` (`(0+1)* 1^ω`), `ioFalseLang` (`(1* 0)^ω`), and their tagged
     disjoint combination `neitherDBWNorDCALang`.
   - Kernel-verified concrete 2-state `DMA`/`DPA` witnesses and `decideDMAEmpty` / `decideDMAEquiv`
     certificates checked directly by kernel reduction via `decide`.
-/

namespace PNP
namespace McN66OmegaAcceptanceHierarchyTheorem

open McN66DeterministicMullerCore
open McN66DeterminizationCore

/-! ### Flagship Theorem 1: McNaughton's Main Theorem (`NBW = DMA`) and Boolean Closure -/

/-- **Flagship Theorem 1 (McNaughton 1966):** An `ω`-language is recognized by a nondeterministic
Büchi automaton iff it is recognized by a deterministic Muller automaton. -/
theorem mcn66_nbw_iff_dma {α : Type} (L : OmegaLang α) :
    IsNBWRecognizable L ↔ IsDMARecognizable L :=
  ⟨mcn66_nbw_to_dma, isDMARecognizable_to_nbw⟩

/-- Immediate corollary of McNaughton's theorem: `NBW`-recognizable languages are closed under
complement via `dmaCompl`. -/
theorem nbw_compl {α : Type} {L : OmegaLang α} (h : IsNBWRecognizable L) :
    IsNBWRecognizable Lᶜ :=
  (mcn66_nbw_iff_dma Lᶜ).mpr (isDMARecognizable_compl ((mcn66_nbw_iff_dma L).mp h))

/-- Immediate corollary of McNaughton's theorem: `NBW`-recognizable languages are closed under
binary union via `dmaUnion`. -/
theorem nbw_union {α : Type} {L₁ L₂ : OmegaLang α}
    (h₁ : IsNBWRecognizable L₁) (h₂ : IsNBWRecognizable L₂) :
    IsNBWRecognizable (L₁ ∪ L₂) :=
  (mcn66_nbw_iff_dma _).mpr
    (isDMARecognizable_union ((mcn66_nbw_iff_dma L₁).mp h₁) ((mcn66_nbw_iff_dma L₂).mp h₂))

/-- Immediate corollary of McNaughton's theorem: `NBW`-recognizable languages are closed under
binary intersection via `dmaInter`. -/
theorem nbw_inter {α : Type} {L₁ L₂ : OmegaLang α}
    (h₁ : IsNBWRecognizable L₁) (h₂ : IsNBWRecognizable L₂) :
    IsNBWRecognizable (L₁ ∩ L₂) :=
  (mcn66_nbw_iff_dma _).mpr
    (isDMARecognizable_inter ((mcn66_nbw_iff_dma L₁).mp h₁) ((mcn66_nbw_iff_dma L₂).mp h₂))

/-! ### Latest Appearance Record (`LAR`): Constructive `DMA → DPA` Compiler -/

/-- Total ordering (bijection) of a finite state space `Q`, stored as an injective map
`Fin |Q| → Q` so `Fintype` and `DecidableEq` are immediate. -/
abbrev LAROrder (Q : Type) [Fintype Q] :=
  { f : Fin (Fintype.card Q) → Q // Function.Injective f }

/-- State of the Latest Appearance Record parity automaton for a `DMA` over `Q`:
current recency ordering `ord` (with `ord.1 0` the most recently visited state)
together with the previous index `hit` from which `ord.1 0` was moved to the front. -/
structure LARState (Q : Type) [Fintype Q] where
  -- Recency ordering of all states of `Q` (`ord.1 0` is the current `DMA` state).
  ord : LAROrder Q
  -- Previous position of the newly arrived state before moving to index `0`.
  hit : Fin (Fintype.card Q)

/-- Equivalence splitting `LARState Q` into a product type for `Fintype`/`DecidableEq`. -/
def larStateEquiv (Q : Type) [Fintype Q] :
    LARState Q ≃ LAROrder Q × Fin (Fintype.card Q) where
  toFun s := (s.ord, s.hit)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance larStateDecidableEq (Q : Type) [Fintype Q] [DecidableEq Q] :
    DecidableEq (LARState Q) := fun s₁ s₂ =>
  decidable_of_iff (s₁.ord.1 = s₂.ord.1 ∧ s₁.hit = s₂.hit) (by
    cases s₁; cases s₂
    simp only [LARState.mk.injEq, Subtype.ext_iff])

instance larStateFintype (Q : Type) [Fintype Q] [DecidableEq Q] : Fintype (LARState Q) :=
  Fintype.ofEquiv _ (larStateEquiv Q).symm

/-- Every `LAROrder Q` is surjective onto `Q` by finite cardinality equality. -/
theorem larOrder_surjective {Q : Type} [Fintype Q] (ord : LAROrder Q) :
    Function.Surjective ord.1 :=
  (Fintype.bijective_iff_injective_and_card ord.1).mpr
    ⟨ord.2, Fintype.card_fin (Fintype.card Q)⟩ |>.2

/-- Prefix set `{ord.1 i | i ≤ k}` of the first `k + 1` states in a `LAROrder`. -/
def larPrefix {Q : Type} [Fintype Q] [DecidableEq Q] (ord : LAROrder Q) (k : ℕ) : Finset Q :=
  (Finset.univ.filter (fun i : Fin (Fintype.card Q) => i.1 ≤ k)).image ord.1

/-- Membership characterization for `larPrefix`. -/
theorem mem_larPrefix {Q : Type} [Fintype Q] [DecidableEq Q]
    (ord : LAROrder Q) (k : ℕ) (q : Q) :
    q ∈ larPrefix ord k ↔ ∃ i : Fin (Fintype.card Q), i.1 ≤ k ∧ ord.1 i = q := by
  simp [larPrefix]

/-- Cardinality of `larPrefix ord k` is `k + 1` whenever `k < Fintype.card Q`. -/
theorem larPrefix_card {Q : Type} [Fintype Q] [DecidableEq Q]
    (ord : LAROrder Q) {k : ℕ} (hk : k < Fintype.card Q) :
    (larPrefix ord k).card = k + 1 := by
  rw [larPrefix, Finset.card_image_of_injective _ ord.2]
  have hbij : (Finset.univ.filter (fun i : Fin (Fintype.card Q) => i.1 ≤ k)).card =
      (Finset.range (k + 1)).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]
      omega
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro m hm
      simp only [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
  rw [hbij, Finset.card_range]

/-- Moves the element at position `h` to index `0`, shifting indices `0 .. h - 1` right by `1`. -/
def moveToFrontFun {n : ℕ} {Q : Type} (f : Fin n → Q) (h : Fin n) (i : Fin n) : Q :=
  if i.1 = 0 then f h
  else if i.1 ≤ h.1 then f ⟨i.1 - 1, by omega⟩
  else f i

/-- `moveToFrontFun` preserves injectivity. -/
theorem moveToFrontFun_injective {n : ℕ} {Q : Type} {f : Fin n → Q} (hf : Function.Injective f)
    (h : Fin n) : Function.Injective (moveToFrontFun f h) := by
  intro i j hij
  simp only [moveToFrontFun] at hij
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · exact Fin.ext (hi0.trans hj0.symm)
  · simp only [hi0, hj0, ↓reduceIte] at hij
    split_ifs at hij with hjh
    · have h1 := Fin.mk.inj (hf hij)
      omega
    · have h1 := congrArg Fin.val (hf hij)
      omega
  · simp only [hi0, hj0, ↓reduceIte] at hij
    split_ifs at hij with hih
    · have h1 := Fin.mk.inj (hf hij)
      omega
    · have h1 := congrArg Fin.val (hf hij)
      omega
  · simp only [hi0, hj0, ↓reduceIte] at hij
    split_ifs at hij with hih hjh hjh'
    · have h1 := Fin.mk.inj (hf hij)
      exact Fin.ext (by omega)
    · have h1 := congrArg Fin.val (hf hij)
      dsimp at h1
      omega
    · have h1 := congrArg Fin.val (hf hij)
      dsimp at h1
      omega
    · exact hf hij

/-- Moves the element at position `h` to the front of a `LAROrder`. -/
def larMoveToFront {Q : Type} [Fintype Q] (ord : LAROrder Q) (h : Fin (Fintype.card Q)) :
    LAROrder Q :=
  ⟨moveToFrontFun ord.1 h, moveToFrontFun_injective ord.2 h⟩

/-- Moving an index `h ≤ k` to the front preserves `larPrefix ord k` as a set. -/
theorem larPrefix_moveToFront_of_le {Q : Type} [Fintype Q] [DecidableEq Q]
    (ord : LAROrder Q) {h : Fin (Fintype.card Q)} {k : ℕ} (hle : h.1 ≤ k) :
    larPrefix (larMoveToFront ord h) k = larPrefix ord k := by
  ext q
  simp only [mem_larPrefix, larMoveToFront, moveToFrontFun]
  constructor
  · rintro ⟨i, hik, hq⟩
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte] at hq
      exact ⟨h, hle, hq⟩
    · simp only [hi0, ↓reduceIte] at hq
      split_ifs at hq with hih
      · exact ⟨⟨i.1 - 1, by omega⟩, by dsimp; omega, hq⟩
      · exact ⟨i, hik, hq⟩
  · rintro ⟨i, hik, hq⟩
    by_cases hih : i.1 = h.1
    · have heq : i = h := Fin.ext hih
      rw [heq] at hq
      exact ⟨⟨0, h.2.trans_le' (Nat.zero_le _)⟩, Nat.zero_le k, by simp [hq]⟩
    · by_cases hilt : i.1 < h.1
      · refine ⟨⟨i.1 + 1, by omega⟩, by dsimp; omega, ?_⟩
        have h2 : i.1 + 1 ≤ h.1 := by omega
        simp [h2, hq]
      · refine ⟨i, hik, ?_⟩
        have h1 : i.1 ≠ 0 := by omega
        have h2 : ¬ (i.1 ≤ h.1) := by omega
        simp [h1, h2, hq]

/-- Moving an index `h` to the front leaves every position `j > h` unchanged. -/
theorem larMoveToFront_eq_of_gt {Q : Type} [Fintype Q]
    (ord : LAROrder Q) (h j : Fin (Fintype.card Q)) (hgt : h.1 < j.1) :
    (larMoveToFront ord h).1 j = ord.1 j := by
  have h1 : j.1 ≠ 0 := by omega
  have h2 : ¬ (j.1 ≤ h.1) := by omega
  simp [larMoveToFront, moveToFrontFun, h1, h2]

/-- Lookup of the unique index of `q` in a `LAROrder`. -/
noncomputable def larPos {Q : Type} [Fintype Q] (ord : LAROrder Q) (q : Q) :
    Fin (Fintype.card Q) :=
  Classical.choose (larOrder_surjective ord q)

/-- Specification of `larPos`: `ord.1 (larPos ord q) = q`. -/
theorem larPos_spec {Q : Type} [Fintype Q] (ord : LAROrder Q) (q : Q) :
    ord.1 (larPos ord q) = q :=
  Classical.choose_spec (larOrder_surjective ord q)

/-- Uniqueness of `larPos`: if `ord.1 i = q`, then `larPos ord q = i`. -/
theorem larPos_eq_of_apply {Q : Type} [Fintype Q] (ord : LAROrder Q)
    {i : Fin (Fintype.card Q)} {q : Q} (h : ord.1 i = q) :
    larPos ord q = i :=
  ord.2 ((larPos_spec ord q).trans h.symm)

/-- Initial `LAROrder` placing `A.start` at index `0`. -/
noncomputable def larInitOrder {α Q : Type} [Fintype Q] (A : DMA α Q) : LAROrder Q := by
  let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  let ord₀ : LAROrder Q := ⟨e, e.injective⟩
  exact larMoveToFront ord₀ (larPos ord₀ A.start)

/-- The initial `LAROrder` places `A.start` at position `0`. -/
theorem larInitOrder_zero {α Q : Type} [Fintype Q] (A : DMA α Q) :
    (larInitOrder A).1 ⟨0, Fintype.card_pos_iff.mpr ⟨A.start⟩⟩ = A.start := by
  simp only [larInitOrder, larMoveToFront, moveToFrontFun, ↓reduceIte]
  exact larPos_spec ⟨(Fintype.equivFin Q).symm, (Fintype.equivFin Q).symm.injective⟩ A.start

/-- Constructive Latest Appearance Record (`LAR`) compilation of any `DMA` into an equivalent
min-priority-even `DPA` (Gurevich–Harrington / Mostowski construction). -/
noncomputable def dmaToDPA {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q) :
    DPA α (LARState Q) where
  start := ⟨larInitOrder A, ⟨0, Fintype.card_pos_iff.mpr ⟨A.start⟩⟩⟩
  step := fun s a =>
    let q := s.ord.1 ⟨0, Fintype.card_pos_iff.mpr ⟨A.start⟩⟩
    let q' := A.step q a
    let h := larPos s.ord q'
    ⟨larMoveToFront s.ord h, h⟩
  priority := fun s =>
    2 * (Fintype.card Q - s.hit.1) + (if larPrefix s.ord s.hit.1 ∈ A.table then 0 else 1)

/-- At every time `t`, the front element `ord.1 0` of `(dmaToDPA A).run w t` equals `A.run w t`. -/
theorem dmaToDPA_run_head {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q)
    (w : OmegaWord α) (t : ℕ) :
    ((dmaToDPA A).run w t).ord.1 ⟨0, Fintype.card_pos_iff.mpr ⟨A.start⟩⟩ = A.run w t := by
  induction t with
  | zero => exact larInitOrder_zero A
  | succ t ih =>
      simp only [DPA.run, detRun, dmaToDPA, larMoveToFront, moveToFrontFun, ↓reduceIte]
      rw [larPos_spec]
      change A.step (((dmaToDPA A).run w t).ord.1 ⟨0, Fintype.card_pos_iff.mpr ⟨A.start⟩⟩) (w t) =
        A.step (A.run w t) (w t)
      rw [ih]

/-- Moving `q'` to index `0` places `q'` at index `0` and increments positions before `larPos ord q'`. -/
theorem larPos_step_le {Q : Type} [Fintype Q] [DecidableEq Q] (ord : LAROrder Q) (q' q : Q) :
    (larPos (larMoveToFront ord (larPos ord q')) q).1 ≤
      if q = q' then 0 else (larPos ord q).1 + 1 := by
  let h := larPos ord q'
  by_cases hqq : q = q'
  · subst hqq
    have h0 : (larMoveToFront ord h).1 ⟨0, h.2.trans_le' (Nat.zero_le _)⟩ = q := by
      simp [larMoveToFront, moveToFrontFun, h, larPos_spec]
    rw [larPos_eq_of_apply _ h0]
    simp
  · simp only [hqq, ↓reduceIte]
    let i := larPos ord q
    have hi : ord.1 i = q := larPos_spec ord q
    have hne : i.1 ≠ h.1 := by
      intro heq
      apply hqq
      have : i = h := Fin.ext heq
      rw [← hi, this]
      exact larPos_spec ord q'
    by_cases hilt : i.1 < h.1
    · have hpos : (larMoveToFront ord h).1 ⟨i.1 + 1, by omega⟩ = q := by
        have h2 : i.1 + 1 ≤ h.1 := by omega
        simp [larMoveToFront, moveToFrontFun, h2, hi]
      rw [larPos_eq_of_apply _ hpos]
    · have hgt : h.1 < i.1 := by omega
      have hpos : (larMoveToFront ord h).1 i = q := by
        rw [larMoveToFront_eq_of_gt ord h i hgt, hi]
      rw [larPos_eq_of_apply _ hpos]
      omega

/-- Exact language equivalence of the `LAR` parity automaton `dmaToDPA A` with `DMA` `A`. -/
theorem dmaToDPA_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q) :
    (dmaToDPA A).accepts = A.accepts := by
  ext w
  have hQpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨A.start⟩
  have hQne : Nonempty Q := ⟨A.start⟩
  have hLne : Nonempty (LARState Q) := ⟨(dmaToDPA A).start⟩
  let r := (dmaToDPA A).run w
  let F := infSet (A.run w)
  have hFne : F.Nonempty := infSet_nonempty (A.run w)
  let m := F.card
  have hm_pos : 1 ≤ m := Finset.one_le_card.mpr hFne
  have hm_le : m ≤ Fintype.card Q := Finset.card_le_univ F
  obtain ⟨N₀, hN₀⟩ := infSet_stabilizes (A.run w)
  -- Pick `N₁ ≥ N₀` by which every state `q ∈ F` has been visited at least once since `N₀`.
  have hhit_F : ∀ q : Q, ∃ t ≥ N₀, q ∈ F → A.run w t = q := by
    intro q
    by_cases hq : q ∈ F
    · rw [mem_infSet] at hq
      obtain ⟨t, ht, hqt⟩ := hq N₀
      exact ⟨t, ht, fun _ => hqt⟩
    · exact ⟨N₀, le_refl _, fun h => False.elim (hq h)⟩
  choose visitT hvisit_ge hvisit_eq using hhit_F
  let N₁ := max N₀ (F.sup visitT)
  -- For any `t` after a visit at `s ≥ N₀` to `q`, `q` stays strictly ahead of all unvisited states.
  -- More directly: track the set `V t` of states visited in `[N₀, t]`; prove `V t ⊆ larPrefix (r t).ord (|V t| - 1)`!
  have hpref_visited : ∀ (d : ℕ) (S : Finset Q),
      (∀ q ∈ S, ∃ s, N₀ ≤ s ∧ s ≤ N₀ + d ∧ A.run w s = q) →
      S ⊆ F →
      ∀ t ≥ N₀ + d, S ⊆ larPrefix (r t).ord (m - 1) := by
    intro d S hS hSF t ht q hqS
    obtain ⟨s, hs1, hs2, hsq⟩ := hS q hqS
    have hpos_lt : ∀ k : ℕ, ∀ j : Fin (Fintype.card Q),
        j.1 < (larPos (r (s + k)).ord q).1 → (r (s + k)).ord.1 j ∈ F := by
      intro k
      induction k with
      | zero =>
          intro j hj
          simp only [Nat.add_zero] at hj ⊢
          have h0 : (r s).ord.1 ⟨0, hQpos⟩ = q := by
            rw [dmaToDPA_run_head A w s, hsq]
          have hp0 : larPos (r s).ord q = ⟨0, hQpos⟩ := larPos_eq_of_apply _ h0
          rw [hp0] at hj
          exact False.elim (Nat.not_lt_zero _ hj)
      | succ k ih =>
          intro j hj
          let ordPrev := (r (s + k)).ord
          let qnext := A.run w (s + k + 1)
          let h := larPos ordPrev qnext
          have hord_next : (r (s + (k + 1))).ord = larMoveToFront ordPrev h := by
            have hadd : s + (k + 1) = (s + k) + 1 := by omega
            rw [hadd]
            change ((dmaToDPA A).step (r (s + k)) (w (s + k))).ord = larMoveToFront ordPrev h
            simp only [dmaToDPA, ordPrev, h, qnext]
            congr 2
            change A.step (((dmaToDPA A).run w (s + k)).ord.1 ⟨0, hQpos⟩) (w (s + k)) =
              A.step (A.run w (s + k)) (w (s + k))
            rw [dmaToDPA_run_head A w (s + k)]
          have hqnext_F : qnext ∈ F := hN₀ (s + k + 1) (by omega)
          rw [hord_next] at hj ⊢
          by_cases hj0 : j.1 = 0
          · simp only [larMoveToFront, moveToFrontFun, hj0, ↓reduceIte, h, larPos_spec]
            exact hqnext_F
          · have hqq : q ≠ qnext := by
              intro heq
              rw [heq] at hj
              have h0 : (larMoveToFront ordPrev h).1 ⟨0, hQpos⟩ = qnext := by
                simp [larMoveToFront, moveToFrontFun, h, larPos_spec]
              have hp0 : larPos (larMoveToFront ordPrev h) qnext = ⟨0, hQpos⟩ :=
                larPos_eq_of_apply _ h0
              rw [hp0] at hj
              exact Nat.not_lt_zero _ hj
            have hp_bound : (larPos (larMoveToFront ordPrev h) q).1 ≤
                if (larPos ordPrev q).1 < h.1 then (larPos ordPrev q).1 + 1
                else (larPos ordPrev q).1 := by
              let i := larPos ordPrev q
              have hi : ordPrev.1 i = q := larPos_spec ordPrev q
              by_cases hilt : (larPos ordPrev q).1 < h.1
              · simp only [hilt, ↓reduceIte]
                have h2 : i.1 + 1 ≤ h.1 := by omega
                have hpos : (larMoveToFront ordPrev h).1 ⟨i.1 + 1, by omega⟩ = q := by
                  simp [larMoveToFront, moveToFrontFun, h2, hi]
                rw [larPos_eq_of_apply _ hpos]
              · simp only [hilt, ↓reduceIte]
                have hne : i.1 ≠ h.1 := by
                  intro heq
                  apply hqq
                  have : i = h := Fin.ext heq
                  rw [← hi, this]
                  exact larPos_spec ordPrev qnext
                have hgt : h.1 < i.1 := by omega
                have hpos : (larMoveToFront ordPrev h).1 i = q := by
                  rw [larMoveToFront_eq_of_gt ordPrev h i hgt, hi]
                rw [larPos_eq_of_apply _ hpos]
            by_cases hjh : j.1 ≤ h.1
            · simp only [larMoveToFront, moveToFrontFun, hj0, hjh, ↓reduceIte]
              apply ih ⟨j.1 - 1, by omega⟩
              change j.1 - 1 < (larPos ordPrev q).1
              split_ifs at hp_bound with hilt
              · omega
              · omega
            · simp only [larMoveToFront, moveToFrontFun, hj0, hjh, ↓reduceIte]
              apply ih j
              change j.1 < (larPos ordPrev q).1
              split_ifs at hp_bound with hilt
              · omega
              · omega
    -- Now at time `t = s + (t - s)`, all `j < larPos (r t).ord q` map injectively into `F \ {q}`!
    have hsub_t : s + (t - s) = t := by omega
    have hbefore_F : ∀ j : Fin (Fintype.card Q),
        j.1 < (larPos (r t).ord q).1 → (r t).ord.1 j ∈ F.erase q := by
      intro j hj
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro heq
        have hjeq : j = larPos (r t).ord q := (r t).ord.2 (heq.trans (larPos_spec _ q).symm)
        rw [hjeq] at hj
        exact Nat.lt_irrefl _ hj
      · rw [← hsub_t] at hj ⊢
        exact hpos_lt (t - s) j hj
    let beforeIdx : Finset (Fin (Fintype.card Q)) :=
      Finset.univ.filter (fun j => j.1 < (larPos (r t).ord q).1)
    have hcard_before : beforeIdx.card = (larPos (r t).ord q).1 := by
      have hbij : beforeIdx.card = (Finset.range (larPos (r t).ord q).1).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [beforeIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, lt_trans hk (larPos (r t).ord q).2⟩, ?_, rfl⟩
          simp only [beforeIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hk
      rw [hbij, Finset.card_range]
    have himg_sub : beforeIdx.image (r t).ord.1 ⊆ F.erase q := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [beforeIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hbefore_F j hj
    have hcard_le : (larPos (r t).ord q).1 ≤ (F.erase q).card := by
      calc
        (larPos (r t).ord q).1 = beforeIdx.card := hcard_before.symm
        _ = (beforeIdx.image (r t).ord.1).card := (Finset.card_image_of_injective _ (r t).ord.2).symm
        _ ≤ (F.erase q).card := Finset.card_le_card himg_sub
    have herase_card : (F.erase q).card = m - 1 := Finset.card_erase_of_mem (hSF hqS)
    rw [mem_larPrefix]
    exact ⟨larPos (r t).ord q, by omega, larPos_spec _ q⟩
  -- Hence for ALL `t ≥ N₁`, `larPrefix (r t).ord (m - 1) = F`!
  have hpref_eq : ∀ t ≥ N₁, larPrefix (r t).ord (m - 1) = F := by
    intro t ht
    have hsub : F ⊆ larPrefix (r t).ord (m - 1) := by
      apply hpref_visited (N₁ - N₀) F
      · intro q hq
        have hle : visitT q ≤ F.sup visitT := Finset.le_sup (f := visitT) hq
        exact ⟨visitT q, hvisit_ge q, by omega, hvisit_eq q hq⟩
      · exact Finset.Subset.rfl
      · omega
    have hcard : (larPrefix (r t).ord (m - 1)).card = F.card := by
      rw [larPrefix_card _ (by omega)]
      omega
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
  -- For ALL `t ≥ N₁ + 1`, `(r t).hit.1 ≤ m - 1`!
  have hhit_le : ∀ t ≥ N₁ + 1, (r t).hit.1 ≤ m - 1 := by
    intro t ht
    have htsucc : (t - 1) + 1 = t := by omega
    rw [← htsucc]
    change (larPos (r (t - 1)).ord (A.step ((r (t - 1)).ord.1 ⟨0, hQpos⟩) (w (t - 1)))).1 ≤ m - 1
    rw [dmaToDPA_run_head A w (t - 1)]
    have hmem : A.step (A.run w (t - 1)) (w (t - 1)) ∈ F := by
      have : A.run w ((t - 1) + 1) ∈ F := hN₀ _ (by omega)
      exact this
    rw [← hpref_eq (t - 1) (by omega), mem_larPrefix] at hmem
    obtain ⟨i, hile, hiq⟩ := hmem
    rw [larPos_eq_of_apply _ hiq]
    exact hile
  -- And `(r t).hit.1 = m - 1` occurs INFINITELY OFTEN!
  have hhit_io : ∀ M : ℕ, ∃ t ≥ M, (r t).hit.1 = m - 1 ∧ larPrefix (r t).ord (m - 1) = F := by
    intro M
    let t₀ := max M (N₁ + 1)
    let q_last := (r t₀).ord.1 ⟨m - 1, by omega⟩
    have hqlast_F : q_last ∈ F := by
      rw [← hpref_eq t₀ (by omega), mem_larPrefix]
      exact ⟨⟨m - 1, by omega⟩, le_refl _, rfl⟩
    have hex_vis : ∃ d : ℕ, A.run w (t₀ + 1 + d) = q_last := by
      rw [mem_infSet] at hqlast_F
      obtain ⟨k, hk, hkq⟩ := hqlast_F (t₀ + 1)
      exact ⟨k - (t₀ + 1), by
        have heq : t₀ + 1 + (k - (t₀ + 1)) = k := by omega
        rw [heq, hkq]⟩
    classical
    let dStar := Nat.find hex_vis
    have hd_spec : A.run w (t₀ + 1 + dStar) = q_last := Nat.find_spec hex_vis
    have hd_min : ∀ j < dStar, A.run w (t₀ + 1 + j) ≠ q_last := fun j hj => Nat.find_min hex_vis hj
    -- Prove by induction on `j ≤ dStar` that `(r (t₀ + j)).ord.1 ⟨m - 1, _⟩ = q_last`!
    have hstay_last : ∀ j ≤ dStar, (r (t₀ + j)).ord.1 ⟨m - 1, by omega⟩ = q_last := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hne : A.run w (t₀ + 1 + j) ≠ q_last := hd_min j (by omega)
          have hnext_eq : t₀ + (j + 1) = (t₀ + j) + 1 := by omega
          rw [hnext_eq]
          let ordPrev := (r (t₀ + j)).ord
          let qnext := A.run w ((t₀ + j) + 1)
          let h := larPos ordPrev qnext
          have hord_next : (r ((t₀ + j) + 1)).ord = larMoveToFront ordPrev h := by
            change ((dmaToDPA A).step (r (t₀ + j)) (w (t₀ + j))).ord = larMoveToFront ordPrev h
            simp only [dmaToDPA, ordPrev, h, qnext]
            congr 2
            change A.step (((dmaToDPA A).run w (t₀ + j)).ord.1 ⟨0, hQpos⟩) (w (t₀ + j)) =
              A.step (A.run w (t₀ + j)) (w (t₀ + j))
            rw [dmaToDPA_run_head A w (t₀ + j)]
          have hle_m : h.1 ≤ m - 1 := by
            have hhit := hhit_le ((t₀ + j) + 1) (by omega)
            have heqh : (r ((t₀ + j) + 1)).hit = h := by
              change ((dmaToDPA A).step (r (t₀ + j)) (w (t₀ + j))).hit = h
              simp only [dmaToDPA, ordPrev, h, qnext]
              congr 1
              change A.step (((dmaToDPA A).run w (t₀ + j)).ord.1 ⟨0, hQpos⟩) (w (t₀ + j)) =
                A.step (A.run w (t₀ + j)) (w (t₀ + j))
              rw [dmaToDPA_run_head A w (t₀ + j)]
            rw [← heqh]
            exact hhit
          have hlt_m : h.1 < m - 1 := by
            by_contra hge
            have heqm : h.1 = m - 1 := by omega
            have hfin : h = ⟨m - 1, by omega⟩ := Fin.ext heqm
            have hqeq : qnext = q_last := by
              calc
                qnext = ordPrev.1 h := (larPos_spec ordPrev qnext).symm
                _ = ordPrev.1 ⟨m - 1, by omega⟩ := by rw [hfin]
                _ = q_last := hprev
            have hidx : (t₀ + j) + 1 = t₀ + 1 + j := by omega
            exact hne (hidx ▸ hqeq)
          rw [hord_next, larMoveToFront_eq_of_gt ordPrev h ⟨m - 1, by omega⟩ hlt_m]
          exact hprev
    -- At `t := t₀ + 1 + dStar = (t₀ + dStar) + 1`, the hit index is `⟨m - 1, _⟩`!
    refine ⟨t₀ + 1 + dStar, by omega, ?_, hpref_eq (t₀ + 1 + dStar) (by omega)⟩
    have hsucc : (t₀ + dStar) + 1 = t₀ + 1 + dStar := by omega
    rw [← hsucc]
    change (larPos (r (t₀ + dStar)).ord (A.step ((r (t₀ + dStar)).ord.1 ⟨0, hQpos⟩) (w (t₀ + dStar)))).1 = m - 1
    rw [dmaToDPA_run_head A w (t₀ + dStar)]
    have hstep_eq : A.step (A.run w (t₀ + dStar)) (w (t₀ + dStar)) = q_last := by
      change A.run w ((t₀ + dStar) + 1) = q_last
      rw [hsucc]
      exact hd_spec
    rw [hstep_eq]
    have hpos_m : larPos (r (t₀ + dStar)).ord q_last = ⟨m - 1, by omega⟩ :=
      larPos_eq_of_apply _ (hstay_last dStar (le_refl dStar))
    rw [hpos_m]
  -- Compute exact `minPriority` of `infSet r`!
  let pTarget := 2 * (Fintype.card Q - (m - 1)) + (if F ∈ A.table then 0 else 1)
  have hmin_eq : (dmaToDPA A).minPriority (infSet r) (infSet_nonempty r) = pTarget := by
    apply (dmaToDPA A).minPriority_eq (infSet r) (infSet_nonempty r)
    · -- Witness `s ∈ infSet r` with priority `pTarget`.
      obtain ⟨N_stab, hN_stab⟩ := infSet_stabilizes r
      obtain ⟨t, ht, hhit, hpref⟩ := hhit_io N_stab
      refine ⟨r t, hN_stab t ht, ?_⟩
      simp only [dmaToDPA, hhit, hpref, pTarget]
    · -- Lower bound: every `s ∈ infSet r` has `pTarget ≤ priority s`.
      intro s hs
      rw [mem_infSet] at hs
      obtain ⟨t, ht, hst⟩ := hs (N₁ + 1)
      rw [← hst]
      have hle := hhit_le t ht
      by_cases heq : (r t).hit.1 = m - 1
      · have hpf := hpref_eq t (by omega)
        simp only [dmaToDPA, heq, hpf, pTarget]
        exact le_refl _
      · have hlt : (r t).hit.1 < m - 1 := by omega
        simp only [dmaToDPA, pTarget]
        split_ifs <;> omega
  change (dmaToDPA A).Accepts w ↔ A.Accepts w
  simp only [DPA.Accepts, DMA.Accepts]
  have hne : (infSet r).Nonempty := infSet_nonempty r
  have hmin_eq' : (dmaToDPA A).minPriority (infSet ((dmaToDPA A).run w))
      (infSet_nonempty ((dmaToDPA A).run w)) = pTarget := hmin_eq
  rw [hmin_eq']
  simp only [pTarget]
  by_cases hF : F ∈ A.table <;> simp [hF, F]

/-- Every `DMA`-recognizable `ω`-language is `DPA`-recognizable via the `LAR` construction. -/
theorem isDMARecognizable_to_dpa {α : Type} {L : OmegaLang α} (h : IsDMARecognizable L) :
    IsDPARecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨LARState Q, inferInstance, inferInstance, dmaToDPA A, dmaToDPA_accepts A⟩

/-! ### Direct Compilers `DPA → DRA` and `DPA → DSA` -/

/-- Direct compilation of any `DPA` into an equivalent `DRA` on the identical state space. -/
def dpaToDRA {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DPA α Q) : DRA α Q where
  start := A.start
  step := A.step
  pairs :=
    ((Finset.range (Finset.univ.sup A.priority + 1)).filter (fun p => p % 2 = 0)).image (fun p =>
      (Finset.univ.filter (fun q => A.priority q < p),
       Finset.univ.filter (fun q => A.priority q = p)))

/-- `dpaToDRA A` recognizes the exact same `ω`-language as `A`. -/
theorem dpaToDRA_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DPA α Q) :
    (dpaToDRA A).accepts = A.accepts := by
  ext w
  have : Nonempty Q := ⟨A.start⟩
  let S := infSet (A.run w)
  have hSne : S.Nonempty := infSet_nonempty (A.run w)
  change (dpaToDRA A).Accepts w ↔ A.Accepts w
  simp only [DRA.Accepts, DPA.Accepts, dpaToDRA, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨pair, ⟨p, ⟨_, hpeven⟩, rfl⟩, hdisj, ⟨q, hq⟩⟩
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hle : ∀ x ∈ S, p ≤ A.priority x := by
      intro x hx
      by_contra hlt
      push Not at hlt
      exact Finset.disjoint_left.mp hdisj hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hmin : A.minPriority S hSne = p := A.minPriority_eq S hSne ⟨q, hq.1, hq.2⟩ hle
    change A.minPriority S hSne % 2 = 0
    rw [hmin]
    exact hpeven
  · intro heven
    let p := A.minPriority S hSne
    have hspec := A.minPriority_spec S hSne
    obtain ⟨q, hqS, hqp⟩ := hspec.1
    have hple : p ≤ Finset.univ.sup A.priority := by
      change A.minPriority S hSne ≤ Finset.univ.sup A.priority
      rw [← hqp]
      exact Finset.le_sup (f := A.priority) (Finset.mem_univ q)
    refine ⟨(Finset.univ.filter (fun x => A.priority x < p),
             Finset.univ.filter (fun x => A.priority x = p)),
      ⟨p, ⟨by omega, heven⟩, rfl⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxS hxl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxl
      have := hspec.2 x hxS
      omega
    · exact ⟨q, Finset.mem_inter.mpr ⟨hqS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩⟩⟩

/-- Every `DPA`-recognizable `ω`-language is `DRA`-recognizable. -/
theorem isDPARecognizable_to_dra {α : Type} {L : OmegaLang α} (h : IsDPARecognizable L) :
    IsDRARecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨Q, hF, hD, dpaToDRA A, dpaToDRA_accepts A⟩

/-- Direct compilation of any `DPA` into an equivalent `DSA` on the identical state space. -/
def dpaToDSA {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DPA α Q) : DSA α Q where
  start := A.start
  step := A.step
  pairs :=
    ((Finset.range (Finset.univ.sup A.priority + 1)).filter (fun p => p % 2 = 1)).image (fun p =>
      (Finset.univ.filter (fun q => A.priority q = p),
       Finset.univ.filter (fun q => A.priority q < p)))

/-- `dpaToDSA A` recognizes the exact same `ω`-language as `A`. -/
theorem dpaToDSA_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DPA α Q) :
    (dpaToDSA A).accepts = A.accepts := by
  ext w
  have : Nonempty Q := ⟨A.start⟩
  let S := infSet (A.run w)
  have hSne : S.Nonempty := infSet_nonempty (A.run w)
  change (dpaToDSA A).Accepts w ↔ A.Accepts w
  simp only [DSA.Accepts, DPA.Accepts, dpaToDSA, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hall
    let p := A.minPriority S hSne
    have hspec := A.minPriority_spec S hSne
    obtain ⟨q, hqS, hqp⟩ := hspec.1
    change p % 2 = 0
    by_contra hne
    have hpodd : p % 2 = 1 := by omega
    have hple : p ≤ Finset.univ.sup A.priority := by
      change A.minPriority S hSne ≤ Finset.univ.sup A.priority
      rw [← hqp]
      exact Finset.le_sup (f := A.priority) (Finset.mem_univ q)
    have himp := hall
      (Finset.univ.filter (fun x => A.priority x = p),
       Finset.univ.filter (fun x => A.priority x < p))
      ⟨p, ⟨by omega, hpodd⟩, rfl⟩
      ⟨q, Finset.mem_inter.mpr ⟨hqS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩⟩⟩
    obtain ⟨q', hq'⟩ := himp
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hq'
    have := hspec.2 q' hq'.1
    omega
  · intro heven pair hpair ⟨q, hq⟩
    rcases hpair with ⟨p, ⟨_, hpodd⟩, rfl⟩
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hspec := A.minPriority_spec S hSne
    obtain ⟨qmin, hqminS, hqminp⟩ := hspec.1
    have hle : A.minPriority S hSne ≤ p := hq.2 ▸ hspec.2 q hq.1
    have heven' : A.minPriority S hSne % 2 = 0 := heven
    have hlt : A.minPriority S hSne < p := by omega
    exact ⟨qmin, Finset.mem_inter.mpr ⟨hqminS, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hqminp.symm ▸ hlt⟩⟩⟩

/-- Every `DPA`-recognizable `ω`-language is `DSA`-recognizable. -/
theorem isDPARecognizable_to_dsa {α : Type} {L : OmegaLang α} (h : IsDPARecognizable L) :
    IsDSARecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨Q, hF, hD, dpaToDSA A, dpaToDSA_accepts A⟩

/-! ### Decidable `DMA` Emptiness & Equivalence via Reachable Accepting SCCs -/

/-- One-step reachable state expansion in a `DMA`. -/
def dmaStepReach {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : DMA α Q) (S : Finset Q) : Finset Q :=
  S ∪ S.biUnion (fun q => (Finset.univ : Finset α).image (fun a => A.step q a))

/-- Iterated reachability within `k` transitions in a `DMA`. -/
def dmaReachWithin {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : DMA α Q) : ℕ → Finset Q → Finset Q
  | 0, S => S
  | k + 1, S => dmaReachWithin A k (dmaStepReach A S)

/-- One-step transition image restricted to stay inside `F`. -/
def dmaStepIn {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : DMA α Q) (F S : Finset Q) : Finset Q :=
  (S.biUnion (fun q => (Finset.univ : Finset α).image (fun a => A.step q a))) ∩ F

/-- Iterated closure inside `F` for `k` additional steps. -/
def dmaReachInWithin {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : DMA α Q) (F : Finset Q) : ℕ → Finset Q → Finset Q
  | 0, S => S
  | k + 1, S => dmaReachInWithin A F k (S ∪ dmaStepIn A F S)

/-- States in `F` reachable from `q₁` by a nonempty path of length `≤ k + 1` staying in `F`. -/
def dmaPosReachIn {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : DMA α Q) (F : Finset Q) (k : ℕ) (q₁ : Q) : Finset Q :=
  dmaReachInWithin A F k (dmaStepIn A F {q₁})

/-- Computable test whether a Muller table entry `F` is a reachable nonempty strongly
connected subgraph closed under internal nonempty paths. -/
def isAcceptingSCC {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DMA α Q) (F : Finset Q) : Bool :=
  decide (F.Nonempty) &&
  decide (∃ q₀ ∈ F, q₀ ∈ dmaReachWithin A (Fintype.card Q) {A.start}) &&
  decide (∀ q₁ ∈ F, ∀ q₂ ∈ F, q₂ ∈ dmaPosReachIn A F (Fintype.card Q) q₁)

/-- Computable `DMA` emptiness decision procedure: `true` iff `A.accepts = ∅`. -/
def decideDMAEmpty {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DMA α Q) : Bool :=
  decide (∀ F ∈ A.table, isAcceptingSCC A F = false)

/-- Computable `DMA` language-equivalence decision procedure via `dmaSymmDiff`. -/
def decideDMAEquiv {α Q₁ Q₂ : Type} [Fintype α] [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (A₁ : DMA α Q₁) (A₂ : DMA α Q₂) : Bool :=
  decideDMAEmpty (dmaSymmDiff A₁ A₂)

/-- Predicate stating that finite word `u` maps `q₁` to `q₂` while keeping every state after
the start inside `F`. -/
def StaysIn {α Q : Type} (A : DMA α Q) (F : Finset Q) : Q → List α → Prop
  | _, [] => True
  | q, a :: as => A.step q a ∈ F ∧ StaysIn A F (A.step q a) as

/-- Concatenation preserves `StaysIn`. -/
theorem staysIn_append {α Q : Type} (A : DMA α Q) (F : Finset Q) (q : Q) (u v : List α) :
    StaysIn A F q (u ++ v) ↔ StaysIn A F q u ∧ StaysIn A F (detEval A.step q u) v := by
  induction u generalizing q with
  | nil => simp [StaysIn, detEval]
  | cons a as ih =>
      simp only [List.cons_append, StaysIn, detEval, ih, and_assoc]

/-- Exact finite-word characterization of `dmaReachWithin`. -/
theorem mem_dmaReachWithin_iff {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : DMA α Q) :
    ∀ (k : ℕ) (S : Finset Q) (q' : Q),
      q' ∈ dmaReachWithin A k S ↔ ∃ q ∈ S, ∃ u : List α, u.length ≤ k ∧ detEval A.step q u = q' := by
  intro k
  induction k with
  | zero =>
      intro S q'
      simp only [dmaReachWithin, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · intro h; exact ⟨q', h, [], rfl, rfl⟩
      · rintro ⟨q, hq, _, rfl, rfl⟩; exact hq
  | succ k ih =>
      intro S q'
      simp only [dmaReachWithin, ih, dmaStepReach, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q₁, hq₁ | ⟨q₀, hq₀, a, rfl⟩, u, hlen, heval⟩
        · exact ⟨q₁, hq₁, u, by omega, heval⟩
        · exact ⟨q₀, hq₀, a :: u, by simp; omega, heval⟩
      · rintro ⟨q₀, hq₀, u, hlen, heval⟩
        cases u with
        | nil => exact ⟨q₀, Or.inl hq₀, [], Nat.zero_le k, heval⟩
        | cons a as =>
            exact ⟨A.step q₀ a, Or.inr ⟨q₀, hq₀, a, rfl⟩, as, by simp at hlen; omega, heval⟩

/-- Exact finite-word characterization of `dmaReachInWithin`. -/
theorem mem_dmaReachInWithin_iff {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : DMA α Q) (F : Finset Q) :
    ∀ (k : ℕ) (S : Finset Q) (q' : Q),
      q' ∈ dmaReachInWithin A F k S ↔
        ∃ q ∈ S, ∃ u : List α, u.length ≤ k ∧ StaysIn A F q u ∧ detEval A.step q u = q' := by
  intro k
  induction k with
  | zero =>
      intro S q'
      simp only [dmaReachInWithin, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · intro h; exact ⟨q', h, [], rfl, trivial, rfl⟩
      · rintro ⟨q, hq, _, rfl, _, rfl⟩; exact hq
  | succ k ih =>
      intro S q'
      simp only [dmaReachInWithin, ih, Finset.mem_union, dmaStepIn, Finset.mem_inter,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q₁, hq₁ | ⟨⟨q₀, hq₀, a, rfl⟩, hmemF⟩, u, hlen, hstay, heval⟩
        · exact ⟨q₁, hq₁, u, by omega, hstay, heval⟩
        · exact ⟨q₀, hq₀, a :: u, by simp; omega, ⟨hmemF, hstay⟩, heval⟩
      · rintro ⟨q₀, hq₀, u, hlen, hstay, heval⟩
        cases u with
        | nil => exact ⟨q₀, Or.inl hq₀, [], Nat.zero_le k, trivial, heval⟩
        | cons a as =>
            exact ⟨A.step q₀ a, Or.inr ⟨⟨q₀, hq₀, a, rfl⟩, hstay.1⟩, as,
              by simp at hlen; omega, hstay.2, heval⟩

/-- Exact finite-word characterization of `dmaPosReachIn`. -/
theorem mem_dmaPosReachIn_iff {α Q : Type} [Fintype α] [DecidableEq Q]
    (A : DMA α Q) (F : Finset Q) (k : ℕ) (q₁ q₂ : Q) :
    q₂ ∈ dmaPosReachIn A F k q₁ ↔
      ∃ u : List α, 0 < u.length ∧ u.length ≤ k + 1 ∧ StaysIn A F q₁ u ∧ detEval A.step q₁ u = q₂ := by
  rw [dmaPosReachIn, mem_dmaReachInWithin_iff]
  simp only [dmaStepIn, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, exists_eq_left]
  constructor
  · rintro ⟨qmid, ⟨⟨a, rfl⟩, hmidF⟩, u, hlen, hstay, heval⟩
    exact ⟨a :: u, Nat.succ_pos _, by simp; omega, ⟨hmidF, hstay⟩, heval⟩
  · rintro ⟨u, hpos, hlen, hstay, heval⟩
    cases u with
    | nil => simp at hpos
    | cons a as =>
        exact ⟨A.step q₁ a, ⟨⟨a, rfl⟩, hstay.1⟩, as, by simp at hlen; omega, hstay.2, heval⟩

/-- Pigeonhole shortening of any finite path to length `≤ Fintype.card Q`. -/
theorem shorten_detEval {α Q : Type} [Fintype Q] (A : DMA α Q) (q₁ q₂ : Q) :
    ∀ (u : List α), detEval A.step q₁ u = q₂ →
      ∃ v : List α, v.length ≤ Fintype.card Q ∧ detEval A.step q₁ v = q₂ := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | h n ih =>
      intro heval
      by_cases hle : n ≤ Fintype.card Q
      · exact ⟨u, hlen ▸ hle, heval⟩
      · let f : Fin (n + 1) → Q := fun i => detEval A.step q₁ (u.take i.1)
        have hlt : Fintype.card Q < Fintype.card (Fin (n + 1)) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
        have hord : ∃ a b : Fin (n + 1), a.1 < b.1 ∧ f a = f b := by
          by_cases h : i.1 < j.1
          · exact ⟨i, j, h, hij⟩
          · exact ⟨j, i, by omega, hij.symm⟩
        obtain ⟨a, b, hab, hfab⟩ := hord
        let v := u.take a.1 ++ u.drop b.1
        have hvlen : v.length < n := by
          have h1 : (u.take a.1).length = a.1 := List.length_take_of_le (by omega)
          have h2 : (u.drop b.1).length = n - b.1 := by simp [hlen]
          simp only [v, List.length_append, h1, h2]
          omega
        have hveval : detEval A.step q₁ v = q₂ := by
          simp only [v, detEval_append]
          change detEval A.step (f a) (u.drop b.1) = q₂
          rw [hfab]
          change detEval A.step (detEval A.step q₁ (u.take b.1)) (u.drop b.1) = q₂
          rw [← detEval_append, List.take_append_drop]
          exact heval
        exact ih v.length hvlen v rfl hveval

/-- Pigeonhole shortening of any nonempty path staying in `F` to length `1 ≤ L ≤ Fintype.card Q`. -/
theorem shorten_staysIn {α Q : Type} [Fintype Q] (A : DMA α Q) (F : Finset Q) (q₁ q₂ : Q) :
    ∀ (u : List α), 0 < u.length → StaysIn A F q₁ u → detEval A.step q₁ u = q₂ →
      ∃ v : List α, 0 < v.length ∧ v.length ≤ Fintype.card Q ∧
        StaysIn A F q₁ v ∧ detEval A.step q₁ v = q₂ := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | h n ih =>
      intro hpos hstay heval
      by_cases hle : n ≤ Fintype.card Q
      · exact ⟨u, hlen ▸ hpos, hlen ▸ hle, hstay, heval⟩
      · -- Apply pigeonhole to the `n` nonzero positions `1, ..., n`!
        let f : Fin n → Q := fun i => detEval A.step q₁ (u.take (i.1 + 1))
        have hlt : Fintype.card Q < Fintype.card (Fin n) := by
          rw [Fintype.card_fin]; omega
        obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
        have hord : ∃ a b : Fin n, a.1 < b.1 ∧ f a = f b := by
          by_cases h : i.1 < j.1
          · exact ⟨i, j, h, hij⟩
          · exact ⟨j, i, by omega, hij.symm⟩
        obtain ⟨a, b, hab, hfab⟩ := hord
        let v := u.take (a.1 + 1) ++ u.drop (b.1 + 1)
        have hvpos : 0 < v.length := by
          have h1 : (u.take (a.1 + 1)).length = a.1 + 1 := List.length_take_of_le (by omega)
          simp only [v, List.length_append, h1]
          omega
        have hvlen : v.length < n := by
          have h1 : (u.take (a.1 + 1)).length = a.1 + 1 := List.length_take_of_le (by omega)
          have h2 : (u.drop (b.1 + 1)).length = n - (b.1 + 1) := by simp [hlen]
          simp only [v, List.length_append, h1, h2]
          omega
        have hstay_a : StaysIn A F q₁ (u.take (a.1 + 1)) := by
          have hsp : u.take (a.1 + 1) ++ u.drop (a.1 + 1) = u := List.take_append_drop _ u
          rw [← hsp, staysIn_append] at hstay
          exact hstay.1
        have hstay_b : StaysIn A F (f b) (u.drop (b.1 + 1)) := by
          have hsp : u.take (b.1 + 1) ++ u.drop (b.1 + 1) = u := List.take_append_drop _ u
          rw [← hsp, staysIn_append] at hstay
          exact hstay.2
        have hvstay : StaysIn A F q₁ v := by
          rw [staysIn_append]
          refine ⟨hstay_a, ?_⟩
          change StaysIn A F (f a) (u.drop (b.1 + 1))
          rw [hfab]
          exact hstay_b
        have hveval : detEval A.step q₁ v = q₂ := by
          simp only [v, detEval_append]
          change detEval A.step (f a) (u.drop (b.1 + 1)) = q₂
          rw [hfab]
          change detEval A.step (detEval A.step q₁ (u.take (b.1 + 1))) (u.drop (b.1 + 1)) = q₂
          rw [← detEval_append, List.take_append_drop]
          exact heval
        exact ih v.length hvlen v rfl hvpos hvstay hveval

/-- Evaluating `periodicWord c hc` from a state `q₀` that `c` maps back to `q₀` stays inside
the states visited along `c` and hits every state along `c` infinitely often. -/
theorem staysIn_detEval_prefix {α Q : Type} (A : DMA α Q) (F : Finset Q) (q : Q) :
    ∀ (u : List α), StaysIn A F q u → ∀ k, 1 ≤ k → k ≤ u.length →
      detEval A.step q (u.take k) ∈ F := by
  intro u
  induction u generalizing q with
  | nil => intro _ k hk1 hk2; simp at hk2; omega
  | cons a as ih =>
      intro hstay k hk1 hk2
      cases k with
      | zero => omega
      | succ k' =>
          cases k' with
          | zero => simpa [detEval] using hstay.1
          | succ k'' =>
              simp only [List.take_succ_cons, detEval]
              exact ih (A.step q a) hstay.2 (k'' + 1) (Nat.succ_pos _) (by simp at hk2; omega)

/-- Every state in a strongly connected `F` with a reachable entry point `q₀` gives rise to
an ultimately periodic `ω`-word accepted by `A`. -/
theorem accepting_periodic_of_scc {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DMA α Q) {F : Finset Q} (hFtab : F ∈ A.table) (hscc : isAcceptingSCC A F = true) :
    ∃ (u c : List α) (hc : 0 < c.length), A.Accepts (omegaConcat u (periodicWord c hc)) := by
  simp only [isAcceptingSCC, Bool.and_eq_true, decide_eq_true_eq] at hscc
  obtain ⟨⟨hFne, ⟨q₀, hq₀F, hq₀reach⟩⟩, hconn⟩ := hscc
  rw [mem_dmaReachWithin_iff] at hq₀reach
  obtain ⟨qs, hqs, u, _, hueval⟩ := hq₀reach
  simp only [Finset.mem_singleton] at hqs
  subst hqs
  -- Build a single nonempty cycle `c` from `q₀` to `q₀` visiting all states of `F` and staying in `F`.
  have hex_seg : ∀ q₁ ∈ F, ∀ q₂ ∈ F,
      ∃ seg : List α, 0 < seg.length ∧ StaysIn A F q₁ seg ∧ detEval A.step q₁ seg = q₂ := by
    intro q₁ hq₁ q₂ hq₂
    have hr := hconn q₁ hq₁ q₂ hq₂
    rw [mem_dmaPosReachIn_iff] at hr
    obtain ⟨seg, hpos, _, hstay, heval⟩ := hr
    exact ⟨seg, hpos, hstay, heval⟩
  -- Inductively build a cycle visiting any finite list `L` of elements of `F`.
  have hbuild : ∀ (L : List Q), (∀ x ∈ L, x ∈ F) →
      ∃ c : List α, 0 < c.length ∧ StaysIn A F q₀ c ∧ detEval A.step q₀ c = q₀ ∧
        ∀ x ∈ L, ∃ k ≤ c.length, detEval A.step q₀ (c.take k) = x := by
    intro L
    induction L with
    | nil =>
        intro _
        obtain ⟨seg, hpos, hstay, heval⟩ := hex_seg q₀ hq₀F q₀ hq₀F
        exact ⟨seg, hpos, hstay, heval, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons x xs ih =>
        intro hL
        have hxF : x ∈ F := hL x List.mem_cons_self
        obtain ⟨c₁, hc₁pos, hc₁stay, hc₁eval, hc₁vis⟩ :=
          ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        obtain ⟨s₁, hs₁pos, hs₁stay, hs₁eval⟩ := hex_seg q₀ hq₀F x hxF
        obtain ⟨s₂, hs₂pos, hs₂stay, hs₂eval⟩ := hex_seg x hxF q₀ hq₀F
        refine ⟨c₁ ++ s₁ ++ s₂, by simp; omega, ?_, ?_, ?_⟩
        · rw [staysIn_append, staysIn_append]
          refine ⟨⟨hc₁stay, ?_⟩, ?_⟩
          · rw [hc₁eval]; exact hs₁stay
          · rw [detEval_append, hc₁eval, hs₁eval]; exact hs₂stay
        · rw [detEval_append, detEval_append, hc₁eval, hs₁eval, hs₂eval]
        · intro y hy
          rw [List.mem_cons] at hy
          rcases hy with rfl | hyxs
          · refine ⟨c₁.length + s₁.length, by simp, ?_⟩
            have htk : (c₁ ++ s₁ ++ s₂).take (c₁.length + s₁.length) = c₁ ++ s₁ := by
              rw [List.take_left' (by simp)]
            rw [htk, detEval_append, hc₁eval, hs₁eval]
          · obtain ⟨k, hkle, hkeq⟩ := hc₁vis y hyxs
            refine ⟨k, by simp; omega, ?_⟩
            have htk : (c₁ ++ s₁ ++ s₂).take k = c₁.take k := by
              rw [List.append_assoc, List.take_append_of_le_length hkle]
            rw [htk, hkeq]
  obtain ⟨c, hcpos, hcstay, hceval, hcvis⟩ :=
    hbuild F.toList (fun x hx => Finset.mem_toList.mp hx)
  refine ⟨u, c, hcpos, ?_⟩
  let w := omegaConcat u (periodicWord c hcpos)
  -- Show `A.run w (u.length + d) = detEval A.step q₀ (c.take (d % c.length))` for all `d`!
  have hrun_u : A.run w u.length = q₀ := by
    rw [DMA.run, detRun_eq_detEval, slice_omegaConcat_prefix, hueval]
  have hrun_per : ∀ d : ℕ, A.run w (u.length + d) = detEval A.step q₀ (c.take (d % c.length)) := by
    intro d
    induction d with
    | zero => simp [hrun_u, detEval]
    | succ d ih =>
        have hstep : A.run w (u.length + (d + 1)) = A.step (A.run w (u.length + d)) (w (u.length + d)) := by
          have heq : u.length + (d + 1) = (u.length + d) + 1 := by omega
          rw [heq]; rfl
        have hsym : w (u.length + d) = c[d % c.length]'(Nat.mod_lt d hcpos) := by
          have hdrop := congrFun (dropWord_omegaConcat u (periodicWord c hcpos)) d
          simpa [dropWord, periodicWord] using hdrop
        rw [hstep, ih, hsym]
        have hmod_lt : d % c.length < c.length := Nat.mod_lt d hcpos
        have htk : c.take (d % c.length + 1) = c.take (d % c.length) ++ [c[d % c.length]'hmod_lt] := by
          refine List.ext_getElem ?_ ?_
          · simp [Nat.min_eq_left (by omega : d % c.length + 1 ≤ c.length)]
          · intro i h1 h2
            by_cases hi : i < d % c.length
            · have hlt_tk : i < (c.take (d % c.length)).length := by simp; omega
              rw [List.getElem_append_left hlt_tk]
              simp
            · have heqi : i = d % c.length := by simp at h1; omega
              subst heqi
              have hlen_tk : (c.take (d % c.length)).length = d % c.length :=
                List.length_take_of_le (le_of_lt hmod_lt)
              rw [List.getElem_append_right (le_of_eq hlen_tk)]
              simp [hlen_tk]
        have heval_step : A.step (detEval A.step q₀ (c.take (d % c.length))) (c[d % c.length]'hmod_lt) =
            detEval A.step q₀ (c.take (d % c.length + 1)) := by
          rw [htk, detEval_append]; rfl
        rw [heval_step]
        by_cases hwrap : d % c.length + 1 < c.length
        · have hmod_s : (d + 1) % c.length = d % c.length + 1 := by
            have h1 := Nat.div_add_mod d c.length
            have h2 : (d + 1) % c.length = (c.length * (d / c.length) + (d % c.length + 1)) % c.length := by
              congr 1; omega
            rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
          rw [hmod_s]
        · have heqc : d % c.length + 1 = c.length := by omega
          have hmod0 : (d + 1) % c.length = 0 := by
            have h1 := Nat.div_add_mod d c.length
            have h2 : d + 1 = c.length * (d / c.length + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              omega
            rw [h2, Nat.mul_mod_right]
          rw [heqc, hmod0, List.take_length, hceval]
          rfl
  -- Deduce `infSet (A.run w) = F`!
  have hinf_eq : infSet (A.run w) = F := by
    ext q
    rw [mem_infSet]
    constructor
    · intro hq
      obtain ⟨k, hk, hkq⟩ := hq u.length
      have hsub : u.length + (k - u.length) = k := by omega
      rw [← hsub, hrun_per] at hkq
      rw [← hkq]
      by_cases hmod0 : (k - u.length) % c.length = 0
      · rw [hmod0]; simpa [detEval] using hq₀F
      · exact staysIn_detEval_prefix A F q₀ c hcstay _ (by omega) (le_of_lt (Nat.mod_lt _ hcpos))
    · intro hqF N
      obtain ⟨k, hkle, hkeq⟩ := hcvis q (Finset.mem_toList.mpr hqF)
      let t := u.length + (N + 1) * c.length + k
      have hNle : N ≤ (N + 1) * c.length :=
        le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right (N + 1) hcpos)
      refine ⟨t, by omega, ?_⟩
      have hsub : t = u.length + ((N + 1) * c.length + k) := by omega
      rw [hsub, hrun_per]
      by_cases hklt : k < c.length
      · have hmod : ((N + 1) * c.length + k) % c.length = k := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hklt]
        rw [hmod, hkeq]
      · have hkeqc : k = c.length := by omega
        have hmod : ((N + 1) * c.length + k) % c.length = 0 := by
          rw [hkeqc, ← Nat.succ_mul, Nat.mul_mod_left]
        rw [hmod]
        rw [hkeqc, List.take_length, hceval] at hkeq
        simpa [detEval] using hkeq
  change infSet (A.run w) ∈ A.table
  rw [hinf_eq]
  exact hFtab

/-- Soundness and completeness of `decideDMAEmpty`: `decideDMAEmpty A = true ↔ A.accepts = ∅`. -/
theorem decideDMAEmpty_iff {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q] (A : DMA α Q) :
    decideDMAEmpty A = true ↔ A.accepts = ∅ := by
  simp only [decideDMAEmpty, decide_eq_true_eq]
  constructor
  · intro hall
    ext w
    simp only [DMA.accepts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hacc
    let F := infSet (A.run w)
    have hFtab : F ∈ A.table := hacc
    have : Nonempty Q := ⟨A.start⟩
    have hFne : F.Nonempty := infSet_nonempty (A.run w)
    obtain ⟨N, hN⟩ := infSet_stabilizes (A.run w)
    -- `A.run w N ∈ F` is reachable from `A.start` within `Fintype.card Q` steps.
    have hreach : A.run w N ∈ dmaReachWithin A (Fintype.card Q) {A.start} := by
      have hev : detEval A.step A.start (slice w 0 N) = A.run w N :=
        (detRun_eq_detEval A.start A.step w N).symm
      obtain ⟨v, hvlen, hvev⟩ := shorten_detEval A A.start (A.run w N) (slice w 0 N) hev
      rw [mem_dmaReachWithin_iff]
      exact ⟨A.start, Finset.mem_singleton_self _, v, hvlen, hvev⟩
    -- Every `q₁, q₂ ∈ F` has a nonempty path inside `F` of length `≤ Fintype.card Q`.
    have hconn : ∀ q₁ ∈ F, ∀ q₂ ∈ F, q₂ ∈ dmaPosReachIn A F (Fintype.card Q) q₁ := by
      intro q₁ hq₁ q₂ hq₂
      rw [mem_infSet] at hq₁ hq₂
      obtain ⟨k₁, hk₁, hq₁eq⟩ := hq₁ N
      obtain ⟨k₂, hk₂, hq₂eq⟩ := hq₂ (k₁ + 1)
      let seg := slice w k₁ k₂
      have hseg_pos : 0 < seg.length := by simp [seg]; omega
      have hseg_eval : detEval A.step q₁ seg = q₂ := by
        rw [← hq₁eq, ← hq₂eq]
        exact (detRun_add_eq_detEval A.start A.step w (by omega : k₁ ≤ k₂)).symm
      have hseg_stay : StaysIn A F q₁ seg := by
        have hgen : ∀ (i j : ℕ), N ≤ i → i ≤ j → StaysIn A F (A.run w i) (slice w i j) := by
          intro i j hi hij
          induction hdiff : j - i generalizing i with
          | zero =>
              have heq : i = j := by omega
              subst heq; simp [StaysIn]
          | succ d ih =>
              have hlt : i < j := by omega
              have hcons : slice w i j = w i :: slice w (i + 1) j := by
                have hsub : j - i = d + 1 := hdiff
                simp only [slice, hsub, List.range_succ_eq_map, List.map_cons, List.map_map,
                  Nat.add_zero]
                congr 1
                have hsub2 : j - (i + 1) = d := by omega
                rw [hsub2]
                refine List.map_congr_left ?_
                intro x _
                dsimp only [Function.comp_apply]
                congr 1; omega
              rw [hcons]
              refine ⟨?_, ?_⟩
              · exact hN (i + 1) (by omega)
              · exact ih (i + 1) (by omega) (by omega) (by omega)
        rw [← hq₁eq]
        exact hgen k₁ k₂ hk₁ (by omega)
      obtain ⟨v, hvpos, hvlen, hvstay, hveval⟩ :=
        shorten_staysIn A F q₁ q₂ seg hseg_pos hseg_stay hseg_eval
      rw [mem_dmaPosReachIn_iff]
      exact ⟨v, hvpos, by omega, hvstay, hveval⟩
    have hscc : isAcceptingSCC A F = true := by
      simp only [isAcceptingSCC, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hFne, ⟨A.run w N, hN N (le_refl N), hreach⟩⟩, hconn⟩
    have hfalse := hall F hFtab
    rw [hscc] at hfalse
    cases hfalse
  · intro hempty F hFtab
    cases h : isAcceptingSCC A F with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨u, c, hc, hacc⟩ := accepting_periodic_of_scc A hFtab h
        have hmem : omegaConcat u (periodicWord c hc) ∈ A.accepts := hacc
        rw [hempty] at hmem
        exact hmem

/-- Soundness and completeness of `decideDMAEquiv`: `decideDMAEquiv A₁ A₂ = true ↔ A₁.accepts = A₂.accepts`. -/
theorem decideDMAEquiv_iff {α Q₁ Q₂ : Type} [Fintype α] [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (A₁ : DMA α Q₁) (A₂ : DMA α Q₂) :
    decideDMAEquiv A₁ A₂ = true ↔ A₁.accepts = A₂.accepts := by
  rw [decideDMAEquiv, decideDMAEmpty_iff]
  constructor
  · intro hempty
    ext w
    have hnot : ¬ (dmaSymmDiff A₁ A₂).Accepts w := by
      intro h
      have hmem : w ∈ (dmaSymmDiff A₁ A₂).accepts := h
      rw [hempty] at hmem
      exact hmem
    rw [dmaSymmDiff_accepts] at hnot
    tauto
  · intro heq
    ext w
    simp only [DMA.accepts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rw [dmaSymmDiff_accepts]
    have hw : A₁.Accepts w ↔ A₂.Accepts w := by
      change w ∈ A₁.accepts ↔ w ∈ A₂.accepts
      rw [heq]
    tauto

/-- **Ultimately Periodic Witness Theorem:** A `DMA` recognizes a nonempty `ω`-language iff it
accepts some ultimately periodic `ω`-word `u · c^ω`. -/
theorem dma_nonempty_iff_periodic {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : DMA α Q) :
    A.accepts.Nonempty ↔ ∃ (u c : List α) (hc : 0 < c.length),
      A.Accepts (omegaConcat u (periodicWord c hc)) := by
  constructor
  · intro ⟨w, hw⟩
    have hnot_empty : decideDMAEmpty A = false := by
      cases h : decideDMAEmpty A with
      | false => rfl
      | true =>
          exfalso
          rw [decideDMAEmpty_iff] at h
          rw [h] at hw
          exact hw
    simp only [decideDMAEmpty, decide_eq_false_iff_not, not_forall] at hnot_empty
    obtain ⟨F, hFtab, hnot_false⟩ := hnot_empty
    have hscc : isAcceptingSCC A F = true := by
      cases h : isAcceptingSCC A F with
      | true => rfl
      | false => exact False.elim (hnot_false h)
    exact accepting_periodic_of_scc A hFtab hscc
  · rintro ⟨u, c, hc, hacc⟩
    exact ⟨omegaConcat u (periodicWord c hc), hacc⟩

/-- **Flagship Theorem 2 (Deterministic `ω`-Acceptance Hierarchy Equivalence & Decidability):**
All five acceptance conditions `DMA`, `DPA`, `DRA`, `DSA`, and `NBW` (together with `ω`-regular
expressions) define the exact same class of `ω`-languages, and `DMA` emptiness and equivalence
are constructively decidable with ultimately periodic witness extraction. -/
theorem mcn66_acceptance_equivalence_and_dpa_dra {α : Type} (L : OmegaLang α) :
    (IsDMARecognizable L ↔ IsDPARecognizable L) ∧
    (IsDMARecognizable L ↔ IsDRARecognizable L) ∧
    (IsDMARecognizable L ↔ IsDSARecognizable L) ∧
    (IsDMARecognizable L ↔ IsNBWRecognizable L) ∧
    (IsDMARecognizable L ↔ IsOmegaRegular L) := by
  have h1 : IsDMARecognizable L ↔ IsDPARecognizable L :=
    ⟨isDMARecognizable_to_dpa, isDPARecognizable_to_dma⟩
  have h2 : IsDMARecognizable L ↔ IsDRARecognizable L :=
    ⟨fun h => isDPARecognizable_to_dra (h1.mp h), isDRARecognizable_to_dma⟩
  have h3 : IsDMARecognizable L ↔ IsDSARecognizable L :=
    ⟨fun h => isDPARecognizable_to_dsa (h1.mp h), isDSARecognizable_to_dma⟩
  have h4 : IsDMARecognizable L ↔ IsNBWRecognizable L := (mcn66_nbw_iff_dma L).symm
  have h5 : IsDMARecognizable L ↔ IsOmegaRegular L :=
    h4.trans (omegaRegular_iff_nbw_and_dma L).1.symm
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Flagship Theorem 3: Strict Separations (`DBW ⊊ DMA`, `DCA ⊊ DMA`) & Concrete Witnesses -/

/-- The language `(0 + 1)* 1^ω` of Boolean `ω`-words that are eventually always `true`. -/
def evAlwaysLang : OmegaLang Bool :=
  {w | ∃ N : ℕ, ∀ k ≥ N, w k = true}

/-- The language `(1* 0)^ω` of Boolean `ω`-words containing `false` infinitely often. -/
def ioFalseLang : OmegaLang Bool :=
  {w | ∀ N : ℕ, ∃ k ≥ N, w k = false}

/-- `ioFalseLang` is the exact complement of `evAlwaysLang`. -/
theorem ioFalseLang_eq_compl : ioFalseLang = evAlwaysLangᶜ := by
  ext w
  simp only [ioFalseLang, evAlwaysLang, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_forall]
  constructor
  · intro h N
    obtain ⟨k, hk, hkf⟩ := h N
    exact ⟨k, hk, by simp [hkf]⟩
  · intro h N
    obtain ⟨k, hk, hkt⟩ := h N
    cases hwk : w k with
    | false => exact ⟨k, hk, hwk⟩
    | true => exact False.elim (hkt hwk)

/-- 2-state `DCA` recognizing `evAlwaysLang` (`(0 + 1)* 1^ω`). -/
def evAlwaysDCA : DCA Bool Bool where
  start := false
  step := fun _ a => a
  accept := {true}

/-- 2-state `DBW` recognizing `ioFalseLang` (`(1* 0)^ω`). -/
def ioFalseDBW : DBW Bool Bool where
  start := true
  step := fun _ a => a
  accept := {false}

/-- 2-state `DMA` recognizing `evAlwaysLang`. -/
def evAlwaysDMA : DMA Bool Bool where
  start := false
  step := fun _ a => a
  table := {{true}}

/-- 2-state `DMA` recognizing `ioFalseLang`. -/
def ioFalseDMA : DMA Bool Bool where
  start := false
  step := fun _ a => a
  table := {{false}, {false, true}}

/-- 2-state min-priority-even `DPA` recognizing `evAlwaysLang` (`true ↦ 2`, `false ↦ 1`). -/
def evAlwaysDPA : DPA Bool Bool where
  start := false
  step := fun _ a => a
  priority := fun b => if b then 2 else 1

/-- 2-state min-priority-even `DPA` recognizing `ioFalseLang` (`false ↦ 0`, `true ↦ 1`). -/
def ioFalseDPA : DPA Bool Bool where
  start := false
  step := fun _ a => a
  priority := fun b => if b then 1 else 0

/-- Helper: memoryless transition `fun _ a => a` reads `w (k - 1)` at every positive step `k`. -/
theorem detRun_lastSym (s : Bool) (w : OmegaWord Bool) (k : ℕ) :
    detRun s (fun _ a => a) w (k + 1) = w k := rfl

/-- `evAlwaysDCA` recognizes `evAlwaysLang`. -/
theorem evAlwaysDCA_accepts : evAlwaysDCA.accepts = evAlwaysLang := by
  ext w
  simp only [DCA.accepts, DCA.Accepts, DCA.run, evAlwaysDCA, evAlwaysLang, Set.mem_ofPred_eq,
    Finset.mem_singleton]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun k hk => hN (k + 1) (by omega)⟩
  · rintro ⟨N, hN⟩
    refine ⟨N + 1, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k' => exact hN k' (by omega)

/-- `ioFalseDBW` recognizes `ioFalseLang`. -/
theorem ioFalseDBW_accepts : ioFalseDBW.accepts = ioFalseLang := by
  ext w
  simp only [DBW.accepts, DBW.Accepts, DBW.run, ioFalseDBW, ioFalseLang, Set.mem_ofPred_eq,
    Finset.mem_singleton]
  constructor
  · intro h N
    obtain ⟨k, hk, hkf⟩ := h (N + 1)
    cases k with
    | zero => omega
    | succ k' => exact ⟨k', by omega, hkf⟩
  · intro h N
    obtain ⟨k, hk, hkf⟩ := h N
    exact ⟨k + 1, by omega, hkf⟩

/-- `evAlwaysDMA` recognizes `evAlwaysLang`. -/
theorem evAlwaysDMA_accepts : evAlwaysDMA.accepts = evAlwaysLang := by
  rw [← evAlwaysDCA_accepts, ← dcaToDMA_accepts evAlwaysDCA]
  ext w
  change infSet (evAlwaysDMA.run w) ∈ evAlwaysDMA.table ↔
    infSet (evAlwaysDCA.run w) ∈ (dcaToDMA evAlwaysDCA).table
  have hrun : evAlwaysDMA.run w = evAlwaysDCA.run w := rfl
  rw [hrun]
  have hne : infSet (evAlwaysDCA.run w) ≠ ∅ := (infSet_nonempty _).ne_empty
  generalize hS : infSet (evAlwaysDCA.run w) = S at hne ⊢
  clear hS hrun w
  revert S hne
  decide

/-- `ioFalseDMA` recognizes `ioFalseLang`. -/
theorem ioFalseDMA_accepts : ioFalseDMA.accepts = ioFalseLang := by
  rw [ioFalseLang_eq_compl, ← evAlwaysDMA_accepts, ← dmaCompl_accepts evAlwaysDMA]
  ext w
  change infSet (ioFalseDMA.run w) ∈ ioFalseDMA.table ↔
    infSet (evAlwaysDMA.run w) ∈ (dmaCompl evAlwaysDMA).table
  have hrun : ioFalseDMA.run w = evAlwaysDMA.run w := rfl
  rw [hrun]
  have hne : infSet (evAlwaysDMA.run w) ≠ ∅ := (infSet_nonempty _).ne_empty
  generalize hS : infSet (evAlwaysDMA.run w) = S at hne ⊢
  clear hS hrun w
  revert S hne
  decide

/-- `evAlwaysDPA` recognizes `evAlwaysLang`. -/
theorem evAlwaysDPA_accepts : evAlwaysDPA.accepts = evAlwaysLang := by
  rw [← evAlwaysDMA_accepts, ← dpaToDMA_accepts evAlwaysDPA]
  ext w
  change infSet (evAlwaysDPA.run w) ∈ (dpaToDMA evAlwaysDPA).table ↔
    infSet (evAlwaysDMA.run w) ∈ evAlwaysDMA.table
  have hrun : evAlwaysDPA.run w = evAlwaysDMA.run w := rfl
  rw [hrun]
  have hne : infSet (evAlwaysDMA.run w) ≠ ∅ := (infSet_nonempty _).ne_empty
  generalize hS : infSet (evAlwaysDMA.run w) = S at hne ⊢
  clear hS hrun w
  revert S hne
  decide

/-- `ioFalseDPA` recognizes `ioFalseLang`. -/
theorem ioFalseDPA_accepts : ioFalseDPA.accepts = ioFalseLang := by
  rw [← ioFalseDMA_accepts, ← dpaToDMA_accepts ioFalseDPA]
  ext w
  change infSet (ioFalseDPA.run w) ∈ (dpaToDMA ioFalseDPA).table ↔
    infSet (ioFalseDMA.run w) ∈ ioFalseDMA.table
  have hrun : ioFalseDPA.run w = ioFalseDMA.run w := rfl
  rw [hrun]
  have hne : infSet (ioFalseDMA.run w) ≠ ∅ := (infSet_nonempty _).ne_empty
  generalize hS : infSet (ioFalseDMA.run w) = S at hne ⊢
  clear hS hrun w
  revert S hne
  decide

/-- Exact duality between `DCA` and `DBW`: the complement of a `DCA` is a `DBW`. -/
def dcaComplToDBW {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DCA α Q) : DBW α Q where
  start := A.start
  step := A.step
  accept := Finset.univ \ A.accept

/-- `dcaComplToDBW A` recognizes the exact complement `(A.accepts)ᶜ`. -/
theorem dcaComplToDBW_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DCA α Q) :
    (dcaComplToDBW A).accepts = (A.accepts)ᶜ := by
  ext w
  change (dcaComplToDBW A).Accepts w ↔ ¬ A.Accepts w
  rw [(dcaComplToDBW A).accepts_iff_infSet, A.accepts_iff_infSet]
  have hrun : (dcaComplToDBW A).run w = A.run w := rfl
  rw [hrun]
  simp only [dcaComplToDBW, Finset.Nonempty, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.not_subset]

/-- **Sharpness 1a:** `evAlwaysLang` (`(0+1)* 1^ω`) is recognized by NO Deterministic Büchi
Automaton (`DBW`). -/
theorem evAlwaysLang_not_dbw : ¬ IsDBWRecognizable evAlwaysLang := by
  rintro ⟨Q, _, _, A, hA⟩
  -- For any finite prefix `u`, `omegaConcat u (fun _ => true) ∈ evAlwaysLang`, so `A` visits
  -- `A.accept` at some time `t > u.length`.
  have hext : ∀ u : List Bool, ∃ t : ℕ, u.length < t ∧
      A.run (omegaConcat u (fun _ => true)) t ∈ A.accept := by
    intro u
    have hmem : omegaConcat u (fun _ => true) ∈ evAlwaysLang := by
      refine ⟨u.length, fun k hk => ?_⟩
      simp only [omegaConcat]
      have hnot : ¬ (k < u.length) := by omega
      simp [hnot]
    rw [← hA] at hmem
    exact hmem (u.length + 1)
  -- Recursively construct strictly extending prefixes `pref k` ending in `false` after each visit.
  let stepPref : List Bool → List Bool := fun u =>
    slice (omegaConcat u (fun _ => true)) 0 (Classical.choose (hext u)) ++ [false]
  let pref : ℕ → List Bool := Nat.rec [] (fun _ u => stepPref u)
  let accTime : ℕ → ℕ := fun k => Classical.choose (hext (pref k))
  have hacc_gt : ∀ k, (pref k).length < accTime k := fun k =>
    (Classical.choose_spec (hext (pref k))).1
  have hacc_mem : ∀ k, A.run (omegaConcat (pref k) (fun _ => true)) (accTime k) ∈ A.accept :=
    fun k => (Classical.choose_spec (hext (pref k))).2
  have hpref_len : ∀ k, (pref (k + 1)).length = accTime k + 1 := fun k => by
    simp [pref, stepPref, accTime]
  have hpref_mono : ∀ k, k ≤ (pref k).length := by
    intro k
    induction k with
    | zero => exact le_refl 0
    | succ k ih =>
        rw [hpref_len]
        have := hacc_gt k
        omega
  -- `pref k` is a prefix of `pref (k + 1)`.
  have hpref_step : ∀ k (i : ℕ) (hi : i < (pref k).length),
      (pref (k + 1))[i]'(by rw [hpref_len]; have := hacc_gt k; omega) = (pref k)[i]'hi := by
    intro k i hi
    have hlt : i < accTime k := lt_trans hi (hacc_gt k)
    have hlt_sl : i < (slice (omegaConcat (pref k) (fun _ => true)) 0 (accTime k)).length := by
      simp [hlt]
    change (slice (omegaConcat (pref k) (fun _ => true)) 0 (accTime k) ++ [false])[i]'_ = _
    rw [List.getElem_append_left hlt_sl]
    simp [slice, omegaConcat, hi]
  have hpref_len_mono : ∀ {a b : ℕ}, a ≤ b → (pref a).length ≤ (pref b).length := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_refl _
    | succ d ih =>
        refine le_trans (ih (Nat.le_add_right a d)) ?_
        have heq : a + (d + 1) = (a + d) + 1 := by omega
        rw [heq, hpref_len]
        have := hacc_gt (a + d)
        omega
  have hpref_le : ∀ {a b : ℕ} (hab : a ≤ b) (i : ℕ) (hi : i < (pref a).length),
      (pref b)[i]'(lt_of_lt_of_le hi (hpref_len_mono hab)) = (pref a)[i]'hi := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => intro i hi; rfl
    | succ d ih =>
        intro i hi
        have hid : i < (pref (a + d)).length :=
          lt_of_lt_of_le hi (hpref_len_mono (Nat.le_add_right a d))
        have h1 := hpref_step (a + d) i hid
        have h2 := ih (Nat.le_add_right a d) i hi
        exact h1.trans h2
  -- Diagonal `ω`-word `w_diag` defined as the limit of `pref k`.
  let w_diag : OmegaWord Bool := fun i => (pref (i + 1))[i]'(by have := hpref_mono (i + 1); omega)
  have hw_diag_eq : ∀ k (i : ℕ) (hi : i < (pref k).length), w_diag i = (pref k)[i]'hi := by
    intro k i hi
    by_cases hle : i + 1 ≤ k
    · exact (hpref_le hle i (by have := hpref_mono (i + 1); omega)).symm
    · have hge : k ≤ i + 1 := by omega
      exact hpref_le hge i hi
  -- Show `w_diag` agrees with `omegaConcat (pref k) (fun _ => true)` on `0 .. accTime k - 1`.
  have hw_agree : ∀ k i, i < accTime k → w_diag i = omegaConcat (pref k) (fun _ => true) i := by
    intro k i hi
    have hi1 : i < (pref (k + 1)).length := by rw [hpref_len]; omega
    rw [hw_diag_eq (k + 1) i hi1]
    have hlt_sl : i < (slice (omegaConcat (pref k) (fun _ => true)) 0 (accTime k)).length := by
      simp [hi]
    change (slice (omegaConcat (pref k) (fun _ => true)) 0 (accTime k) ++ [false])[i]'_ = _
    rw [List.getElem_append_left hlt_sl]
    simp [slice]
  -- Hence `A.run w_diag (accTime k) ∈ A.accept` for all `k`.
  have hrun_eq : ∀ (w₁ w₂ : OmegaWord Bool) (t : ℕ),
      (∀ i < t, w₁ i = w₂ i) → A.run w₁ t = A.run w₂ t := by
    intro w₁ w₂ t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro h
        change A.step (A.run w₁ t) (w₁ t) = A.step (A.run w₂ t) (w₂ t)
        rw [ih (fun i hi => h i (by omega)), h t (Nat.lt_succ_self t)]
  have hdiag_acc : A.Accepts w_diag := by
    intro N
    refine ⟨accTime N, ?_, ?_⟩
    · have := hpref_mono N; have := hacc_gt N; omega
    · rw [hrun_eq w_diag (omegaConcat (pref N) (fun _ => true)) (accTime N) (hw_agree N)]
      exact hacc_mem N
  -- Yet `w_diag (accTime k) = false` for every `k`, contradicting `w_diag ∈ evAlwaysLang`!
  have hdiag_mem : w_diag ∈ evAlwaysLang := by
    rw [← hA]; exact hdiag_acc
  obtain ⟨N, hN⟩ := hdiag_mem
  have hfalse : w_diag (accTime N) = false := by
    have hi1 : accTime N < (pref (N + 1)).length := by rw [hpref_len]; omega
    rw [hw_diag_eq (N + 1) (accTime N) hi1]
    simp [pref, stepPref, accTime]
  have htrue : w_diag (accTime N) = true := hN (accTime N) (by
    have := hpref_mono N; have := hacc_gt N; omega)
  rw [hfalse] at htrue
  cases htrue

/-- **Sharpness 1b:** `ioFalseLang` (`(1* 0)^ω`) is recognized by NO Deterministic Co-Büchi
Automaton (`DCA`). -/
theorem ioFalseLang_not_dca : ¬ IsDCARecognizable ioFalseLang := by
  rintro ⟨Q, hF, hD, A, hA⟩
  apply evAlwaysLang_not_dbw
  refine ⟨Q, hF, hD, dcaComplToDBW A, ?_⟩
  rw [dcaComplToDBW_accepts, hA, ioFalseLang_eq_compl, compl_compl]

/-- Tagged Boolean combination over `Bool` sitting strictly above `DBW ∪ DCA` inside `DMA`:
`true :: evAlwaysLang ∪ false :: ioFalseLang`. -/
def neitherDBWNorDCALang : OmegaLang Bool :=
  {w | (w 0 = true ∧ dropWord w 1 ∈ evAlwaysLang) ∨
       (w 0 = false ∧ dropWord w 1 ∈ ioFalseLang)}

/-- 3-state `DMA` recognizing `neitherDBWNorDCALang`: state `none` is start,
`some (true, b)` tracks `evAlwaysLang`, `some (false, b)` tracks `ioFalseLang`. -/
def neitherDMA : DMA Bool (Option (Bool × Bool)) where
  start := none
  step := fun s a =>
    match s with
    | none => some (a, a)
    | some (tag, _) => some (tag, a)
  table :=
    {{some (true, true)},
     {some (false, false)},
     {some (false, false), some (false, true)}}

/-- `neitherDMA` recognizes `neitherDBWNorDCALang`. -/
theorem neitherDMA_accepts : neitherDMA.accepts = neitherDBWNorDCALang := by
  ext w
  have hrun_pos : ∀ k : ℕ, neitherDMA.run w (k + 1) = some (w 0, w k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        change neitherDMA.step (neitherDMA.run w (k + 1)) (w (k + 1)) = _
        rw [ih]
        rfl
  have hinf_shift : infSet (neitherDMA.run w) =
      (infSet (fun k => w (k + 1))).image (fun b => some (w 0, b)) := by
    rw [← infSet_shift (neitherDMA.run w) 2, ← infSet_map (fun b => some (w 0, b))]
    congr 1
    funext k
    have heq : 2 + k = (k + 1) + 1 := by omega
    rw [heq, hrun_pos (k + 1)]
  have hshift_ev : dropWord w 1 ∈ evAlwaysLang ↔ infSet (fun k => w (k + 1)) = {true} := by
    have hinf_ev : infSet (evAlwaysDMA.run (dropWord w 1)) = infSet (fun k => w (k + 1)) := by
      rw [← infSet_shift (evAlwaysDMA.run (dropWord w 1)) 1]
      congr 1
      funext k
      have h1 : 1 + k = k + 1 := by omega
      rw [h1]
      change w (1 + k) = w (k + 1)
      rw [h1]
    have hacc : dropWord w 1 ∈ evAlwaysDMA.accepts ↔ dropWord w 1 ∈ evAlwaysLang := by
      rw [evAlwaysDMA_accepts]
    change infSet (evAlwaysDMA.run (dropWord w 1)) ∈ evAlwaysDMA.table ↔ _ at hacc
    rw [hinf_ev] at hacc
    simpa [evAlwaysDMA] using hacc.symm
  have hshift_io : dropWord w 1 ∈ ioFalseLang ↔
      infSet (fun k => w (k + 1)) ∈ ({({false} : Finset Bool), {false, true}} : Finset (Finset Bool)) := by
    have hinf_io : infSet (ioFalseDMA.run (dropWord w 1)) = infSet (fun k => w (k + 1)) := by
      rw [← infSet_shift (ioFalseDMA.run (dropWord w 1)) 1]
      congr 1
      funext k
      have h1 : 1 + k = k + 1 := by omega
      rw [h1]
      change w (1 + k) = w (k + 1)
      rw [h1]
    have hacc : dropWord w 1 ∈ ioFalseDMA.accepts ↔ dropWord w 1 ∈ ioFalseLang := by
      rw [ioFalseDMA_accepts]
    change infSet (ioFalseDMA.run (dropWord w 1)) ∈ ioFalseDMA.table ↔ _ at hacc
    rw [hinf_io] at hacc
    simpa [ioFalseDMA] using hacc.symm
  change infSet (neitherDMA.run w) ∈ neitherDMA.table ↔ _
  rw [hinf_shift]
  simp only [neitherDBWNorDCALang, Set.mem_ofPred_eq, hshift_ev, hshift_io]
  have hne : infSet (fun k => w (k + 1)) ≠ ∅ := (infSet_nonempty _).ne_empty
  generalize hS : infSet (fun k => w (k + 1)) = S at hne ⊢
  generalize hw0 : w 0 = b
  clear hS hw0 hrun_pos hinf_shift hshift_ev hshift_io w
  revert b S hne
  decide

/-- `neitherDBWNorDCALang` is NOT recognized by any `DBW`. -/
theorem neitherDBWNorDCALang_not_dbw : ¬ IsDBWRecognizable neitherDBWNorDCALang := by
  rintro ⟨Q, hF, hD, A, hA⟩
  apply evAlwaysLang_not_dbw
  let A' : DBW Bool Q := ⟨A.step A.start true, A.step, A.accept⟩
  refine ⟨Q, hF, hD, A', ?_⟩
  ext w
  let w' : OmegaWord Bool := omegaConcat [true] w
  have hw'0 : w' 0 = true := rfl
  have hw'drop : dropWord w' 1 = w := dropWord_omegaConcat [true] w
  have hrun : ∀ k, A'.run w k = A.run w' (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        change A.step (A'.run w k) (w k) = A.step (A.run w' (k + 1)) (w' (k + 1))
        rw [ih]
        have hsym : w' (k + 1) = w k := by
          have := congrFun hw'drop k
          simpa [dropWord, Nat.add_comm] using this
        rw [hsym]
  have hacc_iff : A'.Accepts w ↔ A.Accepts w' := by
    constructor
    · intro h N
      obtain ⟨k, hk, hka⟩ := h N
      exact ⟨k + 1, by omega, hrun k ▸ hka⟩
    · intro h N
      obtain ⟨k, hk, hka⟩ := h (N + 1)
      cases k with
      | zero => omega
      | succ k' => exact ⟨k', by omega, (hrun k').symm ▸ hka⟩
  have hmem : A.Accepts w' ↔ w' ∈ neitherDBWNorDCALang := by
    change w' ∈ A.accepts ↔ _
    rw [hA]
  change A'.Accepts w ↔ w ∈ evAlwaysLang
  rw [hacc_iff, hmem]
  simp [neitherDBWNorDCALang, hw'0, hw'drop]

/-- `neitherDBWNorDCALang` is NOT recognized by any `DCA`. -/
theorem neitherDBWNorDCALang_not_dca : ¬ IsDCARecognizable neitherDBWNorDCALang := by
  rintro ⟨Q, hF, hD, A, hA⟩
  apply ioFalseLang_not_dca
  let A' : DCA Bool Q := ⟨A.step A.start false, A.step, A.accept⟩
  refine ⟨Q, hF, hD, A', ?_⟩
  ext w
  let w' : OmegaWord Bool := omegaConcat [false] w
  have hw'0 : w' 0 = false := rfl
  have hw'drop : dropWord w' 1 = w := dropWord_omegaConcat [false] w
  have hrun : ∀ k, A'.run w k = A.run w' (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        change A.step (A'.run w k) (w k) = A.step (A.run w' (k + 1)) (w' (k + 1))
        rw [ih]
        have hsym : w' (k + 1) = w k := by
          have := congrFun hw'drop k
          simpa [dropWord, Nat.add_comm] using this
        rw [hsym]
  have hacc_iff : A'.Accepts w ↔ A.Accepts w' := by
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N + 1, fun k hk => ?_⟩
      cases k with
      | zero => omega
      | succ k' => exact (hrun k') ▸ hN k' (by omega)
    · rintro ⟨N, hN⟩
      exact ⟨N, fun k hk => (hrun k).symm ▸ hN (k + 1) (by omega)⟩
  have hmem : A.Accepts w' ↔ w' ∈ neitherDBWNorDCALang := by
    change w' ∈ A.accepts ↔ _
    rw [hA]
  change A'.Accepts w ↔ w ∈ ioFalseLang
  rw [hacc_iff, hmem]
  simp [neitherDBWNorDCALang, hw'0, hw'drop]

/-! ### Kernel-Verified Concrete Witnesses (`decide`) -/

/-- Concrete certificate: `evAlwaysDMA` is nonempty (`decideDMAEmpty = false`). -/
theorem witness_evAlwaysDMA_nonempty : decideDMAEmpty evAlwaysDMA = false := by decide

/-- Concrete certificate: `ioFalseDMA` is nonempty (`decideDMAEmpty = false`). -/
theorem witness_ioFalseDMA_nonempty : decideDMAEmpty ioFalseDMA = false := by decide

/-- Concrete certificate: `evAlwaysDMA` and `dmaCompl ioFalseDMA` are language-equivalent. -/
theorem witness_evAlways_equiv_compl_ioFalse :
    decideDMAEquiv evAlwaysDMA (dmaCompl ioFalseDMA) = true := by decide

/-- Concrete certificate: `evAlwaysDMA ∩ ioFalseDMA` is empty. -/
theorem witness_evAlways_inter_ioFalse_empty :
    decideDMAEmpty (dmaInter evAlwaysDMA ioFalseDMA) = true := by decide

/-- Concrete certificate: `evAlwaysDMA ∪ ioFalseDMA` is universal (complement is empty). -/
theorem witness_evAlways_union_ioFalse_univ :
    decideDMAEmpty (dmaCompl (dmaUnion evAlwaysDMA ioFalseDMA)) = true := by decide

/-- Concrete certificate: `dpaToDMA evAlwaysDPA` is equivalent to `evAlwaysDMA`. -/
theorem witness_evAlwaysDPA_equiv_DMA :
    decideDMAEquiv (dpaToDMA evAlwaysDPA) evAlwaysDMA = true := by decide

/-- Concrete certificate: `dpaToDMA ioFalseDPA` is equivalent to `ioFalseDMA`. -/
theorem witness_ioFalseDPA_equiv_DMA :
    decideDMAEquiv (dpaToDMA ioFalseDPA) ioFalseDMA = true := by decide

/-- Concrete certificate: `neitherDMA` is nonempty. -/
theorem witness_neitherDMA_nonempty : decideDMAEmpty neitherDMA = false := by decide

/-- **Flagship Theorem 3 (Strict `DBW`/`DCA` Separations & Concrete Witnesses):**
Packages all three strict inclusions (`DBW ⊊ DMA`, `DCA ⊊ DMA`, `DBW ∪ DCA ⊊ DMA`)
together with kernel-verified concrete witnesses over `Bool`. -/
theorem mcn66_dbw_dca_separation_and_witnesses :
    (IsDCARecognizable evAlwaysLang ∧ IsDMARecognizable evAlwaysLang ∧
      IsDPARecognizable evAlwaysLang ∧ ¬ IsDBWRecognizable evAlwaysLang) ∧
    (IsDBWRecognizable ioFalseLang ∧ IsDMARecognizable ioFalseLang ∧
      IsDPARecognizable ioFalseLang ∧ ¬ IsDCARecognizable ioFalseLang) ∧
    (IsDMARecognizable neitherDBWNorDCALang ∧
      ¬ IsDBWRecognizable neitherDBWNorDCALang ∧
      ¬ IsDCARecognizable neitherDBWNorDCALang) ∧
    (decideDMAEmpty evAlwaysDMA = false ∧
      decideDMAEquiv evAlwaysDMA (dmaCompl ioFalseDMA) = true ∧
      decideDMAEmpty (dmaInter evAlwaysDMA ioFalseDMA) = true) :=
  ⟨⟨⟨Bool, inferInstance, inferInstance, evAlwaysDCA, evAlwaysDCA_accepts⟩,
    ⟨Bool, inferInstance, inferInstance, evAlwaysDMA, evAlwaysDMA_accepts⟩,
    ⟨Bool, inferInstance, inferInstance, evAlwaysDPA, evAlwaysDPA_accepts⟩,
    evAlwaysLang_not_dbw⟩,
   ⟨⟨Bool, inferInstance, inferInstance, ioFalseDBW, ioFalseDBW_accepts⟩,
    ⟨Bool, inferInstance, inferInstance, ioFalseDMA, ioFalseDMA_accepts⟩,
    ⟨Bool, inferInstance, inferInstance, ioFalseDPA, ioFalseDPA_accepts⟩,
    ioFalseLang_not_dca⟩,
   ⟨⟨Option (Bool × Bool), inferInstance, inferInstance, neitherDMA, neitherDMA_accepts⟩,
    neitherDBWNorDCALang_not_dbw,
    neitherDBWNorDCALang_not_dca⟩,
   ⟨witness_evAlwaysDMA_nonempty, witness_evAlways_equiv_compl_ioFalse,
    witness_evAlways_inter_ioFalse_empty⟩⟩

end McN66OmegaAcceptanceHierarchyTheorem
end PNP
