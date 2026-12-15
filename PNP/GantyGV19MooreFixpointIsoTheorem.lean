/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import PNP.RS59FiniteAutomataCore
import PNP.GantyGV19CongruenceAutomataCore
import PNP.GantyGV19AtomicityDualityTheorem

/-!
# Moore's Algorithm & Fixpoint Partition Isomorphism (Ganty–Gutiérrez–Valero 2019)

Formalization of Section 5 and Appendix A of Pierre Ganty, Elena Gutiérrez, and Pedro Valero,
*"A Congruence-based Perspective on Automata Minimization Algorithms"* (*MFCS 2019*,
LIPIcs 138:77:1–77:14, `doi:10.4230/LIPIcs.MFCS.2019.77`, `arXiv:1906.06194v2`):

1. **Moore's Algorithm (`Definitions 23 & 24`):**
   - Formalizes the monotone partition-refinement operator `mooreRefinePartition` on DFA states,
     the top-seeded chain `mooreIterFromTop` (`Q_D^(0) = ⊤`, `Q_D^(1) = {F, Q \ F} \ {∅}`), the
     acceptance-seeded chain `mooreIter` (`mooreIter D n = mooreIterFromTop D (n + 1)`), and a
     computable `Finset (Finset Q)` version `mooreAlg` filtering empty blocks.
   - Proves finite-state stabilization within `Fintype.card Q` steps, yielding the greatest
     fixpoint partition `mooreStatePartition D` (`P_D`) and Moore's minimized DFA `mooreDFA D`
     (`M(D)`, **Definition 23**), preserving the accepted language.
2. **Co-atom & Greatest-Fixpoint Characterization of `~^r_L` (`Lemmas 25 & 26`):**
   - Proves **Lemma 25**: every Nerode block equals the exact intersection of co-atoms from
     `{L w⁻¹ | w ∈ Σ*}`, and `P_{~^r_L} = ⋀_{w ∈ Σ*} {L w⁻¹, (L w⁻¹)ᶜ} \ {∅}`.
   - Formalizes the language-level refinement operator `langRefineStep L` and proves **Lemma 26**
     with repaired `X^0/X^1` base indices: `X^0 = ⊤`, `X^1 = {L, Lᶜ} \ {∅}`,
     `X^{n+1} = langIter L n = ⋀_{|w| ≤ n} {L w⁻¹, (L w⁻¹)ᶜ} \ {∅}`, and
     `P_{~^r_L} = ν X. langRefineStep L X`.
3. **Fixpoint Partition Isomorphism & Minimality (`Theorem 27`, `Corollary 28`, `Theorem 29`):**
   - Proves **Theorem 27** under the **mandatory `ReachableDFA D` hypothesis**: `φ(S) = D.eval ⁻¹' S`
     (`dfaLeftLangSet D`) is a partition isomorphism between `mooreIter D n` and `langIter L n`
     for every `n`, and between the fixpoint `mooreStatePartition D` and `P_{~^r_L}`.
   - Proves **Corollary 28** (simultaneous finite stabilization under `ReachableDFA D`) and
     **Theorem 29** (`mooreDFA D ≅ minR (dfaLang D)` and `IsMinimalDFA (mooreDFA D)` under
     `ReachableDFA D`).
4. **Explicit Falsification Witnesses (`Reachability` & `Empty-Block` Hazards):**
   - Constructs `dUnreach` (3-state DFA over a 1-letter alphabet with unreachable state `1`),
     proving `¬ ReachableDFA dUnreach`, failure of `PartIso` on `dfaLeftLangSet dUnreach` due to
     empty preimage collision `φ({1}) = ∅ = φ({2})`, and `|mooreDFA dUnreach| = 3 ≠ 1 = |minR L|`.
   - Constructs `preEmptyDFA` (2-state reachable DFA with nontrivial accepting set `{0}` whose
     preimage under `()` is `∅`), demonstrating why filtering out empty blocks in `binaryPartition`
     and Moore refinement is necessary even for reachable DFAs with nontrivial acceptance.
-/

set_option autoImplicit false

namespace PNP.GantyGV19MooreFixpointIsoTheorem

open PNP.RS59FiniteAutomataCore
open PNP.GantyGV19CongruenceAutomataCore

/-! ## Section 1: Moore's Partition Refinement & Fixpoint (`Definitions 23 & 24`) -/

section MoorePartition

variable {Q α : Type}

/-- One step of Moore's DFA partition refinement (`Definition 24`, Equation 7), intersected with
the accepting/non-accepting binary split so the operator acts uniformly from `topPartition Q`:
blocks of `mooreRefinePartition D P` equate states having the same acceptance bit and mapping
under every symbol `a` into the same block of `P`. -/
noncomputable def mooreRefinePartition (D : RS59DFA Q α) (P : SetPartition Q) :
    SetPartition Q :=
  (SetPartition.partSInf {R | ∃ (a : α), ∃ S ∈ P.blocks,
    R = SetPartition.binaryPartition (dfaPreLetter D a S)}).partInf
    (SetPartition.binaryPartition {q | D.accept q = true})

/-- Equivalence relation of `mooreRefinePartition D P`: equal acceptance and `P`-equivalent
one-step successors under every alphabet symbol. -/
theorem mooreRefinePartition_rel (D : RS59DFA Q α) (P : SetPartition Q) (q₁ q₂ : Q) :
    (mooreRefinePartition D P).rel q₁ q₂ ↔
      (D.accept q₁ = D.accept q₂) ∧ ∀ a : α, P.rel (D.step q₁ a) (D.step q₂ a) := by
  unfold mooreRefinePartition
  simp only [SetPartition.partInf_rel, SetPartition.partSInf_rel,
    Set.mem_ofPred_eq, SetPartition.binaryPartition_rel, dfaPreLetter]
  constructor
  · rintro ⟨hstep, hacc⟩
    refine ⟨?_, fun a => ?_⟩
    · rw [Bool.eq_iff_iff]; exact hacc
    · have hmem := hstep (SetPartition.binaryPartition (dfaPreLetter D a (P.blockOf (D.step q₁ a))))
        ⟨a, P.blockOf (D.step q₁ a), P.blockOf_mem (D.step q₁ a), rfl⟩
      simp only [SetPartition.binaryPartition_rel, dfaPreLetter, Set.mem_ofPred_eq] at hmem
      have h2 : D.step q₂ a ∈ P.blockOf (D.step q₁ a) :=
        hmem.mp (P.self_mem_blockOf (D.step q₁ a))
      exact (SetPartition.mem_blockOf P _ _).mp h2
  · rintro ⟨hacc, hstep⟩
    refine ⟨?_, ?_⟩
    · rintro R ⟨a, S, hS, rfl⟩
      simp only [SetPartition.binaryPartition_rel, Set.mem_ofPred_eq]
      have hrel_mem : ∀ {x y : Q}, P.rel x y → x ∈ S → y ∈ S := fun hxy hx => by
        rw [SetPartition.eq_blockOf_of_mem hS hx, SetPartition.mem_blockOf]
        exact hxy
      exact ⟨hrel_mem (hstep a), hrel_mem (P.rel_equivalence.symm (hstep a))⟩
    · rw [hacc]

/-- Monotonicity of `mooreRefinePartition` with respect to partition refinement. -/
theorem mooreRefinePartition_mono (D : RS59DFA Q α) {P₁ P₂ : SetPartition Q}
    (h : SetPartition.Refines P₁ P₂) :
    SetPartition.Refines (mooreRefinePartition D P₁) (mooreRefinePartition D P₂) := by
  rw [SetPartition.refines_iff] at h ⊢
  intro q₁ q₂ hrel
  rw [mooreRefinePartition_rel] at hrel ⊢
  exact ⟨hrel.1, fun a => h _ _ (hrel.2 a)⟩

/-- Top-seeded Moore refinement sequence: `X^0 = ⊤`, `X^{n+1} = mooreRefinePartition D X^n`.
Here `X^1 = {F, Q \ F} \ {∅}` (`binaryPartition {q | D.accept q = true}`). -/
noncomputable def mooreIterFromTop (D : RS59DFA Q α) : ℕ → SetPartition Q
  | 0 => SetPartition.topPartition Q
  | n + 1 => mooreRefinePartition D (mooreIterFromTop D n)

/-- Acceptance-seeded Moore refinement sequence (`Definition 24`): `Q_D^(0)` splits accepting from
non-accepting states, and `Q_D^(n+1) = mooreRefinePartition D Q_D^(n)`. -/
noncomputable def mooreIter (D : RS59DFA Q α) : ℕ → SetPartition Q
  | 0 => SetPartition.binaryPartition {q | D.accept q = true}
  | n + 1 => mooreRefinePartition D (mooreIter D n)

/-- At `n = 1`, `mooreIterFromTop D 1` equals the filtered binary partition `{F, Q \ F} \ {∅}`. -/
@[simp] theorem mooreIterFromTop_one (D : RS59DFA Q α) :
    mooreIterFromTop D 1 = SetPartition.binaryPartition {q | D.accept q = true} := by
  apply SetPartition.refines_antisymm <;> rw [SetPartition.refines_iff] <;> intro q₁ q₂ h
  · rw [mooreIterFromTop, mooreRefinePartition_rel] at h
    rw [SetPartition.binaryPartition_rel, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Bool.eq_iff_iff]
    exact h.1
  · rw [SetPartition.binaryPartition_rel, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Bool.eq_iff_iff] at h
    rw [mooreIterFromTop, mooreRefinePartition_rel]
    refine ⟨h, fun a => ?_⟩
    change (SetPartition.topPartition Q).rel _ _
    simp [SetPartition.topPartition]

/-- Index alignment between the acceptance-seeded Moore chain and the top-seeded chain:
`mooreIter D n = mooreIterFromTop D (n + 1)` for all `n : ℕ`. -/
theorem mooreIter_eq_fromTop_succ (D : RS59DFA Q α) (n : ℕ) :
    mooreIter D n = mooreIterFromTop D (n + 1) := by
  induction n with
  | zero => exact (mooreIterFromTop_one D).symm
  | succ _ ih => exact congrArg (mooreRefinePartition D) ih

/-- Wait-free word-length characterization of `mooreIter D n`: two states are equivalent at step
`n` iff no word of length `≤ n` distinguishes them. -/
theorem mooreIter_rel_iff (D : RS59DFA Q α) (n : ℕ) (q₁ q₂ : Q) :
    (mooreIter D n).rel q₁ q₂ ↔
      ∀ w : List α, w.length ≤ n → D.accept (D.evalFrom q₁ w) = D.accept (D.evalFrom q₂ w) := by
  induction n generalizing q₁ q₂ with
  | zero =>
      simp only [mooreIter, SetPartition.binaryPartition_rel, Set.mem_ofPred_eq,
        Nat.le_zero, List.length_eq_zero_iff]
      rw [← Bool.eq_iff_iff]
      constructor
      · intro h w hw; subst hw; exact h
      · intro h; exact h [] rfl
  | succ n ih =>
      rw [mooreIter, mooreRefinePartition_rel]
      constructor
      · rintro ⟨h0, hstep⟩ w hw
        cases w with
        | nil => exact h0
        | cons a w' =>
            simp only [List.length_cons, Nat.add_le_add_iff_right] at hw
            exact (ih _ _).mp (hstep a) w' hw
      · intro h
        refine ⟨h [] (Nat.zero_le _), fun a => (ih _ _).mpr fun w hw => ?_⟩
        exact h (a :: w) (Nat.succ_le_succ hw)

/-- `mooreIterFromTop` is antitone (refining) along `ℕ`. -/
theorem mooreIterFromTop_refines_succ (D : RS59DFA Q α) (n : ℕ) :
    SetPartition.Refines (mooreIterFromTop D (n + 1)) (mooreIterFromTop D n) := by
  induction n with
  | zero => exact SetPartition.refines_top _
  | succ n ih => exact mooreRefinePartition_mono D ih

/-- `mooreIter` is antitone (refining) along `ℕ`. -/
theorem mooreIter_refines_succ (D : RS59DFA Q α) (n : ℕ) :
    SetPartition.Refines (mooreIter D (n + 1)) (mooreIter D n) := by
  rw [mooreIter_eq_fromTop_succ, mooreIter_eq_fromTop_succ]
  exact mooreIterFromTop_refines_succ D (n + 1)

/-- Monotonicity across arbitrary step indices `m ≤ n` for `mooreIter`. -/
theorem mooreIter_refines_of_le (D : RS59DFA Q α) {m n : ℕ} (h : m ≤ n) :
    SetPartition.Refines (mooreIter D n) (mooreIter D m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero =>
      rw [SetPartition.refines_iff]
      intro _ _ hrel
      exact hrel
  | succ k ih =>
      rw [← Nat.add_assoc, SetPartition.refines_iff]
      intro q₁ q₂ hrel
      exact (SetPartition.refines_iff _ _).mp ih q₁ q₂
        ((SetPartition.refines_iff _ _).mp (mooreIter_refines_succ D (m + k)) q₁ q₂ hrel)

/-- If two consecutive iterates of `mooreIterFromTop` coincide, all later iterates coincide. -/
theorem mooreIterFromTop_stabilizes_from (D : RS59DFA Q α) {n : ℕ}
    (h : mooreIterFromTop D (n + 1) = mooreIterFromTop D n) (k : ℕ) :
    mooreIterFromTop D (n + k) = mooreIterFromTop D n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change mooreRefinePartition D (mooreIterFromTop D (n + k)) = mooreIterFromTop D n
      rw [ih, ← mooreIterFromTop.eq_2, h]

-- Number of distinct equivalence classes of a partition on a finite type `Q`.
private noncomputable def classCount [Fintype Q] (P : SetPartition Q) : ℕ := by
  classical
  exact (Finset.univ.image (fun q : Q => Finset.univ.filter (fun q' : Q => P.rel q q'))).card

private theorem classCount_le_card [Fintype Q] (P : SetPartition Q) :
    classCount P ≤ Fintype.card Q := by
  classical
  unfold classCount
  exact Finset.card_image_le.trans (by simp)

private theorem classCount_pos [Fintype Q] [Nonempty Q] (P : SetPartition Q) :
    0 < classCount P := by
  classical
  unfold classCount
  rw [Finset.card_pos]
  obtain ⟨q⟩ := ‹Nonempty Q›
  exact ⟨Finset.univ.filter (fun q' : Q => P.rel q q'),
    Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩

private theorem classCount_lt_of_strict_refines [Fintype Q] {P₁ P₂ : SetPartition Q}
    (href : SetPartition.Refines P₁ P₂) (hne : P₁ ≠ P₂) :
    classCount P₂ < classCount P₁ := by
  classical
  let cls : SetPartition Q → Q → Finset Q :=
    fun P q => Finset.univ.filter (fun q' : Q => P.rel q q')
  have hcls_eq : ∀ P (q₁ q₂ : Q), cls P q₁ = cls P q₂ ↔ P.rel q₁ q₂ := by
    intro P q₁ q₂
    constructor
    · intro h
      have hmem : q₂ ∈ cls P q₁ := by
        rw [h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.rel_equivalence.refl q₂⟩
      exact (Finset.mem_filter.mp hmem).2
    · intro hrel
      ext r
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1r => P.rel_equivalence.trans (P.rel_equivalence.symm hrel) h1r,
        fun h2r => P.rel_equivalence.trans hrel h2r⟩
  let S₂ := Finset.univ.image (cls P₂)
  let S₁ := Finset.univ.image (cls P₁)
  have href_rel : ∀ a b, P₁.rel a b → P₂.rel a b := (SetPartition.refines_iff P₁ P₂).mp href
  have hnot : ¬ SetPartition.Refines P₂ P₁ := fun h21 => hne (SetPartition.refines_antisymm href h21)
  rw [SetPartition.refines_iff] at hnot
  push Not at hnot
  obtain ⟨x, y, hx₂y, hx₁y⟩ := hnot
  have hne_cls : cls P₁ x ≠ cls P₁ y := by
    intro h
    exact hx₁y ((hcls_eq P₁ x y).mp h)
  let rep : Finset Q → Q := fun C =>
    if h : ∃ q, cls P₂ q = C then Classical.choose h else x
  have hrep : ∀ C ∈ S₂, cls P₂ (rep C) = C := by
    intro C hC
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hC
    have hex : ∃ q', cls P₂ q' = cls P₂ q := ⟨q, rfl⟩
    dsimp only [rep]
    split_ifs
    exact Classical.choose_spec ‹_›
  let g : Finset Q → Finset Q := fun C => cls P₁ (rep C)
  have hg_mem : ∀ C ∈ S₂, g C ∈ S₁ := fun C _ =>
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hg_inj : Set.InjOn g S₂ := by
    intro C₁ hC₁ C₂ hC₂ hg
    rw [← hrep C₁ hC₁, ← hrep C₂ hC₂, hcls_eq]
    exact href_rel _ _ ((hcls_eq P₁ _ _).mp hg)
  have hextra : ∃ E ∈ S₁, E ∉ g '' S₂ := by
    by_cases hxr : P₁.rel x (rep (cls P₂ x))
    · refine ⟨cls P₁ y, Finset.mem_image_of_mem _ (Finset.mem_univ y), ?_⟩
      rintro ⟨C, hC, hCg⟩
      have hCx : C = cls P₂ x := by
        rw [← hrep C hC]
        rw [hcls_eq]
        have hrel := href_rel (rep C) y ((hcls_eq P₁ _ _).mp hCg)
        exact P₂.rel_equivalence.trans hrel (P₂.rel_equivalence.symm hx₂y)
      subst hCx
      have : cls P₁ x = cls P₁ y := ((hcls_eq P₁ x _).mpr hxr).trans hCg
      exact hne_cls this
    · refine ⟨cls P₁ x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
      rintro ⟨C, hC, hCg⟩
      have hCx : C = cls P₂ x := by
        rw [← hrep C hC, hcls_eq]
        exact href_rel (rep C) x ((hcls_eq P₁ _ _).mp hCg)
      subst hCx
      exact hxr ((hcls_eq P₁ _ _).mp hCg.symm)
  obtain ⟨E, hES₁, hEnimg⟩ := hextra
  have himg_ssub : S₂.image g ⊂ S₁ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro Z hZ
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hZ
      exact hg_mem C hC
    · intro heq
      rw [← heq] at hES₁
      obtain ⟨C, hC, hCg⟩ := Finset.mem_image.mp hES₁
      exact hEnimg ⟨C, hC, hCg⟩
  have hcard_img : (S₂.image g).card = S₂.card :=
    Finset.card_image_of_injOn (fun a ha b hb hab => hg_inj ha hb hab)
  change S₂.card < S₁.card
  rw [← hcard_img]
  exact Finset.card_lt_card himg_ssub

/-- Finite-state stabilization of `mooreIterFromTop`: within `Fintype.card Q` steps from `⊤`,
Moore's refinement sequence reaches a fixpoint. -/
theorem mooreIterFromTop_stabilizes [Fintype Q] (D : RS59DFA Q α) :
    mooreIterFromTop D (Fintype.card Q + 1) = mooreIterFromTop D (Fintype.card Q) := by
  by_contra hneq
  have hchain : ∀ k ≤ Fintype.card Q,
      mooreIterFromTop D (k + 1) ≠ mooreIterFromTop D k := by
    intro k hk heq
    have hs := mooreIterFromTop_stabilizes_from D heq (Fintype.card Q + 1 - k)
    have hs0 := mooreIterFromTop_stabilizes_from D heq (Fintype.card Q - k)
    have hadd1 : k + (Fintype.card Q + 1 - k) = Fintype.card Q + 1 := by omega
    have hadd0 : k + (Fintype.card Q - k) = Fintype.card Q := by omega
    rw [hadd1] at hs
    rw [hadd0] at hs0
    exact hneq (hs.trans hs0.symm)
  have hbound : ∀ k ≤ Fintype.card Q + 1, k ≤ classCount (mooreIterFromTop D k) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hlt := classCount_lt_of_strict_refines (mooreIterFromTop_refines_succ D k)
          (hchain k (by omega))
        have ihk := ih (by omega)
        omega
  have hcontra := hbound (Fintype.card Q + 1) le_rfl
  have hle := classCount_le_card (mooreIterFromTop D (Fintype.card Q + 1))
  omega

/-- Finite-state stabilization of `mooreIter`: `mooreIter D (Fintype.card Q)` is a fixpoint of
`mooreRefinePartition D`. -/
theorem mooreIter_stabilizes [Fintype Q] (D : RS59DFA Q α) :
    mooreRefinePartition D (mooreIter D (Fintype.card Q)) = mooreIter D (Fintype.card Q) := by
  rw [mooreIter_eq_fromTop_succ]
  have h1 : mooreIterFromTop D (Fintype.card Q + 2) = mooreIterFromTop D (Fintype.card Q + 1) := by
    have h := congrArg (mooreRefinePartition D) (mooreIterFromTop_stabilizes D)
    exact h
  exact h1

/-- All iterates `n ≥ Fintype.card Q` coincide with `mooreIter D (Fintype.card Q)`. -/
theorem mooreIter_eq_stabilized_of_le [Fintype Q] (D : RS59DFA Q α) {n : ℕ}
    (hn : Fintype.card Q ≤ n) :
    mooreIter D n = mooreIter D (Fintype.card Q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← Nat.add_assoc]
      change mooreRefinePartition D (mooreIter D (Fintype.card Q + k)) =
        mooreIter D (Fintype.card Q)
      rw [ih, mooreIter_stabilizes]

/-- The stabilized Moore state partition `P_D` (`Definition 24`) of a finite DFA `D`. -/
noncomputable def mooreStatePartition [Fintype Q] (D : RS59DFA Q α) : SetPartition Q :=
  mooreIter D (Fintype.card Q)

/-- `mooreStatePartition D` is a fixpoint of `mooreRefinePartition D`. -/
theorem mooreStatePartition_is_fixpoint [Fintype Q] (D : RS59DFA Q α) :
    mooreRefinePartition D (mooreStatePartition D) = mooreStatePartition D :=
  mooreIter_stabilizes D

/-- Explicit Nerode-style characterization of `mooreStatePartition D`: two states are equivalent
iff they have identical right languages `dfaRightLang D q₁ = dfaRightLang D q₂`. -/
theorem mooreStatePartition_rel_iff_rightLang [Fintype Q] (D : RS59DFA Q α) (q₁ q₂ : Q) :
    (mooreStatePartition D).rel q₁ q₂ ↔ dfaRightLang D q₁ = dfaRightLang D q₂ := by
  unfold mooreStatePartition
  constructor
  · intro h
    ext w
    simp only [dfaRightLang, Set.mem_ofPred_eq]
    by_cases hw : w.length ≤ Fintype.card Q
    · rw [(mooreIter_rel_iff D (Fintype.card Q) q₁ q₂).mp h w hw]
    · have hge := mooreIter_eq_stabilized_of_le D (by omega : Fintype.card Q ≤ w.length)
      have hrel : (mooreIter D w.length).rel q₁ q₂ := by rwa [hge]
      rw [(mooreIter_rel_iff D w.length q₁ q₂).mp hrel w le_rfl]
  · intro h
    rw [mooreIter_rel_iff]
    intro w _
    have hx : w ∈ dfaRightLang D q₁ ↔ w ∈ dfaRightLang D q₂ := by rw [h]
    rw [Bool.eq_iff_iff]
    simpa [dfaRightLang] using hx

/-- Greatest fixpoint (`partSSup` over all post-fixpoints) of `mooreRefinePartition D`. -/
noncomputable def mooreGfp (D : RS59DFA Q α) : SetPartition Q :=
  SetPartition.partSSup {P : SetPartition Q | SetPartition.Refines P (mooreRefinePartition D P)}

/-- `mooreGfp D` is itself a post-fixpoint, hence a fixpoint, and equals `mooreStatePartition D`. -/
theorem mooreStatePartition_eq_gfp [Fintype Q] (D : RS59DFA Q α) :
    mooreStatePartition D = mooreGfp D := by
  apply SetPartition.refines_antisymm
  · apply (SetPartition.partSSup_isLUB _).1
    change SetPartition.Refines (mooreStatePartition D)
      (mooreRefinePartition D (mooreStatePartition D))
    rw [mooreStatePartition_is_fixpoint]
    exact fun B hB => ⟨B, hB, fun _ h => h⟩
  · apply (SetPartition.partSSup_isLUB _).2
    intro P hP
    rw [SetPartition.refines_iff]
    intro q₁ q₂ hrel
    rw [mooreStatePartition, mooreIter_rel_iff]
    intro w hw
    clear hw
    induction w generalizing q₁ q₂ with
    | nil =>
        have hstep := (SetPartition.refines_iff _ _).mp hP q₁ q₂ hrel
        rw [mooreRefinePartition_rel] at hstep
        exact hstep.1
    | cons a w ih =>
        have hstep := (SetPartition.refines_iff _ _).mp hP q₁ q₂ hrel
        rw [mooreRefinePartition_rel] at hstep
        exact ih _ _ (hstep.2 a)

-- Every quotient by a partition on a finite type is finite.
noncomputable instance fintypeQuotientSetPartition [Fintype Q] (P : SetPartition Q) :
    Fintype (Quotient P.toSetoid) :=
  letI := Classical.decEq (Quotient P.toSetoid)
  Fintype.ofSurjective (Quotient.mk P.toSetoid) Quotient.exists_rep

/-- **Moore's Minimized DFA `M(D)` (`Definition 23`):** quotient of `D` by `mooreStatePartition D`. -/
noncomputable def mooreDFA [Fintype Q] (D : RS59DFA Q α) :
    RS59DFA (Quotient (mooreStatePartition D).toSetoid) α where
  start := Quotient.mk _ D.start
  step q a := Quotient.liftOn q (fun s => Quotient.mk _ (D.step s a)) (fun s₁ s₂ h => by
    apply Quotient.sound
    have hf : (mooreRefinePartition D (mooreStatePartition D)).rel s₁ s₂ := by
      rw [mooreStatePartition_is_fixpoint]; exact h
    exact (mooreRefinePartition_rel D _ _ _).mp hf |>.2 a)
  accept q := Quotient.liftOn q D.accept (fun s₁ s₂ h => by
    have hf : (mooreRefinePartition D (mooreStatePartition D)).rel s₁ s₂ := by
      rw [mooreStatePartition_is_fixpoint]; exact h
    exact (mooreRefinePartition_rel D _ _ _).mp hf |>.1)

/-- Transition evaluation on `mooreDFA D` commutes with the quotient projection. -/
@[simp] theorem mooreDFA_evalFrom [Fintype Q] (D : RS59DFA Q α) (q : Q) (w : List α) :
    (mooreDFA D).evalFrom (Quotient.mk _ q) w = Quotient.mk _ (D.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a)

/-- `mooreDFA D` accepts the exact same language as `D`. -/
theorem mooreDFA_accepts [Fintype Q] (D : RS59DFA Q α) (w : List α) :
    (mooreDFA D).accepts w ↔ D.accepts w := by
  unfold RS59DFA.accepts RS59DFA.eval
  change (mooreDFA D).accept ((mooreDFA D).evalFrom (Quotient.mk _ D.start) w) = true ↔
    D.accept (D.evalFrom D.start w) = true
  rw [mooreDFA_evalFrom]
  rfl

/-- Computable `Finset (Finset Q)` binary split filtering out `∅`, resolving the empty-block
hazard in Moore's algorithm. -/
def binaryFinset [Fintype Q] [DecidableEq Q] (S : Finset Q) : Finset (Finset Q) :=
  ({S, Finset.univ \ S} : Finset (Finset Q)).filter Finset.Nonempty

/-- Every block in `binaryFinset S` is nonempty. -/
theorem binaryFinset_nonempty [Fintype Q] [DecidableEq Q] (S B : Finset Q)
    (hB : B ∈ binaryFinset S) : B.Nonempty :=
  (Finset.mem_filter.mp hB).2

/-- Computable single-step Moore refinement on finite partitions represented as `Finset (Finset Q)`
over a finite alphabet `α`. -/
def mooreAlgStepFinset [Fintype Q] [DecidableEq Q] [Fintype α]
    (D : RS59DFA Q α) (P : Finset (Finset Q)) : Finset (Finset Q) :=
  (Finset.univ.image (fun q : Q =>
    Finset.univ.filter (fun q' : Q =>
      D.accept q = D.accept q' ∧
        ∀ a : α, ∃ S ∈ P, D.step q a ∈ S ∧ D.step q' a ∈ S)))

/-- Computable `n`-step Moore partition algorithm over `Finset (Finset Q)`. -/
def mooreAlgFinset [Fintype Q] [DecidableEq Q] [Fintype α]
    (D : RS59DFA Q α) : ℕ → Finset (Finset Q)
  | 0 => binaryFinset (Finset.univ.filter (fun q => D.accept q = true))
  | n + 1 => mooreAlgStepFinset D (mooreAlgFinset D n)

private theorem mooreAlgFinset_spec [Fintype Q] [DecidableEq Q] [Fintype α]
    (D : RS59DFA Q α) (n : ℕ) :
    (∀ q : Q, ∃ B ∈ mooreAlgFinset D n, q ∈ B) ∧
      (∀ B ∈ mooreAlgFinset D n, ∀ q₁ ∈ B, ∀ q₂ : Q, q₂ ∈ B ↔ (mooreIter D n).rel q₁ q₂) := by
  induction n with
  | zero =>
      let F := Finset.univ.filter (fun q : Q => D.accept q = true)
      have hF : ∀ q, q ∈ F ↔ D.accept q = true := fun q => by simp [F]
      constructor
      · intro q
        by_cases hq : D.accept q = true
        · refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ⟨q, (hF q).mpr hq⟩⟩,
            (hF q).mpr hq⟩
        · have hqc : q ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
            hq ((hF q).mp hm)⟩
          refine ⟨Finset.univ \ F, Finset.mem_filter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ⟨q, hqc⟩⟩, hqc⟩
      · intro B hB q₁ hq₁ q₂
        have hB' := (Finset.mem_filter.mp hB).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hB'
        simp only [mooreIter, SetPartition.binaryPartition_rel, Set.mem_ofPred_eq, ← Bool.eq_iff_iff]
        rcases hB' with rfl | rfl
        · rw [hF q₁, hF q₂] at *
          simp [hq₁]
        · have h1 : D.accept q₁ ≠ true := fun ht => (Finset.mem_sdiff.mp hq₁).2 ((hF q₁).mpr ht)
          have h1f : D.accept q₁ = false := Bool.eq_false_iff.mpr h1
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          rw [hF q₂, h1f]
          cases D.accept q₂ <;> simp
  | succ n ih =>
      obtain ⟨hcov, hrel⟩ := ih
      constructor
      · intro q
        let B := Finset.univ.filter (fun q' : Q => D.accept q = D.accept q' ∧
          ∀ a : α, ∃ S ∈ mooreAlgFinset D n, D.step q a ∈ S ∧ D.step q' a ∈ S)
        refine ⟨B, Finset.mem_image_of_mem _ (Finset.mem_univ q), Finset.mem_filter.mpr ?_⟩
        refine ⟨Finset.mem_univ _, rfl, fun a => ?_⟩
        obtain ⟨S, hS, hmem⟩ := hcov (D.step q a)
        exact ⟨S, hS, hmem, hmem⟩
      · intro B hB q₁ hq₁ q₂
        obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.mp hB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ ⊢
        rw [mooreIter, mooreRefinePartition_rel]
        have heq_step : ∀ r : Q, (∀ a : α, ∃ S ∈ mooreAlgFinset D n,
            D.step q₀ a ∈ S ∧ D.step r a ∈ S) ↔
            ∀ a : α, (mooreIter D n).rel (D.step q₀ a) (D.step r a) := by
          intro r
          constructor
          · intro h a
            obtain ⟨S, hS, h0, hr⟩ := h a
            exact (hrel S hS (D.step q₀ a) h0 (D.step r a)).mp hr
          · intro h a
            obtain ⟨S, hS, h0⟩ := hcov (D.step q₀ a)
            exact ⟨S, hS, h0, (hrel S hS (D.step q₀ a) h0 (D.step r a)).mpr (h a)⟩
        have hq₀₁ : D.accept q₀ = D.accept q₁ ∧
            ∀ a : α, (mooreIter D n).rel (D.step q₀ a) (D.step q₁ a) :=
          ⟨hq₁.1, (heq_step q₁).mp hq₁.2⟩
        constructor
        · intro hq₂
          refine ⟨hq₀₁.1.symm.trans hq₂.1, fun a => ?_⟩
          have h02 := (heq_step q₂).mp hq₂.2 a
          exact (mooreIter D n).rel_equivalence.trans
            ((mooreIter D n).rel_equivalence.symm (hq₀₁.2 a)) h02
        · rintro ⟨h12, hstep12⟩
          refine ⟨hq₀₁.1.trans h12, (heq_step q₂).mpr fun a => ?_⟩
          exact (mooreIter D n).rel_equivalence.trans (hq₀₁.2 a) (hstep12 a)

/-- Every block emitted by `mooreAlgFinset` is nonempty (filtering empty blocks cleanly). -/
theorem mooreAlgFinset_nonempty [Fintype Q] [DecidableEq Q] [Fintype α]
    (D : RS59DFA Q α) (n : ℕ) (B : Finset Q) (hB : B ∈ mooreAlgFinset D n) :
    B.Nonempty := by
  cases n with
  | zero => exact binaryFinset_nonempty _ _ hB
  | succ n =>
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hcov, _⟩ := mooreAlgFinset_spec D n
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, fun a => ?_⟩⟩
      obtain ⟨S, hS, hmem⟩ := hcov (D.step q a)
      exact ⟨S, hS, hmem, hmem⟩

/-- The `Finset (Finset Q)` partition computed by `mooreAlgFinset D n` matches the blocks of
`mooreIter D n`. -/
theorem mooreAlgFinset_mem_iff_blocks [Fintype Q] [DecidableEq Q] [Fintype α]
    (D : RS59DFA Q α) (n : ℕ) (B : Finset Q) :
    B ∈ mooreAlgFinset D n ↔ (B : Set Q) ∈ (mooreIter D n).blocks := by
  obtain ⟨hcov, hrel⟩ := mooreAlgFinset_spec D n
  constructor
  · intro hB
    obtain ⟨q, hq⟩ := mooreAlgFinset_nonempty D n B hB
    have hset : (B : Set Q) = (mooreIter D n).blockOf q := by
      ext q₂
      rw [SetPartition.mem_blockOf]
      exact hrel B hB q hq q₂
    rw [hset]
    exact (mooreIter D n).blockOf_mem q
  · intro hB
    obtain ⟨q, hq⟩ := (mooreIter D n).nonempty_mem (B : Set Q) hB
    obtain ⟨B', hB', hq'⟩ := hcov q
    have hB_eq : (B : Set Q) = (mooreIter D n).blockOf q :=
      SetPartition.eq_blockOf_of_mem hB hq
    have hB'_eq : (B' : Set Q) = (mooreIter D n).blockOf q := by
      ext q₂
      rw [SetPartition.mem_blockOf]
      exact hrel B' hB' q hq' q₂
    have heq : B = B' := Finset.coe_injective (hB_eq.trans hB'_eq.symm)
    subst heq
    exact hB'

end MoorePartition

/-! ## Section 2: Co-atoms & Greatest-Fixpoint Characterization of `~^r_L` (`Lemmas 25 & 26`) -/

section LanguageFixpoint

variable {α : Type}

/-- **Lemma 25(a) (Ganty–Gutiérrez–Valero 2019):** Every right-Nerode block `P_{~^r_L}(u)` equals
the intersection of all positive co-atoms `L w⁻¹` (`u ∈ L w⁻¹`) and negative co-atoms `(L w⁻¹)ᶜ`
(`u ∉ L w⁻¹`). -/
theorem lemma25_rightNerode_block_eq_coatom (L : Set (List α)) (u : List α) :
    (SetPartition.ofSetoid (rightNerodeSetoid L)).blockOf u =
      (⋂ w ∈ {w : List α | u ∈ rightQuot L w}, rightQuot L w) ∩
      (⋂ w ∈ {w : List α | u ∈ rightQuot L w}ᶜ, (rightQuot L w)ᶜ) := by
  ext v
  rw [SetPartition.blockOf_ofSetoid, Set.mem_ofPred_eq]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_ofPred_eq, mem_rightQuot]
  constructor
  · intro huv
    have hw : ∀ w, u ++ w ∈ L ↔ v ++ w ∈ L := fun w => by
      have hx : w ∈ leftQuot u L ↔ w ∈ leftQuot v L := by rw [huv]
      simpa [mem_leftQuot] using hx
    exact ⟨fun w h => (hw w).mp h, fun w h hv => h ((hw w).mpr hv)⟩
  · rintro ⟨hpos, hneg⟩
    ext w
    simp only [mem_leftQuot]
    by_cases hu : u ++ w ∈ L
    · exact iff_of_true hu (hpos w hu)
    · exact iff_of_false hu (fun hv => hneg w hu hv)

/-- **Lemma 25(b) (Ganty–Gutiérrez–Valero 2019):** `P_{~^r_L}` is the coarsest common refinement
`⋀_{w ∈ Σ*} {L w⁻¹, (L w⁻¹)ᶜ} \ {∅}`. -/
theorem lemma25_rightNerode_eq_partSInf (L : Set (List α)) :
    SetPartition.ofSetoid (rightNerodeSetoid L) =
      SetPartition.partSInf
        {P : SetPartition (List α) | ∃ w : List α, P = SetPartition.binaryPartition (rightQuot L w)} := by
  apply SetPartition.refines_antisymm <;> rw [SetPartition.refines_iff] <;> intro u v h
  · rw [SetPartition.partSInf_rel]
    rintro P ⟨w, rfl⟩
    rw [SetPartition.binaryPartition_rel, mem_rightQuot, mem_rightQuot]
    rw [SetPartition.ofSetoid_rel] at h
    have hx : w ∈ leftQuot u L ↔ w ∈ leftQuot v L := by rw [h]
    simpa [mem_leftQuot] using hx
  · rw [SetPartition.partSInf_rel] at h
    rw [SetPartition.ofSetoid_rel]
    change leftQuot u L = leftQuot v L
    ext w
    have hw := h (SetPartition.binaryPartition (rightQuot L w)) ⟨w, rfl⟩
    rw [SetPartition.binaryPartition_rel, mem_rightQuot, mem_rightQuot] at hw
    simpa [mem_leftQuot] using hw

/-- Language-level Moore partition-refinement operator (`Lemma 26`): intersects the binary split
`{L, Lᶜ} \ {∅}` with all binary splits of right quotients `B a⁻¹` for `a ∈ Σ, B ∈ P.blocks`. -/
noncomputable def langRefineStep (L : Set (List α)) (P : SetPartition (List α)) :
    SetPartition (List α) :=
  (SetPartition.partSInf {R | ∃ (a : α), ∃ B ∈ P.blocks,
    R = SetPartition.binaryPartition (rightQuot B [a])}).partInf
    (SetPartition.binaryPartition L)

/-- Equivalence relation of `langRefineStep L P`: identical membership in `L` and `P`-equivalent
one-symbol extensions `u ++ [a]`, `v ++ [a]` for all `a : α`. -/
theorem langRefineStep_rel (L : Set (List α)) (P : SetPartition (List α)) (u v : List α) :
    (langRefineStep L P).rel u v ↔
      (u ∈ L ↔ v ∈ L) ∧ ∀ a : α, P.rel (u ++ [a]) (v ++ [a]) := by
  unfold langRefineStep
  simp only [SetPartition.partInf_rel, SetPartition.partSInf_rel,
    Set.mem_ofPred_eq, SetPartition.binaryPartition_rel]
  constructor
  · rintro ⟨hstep, hL⟩
    refine ⟨hL, fun a => ?_⟩
    have hmem := hstep (SetPartition.binaryPartition (rightQuot (P.blockOf (u ++ [a])) [a]))
      ⟨a, P.blockOf (u ++ [a]), P.blockOf_mem (u ++ [a]), rfl⟩
    simp only [SetPartition.binaryPartition_rel, mem_rightQuot] at hmem
    have h2 : v ++ [a] ∈ P.blockOf (u ++ [a]) :=
      hmem.mp (P.self_mem_blockOf (u ++ [a]))
    exact (SetPartition.mem_blockOf P _ _).mp h2
  · rintro ⟨hL, hstep⟩
    refine ⟨?_, hL⟩
    rintro R ⟨a, B, hB, rfl⟩
    simp only [SetPartition.binaryPartition_rel, mem_rightQuot]
    have hrel_mem : ∀ {x y : List α}, P.rel x y → x ∈ B → y ∈ B := fun hxy hx => by
      rw [SetPartition.eq_blockOf_of_mem hB hx, SetPartition.mem_blockOf]
      exact hxy
    exact ⟨hrel_mem (hstep a), hrel_mem (P.rel_equivalence.symm (hstep a))⟩

/-- Monotonicity of `langRefineStep L` with respect to partition refinement. -/
theorem langRefineStep_mono (L : Set (List α)) {P₁ P₂ : SetPartition (List α)}
    (h : SetPartition.Refines P₁ P₂) :
    SetPartition.Refines (langRefineStep L P₁) (langRefineStep L P₂) := by
  rw [SetPartition.refines_iff] at h ⊢
  intro u v huv
  rw [langRefineStep_rel] at huv ⊢
  exact ⟨huv.1, fun a => h _ _ (huv.2 a)⟩

/-- Top-seeded language-refinement chain (`X^0 = ⊤`, `X^{n+1} = langRefineStep L X^n`),
repairing the `X^0 / X^1` base indices in Lemma 26. -/
noncomputable def langIterFromTop (L : Set (List α)) : ℕ → SetPartition (List α)
  | 0 => SetPartition.topPartition (List α)
  | n + 1 => langRefineStep L (langIterFromTop L n)

/-- Language-seeded refinement chain (`P_0 = {L, Lᶜ} \ {∅}`, `P_{n+1} = langRefineStep L P_n`). -/
noncomputable def langIter (L : Set (List α)) : ℕ → SetPartition (List α)
  | 0 => SetPartition.binaryPartition L
  | n + 1 => langRefineStep L (langIter L n)

/-- Repaired `X^1` base equation: `langIterFromTop L 1` equals `binaryPartition L`
(`{L, Lᶜ} \ {∅}`). -/
@[simp] theorem langIterFromTop_one (L : Set (List α)) :
    langIterFromTop L 1 = SetPartition.binaryPartition L := by
  apply SetPartition.refines_antisymm <;> rw [SetPartition.refines_iff] <;> intro u v h
  · rw [langIterFromTop, langRefineStep_rel] at h
    rw [SetPartition.binaryPartition_rel]
    exact h.1
  · rw [SetPartition.binaryPartition_rel] at h
    rw [langIterFromTop, langRefineStep_rel]
    refine ⟨h, fun a => ?_⟩
    change (SetPartition.topPartition (List α)).rel _ _
    simp [SetPartition.topPartition]

/-- Index alignment `langIter L n = langIterFromTop L (n + 1)`. -/
theorem langIter_eq_fromTop_succ (L : Set (List α)) (n : ℕ) :
    langIter L n = langIterFromTop L (n + 1) := by
  induction n with
  | zero => exact (langIterFromTop_one L).symm
  | succ _ ih => exact congrArg (langRefineStep L) ih

/-- Word-length characterization of `langIter L n`: `u` and `v` lie in the same block iff no
suffix `w` with `w.length ≤ n` separates `u ++ w ∈ L` from `v ++ w ∈ L`. -/
theorem langIter_rel_iff (L : Set (List α)) (n : ℕ) (u v : List α) :
    (langIter L n).rel u v ↔ ∀ w : List α, w.length ≤ n → (u ++ w ∈ L ↔ v ++ w ∈ L) := by
  induction n generalizing u v with
  | zero =>
      simp only [langIter, SetPartition.binaryPartition_rel, Nat.le_zero,
        List.length_eq_zero_iff]
      constructor
      · intro h w hw; subst hw; simpa using h
      · intro h; simpa using h [] rfl
  | succ n ih =>
      rw [langIter, langRefineStep_rel]
      constructor
      · rintro ⟨h0, hstep⟩ w hw
        cases w with
        | nil => simpa using h0
        | cons a w' =>
            simp only [List.length_cons, Nat.add_le_add_iff_right] at hw
            have h' := (ih _ _).mp (hstep a) w' hw
            simpa [List.append_assoc] using h'
      · intro h
        refine ⟨by simpa using h [] (Nat.zero_le _), fun a => (ih _ _).mpr fun w hw => ?_⟩
        have h' := h (a :: w) (Nat.succ_le_succ hw)
        simpa [List.append_assoc] using h'

/-- Co-atom infimum representation of `langIter L n`:
`langIter L n = ⋀_{|w| ≤ n} {L w⁻¹, (L w⁻¹)ᶜ} \ {∅}`. -/
theorem langIter_eq_partSInf_le (L : Set (List α)) (n : ℕ) :
    langIter L n = SetPartition.partSInf
      {P : SetPartition (List α) | ∃ w : List α,
        w.length ≤ n ∧ P = SetPartition.binaryPartition (rightQuot L w)} := by
  apply SetPartition.refines_antisymm <;> rw [SetPartition.refines_iff] <;> intro u v h
  · rw [SetPartition.partSInf_rel]
    rintro P ⟨w, hw, rfl⟩
    rw [SetPartition.binaryPartition_rel, mem_rightQuot, mem_rightQuot]
    exact (langIter_rel_iff L n u v).mp h w hw
  · rw [SetPartition.partSInf_rel] at h
    rw [langIter_rel_iff]
    intro w hw
    have hw' := h (SetPartition.binaryPartition (rightQuot L w)) ⟨w, hw, rfl⟩
    rw [SetPartition.binaryPartition_rel, mem_rightQuot, mem_rightQuot] at hw'
    exact hw'

/-- Equivalence between post-fixpoints of `langRefineStep L` and right congruences saturating
`L`. -/
theorem langPostFixpoint_iff (L : Set (List α)) (P : SetPartition (List α)) :
    SetPartition.Refines P (langRefineStep L P) ↔
      IsRightCongruence P.toSetoid ∧ P.Saturates L := by
  rw [SetPartition.refines_iff, SetPartition.saturates_iff]
  constructor
  · intro h
    refine ⟨fun u v huv a => ?_, fun u v huv hu => ?_⟩
    · exact ((langRefineStep_rel L P u v).mp (h u v huv)).2 a
    · exact ((langRefineStep_rel L P u v).mp (h u v huv)).1.mp hu
  · rintro ⟨hcong, hsat⟩ u v huv
    rw [langRefineStep_rel]
    exact ⟨⟨fun hu => hsat u v huv hu, fun hv => hsat v u (P.rel_equivalence.symm huv) hv⟩,
      fun a => hcong u v huv a⟩

/-- Greatest fixpoint of `langRefineStep L`. -/
noncomputable def langGfp (L : Set (List α)) : SetPartition (List α) :=
  SetPartition.partSSup
    {P : SetPartition (List α) | SetPartition.Refines P (langRefineStep L P)}

/-- **Lemma 26(a) (Ganty–Gutiérrez–Valero 2019):** `P_{~^r_L}` is the greatest fixpoint of
`langRefineStep L`. -/
theorem lemma26_rightNerode_eq_gfp (L : Set (List α)) :
    SetPartition.ofSetoid (rightNerodeSetoid L) = langGfp L := by
  apply SetPartition.refines_antisymm
  · apply (SetPartition.partSSup_isLUB _).1
    change SetPartition.Refines (SetPartition.ofSetoid (rightNerodeSetoid L))
      (langRefineStep L (SetPartition.ofSetoid (rightNerodeSetoid L)))
    rw [langPostFixpoint_iff, SetPartition.toSetoid_ofSetoid]
    exact ⟨rightNerode_isRightCongruence L, rightNerode_saturates L⟩
  · apply (SetPartition.partSSup_isLUB _).2
    intro P hP
    change SetPartition.Refines P (langRefineStep L P) at hP
    rw [langPostFixpoint_iff] at hP
    rw [lemma10_rightNerode_coarsest L]
    exact (SetPartition.partSSup_isLUB _).1 P ⟨P.toSetoid, hP.1, P.ofSetoid_toSetoid.symm, hP.2⟩

/-- **Lemma 26(b) (Ganty–Gutiérrez–Valero 2019):** `P_{~^r_L}` is a fixpoint of
`langRefineStep L`. -/
theorem lemma26_rightNerode_is_fixpoint (L : Set (List α)) :
    langRefineStep L (SetPartition.ofSetoid (rightNerodeSetoid L)) =
      SetPartition.ofSetoid (rightNerodeSetoid L) := by
  apply SetPartition.refines_antisymm
  · rw [SetPartition.refines_iff]
    intro u v huv
    simp only [langRefineStep_rel, SetPartition.ofSetoid_rel] at huv
    rw [SetPartition.ofSetoid_rel]
    change leftQuot u L = leftQuot v L
    ext w
    simp only [mem_leftQuot]
    cases w with
    | nil => simpa using huv.1
    | cons a w' =>
        have h' := huv.2 a
        have hx : w' ∈ leftQuot (u ++ [a]) L ↔ w' ∈ leftQuot (v ++ [a]) L := by rw [h']
        simpa [mem_leftQuot, List.append_assoc] using hx
  · exact (langPostFixpoint_iff L (SetPartition.ofSetoid (rightNerodeSetoid L))).mpr
      (by rw [SetPartition.toSetoid_ofSetoid]
          exact ⟨rightNerode_isRightCongruence L, rightNerode_saturates L⟩)

/-- **Lemma 26(c) (Ganty–Gutiérrez–Valero 2019):** `P_{~^r_L}` equals the countably infinite
refinement limit `⋀_{n : ℕ} langIter L n` (`⋂_{n} X^n`). -/
theorem lemma26_rightNerode_eq_sInf_iter (L : Set (List α)) :
    SetPartition.ofSetoid (rightNerodeSetoid L) =
      SetPartition.partSInf {P : SetPartition (List α) | ∃ n : ℕ, P = langIter L n} := by
  apply SetPartition.refines_antisymm <;> rw [SetPartition.refines_iff] <;> intro u v h
  · rw [SetPartition.partSInf_rel]
    rintro P ⟨n, rfl⟩
    rw [langIter_rel_iff]
    intro w _
    rw [SetPartition.ofSetoid_rel] at h
    have hx : w ∈ leftQuot u L ↔ w ∈ leftQuot v L := by rw [h]
    simpa [mem_leftQuot] using hx
  · rw [SetPartition.partSInf_rel] at h
    rw [SetPartition.ofSetoid_rel]
    change leftQuot u L = leftQuot v L
    ext w
    simp only [mem_leftQuot]
    have hw := h (langIter L w.length) ⟨w.length, rfl⟩
    exact (langIter_rel_iff L w.length u v).mp hw w le_rfl

end LanguageFixpoint

/-! ## Section 3: Fixpoint Isomorphism & Minimality (`Theorem 27`, `Corollary 28`, `Theorem 29`) -/

section FixpointIsoAndMinimality

variable {Q α : Type}

/-- Equations (9)–(10): left-language map `φ(S) = D.eval ⁻¹' S` (`dfaLeftLangSet D`)
commutes with complementation and indexed intersections. -/
theorem dfaLeftLangSet_compl (D : RS59DFA Q α) (S : Set Q) :
    dfaLeftLangSet D Sᶜ = (dfaLeftLangSet D S)ᶜ := rfl

/-- Equations (9)–(10): `dfaLeftLangSet D` distributes over arbitrary indexed intersections. -/
theorem dfaLeftLangSet_iInter {ι : Type*} (D : RS59DFA Q α) (f : ι → Set Q) :
    dfaLeftLangSet D (⋂ i, f i) = ⋂ i, dfaLeftLangSet D (f i) := by
  ext w
  simp [dfaLeftLangSet]

/-- Preimage–quotient commutation (`Theorem 27` key step): `φ(pre_a(S)) = φ(S) a⁻¹`. -/
theorem dfaLeftLangSet_preLetter (D : RS59DFA Q α) (a : α) (S : Set Q) :
    dfaLeftLangSet D (dfaPreLetter D a S) = rightQuot (dfaLeftLangSet D S) [a] := by
  ext w
  simp only [dfaLeftLangSet, dfaPreLetter, mem_rightQuot, Set.mem_ofPred_eq,
    RS59DFA.eval_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]

-- General partition-isomorphism lifting lemma: if `f : X → Y` is surjective and relates
-- `P₁.rel (f x₁) (f x₂) ↔ P₂.rel x₁ x₂`, then `S ↦ f ⁻¹' S` is a `PartIso P₁ P₂`.
private theorem partIso_preimage_of_surjective {X Y : Type*} (f : X → Y)
    (hf : Function.Surjective f) (P₁ : SetPartition Y) (P₂ : SetPartition X)
    (hrel : ∀ x₁ x₂ : X, P₁.rel (f x₁) (f x₂) ↔ P₂.rel x₁ x₂) :
    SetPartition.PartIso P₁ P₂ (fun S => f ⁻¹' S) where
  maps_to S hS := by
    obtain ⟨y, hy⟩ := P₁.nonempty_mem S hS
    obtain ⟨x, rfl⟩ := hf y
    have hpre : f ⁻¹' S = P₂.blockOf x := by
      ext x'
      simp only [Set.mem_preimage, SetPartition.mem_blockOf]
      rw [← hrel x x']
      have hS_eq : S = P₁.blockOf (f x) := SetPartition.eq_blockOf_of_mem hS hy
      rw [hS_eq, SetPartition.mem_blockOf]
    rw [hpre]
    exact P₂.blockOf_mem x
  inj_on S₁ hS₁ S₂ hS₂ heq := by
    obtain ⟨y₁, hy₁⟩ := P₁.nonempty_mem S₁ hS₁
    obtain ⟨x₁, rfl⟩ := hf y₁
    have hx₁ : x₁ ∈ f ⁻¹' S₁ := hy₁
    rw [heq] at hx₁
    exact ((SetPartition.eq_blockOf_of_mem hS₁ hy₁).trans
      (SetPartition.eq_blockOf_of_mem hS₂ hx₁).symm)
  surj_on B hB := by
    obtain ⟨x, hx⟩ := P₂.nonempty_mem B hB
    refine ⟨P₁.blockOf (f x), P₁.blockOf_mem (f x), ?_⟩
    have hB_eq : B = P₂.blockOf x := SetPartition.eq_blockOf_of_mem hB hx
    rw [hB_eq]
    ext x'
    simp only [Set.mem_preimage, SetPartition.mem_blockOf]
    exact hrel x x'

/-- Pullback equivalence between `mooreIter D n` on evaluated words and `langIter (dfaLang D) n`. -/
theorem mooreIter_eval_rel_iff (D : RS59DFA Q α) (n : ℕ) (w₁ w₂ : List α) :
    (mooreIter D n).rel (D.eval w₁) (D.eval w₂) ↔ (langIter (dfaLang D) n).rel w₁ w₂ := by
  rw [mooreIter_rel_iff, langIter_rel_iff]
  constructor
  · intro h x hx
    simp only [mem_dfaLang, RS59DFA.accepts, RS59DFA.eval_append, ← Bool.eq_iff_iff]
    exact h x hx
  · intro h x hx
    have h' := h x hx
    simp only [mem_dfaLang, RS59DFA.accepts, RS59DFA.eval_append, ← Bool.eq_iff_iff] at h'
    exact h'

/-- Pullback equivalence between `mooreIterFromTop D n` and `langIterFromTop (dfaLang D) n`. -/
theorem mooreIterFromTop_eval_rel_iff (D : RS59DFA Q α) (n : ℕ) (w₁ w₂ : List α) :
    (mooreIterFromTop D n).rel (D.eval w₁) (D.eval w₂) ↔
      (langIterFromTop (dfaLang D) n).rel w₁ w₂ := by
  cases n with
  | zero =>
      simp [mooreIterFromTop, langIterFromTop, SetPartition.topPartition]
  | succ n =>
      rw [← mooreIter_eq_fromTop_succ, ← langIter_eq_fromTop_succ]
      exact mooreIter_eval_rel_iff D n w₁ w₂

/-- Pullback equivalence between `mooreStatePartition D` and `rightNerodeSetoid (dfaLang D)`. -/
theorem mooreStatePartition_eval_rel_iff [Fintype Q] (D : RS59DFA Q α) (w₁ w₂ : List α) :
    (mooreStatePartition D).rel (D.eval w₁) (D.eval w₂) ↔
      (SetPartition.ofSetoid (rightNerodeSetoid (dfaLang D))).rel w₁ w₂ := by
  rw [mooreStatePartition_rel_iff_rightLang, SetPartition.ofSetoid_rel]
  change dfaRightLang D (D.eval w₁) = dfaRightLang D (D.eval w₂) ↔
    leftQuot w₁ (dfaLang D) = leftQuot w₂ (dfaLang D)
  have hL : ∀ w : List α, dfaRightLang D (D.eval w) = leftQuot w (dfaLang D) := by
    intro w; ext x
    simp [dfaRightLang, mem_leftQuot, mem_dfaLang, RS59DFA.accepts, RS59DFA.eval_append]
  rw [hL w₁, hL w₂]

/-- **Theorem 27 (Top-seeded form, Ganty–Gutiérrez–Valero 2019, `ReachableDFA D` guarded):**
When `D` is reachable, `dfaLeftLangSet D` is a partition isomorphism between
`mooreIterFromTop D n` and `langIterFromTop (dfaLang D) n` for every `n : ℕ`. -/
theorem theorem27_fromTop_iso (D : RS59DFA Q α) (hreach : ReachableDFA D) (n : ℕ) :
    SetPartition.PartIso (mooreIterFromTop D n) (langIterFromTop (dfaLang D) n)
      (dfaLeftLangSet D) :=
  partIso_preimage_of_surjective D.eval hreach (mooreIterFromTop D n)
    (langIterFromTop (dfaLang D) n) (mooreIterFromTop_eval_rel_iff D n)

/-- **Theorem 27 (Ganty–Gutiérrez–Valero 2019, `ReachableDFA D` guarded):**
When `D` is reachable, `φ(S) = D.eval ⁻¹' S` (`dfaLeftLangSet D`) restricts to a partition
isomorphism `mooreIter D n ≅ langIter (dfaLang D) n` for every step `n : ℕ`, as well as
between the fixpoint `mooreStatePartition D` and `P_{~^r_{L(D)}}`. -/
theorem theorem27_moore_fixpoint_iso [Fintype Q] (D : RS59DFA Q α) (hreach : ReachableDFA D) :
    (∀ n : ℕ, SetPartition.PartIso (mooreIter D n) (langIter (dfaLang D) n)
      (dfaLeftLangSet D)) ∧
      SetPartition.PartIso (mooreStatePartition D)
        (SetPartition.ofSetoid (rightNerodeSetoid (dfaLang D))) (dfaLeftLangSet D) :=
  ⟨fun n => partIso_preimage_of_surjective D.eval hreach (mooreIter D n)
    (langIter (dfaLang D) n) (mooreIter_eval_rel_iff D n),
   partIso_preimage_of_surjective D.eval hreach (mooreStatePartition D)
    (SetPartition.ofSetoid (rightNerodeSetoid (dfaLang D))) (mooreStatePartition_eval_rel_iff D)⟩

/-- **Corollary 28 (Ganty–Gutiérrez–Valero 2019, `ReachableDFA D` guarded):**
Under reachability, `mooreIter D` and `langIter (dfaLang D)` stabilize at the exact same step
`n`, reaching `P_{~^r_{L(D)}}` within `Fintype.card Q` steps, and `mooreStatePartition D`
saturates `{q | D.accept q = true}`. -/
theorem corollary28_stepwise_stabilization [Fintype Q] (D : RS59DFA Q α)
    (hreach : ReachableDFA D) :
    (∀ n : ℕ, mooreIter D (n + 1) = mooreIter D n ↔
      langIter (dfaLang D) (n + 1) = langIter (dfaLang D) n) ∧
      langIter (dfaLang D) (Fintype.card Q) =
        SetPartition.ofSetoid (rightNerodeSetoid (dfaLang D)) ∧
      (mooreStatePartition D).Saturates {q : Q | D.accept q = true} := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · constructor
    · intro h
      apply SetPartition.refines_antisymm
      · rw [SetPartition.refines_iff]
        intro u v huv
        rw [← mooreIter_eval_rel_iff, h, mooreIter_eval_rel_iff] at huv
        exact huv
      · rw [SetPartition.refines_iff]
        intro u v huv
        rw [← mooreIter_eval_rel_iff, h, mooreIter_eval_rel_iff]
        exact huv
    · intro h
      apply SetPartition.refines_antisymm
      · exact mooreIter_refines_succ D n
      · rw [SetPartition.refines_iff]
        intro q₁ q₂ hq
        obtain ⟨u, rfl⟩ := hreach q₁
        obtain ⟨v, rfl⟩ := hreach q₂
        rw [mooreIter_eval_rel_iff, h, ← mooreIter_eval_rel_iff]
        exact hq
  · apply SetPartition.refines_antisymm
    · rw [SetPartition.refines_iff]
      intro u v huv
      rw [← mooreIter_eval_rel_iff] at huv
      change (mooreStatePartition D).rel (D.eval u) (D.eval v) at huv
      exact (mooreStatePartition_eval_rel_iff D u v).mp huv
    · rw [SetPartition.refines_iff]
      intro u v huv
      rw [← mooreStatePartition_eval_rel_iff D] at huv
      exact (mooreIter_eval_rel_iff D (Fintype.card Q) u v).mp huv
  · rw [SetPartition.saturates_iff]
    intro q₁ q₂ hrel hq₁
    rw [← mooreStatePartition_is_fixpoint D, mooreRefinePartition_rel] at hrel
    simp only [Set.mem_ofPred_eq] at hq₁ ⊢
    exact hrel.1.symm.trans hq₁

/-- **Theorem 29(a) (Ganty–Gutiérrez–Valero 2019, `ReachableDFA D` guarded):**
When `D` is reachable, Moore's quotient automaton `mooreDFA D` is minimal (`IsMinimalDFA`). -/
theorem theorem29_mooreDFA_isMinimal [Fintype Q] (D : RS59DFA Q α) (hreach : ReachableDFA D) :
    IsMinimalDFA (mooreDFA D) := by
  refine ⟨fun c => ?_, fun c₁ c₂ h => ?_⟩
  · induction c using Quotient.ind with
    | _ q =>
      obtain ⟨w, rfl⟩ := hreach q
      exact ⟨w, mooreDFA_evalFrom D D.start w⟩
  · induction c₁ using Quotient.ind with
    | _ q₁ =>
      induction c₂ using Quotient.ind with
      | _ q₂ =>
        apply Quotient.sound
        change (mooreStatePartition D).rel q₁ q₂
        rw [mooreStatePartition_rel_iff_rightLang]
        ext w
        have hw : w ∈ dfaRightLang (mooreDFA D) (Quotient.mk _ q₁) ↔
            w ∈ dfaRightLang (mooreDFA D) (Quotient.mk _ q₂) := by rw [h]
        simp only [dfaRightLang, Set.mem_ofPred_eq] at hw ⊢
        rw [mooreDFA_evalFrom, mooreDFA_evalFrom] at hw
        exact hw

/-- **Theorem 29(b) (Ganty–Gutiérrez–Valero 2019, `ReachableDFA D` guarded):**
When `D` is reachable, Moore's minimized DFA `mooreDFA D` is isomorphic to `minR (dfaLang D)`. -/
noncomputable def theorem29_mooreDFA_iso_minR [Fintype Q] (D : RS59DFA Q α)
    (hreach : ReachableDFA D) :
    DFAIso (mooreDFA D) (minR (dfaLang D)) :=
  minimalDFA_iso_minR (mooreDFA D) (dfaLang D) (theorem29_mooreDFA_isMinimal D hreach)
    (by ext w; exact mooreDFA_accepts D w)

end FixpointIsoAndMinimality

/-! ## Section 4: Explicit Falsification Witnesses (Reachability & Empty-Block Hazards) -/

section RefutationWitnesses

/-- Unreachable 3-state DFA over `Unit`: state `0` is initial/accepting (`0 ↦ 0`), unreachable
state `1` is accepting (`1 ↦ 2`), and unreachable state `2` is rejecting (`2 ↦ 2`). Accepts
`Set.univ`, yet Moore's partition separates all three states `{0}, {1}, {2}`. -/
def dUnreach : RS59DFA (Fin 3) Unit where
  start := 0
  step q _ := if q = 0 then 0 else 2
  accept q := q != 2

/-- Every word evaluates to state `0` in `dUnreach`. -/
@[simp] theorem dUnreach_eval (w : List Unit) : dUnreach.eval w = 0 := by
  suffices ∀ (k : List Unit), dUnreach.evalFrom 0 k = 0 from this w
  intro k
  induction k with
  | nil => rfl
  | cons a k ih => exact ih

/-- `dUnreach` is NOT reachable: state `1` has no incoming path from `0`. -/
theorem dUnreach_not_reachable : ¬ ReachableDFA dUnreach := by
  intro h
  obtain ⟨w, hw⟩ := h 1
  rw [dUnreach_eval] at hw
  exact absurd hw (by decide)

/-- `dUnreach` recognizes the universal language `Set.univ`. -/
theorem dUnreach_lang_univ : dfaLang dUnreach = Set.univ := by
  ext w
  simp only [Set.mem_univ, iff_true]
  rw [mem_dfaLang, RS59DFA.accepts, dUnreach_eval]
  decide

/-- Step `1` of `mooreIter dUnreach` already separates every pair of distinct states (`0`, `1`, `2`). -/
theorem dUnreach_mooreIter_one_rel (q₁ q₂ : Fin 3) :
    (mooreIter dUnreach 1).rel q₁ q₂ ↔ q₁ = q₂ := by
  rw [mooreIter_rel_iff]
  constructor
  · intro h
    have h0 := h [] (by decide)
    have h1 := h [()] (by decide)
    revert h0 h1
    fin_cases q₁ <;> fin_cases q₂ <;> decide
  · rintro rfl _ _; rfl

/-- All three singletons `{0}`, `{1}`, `{2}` are blocks of `mooreIter dUnreach 1` and of the
fixpoint `mooreStatePartition dUnreach`. -/
theorem dUnreach_singleton_mem_blocks (q : Fin 3) :
    ({q} : Set (Fin 3)) ∈ (mooreIter dUnreach 1).blocks ∧
      ({q} : Set (Fin 3)) ∈ (mooreStatePartition dUnreach).blocks := by
  have h1 : ({q} : Set (Fin 3)) = (mooreIter dUnreach 1).blockOf q := by
    ext q'
    rw [Set.mem_singleton_iff, SetPartition.mem_blockOf, dUnreach_mooreIter_one_rel, eq_comm]
  have hfin : ({q} : Set (Fin 3)) = (mooreStatePartition dUnreach).blockOf q := by
    ext q'
    rw [Set.mem_singleton_iff, SetPartition.mem_blockOf]
    constructor
    · rintro rfl; exact (mooreStatePartition dUnreach).rel_equivalence.refl _
    · intro hrel
      have h1' : (mooreIter dUnreach 1).rel q q' :=
        (SetPartition.refines_iff _ _).mp
          (mooreIter_refines_of_le dUnreach (by decide : 1 ≤ Fintype.card (Fin 3)))
          q q' hrel
      exact ((dUnreach_mooreIter_one_rel q q').mp h1').symm
  exact ⟨h1 ▸ (mooreIter dUnreach 1).blockOf_mem q,
    hfin ▸ (mooreStatePartition dUnreach).blockOf_mem q⟩

/-- Refutation of unguarded `Theorem 27`: without `ReachableDFA D`, `dfaLeftLangSet dUnreach`
maps distinct singleton blocks `{1}` and `{2}` both to `∅`, breaking injectivity (and `maps_to`)
of `PartIso`. -/
theorem dUnreach_partIso_fails :
    ¬ SetPartition.PartIso (mooreIter dUnreach 1) (langIter (dfaLang dUnreach) 1)
      (dfaLeftLangSet dUnreach) ∧
      ¬ SetPartition.PartIso (mooreStatePartition dUnreach)
        (SetPartition.ofSetoid (rightNerodeSetoid (dfaLang dUnreach)))
        (dfaLeftLangSet dUnreach) := by
  have h12 : dfaLeftLangSet dUnreach ({1} : Set (Fin 3)) =
      dfaLeftLangSet dUnreach ({2} : Set (Fin 3)) := by
    ext w
    simp [dfaLeftLangSet, dUnreach_eval]
  have hne : ({1} : Set (Fin 3)) ≠ {2} := by
    intro h
    have hm : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := by rw [← h]; rfl
    exact absurd (Set.mem_singleton_iff.mp hm) (by decide)
  refine ⟨fun hp => hne (hp.inj_on {1} (dUnreach_singleton_mem_blocks 1).1
    {2} (dUnreach_singleton_mem_blocks 2).1 h12),
   fun hp => hne (hp.inj_on {1} (dUnreach_singleton_mem_blocks 1).2
    {2} (dUnreach_singleton_mem_blocks 2).2 h12)⟩

/-- Refutation of unguarded `Theorem 29`: `mooreDFA dUnreach` has 3 states while
`minR (dfaLang dUnreach)` has 1 state, so `mooreDFA dUnreach` is neither minimal nor isomorphic
to `minR (dfaLang dUnreach)`. -/
theorem dUnreach_mooreDFA_not_minimal_and_card_ne :
    Fintype.card (Quotient (mooreStatePartition dUnreach).toSetoid) = 3 ∧
      (∀ [Fintype (Quotient (rightNerodeSetoid (dfaLang dUnreach)))],
        Fintype.card (Quotient (rightNerodeSetoid (dfaLang dUnreach))) = 1) ∧
      ¬ IsMinimalDFA (mooreDFA dUnreach) ∧
      IsEmpty (DFAIso (mooreDFA dUnreach) (minR (dfaLang dUnreach))) := by
  have hcard1 : Fintype.card (Quotient (mooreStatePartition dUnreach).toSetoid) = 3 := by
    let e : Quotient (mooreStatePartition dUnreach).toSetoid ≃ Fin 3 :=
      { toFun := Quotient.lift id (fun q₁ q₂ h => by
          have h1' : (mooreIter dUnreach 1).rel q₁ q₂ :=
            (SetPartition.refines_iff _ _).mp
              (mooreIter_refines_of_le dUnreach (by decide : 1 ≤ Fintype.card (Fin 3)))
              q₁ q₂ h
          exact (dUnreach_mooreIter_one_rel q₁ q₂).mp h1')
        invFun := fun q => Quotient.mk _ q
        left_inv := fun c => by induction c using Quotient.ind with | _ q => rfl
        right_inv := fun q => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard2 : ∀ [inst : Fintype (Quotient (rightNerodeSetoid (dfaLang dUnreach)))],
      @Fintype.card _ inst = 1 := by
    intro inst
    let e : Quotient (rightNerodeSetoid (dfaLang dUnreach)) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => Quotient.mk _ []
        left_inv := fun c => by
          induction c using Quotient.ind with
          | _ u =>
            apply Quotient.sound
            change leftQuot [] (dfaLang dUnreach) = leftQuot u (dfaLang dUnreach)
            rw [dUnreach_lang_univ]
            ext x; simp [leftQuot]
        right_inv := fun i => Fin.ext (by omega) }
    rw [@Fintype.card_congr _ _ inst _ e, Fintype.card_fin]
  let _instNerode : Fintype (Quotient (rightNerodeSetoid (dfaLang dUnreach))) :=
    fintypeRightNerodeOfDFA dUnreach
  refine ⟨hcard1, hcard2, ?_, ?_⟩
  · intro hmin
    have hiso := minimalDFA_iso_minR (mooreDFA dUnreach) (dfaLang dUnreach) hmin
      (by ext w; exact mooreDFA_accepts dUnreach w)
    have hc := @Fintype.card_congr _ _ _ (fintypeRightNerodeOfDFA dUnreach) hiso.toEquiv
    have h2 := @hcard2 (fintypeRightNerodeOfDFA dUnreach)
    rw [hcard1, h2] at hc
    omega
  · refine ⟨fun hiso => ?_⟩
    have hc := @Fintype.card_congr _ _ _ (fintypeRightNerodeOfDFA dUnreach) hiso.toEquiv
    have h2 := @hcard2 (fintypeRightNerodeOfDFA dUnreach)
    rw [hcard1, h2] at hc
    omega

/-- Raw unfiltered binary split `{A, Aᶜ}` emits `∅` on `A = Set.univ` or `A = ∅`, whereas
`binaryPartition` omits `∅`. -/
theorem rawBinaryBlocks_univ_has_empty :
    ∅ ∈ SetPartition.rawBinaryBlocks (Set.univ : Set (Fin 1)) ∧
      ∅ ∉ (SetPartition.binaryPartition (Set.univ : Set (Fin 1))).blocks := by
  constructor
  · exact Or.inr Set.compl_univ.symm
  · intro h
    have hne := (SetPartition.binaryPartition (Set.univ : Set (Fin 1))).nonempty_mem ∅ h
    exact hne.ne_empty rfl

/-- Reachable 2-state DFA over `Unit` with nontrivial accepting set `{0}` whose preimage under
`()` is empty (`pre_(){0} = ∅`). Shows why empty-block filtering is needed even for reachable
DFAs with nontrivial acceptance. -/
def preEmptyDFA : RS59DFA (Fin 2) Unit where
  start := 0
  step _ _ := 1
  accept q := decide (q = 0)

/-- `preEmptyDFA` is reachable (`eval [] = 0`, `eval [()] = 1`). -/
theorem preEmptyDFA_reachable : ReachableDFA preEmptyDFA := by
  intro q
  fin_cases q
  · exact ⟨[], rfl⟩
  · exact ⟨[()], rfl⟩

/-- `preEmptyDFA` has a nontrivial accepting set `{0}` (`F ≠ ∅` and `F ≠ Set.univ`), yet its
preimage `dfaPreLetter preEmptyDFA () {0}` is `∅`, generating `∅` in `rawBinaryBlocks` while
`binaryPartition` omits `∅`. -/
theorem preEmptyDFA_preimage_empty_hazard :
    ({q : Fin 2 | preEmptyDFA.accept q = true}).Nonempty ∧
      ({q : Fin 2 | preEmptyDFA.accept q = true}ᶜ).Nonempty ∧
      dfaPreLetter preEmptyDFA () {q : Fin 2 | preEmptyDFA.accept q = true} = ∅ ∧
      ∅ ∈ SetPartition.rawBinaryBlocks
        (dfaPreLetter preEmptyDFA () {q : Fin 2 | preEmptyDFA.accept q = true}) ∧
      ∅ ∉ (SetPartition.binaryPartition
        (dfaPreLetter preEmptyDFA () {q : Fin 2 | preEmptyDFA.accept q = true})).blocks := by
  have hpre : dfaPreLetter preEmptyDFA () {q : Fin 2 | preEmptyDFA.accept q = true} = ∅ := by
    ext q
    simp [dfaPreLetter, preEmptyDFA]
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, hpre, ?_, ?_⟩
  · rw [hpre]; exact Or.inl rfl
  · intro h
    have hne := (SetPartition.binaryPartition _).nonempty_mem ∅ h
    exact hne.ne_empty rfl

end RefutationWitnesses

end PNP.GantyGV19MooreFixpointIsoTheorem
