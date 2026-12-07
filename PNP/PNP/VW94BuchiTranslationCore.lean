/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Basic
import PNP.VW94LTLAndTableauCore

/-!
# Vardi–Wolper (`1994`) Generalized Büchi Automata, Degeneralization, and `LTL → NBW` Translation

This module formalizes the automata-theoretic translation of Moshe Y. Vardi and Pierre Wolper,
*"Reasoning about infinite computations"* (*Information and Computation* 115(1):1–37, November
1994, `doi:10.1006/inco.1994.1092`).

## Main Definitions and Flagship Results

1. **Concrete Generalized and Standard Büchi Automata (`GBA`, `NBW`):**
   - Executable Boolean transition tables (`init`, `step`, `acc`) over arbitrary finite alphabets
     and state spaces, with standard `ω`-language semantics (`GBA.lang`, `NBW.lang`).
2. **Exact Degeneralization (`gbaToNBW`):**
   - Product counter construction over `GBADegenState Q k := Q × Fin (max k 1)`, advancing modulo
     `k` whenever the current acceptance family `acc i` is visited.
   - Exact state bound `gbaToNBW_card_le : Fintype.card (GBADegenState Q G.k) ≤ (G.k + 1) * |Q|`.
   - Exact language preservation `gbaToNBW_lang_eq : (gbaToNBW G).lang = G.lang`.
3. **Constructive Vardi–Wolper Tableau (`ltlToGBA`, `ltlToNBW`) and Flagship Theorem 1:**
   - States of `ltlToGBA φ` are `ElementarySet φ`; transitions enforce `ElemAtomMatch` and
     `ElemStep` (`X`-consistency and `U`-expansion); acceptance families
     `F_{ψ₁ U ψ₂} = { A | ψ₂ ∈ A ∨ (ψ₁ U ψ₂) ∉ A }` eliminate indefinitely postponed `Until`
     obligations.
   - Fundamental Tableau Truth Lemma (`ltlToGBA_run_truth`) and GBA equivalence
     (`ltlToGBA_lang_eq`).
   - **Flagship Theorem 1 (`vw94_ltl_to_nbw_equiv`, `vw94_ltl_to_nbw_card_le`,
     `vw94_flagship_ltl_to_nbw`):**
     `π ∈ (ltlToNBW φ).lang ↔ ltlSat π φ`, with explicit exponential state bound
     `Fintype.card (LTLNBWState φ) ≤ (φ.size + 1) * 2 ^ φ.size`.
-/

namespace PNP.VW94BuchiTranslationCore

open PNP.VW94LTLAndTableauCore

/-! ## Section 1: Generalized Büchi Automata (`GBA`) and Nondeterministic Büchi Automata (`NBW`) -/

/-- A Generalized Büchi Automaton (`GBA`) over alphabet `α` and state type `Q` with `k`
acceptance families. -/
structure GBA (α Q : Type) where
  init : Q → Bool
  step : Q → α → Q → Bool
  k : ℕ
  acc : Fin k → Q → Bool

/-- A valid infinite run of a `GBA` on an `ω`-word `π : ℕ → α`. -/
def GBA.IsRun {α Q : Type} (G : GBA α Q) (π : ℕ → α) (ρ : ℕ → Q) : Prop :=
  G.init (ρ 0) = true ∧ ∀ n : ℕ, G.step (ρ n) (π n) (ρ (n + 1)) = true

/-- An accepting infinite run of a `GBA`: every acceptance family is visited infinitely often. -/
def GBA.IsAcceptingRun {α Q : Type} (G : GBA α Q) (π : ℕ → α) (ρ : ℕ → Q) : Prop :=
  G.IsRun π ρ ∧ ∀ i : Fin G.k, ∀ N : ℕ, ∃ n ≥ N, G.acc i (ρ n) = true

/-- The `ω`-language recognized by a `GBA`. -/
def GBA.lang {α Q : Type} (G : GBA α Q) : Set (ℕ → α) :=
  { π | ∃ ρ : ℕ → Q, G.IsAcceptingRun π ρ }

/-- A standard Nondeterministic Büchi Automaton (`NBW`) over alphabet `α` and state type `Q`. -/
structure NBW (α Q : Type) where
  init : Q → Bool
  step : Q → α → Q → Bool
  acc : Q → Bool

/-- A valid infinite run of an `NBW` on an `ω`-word `π : ℕ → α`. -/
def NBW.IsRun {α Q : Type} (A : NBW α Q) (π : ℕ → α) (ρ : ℕ → Q) : Prop :=
  A.init (ρ 0) = true ∧ ∀ n : ℕ, A.step (ρ n) (π n) (ρ (n + 1)) = true

/-- An accepting infinite run of an `NBW`: the accepting set is visited infinitely often. -/
def NBW.IsAcceptingRun {α Q : Type} (A : NBW α Q) (π : ℕ → α) (ρ : ℕ → Q) : Prop :=
  A.IsRun π ρ ∧ ∀ N : ℕ, ∃ n ≥ N, A.acc (ρ n) = true

/-- The `ω`-language recognized by an `NBW`. -/
def NBW.lang {α Q : Type} (A : NBW α Q) : Set (ℕ → α) :=
  { π | ∃ ρ : ℕ → Q, A.IsAcceptingRun π ρ }

/-! ## Section 2: Exact Degeneralization (`gbaToNBW`) -/

/-- State space of the degeneralized `NBW` for a `GBA` with `k` acceptance families. -/
abbrev GBADegenState (Q : Type) (k : ℕ) := Q × Fin (max k 1)

/-- Cyclic counter increment modulo `max k 1`. -/
def nextCounter (k : ℕ) (i : Fin (max k 1)) : Fin (max k 1) :=
  ⟨(i.1 + 1) % max k 1, Nat.mod_lt _ (by omega)⟩

/-- Exact counter-based degeneralization `GBA → NBW`. -/
def gbaToNBW {α Q : Type} (G : GBA α Q) : NBW α (GBADegenState Q G.k) where
  init := fun s => G.init s.1 && decide (s.2.1 = 0)
  step := fun s a s' =>
    G.step s.1 a s'.1 &&
    if h : s.2.1 < G.k then
      decide (s'.2 = if G.acc ⟨s.2.1, h⟩ s.1 then nextCounter G.k s.2 else s.2)
    else
      decide (s'.2 = s.2)
  acc := fun s =>
    if h : 0 < G.k then
      decide (s.2.1 = 0) && G.acc ⟨0, h⟩ s.1
    else
      true

/-- Exact cardinality of the degeneralized state space. -/
theorem gbaToNBW_card_eq (Q : Type) [Fintype Q] (k : ℕ) :
    Fintype.card (GBADegenState Q k) = Fintype.card Q * max k 1 := by
  simp [GBADegenState]

/-- **Degeneralization Size Bound:** `|(gbaToNBW G).states| ≤ (k + 1) · |Q|`. -/
theorem gbaToNBW_card_le {α Q : Type} [Fintype Q] (G : GBA α Q) :
    Fintype.card (GBADegenState Q G.k) ≤ (G.k + 1) * Fintype.card Q := by
  rw [gbaToNBW_card_eq, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Deterministic counter trajectory tracking acceptance-family visits along a `GBA` run `ρ`. -/
def degenCounter {α Q : Type} (G : GBA α Q) (ρ : ℕ → Q) : ℕ → Fin (max G.k 1)
  | 0 => ⟨0, by omega⟩
  | n + 1 =>
    let c := degenCounter G ρ n
    if h : c.1 < G.k then
      if G.acc ⟨c.1, h⟩ (ρ n) then nextCounter G.k c else c
    else
      c

/-- Along any `GBA` run `ρ`, pairing with `degenCounter G ρ` produces a valid `gbaToNBW` run. -/
theorem gbaToNBW_isRun_of_isRun {α Q : Type} (G : GBA α Q) {π : ℕ → α} {ρ : ℕ → Q}
    (hrun : G.IsRun π ρ) :
    (gbaToNBW G).IsRun π (fun n => (ρ n, degenCounter G ρ n)) := by
  constructor
  · simp [gbaToNBW, degenCounter, hrun.1]
  · intro n
    simp only [gbaToNBW, degenCounter, Bool.and_eq_true]
    refine ⟨hrun.2 n, ?_⟩
    split_ifs <;> simp

/-- Along an accepting `GBA` run (with `0 < G.k`), the counter always eventually advances. -/
theorem degenCounter_advance {α Q : Type} (G : GBA α Q) {π : ℕ → α} {ρ : ℕ → Q}
    (hk : 0 < G.k) (hacc : G.IsAcceptingRun π ρ) (n : ℕ) :
    ∃ m ≥ n,
      degenCounter G ρ m = degenCounter G ρ n ∧
      G.acc ⟨(degenCounter G ρ n).1, by have := (degenCounter G ρ n).2; omega⟩ (ρ m) = true ∧
      degenCounter G ρ (m + 1) = nextCounter G.k (degenCounter G ρ n) := by
  classical
  let c := degenCounter G ρ n
  have hc : c.1 < G.k := by have := c.2; omega
  have hex : ∃ d : ℕ, G.acc ⟨c.1, hc⟩ (ρ (n + d)) = true := by
    obtain ⟨m, hm, hgm⟩ := hacc.2 ⟨c.1, hc⟩ n
    exact ⟨m - n, by rwa [Nat.add_sub_of_le hm]⟩
  let d := Nat.find hex
  have hd_spec : G.acc ⟨c.1, hc⟩ (ρ (n + d)) = true := Nat.find_spec hex
  have hconst : ∀ j ≤ d, degenCounter G ρ (n + j) = c := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hjlt : j < d := Nat.lt_of_succ_le hj
      have hjne : G.acc ⟨c.1, hc⟩ (ρ (n + j)) ≠ true := Nat.find_min hex hjlt
      have hjf : G.acc ⟨c.1, hc⟩ (ρ (n + j)) = false := Bool.eq_false_iff.mpr hjne
      have hprev : degenCounter G ρ (n + j) = c := ih (Nat.le_of_lt hjlt)
      change degenCounter G ρ ((n + j) + 1) = c
      simp only [degenCounter, hprev, hc, ↓reduceDIte, hjf, Bool.false_eq_true, ↓reduceIte]
  refine ⟨n + d, Nat.le_add_right n d, hconst d le_rfl, hd_spec, ?_⟩
  change degenCounter G ρ ((n + d) + 1) = nextCounter G.k c
  simp only [degenCounter, hconst d le_rfl, hc, ↓reduceDIte, hd_spec, ↓reduceIte]

/-- Along an accepting `GBA` run (with `0 < G.k`), the counter returns to `0` from any position. -/
theorem degenCounter_reach_zero {α Q : Type} (G : GBA α Q) {π : ℕ → α} {ρ : ℕ → Q}
    (hk : 0 < G.k) (hacc : G.IsAcceptingRun π ρ) :
    ∀ (r n : ℕ), (G.k - (degenCounter G ρ n).1) % G.k = r →
      ∃ m ≥ n, (degenCounter G ρ m).1 = 0 := by
  intro r
  induction r with
  | zero =>
    intro n hr
    have hlt : (degenCounter G ρ n).1 < G.k := by have := (degenCounter G ρ n).2; omega
    have hzero : (degenCounter G ρ n).1 = 0 := by
      by_cases h0 : (degenCounter G ρ n).1 = 0
      · exact h0
      · have hlt2 : G.k - (degenCounter G ρ n).1 < G.k := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hr
        omega
    exact ⟨n, le_rfl, hzero⟩
  | succ r ih =>
    intro n hr
    have hlt : (degenCounter G ρ n).1 < G.k := by have := (degenCounter G ρ n).2; omega
    obtain ⟨m₁, hm₁, _, _, hstep⟩ := degenCounter_advance G hk hacc n
    by_cases hwrap : (degenCounter G ρ n).1 + 1 = G.k
    · refine ⟨m₁ + 1, by omega, ?_⟩
      rw [hstep]
      simp [nextCounter, hwrap, max_eq_left (Nat.succ_le_of_lt hk)]
    · have hlt_succ : (degenCounter G ρ n).1 + 1 < G.k := by omega
      have hpos : (degenCounter G ρ n).1 ≠ 0 := by
        intro h0
        rw [h0, Nat.sub_zero, Nat.mod_self] at hr
        omega
      have hsub : G.k - (degenCounter G ρ n).1 = r + 1 := by
        have hlt2 : G.k - (degenCounter G ρ n).1 < G.k := by omega
        rwa [Nat.mod_eq_of_lt hlt2] at hr
      have hnextval : (degenCounter G ρ (m₁ + 1)).1 = (degenCounter G ρ n).1 + 1 := by
        rw [hstep]
        simp [nextCounter, max_eq_left (Nat.succ_le_of_lt hk), Nat.mod_eq_of_lt hlt_succ]
      have hr' : (G.k - (degenCounter G ρ (m₁ + 1)).1) % G.k = r := by
        rw [hnextval]
        have : G.k - ((degenCounter G ρ n).1 + 1) = r := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨m₂, hm₂, hz⟩ := ih (m₁ + 1) hr'
      exact ⟨m₂, by omega, hz⟩

/-- **Exact Degeneralization Language Preservation:** `(gbaToNBW G).lang = G.lang`. -/
theorem gbaToNBW_lang_eq {α Q : Type} (G : GBA α Q) : (gbaToNBW G).lang = G.lang := by
  ext π
  constructor
  · rintro ⟨σ, hrun, hinf⟩
    refine ⟨fun n => (σ n).1, ?_, ?_⟩
    · constructor
      · have h0 := hrun.1
        simp only [gbaToNBW, Bool.and_eq_true] at h0
        exact h0.1
      · intro n
        have hs := hrun.2 n
        simp only [gbaToNBW, Bool.and_eq_true] at hs
        exact hs.1
    · intro j N
      have hk : 0 < G.k := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.2
      have hmax : max G.k 1 = G.k := max_eq_left (Nat.succ_le_of_lt hk)
      obtain ⟨n₁, hn₁N, hacc₁⟩ := hinf N
      simp only [gbaToNBW, hk, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hacc₁
      by_cases hj0 : j.1 = 0
      · refine ⟨n₁, hn₁N, ?_⟩
        have hjeq : j = ⟨0, hk⟩ := Fin.ext hj0
        simpa [hjeq] using hacc₁.2
      · have hc1 : (σ (n₁ + 1)).2.1 = 1 := by
          have hs := hrun.2 n₁
          simp only [gbaToNBW, Bool.and_eq_true] at hs
          have hlt0 : (σ n₁).2.1 < G.k := by omega
          simp only [hlt0, ↓reduceDIte, decide_eq_true_eq] at hs
          have hacc0 : G.acc ⟨(σ n₁).2.1, hlt0⟩ (σ n₁).1 = true := by
            have heq : (⟨(σ n₁).2.1, hlt0⟩ : Fin G.k) = ⟨0, hk⟩ := Fin.ext hacc₁.1
            rw [heq]; exact hacc₁.2
          have hs2 := hs.2
          rw [hacc0] at hs2
          rw [hs2]
          simp [nextCounter, hacc₁.1, hmax, Nat.mod_eq_of_lt (by omega : 1 < G.k)]
        obtain ⟨n₂, hn₂, hacc₂⟩ := hinf (n₁ + 1)
        simp only [gbaToNBW, hk, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hacc₂
        classical
        have hex : ∃ d : ℕ, (σ (n₁ + 1 + d)).2.1 = 0 ∨ j.1 < (σ (n₁ + 1 + d)).2.1 :=
          ⟨n₂ - (n₁ + 1), Or.inl (by rw [Nat.add_sub_of_le hn₂]; exact hacc₂.1)⟩
        let d := Nat.find hex
        have hd_spec : (σ (n₁ + 1 + d)).2.1 = 0 ∨ j.1 < (σ (n₁ + 1 + d)).2.1 := Nat.find_spec hex
        have hd_pos : 0 < d := by
          by_contra hd0
          have hdeq : d = 0 := by omega
          rw [hdeq, Nat.add_zero, hc1] at hd_spec
          omega
        let m := n₁ + 1 + (d - 1)
        have hm_succ : m + 1 = n₁ + 1 + d := by omega
        have hm_not : ¬ ((σ m).2.1 = 0 ∨ j.1 < (σ m).2.1) :=
          Nat.find_min hex (by omega : d - 1 < d)
        have hstepm := hrun.2 m
        simp only [gbaToNBW, Bool.and_eq_true] at hstepm
        have hltm : (σ m).2.1 < G.k := by omega
        simp only [hltm, ↓reduceDIte, decide_eq_true_eq] at hstepm
        have hne : (σ (m + 1)).2 ≠ (σ m).2 := by
          intro heq
          rw [hm_succ] at heq
          have hv := congrArg Fin.val heq
          omega
        have haccm : G.acc ⟨(σ m).2.1, hltm⟩ (σ m).1 = true := by
          by_contra hnf
          have hf : G.acc ⟨(σ m).2.1, hltm⟩ (σ m).1 = false := Bool.eq_false_iff.mpr hnf
          have heq := hstepm.2
          rw [hf] at heq
          exact hne heq
        have hnextm : (σ (m + 1)).2 = nextCounter G.k (σ m).2 := by
          have heq := hstepm.2
          simpa [haccm] using heq
        have hmj : (σ m).2.1 = j.1 := by
          by_contra hnej
          have hlt1 : (σ m).2.1 + 1 < G.k := by omega
          have hval : (σ (m + 1)).2.1 = (σ m).2.1 + 1 := by
            rw [hnextm]
            simp [nextCounter, hmax, Nat.mod_eq_of_lt hlt1]
          rw [hm_succ] at hval
          omega
        refine ⟨m, by omega, ?_⟩
        have hjeq : j = ⟨(σ m).2.1, hltm⟩ := Fin.ext hmj.symm
        simpa [hjeq] using haccm
  · rintro ⟨ρ, hrun, hinf⟩
    refine ⟨fun n => (ρ n, degenCounter G ρ n), gbaToNBW_isRun_of_isRun G hrun, ?_⟩
    intro N
    by_cases hk : 0 < G.k
    · obtain ⟨m₁, hm₁, hz₁⟩ :=
        degenCounter_reach_zero G hk ⟨hrun, hinf⟩ ((G.k - (degenCounter G ρ N).1) % G.k) N rfl
      obtain ⟨m₂, hm₂, heq₂, hacc₂, _⟩ := degenCounter_advance G hk ⟨hrun, hinf⟩ m₁
      refine ⟨m₂, by omega, ?_⟩
      simp only [gbaToNBW, hk, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by rw [heq₂]; exact hz₁, ?_⟩
      have hfin : (⟨0, hk⟩ : Fin G.k) =
          ⟨(degenCounter G ρ m₁).1, by have := (degenCounter G ρ m₁).2; omega⟩ :=
        Fin.ext hz₁.symm
      rw [hfin]
      exact hacc₂
    · exact ⟨N, le_rfl, by simp [gbaToNBW, hk]⟩

/-! ## Section 3: Constructive Vardi–Wolper Tableau `ltlToGBA` and `ltlToNBW` -/

section LTLTranslation

variable {AP : Type} [DecidableEq AP]

/-- GBA acceptance predicate for a single `Until` obligation: either `ψ₂ ∈ A` or `ψ₁ U ψ₂ ∉ A`. -/
def untilAccPred (φ : LTL AP) (χ : LTL AP) (A : ElementarySet φ) : Bool :=
  match χ with
  | .untilU ψ₁ ψ₂ => decide (ψ₂ ∈ A.1 ∨ .untilU ψ₁ ψ₂ ∉ A.1)
  | _ => true

/-- Constructive Vardi–Wolper Generalized Büchi Automaton `ltlToGBA φ`. -/
def ltlToGBA (φ : LTL AP) : GBA (Finset AP) (ElementarySet φ) where
  init := fun A => decide (φ ∈ A.1)
  step := fun A σ B => elemAtomMatchBool φ A σ && elemStepBool φ A B
  k := (untilList φ).length
  acc := fun i A => untilAccPred φ ((untilList φ)[i.1]'i.2) A

/-- Any accepting run of `ltlToGBA φ` fulfills every `Until` subformula in `flClosure φ`
infinitely often. -/
theorem ltlToGBA_run_until_inf {φ : LTL AP} {π : Trace AP} {ρ : ℕ → ElementarySet φ}
    (hacc : (ltlToGBA φ).IsAcceptingRun π ρ) {ψ₁ ψ₂ : LTL AP}
    (hu : .untilU ψ₁ ψ₂ ∈ flClosure φ) (N : ℕ) :
    ∃ n ≥ N, ψ₂ ∈ (ρ n).1 ∨ .untilU ψ₁ ψ₂ ∉ (ρ n).1 := by
  have hsub : .untilU ψ₁ ψ₂ ∈ subformulas φ :=
    mem_subformulas_of_nonNeg_mem_flClosure hu (by intro χ hc; cases hc)
  have hmem : .untilU ψ₁ ψ₂ ∈ untilList φ := (mem_untilList_iff φ _).mpr ⟨hsub, rfl⟩
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨n, hn, ha⟩ := hacc.2 ⟨i, hi⟩ N
  simp only [ltlToGBA, hget, untilAccPred, decide_eq_true_eq] at ha
  exact ⟨n, hn, ha⟩

/-- **Fundamental Tableau Truth Lemma:** Along any accepting run `ρ` of `ltlToGBA φ` on `π`,
every formula `ψ ∈ flClosure φ` belongs to `ρ n` iff `suffix π n ⊨ ψ`. -/
theorem ltlToGBA_run_truth {φ : LTL AP} {π : Trace AP} {ρ : ℕ → ElementarySet φ}
    (hacc : (ltlToGBA φ).IsAcceptingRun π ρ) :
    ∀ ψ : LTL AP, ψ ∈ flClosure φ → ∀ n : ℕ, ψ ∈ (ρ n).1 ↔ ltlSat (suffix π n) ψ := by
  have hatom : ∀ n, ElemAtomMatch φ (ρ n) (π n) := fun n => by
    have hs := hacc.1.2 n
    simp only [ltlToGBA, Bool.and_eq_true] at hs
    exact (elemAtomMatchBool_iff φ (ρ n) (π n)).mp hs.1
  have hstep : ∀ n, ElemStep φ (ρ n) (ρ (n + 1)) := fun n => by
    have hs := hacc.1.2 n
    simp only [ltlToGBA, Bool.and_eq_true] at hs
    exact (elemStepBool_iff φ (ρ n) (ρ (n + 1))).mp hs.2
  intro ψ
  induction ψ with
  | tt =>
    intro hcl n
    simp [ltlSat, (ρ n).2.tt_mem hcl]
  | atom p =>
    intro hcl n
    rw [hatom n p hcl]
    simp [ltlSat, suffix]
  | neg χ ih =>
    intro hcl n
    have hχ : χ ∈ flClosure φ :=
      subformulas_subset_flClosure φ (mem_subformulas_of_neg_mem_flClosure hcl)
    rw [(ρ n).2.neg_iff χ hcl, ih hχ n]
    rfl
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hcl n
    have ⟨h₁, h₂⟩ := mem_subformulas_of_and_mem_flClosure hcl
    rw [(ρ n).2.and_iff ψ₁ ψ₂ hcl,
      ih₁ (subformulas_subset_flClosure φ h₁) n,
      ih₂ (subformulas_subset_flClosure φ h₂) n]
    rfl
  | next χ ih =>
    intro hcl n
    have hχ : χ ∈ flClosure φ :=
      subformulas_subset_flClosure φ (mem_subformulas_of_next_mem_flClosure hcl)
    rw [(hstep n).next_iff χ hcl, ih hχ (n + 1)]
    simp [ltlSat, suffix_suffix]
  | untilU ψ₁ ψ₂ ih₁ ih₂ =>
    intro hcl n
    have ⟨h₁, h₂⟩ := mem_subformulas_of_until_mem_flClosure hcl
    have hcl₁ : ψ₁ ∈ flClosure φ := subformulas_subset_flClosure φ h₁
    have hcl₂ : ψ₂ ∈ flClosure φ := subformulas_subset_flClosure φ h₂
    constructor
    · intro hU
      classical
      have hex : ∃ d : ℕ, ψ₂ ∈ (ρ (n + d)).1 ∨ .untilU ψ₁ ψ₂ ∉ (ρ (n + d)).1 := by
        obtain ⟨m, hm, hful⟩ := ltlToGBA_run_until_inf hacc hcl n
        exact ⟨m - n, by rwa [Nat.add_sub_of_le hm]⟩
      let d := Nat.find hex
      have hd_spec : ψ₂ ∈ (ρ (n + d)).1 ∨ .untilU ψ₁ ψ₂ ∉ (ρ (n + d)).1 := Nat.find_spec hex
      have hpersist : ∀ j ≤ d, .untilU ψ₁ ψ₂ ∈ (ρ (n + j)).1 := by
        intro j hj
        induction j with
        | zero => simpa using hU
        | succ j ihj =>
          have hjlt : j < d := Nat.lt_of_succ_le hj
          have hjnot : ¬ (ψ₂ ∈ (ρ (n + j)).1 ∨ .untilU ψ₁ ψ₂ ∉ (ρ (n + j)).1) :=
            Nat.find_min hex hjlt
          have hUj : .untilU ψ₁ ψ₂ ∈ (ρ (n + j)).1 := ihj (Nat.le_of_lt hjlt)
          have h2not : ψ₂ ∉ (ρ (n + j)).1 := fun h => hjnot (Or.inl h)
          rcases ((hstep (n + j)).until_iff ψ₁ ψ₂ hcl).mp hUj with h2 | ⟨_, hUnext⟩
          · exact absurd h2 h2not
          · simpa [Nat.add_assoc] using hUnext
      have hUd : .untilU ψ₁ ψ₂ ∈ (ρ (n + d)).1 := hpersist d le_rfl
      have h2d : ψ₂ ∈ (ρ (n + d)).1 := by
        rcases hd_spec with h2 | hnotU
        · exact h2
        · exact absurd hUd hnotU
      refine ⟨d, ?_, ?_⟩
      · simpa [suffix_suffix] using (ih₂ hcl₂ (n + d)).mp h2d
      · intro j hj
        have hjnot : ¬ (ψ₂ ∈ (ρ (n + j)).1 ∨ .untilU ψ₁ ψ₂ ∉ (ρ (n + j)).1) :=
          Nat.find_min hex hj
        have h2not : ψ₂ ∉ (ρ (n + j)).1 := fun h => hjnot (Or.inl h)
        have hUj : .untilU ψ₁ ψ₂ ∈ (ρ (n + j)).1 := hpersist j (Nat.le_of_lt hj)
        have h1j : ψ₁ ∈ (ρ (n + j)).1 :=
          (ρ (n + j)).2.until_left_of_not_right ψ₁ ψ₂ hcl hUj h2not
        simpa [suffix_suffix] using (ih₁ hcl₁ (n + j)).mp h1j
    · rintro ⟨k, hk, hj⟩
      induction k generalizing n with
      | zero =>
        have h2 : ψ₂ ∈ (ρ n).1 := (ih₂ hcl₂ n).mpr (by simpa using hk)
        exact (ρ n).2.until_of_right ψ₁ ψ₂ hcl h2
      | succ k ihk =>
        have h1 : ψ₁ ∈ (ρ n).1 :=
          (ih₁ hcl₁ n).mpr (by simpa using hj 0 (Nat.zero_lt_succ k))
        have hnextU : .untilU ψ₁ ψ₂ ∈ (ρ (n + 1)).1 := by
          apply ihk (n + 1)
          · simpa [suffix_suffix, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk
          · intro j hjlt
            have := hj (j + 1) (Nat.succ_lt_succ hjlt)
            simpa [suffix_suffix, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        exact ((hstep n).until_iff ψ₁ ψ₂ hcl).mpr (Or.inr ⟨h1, hnextU⟩)

/-- **Vardi–Wolper `LTL → GBA` Exact Language Equivalence:**
`π ∈ (ltlToGBA φ).lang ↔ ltlSat π φ`. -/
theorem ltlToGBA_lang_eq (φ : LTL AP) (π : Trace AP) :
    π ∈ (ltlToGBA φ).lang ↔ ltlSat π φ := by
  constructor
  · rintro ⟨ρ, hacc⟩
    have hinit : φ ∈ (ρ 0).1 := by
      have h0 := hacc.1.1
      simpa [ltlToGBA] using h0
    simpa [suffix_zero] using (ltlToGBA_run_truth hacc φ (self_mem_flClosure φ) 0).mp hinit
  · intro hsat
    refine ⟨traceElemSeq π φ, ⟨?_, ?_⟩, ?_⟩
    · simp only [ltlToGBA, decide_eq_true_eq, mem_traceElemSeq, suffix_zero]
      exact ⟨self_mem_flClosure φ, hsat⟩
    · intro n
      simp only [ltlToGBA, Bool.and_eq_true]
      exact ⟨(elemAtomMatchBool_iff φ _ _).mpr (traceElemSeq_atomMatch π φ n),
             (elemStepBool_iff φ _ _).mpr (traceElemSeq_step π φ n)⟩
    · intro i N
      have hmem : (untilList φ)[i.1]'i.2 ∈ untilList φ := List.getElem_mem i.2
      have hinfo := (mem_untilList_iff φ _).mp hmem
      cases hχ : (untilList φ)[i.1]'i.2 with
      | untilU ψ₁ ψ₂ =>
        have hcl : .untilU ψ₁ ψ₂ ∈ flClosure φ := by
          rw [← hχ]; exact subformulas_subset_flClosure φ hinfo.1
        obtain ⟨n, hn, hful⟩ := traceElemSeq_until_fulfilled π φ hcl N
        refine ⟨n, hn, ?_⟩
        change untilAccPred φ ((untilList φ)[i.1]'i.2) (traceElemSeq π φ n) = true
        rw [hχ]
        simpa [untilAccPred] using hful
      | tt => rw [hχ] at hinfo; simp [LTL.isUntil] at hinfo
      | atom _ => rw [hχ] at hinfo; simp [LTL.isUntil] at hinfo
      | neg _ => rw [hχ] at hinfo; simp [LTL.isUntil] at hinfo
      | and _ _ => rw [hχ] at hinfo; simp [LTL.isUntil] at hinfo
      | next _ => rw [hχ] at hinfo; simp [LTL.isUntil] at hinfo

/-- State type of the degeneralized Vardi–Wolper `NBW` for `φ`. -/
abbrev LTLNBWState (φ : LTL AP) := GBADegenState (ElementarySet φ) (untilList φ).length

/-- Constructive Vardi–Wolper Nondeterministic Büchi Automaton `ltlToNBW φ`. -/
def ltlToNBW (φ : LTL AP) : NBW (Finset AP) (LTLNBWState φ) :=
  gbaToNBW (ltlToGBA φ)

/-- **Flagship Theorem 1a (Vardi–Wolper `LTL → NBW` Language Equivalence):**
`π ∈ (ltlToNBW φ).lang ↔ ltlSat π φ`. -/
theorem vw94_ltl_to_nbw_equiv (φ : LTL AP) (π : Trace AP) :
    π ∈ (ltlToNBW φ).lang ↔ ltlSat π φ := by
  have heq : (ltlToNBW φ).lang = (ltlToGBA φ).lang := gbaToNBW_lang_eq (ltlToGBA φ)
  rw [heq]
  exact ltlToGBA_lang_eq φ π

/-- **Flagship Theorem 1b (Vardi–Wolper Exponential State Bound):**
`|(ltlToNBW φ).states| ≤ (size(φ) + 1) · 2^{size(φ)}`. -/
theorem vw94_ltl_to_nbw_card_le (φ : LTL AP) :
    Fintype.card (LTLNBWState φ) ≤ (φ.size + 1) * 2 ^ φ.size := by
  calc Fintype.card (LTLNBWState φ)
      ≤ ((untilList φ).length + 1) * Fintype.card (ElementarySet φ) :=
        gbaToNBW_card_le (ltlToGBA φ)
    _ ≤ (φ.size + 1) * 2 ^ φ.size :=
        Nat.mul_le_mul (Nat.add_le_add_right (untilList_length_le_size φ) 1)
          (elementarySet_card_le_pow_size φ)

/-- **Flagship Theorem 1 (Vardi–Wolper `1994` `LTL → NBW` Translation Theorem):**
Every `LTL` formula `φ` compiles constructively to an `NBW` `ltlToNBW φ` with exact language
equivalence and at most `(φ.size + 1) · 2 ^ φ.size` states. -/
theorem vw94_flagship_ltl_to_nbw (φ : LTL AP) :
    (∀ π : Trace AP, π ∈ (ltlToNBW φ).lang ↔ ltlSat π φ) ∧
    Fintype.card (LTLNBWState φ) ≤ (φ.size + 1) * 2 ^ φ.size :=
  ⟨vw94_ltl_to_nbw_equiv φ, vw94_ltl_to_nbw_card_le φ⟩

end LTLTranslation

end PNP.VW94BuchiTranslationCore
