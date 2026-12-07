/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AsymmetricProverDelayerCore
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Blown-Up Pigeonhole Formulas: Polynomial Size, `|F| ^ {Ω(k)}` Tree-Like Resolution Size

This module constructs the *blown-up pigeonhole* CNF `bphpCNF k m`: `k + 1` pigeons, `k` holes,
and `m` colours per hole, with variable `z(i, h, a)` meaning "pigeon `i` sits in hole `h` with
colour `a`". It has

- `k + 1` totality clauses (every pigeon picks some coloured hole), and
- for every pair of distinct pigeons `i ≠ i'`, every hole `h` and all colours `a, a'`, a conflict
  clause `¬z(i, h, a) ∨ ¬z(i', h, a')` (no two pigeons share a hole, in any colours).

Results:

1. `bphpCNF_length_le`: `|bphpCNF k m| ≤ (k + 1) + (k + 1) ^ 2 · k · m ^ 2`, polynomial in `k` and
   `m`.
2. `bphpCNF_unsat`: the formula is unsatisfiable (pigeonhole on holes).
3. `bphpCNF_treeRes_size_ge`: for every `K < k` and `m ≥ 1`, every tree-like resolution refutation
   has size `≥ ((k - K) · m) ^ K`. The proof is an asymmetric Prover–Delayer argument built on the
   published `NatMassDelayer` engine. The mass of a partial assignment `ρ` is
   `∏_{i unmatched} (M - r_ρ(i))` with `M = (k - K) · m`, where `r_ρ(i)` counts the
   coloured slots of currently free holes already set to `false` for pigeon `i`. The threshold is
   `M ^ (k + 1 - K)`.
4. `bphpCNF_treeRes_size_ge_half`: taking `K = ⌊k / 2⌋` gives size `≥ m ^ ⌊k / 2⌋`. For fixed `k`
   and growing `m` this is `|F| ^ {Ω(k)}`, i.e. super-polynomial in the formula size as `k` grows.

This is the `m ^ {Ω(k)}` amplification behaviour exploited by Alekhnovich and Razborov, realised
here by a polynomial-size formula family.

## Prior Art & Attribution

- Pavel Pudlák and Russell Impagliazzo (2000), *A lower bound for DLL algorithms for `k`-SAT*,
  for the Prover–Delayer method; the asymmetric mass engine is `PNP.AsymmetricProverDelayerCore`.
- Olaf Beyersdorff, Nicola Galesi and Massimo Lauria (2010/2013), *Parameterized complexity of DPLL
  search procedures*, for parameterized pigeonhole-style tree-like lower bounds of the form
  `n ^ {Ω(k)}`.
- Michael Alekhnovich and Alexander A. Razborov (2001/2008), *Resolution is not automatizable
  unless `W[P]` is tractable*.
- Complements `cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/SizeWidth.lean`)
  and `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/*`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AlekhnovichRazborovReductionCore

open Classical
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AsymmetricProverDelayerCore (NatMassDelayer natMassDelayer_treeRes_lower_bound)

/-! ## Section 1: The Blown-Up Pigeonhole Formula -/

/-- Number of variables of `bphpCNF k m`. -/
abbrev bN (k m : Nat) : Nat := (k + 1) * (k * m)

/-- Variable `z(i, h, a)`: pigeon `i` sits in hole `h` with colour `a`. -/
def bVar (k m : Nat) (i : Fin (k + 1)) (h : Fin k) (a : Fin m) : Fin (bN k m) :=
  finProdFinEquiv (i, finProdFinEquiv (h, a))

/-- `bVar` is injective. -/
theorem bVar_inj {k m : Nat} {i i' : Fin (k + 1)} {h h' : Fin k} {a a' : Fin m}
    (heq : bVar k m i h a = bVar k m i' h' a') : i = i' ∧ h = h' ∧ a = a' := by
  unfold bVar at heq
  have h1 := finProdFinEquiv.injective heq
  simp only [Prod.mk.injEq] at h1
  obtain ⟨hi, h2⟩ := h1
  have h3 := finProdFinEquiv.injective h2
  simp only [Prod.mk.injEq] at h3
  exact ⟨hi, h3.1, h3.2⟩

/-- Every variable of `bphpCNF k m` is some `bVar k m i h a`. -/
theorem bVar_surj {k m : Nat} (v : Fin (bN k m)) : ∃ i h a, bVar k m i h a = v := by
  refine ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm (finProdFinEquiv.symm v).2).1,
    (finProdFinEquiv.symm (finProdFinEquiv.symm v).2).2, ?_⟩
  simp only [bVar, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Variables of distinct pigeons are distinct. -/
theorem bVar_ne_of_pigeon_ne {k m : Nat} {i i' : Fin (k + 1)} (hne : i' ≠ i) (h h' : Fin k)
    (a a' : Fin m) : bVar k m i' h' a' ≠ bVar k m i h a :=
  fun heq => hne (bVar_inj heq).1

/-- Totality clause of pigeon `i`: it occupies some hole in some colour. -/
def bTot (k m : Nat) (i : Fin (k + 1)) : Clause (bN k m) :=
  (List.finRange k).flatMap (fun h => (List.finRange m).map (fun a => ⟨bVar k m i h a, true⟩))

/-- Conflict clause: pigeons `i` and `i'` do not both occupy hole `h` (colours `a`, `a'`). -/
def bConf (k m : Nat) (i i' : Fin (k + 1)) (h : Fin k) (a a' : Fin m) : Clause (bN k m) :=
  [⟨bVar k m i h a, false⟩, ⟨bVar k m i' h a', false⟩]

/-- All conflict clauses between pigeons `i` and `i'`. -/
def bConfsFor (k m : Nat) (i i' : Fin (k + 1)) : CNF (bN k m) :=
  (List.finRange k).flatMap fun h => (List.finRange m).flatMap fun a =>
    (List.finRange m).map fun a' => bConf k m i i' h a a'

/-- All conflict clauses between distinct pigeons. -/
def bConfs (k m : Nat) : CNF (bN k m) :=
  (List.finRange (k + 1)).flatMap fun i => (List.finRange (k + 1)).flatMap fun i' =>
    if i = i' then [] else bConfsFor k m i i'

/-- The blown-up pigeonhole formula with `k + 1` pigeons, `k` holes and `m` colours per hole. -/
def bphpCNF (k m : Nat) : CNF (bN k m) :=
  (List.finRange (k + 1)).map (bTot k m) ++ bConfs k m

/-- Every positive literal `z(i, h, a)` belongs to the totality clause of `i`. -/
theorem mem_bTot {k m : Nat} {i : Fin (k + 1)} (h : Fin k) (a : Fin m) :
    (⟨bVar k m i h a, true⟩ : Lit (bN k m)) ∈ bTot k m i :=
  List.mem_flatMap.mpr ⟨h, List.mem_finRange _, List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩⟩

/-- Every literal of the totality clause of `i` is some positive `z(i, h, a)`. -/
theorem eq_of_mem_bTot {k m : Nat} {i : Fin (k + 1)} {l : Lit (bN k m)} (hl : l ∈ bTot k m i) :
    ∃ h a, l = ⟨bVar k m i h a, true⟩ := by
  obtain ⟨h, _, hl'⟩ := List.mem_flatMap.mp hl
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl'
  exact ⟨h, a, rfl⟩

/-- Totality clauses belong to `bphpCNF k m`. -/
theorem bTot_mem (k m : Nat) (i : Fin (k + 1)) : bTot k m i ∈ bphpCNF k m :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)

/-- Conflict clauses of distinct pigeons belong to `bphpCNF k m`. -/
theorem bConf_mem {k m : Nat} {i i' : Fin (k + 1)} (hne : i ≠ i') (h : Fin k) (a a' : Fin m) :
    bConf k m i i' h a a' ∈ bphpCNF k m := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
    List.mem_flatMap.mpr ⟨i', List.mem_finRange _, ?_⟩⟩)
  simp only [hne, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨h, List.mem_finRange _, List.mem_flatMap.mpr ⟨a, List.mem_finRange _,
    List.mem_map.mpr ⟨a', List.mem_finRange _, rfl⟩⟩⟩

/-- Every clause of `bphpCNF k m` is a totality clause or a conflict clause of distinct pigeons. -/
theorem mem_bphpCNF {k m : Nat} {c : Clause (bN k m)} (hc : c ∈ bphpCNF k m) :
    (∃ i, c = bTot k m i) ∨ ∃ i i' h a a', i ≠ i' ∧ c = bConf k m i i' h a a' := by
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    exact Or.inl ⟨i, rfl⟩
  · obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h2
    obtain ⟨i', _, h4⟩ := List.mem_flatMap.mp h3
    by_cases hii : i = i'
    · simp [hii] at h4
    · simp only [hii, ↓reduceIte] at h4
      obtain ⟨h, _, h5⟩ := List.mem_flatMap.mp h4
      obtain ⟨a, _, h6⟩ := List.mem_flatMap.mp h5
      obtain ⟨a', _, h7⟩ := List.mem_map.mp h6
      exact Or.inr ⟨i, i', h, a, a', hii, h7.symm⟩

/-- Length bound for `flatMap` with uniformly bounded pieces. -/
theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hB x List.mem_cons_self
      have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- The conflict clauses of a fixed pair of pigeons number at most `k · m ^ 2`. -/
theorem bConfsFor_length_le (k m : Nat) (i i' : Fin (k + 1)) :
    (bConfsFor k m i i').length ≤ k * (m * m) := by
  simp [bConfsFor]

/-- **Polynomial size:** `|bphpCNF k m| ≤ (k + 1) + (k + 1) · ((k + 1) · (k · m ^ 2))`. -/
theorem bphpCNF_length_le (k m : Nat) :
    (bphpCNF k m).length ≤ (k + 1) + (k + 1) * ((k + 1) * (k * (m * m))) := by
  have hc : (bConfs k m).length ≤ (k + 1) * ((k + 1) * (k * (m * m))) := by
    have h := length_flatMap_le (List.finRange (k + 1)) (fun i => (List.finRange (k + 1)).flatMap
      fun i' => if i = i' then [] else bConfsFor k m i i') ((k + 1) * (k * (m * m))) (fun i _ => by
        have h' := length_flatMap_le (List.finRange (k + 1)) (fun i' =>
          if i = i' then [] else bConfsFor k m i i') (k * (m * m)) (fun i' _ => by
            by_cases hii : i = i'
            · simp [hii]
            · simp only [hii, ↓reduceIte]
              exact bConfsFor_length_le k m i i')
        simpa using h')
    simpa [bConfs] using h
  simp only [bphpCNF, List.length_append, List.length_map, List.length_finRange]
  omega

/-- **Unsatisfiability:** `k + 1` pigeons cannot occupy `k` holes injectively. -/
theorem bphpCNF_unsat (k m : Nat) : CNF.Unsatisfiable (bphpCNF k m) := by
  intro α
  cases hev : CNF.eval (bphpCNF k m) α with
  | false => rfl
  | true =>
      exfalso
      rw [CNF.eval_eq_true_iff] at hev
      have hsel : ∀ i : Fin (k + 1), ∃ p : Fin k × Fin m, α (bVar k m i p.1 p.2) = true := by
        intro i
        have hc := hev (bTot k m i) (bTot_mem k m i)
        rw [Clause.eval_eq_true_iff] at hc
        obtain ⟨l, hl, hle⟩ := hc
        obtain ⟨h, a, rfl⟩ := eq_of_mem_bTot hl
        exact ⟨(h, a), by simpa [Lit.eval] using hle⟩
      choose f hf using hsel
      obtain ⟨i, i', hne, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i => (f i).1) (by simp)
      have hc := hev (bConf k m i i' (f i).1 (f i).2 (f i').2) (bConf_mem hne _ _ _)
      rw [Clause.eval_eq_true_iff] at hc
      obtain ⟨l, hl, hle⟩ := hc
      simp only [bConf, List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl
      · simp [Lit.eval, hf i] at hle
      · have hi' := hf i'
        rw [heq] at hle
        simp [Lit.eval, hi'] at hle

/-! ## Section 2: Asymmetric Mass Delayer -/

/-- Hole `h` is occupied under `ρ`: some pigeon is set to `true` in it. -/
def Occ {k m : Nat} (ρ : PartialAssign (bN k m)) (h : Fin k) : Prop :=
  ∃ i a, ρ (bVar k m i h a) = some true

/-- Pigeon `i` is matched under `ρ`: one of its variables is set to `true`. -/
def Matched {k m : Nat} (ρ : PartialAssign (bN k m)) (i : Fin (k + 1)) : Prop :=
  ∃ h a, ρ (bVar k m i h a) = some true

/-- Coloured slots of currently free holes already set to `false` for pigeon `i`. -/
noncomputable def freeFalse {k m : Nat} (ρ : PartialAssign (bN k m)) (i : Fin (k + 1)) :
    Finset (Fin k × Fin m) :=
  Finset.univ.filter (fun p => ¬ Occ ρ p.1 ∧ ρ (bVar k m i p.1 p.2) = some false)

/-- Unmatched pigeons under `ρ`. -/
noncomputable def unmatched {k m : Nat} (ρ : PartialAssign (bN k m)) : Finset (Fin (k + 1)) :=
  Finset.univ.filter (fun i => ¬ Matched ρ i)

/-- Per-pigeon budget `M = (k - K) · m`. -/
abbrev bM (k m K : Nat) : Nat := (k - K) * m

/-- Delayer mass `∏_{i unmatched} (M - |freeFalse ρ i|)`. -/
noncomputable def bMass (k m K : Nat) (ρ : PartialAssign (bN k m)) : Nat :=
  ∏ i ∈ unmatched ρ, (bM k m K - (freeFalse ρ i).card)

/-- Delayer invariant: each pigeon has at most one `true` variable and each hole hosts at most one
pigeon. -/
def BInv {k m : Nat} (ρ : PartialAssign (bN k m)) : Prop :=
  (∀ i h a h' a', ρ (bVar k m i h a) = some true → ρ (bVar k m i h' a') = some true →
    h = h' ∧ a = a') ∧
  (∀ i i' h a a', ρ (bVar k m i h a) = some true → ρ (bVar k m i' h a') = some true → i = i')

/-- Occupied holes are at most as many as matched pigeons. -/
theorem card_occ_le {k m : Nat} {ρ : PartialAssign (bN k m)} (hinv : BInv ρ) :
    (Finset.univ.filter (fun h : Fin k => Occ ρ h)).card ≤
      (Finset.univ.filter (fun i : Fin (k + 1) => Matched ρ i)).card := by
  have hex : ∀ h : Fin k, ∃ i : Fin (k + 1), Occ ρ h → ∃ a, ρ (bVar k m i h a) = some true := by
    intro h
    by_cases hh : Occ ρ h
    · obtain ⟨i, a, ha⟩ := hh
      exact ⟨i, fun _ => ⟨a, ha⟩⟩
    · exact ⟨0, fun hh' => absurd hh' hh⟩
  choose f hf using hex
  apply Finset.card_le_card_of_injOn f
  · intro h hh
    have hh' := (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2
    obtain ⟨a, ha⟩ := hf h hh'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, a, ha⟩)
  · intro h₁ hh₁ h₂ hh₂ heq
    obtain ⟨a₁, ha₁⟩ := hf h₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hh₁)).2
    obtain ⟨a₂, ha₂⟩ := hf h₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hh₂)).2
    rw [heq] at ha₁
    exact (hinv.1 _ _ _ _ _ ha₁ ha₂).1

/-- The coloured slots of free holes number `(k - #occupied) · m`. -/
theorem card_freePairs {k m : Nat} (ρ : PartialAssign (bN k m)) :
    (Finset.univ.filter (fun p : Fin k × Fin m => ¬ Occ ρ p.1)).card =
      (k - (Finset.univ.filter (fun h : Fin k => Occ ρ h)).card) * m := by
  have h1 : (Finset.univ.filter (fun p : Fin k × Fin m => ¬ Occ ρ p.1)) =
      (Finset.univ.filter (fun h : Fin k => ¬ Occ ρ h)) ×ˢ (Finset.univ : Finset (Fin m)) := by
    ext p
    simp
  rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun h => Occ ρ h)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  congr 1
  omega

/-- The mass is at most `M ^ #unmatched`. -/
theorem bMass_le_pow (k m K : Nat) (ρ : PartialAssign (bN k m)) :
    bMass k m K ρ ≤ bM k m K ^ (unmatched ρ).card :=
  Finset.prod_le_pow_card _ _ _ (fun _ _ => Nat.sub_le _ _)

/-- Above the threshold `M ^ (k + 1 - K)`, fewer than `K` pigeons are matched. -/
theorem matched_lt {k m K : Nat} (hK : K < k) (hm : 1 ≤ m) {ρ : PartialAssign (bN k m)}
    (hgt : bM k m K ^ (k + 1 - K) < bMass k m K ρ) :
    (Finset.univ.filter (fun i : Fin (k + 1) => Matched ρ i)).card < K := by
  by_contra hge
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (k + 1)))) (fun i => Matched ρ i)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hunm : (unmatched ρ).card ≤ k + 1 - K := by
    simp only [unmatched]
    omega
  have hM : 1 ≤ bM k m K := by
    have : 1 ≤ k - K := by omega
    exact Nat.le_trans (by omega) (Nat.mul_le_mul this hm)
  have hpow := Nat.pow_le_pow_right hM hunm
  have := Nat.le_trans (bMass_le_pow k m K ρ) hpow
  omega

/-- Above the threshold no clause of `bphpCNF k m` is falsified. -/
theorem bphp_no_falsified {k m K : Nat} (hK : K < k) (hm : 1 ≤ m) (ρ : PartialAssign (bN k m))
    (hinv : BInv ρ) (hgt : bM k m K ^ (k + 1 - K) < bMass k m K ρ) :
    (bphpCNF k m).hasFalsifiedClause ρ = false := by
  have hmlt := matched_lt hK hm hgt
  cases hhas : (bphpCNF k m).hasFalsifiedClause ρ with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc, hfal⟩ := List.any_eq_true.mp hhas
      rcases mem_bphpCNF hc with ⟨i, rfl⟩ | ⟨i, i', h, a, a', hne, rfl⟩
      · have hall : ∀ h a, ρ (bVar k m i h a) = some false := fun h a => by
          have := (Clause.falsifiedBy_iff ρ _).mp hfal ⟨bVar k m i h a, true⟩ (mem_bTot h a)
          simpa using this
        have hunm : i ∈ unmatched ρ := by
          simp only [unmatched, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨h, a, ha⟩
          rw [hall h a] at ha
          cases ha
        have hfree : freeFalse ρ i = Finset.univ.filter (fun p : Fin k × Fin m => ¬ Occ ρ p.1) := by
          ext p
          simp [freeFalse, hall]
        have hocc := card_occ_le hinv
        have hcard := card_freePairs ρ
        have hr : bM k m K ≤ (freeFalse ρ i).card := by
          rw [hfree, hcard]
          exact Nat.mul_le_mul_right m (by omega)
        have hzero : bMass k m K ρ = 0 := Finset.prod_eq_zero hunm (by omega)
        omega
      · have hcl := (Clause.falsifiedBy_iff ρ _).mp hfal
        have h1 := hcl ⟨bVar k m i h a, false⟩ (by simp [bConf])
        have h2 := hcl ⟨bVar k m i' h a', false⟩ (by simp [bConf])
        simp only [Bool.not_false] at h1 h2
        exact hne (hinv.2 _ _ _ _ _ h1 h2)

/-- Setting an unassigned variable to `false` does not change which variables are `true`. -/
theorem assignSet_false_true_iff {n : Nat} {ρ : PartialAssign n} {v : Fin n} (hv : ρ v = none)
    (u : Fin n) : assignSet ρ v false u = some true ↔ ρ u = some true := by
  by_cases huv : u = v
  · subst huv
    simp [hv]
  · rw [assignSet_ne ρ huv]

/-- Setting an unassigned variable to `true` adds exactly that variable to the `true` set. -/
theorem assignSet_true_true_iff {n : Nat} {ρ : PartialAssign n} {v : Fin n} (u : Fin n) :
    assignSet ρ v true u = some true ↔ u = v ∨ ρ u = some true := by
  by_cases huv : u = v
  · subst huv
    simp
  · rw [assignSet_ne ρ huv]
    simp [huv]

/-- The empty assignment satisfies the invariant. -/
theorem bInv_empty (k m : Nat) : BInv (emptyAssign (bN k m)) :=
  ⟨fun _ _ _ _ _ h _ => by simp [emptyAssign] at h, fun _ _ _ _ _ h _ => by simp [emptyAssign] at h⟩

/-- The initial mass is `M ^ (k + 1)`. -/
theorem bMass_empty (k m K : Nat) : bMass k m K (emptyAssign (bN k m)) = bM k m K ^ (k + 1) := by
  have hu : unmatched (emptyAssign (bN k m)) = Finset.univ := by
    ext i
    simp [unmatched, Matched, emptyAssign]
  have hf : ∀ i, freeFalse (emptyAssign (bN k m)) i = ∅ := by
    intro i
    ext p
    simp [freeFalse, emptyAssign]
  simp only [bMass, hu, hf, Finset.card_empty, Nat.sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **Delayer move:** on an unassigned variable, Delayer either answers `false` without losing
mass or splits the mass between both answers, preserving the invariant. -/
theorem bphp_move {k m K : Nat} (ρ : PartialAssign (bN k m)) (hinv : BInv ρ) (v : Fin (bN k m))
    (hv : ρ v = none) :
    (BInv (assignSet ρ v false) ∧ bMass k m K ρ ≤ bMass k m K (assignSet ρ v false)) ∨
    (BInv (assignSet ρ v false) ∧ BInv (assignSet ρ v true) ∧
      bMass k m K ρ ≤ bMass k m K (assignSet ρ v false) + bMass k m K (assignSet ρ v true)) := by
  obtain ⟨i, h, a, hvdef⟩ := bVar_surj v
  have hF := assignSet_false_true_iff (ρ := ρ) hv
  have hT := assignSet_true_true_iff (ρ := ρ) (v := v)
  have hinv0 : BInv (assignSet ρ v false) := by
    refine ⟨fun j h₁ a₁ h₂ a₂ e₁ e₂ => ?_, fun j j' h₁ a₁ a₂ e₁ e₂ => ?_⟩
    · exact hinv.1 j h₁ a₁ h₂ a₂ ((hF _).mp e₁) ((hF _).mp e₂)
    · exact hinv.2 j j' h₁ a₁ a₂ ((hF _).mp e₁) ((hF _).mp e₂)
  have hocc0 : ∀ h', Occ (assignSet ρ v false) h' ↔ Occ ρ h' := fun h' => by simp only [Occ, hF]
  have hmat0 : ∀ j, Matched (assignSet ρ v false) j ↔ Matched ρ j := fun j => by
    simp only [Matched, hF]
  have hunm0 : unmatched (assignSet ρ v false) = unmatched ρ := by
    ext j
    simp only [unmatched, Finset.mem_filter, Finset.mem_univ, true_and, hmat0]
  have hfree0 : ∀ j, (j ≠ i ∨ Occ ρ h) → freeFalse (assignSet ρ v false) j = freeFalse ρ j := by
    intro j hj
    ext ⟨h', a'⟩
    simp only [freeFalse, Finset.mem_filter, Finset.mem_univ, true_and, hocc0]
    by_cases heq : bVar k m j h' a' = v
    · rw [← hvdef] at heq
      obtain ⟨hj1, hh1, -⟩ := bVar_inj heq
      have hocc : Occ ρ h' := by
        rw [hh1]
        rcases hj with hj | hj
        · exact absurd hj1 hj
        · exact hj
      simp [hocc]
    · rw [assignSet_ne ρ heq]
  by_cases hcase : Matched ρ i ∨ Occ ρ h
  · left
    refine ⟨hinv0, le_of_eq ?_⟩
    unfold bMass
    rw [hunm0]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' : j ≠ i ∨ Occ ρ h := by
      rcases hcase with hmi | hoc
      · left
        rintro rfl
        exact (Finset.mem_filter.mp hj).2 hmi
      · exact Or.inr hoc
    rw [hfree0 j hj']
  · right
    have hmi : ¬ Matched ρ i := fun h' => hcase (Or.inl h')
    have hoc : ¬ Occ ρ h := fun h' => hcase (Or.inr h')
    have hinv1 : BInv (assignSet ρ v true) := by
      refine ⟨fun j h₁ a₁ h₂ a₂ e₁ e₂ => ?_, fun j j' h₁ a₁ a₂ e₁ e₂ => ?_⟩
      · rw [hT] at e₁ e₂
        rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
        · rw [← hvdef] at e₁ e₂
          obtain ⟨-, h1, a1⟩ := bVar_inj e₁
          obtain ⟨-, h2, a2⟩ := bVar_inj e₂
          exact ⟨h1.trans h2.symm, a1.trans a2.symm⟩
        · rw [← hvdef] at e₁
          obtain ⟨j1, -, -⟩ := bVar_inj e₁
          rw [j1] at e₂
          exact absurd ⟨h₂, a₂, e₂⟩ hmi
        · rw [← hvdef] at e₂
          obtain ⟨j1, -, -⟩ := bVar_inj e₂
          rw [j1] at e₁
          exact absurd ⟨h₁, a₁, e₁⟩ hmi
        · exact hinv.1 j h₁ a₁ h₂ a₂ e₁ e₂
      · rw [hT] at e₁ e₂
        rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
        · rw [← hvdef] at e₁ e₂
          exact (bVar_inj e₁).1.trans (bVar_inj e₂).1.symm
        · rw [← hvdef] at e₁
          obtain ⟨-, h1, -⟩ := bVar_inj e₁
          rw [h1] at e₂
          exact absurd ⟨j', a₂, e₂⟩ hoc
        · rw [← hvdef] at e₂
          obtain ⟨-, h1, -⟩ := bVar_inj e₂
          rw [h1] at e₁
          exact absurd ⟨j, a₁, e₁⟩ hoc
        · exact hinv.2 j j' h₁ a₁ a₂ e₁ e₂
    refine ⟨hinv0, hinv1, ?_⟩
    have hi_unm : i ∈ unmatched ρ := by
      simp only [unmatched, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmi
    have hnotin : (h, a) ∉ freeFalse ρ i := by
      intro hmem
      simp [freeFalse, hvdef, hv] at hmem
    have hfree0i : freeFalse (assignSet ρ v false) i = insert (h, a) (freeFalse ρ i) := by
      ext ⟨h', a'⟩
      simp only [freeFalse, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        hocc0, Prod.mk.injEq]
      by_cases heq : bVar k m i h' a' = v
      · have heq' := heq
        rw [← hvdef] at heq'
        obtain ⟨-, h1, a1⟩ := bVar_inj heq'
        rw [heq, h1, a1]
        simp [hoc]
      · have hne : ¬ (h' = h ∧ a' = a) := by
          rintro ⟨h1, a1⟩
          rw [h1, a1] at heq
          exact heq hvdef
        rw [assignSet_ne ρ heq]
        simp [hne]
    let f : Fin (k + 1) → Nat := fun j => bM k m K - (freeFalse ρ j).card
    let P := ∏ j ∈ (unmatched ρ).erase i, f j
    have hmass : bMass k m K ρ = f i * P := (Finset.mul_prod_erase _ f hi_unm).symm
    have hmass0 : bMass k m K (assignSet ρ v false) =
        (bM k m K - ((freeFalse ρ i).card + 1)) * P := by
      unfold bMass
      rw [hunm0, ← Finset.mul_prod_erase _ _ hi_unm, hfree0i, Finset.card_insert_of_notMem hnotin]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hfree0 j (Or.inl (Finset.ne_of_mem_erase hj))]
    have hunm1 : unmatched (assignSet ρ v true) = (unmatched ρ).erase i := by
      ext j
      simp only [unmatched, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro hj
        refine ⟨fun hji => hj ⟨h, a, ?_⟩, fun hjm => hj ?_⟩
        · rw [hji, hvdef]
          exact assignSet_self ρ v true
        · obtain ⟨h', a', e⟩ := hjm
          exact ⟨h', a', (hT _).mpr (Or.inr e)⟩
      · rintro ⟨hji, hjm⟩ ⟨h', a', e⟩
        rcases (hT _).mp e with e | e
        · rw [← hvdef] at e
          exact hji (bVar_inj e).1
        · exact hjm ⟨h', a', e⟩
    have hmass1 : P ≤ bMass k m K (assignSet ρ v true) := by
      unfold bMass
      rw [hunm1]
      refine Finset.prod_le_prod fun j hj => ?_
      have hji := Finset.ne_of_mem_erase hj
      have hsub : freeFalse (assignSet ρ v true) j ⊆ freeFalse ρ j := by
        intro p hp
        simp only [freeFalse, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        obtain ⟨hpo, hpf⟩ := hp
        have hne : bVar k m j p.1 p.2 ≠ v := by
          rw [← hvdef]
          exact bVar_ne_of_pigeon_ne hji _ _ _ _
        refine ⟨fun ho => hpo ?_, ?_⟩
        · obtain ⟨i₀, a₀, e⟩ := ho
          exact ⟨i₀, a₀, (hT _).mpr (Or.inr e)⟩
        · rwa [assignSet_ne ρ hne] at hpf
      exact Nat.sub_le_sub_left (Finset.card_le_card hsub) _
    rw [hmass, hmass0]
    have hstep : f i ≤ (bM k m K - ((freeFalse ρ i).card + 1)) + 1 := by
      simp only [f]
      omega
    calc f i * P ≤ ((bM k m K - ((freeFalse ρ i).card + 1)) + 1) * P :=
          Nat.mul_le_mul_right P hstep
      _ = (bM k m K - ((freeFalse ρ i).card + 1)) * P + P := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (bM k m K - ((freeFalse ρ i).card + 1)) * P + bMass k m K (assignSet ρ v true) :=
          Nat.add_le_add_left hmass1 _

/-- The blown-up pigeonhole `NatMassDelayer` with threshold `M ^ (k + 1 - K)`. -/
noncomputable def bphpDelayer (k m K : Nat) (hK : K < k) (hm : 1 ≤ m) :
    NatMassDelayer (bphpCNF k m) (bM k m K ^ (k + 1 - K)) where
  State := PartialAssign (bN k m)
  assignOf := id
  mass := bMass k m K
  Inv := BInv
  scale_pos := by
    have : 1 ≤ k - K := by omega
    exact Nat.pow_pos (Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul this hm))
  no_falsified s hs hgt := bphp_no_falsified hK hm s hs hgt
  move s hs hgt v hv := by
    rcases bphp_move s hs v hv with ⟨h0, hm0⟩ | ⟨h0, h1, hsum⟩
    · exact Or.inl ⟨assignSet s v false, h0, rfl, hm0⟩
    · exact Or.inr (Or.inr ⟨assignSet s v false, assignSet s v true, h0, h1, rfl, rfl, hsum⟩)

/-! ## Section 3: Super-Polynomial Tree-Like Resolution Lower Bound -/

/-- **Blown-up pigeonhole tree-like lower bound:** for `K < k` and `m ≥ 1`, every tree-like
resolution refutation of `bphpCNF k m` has size `≥ ((k - K) · m) ^ K`. -/
theorem bphpCNF_treeRes_size_ge (k m K : Nat) (hK : K < k) (hm : 1 ≤ m)
    (t : TreeResProof (bphpCNF k m)) : ((k - K) * m) ^ K ≤ t.tree.size := by
  have hw : ((k - K) * m) ^ K * bM k m K ^ (k + 1 - K) ≤
      (bphpDelayer k m K hK hm).mass (emptyAssign (bN k m)) := by
    show ((k - K) * m) ^ K * ((k - K) * m) ^ (k + 1 - K) ≤ bMass k m K (emptyAssign (bN k m))
    rw [bMass_empty, ← Nat.pow_add]
    exact le_of_eq (congrArg _ (by omega))
  exact (natMassDelayer_treeRes_lower_bound (bphpDelayer k m K hK hm) t (emptyAssign _) _
    (bInv_empty k m) rfl hw).2

/-- **Half-parameter corollary:** for `k ≥ 1` and `m ≥ 1`, every tree-like resolution refutation of
`bphpCNF k m` has size `≥ m ^ (k / 2)`, while `|bphpCNF k m| ≤ (k + 1) + (k + 1) ^ 2 · k · m ^ 2`. -/
theorem bphpCNF_treeRes_size_ge_half (k m : Nat) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (t : TreeResProof (bphpCNF k m)) : m ^ (k / 2) ≤ t.tree.size := by
  have h := bphpCNF_treeRes_size_ge k m (k / 2) (by omega) hm t
  have hle : m ≤ (k - k / 2) * m := by
    have : 1 ≤ k - k / 2 := by omega
    calc m = 1 * m := (Nat.one_mul m).symm
      _ ≤ (k - k / 2) * m := Nat.mul_le_mul_right m this
  exact Nat.le_trans (Nat.pow_le_pow_left hle _) h

/-- **Blown-up pigeonhole synthesis:** polynomial size, unsatisfiability, and the
`((k - K) · m) ^ K` tree-like resolution lower bound. -/
theorem bphp_poly_size_superpoly_treeRes :
    (∀ k m : Nat, (bphpCNF k m).length ≤ (k + 1) + (k + 1) * ((k + 1) * (k * (m * m)))) ∧
    (∀ k m : Nat, CNF.Unsatisfiable (bphpCNF k m)) ∧
    (∀ (k m K : Nat), K < k → 1 ≤ m → ∀ t : TreeResProof (bphpCNF k m),
      ((k - K) * m) ^ K ≤ t.tree.size) ∧
    (∀ (k m : Nat), 1 ≤ k → 1 ≤ m → ∀ t : TreeResProof (bphpCNF k m), m ^ (k / 2) ≤ t.tree.size) :=
  ⟨bphpCNF_length_le, bphpCNF_unsat, bphpCNF_treeRes_size_ge, bphpCNF_treeRes_size_ge_half⟩

end PNP.AlekhnovichRazborovReductionCore
